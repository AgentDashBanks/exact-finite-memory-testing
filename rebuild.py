"""Rebuild this frozen project from source. Python 3.10+, Lean 4.19.0."""
import argparse, concurrent.futures as cf, hashlib, json, os, re, subprocess, time
from pathlib import Path
from graphlib import TopologicalSorter

base = Path(__file__).resolve().parent
src = base/'src'
rev = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'
def sha(b):
    return hashlib.sha256(b).hexdigest()
def path(n, ext):
    return Path(*n.split('.')).with_suffix(ext)
def say(*a):
    print(time.strftime('%Y-%m-%d %H:%M:%S'), *a, flush=True)
def require(test, msg):
    if not test:
        raise RuntimeError(msg)
def audit():
    data = json.loads((base/'modules.json').read_bytes())
    require({p.relative_to(src) for p in src.rglob('*.lean')} ==
            {path(n,'.lean') for n in data}, 'Source list mismatch')
    require(not any(src.rglob('*.olean')), 'Unexpected compiled file in src')
    graph = {}
    for n, (h,deps) in data.items():
        b = (src/path(n,'.lean')).read_bytes()
        require(sha(b)==h, 'Hash mismatch '+n)
        t = b.decode('utf-8-sig')
        require(re.findall(r'^import[ \t]+([\w.]+)',t,re.M)==deps,'Imports '+n)
        m = re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe)\b',t)
        require(not m, 'Inspect marker '+n+' '+str(m))
        graph[n] = [d for d in deps if not d.startswith('Mathlib.')]
    order = list(TopologicalSorter(graph).static_order())
    needed = {'Review'}
    for n in reversed(order):
        if n in needed:
            needed.update(graph[n])
    require(needed==set(data), 'Unreachable module')
    say('Validated sources, import closure and marker scan',len(data))
    return data,graph,order
def rebuild(args, data, graph, order):
    ml = args.mathlib.resolve()
    head = ml/'.git/HEAD'
    if head.is_file() and re.fullmatch('[a-f0-9]{40}',head.read_text().strip()):
        commit = head.read_text().strip()
    else:
        commit = subprocess.check_output(['git','-C',ml,'rev-parse','HEAD'],text=True).strip()
    require(commit == rev,'Unexpected mathlib commit')
    exe = args.lean.resolve()
    version = subprocess.check_output([exe,'--version'],text=True).strip()
    require('version 4.19.0,' in version and '6caaee8' in version,version)
    out = args.out.resolve()
    require(not out.is_relative_to(src),'Keep output outside src')
    obj = out/'lib'
    logs = out/'logs'
    env = os.environ.copy()
    deps = [ml/'.lake/build/lib/lean'] + sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))
    require((deps[0]/'Mathlib').is_dir(),'Install the mathlib cache first')
    env['LEAN_PATH'] = os.pathsep.join(map(str,[obj]+deps))
    env.pop('LEAN_SRC_PATH',None)
    meta = {'lean':version,'exe_sha256':sha(exe.read_bytes()),'mathlib':commit,
            'manifest':sha((base/'modules.json').read_bytes()),'runner':sha(Path(__file__).read_bytes())}
    if args.resume:
        require(json.loads((out/'environment.json').read_bytes())==meta,'Resume mismatch')
    else:
        require(not out.exists() or not any(out.iterdir()), 'Choose an empty output directory')
        obj.mkdir(parents=True)
        logs.mkdir()
        (out/'environment.json').write_text(json.dumps(meta,indent=2))
    say(version,commit,'workers',args.jobs)
    def target(n):
        return obj/path(n,'.olean')
    def run(n):
        start = time.monotonic()
        f = path(n,'.lean')
        o = target(n)
        o.parent.mkdir(exist_ok=True,parents=True)
        log = logs/(n+'.log')
        with log.open('wb') as stream:
            proc = subprocess.run([exe,'-j1','-o',o,f],cwd=src,env=env,
                                  stdout=stream,stderr=subprocess.STDOUT)
        s = log.read_text(encoding='utf-8',errors='replace')
        require(proc.returncode==0 and o.exists() and 'sorryAx' not in s and
                'declaration uses'+' '+chr(39)+'sorry' not in s,'Check '+str(log))
        require(sha((src/f).read_bytes()) == data[n][0],'Source changed '+n)
        if n=='Review':
            found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
            require({name.split('.')[-1] for name,_ in found} ==
                    {'exact_full','limit_full','StrideAllcover','optimal_error_exponent'},'Audit missing')
            for name,values in found:
                require({v.strip() for v in values.split(',')} <=
                        {'propext','Quot.sound','Classical.choice'},'Check axioms '+name)
        return sha(o.read_bytes()),round(time.monotonic()-start,2)
    records = out/'finished.jsonl'
    saved = {}
    if args.resume and records.exists():
        for line in records.read_text().splitlines():
            name,h,_ = json.loads(line)
            saved[name] = h
    done = set()
    for n in order:
        if n in saved:
            require(set(graph[n])<=done and sha(target(n).read_bytes())==saved[n],'Bad checkpoint '+n)
            done.add(n)
    pending = [n for n in order if n not in done]
    live = {}
    say('Reusing',len(done),'of',len(order),'from this output directory')
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool,records.open('a') as fp:
        while live or pending:
            for n in pending.copy():
                if len(live)>=args.jobs: break
                if set(graph[n])<=done:
                    pending.remove(n)
                    say('starting',n)
                    live[pool.submit(run,n)] = n
            require(live,'No ready module')
            for future in cf.wait(live,return_when=cf.FIRST_COMPLETED).done:
                n = live.pop(future)
                h,secs = future.result()
                print(json.dumps([n,h,secs]),file=fp,flush=True)
                done.add(n)
                say(len(done),'/',len(order),'checked',n,secs)
    require('Review' in done,'Missing final proof')
    say('Verified. See logs/Review.log')
if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sources',action='store_true')
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--mathlib',type=Path,default=base/'.lake/packages/mathlib')
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--out',type=Path,default=base/'replay')
    ap.add_argument('--resume',action='store_true')
    args = ap.parse_args()
    if not args.sources and (not args.lean or args.jobs<1):
        ap.error('Supply --lean /path/to/lean and positive --jobs')
    info = audit()
    if not args.sources:
        rebuild(args,*info)

