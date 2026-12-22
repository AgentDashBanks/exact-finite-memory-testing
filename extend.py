"""Compile the four extension modules over a completed, trusted base replay."""
import argparse, hashlib, json, os, re, subprocess, time
from pathlib import Path
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def check(ok,reason):
    if not ok:raise SystemExit(reason)
names=['Reflection','Smooth','Corners','FullReview']
def audit(text):
    found=re.findall(r"'SharpT.Full.([^']+)' depends on axioms:\s*\[([^\]]+)\]",text)
    check([k for k,v in found]==['reflect_OPT','perfect','inverted','fair','right_slope','left_slope',
         'full_interval','finite_curve','all_corners'],'Missing declarations')
    check(all({a.strip() for a in v.split(',')}=={'propext','Classical.choice','Quot.sound'} for _,v in found),'Unexpected dependencies')
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for s in ['lean','mathlib','base','out']:ap.add_argument('--'+s,type=Path,required=True)
    opt=ap.parse_args()
    root=Path(__file__).resolve().parent
    base=opt.base.resolve()
    ml=opt.mathlib.resolve()
    lean=opt.lean.resolve()
    out=opt.out.resolve()
    envinfo=json.loads((base/'environment.json').read_bytes())
    check(sha(lean)==envinfo['exe_sha256'],'Use same executable as base replay')
    data=json.loads((root/'modules.json').read_bytes())
    check(sha(root/'modules.json')==envinfo['manifest'] and sha(root/'rebuild.py')==envinfo['runner'],'Different replay')
    done=[json.loads(s) for s in (base/'finished.jsonl').read_text().splitlines()]
    check(len(done)==len(data)==2676 and {r[0] for r in done}==set(data),'Incomplete base')
    check(not out.exists() or not any(out.iterdir()),'Choose a fresh extension output')
    out.mkdir(parents=True,exist_ok=True)
    print('Checking 2676 base object hashes',flush=True)
    for name,digest,_ in done:
        check(sha(base/'lib'/(name.replace('.','/')+'.olean'))==digest,'Changed '+name)
    deps=[ml/'.lake/build/lib/lean']+sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    env['LEAN_PATH']=os.pathsep.join(map(str,[out,base/'lib']+deps))
    source=root/'extension'
    checks={}
    for n in names:
        f=source/(n+'.lean')
        check(not re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe)\b',f.read_text(encoding='utf8')),'Inspect '+n)
        obj=out/(n+'.olean')
        h=sha(f)
        t=time.monotonic()
        print('Checking',n,flush=True)
        p=subprocess.run([lean,'-j2','-o',obj,f.name],cwd=source,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=out/(n+'.log')
        log.write_bytes(p.stdout)
        check(p.returncode==0 and obj.exists() and sha(f)==h,'Inspect '+str(log))
        text=p.stdout.decode('utf8')
        check('sorryAx' not in text and 'uses \'sorry\'' not in text,'Inspect '+str(log))
        if n=='FullReview':audit(text)
        checks[n]=[h,sha(obj),round(time.monotonic()-t,2)]
    (out/'extension.json').write_text(json.dumps(checks,indent=2))
    print('PASS. Four modules and nine dependency reports.')
if __name__=='__main__':
    main()
