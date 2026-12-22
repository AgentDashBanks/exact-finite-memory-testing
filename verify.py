"""Check the extracted distribution and saved local evidence. Does not run Lean."""
import hashlib, json, re
from pathlib import Path
root = Path(__file__).resolve().parent

def check(test, reason):
    if not test:
        raise SystemExit("FAIL: " + reason)

def read(path):
    return (root / path).read_text(encoding="utf-8-sig")

def digest(path):
    return hashlib.sha256((root / path).read_bytes()).hexdigest()

listed = {}
for line in read("SHA256SUMS").splitlines():
    sha, name = line.split("  ", 1)
    check(name not in listed and root in (root / name).resolve().parents, name)
    check(digest(name) == sha, name)
    listed[name] = sha
print(len(listed), "listed file digests match.")
manifest = json.loads(read("modules.json"))
env = json.loads(read("evidence/environment.json"))
check(env["runner"] == digest("rebuild.py") and env["manifest"] == digest("modules.json"), "replay inputs")
rows = [json.loads(row) for row in read("evidence/finished.jsonl").splitlines()]
check(len(rows) == len(manifest) == 2676 and set(r[0] for r in rows) == set(manifest), "module names")
check(all(re.fullmatch("[a-f0-9]{64}", r[1]) for r in rows), "saved object hash format")
expected = {"src/"+m.replace(".", "/")+".lean": entry[0] for m,entry in manifest.items()}
actual = {p.relative_to(root).as_posix() for p in (root/"src").rglob("*.lean")}
check(actual == set(expected) and all(listed.get(k)==v for k,v in expected.items()), "Lean sources")
log = read("evidence/Review.log")
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)
check([name.split(".")[-1] for name,_ in reports] == ["StrideAllcover","exact_full","limit_full","optimal_error_exponent"], "declarations")
check(all(sorted(x.strip() for x in axioms.split(",")) == sorted(["propext","Quot.sound","Classical.choice"]) for _, axioms in reports), "axiom lists")
progress = read("evidence/progress.log").strip()
check("Reusing 0 of 2676" in progress and progress.endswith("Verified. See logs/Review.log"), "replay status")
print("2676 sources and completion rows agree with the replay manifest. Four saved axiom reports match.")

from extend import audit,names
audit(read('evidence/FullReview.log'))
extra=json.loads(read('evidence/extension.json'))
check(list(extra)==names,'extension names')
for n in names:
    check(digest('extension/'+n+'.lean')==extra[n][0],n)
print('Four extension inputs and nine final dependency reports agree. For a fresh proof run both build stages.')
