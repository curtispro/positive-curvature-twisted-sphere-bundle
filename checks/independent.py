"""Run the original single-root Lean collector on each main declaration."""
import argparse
import subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--jobs', type=int, default=2)
jobs = p.parse_args().jobs
if not 1 <= jobs <= 16:
    raise SystemExit("Choose between 1 and 16 workers")
root = Path(__file__).resolve().parents[1]
rules = (root/'checks'/'axioms.in').read_text()
names = ['Twisted.Atlas.StandardTarget','Twisted.Atlas.Target','Twisted.RemainingGoal']
names.extend((root/'checks'/'theorems.txt').read_text().splitlines())
assert len(names) == len(set(names))
def audit(i):
    group = names[i::jobs]
    src = "import Twisted\nimport Lean.Util.CollectAxioms\n" + rules.replace(
        "PROOF_NAMES", ",\n    ".join("``"+name for name in group))
    path = Path(folder)/('Group'+str(i)+'.lean')
    path.write_text(src)
    result = subprocess.run(['lean','-s','65536','-j','1',str(path)],cwd=root,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode or f"Axiom audit passed for {len(group)} declarations." not in result.stdout:
        raise SystemExit(result.stdout)
    return f"Group {i+1}  {result.stdout.strip()}"
with TemporaryDirectory(dir=root) as folder:
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for line in pool.map(audit, range(jobs)):
            print(line, flush=True)
print(f"Per-declaration recheck passed for all {len(names)} main roots.")
