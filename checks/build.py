"""Compile the import closure of Verification. No prebuilt project files are required."""
import concurrent.futures as futures
from pathlib import Path
import graphlib
import os
import re
import subprocess
import sys

out = Path('.lake/build/lib/lean')
logs = Path('.lake/short-logs')
logs.mkdir(parents=True, exist_ok=True)
jobs = int(os.environ.get('STEP_JOBS', '2'))
if not 1 <= jobs <= 16:
    sys.exit('Choose between 1 and 16 parallel jobs.')
resume = sys.argv[1:] == ['--resume']
if sys.argv[1:] and not resume:
    sys.exit('Expected no arguments or --resume.')

def source(name):
    return Path(name.replace('.', '/') + '.lean')

def obj(name):
    return out / source(name).with_suffix('.olean')

graph = {}
def visit(name):
    if name in graph:
        return
    deps = re.findall(r'^import (\S+)', source(name).read_text(), re.M)
    graph[name] = []
    for dep in deps:
        if dep in ('Mathlib', 'Mathlib.Analysis.Calculus.LHopital', 'Lean.Util.CollectAxioms'):
            continue
        graph[name].append(dep)
        visit(dep)

visit('Verification')
sources = set(Path().glob('*.lean')) | set(Path('Twisted').rglob('*.lean'))
sources |= set(Path('checks').glob('*.lean')) - {Path('checks/KernelReplay.lean')}
if sources != set(map(source, graph)):
    sys.exit(f'Unexpected project files: {sources.symmetric_difference(map(source, graph))}')

def compile_one(name):
    path = obj(name)
    inputs = [source(name)] + [obj(d) for d in graph[name]]
    if resume and name != 'Verification' and path.exists() and all(
            p.stat().st_mtime_ns <= path.stat().st_mtime_ns for p in inputs):
        return 'resumed'
    path.parent.mkdir(parents=True, exist_ok=True)
    path.unlink(missing_ok=True)
    logfile = logs / (name + '.txt')
    with logfile.open('w') as log:
        result = subprocess.run(['lean', '-j', '3', '-s', '65536', '-o', str(path),
                                 str(source(name))], stdout=log, stderr=subprocess.STDOUT)
    if result.returncode or not path.is_file():
        path.unlink(missing_ok=True)
        sys.exit(logfile.read_text() + f'\nCompilation failed in {name}')
    return 'built'

order = graphlib.TopologicalSorter(graph)
order.prepare()
pending, active = [], {}
count = 0
with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    while order.is_active():
        pending.extend(order.get_ready())
        while pending and len(active) < jobs:
            name = pending.pop(0)
            active[pool.submit(compile_one, name)] = name
        for task in futures.wait(active, return_when=futures.FIRST_COMPLETED).done:
            name = active.pop(task)
            status = task.result()
            count += 1
            print(f'[{count}/{len(graph)}] {status} {name}', flush=True)
            order.done(name)
print((logs/'Verification.txt').read_text())
