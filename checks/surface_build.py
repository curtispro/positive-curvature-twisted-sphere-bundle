"""Recompile the new Lean modules from source in dependency order."""
from pathlib import Path
import os,sys,subprocess,re,concurrent.futures,hashlib
project=Path.cwd()
lib=(project/'.lake/build/lib/lean').resolve()
lib.mkdir(exist_ok=True,parents=True)
env=dict(os.environ)
env['LEAN_PATH']=str(lib)+os.pathsep+env.get('LEAN_PATH','')
jobs=int(os.environ.get('STEP_JOBS','3'))
todo={f.stem: f for f in [project/(n+'.lean') for n in (project/'checks/surface-order.txt').read_text().splitlines()]}
deps={s: set(re.findall('^import ([0-9A-Za-z]+)$',f.read_text(),re.M)) for s,f in todo.items()}
def check(name):
    src=project/(name+'.lean')
    out=lib/(name+'.olean')
    digest=hashlib.sha256(src.read_bytes()).hexdigest()
    print('Checking',name,digest,flush=True)
    res=subprocess.run(['lean','-j','2','-o',str(out),src.name],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if res.stdout: print(res.stdout,flush=True)
    if res.returncode: sys.exit(f'Lean failed on {src.name}')
    if hashlib.sha256(src.read_bytes()).hexdigest()!=digest: sys.exit(f'Source changed while checking {src.name}')
    print('Verified',name,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    active={}
    while todo or active:
        for s in list(todo):
            if len(active)==jobs: break
            if deps[s] & (todo.keys()|set(active.values())):continue
            active[pool.submit(check,s)]=s
            del todo[s]
        if not active:sys.exit('Circular dependency')
        for future in concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED).done:
            future.result()
            del active[future]
subprocess.run(['lean','-j','2','SurfaceAudit.lean'],check=True,env=env)

