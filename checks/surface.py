"""Generate and check the additional geometric statements independently."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
files=sorted(f for pat in ['Sum*.lean','Incidence*.lean','Connection*.lean','Tangent*.lean','BlowUp*.lean','PositiveSurface.lean'] for f in root.glob(pat))
names=[]
for f in files:
    ns=[]
    sections=[]
    s=re.sub(r'/-.*?-/','',f.read_text(),flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
    if re.search(r"\b(?:sorry|admit|axiom|axioms|native_decide|sorryAx|unsafe|implemented_by|extern|opaque|run_cmd|run_tac)\b",s):
        sys.exit("Unreviewed source in " + f.name)
    for line in s.splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('section '):
            sections.append(line.split()[1])
        if line.startswith('end '):
            n=line.split()[1]
            if sections and sections[-1]==n: sections.pop()
            elif ns and ns[-1]==n: ns.pop()
            else: sys.exit('Review namespace in '+f.name+' '+line)
        line=re.sub(r'^(@\[[^]]+\] *)+','',line)
        if line.startswith(('theorem ','lemma ')):
            names.append('.'.join(ns+[line.split()[1]]))
    if ns or sections:sys.exit('Unexpected scope in '+f.name)
names+=['verifiedConnectedSum','Twisted.Incidence.SumModel.twistedDiffeomorph',
        'Twisted.Incidence.SumModel.connectedSumDiffeomorph','verifiedSmoothMetric','verifiedTangentMetric','verifiedBlowUpMetric',
        'Twisted.Incidence.surfaceDiffeomorph','Twisted.Incidence.offCenter',
        'Twisted.Incidence.exceptional','Twisted.Incidence.Metric.riemann',
        'Twisted.Atlas.tangentRiemann']
if len(names)!=len(set(names)):sys.exit('Duplicate audit name')
deps={p.stem:set(re.findall('^import ([a-zA-Z0-9]+)$',p.read_text(),re.M)) for p in files}
order=[]
while deps:
    first=next((s for s,x in deps.items() if not x.intersection(deps)),None)
    if first is None:sys.exit('Cycle in geometric imports')
    order.append(first)
    del deps[first]
if order[-1]!='SumPositive':sys.exit('Review geometry entry point')
audit=(root/'checks/expected.in').read_text()
audit+=(root/'checks/union.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+x for x in names))
for p,s in [(root/'SurfaceAudit.lean',audit),(root/'checks/surface-roots.txt','\n'.join(names)+'\n'),
            (root/'checks/surface-order.txt','\n'.join(order)+'\n')]:
    if sys.argv[1:]==['--write']:p.write_text(s)
    elif not p.is_file() or p.read_text()!=s:sys.exit('Mismatch in '+p.name)
print(f'Surface audit covers {len(names)} roots and {len(files)} modules.')
