"""Generate or compare the supplemental audit for the Section 10 proofs."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
s=(root/'Section10.lean').read_text()
s=re.sub(r'/-.*?-/','',s,flags=re.S)
s=re.sub(r'--[^\n]*','',s)
namespace=[]
names=[]
for line in s.splitlines():
    if line.startswith('namespace '):
        namespace.append(line.split()[1])
    if line.startswith('end '):
        assert namespace.pop()==line.split()[1]
    if line.startswith(('theorem ','lemma ')):
        names.append('.'.join(namespace+[line.split()[1]]))
required={'Twisted.Longitude.integral_eq_arccos','Twisted.Longitude.angle_ratios',
    'Twisted.Longitude.passage_eq','Twisted.Longitude.passage_smooth',
    'Twisted.Longitude.solve_passage','Twisted.Longitude.both_signs'}
if namespace or not required.issubset(names) or len(names)!=len(set(names)):
    sys.exit('Review Section 10 declarations')
s="""import Section10
import Lean.Util.CollectAxioms
#print Twisted.Longitude.passage
#print Twisted.Longitude.kernel
#check @Twisted.Longitude.passage_eq
#check @Twisted.Longitude.solve_passage
#check @Twisted.Longitude.both_signs
"""
s+=''.join('#print axioms '+n+'\n' for n in sorted(required))
s+=(root/'checks/axioms.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+n for n in names))
for name,data in [('Section10Audit.lean',s),('checks/section10-theorems.txt','\n'.join(names)+'\n')]:
    p=root/name
    if sys.argv[1:]==['--write']: p.write_text(data)
    if not p.exists() or p.read_text()!=data: sys.exit('Refresh with python3 -B checks/section6.py --write')
print(f'Section 10 supplemental audit lists {len(names)} theorems.')
