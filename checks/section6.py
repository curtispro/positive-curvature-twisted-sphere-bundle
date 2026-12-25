"""Generate or compare the supplemental audit for the Section 6 proofs."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
s=(root/'Section6.lean').read_text()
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
required={'Twisted.Polar.standard_of_harmonic_gauge','Twisted.Polar.standard_of_gauge','Twisted.Polar.Matching.period','Twisted.Polar.standard_of_matching','Twisted.Polar.radial_gain',
    'Twisted.Polar.normalized_moments','Twisted.Radial.Scaled.slope_eq',
    'Twisted.Radial.Scaled.J_time'}
if namespace or not required.issubset(names) or len(names)!=len(set(names)):
    sys.exit('Review Section 6 declarations')
s="""import Section6
import Lean.Util.CollectAxioms
#print Twisted.Polar.Matching
#print Twisted.Polar.HarmonicGauge
#print Twisted.Polar.CollarError
#check @Twisted.Polar.standard_of_harmonic_gauge
#print Twisted.Polar.GaugeAt
#check @Twisted.Polar.standard_of_gauge
#check @Twisted.Polar.standard_of_matching
#check @Twisted.Polar.normalized_moments
#check @Twisted.Polar.radial_gain
"""
s+=''.join('#print axioms '+n+'\n' for n in sorted(required))
s+=(root/'checks/axioms.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+n for n in names))
for name,data in [('Section6Audit.lean',s),('checks/section6-theorems.txt','\n'.join(names)+'\n')]:
    p=root/name
    if sys.argv[1:]==['--write']: p.write_text(data)
    if not p.exists() or p.read_text()!=data: sys.exit('Refresh with python3 -B checks/section6.py --write')
print(f'Section 6 supplemental audit lists {len(names)} theorems.')
