"""Generate or compare the supplemental audit for the Sections 2 to 4 and 13 proofs."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
s=(root/'Section4.lean').read_text()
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
required={'Twisted.'+x for x in [
    'Profile.profile','RoundBlocks.interior_band','Reversal.even_scaled_stability',
    'ScaledBlocks.Profile.uniform_coercive','PureTrace.nonpos_iff_mixed','RadialBlock.orbit_rows',
    'Weighted.Adapted.variation','Weighted.TiltForm.estimate','Sharp.estimate',
    'Weighted.fixed_estimate','Weighted.standard_of_coframes']}
if namespace or not required.issubset(names) or len(names)!=len(set(names)):
    sys.exit('Review Sections 2 to 4 and 13 declarations')
s="""import Section4
import Lean.Util.CollectAxioms
#print Twisted.Weighted.Coframe
#print Twisted.Weighted.RegularCalculation
#print Twisted.Weighted.TiltForm
#print Twisted.Weighted.Construction
#print Twisted.Weighted.FamilyAt
#check @Twisted.Weighted.standard_of_coframes
"""
s+=''.join('#print axioms '+n+'\n' for n in sorted(required))
s+=(root/'checks/axioms.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+n for n in names))
for name,data in [('Section4Audit.lean',s),('checks/section4-theorems.txt','\n'.join(names)+'\n')]:
    p=root/name
    if sys.argv[1:]==['--write']: p.write_text(data)
    if not p.exists() or p.read_text()!=data: sys.exit('Refresh with python3 -B checks/section4.py --write')
print(f'Sections 2 to 4 and 13 supplemental audit lists {len(names)} theorems.')
