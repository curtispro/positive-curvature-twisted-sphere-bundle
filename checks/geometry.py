"""Reconstruct the list of new public theorem names and their dependency audit."""
import re, sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
files=sorted(root.glob('Geo*.lean'))
names=[]
for f in files:
    ns=[]
    sections=[]
    s=re.sub(r'/-.*?-/','',f.read_text(),flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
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
if not {'Twisted.Geo.Koszul.dir_bracket', 'Twisted.Geo.Koszul.fiber_attained', 'Twisted.Geo.Koszul.fiber_limit', 'Twisted.Geo.Koszul.firstCurvature_eq', 'Twisted.Geo.Koszul.graph_limit', 'Twisted.Geo.Koszul.physical_connection', 'Twisted.Geo.Koszul.raisedDir_framePath_vec', 'Twisted.Geo.coefficient_eq', 'Twisted.Geo.frameVec_dir', 'Twisted.Geo.geometric_identity', 'Twisted.Geo.geometric_limit', 'Twisted.Geo.level_neg_one', 'Twisted.Geo.level_one', 'Twisted.Geo.level_zero', 'Twisted.Geo.minimum_attained', 'Twisted.Geo.minimum_geometric', 'Twisted.Geo.one_band', 'Twisted.Geo.open_levels', 'Twisted.Geo.riemann_eq', 'Twisted.Geo.round_comparison', 'Twisted.Geo.round_moments', 'Twisted.Geo.round_periods', 'Twisted.Geo.round_section', 'Twisted.Geo.section_five', 'Twisted.Geo.standard_of_family', 'Twisted.Geo.suffices_frequently'}.issubset(names):
    sys.exit("Missing comparison results.")
if len(names)!=len(set(names)):sys.exit('Duplicate theorem names')
audit=''.join('import '+f.stem+'\n' for f in files)+'import Lean.Util.CollectAxioms\n'
audit+="""
#print Twisted.Geo.roundLine
#print Twisted.Geo.nablaTwice
#print Twisted.Geo.riemann
#print Twisted.Geo.sectionalValues
#print Twisted.Geo.geometricQ
#print Twisted.Geo.geometricMean
#print Twisted.Geo.Koszul.curvature
#print Twisted.Geo.Koszul.values
#print Twisted.Geo.coefficient
#print Twisted.Geo.sectionMean
#check Twisted.Geo.round_moments
#print axioms Twisted.Geo.round_moments
#check Twisted.Geo.geometric_identity
#check Twisted.Geo.geometric_limit
#check Twisted.Geo.minimum_geometric
#check Twisted.Geo.riemann_eq
#check Twisted.Geo.Koszul.raisedDir_framePath_vec
#check Twisted.Geo.Koszul.physical_connection
#check Twisted.Geo.open_levels
#check Twisted.Geo.one_band
#check Twisted.Geo.suffices_frequently
#check Twisted.Geo.section_five
#check Twisted.Geo.coefficient_eq
#check Twisted.Geo.Koszul.graph_limit
#check Twisted.Geo.Koszul.fiber_limit
#check Twisted.Geo.Koszul.fiber_attained
#check Twisted.Geo.Koszul.firstCurvature_eq
#check Twisted.Geo.Koszul.dir_bracket
#check Twisted.Geo.round_comparison
#check Twisted.Geo.round_periods
#check Twisted.Geo.level_zero
#check Twisted.Geo.level_one
#check Twisted.Geo.level_neg_one
#check Twisted.Geo.standard_of_family
#check Twisted.Geo.frameVec_dir
#check Twisted.Geo.round_section
#check Twisted.Geo.minimum_attained
"""
audit+=(root/'checks/union.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+x for x in names))
for p,s in [(root/'ComparisonAudit.lean',audit),(root/'checks/comparison-theorems.txt','\n'.join(names)+'\n')]:
    if sys.argv[1:]==['--write']:p.write_text(s)
    elif not p.is_file() or p.read_text()!=s:sys.exit('Mismatch in '+p.name)
print(f'Comparison audit covers {len(names)} public theorems from {len(files)} modules.')

