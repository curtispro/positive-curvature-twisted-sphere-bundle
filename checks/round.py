"""Reconstruct the list of new public theorem names and their dependency audit."""
import re, sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
files=sorted(root.glob('Step*.lean'))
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
if not {'Twisted.First9.round_variation_and_moments','Twisted.First9.all_small',
    'Twisted.First9.level_zero','Twisted.First9.level_one','Twisted.First9.level_neg_one',
    'Twisted.First9.h₁_variation','Twisted.First9.Comparison.means',
    'Twisted.First9.Comparison.standard','Twisted.First9.periodMean_eq_total_raw'}.issubset(names):
    sys.exit('Review missing round results')
if len(names)!=len(set(names)):sys.exit('Duplicate theorem names')
audit=''.join('import '+f.stem+'\n' for f in files)+'import Lean.Util.CollectAxioms\n'
audit+="""
#check Twisted.First9.round_variation_and_moments
#check Twisted.First9.all_small
#check Twisted.First9.explicit_sequence
#print axioms Twisted.First9.explicit_sequence
#print Twisted.First9.gaugeMoment
#print Twisted.First9.Comparison
#print axioms Twisted.First9.round_variation_and_moments
#print axioms Twisted.First9.all_small
#print axioms Twisted.First9.level_zero
#print axioms Twisted.First9.level_one
#print axioms Twisted.First9.level_neg_one
#print axioms Twisted.First9.Comparison.means
"""
audit+=(root/'checks/union.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+x for x in names))
for p,s in [(root/'RoundAudit.lean',audit),(root/'checks/round-theorems.txt','\n'.join(names)+'\n')]:
    if sys.argv[1:]==['--write']:p.write_text(s)
    elif not p.is_file() or p.read_text()!=s:sys.exit('Mismatch in '+p.name)
print(f'Round audit covers {len(names)} public theorems from {len(files)} modules.')

