"""Reconstruct the list of new public theorem names and their dependency audit."""
import re, sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
files=sorted(root.glob('Fam*.lean'))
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
focus=['Twisted.FamCollar.atlas_reference', 'Twisted.RoundAtlas.core_sec_family', 'Twisted.Weighted.weighted_loss', 'Twisted.Weighted.Graph.fifteen', 'Twisted.Weighted.Graph.compare', 'Twisted.Weighted.Probe.regular_calculation', 'Twisted.Schedule.Spin.Realization.sufficient', 'Twisted.Schedule.Spin.preparation', 'Twisted.Schedule.Spin.selection', 'Twisted.Schedule.Spin.physical_selection', 'Twisted.Schedule.Spin.tilt_inverse', 'Twisted.Schedule.Spin.chosen', 'Twisted.Schedule.Spin.FrameChecks.stationary', 'Twisted.Schedule.Spin.Checks.end_margin', 'Twisted.Schedule.Spin.standard_of_remaining', 'Twisted.Schedule.Spin.Adaptive.Active.kernel', 'Twisted.Schedule.Spin.Adaptive.Active.variation', 'Twisted.Schedule.Spin.Adaptive.Active.core', 'Twisted.Glide.Mix.augmented', 'Twisted.Glide.Mix.extra_variation', 'Twisted.Schedule.Spin.Plan.tiltEnds', 'Twisted.Schedule.Spin.reduced', 'Twisted.Schedule.Spin.adaptive', 'Twisted.Schedule.Spin.Adaptive.converges', 'Twisted.Schedule.Spin.Plan.strict_shift', 'Twisted.Schedule.Spin.Normal.selected', 'Twisted.Glide.quarter_kernel', 'Twisted.Glide.quarter_limit', 'Twisted.Schedule.Spin.controlled_series', 'Twisted.Schedule.Spin.Plan.glue_smooth', 'Twisted.Glide.Gluing.first_kernel', 'Twisted.Glide.cartan_alpha', 'Twisted.Schedule.Spin.Plan.kFirst_kernel', 'Twisted.Glide.Clock.inv_smooth', 'Twisted.Glide.flow_smooth', 'Twisted.Glide.flow_add', 'Twisted.Glide.returns', 'Twisted.Glide.resonance', 'Twisted.Glide.contact', 'Twisted.Glide.regular_atlas', 'Twisted.Glide.moving', 'Twisted.Glide.compatible', 'Twisted.FamCollar.flat_locus', 'Twisted.RoundAtlas.metric', 'Twisted.RoundAtlas.flattened_metric', 'Twisted.Schedule.family', 'Twisted.Return7.Mode.second']
focus += ['Twisted.Schedule.Spin.Adaptive.Active.estimated','Twisted.Actual.kills_eventual','Twisted.TiltBound.collar','Twisted.Metric10.CoreBack.uniform','Twisted.TiltBound.standard_of_estimates','Twisted.Actual.read_eventual']
focus += ['Twisted.TiltBound.standard_of_ends','Twisted.Inward.stable','Twisted.Inward.Point.upper','Twisted.Inward.Point.Jet.component','Twisted.Atlas.Moving.curvature']
focus += ['Twisted.Inward.uniform_back','Twisted.Inward.axial','Twisted.Inward.standard_of_ordinary','Twisted.Metric10.PolarRows.ordinary','Twisted.Inward.ordinary_transfer','Twisted.Inward.ordinary_bound','Twisted.Inward.existence']
if not set(focus).issubset(names):sys.exit('Missing results '+repr(set(focus)-set(names)))
if len(names)!=len(set(names)):sys.exit('Duplicate theorem names')
audit=''.join('import '+f.stem+'\n' for f in files)+'import Lean.Util.CollectAxioms\n'
audit+=''.join('#check '+x+'\n' for x in focus)
audit+='#print axioms Twisted.Glide.compatible\n'
audit+=(root/'checks/union.in').read_text().replace('PROOF_NAMES',',\n    '.join(chr(96)*2+x for x in names))
for p,s in [(root/'PerturbationAudit.lean',audit),(root/'checks/family-theorems.txt','\n'.join(names)+'\n')]:
    if sys.argv[1:]==['--write']:p.write_text(s)
    elif not p.is_file() or p.read_text()!=s:sys.exit('Mismatch in '+p.name)
print(f'Family audit covers {len(names)} public theorems from {len(files)} modules.')

