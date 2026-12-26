"""These tests run in isolated Lean processes and never create imported modules."""
from pathlib import Path
import subprocess

def check(source, expected, *, accept):
    result = subprocess.run(['lean', '-j', '2', '-s', '65536', '--stdin'],
                            input=source, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if (result.returncode == 0) != accept or any(msg not in result.stdout for msg in expected):
        raise SystemExit('Unexpected audit result\n' + result.stdout)
    print(result.stdout.rstrip() if accept else 'Expected rejection confirmed: ' + ', '.join(expected))

roots = ['verifiedTwistedCoordinateGoal', 'verifiedSmoothMetric', 'verifiedTangentMetric',
         'verifiedBlowUpMetric', 'verifiedConnectedSum', 'ReleaseSanity.allCharts',
         'ReleaseSanity.occupied', 'ReleaseSanity.dimensions',
         'ReleaseSanity.allTangentPairs', 'ReleaseSanity.sanity']
header = 'import Verification\nimport Lean.Util.CollectAxioms\n'
for template in ['axioms', 'union']:
    rules = Path('checks', template+'.in').read_text()
    names = ', '.join('``' + n for n in roots)
    check(header + rules.replace('PROOF_NAMES', names),
          [f'Axiom audit passed for {len(roots)} declarations.'], accept=True)

# Force both kinds of failure in a disposable input stream.
untrusted = '''
example : Twisted.Atlas.StandardTarget := @Twisted.Inward.standard_of_ordinary
axiom testOnlyUntrustedInput : True
theorem shouldBeRejected : True := testOnlyUntrustedInput
'''
rules = Path('checks/axioms.in').read_text()
check(header + untrusted + rules.replace('PROOF_NAMES', '``shouldBeRejected'),
      ['Type mismatch', 'Twisted.Inward.standard_of_ordinary',
       'Rejected dependency testOnlyUntrustedInput in shouldBeRejected'], accept=False)
