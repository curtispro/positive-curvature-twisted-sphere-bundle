# Positive Sectional Curvature on CP² # C︦P︦² — A Lean 4 Formalization

**Curtis Pro** · California State University, Stanislaus · v11.0.0 · Lean 4.24.0 · [Proof guide](Proof-guide.md) · [Citation](CITATION.cff)

The principal theorem is [`Twisted.Incidence.SumModel.positiveSectionalCurvature`](SumPositive.lean). It has no hypotheses. For the explicit connected sum $\mathbb{CP}^2 \# \overline{\mathbb{CP}}{}^2$ obtained by radial inversion, the theorem supplies a smooth Riemannian metric $G$ and a single constant $m>0$. At every point and on every linearly independent real tangent pair $u,v$ it proves

$$
m \leq \frac{G_x(u,R_G(u,v)v)}
{G_x(u,u)G_x(v,v)-G_x(u,v)^2}.
$$

The numerator and denominator are separately positive. The theorem also gives existence and uniqueness of the Levi-Civita symbols in every chart.

## Reproduce the verification

From the root of a clean checkout or extracted source archive, run the following commands on Linux x86-64. The first run needs internet access to download Lean and the pinned Mathlib dependencies. Install Bash, Python 3.9 or newer, curl, git, tar, zstd, sha256sum and flock first if needed.

```bash
sha256sum --check --strict --quiet checks/SHA256SUMS
bash Run.sh
```

The default run builds every project module from source. The last line of a successful run reads `The connected-sum proof passed the statement, axiom and kernel checks.` See `.lake/verification.log` for the run and `.lake/short-logs/` for compiler output. With the dependencies already present, use `bash Run.sh --offline`. Use `STEP_JOBS=1 bash Run.sh` to reduce peak memory during compilation. The optional `--resume` flag reuses local object files that are at least as recent as their inputs. Use a clean extraction for independent verification.

## Changes in this edition

The theorem has the same statement as in [v10.0.0](https://github.com/curtispro/positive-curvature-twisted-sphere-bundle/releases/tag/v10.0.0). The proof of the theorem and its dependencies uses **2,550,267 fewer distinct subexpressions**, summed over the individual proof bodies. The axiom policy is unchanged.

| Measure | v10.0.0 | v11.0.0 | Change |
| --- | ---: | ---: | ---: |
| Subexpressions in reachable theorem proofs | 9,022,373 | 6,472,106 | −28.27% |
| Subexpressions including other reachable bodies | 9,204,149 | 6,653,771 | −27.71% |
| Lean source lines including comments and blank lines | 100,343 | 60,842 | −39.37% |
| Lean source files | 634 | 83 | |

- [Twisted/Radial.lean](Twisted/Radial.lean) defines `poly_close`. Lean's `grobner` tactic checks polynomial identities by reflection, with `ring` as a fallback. See the numerator identity in [Twisted/IntegralProof.lean](Twisted/IntegralProof.lean).
- [StepPole.lean](StepPole.lean), [FamPassMix.lean](FamPassMix.lean) and [FamRightReduction.lean](FamRightReduction.lean) assemble multilinear maps from existing linear maps. The pole tensor still evaluates to its original formula by `rfl`.
- [GeoKoszulGamma.lean](GeoKoszulGamma.lean) proves the linear exchange identity on the six strictly ordered index pairs and uses symmetry for the other ten. Shared finite case lemmas also shorten the frame and curvature matrix calculations.

### Reproduce the counts

From the verified v11 project, run `bash checks/Measure.sh`. To compare with a built v10 checkout, run `bash checks/Measure.sh /path/to/built-v10` from the same v11 project. Both runs use the same [Lean counter](checks/ProofSize.in). For all 82 modules in the v11 verification build, including proofs outside the main theorem’s dependencies, run `bash checks/Measure.sh --all`.

The default counter follows the main theorem’s dependencies with `Lean.CollectAxioms`. It counts structurally distinct `Expr` nodes in each reachable project proof, including auxiliary theorems, and adds the results. An expression shared by two proofs counts once in each. The combined count includes other reachable bodies such as definitions. Counts exclude external libraries.

[VERIFIED.txt](VERIFIED.txt) records the local kernel replay and comparisons. The intermediate “Compact” edition mentioned in that log was a working version between v10 and v11. The public version comparison above uses v10 directly.

The [Zenodo record for v10](https://doi.org/10.5281/zenodo.25641125) identifies the earlier release. Some intermediate results now share files, and several unused approaches remain only in v10. Imports of earlier intermediate files may need updating.

## Where to read the proof

- [SumPositive.lean](SumPositive.lean) gives the final pullback argument. [Verification.lean](Verification.lean) checks the coordinate, smooth, tangent, blow-up and connected-sum conclusions against explicit types.
- [Twisted/Target.lean](Twisted/Target.lean) and [Twisted/Standard.lean](Twisted/Standard.lean) give the coordinate definitions. [FamEndFrameRates.lean](FamEndFrameRates.lean) closes the uniform estimate used in [Twisted/Solution.lean](Twisted/Solution.lean).
- [IncidenceCharts.lean](IncidenceCharts.lean) and [SumQuotient.lean](SumQuotient.lean) construct the manifolds and diffeomorphisms. [TangentCoordinates.lean](TangentCoordinates.lean) contains the tangent curvature formula and the orientation calculation. [BlowUpMetric.lean](BlowUpMetric.lean) treats the incidence model.
- [checks/Bridge.lean](checks/Bridge.lean) proves that the curvature operator agrees with the Levi-Civita commutator in each valid pulled-back chart. [checks/Vacuity.lean](checks/Vacuity.lean) checks inhabitation, tangent dimension four, and existence of independent tangent pairs.

## Scope of the checks

The metric uses Mathlib's `Bundle.ContMDiffRiemannianMetric`. The project defines its own connected sum and curvature operator. Lean checks proofs relative to those definitions. Their geometric interpretation is a separate subject for mathematical review.

The pinned Mathlib revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The only permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. [KernelReplay.lean](checks/KernelReplay.lean) checks the project again over a fresh Mathlib environment using Lean's own kernel. Runtime implementations are listed separately. The isolated negative controls in [controls.py](checks/controls.py) require Lean to reject an extra hypothesis and a test axiom. The arithmetic cross-checks recompute the polynomial data in exact rational arithmetic.

The formalization and supporting scripts were developed with substantial assistance from OpenAI ChatGPT and Codex. The project is distributed under the [MIT License](LICENSE). External dependencies retain their own licenses.
