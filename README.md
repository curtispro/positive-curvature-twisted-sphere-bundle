# Positive Sectional Curvature on $\mathbb{C}\mathrm{P}^{2}$ # $\overline{\mathbb{C}\mathrm{P}}^{2}$ — A Lean 4 Formalization

**Curtis Pro** · California State University, Stanislaus  
TwistedLean v10 · Lean 4.24.0 · [Proof guide](Proof-guide.md) · [Verification workflow](https://github.com/curtispro/positive-curvature-twisted-sphere-bundle/actions/workflows/verify.yml)

The main Lean declaration is [`Twisted.Incidence.SumModel.positiveSectionalCurvature`](SumPositive.lean#L107-L132). Its statement has no hypotheses. For the explicit smooth connected-sum model of $\mathbb{CP}^2 \# \overline{\mathbb{CP}}{}^2$, it produces a smooth Riemannian metric $G$ and one real constant $m>0$. For each point $x$ and every linearly independent real tangent pair $u,v$, it proves

$$
 m \leq \frac{G_x(u,R_G(u,v)v)}
 {G_x(u,u)G_x(v,v)-G_x(u,v)^2}.
$$

It also establishes positivity of the numerator and denominator separately, and existence and uniqueness of the Levi-Civita symbols in each of the four charts.

## Reproduce the checks

Start in a clean checkout on Linux x86-64. The first run downloads the pinned toolchain and Mathlib dependencies. It requires Bash, Python 3, curl, git, tar, zstd, sha256sum and flock. The script writes a log in the project directory. Use `STEP_JOBS=2` to limit concurrency.

```bash
git clone https://github.com/curtispro/positive-curvature-twisted-sphere-bundle.git
cd positive-curvature-twisted-sphere-bundle
sha256sum --check --quiet checks/SHA256SUMS
STEP_JOBS=2 bash Run.sh
```

For a source archive, run the last two commands in the extracted project directory. The full build concludes with `The connected-sum proof passed the statement, axiom and kernel checks.` The default Lake target and `bash check.sh --source` cover only parts of this process.

After a successful build, inspect the main declaration and rerun its axiom check directly.

```bash
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
lake env lean --stdin <<'LEAN'
import SumPositive
#check @Twisted.Incidence.SumModel.positiveSectionalCurvature
#print axioms Twisted.Incidence.SumModel.positiveSectionalCurvature
LEAN
```

## What is formalized

* [SumQuotient.lean](SumQuotient.lean) defines the domain by removing a point from each of two copies of the complex projective plane and identifying their punctured affine charts by radial inversion. [SumRadialJacobian.lean](SumRadialJacobian.lean) and [SumInversionOrientation.lean](SumInversionOrientation.lean) describe the orientation calculation.
* [Twisted/Standard.lean](Twisted/Standard.lean) and [Twisted/Target.lean](Twisted/Target.lean) specify the coordinate statement. [Twisted/Solution.lean](Twisted/Solution.lean) proves it. [TangentConnection.lean](TangentConnection.lean) gives a uniform bound on the ruled surface.
* [SumAtlas.lean](SumAtlas.lean) identifies the connected sum with the ruled surface through the incidence surface. [SumPositive.lean](SumPositive.lean) pulls back the metric and proves the curvature comparison.
* The metric is a Mathlib `Bundle.ContMDiffRiemannianMetric`. The project defines its curvature operator in coordinates. [ConnectionAtlas.lean](ConnectionAtlas.lean) and [ConnectionCurvature.lean](ConnectionCurvature.lean) derive the Levi-Civita and commutator formulas. [SurfaceAudit.lean](SurfaceAudit.lean) states the expected conclusion separately, including the tangent spaces and the metric type.

Independent review is welcome, especially of the identification of the glued manifold and the relationship between the chart formula and geometric sectional curvature. Lean checks the statements against the definitions in this repository. The interpretation of those definitions is a separate mathematical question.

## Verification record

The pinned Mathlib commit is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The permitted axiom list is `propext`, `Classical.choice` and `Quot.sound`. [The surface log](checks/logs/v10-surface.txt) includes the final statement, axiom lists, and replay results. [The construction log](checks/logs/v10-release.txt) records the coordinate stage. [Negative controls](checks/logs/v10-negative-control.txt) demonstrate two intentional failures of the audit.

[KernelReplay.lean](checks/KernelReplay.lean) replays 15,596 project declarations across 614 imported project modules over Mathlib, including 10,804 theorem declarations. It reports five compiler-generated runtime implementations separately. This check reuses Lean’s kernel in a fresh environment. These counts refer to the import of `SumPositive`, including declarations unused by the final theorem.

Two supplementary checks are available after the full build. [Vacuity.lean](checks/Vacuity.lean) shows that the space is inhabited and every tangent space has dimension four and contains linearly independent pairs. [Bridge.lean](checks/Bridge.lean) checks the curvature identity in every valid pulled-back chart for arbitrary Levi-Civita symbols of the pulled-back metric.

```bash
export PATH="$PWD/.lean-runtime/lean-4.24.0-linux/bin:$HOME/.elan/bin:$PATH"
lake env lean --stdin < checks/Vacuity.lean
lake env lean --stdin < checks/Bridge.lean
```

## Citation and contributions

See [CITATION.cff](CITATION.cff) and identify the release or commit you used. The formalization and verification scripts were developed with substantial assistance from OpenAI ChatGPT and Codex. Please report reproducibility problems with the commit, operating system, Lean version and relevant log excerpt.

## License

The Lean project, supporting scripts and included documentation are available under the [MIT License](LICENSE). External dependencies retain their own licenses.
