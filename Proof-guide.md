# Reading the proof

Start with `Twisted.Incidence.SumModel.positiveSectionalCurvature` in [SumPositive.lean](SumPositive.lean). The order of the quantifiers matters. Lean supplies one smooth metric and one constant $m>0$ before quantifying over points and independent tangent pairs. The theorem has no hypotheses.

## How the metric is chosen

[Twisted/Standard.lean](Twisted/Standard.lean) defines `Twisted.Atlas.StandardTarget`. A single tensor must be smooth and positive definite in all four affine charts, transform correctly on overlaps, and give positive squared area and sectional curvature on every independent pair. [Twisted/Target.lean](Twisted/Target.lean) defines the perturbation $g+s h_1+s^2 h_2$.

[Twisted/Solution.lean](Twisted/Solution.lean) obtains the coordinate theorem from `Inward.existence`. To check where its last hypothesis disappears, read the end of [FamEndFrameRates.lean](FamEndFrameRates.lean). The intermediate theorem `standard_of_ordinary` requires a uniform first-variation estimate. The proof of `standard_target` applies it to `ordinary_bound`, which derives that estimate in the actual end frame.

## What happens as the flattening width shrinks?

Pointwise bounds at regular orbits alone would leave a gap near each singular orbit. Let $x$ be the inward distance, $W$ the flattening weight, $B$ the adjusted background form, and $H$ the first-variation matrix. Indices start at zero.

| Estimate | Where to check it |
| --- | --- |
| On both regular end strips, $B(v,v)\geq \mathrm{mass}(x,W,v)/104$ for all sufficiently large indices | `uniform_back` in [FamEndFrameRates.lean](FamEndFrameRates.lean) |
| $\lvert H_{ij}\rvert\leq C$ for every entry and $\lvert H_{ij}\rvert\leq Cx$ for $i,j\geq 2$ | `Ordinary` in [FamCoreBackContinuous.lean](FamCoreBackContinuous.lean) and `ordinary_bound` in [FamEndFrameRates.lean](FamEndFrameRates.lean) |
| $\lvert H_{ij}\rvert\leq Cx^3W$ for $i,j\geq 4$, with a uniform bound on the fixed-plane second coefficient | `Axial` and `axial` in [FamPassStationary.lean](FamPassStationary.lean) |
| At the singular orbits, a coframe estimate with a frequency threshold independent of the cutoff width | `Metric10.CoreBack.uniform` in [FamCoreBackContinuous.lean](FamCoreBackContinuous.lean) |

The factor $W$ matters because [Section4.lean](Section4.lean) defines the comparison form by

$$
\mathrm{mass}(x,W,v)=v_0^2+v_1^2+x^2(v_2^2+v_3^2)+x^2Wv_4^2.
$$

Thus $1/104$ is a comparison coefficient for a degenerating form. The final sectional lower bound $m$ comes from a separate compactness argument. In [FamEndFrameRates.lean](FamEndFrameRates.lean), `all_ends` combines the regular end estimates. Then `assembly` fixes the overlap radius, combines the estimates with the middle band and the cores, and chooses the perturbation data.

## Which manifold carries the metric?

[IncidenceCharts.lean](IncidenceCharts.lean) identifies the ruled surface with the incidence surface of pairs $([X:Y:Z],[A:B])$ satisfying $XB=YA$. The maps `exceptional` and `offCenter` identify the exceptional fiber with the projective line and the complement with the punctured projective plane.

[SumQuotient.lean](SumQuotient.lean) constructs the connected sum separately. Each projective plane has $[0:0:1]$ removed. On the punctured affine charts the gluing sends $(r,s)$ to $(r,s)/(|r|^2+|s|^2)$. The real Jacobian determinant is $-(|r|^2+|s|^2)^{-4}$ by `radial_jacobian` in [TangentCoordinates.lean](TangentCoordinates.lean). The map `twistedDiffeomorph` identifies this radial quotient with the ruled surface through the incidence surface.

## How to check the curvature convention

1. In [TangentCoordinates.lean](TangentCoordinates.lean), `LC.canonical` and `LC.unique` characterize the Levi-Civita symbols. The theorem `LC.section_eq` compares the coordinate formula with the covariant derivative commutator, including its sign and area normalization.
2. In the same file, `tangentRiemann_in_chart` checks the tangent operator in every valid chart. Theorems `tangentValues_compact` and `positiveSectionalCurvature_uniform` give an attained positive minimum for the chosen metric.
3. In [SumPositive.lean](SumPositive.lean), `pullMetric` constructs the smooth pullback. Theorems `sumCoeffs_pull` and `sumRiemann_pull` compare its coefficients and curvature operator with those on the ruled surface.

The project defines its curvature operator on Mathlib tangent spaces. [checks/Bridge.lean](checks/Bridge.lean) checks the commutator comparison on the connected sum in every valid pulled-back chart. [checks/Vacuity.lean](checks/Vacuity.lean) checks inhabitation, real tangent dimension four, and existence of independent pairs at every point.
