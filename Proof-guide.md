# Reading the proof

## Which metric is being tested?

The original coordinate statement is `Twisted.Atlas.StandardTarget`. It asks for one smooth tensor in four complex affine charts, compatible under the differentials of the two transitions. Its matrices must be positive definite at every point. It calculates the inverse in each chart and takes the two actual Fréchet derivatives required in the curvature formula. Both the squared area and the sectional curvature must be strictly positive on each real linearly independent pair.

The proof uses the family's second-order perturbation $g+s h_1+s^2 h_2$. The index, auxiliary parameters and final small perturbation are chosen inside the existence proof. No input certificate of positive curvature, gluing compatibility, convergence or uniform bounds is required from the user.

Start at `Twisted/Solution.lean`. The path to the construction runs through `FamRayConclusion.lean`, `FamPassOrdinaryResult.lean` and `FamRayAssembly.lean`. In the last of these, `standard_of_ordinary` still has a hypothesis. The theorem `ordinary_bound` supplies its proof. The older `FamGap.lean` records an earlier sufficient condition. The final theorem does not take that condition as a premise.

## Why the ends matter

When the flattening width shrinks, strict inequalities at individual regular orbits do not give the bound needed near a singular orbit. The proof uses a common neighborhood at each end and retains the powers of distance and the flattening weight. Write $x$ for the inward distance, $W$ for the weight, $B$ for the adjusted background form in the end frame, and $H$ for the first-order matrix.

| Estimate | Where Lean proves it |
| --- | --- |
| $B(v,v)\geq \mathrm{mass}(x,W,v)/104$ on both regular end strips, at every sufficiently large common index | `FamEndFrameUniform.lean`, theorem `uniform_back`. The definition of mass carries the degenerating weights. The number $1/104$ is a comparison coefficient. |
| $\lvert H_{ij}\rvert\leq C$ for all entries and $\lvert H_{ij}\rvert\leq Cx$ when $i,j\geq 2$ in the zero-based indexing | `FamPolarRowsEstimate.lean`, `FamPolarRowsResult.lean` and `FamPassOrdinaryBounds.lean` |
| $\lvert H_{ij}\rvert\leq C x^3 W$ for the two weak directions $i,j\geq 4$, and a uniform bound on the fixed-plane second coefficient | `FamRayAxial.lean` and `FamRayBounds.lean` |
| The two singular orbits themselves | `FamCoreRowResult.lean` and `FamCoreBackResult.lean` |

The stronger estimate keeps the factor $W$ as it tends to zero. The proof derives these inequalities from the actual moving frame and the physical first tensor. It uses the same family for the estimates on the middle band and on the cores. In `FamRayAssembly.lean`, the radius of the overlap, the lower bound and the upper bounds are chosen before selecting the final sequence of perturbations.

The earlier round calculation in `GeoConclusion.lean` supplies the two period bounds near $m=0,\pm1$. The return map and first tensor are constructed in the family modules, including `FamChosen.lean`. The pointwise comparisons of Taylor coefficients in `FamPassSamples.lean` are applied to moving labels. Fifteen values determine the degree-two polynomial in four plane variables. The proof then estimates the whole polynomial, including the loss from minimizing over the plane.

## How the surface is identified

The base change is $z\mapsto1/z$ and multiplies the ordinary affine fiber coordinate by $z$. The other fiber chart uses the reciprocal. Thus the clutching rotation on the unit equator makes one turn.

The incidence surface consists of pairs $([X:Y:Z],[A:B])$ satisfying $XB=YA$. The map in `IncidenceCharts.lean` uses the following representatives.

| Base | Ordinary fiber | Reciprocal fiber |
| --- | --- | --- |
| $[1:z]$ | $[w:zw:1]$ | $[1:z:w]$ |
| $[z:1]$ | $[zw:w:1]$ | $[z:1:w]$ |

The projective points use Mathlib's projectivization. The comparison uses the quotient topology and the affine ratio charts. `IncidenceBlowDown.lean` identifies the exceptional fiber with the projective line and proves the projection is a homeomorphism away from the center.

The connected-sum model is defined independently in `SumQuotient.lean`. Remove $[0:0:1]$ from each copy of the projective plane. On the common punctured affine four-space identify $(r,s)$ with $(r,s)/(|r|^2+|s|^2)$. This map fixes the unit sphere, interchanges its inside and outside and has real determinant $-(|r|^2+|s|^2)^{-4}$. The second piece carries the opposite orientation. `SumAtlas.lean` uses the projective charts of each punctured piece to prove the diffeomorphism in both directions. The formalization uses this explicit construction of the connected sum. It does not require a general classification theorem for four-manifolds.

## How to check the curvature interpretation

1. `ConnectionAtlas.lean` characterizes the Christoffel symbols by the metric and torsion identities. It proves uniqueness, differentiability for fixed inputs, and the two covariant derivative identities for vector fields.
2. `ConnectionCurvature.lean` computes $R(u,v)v$ by iterating covariant derivatives on commuting constant extensions. Theorem `section_eq` gives the sign and normalization in the original statement.
3. `TangentConnection.lean` checks the resulting tangent operator in every chart. `TangentRange.lean` obtains compactness of the full set of sectional values. This gives an attained minimum that is strictly positive.
4. `SumMetric.lean` constructs the smooth pullback by the explicit diffeomorphism. In `SumPositive.lean`, `sumCoeffs_pull` recovers the coefficients from the pulled-back metric. The calculation of `sumRiemann` uses those coefficients, and `sumRiemann_pull` proves agreement with the tangent operator on the ruled surface.

The precise formal statement uses the project's curvature construction on Mathlib tangent spaces. It does not rely on a separate library definition of sectional curvature. The archive is intended to permit review of both the mathematical definitions and the proofs.
