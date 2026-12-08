/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hyperbolic Collar, Hexagon, Quadrilateral, and Arch Definitions

Pure-Mathlib real-analytic definitions supporting Lemma 2.1 (`lem:simple-arc`),
Proposition 4.1 (`prop:bers-pants`), Lemma 4.2 (`lem:collar-geom`), Lemma 4.4 (`lem:elem-collar`),
Lemma 5.1 (`lem:lift`), and Theorem 1.4 (`thm:repulsion`):
- Elementary inverse hyperbolic functions `arcoshR`, `arsinhR`, `artanhR`;
- Standard Collar Lemma half-width `collarWidth` and sub-collar half-width `subCollarWidth`;
- Right-angled hyperbolic hexagon orthogeodesic lengths and sinh-renormalized lengths
  for Case A (distinct cuffs) and Case B (same cuff), together with their exact cusp limits;
- Elementary collar convexity functions `collarConvexFn`, `collarNegBoundFn`, `collarOptFn`;
- Hyperbolic quadrilateral length, derivative coefficient, and crossing-angle inversion functions;
- Hyperbolic-cosine arch twist integrand, arch radial cost, and competitor radial cost;
- Finite-boundary footpoint intersection and upper-half-plane unit-speed Killing field;
- Explicit non-vacuous structural envelopes `BersPantsChartData` and `ArchRepulsionSystem`.
-/

@[expose] public section

namespace Earthquake079A

/-! ### 1. Inverse Hyperbolic and Collar Half-Width Functions -/

/-- Closed-form inverse hyperbolic cosine `arccosh(y) = log(y + √(y² - 1))` for `y ≥ 1`. -/
noncomputable def arcoshR (y : ℝ) : ℝ :=
  Real.log (y + Real.sqrt (y ^ 2 - 1))

/-- Closed-form inverse hyperbolic sine `arcsinh(y) = log(y + √(y² + 1))`. -/
noncomputable def arsinhR (y : ℝ) : ℝ :=
  Real.log (y + Real.sqrt (y ^ 2 + 1))

/-- Closed-form inverse hyperbolic tangent `arctanh(y) = (1 / 2) log((1 + y) / (1 - y))`. -/
noncomputable def artanhR (y : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + y) / (1 - y))

/-- Standard Collar Lemma half-width `w(ℓ) = arcsinh(csch(ℓ/2))`. -/
noncomputable def collarWidth (l : ℝ) : ℝ :=
  arsinhR (1 / Real.sinh (l / 2))

/-- Sub-collar half-width `w_*(ℓ) = arcsinh(1 / (2 sinh(ℓ/2)))` from Appendix A. -/
noncomputable def subCollarWidth (l : ℝ) : ℝ :=
  arsinhR (1 / (2 * Real.sinh (l / 2)))

/-! ### 2. Immersed Pair-of-Pants Hexagon Formulas (Lemma 2.1) -/

/-- Case A (`α_a ≠ α_b`): hyperbolic cosine of the orthogeodesic length `d_⊥(ρ)`
in a right-angled hexagon with cuff lengths `(ℓ_a, ℓ_b, L)`. -/
noncomputable def hypHexCaseACosh (la lb L : ℝ) : ℝ :=
  (Real.cosh (L / 2) + Real.cosh (la / 2) * Real.cosh (lb / 2)) /
    (Real.sinh (la / 2) * Real.sinh (lb / 2))

/-- Case A (`α_a ≠ α_b`): exact orthogeodesic length `d_⊥(ρ)`. -/
noncomputable def hypHexCaseAOrth (la lb L : ℝ) : ℝ :=
  arcoshR (hypHexCaseACosh la lb L)

/-- Case A (`α_a ≠ α_b`): sinh-renormalized length
`h̃_z(ρ) = d_⊥(ρ) - log(1 / sinh(ℓ_a/2)) - log(1 / sinh(ℓ_b/2))`. -/
noncomputable def hypHexCaseARenorm (la lb L : ℝ) : ℝ :=
  hypHexCaseAOrth la lb L - Real.log (1 / Real.sinh (la / 2)) - Real.log (1 / Real.sinh (lb / 2))

/-- Case A cusp limit `h_X(ρ) = 2 log(2 cosh(L/4))`. -/
noncomputable def cuspLenCaseA (L : ℝ) : ℝ :=
  2 * Real.log (2 * Real.cosh (L / 4))

/-- Case B (`α_a = α_b = α`): auxiliary positive quantity
`Q = cosh²(L_1/2) + cosh²(L_2/2) + 2 cosh(L_1/2) cosh(L_2/2) cosh(ℓ/2)`. -/
noncomputable def hypHexCaseBQ (l L1 L2 : ℝ) : ℝ :=
  Real.cosh (L1 / 2) ^ 2 + Real.cosh (L2 / 2) ^ 2 +
    2 * Real.cosh (L1 / 2) * Real.cosh (L2 / 2) * Real.cosh (l / 2)

/-- Case B (`α_a = α_b = α`): hyperbolic cosine `cosh d_⊥(ρ) = 1 + 2Q / sinh²(ℓ/2)`. -/
noncomputable def hypHexCaseBCosh (l L1 L2 : ℝ) : ℝ :=
  1 + 2 * hypHexCaseBQ l L1 L2 / Real.sinh (l / 2) ^ 2

/-- Case B (`α_a = α_b = α`): exact orthogeodesic length `d_⊥(ρ)`. -/
noncomputable def hypHexCaseBOrth (l L1 L2 : ℝ) : ℝ :=
  arcoshR (hypHexCaseBCosh l L1 L2)

/-- Case B (`α_a = α_b = α`): sinh-renormalized length `h̃_z(ρ) = d_⊥(ρ) - 2 log(1 / sinh(ℓ/2))`. -/
noncomputable def hypHexCaseBRenorm (l L1 L2 : ℝ) : ℝ :=
  hypHexCaseBOrth l L1 L2 - 2 * Real.log (1 / Real.sinh (l / 2))

/-- Case B cusp limit `h_X(ρ) = 2 log(2 cosh(L_1/2) + 2 cosh(L_2/2))`. -/
noncomputable def cuspLenCaseB (L1 L2 : ℝ) : ℝ :=
  2 * Real.log (2 * Real.cosh (L1 / 2) + 2 * Real.cosh (L2 / 2))

/-- Case B exact variation `dQ` under cuff-length derivatives `(dL_1, dL_2)` at fixed `ℓ`. -/
noncomputable def hypHexCaseBdQ (l L1 L2 dL1 dL2 : ℝ) : ℝ :=
  (Real.cosh (L1 / 2) + Real.cosh (L2 / 2) * Real.cosh (l / 2)) * Real.sinh (L1 / 2) * dL1 +
    (Real.cosh (L2 / 2) + Real.cosh (L1 / 2) * Real.cosh (l / 2)) * Real.sinh (L2 / 2) * dL2

/-! ### 3. Elementary Collar Convexity and Angle-Optimization Functions (Lemma 4.4) -/

/-- Collar convexity excess `f(u) = 2 log cosh(u/2) - u tanh(u/2) + 2`. -/
noncomputable def collarConvexFn (u : ℝ) : ℝ :=
  2 * Real.log (Real.cosh (u / 2)) - u * Real.tanh (u / 2) + 2

/-- Negative-twist angle bound `h(u) = 1 + (2 - u/2) tanh(u/2)`. -/
noncomputable def collarNegBoundFn (u : ℝ) : ℝ :=
  1 + (2 - u / 2) * Real.tanh (u / 2)

/-- Angle-optimization objective `Φ_L(u) = (2L + 2 log cosh(u/2)) / tanh(u/2)`. -/
noncomputable def collarOptFn (L u : ℝ) : ℝ :=
  (2 * L + 2 * Real.log (Real.cosh (u / 2))) / Real.tanh (u / 2)

/-! ### 4. Hyperbolic Quadrilateral Inversion and Derivative Coefficient (Lemma 4.2 & Appendix A) -/

/-- Exact hyperbolic cosine of the shifted crossing-arc length
`cosh ℓ_j = (cosh d - tanh x tanh y) cosh x cosh y`. -/
noncomputable def quadCoshLen (d x y : ℝ) : ℝ :=
  (Real.cosh d - Real.tanh x * Real.tanh y) * Real.cosh x * Real.cosh y

/-- Exact shifted crossing-arc length `ℓ_j = arccosh(quadCoshLen d x y)`. -/
noncomputable def quadLen (d x y : ℝ) : ℝ :=
  arcoshR (quadCoshLen d x y)

/-- Exact first-variation coefficient `c_j = sinh d cosh x cosh y / sinh ℓ_j`. -/
noncomputable def quadDerivCoeff (d x y : ℝ) : ℝ :=
  Real.sinh d * Real.cosh x * Real.cosh y / Real.sinh (quadLen d x y)

/-- First factor `A(x, y) = (tanh x - tanh y / cosh d) / (1 - tanh x tanh y / cosh d)` of `cos θ`. -/
noncomputable def quadCosFactorA (d x y : ℝ) : ℝ :=
  (Real.tanh x - Real.tanh y / Real.cosh d) /
    (1 - Real.tanh x * Real.tanh y / Real.cosh d)

/-- Exact crossing-angle cosine `cos θ = A(x, y) coth ℓ_j`. -/
noncomputable def quadCosAngle (d x y : ℝ) : ℝ :=
  quadCosFactorA d x y * (Real.cosh (quadLen d x y) / Real.sinh (quadLen d x y))

/-! ### 5. Hyperbolic-Cosine Arch Integrals and Footpoint Cancellation (Theorem 1.4 & Appendix B) -/

/-- Arch twist integrand `(u tanh(u/2) - 2) / (2 δ cosh(u/2))` along `ℓ̃(u) = δ cosh(u/2)`. -/
noncomputable def archTwistIntegrand (delta u : ℝ) : ℝ :=
  (u * Real.tanh (u / 2) - 2) / (2 * delta * Real.cosh (u / 2))

/-- Arch top shear parameter `u_*(δ) = log(4 log(2/δ))`. -/
noncomputable def archUStar (delta : ℝ) : ℝ :=
  Real.log (4 * Real.log (2 / delta))

/-- Arch entry height `ℓ_*(δ) = δ cosh(u_*(δ)/2)`. -/
noncomputable def archLStar (delta : ℝ) : ℝ :=
  delta * Real.cosh (archUStar delta / 2)

/-- Two-leg arch radial cost `4 δ log(2/δ) sinh(u_*(δ)/2)`. -/
noncomputable def archRadialCost (delta : ℝ) : ℝ :=
  4 * delta * Real.log (2 / delta) * Real.sinh (archUStar delta / 2)

/-- Two-leg competitor radial lower bound
`4 ℓ_* log(2/ℓ_*) + 2 ℓ_* log(log(2/ℓ_*)) + 6 ℓ_*`. -/
noncomputable def competitorRadialLower (delta : ℝ) : ℝ :=
  4 * archLStar delta * Real.log (2 / archLStar delta) +
    2 * archLStar delta * Real.log (Real.log (2 / archLStar delta)) +
    6 * archLStar delta

/-- Orthogonal-circle intersection coordinate `x_int = 2 R² m / (R² - a² + m²)` on `{|z| = R}`
(Appendix B, Item 1). -/
noncomputable def footpointCircleInt (R a m : ℝ) : ℝ :=
  2 * R ^ 2 * m / (R ^ 2 - a ^ 2 + m ^ 2)

/-- Unit-speed upper-half-plane Killing field `V_{a,b}(x) = (x - a)(b - x) / (b - a)`
(Appendix B, Item 2). -/
noncomputable def killingField (a b x : ℝ) : ℝ :=
  (x - a) * (b - x) / (b - a)

/-! ### 6. Explicit Non-Vacuous Structural Envelopes for Bers Charts and Arch Repulsion -/

/-- Structural envelope for Bers-adapted pants comparison (Proposition 4.1) and constant-height
lifting (Lemma 5.1) over a small cuff-length range `0 < ℓ ≤ ℓ_0`. -/
structure BersPantsChartData where
  /-- Index type of complementary curves in `S \ α`. -/
  Curve : Type
  /-- Cuff threshold `ℓ_0 ∈ (0, 1/10]`. -/
  l0 : ℝ
  /-- Comparison constants `C_3, C_3', C_3'' > 0`. -/
  C3 : ℝ
  C3' : ℝ
  C3'' : ℝ
  l0_pos : 0 < l0
  l0_le : l0 ≤ 1 / 10
  C3_pos : 0 < C3
  C3'_pos : 0 < C3'
  C3''_pos : 0 < C3''
  small_quad : 2 * (C3 + C3'') * l0 ^ 2 ≤ 1 / 4
  /-- Bordered length `ℓ_β(z)` and cusped limit length `ℓ_β(X)`. -/
  lenZ : ℝ → Curve → ℝ
  lenX : Curve → ℝ
  /-- Directional variations `dℓ_β(z)(ŵ_0)` and `dℓ_β(X)(w_0)`. -/
  dLenZ : ℝ → Curve → ℝ
  dLenX : Curve → ℝ
  /-- Intrinsic and bordered Thurston norms `M_X, M_z ≥ 0`. -/
  normX : ℝ
  normZ : ℝ
  normX_nonneg : 0 ≤ normX
  normZ_nonneg : 0 ≤ normZ
  lenZ_pos : ∀ l β, 0 < l → l ≤ l0 → 0 < lenZ l β
  lenX_pos : ∀ β, 0 < lenX β
  /-- (E1) Multiplicative length comparison `|log(ℓ_β(z)/ℓ_β(X))| ≤ C_3 ℓ²`. -/
  e1_bound : ∀ l β, 0 < l → l ≤ l0 → |Real.log (lenZ l β / lenX β)| ≤ C3 * l ^ 2
  /-- (E3) Variation comparison `|dℓ_β(z) - dℓ_β(X)| ≤ C_3'' ℓ² ℓ_β(X) M_X`. -/
  e3_bound : ∀ l β, 0 < l → l ≤ l0 →
    |dLenZ l β - dLenX β| ≤ C3'' * l ^ 2 * lenX β * normX
  /-- Exact characterizations of `M_X` and `M_z` as closed-curve suprema. -/
  dLenX_le : ∀ β, dLenX β ≤ lenX β * normX
  dLenZ_le : ∀ l β, 0 < l → l ≤ l0 → dLenZ l β ≤ lenZ l β * normZ
  normX_le_of : ∀ M : ℝ, 0 ≤ M → (∀ β, dLenX β ≤ lenX β * M) → normX ≤ M
  normZ_le_of : ∀ l M : ℝ, 0 < l → l ≤ l0 → 0 ≤ M →
    (∀ β, dLenZ l β ≤ lenZ l β * M) → normZ ≤ M

/-- Structural envelope for the hyperbolic-cosine arch shortening construction (Theorem 1.4):
captures the interior approximant length `approxLen δ` and interior hyperbolic-cosine arch
replacement length `archTotalLen δ` obeying the Step 1–3 radial and `H_eff` bounds. -/
structure ArchShorteningData where
  /-- Length of the interior approximant `γ_ζ(δ)`. -/
  approxLen : ℝ → ℝ
  /-- Length of the interior hyperbolic-cosine arch replacement `γ̂_δ`. -/
  archTotalLen : ℝ → ℝ
  /-- Scale threshold `δ_0 > 0`. -/
  delta0 : ℝ
  delta0_pos : 0 < delta0
  delta0_le : delta0 ≤ 1 / 1000
  /-- `o(ℓ_*)` error constant `C_err ≥ 0` on `δ`-scale terms (`C_err · δ = o(ℓ_*)`). -/
  errConst : ℝ
  errConst_nonneg : 0 ≤ errConst
  /-- Net arch-minus-approximant bound combining radial cost, `0.08 ℓ_*` `H_eff` slack,
  and `O(δ)` remainder:
  `L_e(γ̂_δ) - L_e(γ_ζ) ≤ (archRadialCost δ - competitorRadialLower δ) + (8 / 100) * archLStar δ + C_err * δ`. -/
  arch_minus_approx : ∀ δ, 0 < δ → δ ≤ delta0 →
    archTotalLen δ - approxLen δ ≤
      (archRadialCost δ - competitorRadialLower δ) +
        (8 / 100) * archLStar δ + errConst * δ

end Earthquake079A
