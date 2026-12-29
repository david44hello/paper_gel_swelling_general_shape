-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Ring

/-!
# Core Definitions

Three-Dimensional Variational Laws of Polymer-Gel Swelling, Osmotic Actuation,
and Coupled Poroelastic Relaxation.

All public definitions and interface types used by the formalized statements of
Theorems 1–5 and Corollary 1 live in this file. Named classical external analytic
inputs (Reshetnyak–Liouville, Faber–Krahn, Pólya, Ball null-Lagrangian,
Müller–Spector change of variables, Hardy–Littlewood–Pólya 1D Poincaré,
Reshetnyak–Dain trace-free Korn, Rellich–Kondrachov compactness, Lax–Milgram)
and Sobolev/PDE realization hypotheses (`H¹`, `H₀¹`, `H₀²`, `W^{1,3}`) appear
explicitly as typed hypotheses on the relevant theorems. Spherical Bessel
functions, the orthogonal `P₁` projection, uniform `Ψ_iso*`/`W_mix^{max}`
integrability, and 3D sharpness witnesses are constructed directly in Lean.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-! ## 1. Three-Dimensional Euclidean Space, Matrices, and Integrals -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Real `3 × 3` matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Two-dimensional Euclidean space `ℝ²` (for slab cross-sections). -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Cross product on `ℝ³`. -/
def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

/-- Frobenius inner product `A : B = ∑_{i,j} A_{ij} B_{ij}` on `3 × 3` matrices. -/
def frobInner (A B : M3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Squared Frobenius norm `|F|_F² = ∑_{i,j} F_{ij}²` on `3 × 3` matrices. -/
def frobNormSq (F : M3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (F i j) ^ 2

/-- Proper orthogonal group `SO(3)` in `3 × 3` matrices. -/
def IsSO3 (R : M3) : Prop :=
  R.transpose * R = 1 ∧ R.det = 1

/-- Orientation-reversing orthogonal matrices `O ∈ O(3)` with `det O = -1`. -/
def IsO3Neg (O : M3) : Prop :=
  O.transpose * O = 1 ∧ O.det = -1

/-- Symmetric part of a `3 × 3` matrix: `ε(M) = ½ (M + Mᵀ)`. -/
def symStrain (M : M3) : M3 :=
  (1 / 2 : ℝ) • (M + M.transpose)

/-- Trace-free deviatoric symmetric part: `ε_D(M) = ε(M) - ⅓ (tr M) I`. -/
def devStrain (M : M3) : M3 :=
  symStrain M - ((1 / 3 : ℝ) * M.trace) • (1 : M3)

/-- Deformation gradient matrix `(∇χ(x))_{ij} = ∂_j χ_i(x)` of a map `χ : E3 → E3`. -/
def fderivMatrix (χ : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => (fderiv ℝ χ x (EuclideanSpace.single j 1)) i

/-- Divergence `∇·u(x) = tr(∇u(x))` of a vector field `u : E3 → E3`. -/
def divE3 (u : E3 → E3) (x : E3) : ℝ :=
  (fderivMatrix u x).trace

/-- Laplacian `Δψ(x) = ∑_i ∂_i² ψ(x)` of a scalar field `ψ : E3 → ℝ`. -/
def laplacianE3 (ψ : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- Hessian matrix `(∇²ψ(x))_{ij} = ∂_j ∂_i ψ(x)` of a scalar field `ψ : E3 → ℝ`. -/
def hessianE3 (ψ : E3 → ℝ) (x : E3) : M3 :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- Gradient vector `∇w(x) ∈ E3` of a scalar field `w : E3 → ℝ`. -/
def gradE3 (w : E3 → ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 fun i => fderiv ℝ w x (EuclideanSpace.single i 1)

/-- Real Lebesgue volume `|Ω| = (volume Ω).toReal` of a set `Ω ⊆ ℝ³`. -/
def volReal (Ω : Set E3) : ℝ :=
  (volume Ω).toReal

/-- Volume average `⟨f⟩_Ω = |Ω|⁻¹ ∫_Ω f dV`. -/
def volAvg (Ω : Set E3) (f : E3 → ℝ) : ℝ :=
  (volReal Ω)⁻¹ * (∫ x in Ω, f x)

/-- Real Lebesgue area `|Ω₂| = (volume Ω₂).toReal` of a 2D cross-section `Ω₂ ⊆ ℝ²`. -/
def areaReal (Ω₂ : Set E2) : ℝ :=
  (volume Ω₂).toReal

/-- Volume-equivalent ball radius `R_eq` satisfying `(4/3) π R_eq³ = |Ω|`. -/
def equivBallRadius (Ω : Set E3) : ℝ :=
  (3 * volReal Ω / (4 * Real.pi)) ^ ((1 : ℝ) / 3)

/-! ## 2. Finite-Strain Flory–Rehner–Doi Chemo-Mechanics (Theorems 2–5 & Corollary 1) -/

/-- Pointwise isochoric shear distortion `D(F) = |F|_F² - 3 (det F)^{2/3}`. -/
def D_iso (F : M3) : ℝ :=
  frobNormSq F - 3 * (F.det) ^ ((2 : ℝ) / 3)

/-- Flory–Huggins mixing free-energy density `W_mix(J; χ)` per unit dry volume. -/
def W_mix (kBT v_s χ J : ℝ) : ℝ :=
  (kBT / v_s) * ((J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J))

/-- Derivative of Flory–Huggins mixing free-energy density with respect to `J`. -/
def W_mix_deriv (kBT v_s χ J : ℝ) : ℝ :=
  (kBT / v_s) * (Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2)

/-- Elastic-free mixing work ceiling `W_mix^{max}(χ) = -inf_{J > 1} W_mix(J; χ)`. -/
def W_mix_max (kBT v_s χ : ℝ) : ℝ :=
  -sInf ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ))

/-- Flory–Rehner Helmholtz free-energy density `W_FR(F)` per unit dry volume. -/
def W_FR (kBT v_s G χ α f_ion : ℝ) (F : M3) : ℝ :=
  (G / 2) * (frobNormSq F - 3 - 2 * α * Real.log F.det)
    + W_mix kBT v_s χ F.det
    - (kBT / v_s) * f_ion * Real.log F.det

/-- Isotropic volumetric grand-potential density `Ψ_iso(J; μ, G, χ)`. -/
def Psi_iso (kBT v_s G χ α f_ion μ J : ℝ) : ℝ :=
  (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J)
    + W_mix kBT v_s χ J
    - (kBT / v_s) * f_ion * Real.log J
    - (μ / v_s) * (J - 1)

/-- Derivative `Ψ_iso'(J; μ, G, χ)` with respect to `J`. -/
def Psi_iso_deriv (kBT v_s G χ α f_ion μ J : ℝ) : ℝ :=
  G * (J ^ (-(1 : ℝ) / 3) - α / J)
    + W_mix_deriv kBT v_s χ J
    - (kBT / v_s) * f_ion / J
    - μ / v_s

/-- Pointwise global minimum `Ψ_iso*(μ; G, χ) = inf_{J > 1} Ψ_iso(J; μ, G, χ)`. -/
def Psi_iso_min (kBT v_s G χ α f_ion μ : ℝ) : ℝ :=
  sInf ((fun J => Psi_iso kBT v_s G χ α f_ion μ J) '' Set.Ioi (1 : ℝ))

/-- Total isochoric distortion energy `E_dist[F] = ½ ∫_{Ω₀} G(X) D(F(X)) dV₀`. -/
def E_dist (Ω₀ : Set E3) (G : E3 → ℝ) (F : E3 → M3) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω₀, G x * D_iso (F x))

/-- Total Flory–Rehner grand potential `Ω_FR[F; μ]`. -/
def Omega_FR (Ω₀ : Set E3) (kBT v_s α f_ion μ : ℝ) (G χ : E3 → ℝ) (F : E3 → M3) : ℝ :=
  ∫ x in Ω₀, (W_FR kBT v_s (G x) (χ x) α f_ion (F x) - (μ / v_s) * ((F x).det - 1))

/-- Effective logarithmic/ionic parameter `a_eff = G α v_s / (k_B T) + f_ion`. -/
def a_eff (kBT v_s G α f_ion : ℝ) : ℝ :=
  G * α * v_s / kBT + f_ion

/-- Exact critical Flory convexity threshold `χ_supp = ½ (1 + √a_eff)²`. -/
def chi_supp (kBT v_s G α f_ion : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.sqrt (a_eff kBT v_s G α f_ion)) ^ 2

/-- Non-trace volumetric energy `Φ(J) = -(k_B T / v_s) a_eff ln J + W_mix(J; χ)`. -/
def Phi (kBT v_s a_eff_val χ J : ℝ) : ℝ :=
  -(kBT / v_s) * a_eff_val * Real.log J + W_mix kBT v_s χ J

/-- Convex envelope `Φ**(J)` on `(1, ∞)`, defined as the supremum of all affine minorants on `(1, ∞)`. -/
def Phi_biconjugate (kBT v_s a_eff_val χ J : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ a b : ℝ, (∀ s : ℝ, 1 < s → a * s + b ≤ Phi kBT v_s a_eff_val χ s) ∧ y = a * J + b }

/-- External input (Ball 1977, Section 6; Dacorogna 2008, Theorem 8.20):
Null-Lagrangian / quasiaffinity of `det ∇χ` for periodic or affine-Dirichlet `W^{1,3}`
deformations `χ(X) = Fbar X + u(X)` with fluctuation gradient `∇u`.
For each admissible fluctuation `∇u` on `Ω₀`, the mean gradient vanishes and the mean
Jacobian equals `det Fbar`. -/
structure NullLagrangianDeformation (Ω₀ : Set E3) (Fbar : M3) where
  /-- Fluctuation gradient field `∇u : Ω₀ → M3`. -/
  gradU : E3 → M3
  /-- Componentwise integrability of `∇u`. -/
  hgradU_int : ∀ i j : Fin 3, IntegrableOn (fun x => gradU x i j) Ω₀ volume
  /-- Square-integrability of `|∇u|_F²`. -/
  hgradU_sq_int : IntegrableOn (fun x => frobNormSq (gradU x)) Ω₀ volume
  /-- Integrability of `J = det (Fbar + ∇u)` and `J^{2/3}`. -/
  hJ_int : IntegrableOn (fun x => (Fbar + gradU x).det) Ω₀ volume
  hJ23_int : IntegrableOn (fun x => ((Fbar + gradU x).det) ^ ((2 : ℝ) / 3)) Ω₀ volume
  /-- Swelling positivity `J > 1` a.e. on `Ω₀`. -/
  hJ_gt_one : ∀ᵐ x ∂(volume.restrict Ω₀), 1 < (Fbar + gradU x).det
  /-- Zero mean fluctuation gradient `∫_{Ω₀} ∇u = 0` (periodic or zero Dirichlet trace). -/
  hmean_gradU : ∀ i j : Fin 3, (∫ x in Ω₀, gradU x i j) = 0
  /-- Ball (1977) / Dacorogna Thm 8.20 null-Lagrangian determinant identity:
  `⟨det(Fbar + ∇u)⟩_{Ω₀} = det Fbar`. -/
  hball_det : volAvg Ω₀ (fun x => (Fbar + gradU x).det) = Fbar.det

/-- Total deformation gradient `F = Fbar + ∇u` of a `NullLagrangianDeformation`. -/
def NullLagrangianDeformation.F {Ω₀ : Set E3} {Fbar : M3}
    (D : NullLagrangianDeformation Ω₀ Fbar) (x : E3) : M3 :=
  Fbar + D.gradU x

/-! ## 3. Confined Product Slabs (Theorem 2, Part 3) -/

/-- Product reference slab `Ω₀ = Ω₂ × (0, H)` embedded in `E3`. -/
def productSlab (Ω₂ : Set E2) (H : ℝ) : Set E3 :=
  { X : E3 | WithLp.toLp 2 ![X 0, X 1] ∈ Ω₂ ∧ X 2 ∈ Set.Ioo (0 : ℝ) H }

/-- Half-infinite cylinder `Ω₂ × (0, ∞)` in `E3`. -/
def halfCylinder (Ω₂ : Set E2) : Set E3 :=
  { x : E3 | WithLp.toLp 2 ![x 0, x 1] ∈ Ω₂ ∧ 0 < x 2 }

/-- External input (Theorem 2(3)):
Change-of-variables formula (Müller–Spector 1995) and sharp 1D Poincaré inequality
(Hardy–Littlewood–Pólya 1952, Theorem 256, via ACL characterization of `W^{1,2}`,
Evans–Gariepy §4.9.2) on a confined slab `Ω₀ = ω × (0, H)` (or horizontally periodic slab
`(0, L₁) × (0, L₂) × (0, H)` with quotient image `E ⊆ T² × (0, ∞)`). -/
structure ConfinedSlabData (Ω₀ : Set E3) (H areaOmega : ℝ) where
  /-- Deformation map's vertical coordinate `χ₃ : E3 → ℝ`. -/
  chi3 : E3 → ℝ
  /-- Vertical derivative `∂₃χ₃ : E3 → ℝ`. -/
  d3chi3 : E3 → ℝ
  /-- Jacobian `J : E3 → ℝ`. -/
  J : E3 → ℝ
  /-- Image set `E` in the confined half-space `(ω or T²) × (0, ∞)` equipped with product measure `μ_E`. -/
  ImgSpace : Type
  instMeas : MeasurableSpace ImgSpace
  μImg : Measure ImgSpace
  /-- Height coordinate `x₃ : ImgSpace → ℝ` on the target space. -/
  targetHeight : ImgSpace → ℝ
  /-- Image set `E ⊆ ImgSpace` of the deformation (or quotient map). -/
  imgSet : Set ImgSpace
  himgSet_meas : MeasurableSet imgSet
  /-- Target height is positive on `imgSet`. -/
  htarget_pos : ∀ x ∈ imgSet, 0 < targetHeight x
  /-- Slab volume formula: `V₀ = areaOmega * H`. -/
  hvol_eq : volReal Ω₀ = areaOmega * H
  /-- Slab sublevel volume identity: for every `h > 0`, the horizontal slice `{x | 0 < x₃ < h}`
  has measure `areaOmega * h` and first/second height moments `(1/2) areaOmega h²` and `(1/3) areaOmega h³`. -/
  hslab_vol : ∀ h : ℝ, 0 < h → (μImg { x | 0 < targetHeight x ∧ targetHeight x < h }).toReal = areaOmega * h
  hslab_fin : ∀ h : ℝ, 0 < h → μImg { x | 0 < targetHeight x ∧ targetHeight x < h } ≠ ⊤
  hslab_meas : ∀ h : ℝ, 0 < h → MeasurableSet { x | 0 < targetHeight x ∧ targetHeight x < h }
  hslab_mom1 : ∀ h : ℝ, 0 < h →
    (∫ x in { x | 0 < targetHeight x ∧ targetHeight x < h }, targetHeight x ∂μImg) =
      (1 / 2 : ℝ) * areaOmega * h ^ 2
  hslab_mom2 : ∀ h : ℝ, 0 < h →
    (∫ x in { x | 0 < targetHeight x ∧ targetHeight x < h }, (targetHeight x) ^ 2 ∂μImg) =
      (1 / 3 : ℝ) * areaOmega * h ^ 3
  /-- Positivity and integrability of `J`, `J²`, `χ₃`, `∂₃χ₃`. -/
  hJ_pos : ∀ᵐ X ∂(volume.restrict Ω₀), 0 < J X
  hJ_int : IntegrableOn J Ω₀ volume
  hJ2_int : IntegrableOn (fun X => (J X) ^ 2) Ω₀ volume
  hchi3_nonneg : ∀ᵐ X ∂(volume.restrict Ω₀), 0 ≤ chi3 X
  hchi3_sq_int : IntegrableOn (fun X => (chi3 X) ^ 2) Ω₀ volume
  hd3_sq_int : IntegrableOn (fun X => (d3chi3 X) ^ 2) Ω₀ volume
  hchi3J_int : IntegrableOn (fun X => chi3 X * J X) Ω₀ volume
  htarget_int_E : IntegrableOn targetHeight imgSet μImg
  /-- Müller–Spector (1995) change-of-variables identities for `1` and `x₃`. -/
  hcov_vol : (μImg imgSet).toReal = ∫ X in Ω₀, J X
  hcov_fin : μImg imgSet ≠ ⊤
  hcov_mom1 : (∫ X in Ω₀, chi3 X * J X) = ∫ x in imgSet, targetHeight x ∂μImg
  /-- Hardy–Littlewood–Pólya (1952) Theorem 256 sharp 1D Poincaré inequality on `(0, H)`
  with bottom trace `χ₃(·, 0) = 0` (integrated over `ω` via ACL / Fubini):
  `∫_{Ω₀} χ₃² dV₀ ≤ (4 H² / π²) ∫_{Ω₀} |∂₃χ₃|² dV₀`. -/
  hpoincare_1d :
    (∫ X in Ω₀, (chi3 X) ^ 2) ≤ (4 * H ^ 2 / Real.pi ^ 2) * (∫ X in Ω₀, (d3chi3 X) ^ 2)

attribute [instance] ConfinedSlabData.instMeas

/-- Piecewise-linear radial bijection `g_ρ : [0, 1] → [0, 1]` for the 3D mushroom-eruption map. -/
def mushroomRadialG (ρ R : ℝ) : ℝ :=
  if R ≤ ρ then ((1 - ρ) / ρ) * R else (1 - ρ) + (ρ / (1 - ρ)) * (R - ρ)

/-- Piecewise-linear vertical hat profile `s_ρ : [0, 1] → [0, 1]` for the 3D mushroom-eruption map. -/
def mushroomHatS (ρ R : ℝ) : ℝ :=
  if R ≤ ρ / 2 then 1 else if R ≤ ρ then 2 * (1 - R / ρ) else 0

/-- Piecewise-linear transition `η : [0, 1] → [0, 1]` vanishing on `[0, 1/4]` and `1` on `[3/4, 1]`. -/
def mushroomEta (Z : ℝ) : ℝ :=
  if Z ≤ 1 / 4 then 0 else if Z ≤ 3 / 4 then 2 * (Z - 1 / 4) else 1

/-- Cylindrical radius map `r(R, Z)` of the 3D mushroom-eruption deformation. -/
def mushroomR (ρ R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then (1 - mushroomEta Z) * R + mushroomEta Z * mushroomRadialG ρ R
  else mushroomRadialG ρ R

/-- Cylindrical height map `z(R, Z)` of the 3D mushroom-eruption deformation. -/
def mushroomZ (ρ h R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then Z
  else 3 / 4 + (Z - 3 / 4) * (1 + 4 * h * mushroomHatS ρ R)

/-- Explicit 3D globally injective `W^{1,∞}` mushroom-eruption deformation `χ_{ρ,h} : E3 → E3`. -/
def mushroomMap (ρ h : ℝ) (X : E3) : E3 :=
  let R := Real.sqrt (X 0 ^ 2 + X 1 ^ 2)
  let Z := X 2
  let scale := if R = 0 then 0 else mushroomR ρ R Z / R
  WithLp.toLp 2 ![scale * X 0, scale * X 1, mushroomZ ρ h R Z]

/-- Reference unit cylinder `B₁ × (0, 1) ⊆ E3`. -/
def unitCylinder : Set E3 :=
  { X : E3 | X 0 ^ 2 + X 1 ^ 2 < 1 ∧ X 2 ∈ Set.Ioo (0 : ℝ) 1 }

/-- Radial derivative `∂_R g_ρ(R)` (a.e. on `(0, 1)`). -/
def mushroomRadialGDeriv (ρ R : ℝ) : ℝ :=
  if R ≤ ρ then (1 - ρ) / ρ else ρ / (1 - ρ)

/-- Exact vertical derivative `∂_Z z(R, Z)` on `(0, 1) × (0, 1)`. -/
def mushroomD3z (ρ h R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then 1 else 1 + 4 * h * mushroomHatS ρ R

/-- Exact cylindrical Jacobian `J(R, Z) = (r / R) * (∂_R r) * (∂_Z z)` on `(0, 1) × (0, 1)`. -/
def mushroomJac (ρ h R Z : ℝ) : ℝ :=
  let r := mushroomR ρ R Z
  let dr := if Z ≤ 3 / 4 then (1 - mushroomEta Z) + mushroomEta Z * mushroomRadialGDeriv ρ R
            else mushroomRadialGDeriv ρ R
  (r / R) * dr * mushroomD3z ρ h R Z

/-- Cylindrical volume average `V₀⁻¹ ∫_{B₁ × (0, 1)} f(R, Z) dV₀ = ∫_0^1 ∫_0^1 f(R, Z) * (2 R) dR dZ`. -/
def cylAvg (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ Z in Set.Ioo (0 : ℝ) 1, (∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R))

/-! ## 4. Finite-Strain Darcy Dissipation & Torsional Rigidity (Theorem 3) -/

/-- Dot product in `ℝ³` as `Fin 3 → ℝ` / `E3`. -/
def matVecMul (A : M3) (v : E3) : E3 :=
  WithLp.toLp 2 (A.mulVec v.ofLp)

/-- Quadratic form `v · (A v)` on `E3`. -/
def quadForm3 (A : M3) (v : E3) : ℝ :=
  inner ℝ v (matVecMul A v)

/-- Reference Lagrangian mobility tensor `M_ref = (J κ / η_s) C⁻¹` where `C = Fᵀ F`. -/
def M_ref_tensor (F : M3) (κ η_s : ℝ) : M3 :=
  ((F.det * κ) / η_s) • (F.transpose * F)⁻¹

/-- Inverse reference mobility tensor `M_ref⁻¹ = (η_s / (J κ)) (Fᵀ F)`. -/
def M_ref_inv_tensor (F : M3) (κ η_s : ℝ) : M3 :=
  (η_s / (F.det * κ)) • (F.transpose * F)

/-- Piola-pulled-back nominal flux `Q = J F⁻¹ q` from Eulerian flux `q`. -/
def piolaFlux (F : M3) (q : E3) : E3 :=
  F.det • matVecMul F⁻¹ q

/-- Space-time reference Darcy dissipation `D_ref[0,T] = ∫_0^T ∫_{Ω₀} Q · M_ref⁻¹ Q dV₀ dt`. -/
def D_ref_total (Ω₀ : Set E3) (T : ℝ) (Q : E3 → ℝ → E3) (Minv : E3 → ℝ → M3) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, quadForm3 (Minv X t) (Q X t))

/-- Space-time weighted mobility test energy `∫_0^T ∫_{Ω₀} ∇w₀ · M_ref ∇w₀ dV₀ dt`. -/
def weightedMobilityEnergy (Ω₀ : Set E3) (T : ℝ) (gradW : E3 → E3) (Mref : E3 → ℝ → M3) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, quadForm3 (Mref X t) (gradW X))

/-- Characteristic geometric timescale `τ_geom = (ΔJ)² T(Ω₀, Γ_perm) / (M_max E_mix)`. -/
def tauGeom (ΔJ tors M_max E_mix : ℝ) : ℝ :=
  (ΔJ ^ 2 * tors) / (M_max * E_mix)

/-- Peak finite-time actuator power ceiling `P_max = E_mix η_qs² / (4 τ_geom)`. -/
def P_max_ceiling (E_mix η_qs τ_geom : ℝ) : ℝ :=
  E_mix * η_qs ^ 2 / (4 * τ_geom)

/-- Exact Saint-Venant torsional rigidity of a 3D ball of radius `R`: `T(B_R) = (4π / 45) R⁵`. -/
def ballTorsionalRigidity (R : ℝ) : ℝ :=
  (4 * Real.pi / 45) * R ^ 5

/-- External input (Pólya 1948; Pólya–Szegő 1951; Henrot–Pierre 2018 Thm 2.5.4):
Pólya's isoperimetric inequality for 3D Saint-Venant torsional rigidity:
`T(Ω) ≤ T(B_{R_eq}) = (4π/45) R_eq⁵` (equivalently `T(Ω)/|Ω| ≤ R_eq²/15`). -/
def PolyaIsoperimetricProp (Ω : Set E3) (T_Ω : ℝ) : Prop :=
  T_Ω ≤ ballTorsionalRigidity (equivBallRadius Ω)

/-! ## 5. Heterogeneous Composites & Reshetnyak–Liouville (Theorem 5) -/

/-- Exact 3D similarity map `χ(X) = y₀ + c R X`. -/
def similarityMap (y₀ : E3) (c : ℝ) (R : M3) (X : E3) : E3 :=
  y₀ + c • matVecMul R X

/-- Exact 3D sphere-inversion Möbius map `χ(X) = y₀ + c O ((X - X₀) / |X - X₀|²)`. -/
def sphereInversionMap (y₀ X₀ : E3) (c : ℝ) (O : M3) (X : E3) : E3 :=
  y₀ + c • matVecMul O ((‖X - X₀‖ ^ 2)⁻¹ • (X - X₀))

/-- Target flat-Möbius Jacobian criterion of Theorem 5(3) (Eq. `eq:thm5_mobius`). -/
def IsFlatMobiusJacobian (Ω₀ : Set E3) (J_free : E3 → ℝ) : Prop :=
  (∃ c : ℝ, 1 < c ∧ ∀ᵐ X ∂(volume.restrict Ω₀), J_free X = c ^ 3) ∨
  (∃ (X₀ : E3) (c : ℝ),
    X₀ ∉ closure Ω₀ ∧
    0 < c ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ Ω₀, ‖X - X₀‖ ^ 6 + δ ≤ c ^ 3) ∧
    ∀ᵐ X ∂(volume.restrict Ω₀), J_free X = c ^ 3 / ‖X - X₀‖ ^ 6)

/-- External input (Reshetnyak 1967, Thm 1; Iwaniec–Martin 2001, Thm 5.10.1):
Reshetnyak's generalized 3D Liouville theorem in `W^{1,3}_loc(Ω₀; ℝ³)` on a connected open
set `Ω₀ ⊆ ℝ³`. Any `W^{1,3}` map with `det ∇χ > 1` a.e. and `∇χ(X) = J(X)^{1/3} R(X)`
(`R(X) ∈ SO(3)`) a.e. agrees a.e. with either a similarity `y₀ + c R X` (`c > 0`, `R ∈ SO(3)`)
or an orientation-preserving sphere inversion `y₀ + c O ((X - X₀)/|X - X₀|²)`
(`c > 0`, `O ∈ O(3)` with `det O = -1`, `X₀ ∉ Ω₀`), and its Jacobian agrees a.e. with the
corresponding smooth Möbius Jacobian (`c³` or `c³ |X - X₀|⁻⁶`). -/
def ReshetnyakLiouvilleProp (Ω₀ : Set E3) (F : E3 → M3) : Prop :=
  (∀ᵐ X ∂(volume.restrict Ω₀), 1 < (F X).det ∧ ∃ R : M3, IsSO3 R ∧ F X = ((F X).det) ^ ((1 : ℝ) / 3) • R) →
  (∃ (c : ℝ) (R : M3), 0 < c ∧ IsSO3 R ∧
    ∀ᵐ X ∂(volume.restrict Ω₀), F X = c • R) ∨
  (∃ (X₀ : E3) (c : ℝ) (O : M3), X₀ ∉ Ω₀ ∧ 0 < c ∧ IsO3Neg O ∧
    ∀ᵐ X ∂(volume.restrict Ω₀),
      (F X).det = c ^ 3 / ‖X - X₀‖ ^ 6)

/-! ## 6. Linear Poroelasticity, Conformal-Killing Fields, and Sphere Spectrum (Theorem 1) -/

/-- General 10-parameter 3D Conformal-Killing polynomial field:
`v(x) = a + rot × x + λ x + 2 (b · x) x - |x|² b`. -/
def conformalKillingField (a rot b : E3) (lam : ℝ) (x : E3) : E3 :=
  a + cross3 rot x + lam • x + (2 * inner ℝ b x) • x - (‖x‖ ^ 2) • b

/-- Explicit Conformal-Killing trial displacement for affine pressure `p₁(x) = c₀ + c · x`:
`v₁(x) = (c₀ / (3K)) x + (1 / (3K)) ((c · x) x - ½ |x|² c)`. -/
def ckTrialField (K c₀ : ℝ) (c : E3) (x : E3) : E3 :=
  (c₀ / (3 * K)) • x + (1 / (3 * K)) • ((inner ℝ c x) • x - ((1 / 2 : ℝ) * ‖x‖ ^ 2) • c)

/-- Exact Cosserat stiffness coefficient on the unit 3D ball for multipole order `ℓ ≥ 0`:
`c_D(B₁, ℓ) = 2 ℓ (ℓ - 1) / (3 (2 ℓ² + 4 ℓ + 3))`. -/
def cosseratStiffness (ℓ : ℕ) : ℝ :=
  (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (3 * (2 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) + 3))

/-- Exact spherical-harmonic compliance eigenvalue `d_ℓ = 1 / (K + c_D(B₁, ℓ) G)`. -/
def sphereComplianceEig (K G : ℝ) (ℓ : ℕ) : ℝ :=
  1 / (K + cosseratStiffness ℓ * G)

/-- Real `L²(Ω)` Hilbert space on a bounded open set `Ω ⊆ ℝ³`. -/
abbrev L2Dom (Ω : Set E3) := Lp ℝ 2 (volume.restrict Ω)

/-- Real `L²(Ω; M3)` space of square-integrable `3 × 3` matrix fields on `Ω`.
We represent `M3` via its Frobenius inner product space `EuclideanSpace ℝ (Fin 3 × Fin 3)`. -/
abbrev M3Euc := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Equivalence between `M3` and `M3Euc` preserving the Frobenius inner product. -/
def m3ToEuc (A : M3) : M3Euc :=
  WithLp.toLp 2 fun ij : Fin 3 × Fin 3 => A ij.1 ij.2

/-- Real `L²(Ω; M3)` Hilbert space equipped with the Frobenius `L²` inner product. -/
abbrev L2Mat (Ω : Set E3) := Lp M3Euc 2 (volume.restrict Ω)

/-- Real `L²(Ω; ℝ³)` Hilbert space for Rellich–Kondrachov compact embedding `H¹(Ω; ℝ³) ↪ L²(Ω; ℝ³)`. -/
abbrev L2Vec (Ω : Set E3) := Lp E3 2 (volume.restrict Ω)

/-- Elastic quadratic form `a(e, d) = 2G ‖e‖² + K ‖d‖²` on `L2Mat Ω × L2Dom Ω`. -/
def elasticEnergy (Ω : Set E3) (K G : ℝ) (ed : L2Mat Ω × L2Dom Ω) : ℝ :=
  2 * G * ‖ed.1‖ ^ 2 + K * ‖ed.2‖ ^ 2

/-- Complementary traction-free (or constrained) compliance functional `Q_E[p]`
for a linear subspace `E ⊆ L2Mat Ω × L2Dom Ω` of admissible `(ε_D(u), ∇·u)` pairs:
`Q_E[p] = sup_{(e,d) ∈ E} { 2 ⟨p, d⟩_{L²} - (2G ‖e‖² + K ‖d‖²) }`. -/
def complianceQ (Ω : Set E3) (K G : ℝ) (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω) : ℝ :=
  sSup { y : ℝ | ∃ ed ∈ E, y = 2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed }

/-- Fundamental relaxation rate `ω₁ = κ_D inf_{p ∈ V \ {0}} dirichletEnergy(p) / Q_E[p]`
and fundamental relaxation time `τ₁ = 1 / ω₁` for a Dirichlet pressure space `V ⊆ L2Dom Ω`
with Dirichlet energy `dirE : L2Dom Ω → ℝ` (`∫_Ω |∇p|²`). -/
def fundamentalRate (Ω : Set E3) (K G κ_D : ℝ)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ) : ℝ :=
  κ_D * sInf { r : ℝ | ∃ p ∈ V, p ≠ 0 ∧ r = dirE p / complianceQ Ω K G E p }

/-- Principal Dirichlet eigenvalue `λ₁^D = inf_{p ∈ V \ {0}} dirE(p) / ‖p‖²`. -/
def dirichletLambda1 (Ω : Set E3) (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ p ∈ V, p ≠ 0 ∧ r = dirE p / ‖p‖ ^ 2 }

/-- 3D Saint-Venant torsional rigidity `T(Ω) = sup_{w ∈ V \ {0}} (⟨1, w⟩)² / dirE(w)`. -/
def saintVenantTorsion (Ω : Set E3) (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (oneDom : L2Dom Ω) : ℝ :=
  sSup { r : ℝ | ∃ w ∈ V, w ≠ 0 ∧ r = (inner ℝ oneDom w) ^ 2 / dirE w }

/-- External input (Faber 1923; Krahn 1925–1926; Henrot 2006 Thm 3.2.1):
Faber–Krahn isoperimetric inequality `λ₁^D(Ω) ≥ π² / R_eq²`. -/
def FaberKrahnProp (Ω : Set E3) (lam1 : ℝ) : Prop :=
  Real.pi ^ 2 / (equivBallRadius Ω) ^ 2 ≤ lam1

/-- Carrier set of distributional `L²`-harmonic functions
`H(Ω) = {h ∈ L²(Ω) : ∫_Ω h Δψ = 0 ∀ ψ ∈ C_c^∞(Ω)}`. -/
def harmonicCarrier (Ω : Set E3) : Set (L2Dom Ω) :=
  { h : L2Dom Ω | ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → (∫ x in Ω, h x * laplacianE3 ψ x) = 0 }

/-- Distributional `L²`-harmonic functions form a linear subspace of `L²(Ω)`. -/
theorem harmonicSubspace_closed (Ω : Set E3) :
    (∀ f g : L2Dom Ω, f ∈ harmonicCarrier Ω → g ∈ harmonicCarrier Ω → f + g ∈ harmonicCarrier Ω) ∧
    ((0 : L2Dom Ω) ∈ harmonicCarrier Ω) ∧
    (∀ (c : ℝ) (f : L2Dom Ω), f ∈ harmonicCarrier Ω → c • f ∈ harmonicCarrier Ω) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg ψ hψ hcs hsupp
    have hadd : ∀ᵐ x ∂(volume.restrict Ω), (f + g) x * laplacianE3 ψ x =
        f x * laplacianE3 ψ x + g x * laplacianE3 ψ x := by
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, add_mul]
    rw [integral_congr_ae hadd]
    have hlap_cont : Continuous (laplacianE3 ψ) := by
      have hterm : ∀ i : Fin 3, Continuous (fun x =>
          fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := by
        intro i
        have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) :=
          (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        exact ((h1.fderiv_right (m := (0 : ℕ)) (by simp)).clm_apply contDiff_const).continuous
      have hfun : laplacianE3 ψ = fun x =>
          (fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
           fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)) +
           fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single 2 1)) x (EuclideanSpace.single 2 1) := by
        ext x; simp [laplacianE3, Fin.sum_univ_three, add_assoc]
      rw [hfun]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hlap_cs : HasCompactSupport (laplacianE3 ψ) := by
      have hfun : laplacianE3 ψ = ∑ i : Fin 3, (fun x =>
          fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := by
        ext x; simp [laplacianE3]
      rw [hfun]
      refine HasCompactSupport.finset_sum fun i _ => ?_
      have h1 : HasCompactSupport (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) :=
        HasCompactSupport.comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
          (hcs.fderiv ℝ) (by simp)
      exact HasCompactSupport.comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        (h1.fderiv ℝ) (by simp)
    have hlm : MemLp (laplacianE3 ψ) 2 (volume.restrict Ω) :=
      (hlap_cont.memLp_of_hasCompactSupport hlap_cs).restrict Ω
    have hf_int : Integrable (fun x => f x * laplacianE3 ψ x) (volume.restrict Ω) :=
      (Lp.memLp f).integrable_mul hlm
    have hg_int : Integrable (fun x => g x * laplacianE3 ψ x) (volume.restrict Ω) :=
      (Lp.memLp g).integrable_mul hlm
    rw [integral_add hf_int hg_int, hf ψ hψ hcs hsupp, hg ψ hψ hcs hsupp, add_zero]
  · intro ψ _ _ _
    have h0 : ∀ᵐ x ∂(volume.restrict Ω), ((0 : L2Dom Ω) : E3 → ℝ) x * laplacianE3 ψ x = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae h0, integral_zero]
  · intro c f hf ψ hψ hcs hsupp
    have hsmul : ∀ᵐ x ∂(volume.restrict Ω), (c • f) x * laplacianE3 ψ x =
        c * (f x * laplacianE3 ψ x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae hsmul, integral_const_mul, hf ψ hψ hcs hsupp, mul_zero]

/-- Distributional `L²`-harmonic functions `H(Ω) = {h ∈ L²(Ω) : ∫_Ω h Δψ = 0 ∀ ψ ∈ C_c^∞(Ω)}`. -/
def harmonicSubspace (Ω : Set E3) : Submodule ℝ (L2Dom Ω) where
  carrier := harmonicCarrier Ω
  add_mem' hf hg := (harmonicSubspace_closed Ω).1 _ _ hf hg
  zero_mem' := (harmonicSubspace_closed Ω).2.1
  smul_mem' c f hf := (harmonicSubspace_closed Ω).2.2 c f hf

/-- Carrier set of the 4-dimensional affine pressure subspace `P₁(Ω) = span {1, x₁, x₂, x₃} ⊆ L²(Ω)`. -/
def affinePressureCarrier (Ω : Set E3) : Set (L2Dom Ω) :=
  { p : L2Dom Ω | ∃ (c₀ : ℝ) (c : E3), ∀ᵐ x ∂(volume.restrict Ω), p x = c₀ + inner ℝ c x }

/-- Affine pressure classes form a linear subspace of `L²(Ω)`. -/
theorem affinePressureSubspace_closed (Ω : Set E3) :
    (∀ p q : L2Dom Ω, p ∈ affinePressureCarrier Ω → q ∈ affinePressureCarrier Ω →
      p + q ∈ affinePressureCarrier Ω) ∧
    ((0 : L2Dom Ω) ∈ affinePressureCarrier Ω) ∧
    (∀ (r : ℝ) (p : L2Dom Ω), p ∈ affinePressureCarrier Ω → r • p ∈ affinePressureCarrier Ω) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p q ⟨c₀, c, hp⟩ ⟨d₀, d, hq⟩
    refine ⟨c₀ + d₀, c + d, ?_⟩
    filter_upwards [Lp.coeFn_add p q, hp, hq] with x hadd hpx hqx
    rw [hadd, Pi.add_apply, hpx, hqx, inner_add_left]
    ring
  · refine ⟨0, 0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx, Pi.zero_apply, inner_zero_left, add_zero]
  · rintro r p ⟨c₀, c, hp⟩
    refine ⟨r * c₀, r • c, ?_⟩
    filter_upwards [Lp.coeFn_smul r p, hp] with x hsmul hpx
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hpx, inner_smul_left, RCLike.conj_to_real]
    ring

/-- The 4-dimensional affine pressure subspace `P₁(Ω) = span {1, x₁, x₂, x₃} ⊆ L²(Ω)`
(defined as the set of `L²(Ω)` classes represented a.e. by an affine function `c₀ + c · x`). -/
def affinePressureSubspace (Ω : Set E3) : Submodule ℝ (L2Dom Ω) where
  carrier := affinePressureCarrier Ω
  add_mem' hp hq := (affinePressureSubspace_closed Ω).1 _ _ hp hq
  zero_mem' := (affinePressureSubspace_closed Ω).2.1
  smul_mem' r p hp := (affinePressureSubspace_closed Ω).2.2 r p hp

/-- `affinePressureSubspace Ω` is finite-dimensional (`dim ≤ 4`) and hence admits an orthogonal projection. -/
theorem affinePressureSubspace_hasOrthogonalProjection (Ω : Set E3) :
    (affinePressureSubspace Ω).HasOrthogonalProjection := by
  have hfd : FiniteDimensional ℝ (affinePressureSubspace Ω) := by
    let μ : Measure E3 := volume.restrict Ω
    have hmeas_aff : ∀ p : ℝ × E3,
        AEStronglyMeasurable (fun x : E3 => p.1 + inner ℝ p.2 x) μ := fun p =>
      ((continuous_const : Continuous fun _ : E3 => p.1).add
        ((continuous_const : Continuous fun _ : E3 => p.2).inner continuous_id)).aestronglyMeasurable
    let φ : (ℝ × E3) →ₗ[ℝ] (E3 →ₘ[μ] ℝ) :=
      { toFun := fun p => AEEqFun.mk (fun x : E3 => p.1 + inner ℝ p.2 x) (hmeas_aff p)
        map_add' := fun p q => by
          apply AEEqFun.ext
          filter_upwards [AEEqFun.coeFn_add (AEEqFun.mk _ (hmeas_aff p)) (AEEqFun.mk _ (hmeas_aff q)),
            AEEqFun.coeFn_mk _ (hmeas_aff (p + q)),
            AEEqFun.coeFn_mk _ (hmeas_aff p),
            AEEqFun.coeFn_mk _ (hmeas_aff q)] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, h3, h4]
          simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
          ring
        map_smul' := fun r p => by
          apply AEEqFun.ext
          simp only [RingHom.id_apply]
          filter_upwards [AEEqFun.coeFn_smul r (AEEqFun.mk _ (hmeas_aff p)),
            AEEqFun.coeFn_mk _ (hmeas_aff (r • p)),
            AEEqFun.coeFn_mk _ (hmeas_aff p)] with x h1 h2 h3
          rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
          ring }
    let ι : affinePressureSubspace Ω →ₗ[ℝ] LinearMap.range φ :=
      { toFun := fun p =>
          ⟨p.1.1, by
            rcases p.2 with ⟨c₀, c, hp⟩
            refine ⟨(c₀, c), ?_⟩
            apply AEEqFun.ext
            filter_upwards [AEEqFun.coeFn_mk _ (hmeas_aff (c₀, c)), hp] with x hmk hpx
            change (AEEqFun.mk _ (hmeas_aff (c₀, c))) x = (p.1 : E3 → ℝ) x
            rw [hmk, hpx]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ι := by
      intro p q hpq
      have h1 : p.1.1 = q.1.1 := congrArg (fun z : LinearMap.range φ => z.1) hpq
      exact Subtype.ext (Subtype.ext h1)
    have : FiniteDimensional ℝ (LinearMap.range φ) := Module.Finite.range φ
    exact Module.Finite.of_injective ι hinj
  have _ : CompleteSpace (affinePressureSubspace Ω) := FiniteDimensional.completeSpace ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (affinePressureSubspace Ω)

/-- Canonical orthogonal projection `Π_{P₁} : L²(Ω) →L[ℝ] L²(Ω)` onto the 4-dimensional
affine pressure subspace `P₁(Ω)` (exists unconditionally since `dim P₁(Ω) ≤ 4`). -/
def canonicalProjP1 (Ω : Set E3) : L2Dom Ω →L[ℝ] L2Dom Ω :=
  @Submodule.starProjection ℝ (L2Dom Ω) _ _ _ (affinePressureSubspace Ω)
    (affinePressureSubspace_hasOrthogonalProjection Ω)

/-- Odd double factorial `(2n + 1)!!`. -/
def doubleFactOdd (n : ℕ) : ℕ :=
  (2 * n + 1).doubleFactorial

/-- Power-series coefficient `(-1)^k / (2^k * k! * (2(ℓ+k)+1)!!)` of `x^{-ℓ} j_ℓ(x)`. -/
def sphericalBesselCoeff (ℓ k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ))

/-- Smooth even reduced spherical Bessel function `g_ℓ(x) = x^{-ℓ} j_ℓ(x)`. -/
def sphericalBesselG (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, sphericalBesselCoeff ℓ k * x ^ (2 * k)

/-- Exact spherical Bessel function of the first kind `j_ℓ(x) = x^ℓ g_ℓ(x)`. -/
def sphericalBesselJ (ℓ : ℕ) (x : ℝ) : ℝ :=
  x ^ ℓ * sphericalBesselG ℓ x

/-- First positive zero `z_{ℓ,1} = inf {x > 0 | j_ℓ(x) = 0}` of `sphericalBesselJ ℓ`. -/
def sphericalBesselFirstZero (ℓ : ℕ) : ℝ :=
  sInf { x : ℝ | 0 < x ∧ sphericalBesselJ ℓ x = 0 }

end PolymerGelSwelling

end
