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

@[expose] public section
noncomputable section
namespace PolymerGelSwelling
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev E2 := EuclideanSpace ℝ (Fin 2)
def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]
def frobInner (A B : M3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
def frobNormSq (F : M3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (F i j) ^ 2
def IsSO3 (R : M3) : Prop :=
  R.transpose * R = 1 ∧ R.det = 1
def IsO3Neg (O : M3) : Prop :=
  O.transpose * O = 1 ∧ O.det = -1
def symStrain (M : M3) : M3 :=
  (1 / 2 : ℝ) • (M + M.transpose)
def devStrain (M : M3) : M3 :=
  symStrain M - ((1 / 3 : ℝ) * M.trace) • (1 : M3)
def fderivMatrix (χ : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => (fderiv ℝ χ x (EuclideanSpace.single j 1)) i
def divE3 (u : E3 → E3) (x : E3) : ℝ :=
  (fderivMatrix u x).trace
def laplacianE3 (ψ : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
def hessianE3 (ψ : E3 → ℝ) (x : E3) : M3 :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)
def gradE3 (w : E3 → ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 fun i => fderiv ℝ w x (EuclideanSpace.single i 1)
def volReal (Ω : Set E3) : ℝ :=
  (volume Ω).toReal
def volAvg (Ω : Set E3) (f : E3 → ℝ) : ℝ :=
  (volReal Ω)⁻¹ * (∫ x in Ω, f x)
def areaReal (Ω₂ : Set E2) : ℝ :=
  (volume Ω₂).toReal
def equivBallRadius (Ω : Set E3) : ℝ :=
  (3 * volReal Ω / (4 * Real.pi)) ^ ((1 : ℝ) / 3)
def D_iso (F : M3) : ℝ :=
  frobNormSq F - 3 * (F.det) ^ ((2 : ℝ) / 3)
def W_mix (kBT v_s χ J : ℝ) : ℝ :=
  (kBT / v_s) * ((J - 1) * Real.log (1 - 1 / J) + χ * (1 - 1 / J))
def W_mix_deriv (kBT v_s χ J : ℝ) : ℝ :=
  (kBT / v_s) * (Real.log (1 - 1 / J) + 1 / J + χ / J ^ 2)
def W_mix_max (kBT v_s χ : ℝ) : ℝ :=
  -sInf ((fun J => W_mix kBT v_s χ J) '' Set.Ioi (1 : ℝ))
def W_FR (kBT v_s G χ α f_ion : ℝ) (F : M3) : ℝ :=
  (G / 2) * (frobNormSq F - 3 - 2 * α * Real.log F.det)
    + W_mix kBT v_s χ F.det
    - (kBT / v_s) * f_ion * Real.log F.det
def Psi_iso (kBT v_s G χ α f_ion μ J : ℝ) : ℝ :=
  (G / 2) * (3 * J ^ ((2 : ℝ) / 3) - 3 - 2 * α * Real.log J)
    + W_mix kBT v_s χ J
    - (kBT / v_s) * f_ion * Real.log J
    - (μ / v_s) * (J - 1)
def Psi_iso_deriv (kBT v_s G χ α f_ion μ J : ℝ) : ℝ :=
  G * (J ^ (-(1 : ℝ) / 3) - α / J)
    + W_mix_deriv kBT v_s χ J
    - (kBT / v_s) * f_ion / J
    - μ / v_s
def Psi_iso_min (kBT v_s G χ α f_ion μ : ℝ) : ℝ :=
  sInf ((fun J => Psi_iso kBT v_s G χ α f_ion μ J) '' Set.Ioi (1 : ℝ))
def E_dist (Ω₀ : Set E3) (G : E3 → ℝ) (F : E3 → M3) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω₀, G x * D_iso (F x))
def Omega_FR (Ω₀ : Set E3) (kBT v_s α f_ion μ : ℝ) (G χ : E3 → ℝ) (F : E3 → M3) : ℝ :=
  ∫ x in Ω₀, (W_FR kBT v_s (G x) (χ x) α f_ion (F x) - (μ / v_s) * ((F x).det - 1))
def a_eff (kBT v_s G α f_ion : ℝ) : ℝ :=
  G * α * v_s / kBT + f_ion
def chi_supp (kBT v_s G α f_ion : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.sqrt (a_eff kBT v_s G α f_ion)) ^ 2
def Phi (kBT v_s a_eff_val χ J : ℝ) : ℝ :=
  -(kBT / v_s) * a_eff_val * Real.log J + W_mix kBT v_s χ J
def Phi_biconjugate (kBT v_s a_eff_val χ J : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ a b : ℝ, (∀ s : ℝ, 1 < s → a * s + b ≤ Phi kBT v_s a_eff_val χ s) ∧ y = a * J + b }
structure NullLagrangianDeformation (Ω₀ : Set E3) (Fbar : M3) where
  gradU : E3 → M3
  hgradU_int : ∀ i j : Fin 3, IntegrableOn (fun x => gradU x i j) Ω₀ volume
  hgradU_sq_int : IntegrableOn (fun x => frobNormSq (gradU x)) Ω₀ volume
  hJ_int : IntegrableOn (fun x => (Fbar + gradU x).det) Ω₀ volume
  hJ23_int : IntegrableOn (fun x => ((Fbar + gradU x).det) ^ ((2 : ℝ) / 3)) Ω₀ volume
  hJ_gt_one : ∀ᵐ x ∂(volume.restrict Ω₀), 1 < (Fbar + gradU x).det
  hmean_gradU : ∀ i j : Fin 3, (∫ x in Ω₀, gradU x i j) = 0
  hball_det : volAvg Ω₀ (fun x => (Fbar + gradU x).det) = Fbar.det
def NullLagrangianDeformation.F {Ω₀ : Set E3} {Fbar : M3}
    (D : NullLagrangianDeformation Ω₀ Fbar) (x : E3) : M3 :=
  Fbar + D.gradU x
def productSlab (Ω₂ : Set E2) (H : ℝ) : Set E3 :=
  { X : E3 | WithLp.toLp 2 ![X 0, X 1] ∈ Ω₂ ∧ X 2 ∈ Set.Ioo (0 : ℝ) H }
def halfCylinder (Ω₂ : Set E2) : Set E3 :=
  { x : E3 | WithLp.toLp 2 ![x 0, x 1] ∈ Ω₂ ∧ 0 < x 2 }
structure ConfinedSlabData (Ω₀ : Set E3) (H areaOmega : ℝ) where
  chi3 : E3 → ℝ
  d3chi3 : E3 → ℝ
  J : E3 → ℝ
  ImgSpace : Type
  instMeas : MeasurableSpace ImgSpace
  μImg : Measure ImgSpace
  targetHeight : ImgSpace → ℝ
  imgSet : Set ImgSpace
  himgSet_meas : MeasurableSet imgSet
  htarget_pos : ∀ x ∈ imgSet, 0 < targetHeight x
  hvol_eq : volReal Ω₀ = areaOmega * H
  hslab_vol : ∀ h : ℝ, 0 < h → (μImg { x | 0 < targetHeight x ∧ targetHeight x < h }).toReal = areaOmega * h
  hslab_fin : ∀ h : ℝ, 0 < h → μImg { x | 0 < targetHeight x ∧ targetHeight x < h } ≠ ⊤
  hslab_meas : ∀ h : ℝ, 0 < h → MeasurableSet { x | 0 < targetHeight x ∧ targetHeight x < h }
  hslab_mom1 : ∀ h : ℝ, 0 < h →
    (∫ x in { x | 0 < targetHeight x ∧ targetHeight x < h }, targetHeight x ∂μImg) =
      (1 / 2 : ℝ) * areaOmega * h ^ 2
  hslab_mom2 : ∀ h : ℝ, 0 < h →
    (∫ x in { x | 0 < targetHeight x ∧ targetHeight x < h }, (targetHeight x) ^ 2 ∂μImg) =
      (1 / 3 : ℝ) * areaOmega * h ^ 3
  hJ_pos : ∀ᵐ X ∂(volume.restrict Ω₀), 0 < J X
  hJ_int : IntegrableOn J Ω₀ volume
  hJ2_int : IntegrableOn (fun X => (J X) ^ 2) Ω₀ volume
  hchi3_nonneg : ∀ᵐ X ∂(volume.restrict Ω₀), 0 ≤ chi3 X
  hchi3_sq_int : IntegrableOn (fun X => (chi3 X) ^ 2) Ω₀ volume
  hd3_sq_int : IntegrableOn (fun X => (d3chi3 X) ^ 2) Ω₀ volume
  hchi3J_int : IntegrableOn (fun X => chi3 X * J X) Ω₀ volume
  htarget_int_E : IntegrableOn targetHeight imgSet μImg
  hcov_vol : (μImg imgSet).toReal = ∫ X in Ω₀, J X
  hcov_fin : μImg imgSet ≠ ⊤
  hcov_mom1 : (∫ X in Ω₀, chi3 X * J X) = ∫ x in imgSet, targetHeight x ∂μImg
  hpoincare_1d :
    (∫ X in Ω₀, (chi3 X) ^ 2) ≤ (4 * H ^ 2 / Real.pi ^ 2) * (∫ X in Ω₀, (d3chi3 X) ^ 2)
attribute [instance] ConfinedSlabData.instMeas
def mushroomRadialG (ρ R : ℝ) : ℝ :=
  if R ≤ ρ then ((1 - ρ) / ρ) * R else (1 - ρ) + (ρ / (1 - ρ)) * (R - ρ)
def mushroomHatS (ρ R : ℝ) : ℝ :=
  if R ≤ ρ / 2 then 1 else if R ≤ ρ then 2 * (1 - R / ρ) else 0
def mushroomEta (Z : ℝ) : ℝ :=
  if Z ≤ 1 / 4 then 0 else if Z ≤ 3 / 4 then 2 * (Z - 1 / 4) else 1
def mushroomR (ρ R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then (1 - mushroomEta Z) * R + mushroomEta Z * mushroomRadialG ρ R
  else mushroomRadialG ρ R
def mushroomZ (ρ h R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then Z
  else 3 / 4 + (Z - 3 / 4) * (1 + 4 * h * mushroomHatS ρ R)
def mushroomMap (ρ h : ℝ) (X : E3) : E3 :=
  let R := Real.sqrt (X 0 ^ 2 + X 1 ^ 2)
  let Z := X 2
  let scale := if R = 0 then 0 else mushroomR ρ R Z / R
  WithLp.toLp 2 ![scale * X 0, scale * X 1, mushroomZ ρ h R Z]
def unitCylinder : Set E3 :=
  { X : E3 | X 0 ^ 2 + X 1 ^ 2 < 1 ∧ X 2 ∈ Set.Ioo (0 : ℝ) 1 }
def mushroomRadialGDeriv (ρ R : ℝ) : ℝ :=
  if R ≤ ρ then (1 - ρ) / ρ else ρ / (1 - ρ)
def mushroomD3z (ρ h R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then 1 else 1 + 4 * h * mushroomHatS ρ R
def mushroomJac (ρ h R Z : ℝ) : ℝ :=
  let r := mushroomR ρ R Z
  let dr := if Z ≤ 3 / 4 then (1 - mushroomEta Z) + mushroomEta Z * mushroomRadialGDeriv ρ R
            else mushroomRadialGDeriv ρ R
  (r / R) * dr * mushroomD3z ρ h R Z
def cylAvg (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ Z in Set.Ioo (0 : ℝ) 1, (∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R))
def matVecMul (A : M3) (v : E3) : E3 :=
  WithLp.toLp 2 (A.mulVec v.ofLp)
def quadForm3 (A : M3) (v : E3) : ℝ :=
  inner ℝ v (matVecMul A v)
def M_ref_tensor (F : M3) (κ η_s : ℝ) : M3 :=
  ((F.det * κ) / η_s) • (F.transpose * F)⁻¹
def M_ref_inv_tensor (F : M3) (κ η_s : ℝ) : M3 :=
  (η_s / (F.det * κ)) • (F.transpose * F)
def piolaFlux (F : M3) (q : E3) : E3 :=
  F.det • matVecMul F⁻¹ q
def D_ref_total (Ω₀ : Set E3) (T : ℝ) (Q : E3 → ℝ → E3) (Minv : E3 → ℝ → M3) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, quadForm3 (Minv X t) (Q X t))
def weightedMobilityEnergy (Ω₀ : Set E3) (T : ℝ) (gradW : E3 → E3) (Mref : E3 → ℝ → M3) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, quadForm3 (Mref X t) (gradW X))
def tauGeom (ΔJ tors M_max E_mix : ℝ) : ℝ :=
  (ΔJ ^ 2 * tors) / (M_max * E_mix)
def P_max_ceiling (E_mix η_qs τ_geom : ℝ) : ℝ :=
  E_mix * η_qs ^ 2 / (4 * τ_geom)
def ballTorsionalRigidity (R : ℝ) : ℝ :=
  (4 * Real.pi / 45) * R ^ 5
def PolyaIsoperimetricProp (Ω : Set E3) (T_Ω : ℝ) : Prop :=
  T_Ω ≤ ballTorsionalRigidity (equivBallRadius Ω)
def similarityMap (y₀ : E3) (c : ℝ) (R : M3) (X : E3) : E3 :=
  y₀ + c • matVecMul R X
def sphereInversionMap (y₀ X₀ : E3) (c : ℝ) (O : M3) (X : E3) : E3 :=
  y₀ + c • matVecMul O ((‖X - X₀‖ ^ 2)⁻¹ • (X - X₀))
def IsFlatMobiusJacobian (Ω₀ : Set E3) (J_free : E3 → ℝ) : Prop :=
  (∃ c : ℝ, 1 < c ∧ ∀ᵐ X ∂(volume.restrict Ω₀), J_free X = c ^ 3) ∨
  (∃ (X₀ : E3) (c : ℝ),
    X₀ ∉ closure Ω₀ ∧
    0 < c ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ Ω₀, ‖X - X₀‖ ^ 6 + δ ≤ c ^ 3) ∧
    ∀ᵐ X ∂(volume.restrict Ω₀), J_free X = c ^ 3 / ‖X - X₀‖ ^ 6)
def ReshetnyakLiouvilleProp (Ω₀ : Set E3) (F : E3 → M3) : Prop :=
  (∀ᵐ X ∂(volume.restrict Ω₀), 1 < (F X).det ∧ ∃ R : M3, IsSO3 R ∧ F X = ((F X).det) ^ ((1 : ℝ) / 3) • R) →
  (∃ (c : ℝ) (R : M3), 0 < c ∧ IsSO3 R ∧
    ∀ᵐ X ∂(volume.restrict Ω₀), F X = c • R) ∨
  (∃ (X₀ : E3) (c : ℝ) (O : M3), X₀ ∉ Ω₀ ∧ 0 < c ∧ IsO3Neg O ∧
    ∀ᵐ X ∂(volume.restrict Ω₀),
      (F X).det = c ^ 3 / ‖X - X₀‖ ^ 6)
def conformalKillingField (a rot b : E3) (lam : ℝ) (x : E3) : E3 :=
  a + cross3 rot x + lam • x + (2 * inner ℝ b x) • x - (‖x‖ ^ 2) • b
def ckTrialField (K c₀ : ℝ) (c : E3) (x : E3) : E3 :=
  (c₀ / (3 * K)) • x + (1 / (3 * K)) • ((inner ℝ c x) • x - ((1 / 2 : ℝ) * ‖x‖ ^ 2) • c)
def cosseratStiffness (ℓ : ℕ) : ℝ :=
  (2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (3 * (2 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) + 3))
def sphereComplianceEig (K G : ℝ) (ℓ : ℕ) : ℝ :=
  1 / (K + cosseratStiffness ℓ * G)
abbrev L2Dom (Ω : Set E3) := Lp ℝ 2 (volume.restrict Ω)
abbrev M3Euc := EuclideanSpace ℝ (Fin 3 × Fin 3)
def m3ToEuc (A : M3) : M3Euc :=
  WithLp.toLp 2 fun ij : Fin 3 × Fin 3 => A ij.1 ij.2
abbrev L2Mat (Ω : Set E3) := Lp M3Euc 2 (volume.restrict Ω)
abbrev L2Vec (Ω : Set E3) := Lp E3 2 (volume.restrict Ω)
def elasticEnergy (Ω : Set E3) (K G : ℝ) (ed : L2Mat Ω × L2Dom Ω) : ℝ :=
  2 * G * ‖ed.1‖ ^ 2 + K * ‖ed.2‖ ^ 2
def complianceQ (Ω : Set E3) (K G : ℝ) (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω) : ℝ :=
  sSup { y : ℝ | ∃ ed ∈ E, y = 2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed }
def fundamentalRate (Ω : Set E3) (K G κ_D : ℝ)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ) : ℝ :=
  κ_D * sInf { r : ℝ | ∃ p ∈ V, p ≠ 0 ∧ r = dirE p / complianceQ Ω K G E p }
def dirichletLambda1 (Ω : Set E3) (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ p ∈ V, p ≠ 0 ∧ r = dirE p / ‖p‖ ^ 2 }
def saintVenantTorsion (Ω : Set E3) (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (oneDom : L2Dom Ω) : ℝ :=
  sSup { r : ℝ | ∃ w ∈ V, w ≠ 0 ∧ r = (inner ℝ oneDom w) ^ 2 / dirE w }
def FaberKrahnProp (Ω : Set E3) (lam1 : ℝ) : Prop :=
  Real.pi ^ 2 / (equivBallRadius Ω) ^ 2 ≤ lam1
def harmonicCarrier (Ω : Set E3) : Set (L2Dom Ω) :=
  { h : L2Dom Ω | ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → (∫ x in Ω, h x * laplacianE3 ψ x) = 0 }
theorem harmonicSubspace_closed (Ω : Set E3) :
    (∀ f g : L2Dom Ω, f ∈ harmonicCarrier Ω → g ∈ harmonicCarrier Ω → f + g ∈ harmonicCarrier Ω) ∧
    ((0 : L2Dom Ω) ∈ harmonicCarrier Ω) ∧
    (∀ (c : ℝ) (f : L2Dom Ω), f ∈ harmonicCarrier Ω → c • f ∈ harmonicCarrier Ω) := by sorry
def harmonicSubspace (Ω : Set E3) : Submodule ℝ (L2Dom Ω) where
  carrier := harmonicCarrier Ω
  add_mem' hf hg := (harmonicSubspace_closed Ω).1 _ _ hf hg
  zero_mem' := (harmonicSubspace_closed Ω).2.1
  smul_mem' c f hf := (harmonicSubspace_closed Ω).2.2 c f hf
def affinePressureCarrier (Ω : Set E3) : Set (L2Dom Ω) :=
  { p : L2Dom Ω | ∃ (c₀ : ℝ) (c : E3), ∀ᵐ x ∂(volume.restrict Ω), p x = c₀ + inner ℝ c x }
theorem affinePressureSubspace_closed (Ω : Set E3) :
    (∀ p q : L2Dom Ω, p ∈ affinePressureCarrier Ω → q ∈ affinePressureCarrier Ω →
      p + q ∈ affinePressureCarrier Ω) ∧
    ((0 : L2Dom Ω) ∈ affinePressureCarrier Ω) ∧
    (∀ (r : ℝ) (p : L2Dom Ω), p ∈ affinePressureCarrier Ω → r • p ∈ affinePressureCarrier Ω) := by sorry
def affinePressureSubspace (Ω : Set E3) : Submodule ℝ (L2Dom Ω) where
  carrier := affinePressureCarrier Ω
  add_mem' hp hq := (affinePressureSubspace_closed Ω).1 _ _ hp hq
  zero_mem' := (affinePressureSubspace_closed Ω).2.1
  smul_mem' r p hp := (affinePressureSubspace_closed Ω).2.2 r p hp
theorem affinePressureSubspace_hasOrthogonalProjection (Ω : Set E3) :
    (affinePressureSubspace Ω).HasOrthogonalProjection := by sorry
def canonicalProjP1 (Ω : Set E3) : L2Dom Ω →L[ℝ] L2Dom Ω :=
  @Submodule.starProjection ℝ (L2Dom Ω) _ _ _ (affinePressureSubspace Ω)
    (affinePressureSubspace_hasOrthogonalProjection Ω)
def doubleFactOdd (n : ℕ) : ℕ :=
  (2 * n + 1).doubleFactorial
def sphericalBesselCoeff (ℓ k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((2 ^ k * k.factorial : ℝ) * (doubleFactOdd (ℓ + k) : ℝ))
def sphericalBesselG (ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, sphericalBesselCoeff ℓ k * x ^ (2 * k)
def sphericalBesselJ (ℓ : ℕ) (x : ℝ) : ℝ :=
  x ^ ℓ * sphericalBesselG ℓ x
def sphericalBesselFirstZero (ℓ : ℕ) : ℝ :=
  sInf { x : ℝ | 0 < x ∧ sphericalBesselJ ℓ x = 0 }

namespace Paper
theorem theorem_1_part1a
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (S : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hS_sa : IsSelfAdjoint S)
    (hS_Q : ∀ p : L2Dom Ω, inner ℝ p (S p) = complianceQ Ω K G E p)
    (hS_riesz : ∀ (p : L2Dom Ω) (e : L2Mat Ω) (d : L2Dom Ω),
      (e, d) ∈ E →
      (∀ ed ∈ E, 2 * G * inner ℝ e ed.1 + K * inner ℝ d ed.2 = inner ℝ p ed.2) →
      S p = d)
    (hH02_plancherel : ∀ p_perp ∈ (harmonicSubspace Ω)ᗮ,
      ∃ e_psi : L2Mat Ω, (e_psi, p_perp) ∈ E ∧
        ∀ ed ∈ E, inner ℝ e_psi ed.1 = (2 / 3 : ℝ) * inner ℝ p_perp ed.2)
    {p_harm p_perp : L2Dom Ω}
    (hharm : p_harm ∈ harmonicSubspace Ω)
    (hperp : p_perp ∈ (harmonicSubspace Ω)ᗮ) :
    let M := K + (4 / 3 : ℝ) * G
    S p_perp = M⁻¹ • p_perp ∧
    complianceQ Ω K G E (p_harm + p_perp) =
      M⁻¹ * ‖p_perp‖ ^ 2 + complianceQ Ω K G E p_harm := by sorry
theorem theorem_1_part1b
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hNewtonian : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)
    {p₁ p_tilde : L2Dom Ω}
    (hp₁ : p₁ ∈ affinePressureSubspace Ω)
    (hpt : p_tilde ∈ (affinePressureSubspace Ω)ᗮ) :
    let M := K + (4 / 3 : ℝ) * G
    let p := p₁ + p_tilde
    M⁻¹ * ‖p‖ ^ 2 + (4 * G / (3 * K * M)) * ‖p₁‖ ^ 2 ≤ complianceQ Ω K G E p ∧
    complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2 := by sorry
theorem theorem_1_part1c
    {Ω : Set E3} (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volReal Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K G κ_D : ℝ} (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ_D)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hNewtonian : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)
    (V : Submodule ℝ (L2Dom Ω))
    (dirBilin : L2Dom Ω → L2Dom Ω → ℝ)
    (hSym : ∀ u v, dirBilin u v = dirBilin v u)
    (hAdd : ∀ u v w, dirBilin (u + v) w = dirBilin u w + dirBilin v w)
    (hSmul : ∀ (c : ℝ) u v, dirBilin (c • u) v = c * dirBilin u v)
    (hPos : ∀ u ∈ V, u ≠ 0 → 0 < dirBilin u u)
    (oneDom : L2Dom Ω) (hone_mem : oneDom ∈ affinePressureSubspace Ω)
    (hone_ae : ∀ᵐ x ∂(volume.restrict Ω), oneDom x = 1)
    (hone_norm : ‖oneDom‖ ^ 2 = volReal Ω)
    (u₁ : L2Dom Ω) (hu₁_mem : u₁ ∈ V) (hu₁_ne : u₁ ≠ 0)
    (hu₁_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₁ x)
    (hu₁_eig : dirBilin u₁ u₁ = dirichletLambda1 Ω V (fun p => dirBilin p p) * ‖u₁‖ ^ 2)
    (invLap : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hinv_mem : ∀ f : L2Dom Ω, invLap f ∈ V)
    (hinv_weak : ∀ (f : L2Dom Ω) (v : L2Dom Ω), v ∈ V → dirBilin (invLap f) v = inner ℝ f v)
    (hinv_inj : ∀ f : L2Dom Ω, f ≠ 0 → invLap f ≠ 0)
    (hlam1_pos : 0 < dirichletLambda1 Ω V (fun p => dirBilin p p))
    (hFaberKrahn : FaberKrahnProp Ω (dirichletLambda1 Ω V (fun p => dirBilin p p)))
    (hPolya : PolyaIsoperimetricProp Ω (saintVenantTorsion Ω V (fun p => dirBilin p p) oneDom)) :
    let dirE : L2Dom Ω → ℝ := fun p => dirBilin p p
    let M := K + (4 / 3 : ℝ) * G
    let ω₁ := fundamentalRate Ω K G κ_D E V dirE
    let τ₁ := ω₁⁻¹
    let lam1 := dirichletLambda1 Ω V dirE
    let T_Ω := saintVenantTorsion Ω V dirE oneDom
    let γ_P1 := ‖canonicalProjP1 Ω u₁‖ ^ 2 / ‖u₁‖ ^ 2
    let lamMaxP1 := sSup { r : ℝ | ∃ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 ∧
      r = inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2 }
    (∀ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 →
      (inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2) / (κ_D * K) ≤ τ₁) ∧
    (0 < γ_P1 ∧ γ_P1 ≤ 1 ∧
      ω₁ ≤ (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) ∧
      (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) < κ_D * M * lam1) ∧
    τ₁ ≤ 1 / (κ_D * K * lam1) ∧
    1 / (κ_D * K * lam1) ≤ (equivBallRadius Ω) ^ 2 / (Real.pi ^ 2 * κ_D * K) ∧
    T_Ω / volReal Ω ≤ (equivBallRadius Ω) ^ 2 / 15 ∧
    (T_Ω / (κ_D * K * volReal Ω) ≤ lamMaxP1 / (κ_D * K) ∧
      lamMaxP1 / (κ_D * K) ≤ τ₁) := by sorry
theorem theorem_1_part2a
    {Ω : Set E3} {K G C_CK : ℝ} (hK : 0 < K) (hG : 0 < G) (hCCK : 0 < C_CK)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (S : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hS_sa : IsSelfAdjoint S)
    (hS_Q : ∀ p : L2Dom Ω, inner ℝ p (S p) = complianceQ Ω K G E p)
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hKorn_quot : ∀ ed ∈ E, ∃ v_d ∈ affinePressureSubspace Ω,
      ‖ed.2 - v_d‖ ≤ Real.sqrt 3 * C_CK * ‖ed.1‖) :
    (∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      complianceQ Ω K G E p_tilde ≤ (3 * C_CK ^ 2 / (2 * G)) * ‖p_tilde‖ ^ 2) ∧
    (∀ p₁ ∈ affinePressureSubspace Ω, K • S p₁ = p₁) ∧
    ‖K • S - canonicalProjP1 Ω‖ ≤ (3 * C_CK ^ 2 / 2) * (K / G) := by sorry
theorem theorem_1_part2a_weyl_limit
    {C : ℝ} (hC : 0 ≤ C)
    (μ : ℕ → ℝ) (hμ_zero : ∀ k : ℕ, 4 ≤ k → μ k = 0)
    (tau_scaled : ℝ → ℕ → ℝ)
    (hWeyl : ∀ (r : ℝ) (k : ℕ), 0 < r → |tau_scaled r k - μ k| ≤ C * r) :
    (∀ k : ℕ, k < 4 → Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ k))) ∧
    (∀ k : ℕ, 4 ≤ k → Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by sorry
theorem theorem_1_part2b
    {Ω : Set E3} {K G κ_D c_CK : ℝ} (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ_D) (hc : 0 < c_CK)
    (E_clamp : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hcoerc : ∀ ed ∈ E_clamp, c_CK * ‖ed.2‖ ^ 2 ≤ 2 * ‖ed.1‖ ^ 2)
    (V_mix : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hV_nontriv : ∃ p ∈ V_mix, p ≠ 0)
    (hdirE_pos : ∀ p ∈ V_mix, p ≠ 0 → 0 < dirE p)
    (hQ_pos : ∀ p ∈ V_mix, p ≠ 0 → 0 < complianceQ Ω K G E_clamp p)
    (hlam_pos : 0 < dirichletLambda1 Ω V_mix dirE) :
    (∀ p : L2Dom Ω, complianceQ Ω K G E_clamp p ≤ (K + c_CK * G)⁻¹ * ‖p‖ ^ 2) ∧
    (fundamentalRate Ω K G κ_D E_clamp V_mix dirE)⁻¹ ≤
      1 / (κ_D * (K + c_CK * G) * dirichletLambda1 Ω V_mix dirE) ∧
    1 / (κ_D * (K + c_CK * G) * dirichletLambda1 Ω V_mix dirE) ≤
      1 / (κ_D * c_CK * G * dirichletLambda1 Ω V_mix dirE) := by sorry
theorem theorem_1_part2c
    {Ω : Set E3} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K G κ_D : ℝ} (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ_D)
    (E_free E_clamped : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (oneDom : L2Dom Ω)
    (hdirE_pos : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (hlam1_pos : 0 < dirichletLambda1 Ω V dirE)
    (hH01_curl_div : ∀ ed ∈ E_clamped, (4 / 3 : ℝ) * ‖ed.2‖ ^ 2 ≤ 2 * ‖ed.1‖ ^ 2)
    (hH01_div_zero : ∀ ed ∈ E_clamped, inner ℝ oneDom ed.2 = 0)
    (hLaxMilgram : ∀ p : L2Dom Ω, ∃ ed ∈ E_clamped,
      complianceQ Ω K G E_clamped p = 2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed)
    (hQclamp_pos : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E_clamped p)
    (p_star : L2Dom Ω) (hp_mem : p_star ∈ V) (hp_ne : p_star ≠ 0)
    (hp_min : fundamentalRate Ω K G κ_D E_clamped V dirE =
      κ_D * (dirE p_star / complianceQ Ω K G E_clamped p_star))
    (hp_eig_sign : dirE p_star = dirichletLambda1 Ω V dirE * ‖p_star‖ ^ 2 →
      inner ℝ oneDom p_star ≠ 0)
    (hCK_mem_free : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E_free)
    (hNewtonian_free : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E_free ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)
    (hone_mem : oneDom ∈ affinePressureSubspace Ω)
    (hone_ae : ∀ᵐ x ∂(volume.restrict Ω), oneDom x = 1)
    (u₁ : L2Dom Ω) (hu₁_mem : u₁ ∈ V) (hu₁_ne : u₁ ≠ 0)
    (hu₁_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u₁ x)
    (hu₁_eig : dirE u₁ = dirichletLambda1 Ω V dirE * ‖u₁‖ ^ 2) :
    let M := K + (4 / 3 : ℝ) * G
    let lam1 := dirichletLambda1 Ω V dirE
    let γ_P1 := ‖canonicalProjP1 Ω u₁‖ ^ 2 / ‖u₁‖ ^ 2
    (∀ p : L2Dom Ω, complianceQ Ω K G E_clamped p ≤ M⁻¹ * ‖p‖ ^ 2) ∧
    (∀ p : L2Dom Ω, inner ℝ oneDom p ≠ 0 → complianceQ Ω K G E_clamped p < M⁻¹ * ‖p‖ ^ 2) ∧
    (0 < γ_P1 ∧ γ_P1 ≤ 1 ∧
      fundamentalRate Ω K G κ_D E_free V dirE ≤
        (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) ∧
      (κ_D * M * lam1) / (1 + (4 * G / (3 * K)) * γ_P1) < κ_D * M * lam1 ∧
      κ_D * M * lam1 < fundamentalRate Ω K G κ_D E_clamped V dirE) := by sorry
theorem theorem_1_part3_cosserat_stiffness :
    cosseratStiffness 0 = 0 ∧
    cosseratStiffness 1 = 0 ∧
    cosseratStiffness 2 = 4 / 57 ∧
    (4 / 3 : ℝ) / cosseratStiffness 2 = 19 ∧
    (∀ ℓ : ℕ, 0 ≤ cosseratStiffness ℓ ∧ cosseratStiffness ℓ < 1 / 3) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → 0 < cosseratStiffness ℓ) ∧
    Tendsto cosseratStiffness atTop (nhds (1 / 3 : ℝ)) := by sorry
theorem theorem_1_part3_ansatz_exact
    {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ A B C : ℝ,
      let d_ℓ := 2 * (ℓ : ℝ) * A + ((ℓ : ℝ) + 3) * B
      d_ℓ = sphereComplianceEig K G ℓ ∧
      G * ((4 * (ℓ : ℝ) + 2) * A + 2 * B) + (K + G / 3) * d_ℓ = 1 ∧
      2 * (ℓ : ℝ) * A + B + 2 * ((ℓ : ℝ) - 1) * C = 0 ∧
      (K + G / 3) * d_ℓ - G * B = 1 := by sorry
theorem theorem_1_part3_char_eq_iff
    {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) {α : ℝ} (hα : 0 < α) :
    let M := K + (4 / 3 : ℝ) * G
    let d_ℓ := sphereComplianceEig K G ℓ
    (∃ A₀ c_ℓ : ℝ, (A₀ ≠ 0 ∨ c_ℓ ≠ 0) ∧
      A₀ * sphericalBesselJ ℓ α = (M * d_ℓ - 1) * c_ℓ ∧
      M * d_ℓ * c_ℓ = (2 * (ℓ : ℝ) + 3) * A₀ * (∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (ℓ + 2) * sphericalBesselJ ℓ (α * ρ))) ↔
    ((K + (4 / 3 : ℝ) * G) / (((4 / 3 : ℝ) - cosseratStiffness ℓ) * G)) * sphericalBesselJ ℓ α =
      (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α / α) := by sorry
theorem theorem_1_part3_asymptotes :
    ∃ α₁ : ℕ → ℝ → ℝ,
      (∀ (ℓ : ℕ) (r : ℝ), 0 < r →
        0 < α₁ ℓ r ∧ α₁ ℓ r < sphericalBesselFirstZero ℓ ∧
        ((r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) * sphericalBesselJ ℓ (α₁ ℓ r) =
          (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) (α₁ ℓ r) / α₁ ℓ r) ∧
        ∀ α : ℝ, 0 < α → α < sphericalBesselFirstZero ℓ →
          ((r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) * sphericalBesselJ ℓ α =
            (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α / α) →
          α = α₁ ℓ r) ∧
      Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (α₁ 0 r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 15) ∧
      Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (α₁ 1 r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 35) ∧
      (∀ ℓ : ℕ, 2 ≤ ℓ →
        ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < sphericalBesselFirstZero ℓ ∧
          (4 / (4 - 3 * cosseratStiffness ℓ)) * sphericalBesselJ ℓ α₀ =
            (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α₀ / α₀) ∧
          Tendsto (fun r : ℝ => (r + 4 / 3 : ℝ) * (α₁ ℓ r) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 / 3 : ℝ) * α₀ ^ 2))) := by sorry
theorem theorem_2_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    {F₁ : E3 → M3}
    (hJ₁ : ∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F₁ x).det)
    (hD₁_int : IntegrableOn (fun x => G x * D_iso (F₁ x)) Ω₀ volume)
    (hPsi₁_int : IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F₁ x).det) Ω₀ volume)
    {Ω₀_val W_out D_visc : ℝ}
    (hDvisc : 0 ≤ D_visc)
    (hbal : Omega_FR Ω₀ kBT v_s α f_ion μ G χ F₁ + W_out + D_visc = Ω₀_val) :
    W_out ≤ Ω₀_val - (∫ x in Ω₀, Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)
        - E_dist Ω₀ G F₁ - D_visc ∧
    (Ω₀_val = 0 → μ = 0 → f_ion = 0 → α ≤ 1 →
      W_out / volReal Ω₀ ≤ -volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) ∧
      -volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α 0 0) <
        volAvg Ω₀ (fun x => W_mix_max kBT v_s (χ x)) ∧
      ((∀ᵐ x ∂(volume.restrict Ω₀), χ x ≤ (1 / 2 : ℝ)) →
        W_out / volReal Ω₀ < (kBT / v_s) * (1 - volAvg Ω₀ χ))) := by sorry
theorem theorem_2_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ δ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0) (hδ : 0 < δ)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    {F : E3 → M3}
    (hF_meas : AEStronglyMeasurable F (volume.restrict Ω₀))
    (hFsq_int : IntegrableOn (fun x => frobNormSq (F x)) Ω₀ volume)
    (hJ_int : IntegrableOn (fun x => (F x).det) Ω₀ volume)
    (hJ_essinf : ∀ᵐ x ∂(volume.restrict Ω₀), 1 + δ ≤ (F x).det)
    (hstat : HasDerivAt
      (fun ε : ℝ => Omega_FR Ω₀ kBT v_s α f_ion μ G χ (fun x => (1 + ε) • F x)) 0 0) :
    (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) =
      -(1 / 3 : ℝ) * (∫ x in Ω₀, G x * D_iso (F x)) ∧
    (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) ≤ 0 ∧
    (0 < E_dist Ω₀ G F →
      (∫ x in Ω₀, (F x).det * Psi_iso_deriv kBT v_s (G x) (χ x) α f_ion μ (F x).det) < 0) := by sorry
theorem theorem_2_part3
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {H areaOmega : ℝ} (hH : 0 < H) (hArea : 0 < areaOmega)
    (S : ConfinedSlabData Ω₀ H areaOmega) :
    (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 ≤
      volAvg Ω₀ (fun X => (S.J X) ^ 2) * volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) ∧
    (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 / volAvg Ω₀ (fun X => (S.J X) ^ 2) ≤
      volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2) ∧
    (∀ J₀ : ℝ, 0 < J₀ → (∀ᵐ X ∂(volume.restrict Ω₀), S.J X = J₀) →
      IntegrableOn (fun x => (S.targetHeight x) ^ 2) S.imgSet S.μImg →
      (∫ X in Ω₀, (S.chi3 X) ^ 2 * S.J X) = (∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) →
      (Real.pi ^ 2 / 12) * J₀ ^ 2 ≤ volAvg Ω₀ (fun X => (S.d3chi3 X) ^ 2)) ∧
    (∀ (F : E3 → M3),
      IntegrableOn (fun X => frobNormSq (F X)) Ω₀ volume →
      (∀ᵐ X ∂(volume.restrict Ω₀), (F X 0 0) ^ 2 + (F X 1 1) ^ 2 + (S.d3chi3 X) ^ 2 ≤ frobNormSq (F X)) →
      IntegrableOn (fun X => (F X 0 0) ^ 2 + (F X 1 1) ^ 2) Ω₀ volume →
      2 ≤ volAvg Ω₀ (fun X => (F X 0 0) ^ 2 + (F X 1 1) ^ 2) →
      2 + (Real.pi ^ 2 / 16) * (volAvg Ω₀ S.J) ^ 4 / volAvg Ω₀ (fun X => (S.J X) ^ 2) ≤
        volAvg Ω₀ (fun X => frobNormSq (F X)) ∧
      (∀ J₀ : ℝ, 0 < J₀ → (∀ᵐ X ∂(volume.restrict Ω₀), S.J X = J₀) →
        IntegrableOn (fun x => (S.targetHeight x) ^ 2) S.imgSet S.μImg →
        (∫ X in Ω₀, (S.chi3 X) ^ 2 * S.J X) = (∫ x in S.imgSet, (S.targetHeight x) ^ 2 ∂S.μImg) →
        2 + (Real.pi ^ 2 / 12) * J₀ ^ 2 ≤ volAvg Ω₀ (fun X => frobNormSq (F X)))) := by sorry
theorem mushroomMap_injective_and_confined {ρ h : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hh : 0 < h) :
    Set.InjOn (mushroomMap ρ h) unitCylinder ∧
    (∀ X : E3, X 2 = 0 → (mushroomMap ρ h X) 2 = 0) ∧
    (∀ X ∈ unitCylinder,
      (mushroomMap ρ h X) 0 ^ 2 + (mushroomMap ρ h X) 1 ^ 2 < 1 ∧
      (mushroomMap ρ h X) 2 ∈ Set.Ioo (0 : ℝ) (1 + h)) := by sorry
theorem mushroomMap_asymptotic_sharpness {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    (∀ h : ℝ, 0 < h → ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ Z ∈ Set.Ioo (0 : ℝ) 1,
      0 < mushroomJac ρ h R Z) ∧
    Tendsto (fun h : ℝ => cylAvg (mushroomJac ρ h) / ((1 - ρ) ^ 2 * h))
      atTop (nhds (7 / 12 : ℝ)) ∧
    Tendsto (fun h : ℝ => cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) /
        (((1 - ρ) ^ 4 / ρ ^ 2) * h ^ 2))
      atTop (nhds (11 / 6 : ℝ)) ∧
    Tendsto (fun h : ℝ => cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) / (ρ ^ 2 * h ^ 2))
      atTop (nhds (11 / 6 : ℝ)) ∧
    Tendsto (fun h : ℝ =>
        ((Real.pi ^ 2 / 16) * (cylAvg (mushroomJac ρ h)) ^ 4 /
          cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2)) /
          cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2))
      atTop (nhds ((2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4)) ∧
    Tendsto (fun r : ℝ => (2401 * Real.pi ^ 2 / 1115136) * (1 - r) ^ 4)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (2401 * Real.pi ^ 2 / 1115136)) := by sorry
theorem theorem_3_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀)
    {T : ℝ} (hT : 0 < T)
    {Q : E3 → ℝ → E3} {Mref Minv : E3 → ℝ → M3}
    (hSym : ∀ X t, (Mref X t).IsSymm)
    (hPD : ∀ X t, ∀ v : E3, v ≠ 0 → 0 < quadForm3 (Mref X t) v)
    (hInv : ∀ X t, Mref X t * Minv X t = 1)
    {w₀ J₀ J₁ : E3 → ℝ} {gradW : E3 → E3}
    (hQ_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hW_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW p.1))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hCross_int : IntegrableOn (fun p : E3 × ℝ => inner ℝ (gradW p.1) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hJdiff_int : IntegrableOn (fun X => w₀ X * (J₁ X - J₀ X)) Ω₀ volume)
    (hweak : (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) =
      ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, inner ℝ (gradW X) (Q X t))) :
    (D_ref_total Ω₀ T Q Minv = 0 →
      (∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)), Q p.1 p.2 = 0) ∧
      (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) = 0) ∧
    (∫ X in Ω₀, w₀ X * (J₁ X - J₀ X)) ^ 2 ≤
      D_ref_total Ω₀ T Q Minv * weightedMobilityEnergy Ω₀ T gradW Mref := by sorry
theorem theorem_3_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀)
    {T M_max T_Ω ΔJ : ℝ} (hT : 0 < T) (hM : 0 < M_max) (hTΩ : 0 < T_Ω)
    {Q : E3 → ℝ → E3} {Mref Minv : E3 → ℝ → M3}
    (hSym : ∀ X t, (Mref X t).IsSymm)
    (hPD : ∀ X t, ∀ v : E3, v ≠ 0 → 0 < quadForm3 (Mref X t) v)
    (hInv : ∀ X t, Mref X t * Minv X t = 1)
    (hMmax : ∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)),
      ∀ v : E3, quadForm3 (Mref p.1 p.2) v ≤ M_max * ‖v‖ ^ 2)
    {w_tor : E3 → ℝ} {gradW_tor : E3 → E3}
    (htor_int : (∫ X in Ω₀, w_tor X) = T_Ω)
    (htor_dir : (∫ X in Ω₀, ‖gradW_tor X‖ ^ 2) = T_Ω)
    (hQ_int : IntegrableOn (fun p : E3 × ℝ => quadForm3 (Minv p.1 p.2) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hW_meas : AEStronglyMeasurable (fun p : E3 × ℝ => quadForm3 (Mref p.1 p.2) (gradW_tor p.1))
      ((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)))
    (hG2_int : IntegrableOn (fun X => ‖gradW_tor X‖ ^ 2) Ω₀ volume)
    (hCross_int : IntegrableOn (fun p : E3 × ℝ => inner ℝ (gradW_tor p.1) (Q p.1 p.2))
      (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T) (volume.prod volume))
    (hweak_tor : ΔJ * (∫ X in Ω₀, w_tor X) =
      ∫ t in Set.Ioo (0 : ℝ) T, (∫ X in Ω₀, inner ℝ (gradW_tor X) (Q X t))) :
    (ΔJ ^ 2 * T_Ω) / (M_max * T) ≤ D_ref_total Ω₀ T Q Minv ∧
    (ΔJ ^ 2 * T_Ω) / (M_max * T) =
      ((volReal Ω₀ * ΔJ) ^ 2 / (volReal Ω₀ ^ 2 * M_max * T)) * T_Ω ∧
    (ΔJ = 0 →
      (D_ref_total Ω₀ T Q Minv = (ΔJ ^ 2 * T_Ω) / (M_max * T) ↔
        ∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)), Q p.1 p.2 = 0)) ∧
    (ΔJ ≠ 0 →
      (D_ref_total Ω₀ T Q Minv = (ΔJ ^ 2 * T_Ω) / (M_max * T) ↔
        (∀ᵐ p ∂((volume.prod volume).restrict (Ω₀ ×ˢ Set.Ioo (0 : ℝ) T)),
          Q p.1 p.2 = (ΔJ / T) • gradW_tor p.1 ∧
          matVecMul (Mref p.1 p.2) (gradW_tor p.1) = M_max • gradW_tor p.1))) := by sorry
theorem theorem_3_part3
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀)
    {T M_max T_Ω ΔJ E_mix η_qs W_out E_dist₁ D_ref F_el_iso₀ F_el_iso₁ F_chem₀ F_chem₁ : ℝ}
    (hT : 0 < T) (hM : 0 < M_max) (hTΩ : 0 < T_Ω) (hΔJ : ΔJ ≠ 0)
    (hEmix : 0 < E_mix) (hη0 : 0 < η_qs) (hη1 : η_qs < 1)
    (hEdist : 0 ≤ E_dist₁)
    (hD_floor : (ΔJ ^ 2 * T_Ω) / (M_max * T) ≤ D_ref)
    (hEmix_def : E_mix = F_chem₀ - F_chem₁)
    (hηqs_def : η_qs = (E_mix - (F_el_iso₁ - F_el_iso₀)) / E_mix)
    (hbal : E_dist₁ + F_el_iso₁ + F_chem₁ + W_out + D_ref = F_el_iso₀ + F_chem₀) :
    let τ_g := tauGeom ΔJ T_Ω M_max E_mix
    let P_max := P_max_ceiling E_mix η_qs τ_g
    let T_ball := ballTorsionalRigidity (equivBallRadius Ω₀)
    let P_max_ball := P_max_ceiling E_mix η_qs (tauGeom ΔJ T_ball M_max E_mix)
    W_out / E_mix ≤ η_qs - τ_g / T ∧
    W_out / T ≤ P_max ∧
    P_max = M_max * E_mix ^ 2 * η_qs ^ 2 / (4 * ΔJ ^ 2 * T_Ω) ∧
    (T = 2 * τ_g / η_qs →
      W_out / E_mix ≤ (1 / 2 : ℝ) * η_qs ∧
      (((ΔJ ^ 2 * T_Ω) / (M_max * T) < D_ref ∨ 0 < E_dist₁) →
        W_out / E_mix < (1 / 2 : ℝ) * η_qs)) ∧
    (PolyaIsoperimetricProp Ω₀ T_Ω →
      P_max_ball ≤ P_max ∧
      P_max_ball / volReal Ω₀ ≤ P_max / volReal Ω₀) := by sorry
theorem theorem_4_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {G : ℝ} (hG : 0 < G) {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    volAvg Ω₀ (fun x => (D.F x).det) = Fbar.det ∧
    (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ≤
      E_dist Ω₀ (fun _ => G) D.F / volReal Ω₀ ∧
    0 ≤ (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ∧
    ((¬ ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω₀), (D.F x).det = c) →
      0 < (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3)))) := by sorry
theorem theorem_4_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion μ : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hχ : χ ≤ chi_supp kBT v_s G α f_ion)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    W_FR kBT v_s G χ α f_ion Fbar ≤ volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) ∧
    Psi_iso kBT v_s G χ α f_ion 0 Fbar.det ≤ W_FR kBT v_s G χ α f_ion Fbar ∧
    (∀ R : M3, IsSO3 R →
      W_FR kBT v_s G χ α f_ion (Fbar.det ^ ((1 : ℝ) / 3) • R) =
        Psi_iso kBT v_s G χ α f_ion 0 Fbar.det) ∧
    (volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) = W_FR kBT v_s G χ α f_ion Fbar ↔
      ∀ᵐ x ∂(volume.restrict Ω₀), D.F x = Fbar) ∧
    (W_FR kBT v_s G χ α f_ion Fbar = Psi_iso kBT v_s G χ α f_ion 0 Fbar.det ↔
      ∃ R : M3, IsSO3 R ∧ Fbar = Fbar.det ^ ((1 : ℝ) / 3) • R) ∧
    Psi_iso kBT v_s G χ α f_ion μ Fbar.det ≤
      W_FR kBT v_s G χ α f_ion Fbar - (μ / v_s) * (Fbar.det - 1) ∧
    W_FR kBT v_s G χ α f_ion Fbar - (μ / v_s) * (Fbar.det - 1) ≤
      Omega_FR Ω₀ kBT v_s α f_ion μ (fun _ => G) (fun _ => χ) D.F / volReal Ω₀ := by sorry
theorem theorem_4_part3
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar)
    (hW_int : IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume) :
    (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - 1) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤
      (G / 2) * (frobNormSq Fbar - 3) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ∧
    (G / 2) * (frobNormSq Fbar - 3) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤
      volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) := by sorry
theorem corollary_1_relax_gap
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G χ α f_ion : ℝ} (hkBT : 0 < kBT) (hvs : 0 < v_s) (hG : 0 < G)
    (hα : 0 ≤ α) (hfion : 0 ≤ f_ion)
    {Fbar : M3} (hJbar : 1 < Fbar.det) :
    let E_set : Set ℝ :=
      { y : ℝ | ∃ D : NullLagrangianDeformation Ω₀ Fbar,
          IntegrableOn (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) Ω₀ volume ∧
          y = volAvg Ω₀ (fun x => W_FR kBT v_s G χ α f_ion (D.F x)) }
    let floor : ℝ :=
      (G / 2) * (frobNormSq Fbar - 3) +
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det
    (sInf E_set = floor ↔
      Phi kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det =
        Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det) ∧
    (Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det <
        Phi kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det →
      (3 * G / 2) * (Fbar.det ^ ((2 : ℝ) / 3) - 1) +
          Phi_biconjugate kBT v_s (a_eff kBT v_s G α f_ion) χ Fbar.det ≤ floor ∧
      floor < sInf E_set) := by sorry
theorem theorem_5_part1
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    (IsW13 : (E3 → E3) → Prop)
    (hW13_sim : ∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R)) :
    let A_val : Set ℝ :=
      { y : ℝ | ∃ χ_map : E3 → E3,
          IsW13 χ_map ∧
          let F := fderivMatrix χ_map
          (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) ∧
          IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume ∧
          IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume ∧
          y = Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ }
    volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ≤ sInf A_val ∧
    sInf A_val ≤ Psi_iso_min kBT v_s (volAvg Ω₀ G) (volAvg Ω₀ χ) α f_ion μ := by sorry
theorem theorem_5_part2
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {G_min G_max : ℝ} (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    {G : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    {Fbar : M3} (hJbar : 1 < Fbar.det)
    (D : NullLagrangianDeformation Ω₀ Fbar) :
    (∀ (w : E3 → ℝ),
      AEStronglyMeasurable w (volume.restrict Ω₀) →
      (∀ᵐ x ∂(volume.restrict Ω₀), 0 < w x ∧ w x ≤ G x) →
      IntegrableOn (fun x => (w x)⁻¹) Ω₀ volume →
      let w_H := (volAvg Ω₀ (fun x => (w x)⁻¹))⁻¹
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => (G x - w x) * ((D.F x).det) ^ ((2 : ℝ) / 3))
          + (3 / 2 : ℝ) * w_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) ∧
    ((3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3))
        + (3 / 2 : ℝ) * G_min *
            ((volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) -
              volAvg Ω₀ (fun x => ((D.F x).det) ^ ((2 : ℝ) / 3))) ≤
      volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) ∧
    ((¬ ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict Ω₀), (D.F x).det = c) →
      (3 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * ((D.F x).det) ^ ((2 : ℝ) / 3)) <
        volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) ∧
    (let G_H := (volAvg Ω₀ (fun x => (G x)⁻¹))⁻¹
     volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x)) =
       (G_H / 2) * frobNormSq Fbar +
         (1 / 2 : ℝ) * volAvg Ω₀ (fun x => G x * frobNormSq (D.F x - (G_H / G x) • Fbar)) ∧
     (3 / 2 : ℝ) * G_H * (volAvg Ω₀ (fun x => (D.F x).det)) ^ ((2 : ℝ) / 3) ≤
       volAvg Ω₀ (fun x => (G x / 2) * frobNormSq (D.F x))) := by sorry
theorem theorem_5_part3
    {Ω₀ : Set E3} (hΩ_open : IsOpen Ω₀) (hΩ_conn : IsConnected Ω₀)
    (hΩ_bdd : Bornology.IsBounded Ω₀)
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    {kBT v_s G_min G_max χ_bound α f_ion μ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    (IsW13 : (E3 → E3) → Prop)
    (hW13_sim : ∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R))
    (hW13_inv : ∀ (y₀ X₀ : E3) (c : ℝ) (O : M3),
      X₀ ∉ closure Ω₀ → 0 < c → IsO3Neg O → IsW13 (sphereInversionMap y₀ X₀ c O))
    (hReshetnyak : ∀ χ_map : E3 → E3, IsW13 χ_map →
      ReshetnyakLiouvilleProp Ω₀ (fderivMatrix χ_map)) :
    ((∃ χ_map : E3 → E3,
        IsW13 χ_map ∧
        let F := fderivMatrix χ_map
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) ∧
        IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume ∧
        IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume ∧
        Omega_FR Ω₀ kBT v_s α f_ion μ G χ F / volReal Ω₀ =
          volAvg Ω₀ (fun x => Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) ↔
     (∃ J_free : E3 → ℝ,
        AEStronglyMeasurable J_free (volume.restrict Ω₀) ∧
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < J_free x ∧
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (J_free x) =
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ∧
        IsFlatMobiusJacobian Ω₀ J_free)) ∧
    ((¬ ∃ J_free : E3 → ℝ,
        AEStronglyMeasurable J_free (volume.restrict Ω₀) ∧
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < J_free x ∧
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (J_free x) =
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) ∧
        IsFlatMobiusJacobian Ω₀ J_free) →
      ∀ χ_map : E3 → E3, IsW13 χ_map →
        let F := fderivMatrix χ_map
        (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) →
        IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume →
        IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume →
        0 < E_dist Ω₀ G F / volReal Ω₀ +
              volAvg Ω₀ (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
                Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ)) := by sorry
theorem theorem_5_part3_bilayer_frustration
    {Ω₀ A₁ A₂ : Set E3} (hΩ_open : IsOpen Ω₀) (hΩ_conn : IsConnected Ω₀)
    (hΩ_bdd : Bornology.IsBounded Ω₀)
    (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤)
    (hA₁_sub : A₁ ⊆ Ω₀) (hA₂_sub : A₂ ⊆ Ω₀)
    (hA₁_meas : MeasurableSet A₁) (hA₂_meas : MeasurableSet A₂)
    (hA₁_pos : 0 < volume A₁) (hA₂_pos : 0 < volume A₂)
    {kBT v_s G_min G_max χ_bound α f_ion μ G₁ χ₁ G₂ χ₂ : ℝ}
    (hkBT : 0 < kBT) (hvs : 0 < v_s) (hGmin : 0 < G_min) (hGmax : G_min ≤ G_max)
    (hχb : 0 ≤ χ_bound) (hα : 0 ≤ α) (hfion : 0 ≤ f_ion) (hμ : μ ≤ 0)
    (hG₁_pos : 0 < G₁)
    {G χ : E3 → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict Ω₀))
    (hχ_meas : AEStronglyMeasurable χ (volume.restrict Ω₀))
    (hG_bd : ∀ᵐ x ∂(volume.restrict Ω₀), G_min ≤ G x ∧ G x ≤ G_max)
    (hχ_bd : ∀ᵐ x ∂(volume.restrict Ω₀), |χ x| ≤ χ_bound)
    (hphase₁ : ∀ᵐ x ∂(volume.restrict A₁), G x = G₁ ∧ χ x = χ₁)
    (hphase₂ : ∀ᵐ x ∂(volume.restrict A₂), G x = G₂ ∧ χ x = χ₂)
    (hdisj : Disjoint
      { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G₁ χ₁ α f_ion μ J = Psi_iso_min kBT v_s G₁ χ₁ α f_ion μ }
      { J : ℝ | 1 < J ∧ Psi_iso kBT v_s G₂ χ₂ α f_ion μ J = Psi_iso_min kBT v_s G₂ χ₂ α f_ion μ })
    (IsW13 : (E3 → E3) → Prop)
    (hW13_sim : ∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R))
    (hW13_inv : ∀ (y₀ X₀ : E3) (c : ℝ) (O : M3),
      X₀ ∉ closure Ω₀ → 0 < c → IsO3Neg O → IsW13 (sphereInversionMap y₀ X₀ c O))
    (hReshetnyak : ∀ χ_map : E3 → E3, IsW13 χ_map →
      ReshetnyakLiouvilleProp Ω₀ (fderivMatrix χ_map)) :
    ∀ (χ_map : E3 → E3), IsW13 χ_map →
      let F := fderivMatrix χ_map
      (∀ᵐ x ∂(volume.restrict Ω₀), 1 < (F x).det) →
      IntegrableOn (fun x => G x * D_iso (F x)) Ω₀ volume →
      IntegrableOn (fun x => Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det) Ω₀ volume →
      0 < E_dist Ω₀ G F / volReal Ω₀ +
        volAvg Ω₀ (fun x =>
          Psi_iso kBT v_s (G x) (χ x) α f_ion μ (F x).det -
            Psi_iso_min kBT v_s (G x) (χ x) α f_ion μ) := by sorry
end Paper
end PolymerGelSwelling
end
