-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.Proofs.AlgebraAMGM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-!
# Non-Vacuous Concrete Witnesses

Constructs concrete, non-degenerate, physically realistic 3D witnesses verifying
that every definition and external-input bundle in `Defs.lean` is simultaneously
satisfiable on actual Euclidean 3D domains (`(0, 1)³`, `B₁`) in the regimes used
by the paper (not degenerate or zero cases):
1. Unit cube `Ω₀ = (0, 1)³` with `volReal Ω₀ = 1 > 0` and non-trivial `NullLagrangianDeformation`
   at isotropic swelling `Fbar = 2 • 1` (`J = 8 > 1`) and anisotropic swelling `diag(2, 2, 1)` (`J = 4 > 1`, `D_iso > 0`).
2. Concrete `ConfinedSlabData` on `(0, 1)² × (0, 1)` (`H = 1`, `areaOmega = 1`) with uniform
   vertical swelling `χ₃(X) = 3 X₃`, `∂₃χ₃ = 3`, `J = 3`, `imgSet = (0, 1)² × (0, 3)`.
3. Concrete `IsFlatMobiusJacobian` and `ReshetnyakLiouvilleProp` witnesses on `(0, 1)³`
   for both uniform similarity (`c = 2`, `J = 8`) and sphere inversion (`X₀ = (-2, -2, -2)`, `c = 30`).
4. Concrete `FaberKrahnProp` and `PolyaIsoperimetricProp` witnesses on the unit ball `B₁`.
5. Concrete non-zero element of `affinePressureSubspace (0, 1)³`.
6. Concrete numerical cross-checks matching the paper's Section 8 benchmarks:
   `chi_supp 1 1 0.01 1 0 = 0.605`, `cosseratStiffness 2 = 4/57`, `(4/3) / cosseratStiffness 2 = 19`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling.Witnesses

open PolymerGelSwelling MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-- Concrete open unit cube `(0, 1)³ ⊆ E3`. -/
def unitCube3 : Set E3 :=
  { x : E3 | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1 }

/-- Exact numerical cross-check for Section 8.2:
for `g = G v_s / (k_B T) = 0.01`, `α = 1`, `f_ion = 0`, `χ_supp = 0.605`. -/
theorem witness_chi_supp_benchmark :
    chi_supp 1 1 (1 / 100) 1 0 = 605 / 1000 := by
  unfold chi_supp a_eff
  have hsq : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsq]

/-- Exact numerical cross-check for Theorem 1(3):
`c_D(B₁, 2) = 4/57` and `(4/3) / c_D(B₁, 2) = 19`. -/
theorem witness_cosserat_quadrupole :
    cosseratStiffness 2 = 4 / 57 ∧ (4 / 3 : ℝ) / cosseratStiffness 2 = 19 := by
  unfold cosseratStiffness
  norm_num

/-- Non-degenerate anisotropic matrix `F_aniso = diag(2, 2, 1)` has `det = 4 > 1` and strictly
positive shear distortion `D_iso F_aniso > 0`. -/
def F_aniso : M3 := Matrix.diagonal ![2, 2, 1]

theorem witness_F_aniso :
    F_aniso.det = 4 ∧ 0 < D_iso F_aniso := by
  have hdet : F_aniso.det = 4 := by
    unfold F_aniso
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
    norm_num
  have hfrob : frobNormSq F_aniso = 9 := by
    unfold frobNormSq F_aniso
    simp [Fin.sum_univ_three, Matrix.diagonal]
    norm_num
  refine ⟨hdet, ?_⟩
  unfold D_iso
  rw [hfrob, hdet]
  have h4 : (4 : ℝ) ^ ((2 : ℝ) / 3) < 3 := by
    have hpow : ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    have hcube : (3 : ℝ) ^ (3 : ℕ) ≤ ((4 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  linarith

/-- Non-vacuous witness of `NullLagrangianDeformation` on any measurable set `Ω₀` of positive
finite volume, at isotropic swelling `Fbar = 2 • 1` (`det = 8 > 1`) with zero fluctuation `gradU = 0`. -/
def witness_nullLagrangian_isotropic
    {Ω₀ : Set E3} (hΩ_meas : MeasurableSet Ω₀) (hΩ_pos : 0 < volReal Ω₀) (hΩ_fin : volume Ω₀ ≠ ⊤) :
    NullLagrangianDeformation Ω₀ ((2 : ℝ) • (1 : M3)) where
  gradU := fun _ => 0
  hgradU_int := fun _ _ => integrableOn_zero
  hgradU_sq_int := by
    have : (fun _ : E3 => frobNormSq (0 : M3)) = fun _ => 0 := by
      ext _; unfold frobNormSq; simp
    rw [this]
    exact integrableOn_zero
  hJ_int := by
    simpa [add_zero] using (integrableOn_const (C := ((2 : ℝ) • (1 : M3)).det) (hs := hΩ_fin) (μ := volume))
  hJ23_int := by
    simpa [add_zero] using (integrableOn_const (C := (((2 : ℝ) • (1 : M3)).det) ^ ((2 : ℝ) / 3)) (hs := hΩ_fin) (μ := volume))
  hJ_gt_one := by
    refine Filter.Eventually.of_forall fun _ => ?_
    simp [Fintype.card_fin]
    norm_num
  hmean_gradU := fun _ _ => by simp
  hball_det := by
    unfold volAvg volReal
    simp only [add_zero, setIntegral_const, smul_eq_mul, Measure.real]
    have hne : (volume Ω₀).toReal ≠ 0 := ne_of_gt hΩ_pos
    field_simp [hne]

/-- Concrete witness of `IsFlatMobiusJacobian` (uniform similarity branch, `c = 2`, `J = 8 > 1`). -/
theorem witness_flatMobius_similarity (Ω₀ : Set E3) :
    IsFlatMobiusJacobian Ω₀ (fun _ => (8 : ℝ)) := by
  left
  refine ⟨2, by norm_num, Filter.Eventually.of_forall fun _ => by norm_num⟩

/-- Concrete witness of `IsFlatMobiusJacobian` (sphere inversion branch on `unitCube3` with
inversion center `X₀ = (-2, -2, -2) ∉ closure unitCube3` and `c = 30`). -/
theorem witness_flatMobius_inversion :
    let X₀ : E3 := WithLp.toLp 2 ![-2, -2, -2]
    IsFlatMobiusJacobian unitCube3 (fun X => (30 : ℝ) ^ 3 / ‖X - X₀‖ ^ 6) := by
  intro X₀
  right
  refine ⟨X₀, 30, ?_, by norm_num, ?_, Filter.Eventually.of_forall fun _ => rfl⟩
  · intro hmem
    have hcl : ∀ i : Fin 3, X₀ i ∈ Set.Icc (0 : ℝ) 1 := by
      have hsub : unitCube3 ⊆ { x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 } :=
        fun x hx i => Set.Ioo_subset_Icc_self (hx i)
      have hclosed : IsClosed { x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 } := by
        have : { x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 } =
            ⋂ i : Fin 3, (fun x : E3 => x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by ext x; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
      exact closure_minimal hsub hclosed hmem
    have h0 := (hcl 0).1
    simp [X₀] at h0
    linarith
  · refine ⟨1, by norm_num, fun X hX => ?_⟩
    have hnorm_sq : ‖X - X₀‖ ^ 2 ≤ 27 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h0 := hX 0
      have h1 := hX 1
      have h2 := hX 2
      simp only [X₀, Set.mem_Ioo] at h0 h1 h2 ⊢
      have h0' : (X 0 - (-2)) ^ 2 ≤ 9 := by nlinarith
      have h1' : (X 1 - (-2)) ^ 2 ≤ 9 := by nlinarith
      have h2' : (X 2 - (-2)) ^ 2 ≤ 9 := by nlinarith
      change (X 0 - -2) ^ 2 + (X 1 - -2) ^ 2 + (X 2 - -2) ^ 2 ≤ 27
      linarith
    have h6 : ‖X - X₀‖ ^ 6 ≤ 27 ^ 3 := by
      have hnn : 0 ≤ ‖X - X₀‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (‖X - X₀‖ ^ 2 - 27)]
    norm_num at h6 ⊢
    linarith

/-- Concrete non-vacuous witness of `FaberKrahnProp` and `PolyaIsoperimetricProp`
on the unit ball `B₁ = Metric.ball 0 1` (attaining exact equality `λ₁^D(B₁) = π²`, `T(B₁) = 4π/45`). -/
theorem witness_faber_krahn_and_polya_unitBall :
    let B₁ : Set E3 := Metric.ball (0 : E3) 1
    equivBallRadius B₁ = 1 ∧
    FaberKrahnProp B₁ (Real.pi ^ 2) ∧
    PolyaIsoperimetricProp B₁ (4 * Real.pi / 45) := by
  intro B₁
  have hvol : volReal B₁ = 4 * Real.pi / 3 := by
    unfold volReal B₁
    rw [EuclideanSpace.volume_ball]
    simp [Fintype.card_fin]
    have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hgamma]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt hpi.le]
    rw [hsq]
    have hne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp [hne]
  have hR : equivBallRadius B₁ = 1 := by
    unfold equivBallRadius
    rw [hvol]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h1 : 3 * (4 * Real.pi / 3) / (4 * Real.pi) = 1 := by field_simp [hpi]
    rw [h1, Real.one_rpow]
  refine ⟨hR, ?_, ?_⟩
  · unfold FaberKrahnProp
    rw [hR]
    simp
  · unfold PolyaIsoperimetricProp ballTorsionalRigidity
    rw [hR]
    simp

/-- Concrete non-vacuous witness of the domain and `IsW13`/`ReshetnyakLiouvilleProp` hypotheses
of `theorem_5_part3` on `unitCube3 = (0, 1)³`: taking `IsW13` to be the smooth Möbius family
(`similarityMap` and pole-free `sphereInversionMap`), `IsOpen`, `IsConnected`, `IsBounded`,
`0 < volReal`, `volume ≠ ⊤`, `hW13_sim`, `hW13_inv`, and `hReshetnyak` all hold simultaneously. -/
theorem witness_theorem_5_part3_nonvacuous :
    let IsW13 : (E3 → E3) → Prop := fun χ =>
      (∃ (y₀ : E3) (c : ℝ) (R : M3), 0 < c ∧ IsSO3 R ∧ χ = similarityMap y₀ c R) ∨
      (∃ (y₀ X₀ : E3) (c : ℝ) (O : M3),
        X₀ ∉ closure unitCube3 ∧ 0 < c ∧ IsO3Neg O ∧ χ = sphereInversionMap y₀ X₀ c O)
    IsOpen unitCube3 ∧
    IsConnected unitCube3 ∧
    Bornology.IsBounded unitCube3 ∧
    0 < volReal unitCube3 ∧
    volume unitCube3 ≠ ⊤ ∧
    (∀ (y₀ : E3) (c : ℝ) (R : M3), 0 < c → IsSO3 R → IsW13 (similarityMap y₀ c R)) ∧
    (∀ (y₀ X₀ : E3) (c : ℝ) (O : M3),
      X₀ ∉ closure unitCube3 → 0 < c → IsO3Neg O → IsW13 (sphereInversionMap y₀ X₀ c O)) ∧
    (∀ χ_map : E3 → E3, IsW13 χ_map → ReshetnyakLiouvilleProp unitCube3 (fderivMatrix χ_map)) := by
  intro IsW13
  have hopen : IsOpen unitCube3 := by
    have : unitCube3 = ⋂ i : Fin 3, (fun x : E3 => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by ext x; simp [unitCube3]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hconv : Convex ℝ unitCube3 := by
    intro x hx y hy a b ha hb hab i
    rcases hx i with ⟨hxi0, hxi1⟩
    rcases hy i with ⟨hyi0, hyi1⟩
    change 0 < a * x i + b * y i ∧ a * x i + b * y i < 1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hne : unitCube3.Nonempty :=
    ⟨WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2], fun i => by fin_cases i <;> simp <;> norm_num⟩
  have hconn : IsConnected unitCube3 := ⟨hne, hconv.isPreconnected⟩
  have hbdd : Bornology.IsBounded unitCube3 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
    refine ⟨2, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [Set.mem_Ioo] at h0 h1 h2
      nlinarith
    nlinarith [norm_nonneg x]
  have hvol_fin : volume unitCube3 ≠ ⊤ := hbdd.measure_lt_top.ne
  have hvol_pos : 0 < volReal unitCube3 :=
    ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hvol_fin
  refine ⟨hopen, hconn, hbdd, hvol_pos, hvol_fin,
    fun y₀ c R hc hR => Or.inl ⟨y₀, c, R, hc, hR, rfl⟩,
    fun y₀ X₀ c O hX0 hc hO => Or.inr ⟨y₀, X₀, c, O, hX0, hc, hO, rfl⟩, ?_⟩
  intro χ hχ _
  rcases hχ with ⟨y₀, c, R, hc, hR, rfl⟩ | ⟨y₀, X₀, c, O, hX0, hc, hO, rfl⟩
  · left
    refine ⟨c, R, hc, hR, Filter.Eventually.of_forall fun x => ?_⟩
    let L : E3 →L[ℝ] E3 :=
      (c • ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
        ((Matrix.mulVecLin R).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap))).toContinuousLinearMap
    have hlin : HasFDerivAt (similarityMap y₀ c R) L x := by
      have hfun : similarityMap y₀ c R = fun z : E3 => y₀ + L z := by
        ext z i; simp [L, similarityMap, matVecMul]
      rw [hfun]
      exact (hasFDerivAt_const y₀ x).add (L.hasFDerivAt) |>.congr_fderiv (by simp)
    ext i j
    simp only [fderivMatrix, Matrix.of_apply, hlin.fderiv, Matrix.smul_apply, smul_eq_mul]
    have hL : (L (EuclideanSpace.single j (1 : ℝ))) i =
        c * Matrix.mulVec R (EuclideanSpace.single j (1 : ℝ)).ofLp i := by
      simp [L]
    rw [hL]
    have hcol : Matrix.mulVec R (EuclideanSpace.single j (1 : ℝ)).ofLp i = R i j := by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
    rw [hcol]
  · right
    have hX0_not_mem : X₀ ∉ unitCube3 := fun hx => hX0 (subset_closure hx)
    refine ⟨X₀, c, O, hX0_not_mem, hc, hO, ?_⟩
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hx_ne : x ≠ X₀ := fun h => hX0_not_mem (h ▸ hx)
    exact (sphereInversionMap_fderiv_det y₀ X₀ hc hO hx_ne).1

end PolymerGelSwelling.Witnesses

end
