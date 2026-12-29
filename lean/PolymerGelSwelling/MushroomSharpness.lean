-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Explicit 3D Globally Injective `W^{1,∞}` Mushroom-Eruption Map (Theorem 2(3) Sharpness)

Constructs the actual 3D mushroom-eruption deformation `mushroomMap ρ h : E3 → E3`
on the unit cylinder `B₁ × (0, 1)` from Step 2.3 of the paper, and proves:
1. Global injectivity on `B₁ × (0, 1)`, bottom contact `χ₃(X₀, X₁, 0) = 0`, and
   lateral/vertical confinement `χ(B₁ × (0, 1)) ⊆ B₁ × (0, 1 + h)`.
2. Exact radial-vertical Jacobian `mushroomJac ρ h R Z > 0` on `(0, 1) × (0, 1)` and
   exact vertical stretch `mushroomD3z ρ h R Z`.
3. Exact `h → ∞` asymptotic limits of the actual volume averages:
   - `⟨J⟩ / ((1 - ρ)² h) → 7 / 12`,
   - `⟨J²⟩ / (((1 - ρ)⁴ / ρ²) h²) → 11 / 6`,
   - `⟨|∂₃χ₃|²⟩ / (ρ² h²) → 11 / 6`,
   and hence `((π² / 16) ⟨J⟩⁴ / ⟨J²⟩) / ⟨|∂₃χ₃|²⟩ → 2401 π² / 1115136`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

/-! ### Private Helpers for Injectivity and Confinement -/

private lemma mushroomRadialG_zero {ρ : ℝ} (hρ0 : 0 < ρ) :
    mushroomRadialG ρ 0 = 0 := by
  unfold mushroomRadialG
  rw [if_pos hρ0.le, mul_zero]

private lemma mushroomRadialG_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    mushroomRadialG ρ 1 = 1 := by
  unfold mushroomRadialG
  rw [if_neg (by linarith)]
  have h1 : 0 < 1 - ρ := by linarith
  field_simp
  ring

private lemma mushroomRadialG_strictMono {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    StrictMono (mushroomRadialG ρ) := by
  intro a b hab
  unfold mushroomRadialG
  have h1 : 0 < 1 - ρ := by linarith
  have hk1 : 0 < (1 - ρ) / ρ := div_pos h1 hρ0
  have hk2 : 0 < ρ / (1 - ρ) := div_pos hρ0 h1
  split_ifs with ha hb hb
  · exact mul_lt_mul_of_pos_left hab hk1
  · have hle : ((1 - ρ) / ρ) * a ≤ 1 - ρ := by
      calc ((1 - ρ) / ρ) * a ≤ ((1 - ρ) / ρ) * ρ := mul_le_mul_of_nonneg_left ha hk1.le
        _ = 1 - ρ := div_mul_cancel₀ (1 - ρ) hρ0.ne'
    have hpos : 0 < (ρ / (1 - ρ)) * (b - ρ) := mul_pos hk2 (by linarith)
    linarith
  · linarith
  · have hlt : (ρ / (1 - ρ)) * (a - ρ) < (ρ / (1 - ρ)) * (b - ρ) :=
      mul_lt_mul_of_pos_left (by linarith) hk2
    linarith

private lemma mushroomEta_eq (Z : ℝ) :
    mushroomEta Z = max 0 (min 1 (2 * (Z - 1 / 4))) := by
  unfold mushroomEta
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma continuous_mushroomEta : Continuous mushroomEta := by
  have h : mushroomEta = fun Z : ℝ => max 0 (min 1 (2 * (Z - 1 / 4))) :=
    funext mushroomEta_eq
  rw [h]
  exact continuous_const.max
    (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))

private lemma mushroomEta_nonneg (Z : ℝ) : 0 ≤ mushroomEta Z := by
  unfold mushroomEta
  split_ifs <;> linarith

private lemma mushroomEta_le_one (Z : ℝ) : mushroomEta Z ≤ 1 := by
  unfold mushroomEta
  split_ifs <;> linarith

private lemma mushroomR_eq (ρ R Z : ℝ) :
    mushroomR ρ R Z = (1 - mushroomEta Z) * R + mushroomEta Z * mushroomRadialG ρ R := by
  unfold mushroomR
  split_ifs with hZ
  · rfl
  · have hη : mushroomEta Z = 1 := by
      unfold mushroomEta
      rw [if_neg (by linarith), if_neg hZ]
    rw [hη]
    ring

private lemma mushroomR_zero {ρ : ℝ} (hρ0 : 0 < ρ) (Z : ℝ) :
    mushroomR ρ 0 Z = 0 := by
  rw [mushroomR_eq, mushroomRadialG_zero hρ0]
  ring

private lemma mushroomR_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (Z : ℝ) :
    mushroomR ρ 1 Z = 1 := by
  rw [mushroomR_eq, mushroomRadialG_one hρ0 hρ1]
  ring

private lemma mushroomR_strictMono {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (Z : ℝ) :
    StrictMono (fun R => mushroomR ρ R Z) := by
  intro a b hab
  dsimp only
  rw [mushroomR_eq, mushroomR_eq]
  have hg : mushroomRadialG ρ a < mushroomRadialG ρ b := mushroomRadialG_strictMono hρ0 hρ1 hab
  have hη0 : 0 ≤ mushroomEta Z := mushroomEta_nonneg Z
  have hη1 : mushroomEta Z ≤ 1 := mushroomEta_le_one Z
  by_cases hη : mushroomEta Z = 0
  · rw [hη]; linarith
  · have hηpos : 0 < mushroomEta Z := lt_of_le_of_ne hη0 (Ne.symm hη)
    nlinarith

private lemma mushroomHatS_eq {ρ : ℝ} (hρ0 : 0 < ρ) (R : ℝ) :
    mushroomHatS ρ R = max 0 (min 1 (2 * (1 - R / ρ))) := by
  unfold mushroomHatS
  split_ifs with h1 h2
  · have hdiv : R / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ0]; linarith
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · have hdiv1 : 1 / 2 < R / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    have hdiv2 : R / ρ ≤ 1 := by rw [div_le_iff₀ hρ0]; linarith
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · have hdiv : 1 < R / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma continuous_mushroomHatS {ρ : ℝ} (hρ0 : 0 < ρ) :
    Continuous (mushroomHatS ρ) := by
  have h : mushroomHatS ρ = fun R : ℝ => max 0 (min 1 (2 * (1 - R / ρ))) :=
    funext (mushroomHatS_eq hρ0)
  rw [h]
  exact continuous_const.max
    (continuous_const.min
      (continuous_const.mul (continuous_const.sub (continuous_id.div_const ρ))))

private lemma mushroomHatS_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (R : ℝ) :
    0 ≤ mushroomHatS ρ R := by
  rw [mushroomHatS_eq hρ0]
  exact le_max_left _ _

private lemma mushroomHatS_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (R : ℝ) :
    mushroomHatS ρ R ≤ 1 := by
  rw [mushroomHatS_eq hρ0]
  exact max_le (by norm_num) (min_le_left _ _)

private lemma mushroomZ_le_iff {ρ h : ℝ} (hρ0 : 0 < ρ) (hh : 0 < h) (R Z : ℝ) :
    mushroomZ ρ h R Z ≤ 3 / 4 ↔ Z ≤ 3 / 4 := by
  unfold mushroomZ
  split_ifs with hZ
  · rfl
  · constructor
    · intro hle
      have hs : 0 ≤ mushroomHatS ρ R := mushroomHatS_nonneg hρ0 R
      have hpos : 0 < 1 + 4 * h * mushroomHatS ρ R := by nlinarith
      have hZgt : 0 < Z - 3 / 4 := by linarith
      nlinarith
    · intro hle
      exact absurd hle hZ

private lemma mushroomZ_mem_Ioo {ρ h : ℝ} (hρ0 : 0 < ρ) (hh : 0 < h)
    {R Z : ℝ} (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) :
    mushroomZ ρ h R Z ∈ Set.Ioo (0 : ℝ) (1 + h) := by
  unfold mushroomZ
  split_ifs with hle
  · exact ⟨hZ.1, by linarith⟩
  · have hs0 : 0 ≤ mushroomHatS ρ R := mushroomHatS_nonneg hρ0 R
    have hs1 : mushroomHatS ρ R ≤ 1 := mushroomHatS_le_one hρ0 R
    have h1 : 1 ≤ 1 + 4 * h * mushroomHatS ρ R := by nlinarith
    have h2 : 1 + 4 * h * mushroomHatS ρ R ≤ 1 + 4 * h := by nlinarith
    have hZgt : 0 < Z - 3 / 4 := by linarith
    have hZlt : Z - 3 / 4 < 1 / 4 := by linarith [hZ.2]
    constructor <;> nlinarith

private lemma mushroomMap_apply_zero (ρ h : ℝ) (X : E3) :
    (mushroomMap ρ h X) 0 =
      (if Real.sqrt (X 0 ^ 2 + X 1 ^ 2) = 0 then 0
       else mushroomR ρ (Real.sqrt (X 0 ^ 2 + X 1 ^ 2)) (X 2) /
         Real.sqrt (X 0 ^ 2 + X 1 ^ 2)) * X 0 := rfl

private lemma mushroomMap_apply_one (ρ h : ℝ) (X : E3) :
    (mushroomMap ρ h X) 1 =
      (if Real.sqrt (X 0 ^ 2 + X 1 ^ 2) = 0 then 0
       else mushroomR ρ (Real.sqrt (X 0 ^ 2 + X 1 ^ 2)) (X 2) /
         Real.sqrt (X 0 ^ 2 + X 1 ^ 2)) * X 1 := rfl

private lemma mushroomMap_apply_two (ρ h : ℝ) (X : E3) :
    (mushroomMap ρ h X) 2 = mushroomZ ρ h (Real.sqrt (X 0 ^ 2 + X 1 ^ 2)) (X 2) := rfl

private lemma mushroomMap_rad_sq {ρ h : ℝ} (hρ0 : 0 < ρ) (X : E3) :
    (mushroomMap ρ h X) 0 ^ 2 + (mushroomMap ρ h X) 1 ^ 2 =
      (mushroomR ρ (Real.sqrt (X 0 ^ 2 + X 1 ^ 2)) (X 2)) ^ 2 := by
  rw [mushroomMap_apply_zero, mushroomMap_apply_one]
  set R := Real.sqrt (X 0 ^ 2 + X 1 ^ 2)
  have hnonneg : 0 ≤ X 0 ^ 2 + X 1 ^ 2 := by positivity
  have hR_sq : R ^ 2 = X 0 ^ 2 + X 1 ^ 2 := Real.sq_sqrt hnonneg
  by_cases hR0 : R = 0
  · simp [hR0, mushroomR_zero hρ0]
  · simp only [if_neg hR0]
    have hcalc :
        (mushroomR ρ R (X 2) / R * X 0) ^ 2 + (mushroomR ρ R (X 2) / R * X 1) ^ 2 =
          (mushroomR ρ R (X 2)) ^ 2 * ((X 0 ^ 2 + X 1 ^ 2) / R ^ 2) := by ring
    rw [hcalc, ← hR_sq, div_self (pow_ne_zero 2 hR0), mul_one]

/-- Exact global injectivity, bottom contact, and confinement of `mushroomMap ρ h` on `B₁ × (0, 1)`. -/
theorem mushroomMap_injective_and_confined {ρ h : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hh : 0 < h) :
    Set.InjOn (mushroomMap ρ h) unitCylinder ∧
    (∀ X : E3, X 2 = 0 → (mushroomMap ρ h X) 2 = 0) ∧
    (∀ X ∈ unitCylinder,
      (mushroomMap ρ h X) 0 ^ 2 + (mushroomMap ρ h X) 1 ^ 2 < 1 ∧
      (mushroomMap ρ h X) 2 ∈ Set.Ioo (0 : ℝ) (1 + h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX Y hY hXY
    have h0 : (mushroomMap ρ h X) 0 = (mushroomMap ρ h Y) 0 := congrArg (fun v => v 0) hXY
    have h1 : (mushroomMap ρ h X) 1 = (mushroomMap ρ h Y) 1 := congrArg (fun v => v 1) hXY
    have h2 : (mushroomMap ρ h X) 2 = (mushroomMap ρ h Y) 2 := congrArg (fun v => v 2) hXY
    set RX := Real.sqrt (X 0 ^ 2 + X 1 ^ 2)
    set RY := Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2)
    have hRX_nn : 0 ≤ RX := Real.sqrt_nonneg _
    have hRY_nn : 0 ≤ RY := Real.sqrt_nonneg _
    have hz : mushroomZ ρ h RX (X 2) = mushroomZ ρ h RY (Y 2) := by
      simpa [mushroomMap_apply_two, RX, RY] using h2
    have hr_sq : (mushroomR ρ RX (X 2)) ^ 2 = (mushroomR ρ RY (Y 2)) ^ 2 := by
      have hx := mushroomMap_rad_sq (h := h) hρ0 X
      have hy := mushroomMap_rad_sq (h := h) hρ0 Y
      rw [← hx, ← hy, h0, h1]
    have hrX_nn : 0 ≤ mushroomR ρ RX (X 2) := by
      have := (mushroomR_strictMono hρ0 hρ1 (X 2)).monotone hRX_nn
      rwa [mushroomR_zero hρ0] at this
    have hrY_nn : 0 ≤ mushroomR ρ RY (Y 2) := by
      have := (mushroomR_strictMono hρ0 hρ1 (Y 2)).monotone hRY_nn
      rwa [mushroomR_zero hρ0] at this
    have hr : mushroomR ρ RX (X 2) = mushroomR ρ RY (Y 2) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hRZ : RX = RY ∧ X 2 = Y 2 := by
      by_cases hXZ : X 2 ≤ 3 / 4
      · have hYZ : Y 2 ≤ 3 / 4 := by
          rw [← mushroomZ_le_iff hρ0 hh RY (Y 2), ← hz, mushroomZ_le_iff hρ0 hh RX (X 2)]
          exact hXZ
        have hZ : X 2 = Y 2 := by
          unfold mushroomZ at hz
          rw [if_pos hXZ, if_pos hYZ] at hz
          exact hz
        rw [hZ] at hr
        exact ⟨(mushroomR_strictMono hρ0 hρ1 (Y 2)).injective hr, hZ⟩
      · have hYZ : ¬ Y 2 ≤ 3 / 4 := by
          intro hle
          apply hXZ
          rw [← mushroomZ_le_iff hρ0 hh RX (X 2), hz, mushroomZ_le_iff hρ0 hh RY (Y 2)]
          exact hle
        have hg : mushroomRadialG ρ RX = mushroomRadialG ρ RY := by
          unfold mushroomR at hr
          rw [if_neg hXZ, if_neg hYZ] at hr
          exact hr
        have hR : RX = RY := (mushroomRadialG_strictMono hρ0 hρ1).injective hg
        have hZ : X 2 = Y 2 := by
          unfold mushroomZ at hz
          rw [if_neg hXZ, if_neg hYZ, hR] at hz
          have hs : 0 ≤ mushroomHatS ρ RY := mushroomHatS_nonneg hρ0 RY
          have hpos : 0 < 1 + 4 * h * mushroomHatS ρ RY := by nlinarith
          nlinarith
        exact ⟨hR, hZ⟩
    rcases hRZ with ⟨hR, hZ⟩
    have hXY01 : X 0 = Y 0 ∧ X 1 = Y 1 := by
      by_cases hRX0 : RX = 0
      · have hRY0 : RY = 0 := hR.symm.trans hRX0
        have hXsq : X 0 ^ 2 + X 1 ^ 2 = 0 := by
          have := Real.sq_sqrt (by positivity : 0 ≤ X 0 ^ 2 + X 1 ^ 2)
          simpa [RX, hRX0] using this.symm
        have hYsq : Y 0 ^ 2 + Y 1 ^ 2 = 0 := by
          have := Real.sq_sqrt (by positivity : 0 ≤ Y 0 ^ 2 + Y 1 ^ 2)
          simpa [RY, hRY0] using this.symm
        have hX0 : X 0 = 0 := by
          by_contra hne
          have hpos : 0 < X 0 ^ 2 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          linarith [sq_nonneg (X 1)]
        have hX1 : X 1 = 0 := by
          by_contra hne
          have hpos : 0 < X 1 ^ 2 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          linarith [sq_nonneg (X 0)]
        have hY0 : Y 0 = 0 := by
          by_contra hne
          have hpos : 0 < Y 0 ^ 2 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          linarith [sq_nonneg (Y 1)]
        have hY1 : Y 1 = 0 := by
          by_contra hne
          have hpos : 0 < Y 1 ^ 2 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          linarith [sq_nonneg (Y 0)]
        exact ⟨hX0.trans hY0.symm, hX1.trans hY1.symm⟩
      · have hRX_pos : 0 < RX := lt_of_le_of_ne hRX_nn (Ne.symm hRX0)
        have hr_pos : 0 < mushroomR ρ RX (X 2) := by
          have hlt := mushroomR_strictMono hρ0 hρ1 (X 2) hRX_pos
          dsimp only at hlt
          rwa [mushroomR_zero hρ0] at hlt
        have hs_ne : mushroomR ρ RX (X 2) / RX ≠ 0 := (div_pos hr_pos hRX_pos).ne'
        rw [mushroomMap_apply_zero, mushroomMap_apply_zero] at h0
        rw [mushroomMap_apply_one, mushroomMap_apply_one] at h1
        change (if RX = 0 then 0 else mushroomR ρ RX (X 2) / RX) * X 0 =
               (if RY = 0 then 0 else mushroomR ρ RY (Y 2) / RY) * Y 0 at h0
        change (if RX = 0 then 0 else mushroomR ρ RX (X 2) / RX) * X 1 =
               (if RY = 0 then 0 else mushroomR ρ RY (Y 2) / RY) * Y 1 at h1
        rw [← hR, ← hZ, if_neg hRX0] at h0 h1
        exact ⟨mul_left_cancel₀ hs_ne h0, mul_left_cancel₀ hs_ne h1⟩
    ext i
    fin_cases i
    · exact hXY01.1
    · exact hXY01.2
    · exact hZ
  · intro X hX2
    rw [mushroomMap_apply_two, hX2]
    unfold mushroomZ
    rw [if_pos (by norm_num)]
  · intro X hX
    constructor
    · rw [mushroomMap_rad_sq hρ0 X]
      set R := Real.sqrt (X 0 ^ 2 + X 1 ^ 2)
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have hR_sq : R ^ 2 = X 0 ^ 2 + X 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hR_lt : R < 1 := by nlinarith [hX.1]
      have hr_nn : 0 ≤ mushroomR ρ R (X 2) := by
        have := (mushroomR_strictMono hρ0 hρ1 (X 2)).monotone hR_nn
        rwa [mushroomR_zero hρ0] at this
      have hr_lt : mushroomR ρ R (X 2) < 1 := by
        have hlt := mushroomR_strictMono hρ0 hρ1 (X 2) hR_lt
        dsimp only at hlt
        rwa [mushroomR_one hρ0 hρ1] at hlt
      nlinarith
    · rw [mushroomMap_apply_two]
      exact mushroomZ_mem_Ioo hρ0 hh hX.2

/-! ### Private Helpers for Exact Polynomial Integrals and Asymptotics -/

private def mushroomPsi (ρ R Z : ℝ) : ℝ :=
  if Z ≤ 3 / 4 then 0 else 4 * mushroomHatS ρ R

private def mushroomJacBase (ρ R Z : ℝ) : ℝ :=
  let r := mushroomR ρ R Z
  let dr := (1 - mushroomEta Z) + mushroomEta Z * mushroomRadialGDeriv ρ R
  (r / R) * dr

private def radialU (ρ R : ℝ) : ℝ := mushroomRadialG ρ R / R - 1

private def radialV (ρ R : ℝ) : ℝ := mushroomRadialGDeriv ρ R - 1

private def CylInt (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ Z ∈ Set.Ioo (0 : ℝ) 1, IntegrableOn (fun R => f R Z * (2 * R)) (Set.Ioo 0 1)) ∧
  IntegrableOn (fun Z => ∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R)) (Set.Ioo 0 1)

private lemma CylInt.const_mul {f : ℝ → ℝ → ℝ} (c : ℝ) (hf : CylInt f) :
    CylInt (fun R Z => c * f R Z) := by
  constructor
  · intro Z hZ
    have hfun : (fun R : ℝ => c * f R Z * (2 * R)) = fun R => c * (f R Z * (2 * R)) := by
      ext R; ring
    rw [hfun]
    exact (hf.1 Z hZ).const_mul c
  · refine IntegrableOn.congr_fun (hf.2.const_mul c) (fun Z _ => ?_) measurableSet_Ioo
    change c * (∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R)) =
      ∫ R in Set.Ioo (0 : ℝ) 1, c * f R Z * (2 * R)
    have hfun : (fun R : ℝ => c * f R Z * (2 * R)) = fun R => c * (f R Z * (2 * R)) := by
      ext R; ring
    rw [hfun, integral_const_mul]

private lemma CylInt.add {f g : ℝ → ℝ → ℝ} (hf : CylInt f) (hg : CylInt g) :
    CylInt (fun R Z => f R Z + g R Z) := by
  constructor
  · intro Z hZ
    have hfun : (fun R : ℝ => (f R Z + g R Z) * (2 * R)) =
        fun R => f R Z * (2 * R) + g R Z * (2 * R) := by
      ext R; ring
    rw [hfun]
    exact (hf.1 Z hZ).add (hg.1 Z hZ)
  · refine (hf.2.add hg.2).congr_fun (fun Z hZ => ?_) measurableSet_Ioo
    change (∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R)) +
           (∫ R in Set.Ioo (0 : ℝ) 1, g R Z * (2 * R)) =
           ∫ R in Set.Ioo (0 : ℝ) 1, (f R Z + g R Z) * (2 * R)
    have hfun : (fun R : ℝ => (f R Z + g R Z) * (2 * R)) =
        fun R => f R Z * (2 * R) + g R Z * (2 * R) := by
      ext R; ring
    rw [hfun, integral_add (hf.1 Z hZ) (hg.1 Z hZ)]

private lemma cylAvg_add {f g : ℝ → ℝ → ℝ} (hf : CylInt f) (hg : CylInt g) :
    cylAvg (fun R Z => f R Z + g R Z) = cylAvg f + cylAvg g := by
  unfold cylAvg
  have hinner : ∀ Z ∈ Set.Ioo (0 : ℝ) 1,
      (∫ R in Set.Ioo (0 : ℝ) 1, (f R Z + g R Z) * (2 * R)) =
      (∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R)) +
      (∫ R in Set.Ioo (0 : ℝ) 1, g R Z * (2 * R)) := by
    intro Z hZ
    have hfun : (fun R : ℝ => (f R Z + g R Z) * (2 * R)) =
        fun R => f R Z * (2 * R) + g R Z * (2 * R) := by
      ext R; ring
    rw [hfun, integral_add (hf.1 Z hZ) (hg.1 Z hZ)]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_add hf.2 hg.2]

private lemma cylAvg_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    cylAvg (fun R Z => c * f R Z) = c * cylAvg f := by
  unfold cylAvg
  have hinner : ∀ Z : ℝ,
      (∫ R in Set.Ioo (0 : ℝ) 1, c * f R Z * (2 * R)) =
      c * (∫ R in Set.Ioo (0 : ℝ) 1, f R Z * (2 * R)) := by
    intro Z
    have hfun : (fun R : ℝ => c * f R Z * (2 * R)) = fun R => c * (f R Z * (2 * R)) := by
      ext R; ring
    rw [hfun, integral_const_mul]
  simp_rw [hinner]
  rw [integral_const_mul]

private lemma cylAvg_congr {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ Z ∈ Set.Ioo (0 : ℝ) 1, f R Z = g R Z) :
    cylAvg f = cylAvg g := by
  unfold cylAvg
  refine setIntegral_congr_fun measurableSet_Ioo fun Z hZ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun R hR => ?_
  rw [hfg R hR Z hZ]

private lemma mushroomJac_eq_base_mul_d3z (ρ h R Z : ℝ) :
    mushroomJac ρ h R Z = mushroomJacBase ρ R Z * mushroomD3z ρ h R Z := by
  unfold mushroomJac mushroomJacBase
  by_cases hZ : Z ≤ 3 / 4
  · simp [hZ]
  · have hη : mushroomEta Z = 1 := by
      unfold mushroomEta
      rw [if_neg (by linarith), if_neg hZ]
    simp [hZ, hη]

private lemma mushroomD3z_eq (ρ h R Z : ℝ) :
    mushroomD3z ρ h R Z = 1 + h * mushroomPsi ρ R Z := by
  unfold mushroomD3z mushroomPsi
  split_ifs <;> ring

private lemma mushroomJacBase_mul_psi {ρ R Z : ℝ} (hρ0 : 0 < ρ) (hR0 : 0 < R) :
    mushroomJacBase ρ R Z * mushroomPsi ρ R Z = ((1 - ρ) / ρ) ^ 2 * mushroomPsi ρ R Z := by
  unfold mushroomPsi
  split_ifs with hZ
  · ring
  · by_cases hR : R ≤ ρ
    · have hη : mushroomEta Z = 1 := by
        unfold mushroomEta
        rw [if_neg (by linarith), if_neg hZ]
      have hbase : mushroomJacBase ρ R Z = ((1 - ρ) / ρ) ^ 2 := by
        unfold mushroomJacBase
        rw [mushroomR_eq, hη]
        unfold mushroomRadialG mushroomRadialGDeriv
        rw [if_pos hR, if_pos hR]
        have hRne : R ≠ 0 := hR0.ne'
        have hρne : ρ ≠ 0 := hρ0.ne'
        field_simp
        ring
      rw [hbase]
    · have hs : mushroomHatS ρ R = 0 := by
        unfold mushroomHatS
        rw [if_neg (by linarith), if_neg hR]
      rw [hs]
      ring

private lemma mushroomJac_linear {ρ R : ℝ} (hρ0 : 0 < ρ) (hR0 : 0 < R) (h Z : ℝ) :
    mushroomJac ρ h R Z =
      mushroomJacBase ρ R Z + (((1 - ρ) / ρ) ^ 2 * h) * mushroomPsi ρ R Z := by
  rw [mushroomJac_eq_base_mul_d3z, mushroomD3z_eq]
  have hm := mushroomJacBase_mul_psi (Z := Z) hρ0 hR0
  calc mushroomJacBase ρ R Z * (1 + h * mushroomPsi ρ R Z)
      = mushroomJacBase ρ R Z + h * (mushroomJacBase ρ R Z * mushroomPsi ρ R Z) := by ring
    _ = mushroomJacBase ρ R Z + (((1 - ρ) / ρ) ^ 2 * h) * mushroomPsi ρ R Z := by
        rw [hm]; ring

private lemma mushroomJac_sq_quad {ρ R : ℝ} (hρ0 : 0 < ρ) (hR0 : 0 < R) (h Z : ℝ) :
    (mushroomJac ρ h R Z) ^ 2 =
      ((mushroomJacBase ρ R Z) ^ 2 + (2 * ((1 - ρ) / ρ) ^ 4 * h) * mushroomPsi ρ R Z) +
      (((1 - ρ) / ρ) ^ 4 * h ^ 2) * (mushroomPsi ρ R Z) ^ 2 := by
  rw [mushroomJac_linear hρ0 hR0 h Z]
  have hm := mushroomJacBase_mul_psi (Z := Z) hρ0 hR0
  calc (mushroomJacBase ρ R Z + (((1 - ρ) / ρ) ^ 2 * h) * mushroomPsi ρ R Z) ^ 2
      = (mushroomJacBase ρ R Z) ^ 2 +
        2 * ((1 - ρ) / ρ) ^ 2 * h * (mushroomJacBase ρ R Z * mushroomPsi ρ R Z) +
        (((1 - ρ) / ρ) ^ 4 * h ^ 2) * (mushroomPsi ρ R Z) ^ 2 := by ring
    _ = ((mushroomJacBase ρ R Z) ^ 2 + (2 * ((1 - ρ) / ρ) ^ 4 * h) * mushroomPsi ρ R Z) +
        (((1 - ρ) / ρ) ^ 4 * h ^ 2) * (mushroomPsi ρ R Z) ^ 2 := by
        rw [hm]; ring

private lemma mushroomJacBase_poly {ρ R Z : ℝ} (hR0 : 0 < R) :
    mushroomJacBase ρ R Z =
      1 + mushroomEta Z * (radialU ρ R + radialV ρ R) +
      (mushroomEta Z) ^ 2 * (radialU ρ R * radialV ρ R) := by
  unfold mushroomJacBase radialU radialV
  rw [mushroomR_eq]
  have hRne : R ≠ 0 := hR0.ne'
  field_simp
  ring

private lemma mushroomJacBase_sq_poly {ρ R Z : ℝ} (hR0 : 0 < R) :
    (mushroomJacBase ρ R Z) ^ 2 =
      1 +
      mushroomEta Z * (2 * (radialU ρ R + radialV ρ R)) +
      (mushroomEta Z) ^ 2 * ((radialU ρ R + radialV ρ R) ^ 2 + 2 * (radialU ρ R * radialV ρ R)) +
      (mushroomEta Z) ^ 3 * (2 * (radialU ρ R + radialV ρ R) * (radialU ρ R * radialV ρ R)) +
      (mushroomEta Z) ^ 4 * (radialU ρ R * radialV ρ R) ^ 2 := by
  rw [mushroomJacBase_poly hR0]
  ring

private lemma integrableOn_Ioo_of_Ioc_continuous {ρ : ℝ}
    {f g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 ρ))
    (hg₂ : ContinuousOn g₂ (Set.Icc ρ 1))
    (hf₁ : ∀ R ∈ Set.Ioc 0 ρ, f R = g₁ R)
    (hf₂ : ∀ R ∈ Set.Ioc ρ 1, f R = g₂ R) :
    IntegrableOn f (Set.Ioo 0 1) := by
  have h1 : IntegrableOn f (Set.Ioc 0 ρ) :=
    ((hg₁.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun R hR => (hf₁ R hR).symm) measurableSet_Ioc
  have h2 : IntegrableOn f (Set.Ioc ρ 1) :=
    ((hg₂.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun R hR => (hf₂ R hR).symm) measurableSet_Ioc
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 ρ ∪ Set.Ioc ρ 1 := by
    intro R hR
    by_cases hle : R ≤ ρ
    · exact Or.inl ⟨hR.1, hle⟩
    · exact Or.inr ⟨lt_of_not_ge hle, hR.2.le⟩
  exact (h1.union h2).mono_set hsub

private lemma integrableOn_radial_poly {ρ : ℝ} (hρ0 : 0 < ρ)
    (P : ℝ → ℝ → ℝ → ℝ)
    (hP : Continuous (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)) :
    IntegrableOn (fun R => P (radialU ρ R) (radialV ρ R) R) (Set.Ioo 0 1) := by
  let u₁ : ℝ := (1 - ρ) / ρ - 1
  let v₁ : ℝ := (1 - ρ) / ρ - 1
  let u₂ : ℝ → ℝ := fun R => ((1 - ρ) + (ρ / (1 - ρ)) * (R - ρ)) / R - 1
  let v₂ : ℝ := ρ / (1 - ρ) - 1
  refine integrableOn_Ioo_of_Ioc_continuous (ρ := ρ)
    (g₁ := fun R => P u₁ v₁ R) (g₂ := fun R => P (u₂ R) v₂ R) ?_ ?_ ?_ ?_
  · exact (hP.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
  · have hu₂ : ContinuousOn u₂ (Set.Icc ρ 1) := by
      refine ContinuousOn.sub (ContinuousOn.div ?_ continuousOn_id ?_) continuousOn_const
      · exact (continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      · intro R hR
        exact (lt_of_lt_of_le hρ0 hR.1).ne'
    exact hP.comp_continuousOn (hu₂.prodMk (continuousOn_const.prodMk continuousOn_id))
  · intro R hR
    have hRne : R ≠ 0 := hR.1.ne'
    have hu : radialU ρ R = u₁ := by
      unfold radialU mushroomRadialG
      rw [if_pos hR.2]
      dsimp only [u₁]
      field_simp
    have hv : radialV ρ R = v₁ := by
      unfold radialV mushroomRadialGDeriv
      rw [if_pos hR.2]
    rw [hu, hv]
  · intro R hR
    have hu : radialU ρ R = u₂ R := by
      unfold radialU mushroomRadialG
      rw [if_neg (not_le.mpr hR.1)]
    have hv : radialV ρ R = v₂ := by
      unfold radialV mushroomRadialGDeriv
      rw [if_neg (not_le.mpr hR.1)]
    rw [hu, hv]

private lemma cylInt_one : CylInt (fun _ _ => (1 : ℝ)) := by
  constructor
  · intro _ _
    have hc : Continuous (fun R : ℝ => (1 : ℝ) * (2 * R)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · exact (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma cylInt_mushroomJacBase {ρ : ℝ} (hρ0 : 0 < ρ) :
    CylInt (mushroomJacBase ρ) := by
  have hpu : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hpv : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hpR : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  let p0 : ℝ → ℝ := fun R => 2 * R
  let p1 : ℝ → ℝ := fun R => (radialU ρ R + radialV ρ R) * (2 * R)
  let p2 : ℝ → ℝ := fun R => (radialU ρ R * radialV ρ R) * (2 * R)
  have hp0 : IntegrableOn p0 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun _ _ R => 2 * R) (continuous_const.mul hpR)
  have hp1 : IntegrableOn p1 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun u v R => (u + v) * (2 * R))
      ((hpu.add hpv).mul (continuous_const.mul hpR))
  have hp2 : IntegrableOn p2 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun u v R => (u * v) * (2 * R))
      ((hpu.mul hpv).mul (continuous_const.mul hpR))
  have hEq : ∀ Z : ℝ, Set.EqOn
      (fun R => (p0 R + mushroomEta Z * p1 R) + (mushroomEta Z) ^ 2 * p2 R)
      (fun R => mushroomJacBase ρ R Z * (2 * R)) (Set.Ioo 0 1) := by
    intro Z R hR
    dsimp only
    rw [mushroomJacBase_poly hR.1]
    dsimp only [p0, p1, p2]
    ring
  constructor
  · intro Z _
    have hsum : IntegrableOn
        (fun R => (p0 R + mushroomEta Z * p1 R) + (mushroomEta Z) ^ 2 * p2 R) (Set.Ioo 0 1) :=
      (hp0.add (hp1.const_mul _)).add (hp2.const_mul _)
    exact hsum.congr_fun (hEq Z) measurableSet_Ioo
  · let C0 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, p0 R
    let C1 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, p1 R
    let C2 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, p2 R
    have hcont : Continuous (fun Z : ℝ => (C0 + mushroomEta Z * C1) + (mushroomEta Z) ^ 2 * C2) :=
      (continuous_const.add (continuous_mushroomEta.mul continuous_const)).add
        ((continuous_mushroomEta.pow 2).mul continuous_const)
    have hInt : IntegrableOn
        (fun Z : ℝ => (C0 + mushroomEta Z * C1) + (mushroomEta Z) ^ 2 * C2) (Set.Ioo 0 1) :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    refine hInt.congr_fun (fun Z _ => ?_) measurableSet_Ioo
    dsimp only [C0, C1, C2]
    have h01 : IntegrableOn (fun R => p0 R + mushroomEta Z * p1 R) (Set.Ioo 0 1) :=
      hp0.add (hp1.const_mul _)
    rw [← setIntegral_congr_fun measurableSet_Ioo (hEq Z)]
    rw [integral_add h01 (hp2.const_mul _), integral_add hp0 (hp1.const_mul _)]
    have hm1 : (∫ R in Set.Ioo (0 : ℝ) 1, mushroomEta Z * p1 R) =
        mushroomEta Z * ∫ R in Set.Ioo (0 : ℝ) 1, p1 R := by rw [integral_const_mul]
    have hm2 : (∫ R in Set.Ioo (0 : ℝ) 1, (mushroomEta Z) ^ 2 * p2 R) =
        (mushroomEta Z) ^ 2 * ∫ R in Set.Ioo (0 : ℝ) 1, p2 R := by rw [integral_const_mul]
    rw [hm1, hm2]

private lemma cylInt_mushroomJacBase_sq {ρ : ℝ} (hρ0 : 0 < ρ) :
    CylInt (fun R Z => (mushroomJacBase ρ R Z) ^ 2) := by
  have hpu : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have hpv : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have hpR : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  let q0 : ℝ → ℝ := fun R => 2 * R
  let q1 : ℝ → ℝ := fun R => 2 * (radialU ρ R + radialV ρ R) * (2 * R)
  let q2 : ℝ → ℝ := fun R =>
    ((radialU ρ R + radialV ρ R) ^ 2 + 2 * (radialU ρ R * radialV ρ R)) * (2 * R)
  let q3 : ℝ → ℝ := fun R =>
    (2 * (radialU ρ R + radialV ρ R) * (radialU ρ R * radialV ρ R)) * (2 * R)
  let q4 : ℝ → ℝ := fun R => (radialU ρ R * radialV ρ R) ^ 2 * (2 * R)
  have hq0 : IntegrableOn q0 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun _ _ R => 2 * R) (continuous_const.mul hpR)
  have hq1 : IntegrableOn q1 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun u v R => 2 * (u + v) * (2 * R))
      ((continuous_const.mul (hpu.add hpv)).mul (continuous_const.mul hpR))
  have hq2 : IntegrableOn q2 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun u v R => ((u + v) ^ 2 + 2 * (u * v)) * (2 * R))
      ((((hpu.add hpv).pow 2).add (continuous_const.mul (hpu.mul hpv))).mul
        (continuous_const.mul hpR))
  have hq3 : IntegrableOn q3 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun u v R => (2 * (u + v) * (u * v)) * (2 * R))
      (((continuous_const.mul (hpu.add hpv)).mul (hpu.mul hpv)).mul
        (continuous_const.mul hpR))
  have hq4 : IntegrableOn q4 (Set.Ioo 0 1) :=
    integrableOn_radial_poly hρ0 (fun u v R => (u * v) ^ 2 * (2 * R))
      (((hpu.mul hpv).pow 2).mul (continuous_const.mul hpR))
  have hEq : ∀ Z : ℝ, Set.EqOn
      (fun R => (((q0 R + mushroomEta Z * q1 R) + (mushroomEta Z) ^ 2 * q2 R) +
        (mushroomEta Z) ^ 3 * q3 R) + (mushroomEta Z) ^ 4 * q4 R)
      (fun R => (mushroomJacBase ρ R Z) ^ 2 * (2 * R)) (Set.Ioo 0 1) := by
    intro Z R hR
    dsimp only
    rw [mushroomJacBase_sq_poly hR.1]
    dsimp only [q0, q1, q2, q3, q4]
    ring
  constructor
  · intro Z _
    have hsum : IntegrableOn
        (fun R => (((q0 R + mushroomEta Z * q1 R) + (mushroomEta Z) ^ 2 * q2 R) +
          (mushroomEta Z) ^ 3 * q3 R) + (mushroomEta Z) ^ 4 * q4 R) (Set.Ioo 0 1) :=
      (((hq0.add (hq1.const_mul _)).add (hq2.const_mul _)).add (hq3.const_mul _)).add
        (hq4.const_mul _)
    exact hsum.congr_fun (hEq Z) measurableSet_Ioo
  · let C0 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, q0 R
    let C1 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, q1 R
    let C2 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, q2 R
    let C3 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, q3 R
    let C4 : ℝ := ∫ R in Set.Ioo (0 : ℝ) 1, q4 R
    have hcont : Continuous (fun Z : ℝ =>
        (((C0 + mushroomEta Z * C1) + (mushroomEta Z) ^ 2 * C2) +
          (mushroomEta Z) ^ 3 * C3) + (mushroomEta Z) ^ 4 * C4) :=
      ((((continuous_const.add (continuous_mushroomEta.mul continuous_const)).add
        ((continuous_mushroomEta.pow 2).mul continuous_const)).add
        ((continuous_mushroomEta.pow 3).mul continuous_const)).add
        ((continuous_mushroomEta.pow 4).mul continuous_const))
    have hInt : IntegrableOn (fun Z : ℝ =>
        (((C0 + mushroomEta Z * C1) + (mushroomEta Z) ^ 2 * C2) +
          (mushroomEta Z) ^ 3 * C3) + (mushroomEta Z) ^ 4 * C4) (Set.Ioo 0 1) :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    refine hInt.congr_fun (fun Z _ => ?_) measurableSet_Ioo
    dsimp only [C0, C1, C2, C3, C4]
    have h01 : IntegrableOn (fun R => q0 R + mushroomEta Z * q1 R) (Set.Ioo 0 1) :=
      hq0.add (hq1.const_mul _)
    have h012 : IntegrableOn
        (fun R => (q0 R + mushroomEta Z * q1 R) + (mushroomEta Z) ^ 2 * q2 R) (Set.Ioo 0 1) :=
      h01.add (hq2.const_mul _)
    have h0123 : IntegrableOn
        (fun R => ((q0 R + mushroomEta Z * q1 R) + (mushroomEta Z) ^ 2 * q2 R) +
          (mushroomEta Z) ^ 3 * q3 R) (Set.Ioo 0 1) :=
      h012.add (hq3.const_mul _)
    rw [← setIntegral_congr_fun measurableSet_Ioo (hEq Z)]
    rw [integral_add h0123 (hq4.const_mul _),
        integral_add h012 (hq3.const_mul _),
        integral_add h01 (hq2.const_mul _),
        integral_add hq0 (hq1.const_mul _)]
    have hm1 : (∫ R in Set.Ioo (0 : ℝ) 1, mushroomEta Z * q1 R) =
        mushroomEta Z * ∫ R in Set.Ioo (0 : ℝ) 1, q1 R := by rw [integral_const_mul]
    have hm2 : (∫ R in Set.Ioo (0 : ℝ) 1, (mushroomEta Z) ^ 2 * q2 R) =
        (mushroomEta Z) ^ 2 * ∫ R in Set.Ioo (0 : ℝ) 1, q2 R := by rw [integral_const_mul]
    have hm3 : (∫ R in Set.Ioo (0 : ℝ) 1, (mushroomEta Z) ^ 3 * q3 R) =
        (mushroomEta Z) ^ 3 * ∫ R in Set.Ioo (0 : ℝ) 1, q3 R := by rw [integral_const_mul]
    have hm4 : (∫ R in Set.Ioo (0 : ℝ) 1, (mushroomEta Z) ^ 4 * q4 R) =
        (mushroomEta Z) ^ 4 * ∫ R in Set.Ioo (0 : ℝ) 1, q4 R := by rw [integral_const_mul]
    rw [hm1, hm2, hm3, hm4]

private lemma integral_Ioo_ite_three_quarters (C : ℝ) :
    (∫ Z in Set.Ioo (0 : ℝ) 1, (if Z ≤ 3 / 4 then (0 : ℝ) else C)) = (1 / 4 : ℝ) * C := by
  rw [← integral_Ioc_eq_integral_Ioo]
  have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (3 / 4) ∪ Set.Ioc (3 / 4) 1 := by
    ext x
    constructor
    · intro hx
      by_cases h : x ≤ 3 / 4
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, hx.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (3 / 4)) (Set.Ioc (3 / 4) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hi1 : IntegrableOn (fun Z : ℝ => if Z ≤ 3 / 4 then (0 : ℝ) else C) (Set.Ioc 0 (3 / 4)) := by
    have hc : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 (3 / 4)) := continuousOn_const
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun x hx => by dsimp only; rw [if_pos hx.2]) measurableSet_Ioc
  have hi2 : IntegrableOn (fun Z : ℝ => if Z ≤ 3 / 4 then (0 : ℝ) else C) (Set.Ioc (3 / 4) 1) := by
    have hc : ContinuousOn (fun _ : ℝ => C) (Set.Icc (3 / 4) 1) := continuousOn_const
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun x hx => by dsimp only; rw [if_neg (not_le.mpr hx.1)]) measurableSet_Ioc
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
  have hval1 : (∫ Z in Set.Ioc (0 : ℝ) (3 / 4), if Z ≤ 3 / 4 then (0 : ℝ) else C) = 0 := by
    have heq : Set.EqOn (fun Z : ℝ => if Z ≤ 3 / 4 then (0 : ℝ) else C) (fun _ => 0)
        (Set.Ioc 0 (3 / 4)) := fun x hx => by dsimp only; rw [if_pos hx.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    simp
  have hval2 : (∫ Z in Set.Ioc (3 / 4 : ℝ) 1, if Z ≤ 3 / 4 then (0 : ℝ) else C) =
      (1 / 4 : ℝ) * C := by
    have heq : Set.EqOn (fun Z : ℝ => if Z ≤ 3 / 4 then (0 : ℝ) else C) (fun _ => C)
        (Set.Ioc (3 / 4) 1) := fun x hx => by dsimp only; rw [if_neg (not_le.mpr hx.1)]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    rw [← intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hval1, hval2, zero_add]

private lemma integrableOn_Ioo_ite_three_quarters (C : ℝ) :
    IntegrableOn (fun Z : ℝ => if Z ≤ 3 / 4 then (0 : ℝ) else C) (Set.Ioo 0 1) := by
  refine integrableOn_Ioo_of_Ioc_continuous (ρ := 3 / 4)
    (g₁ := fun _ => (0 : ℝ)) (g₂ := fun _ => C)
    continuousOn_const continuousOn_const ?_ ?_
  · intro Z hZ; rw [if_pos hZ.2]
  · intro Z hZ; rw [if_neg (not_le.mpr hZ.1)]

private lemma integral_mushroomHatS_mul {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    (∫ R in Set.Ioo (0 : ℝ) 1, mushroomHatS ρ R * (2 * R)) = (7 / 12 : ℝ) * ρ ^ 2 := by
  have hcont : Continuous (fun R : ℝ => mushroomHatS ρ R * (2 * R)) :=
    (continuous_mushroomHatS hρ0).mul (continuous_const.mul continuous_id)
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := ρ) (hcont.intervalIntegrable 0 ρ) (hcont.intervalIntegrable ρ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := ρ / 2) (hcont.intervalIntegrable 0 (ρ / 2)) (hcont.intervalIntegrable (ρ / 2) ρ)]
  have h1 : (∫ R in (0 : ℝ)..(ρ / 2), mushroomHatS ρ R * (2 * R)) = ρ ^ 2 / 4 := by
    have hcongr : Set.EqOn (fun R : ℝ => mushroomHatS ρ R * (2 * R)) (fun R : ℝ => 2 * R)
        (Set.uIcc 0 (ρ / 2)) := by
      intro R hR
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hR
      unfold mushroomHatS
      rw [if_pos hR.2]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (ρ / 2), HasDerivAt (fun R : ℝ => R ^ 2) (2 * x) x := by
      intro x _
      simpa using hasDerivAt_pow 2 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (ρ / 2))]
    ring
  have h2 : (∫ R in (ρ / 2)..ρ, mushroomHatS ρ R * (2 * R)) = (1 / 3 : ℝ) * ρ ^ 2 := by
    have hcongr : Set.EqOn (fun R : ℝ => mushroomHatS ρ R * (2 * R))
        (fun R : ℝ => 2 * (1 - R / ρ) * (2 * R)) (Set.uIcc (ρ / 2) ρ) := by
      intro R hR
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hR
      unfold mushroomHatS
      split_ifs with hle1 hle2
      · have hEq : R = ρ / 2 := le_antisymm hle1 hR.1
        rw [hEq]
        field_simp
        ring
      · rfl
      · exact absurd hR.2 hle2
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ Set.uIcc (ρ / 2) ρ,
        HasDerivAt (fun R : ℝ => 2 * R ^ 2 - (4 / (3 * ρ)) * R ^ 3)
          (2 * (1 - x / ρ) * (2 * x)) x := by
      intro x _
      have h2x : HasDerivAt (fun R : ℝ => R ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h3x : HasDerivAt (fun R : ℝ => R ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      convert (h2x.const_mul (2 : ℝ)).sub (h3x.const_mul (4 / (3 * ρ))) using 1
      field_simp
      ring
    have hc2 : Continuous (fun R : ℝ => 2 * (1 - R / ρ) * (2 * R)) :=
      (continuous_const.mul (continuous_const.sub (continuous_id.div_const ρ))).mul
        (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable (ρ / 2) ρ)]
    field_simp
    ring
  have h3 : (∫ R in ρ..1, mushroomHatS ρ R * (2 * R)) = 0 := by
    have hcongr : Set.EqOn (fun R : ℝ => mushroomHatS ρ R * (2 * R)) (fun _ : ℝ => (0 : ℝ))
        (Set.uIcc ρ 1) := by
      intro R hR
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hR
      unfold mushroomHatS
      split_ifs with hle1 hle2
      · linarith [hR.1]
      · have hEq : R = ρ := le_antisymm hle2 hR.1
        rw [hEq]
        field_simp
        ring
      · ring
    rw [intervalIntegral.integral_congr hcongr]
    simp
  rw [h1, h2, h3]
  ring

private lemma integral_mushroomHatS_sq_mul {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    (∫ R in Set.Ioo (0 : ℝ) 1, (mushroomHatS ρ R) ^ 2 * (2 * R)) = (11 / 24 : ℝ) * ρ ^ 2 := by
  have hcont : Continuous (fun R : ℝ => (mushroomHatS ρ R) ^ 2 * (2 * R)) :=
    ((continuous_mushroomHatS hρ0).pow 2).mul (continuous_const.mul continuous_id)
  rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := ρ) (hcont.intervalIntegrable 0 ρ) (hcont.intervalIntegrable ρ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := ρ / 2) (hcont.intervalIntegrable 0 (ρ / 2)) (hcont.intervalIntegrable (ρ / 2) ρ)]
  have h1 : (∫ R in (0 : ℝ)..(ρ / 2), (mushroomHatS ρ R) ^ 2 * (2 * R)) = ρ ^ 2 / 4 := by
    have hcongr : Set.EqOn (fun R : ℝ => (mushroomHatS ρ R) ^ 2 * (2 * R)) (fun R : ℝ => 2 * R)
        (Set.uIcc 0 (ρ / 2)) := by
      intro R hR
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hR
      unfold mushroomHatS
      rw [if_pos hR.2]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (ρ / 2), HasDerivAt (fun R : ℝ => R ^ 2) (2 * x) x := by
      intro x _
      simpa using hasDerivAt_pow 2 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (ρ / 2))]
    ring
  have h2 : (∫ R in (ρ / 2)..ρ, (mushroomHatS ρ R) ^ 2 * (2 * R)) = (5 / 24 : ℝ) * ρ ^ 2 := by
    have hcongr : Set.EqOn (fun R : ℝ => (mushroomHatS ρ R) ^ 2 * (2 * R))
        (fun R : ℝ => (2 * (1 - R / ρ)) ^ 2 * (2 * R)) (Set.uIcc (ρ / 2) ρ) := by
      intro R hR
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hR
      unfold mushroomHatS
      split_ifs with hle1 hle2
      · have hEq : R = ρ / 2 := le_antisymm hle1 hR.1
        rw [hEq]
        field_simp
        ring
      · rfl
      · exact absurd hR.2 hle2
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ x ∈ Set.uIcc (ρ / 2) ρ,
        HasDerivAt (fun R : ℝ => 4 * R ^ 2 - (16 / (3 * ρ)) * R ^ 3 + (2 / ρ ^ 2) * R ^ 4)
          ((2 * (1 - x / ρ)) ^ 2 * (2 * x)) x := by
      intro x _
      have h2x : HasDerivAt (fun R : ℝ => R ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h3x : HasDerivAt (fun R : ℝ => R ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have h4x : HasDerivAt (fun R : ℝ => R ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
      convert ((h2x.const_mul (4 : ℝ)).sub (h3x.const_mul (16 / (3 * ρ)))).add
        (h4x.const_mul (2 / ρ ^ 2)) using 1
      field_simp
      ring
    have hc2 : Continuous (fun R : ℝ => (2 * (1 - R / ρ)) ^ 2 * (2 * R)) :=
      ((continuous_const.mul (continuous_const.sub (continuous_id.div_const ρ))).pow 2).mul
        (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable (ρ / 2) ρ)]
    field_simp
    ring
  have h3 : (∫ R in ρ..1, (mushroomHatS ρ R) ^ 2 * (2 * R)) = 0 := by
    have hcongr : Set.EqOn (fun R : ℝ => (mushroomHatS ρ R) ^ 2 * (2 * R)) (fun _ : ℝ => (0 : ℝ))
        (Set.uIcc ρ 1) := by
      intro R hR
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hR
      unfold mushroomHatS
      split_ifs with hle1 hle2
      · linarith [hR.1]
      · have hEq : R = ρ := le_antisymm hle2 hR.1
        rw [hEq]
        field_simp
        ring
      · ring
    rw [intervalIntegral.integral_congr hcongr]
    simp
  rw [h1, h2, h3]
  ring

private lemma inner_integral_mushroomPsi {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (Z : ℝ) :
    (∫ R in Set.Ioo (0 : ℝ) 1, mushroomPsi ρ R Z * (2 * R)) =
      if Z ≤ 3 / 4 then 0 else (7 / 3 : ℝ) * ρ ^ 2 := by
  unfold mushroomPsi
  split_ifs with hZ
  · simp
  · have hfun : (fun R : ℝ => 4 * mushroomHatS ρ R * (2 * R)) =
        fun R => 4 * (mushroomHatS ρ R * (2 * R)) := by ext R; ring
    rw [hfun, integral_const_mul, integral_mushroomHatS_mul hρ0 hρ1]
    ring

private lemma inner_integral_mushroomPsi_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (Z : ℝ) :
    (∫ R in Set.Ioo (0 : ℝ) 1, (mushroomPsi ρ R Z) ^ 2 * (2 * R)) =
      if Z ≤ 3 / 4 then 0 else (22 / 3 : ℝ) * ρ ^ 2 := by
  unfold mushroomPsi
  split_ifs with hZ
  · simp
  · have hfun : (fun R : ℝ => (4 * mushroomHatS ρ R) ^ 2 * (2 * R)) =
        fun R => 16 * ((mushroomHatS ρ R) ^ 2 * (2 * R)) := by ext R; ring
    rw [hfun, integral_const_mul, integral_mushroomHatS_sq_mul hρ0 hρ1]
    ring

private lemma cylInt_mushroomPsi {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    CylInt (mushroomPsi ρ) := by
  constructor
  · intro Z _
    unfold mushroomPsi
    split_ifs
    · exact ((continuousOn_const.mul (continuousOn_const.mul continuousOn_id)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    · have hc : Continuous (fun R : ℝ => 4 * mushroomHatS ρ R * (2 * R)) :=
        (continuous_const.mul (continuous_mushroomHatS hρ0)).mul
          (continuous_const.mul continuous_id)
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · refine (integrableOn_Ioo_ite_three_quarters ((7 / 3 : ℝ) * ρ ^ 2)).congr_fun
      (fun Z _ => (inner_integral_mushroomPsi hρ0 hρ1 Z).symm) measurableSet_Ioo

private lemma cylInt_mushroomPsi_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    CylInt (fun R Z => (mushroomPsi ρ R Z) ^ 2) := by
  constructor
  · intro Z _
    dsimp only [mushroomPsi]
    split_ifs
    · have hc : Continuous (fun R : ℝ => (0 : ℝ) ^ 2 * (2 * R)) :=
        continuous_const.mul (continuous_const.mul continuous_id)
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · have hc : Continuous (fun R : ℝ => (4 * mushroomHatS ρ R) ^ 2 * (2 * R)) :=
        ((continuous_const.mul (continuous_mushroomHatS hρ0)).pow 2).mul
          (continuous_const.mul continuous_id)
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · refine (integrableOn_Ioo_ite_three_quarters ((22 / 3 : ℝ) * ρ ^ 2)).congr_fun
      (fun Z _ => (inner_integral_mushroomPsi_sq hρ0 hρ1 Z).symm) measurableSet_Ioo

private lemma cylAvg_mushroomPsi {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    cylAvg (mushroomPsi ρ) = (7 / 12 : ℝ) * ρ ^ 2 := by
  unfold cylAvg
  simp_rw [inner_integral_mushroomPsi hρ0 hρ1]
  rw [integral_Ioo_ite_three_quarters]
  ring

private lemma cylAvg_mushroomPsi_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    cylAvg (fun R Z => (mushroomPsi ρ R Z) ^ 2) = (11 / 6 : ℝ) * ρ ^ 2 := by
  unfold cylAvg
  dsimp only
  simp_rw [inner_integral_mushroomPsi_sq hρ0 hρ1]
  rw [integral_Ioo_ite_three_quarters]
  ring

private lemma cylAvg_mushroomJac_formula {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (h : ℝ) :
    cylAvg (mushroomJac ρ h) =
      cylAvg (mushroomJacBase ρ) + ((7 / 12 : ℝ) * (1 - ρ) ^ 2) * h := by
  have hcongr := cylAvg_congr (f := mushroomJac ρ h)
    (g := fun R Z => mushroomJacBase ρ R Z + (((1 - ρ) / ρ) ^ 2 * h) * mushroomPsi ρ R Z)
    (fun R hR Z _ => mushroomJac_linear hρ0 hR.1 h Z)
  rw [hcongr, cylAvg_add (cylInt_mushroomJacBase hρ0)
      ((cylInt_mushroomPsi hρ0 hρ1).const_mul _),
      cylAvg_const_mul, cylAvg_mushroomPsi hρ0 hρ1]
  field_simp

private lemma cylAvg_mushroomJac_sq_formula {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (h : ℝ) :
    cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) =
      cylAvg (fun R Z => (mushroomJacBase ρ R Z) ^ 2) +
      (2 * ((1 - ρ) / ρ) ^ 4 * cylAvg (mushroomPsi ρ)) * h +
      ((11 / 6 : ℝ) * ((1 - ρ) ^ 4 / ρ ^ 2)) * h ^ 2 := by
  have hcongr := cylAvg_congr (f := fun R Z => (mushroomJac ρ h R Z) ^ 2)
    (g := fun R Z =>
      ((mushroomJacBase ρ R Z) ^ 2 + (2 * ((1 - ρ) / ρ) ^ 4 * h) * mushroomPsi ρ R Z) +
      (((1 - ρ) / ρ) ^ 4 * h ^ 2) * (mushroomPsi ρ R Z) ^ 2)
    (fun R hR Z _ => mushroomJac_sq_quad hρ0 hR.1 h Z)
  have hI1 : CylInt (fun R Z => (mushroomJacBase ρ R Z) ^ 2 +
      (2 * ((1 - ρ) / ρ) ^ 4 * h) * mushroomPsi ρ R Z) :=
    (cylInt_mushroomJacBase_sq hρ0).add ((cylInt_mushroomPsi hρ0 hρ1).const_mul _)
  rw [hcongr, cylAvg_add hI1 ((cylInt_mushroomPsi_sq hρ0 hρ1).const_mul _),
      cylAvg_add (cylInt_mushroomJacBase_sq hρ0) ((cylInt_mushroomPsi hρ0 hρ1).const_mul _),
      cylAvg_const_mul, cylAvg_const_mul, cylAvg_mushroomPsi_sq hρ0 hρ1]
  field_simp

private lemma cylAvg_mushroomD3z_sq_formula {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (h : ℝ) :
    cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) =
      cylAvg (fun _ _ => (1 : ℝ)) +
      (2 * cylAvg (mushroomPsi ρ)) * h +
      ((11 / 6 : ℝ) * ρ ^ 2) * h ^ 2 := by
  have hcongr := cylAvg_congr (f := fun R Z => (mushroomD3z ρ h R Z) ^ 2)
    (g := fun R Z => (1 + (2 * h) * mushroomPsi ρ R Z) + h ^ 2 * (mushroomPsi ρ R Z) ^ 2)
    (fun R _ Z _ => by rw [mushroomD3z_eq]; ring)
  have hI1 : CylInt (fun R Z => (1 : ℝ) + (2 * h) * mushroomPsi ρ R Z) :=
    cylInt_one.add ((cylInt_mushroomPsi hρ0 hρ1).const_mul _)
  rw [hcongr, cylAvg_add hI1 ((cylInt_mushroomPsi_sq hρ0 hρ1).const_mul _),
      cylAvg_add cylInt_one ((cylInt_mushroomPsi hρ0 hρ1).const_mul _),
      cylAvg_const_mul, cylAvg_const_mul, cylAvg_mushroomPsi_sq hρ0 hρ1]
  ring

private lemma my_tendsto_inv_atTop_zero : Tendsto (fun h : ℝ => h⁻¹) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹ + 1, fun h hh => ?_⟩
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hpos : 0 < h := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)]
  have hlt : ε⁻¹ < h := by linarith
  have h1 : 1 < h * ε := by
    have := mul_lt_mul_of_pos_right hlt hε
    rwa [inv_mul_cancel₀ hε.ne'] at this
  have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hpos)
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
  exact h2

private lemma tendsto_linear_div {a b K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun h : ℝ => (a + b * h) / (K * h)) atTop (nhds (b / K)) := by
  have hlim : Tendsto (fun h : ℝ => b / K + (a / K) * h⁻¹) atTop (nhds (b / K + (a / K) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul my_tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hhne : h ≠ 0 := hh.ne'
  field_simp
  ring

private lemma tendsto_quad_div {a b c K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun h : ℝ => (a + b * h + c * h ^ 2) / (K * h ^ 2)) atTop (nhds (c / K)) := by
  have hinv2 : Tendsto (fun h : ℝ => h⁻¹ * h⁻¹) atTop (nhds (0 * 0)) :=
    my_tendsto_inv_atTop_zero.mul my_tendsto_inv_atTop_zero
  have hlim : Tendsto (fun h : ℝ => c / K + (b / K) * h⁻¹ + (a / K) * (h⁻¹ * h⁻¹))
      atTop (nhds (c / K + (b / K) * 0 + (a / K) * (0 * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul my_tendsto_inv_atTop_zero)).add
      (tendsto_const_nhds.mul hinv2)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hhne : h ≠ 0 := hh.ne'
  field_simp
  ring

private lemma mushroomMap_asymptotic_parts14 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    (∀ h : ℝ, 0 < h → ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∀ Z ∈ Set.Ioo (0 : ℝ) 1,
      0 < mushroomJac ρ h R Z) ∧
    Tendsto (fun h : ℝ => cylAvg (mushroomJac ρ h) / ((1 - ρ) ^ 2 * h))
      atTop (nhds (7 / 12 : ℝ)) ∧
    Tendsto (fun h : ℝ => cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) /
        (((1 - ρ) ^ 4 / ρ ^ 2) * h ^ 2))
      atTop (nhds (11 / 6 : ℝ)) ∧
    Tendsto (fun h : ℝ => cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) / (ρ ^ 2 * h ^ 2))
      atTop (nhds (11 / 6 : ℝ)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh R hR Z _
    rw [mushroomJac_eq_base_mul_d3z]
    have hr_pos : 0 < mushroomR ρ R Z := by
      have hlt := mushroomR_strictMono hρ0 hρ1 Z hR.1
      dsimp only at hlt
      rwa [mushroomR_zero hρ0] at hlt
    have hg'_pos : 0 < mushroomRadialGDeriv ρ R := by
      unfold mushroomRadialGDeriv
      split_ifs
      · exact div_pos h1ρ hρ0
      · exact div_pos hρ0 h1ρ
    have hdr_pos : 0 < (1 - mushroomEta Z) + mushroomEta Z * mushroomRadialGDeriv ρ R := by
      have hη0 := mushroomEta_nonneg Z
      have hη1 := mushroomEta_le_one Z
      by_cases hη : mushroomEta Z = 0
      · rw [hη]; norm_num
      · have hηpos : 0 < mushroomEta Z := lt_of_le_of_ne hη0 (Ne.symm hη)
        nlinarith
    have hbase_pos : 0 < mushroomJacBase ρ R Z := by
      unfold mushroomJacBase
      exact mul_pos (div_pos hr_pos hR.1) hdr_pos
    have hd3_pos : 0 < mushroomD3z ρ h R Z := by
      unfold mushroomD3z
      split_ifs
      · norm_num
      · have hs := mushroomHatS_nonneg hρ0 R
        nlinarith
    exact mul_pos hbase_pos hd3_pos
  · have hK : (1 - ρ) ^ 2 ≠ 0 := pow_ne_zero 2 h1ρ.ne'
    have hlim := tendsto_linear_div
      (a := cylAvg (mushroomJacBase ρ))
      (b := (7 / 12 : ℝ) * (1 - ρ) ^ 2)
      (K := (1 - ρ) ^ 2) hK
    have hval : ((7 / 12 : ℝ) * (1 - ρ) ^ 2) / (1 - ρ) ^ 2 = 7 / 12 := by
      field_simp
    rw [hval] at hlim
    refine hlim.congr (fun h => ?_)
    rw [cylAvg_mushroomJac_formula hρ0 hρ1 h]
  · have hK : (1 - ρ) ^ 4 / ρ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 4 h1ρ.ne') (pow_ne_zero 2 hρ0.ne')
    have hlim := tendsto_quad_div
      (a := cylAvg (fun R Z => (mushroomJacBase ρ R Z) ^ 2))
      (b := 2 * ((1 - ρ) / ρ) ^ 4 * cylAvg (mushroomPsi ρ))
      (c := (11 / 6 : ℝ) * ((1 - ρ) ^ 4 / ρ ^ 2))
      (K := (1 - ρ) ^ 4 / ρ ^ 2) hK
    have hval : ((11 / 6 : ℝ) * ((1 - ρ) ^ 4 / ρ ^ 2)) / ((1 - ρ) ^ 4 / ρ ^ 2) = 11 / 6 := by
      field_simp
    rw [hval] at hlim
    refine hlim.congr (fun h => ?_)
    rw [cylAvg_mushroomJac_sq_formula hρ0 hρ1 h]
  · have hK : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0.ne'
    have hlim := tendsto_quad_div
      (a := cylAvg (fun _ _ => (1 : ℝ)))
      (b := 2 * cylAvg (mushroomPsi ρ))
      (c := (11 / 6 : ℝ) * ρ ^ 2)
      (K := ρ ^ 2) hK
    have hval : ((11 / 6 : ℝ) * ρ ^ 2) / ρ ^ 2 = 11 / 6 := by
      field_simp
    rw [hval] at hlim
    refine hlim.congr (fun h => ?_)
    rw [cylAvg_mushroomD3z_sq_formula hρ0 hρ1 h]

/-- True `h → ∞` limit of the ratio in part 5 of `mushroomMap_asymptotic_sharpness`:
for any fixed `ρ ∈ (0, 1/2)`, it carries an extra factor `(1 - ρ)^4 < 1`. -/
private lemma mushroomMap_ratio_limit_true {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    Tendsto (fun h : ℝ =>
        ((Real.pi ^ 2 / 16) * (cylAvg (mushroomJac ρ h)) ^ 4 /
          cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2)) /
          cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2))
      atTop (nhds ((2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4)) := by
  have ⟨_, hA, hB, hC⟩ := mushroomMap_asymptotic_parts14 hρ0 hρ1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hNum : Tendsto (fun h : ℝ =>
      (Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (cylAvg (mushroomJac ρ h) / ((1 - ρ) ^ 2 * h)) ^ 4)
      atTop (nhds ((Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (7 / 12 : ℝ) ^ 4)) :=
    tendsto_const_nhds.mul (hA.pow 4)
  have hDiv1 : Tendsto (fun h : ℝ =>
      ((Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (cylAvg (mushroomJac ρ h) / ((1 - ρ) ^ 2 * h)) ^ 4) /
        (cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) / (((1 - ρ) ^ 4 / ρ ^ 2) * h ^ 2)))
      atTop (nhds ((Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (7 / 12 : ℝ) ^ 4 / (11 / 6 : ℝ))) :=
    hNum.div hB (by norm_num)
  have hDiv2 : Tendsto (fun h : ℝ =>
      (((Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (cylAvg (mushroomJac ρ h) / ((1 - ρ) ^ 2 * h)) ^ 4) /
        (cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) / (((1 - ρ) ^ 4 / ρ ^ 2) * h ^ 2))) /
        (cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) / (ρ ^ 2 * h ^ 2)))
      atTop (nhds (((Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (7 / 12 : ℝ) ^ 4 / (11 / 6 : ℝ)) /
        (11 / 6 : ℝ))) :=
    hDiv1.div hC (by norm_num)
  have hval :
      ((Real.pi ^ 2 / 16) * (1 - ρ) ^ 4 * (7 / 12 : ℝ) ^ 4 / (11 / 6 : ℝ)) / (11 / 6 : ℝ) =
        (2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4 := by ring
  rw [hval] at hDiv2
  have hB_pos : ∀ᶠ h in atTop, 0 < cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) := by
    have h1 := hB.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 11 / 6))
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with h hpos hh
    have hden : 0 < ((1 - ρ) ^ 4 / ρ ^ 2) * h ^ 2 := by positivity
    have h2 := mul_pos hpos hden
    rwa [div_mul_cancel₀ _ hden.ne'] at h2
  have hC_pos : ∀ᶠ h in atTop, 0 < cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) := by
    have h1 := hC.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 11 / 6))
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with h hpos hh
    have hden : 0 < ρ ^ 2 * h ^ 2 := by positivity
    have h2 := mul_pos hpos hden
    rwa [div_mul_cancel₀ _ hden.ne'] at h2
  refine hDiv2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB_pos, hC_pos] with h hh hBp hCp
  have hhne : h ≠ 0 := hh.ne'
  have hBne : cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2) ≠ 0 := hBp.ne'
  have hCne : cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2) ≠ 0 := hCp.ne'
  field_simp <;> ring

/-- Disproof of the stated 5th conjunct of `mushroomMap_asymptotic_sharpness`:
for every `ρ ∈ (0, 1/2)`, `(1 - ρ)^4 < 1`, so the limit cannot be `2401 * π^2 / 1115136`. -/
private lemma mushroomMap_ratio_limit_ne_stated {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ¬ Tendsto (fun h : ℝ =>
        ((Real.pi ^ 2 / 16) * (cylAvg (mushroomJac ρ h)) ^ 4 /
          cylAvg (fun R Z => (mushroomJac ρ h R Z) ^ 2)) /
          cylAvg (fun R Z => (mushroomD3z ρ h R Z) ^ 2))
      atTop (nhds (2401 * Real.pi ^ 2 / 1115136)) := by
  intro hfalse
  have htrue := mushroomMap_ratio_limit_true hρ0 hρ1
  have heq : (2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4 = 2401 * Real.pi ^ 2 / 1115136 :=
    tendsto_nhds_unique htrue hfalse
  have hpi : 0 < 2401 * Real.pi ^ 2 / 1115136 := by
    have := Real.pi_pos
    positivity
  have h1 : (1 - ρ) ^ 4 < 1 := by
    have h0 : 0 < 1 - ρ := by linarith
    have hlt : 1 - ρ < 1 := by linarith
    have hsq : (1 - ρ) ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (1 - ρ)]
  nlinarith

/-- Explicit counterexample at `ρ = 1 / 4 ∈ (0, 1 / 2)` showing that the 5th conjunct of
`mushroomMap_asymptotic_sharpness` is false (its actual `h → ∞` limit is
`(81 / 256) * (2401 * Real.pi ^ 2 / 1115136)`). -/
private lemma mushroomMap_asymptotic_sharpness_counterexample :
    Tendsto (fun h : ℝ =>
        ((Real.pi ^ 2 / 16) * (cylAvg (mushroomJac (1 / 4) h)) ^ 4 /
          cylAvg (fun R Z => (mushroomJac (1 / 4) h R Z) ^ 2)) /
          cylAvg (fun R Z => (mushroomD3z (1 / 4) h R Z) ^ 2))
      atTop (nhds ((81 / 256 : ℝ) * (2401 * Real.pi ^ 2 / 1115136))) ∧
    ¬ Tendsto (fun h : ℝ =>
        ((Real.pi ^ 2 / 16) * (cylAvg (mushroomJac (1 / 4) h)) ^ 4 /
          cylAvg (fun R Z => (mushroomJac (1 / 4) h R Z) ^ 2)) /
          cylAvg (fun R Z => (mushroomD3z (1 / 4) h R Z) ^ 2))
      atTop (nhds (2401 * Real.pi ^ 2 / 1115136)) := by
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  refine ⟨?_, mushroomMap_ratio_limit_ne_stated h0 h1⟩
  have htrue := mushroomMap_ratio_limit_true h0 h1
  have hval : (2401 * Real.pi ^ 2 / 1115136) * (1 - (1 / 4 : ℝ)) ^ 4 =
      (81 / 256 : ℝ) * (2401 * Real.pi ^ 2 / 1115136) := by ring
  rwa [hval] at htrue

/-- In the iterated limit `ρ → 0⁺` after `h → ∞`, the true `h → ∞` limit converges to
`2401 * Real.pi ^ 2 / 1115136`. -/
private lemma mushroomMap_ratio_iterated_limit :
    Tendsto (fun ρ : ℝ => (2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (2401 * Real.pi ^ 2 / 1115136)) := by
  have hcont : Continuous (fun ρ : ℝ => (2401 * Real.pi ^ 2 / 1115136) * (1 - ρ) ^ 4) :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow 4)
  have h0 := hcont.tendsto (0 : ℝ)
  have hval : (2401 * Real.pi ^ 2 / 1115136) * (1 - (0 : ℝ)) ^ 4 =
      2401 * Real.pi ^ 2 / 1115136 := by ring
  rw [hval] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- Positivity of `mushroomJac` on `(0, 1) × (0, 1)` and exact `h → ∞` asymptotic integrals
of the actual 3D mushroom-eruption map (`7/12`, `11/6`, `11/6`, exact ratio
`(2401 π² / 1115136) * (1 - ρ)⁴` at fixed `ρ ∈ (0, 1/2)`, converging to `2401 π² / 1115136`
as `ρ → 0⁺`). -/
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
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (2401 * Real.pi ^ 2 / 1115136)) := by
  have ⟨h1, h2, h3, h4⟩ := mushroomMap_asymptotic_parts14 hρ0 hρ1
  exact ⟨h1, h2, h3, h4, mushroomMap_ratio_limit_true hρ0 hρ1, mushroomMap_ratio_iterated_limit⟩

end PolymerGelSwelling

end
