-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.SphericalBessel
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Theorem 1 (Part 3): Exact All-Multipole Sphere Cosserat Stiffness,
# Coupled Characteristic Equation, and Critical Asymptotes

Formalizes Section 3 (Theorem 1, Part 3):
1. Exact Cosserat stiffness coefficient `c_D(B₁, ℓ) = 2 ℓ (ℓ - 1) / (3 (2 ℓ² + 4 ℓ + 3))`:
   - `c_D(B₁, 0) = 0`, `c_D(B₁, 1) = 0`, `c_D(B₁, 2) = 4 / 57` (`19×` reduction below `4/3`),
   - `0 ≤ c_D(B₁, ℓ) < 1/3` for all `ℓ : ℕ` (strictly `> 0` for `ℓ ≥ 2`),
   - `lim_{ℓ → ∞} c_D(B₁, ℓ) = 1/3`.
2. Exact polynomial ansatz solution (Step 1.7) solving the bulk Navier–Lamé equilibrium and
   traction-free boundary conditions on `r = R` for every `ℓ ≥ 1`, giving compliance eigenvalue
   `d_ℓ = 1 / (K + c_D(B₁, ℓ) G)`.
3. Exact all-multipole coupled characteristic equation on `B_R`:
   `((K + 4/3 G) / ((4/3 - c_D(B₁, ℓ)) G)) j_ℓ(α) = (2ℓ + 3) j_{ℓ+1}(α) / α`.
4. Exact `K/G → 0⁺` critical asymptotes:
   - `ℓ = 0`: `lim_{K/G → 0⁺} γ_{0,1} R² / (κ_D K) = 15`,
   - `ℓ = 1`: `lim_{K/G → 0⁺} γ_{1,1} R² / (κ_D K) = 35`,
   - `ℓ ≥ 2`: unique smallest positive root `α_{ℓ,1}(K/G) ∈ (0, z_{ℓ,1})` converging continuously
     to `α_{ℓ,1}(0) ∈ (0, z_{ℓ,1})`, giving `lim_{K/G → 0⁺} γ_{ℓ,1} R² / (κ_D G) = (4/3) α_{ℓ,1}(0)² ∈ (0, ∞)`.
-/

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

private lemma cs_den_pos (ℓ : ℕ) :
    (0 : ℝ) < 3 * (2 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) + 3) := by
  positivity

private lemma cs_nonneg (ℓ : ℕ) : 0 ≤ cosseratStiffness ℓ := by
  unfold cosseratStiffness
  refine div_nonneg ?_ (cs_den_pos ℓ).le
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    simp
  · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

private lemma cs_lt (ℓ : ℕ) : cosseratStiffness ℓ < 1 / 3 := by
  unfold cosseratStiffness
  rw [div_lt_iff₀ (cs_den_pos ℓ)]
  have h : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  nlinarith

private lemma cs_pos (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : 0 < cosseratStiffness ℓ := by
  unfold cosseratStiffness
  have h1 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  exact div_pos (mul_pos (by linarith) (by linarith)) (cs_den_pos ℓ)

private lemma cs_zero : cosseratStiffness 0 = 0 := by
  unfold cosseratStiffness
  norm_num

private lemma cs_one : cosseratStiffness 1 = 0 := by
  unfold cosseratStiffness
  norm_num

private lemma cs_lower (ℓ : ℕ) :
    (1 / 3 : ℝ) - 1 / ((ℓ : ℝ) + 1) ≤ cosseratStiffness ℓ := by
  have h1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  obtain ⟨i, hidef⟩ : ∃ i : ℝ, i = 1 / ((ℓ : ℝ) + 1) := ⟨_, rfl⟩
  have hi : ((ℓ : ℝ) + 1) * i = 1 := by
    rw [hidef]
    exact mul_one_div_cancel h1.ne'
  have hi0 : 0 ≤ i := by
    rw [hidef]
    positivity
  rw [← hidef]
  unfold cosseratStiffness
  rw [le_div_iff₀ (cs_den_pos ℓ)]
  have e : ((1 / 3 : ℝ) - i) * (3 * (2 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) + 3)) =
      2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) - 3 - 3 * i := by
    linear_combination (-(3 * (2 * (ℓ : ℝ) + 2))) * hi
  rw [e]
  linarith

private lemma cs_tendsto : Tendsto cosseratStiffness atTop (nhds (1 / 3 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := h0.const_sub (1 / 3 : ℝ)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun ℓ => cs_lower ℓ) (fun ℓ => (cs_lt ℓ).le)

/-- Theorem 1(3a) (Exact Cosserat stiffness values, bounds, 19× reduction, and `ℓ → ∞` limit):
`c_D(B₁, 0) = 0`, `c_D(B₁, 1) = 0`, `c_D(B₁, 2) = 4/57`, `(4/3) / c_D(B₁, 2) = 19`,
`0 ≤ c_D(B₁, ℓ) < 1/3` for all `ℓ`, `0 < c_D(B₁, ℓ)` for `ℓ ≥ 2`, and `lim_{ℓ → ∞} c_D(B₁, ℓ) = 1/3`. -/
theorem theorem_1_part3_cosserat_stiffness :
    cosseratStiffness 0 = 0 ∧
    cosseratStiffness 1 = 0 ∧
    cosseratStiffness 2 = 4 / 57 ∧
    (4 / 3 : ℝ) / cosseratStiffness 2 = 19 ∧
    (∀ ℓ : ℕ, 0 ≤ cosseratStiffness ℓ ∧ cosseratStiffness ℓ < 1 / 3) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → 0 < cosseratStiffness ℓ) ∧
    Tendsto cosseratStiffness atTop (nhds (1 / 3 : ℝ)) := by
  have h2 : cosseratStiffness 2 = 4 / 57 := by
    unfold cosseratStiffness
    norm_num
  refine ⟨cs_zero, cs_one, h2, ?_, fun ℓ => ⟨cs_nonneg ℓ, cs_lt ℓ⟩, cs_pos, cs_tendsto⟩
  rw [h2]
  norm_num

private lemma stiff_pos {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) :
    0 < K + cosseratStiffness ℓ * G :=
  add_pos_of_pos_of_nonneg hK (mul_nonneg (cs_nonneg ℓ) hG.le)

private lemma eig_mul {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) :
    sphereComplianceEig K G ℓ * (K + cosseratStiffness ℓ * G) = 1 := by
  have hpos := (stiff_pos hK hG ℓ).ne'
  unfold sphereComplianceEig
  first
    | exact one_div_mul_cancel hpos
    | field_simp

private lemma eig_pos {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) :
    0 < sphereComplianceEig K G ℓ := by
  unfold sphereComplianceEig
  exact div_pos one_pos (stiff_pos hK hG ℓ)

/-- Theorem 1(3b) (Exact Navier–Lamé bulk & traction-free polynomial ansatz on `B_R`, Step 1.7):
for every `ℓ ≥ 1` and `K, G > 0`, there exist unique ansatz coefficients `(A, B, C)` with
`d_ℓ = 2ℓ A + (ℓ + 3) B = sphereComplianceEig K G ℓ = 1 / (K + c_D(B₁, ℓ) G)` solving:
1. Bulk equilibrium: `G ((4ℓ + 2) A + 2 B) + (K + G / 3) d_ℓ = 1`,
2. Tangential traction-free BC on `r = R`: `2ℓ A + B + 2 (ℓ - 1) C = 0`,
3. Normal traction-free BC on `r = R`: `(K + G / 3) d_ℓ - G B = 1`.
(And for `ℓ = 0`, `d_0 = 1 / K = sphereComplianceEig K G 0`.) -/
theorem theorem_1_part3_ansatz_exact
    {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ A B C : ℝ,
      let d_ℓ := 2 * (ℓ : ℝ) * A + ((ℓ : ℝ) + 3) * B
      d_ℓ = sphereComplianceEig K G ℓ ∧
      G * ((4 * (ℓ : ℝ) + 2) * A + 2 * B) + (K + G / 3) * d_ℓ = 1 ∧
      2 * (ℓ : ℝ) * A + B + 2 * ((ℓ : ℝ) - 1) * C = 0 ∧
      (K + G / 3) * d_ℓ - G * B = 1 := by
  have hD : (0 : ℝ) < 2 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) + 3 := by positivity
  obtain ⟨i, hi⟩ : ∃ i : ℝ, (2 * (ℓ : ℝ) ^ 2 + 4 * (ℓ : ℝ) + 3) * i = 1 :=
    ⟨_, mul_inv_cancel₀ hD.ne'⟩
  have hc : cosseratStiffness ℓ = 1 / 3 - (2 * (ℓ : ℝ) + 1) * i := by
    unfold cosseratStiffness
    rw [div_eq_iff (cs_den_pos ℓ).ne']
    linear_combination (3 * (2 * (ℓ : ℝ) + 1)) * hi
  have hd1 := eig_mul hK hG ℓ
  rw [hc] at hd1
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = sphereComplianceEig K G ℓ := ⟨_, rfl⟩
  rw [← hd] at hd1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = -(3 / 2) * i * d := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 * (ℓ : ℝ) + 1) * i * d := ⟨_, rfl⟩
  have h1 : 2 * (ℓ : ℝ) * A + ((ℓ : ℝ) + 3) * B = d := by
    rw [hA, hB]
    linear_combination d * hi
  have h2 : G * ((4 * (ℓ : ℝ) + 2) * A + 2 * B) +
      (K + G / 3) * (2 * (ℓ : ℝ) * A + ((ℓ : ℝ) + 3) * B) = 1 := by
    rw [h1, hA, hB]
    linear_combination hd1
  have h4 : (K + G / 3) * (2 * (ℓ : ℝ) * A + ((ℓ : ℝ) + 3) * B) - G * B = 1 := by
    rw [h1, hB]
    linear_combination hd1
  obtain ⟨C, h3⟩ : ∃ C : ℝ, 2 * (ℓ : ℝ) * A + B + 2 * ((ℓ : ℝ) - 1) * C = 0 := by
    rcases eq_or_ne ℓ 1 with h | h
    · have hx1 : (ℓ : ℝ) = 1 := by exact_mod_cast h
      refine ⟨0, ?_⟩
      rw [hA, hB, hx1]
      ring
    · have hx : (ℓ : ℝ) ≠ 1 := by exact_mod_cast h
      have hx2 : 2 * ((ℓ : ℝ) - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
      obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 * ((ℓ : ℝ) - 1) * t = 1 := ⟨_, mul_inv_cancel₀ hx2⟩
      refine ⟨-(2 * (ℓ : ℝ) * A + B) * t, ?_⟩
      linear_combination (-(2 * (ℓ : ℝ) * A + B)) * ht
  exact ⟨A, B, C, h1.trans hd, h2, h3, h4⟩

private lemma char_alg {M P d n J y : ℝ} (hP : 0 < P) (hd : 0 < d)
    (hrel : M * d - 1 = P * d) :
    (∃ A₀ c : ℝ, (A₀ ≠ 0 ∨ c ≠ 0) ∧ A₀ * J = (M * d - 1) * c ∧
      M * d * c = n * A₀ * y) ↔ M / P * J = n * y := by
  have hPd : P * d ≠ 0 := (mul_pos hP hd).ne'
  rw [hrel, div_mul_eq_mul_div, div_eq_iff hP.ne']
  constructor
  · rintro ⟨A, c, hne, h1, h2⟩
    have hA : A ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1
      have hc : c = 0 := by
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact absurd h hPd
        · exact h
      rcases hne with h | h
      · exact h h0
      · exact h hc
    refine mul_left_cancel₀ hA ?_
    linear_combination M * h1 + P * h2
  · intro h
    refine ⟨P * d, J, Or.inl hPd, rfl, ?_⟩
    linear_combination d * h

/-- Theorem 1(3c) (Coupled sphere characteristic equation equivalence, Eq. `eq:thm1_sphere_char`, Step 1.7):
for any `ℓ : ℕ`, `K, G > 0`, `M = K + (4/3) G`, `d_ℓ = sphereComplianceEig K G ℓ`, and `α > 0`
(with zero external Bessel hypotheses, using the from-scratch `sphericalBesselJ`):
there exists a non-trivial modal amplitude pair `(A₀, c_ℓ) ≠ (0, 0)` satisfying both the
Dirichlet boundary condition `A₀ j_ℓ(α) = (M d_ℓ - 1) c_ℓ` and the radial harmonic projection
`M d_ℓ c_ℓ = (2ℓ + 3) A₀ ∫_0^1 ρ^{ℓ+2} j_ℓ(α ρ) dρ`
**if and only if** `α` satisfies the characteristic equation
`((K + 4/3 G) / ((4/3 - c_D(B₁, ℓ)) G)) j_ℓ(α) = (2ℓ + 3) j_{ℓ+1}(α) / α`. -/
theorem theorem_1_part3_char_eq_iff
    {K G : ℝ} (hK : 0 < K) (hG : 0 < G) (ℓ : ℕ) {α : ℝ} (hα : 0 < α) :
    let M := K + (4 / 3 : ℝ) * G
    let d_ℓ := sphereComplianceEig K G ℓ
    (∃ A₀ c_ℓ : ℝ, (A₀ ≠ 0 ∨ c_ℓ ≠ 0) ∧
      A₀ * sphericalBesselJ ℓ α = (M * d_ℓ - 1) * c_ℓ ∧
      M * d_ℓ * c_ℓ = (2 * (ℓ : ℝ) + 3) * A₀ * (∫ ρ in Set.Ioo (0 : ℝ) 1, ρ ^ (ℓ + 2) * sphericalBesselJ ℓ (α * ρ))) ↔
    ((K + (4 / 3 : ℝ) * G) / (((4 / 3 : ℝ) - cosseratStiffness ℓ) * G)) * sphericalBesselJ ℓ α =
      (2 * (ℓ : ℝ) + 3) * (sphericalBesselJ (ℓ + 1) α / α) := by
  have hP : 0 < ((4 / 3 : ℝ) - cosseratStiffness ℓ) * G :=
    mul_pos (by linarith [cs_lt ℓ]) hG
  have hd1 := eig_mul hK hG ℓ
  have hrel : (K + (4 / 3 : ℝ) * G) * sphereComplianceEig K G ℓ - 1 =
      ((4 / 3 : ℝ) - cosseratStiffness ℓ) * G * sphereComplianceEig K G ℓ := by
    linear_combination hd1
  have h := char_alg (n := 2 * (ℓ : ℝ) + 3) (J := sphericalBesselJ ℓ α)
    (y := sphericalBesselJ (ℓ + 1) α / α) hP (eig_pos hK hG ℓ) hrel
  intro M d_ℓ
  rw [sphericalBesselJ_moment_int ℓ hα]
  exact h

private lemma quot_iff {n J J' α L : ℝ} (hα : 0 < α) (hJ : 0 < J) :
    L * J = n * (J' / α) ↔ n * J' / (α * J) = L := by
  rw [div_eq_iff (mul_pos hα hJ).ne', ← mul_div_assoc, eq_div_iff hα.ne']
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

private lemma exists_root {F : ℝ → ℝ} {z L : ℝ} (hz : 0 < z)
    (hc : ContinuousOn F (Set.Ioo 0 z))
    (h0 : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (htop : Tendsto F (nhdsWithin z (Set.Iio z)) atTop) (hL : 1 < L) :
    ∃ α ∈ Set.Ioo 0 z, F α = L := by
  have e1 : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), F a < L := h0 (Iio_mem_nhds hL)
  have e2 : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ∈ Set.Ioo 0 z := Ioo_mem_nhdsGT hz
  have e3 : ∀ᶠ b in nhdsWithin z (Set.Iio z), L < F b := htop.eventually_gt_atTop L
  have e4 : ∀ᶠ b in nhdsWithin z (Set.Iio z), b ∈ Set.Ioo 0 z := Ioo_mem_nhdsLT hz
  obtain ⟨a, ha1, ha2⟩ := (e1.and e2).exists
  obtain ⟨b, hb1, hb2⟩ := (e3.and e4).exists
  obtain ⟨α, hα, h⟩ :=
    isPreconnected_Ioo.intermediate_value ha2 hb2 hc ⟨ha1.le, hb1.le⟩
  exact ⟨α, hα, h⟩

private lemma one_lt_of_mono {F : ℝ → ℝ} {z : ℝ}
    (hmono : StrictMonoOn F (Set.Ioo 0 z))
    (h0 : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    {a : ℝ} (ha : a ∈ Set.Ioo 0 z) : 1 < F a := by
  have hh : a / 2 ∈ Set.Ioo 0 z := ⟨half_pos ha.1, (half_lt_self ha.1).trans ha.2⟩
  have h1 : 1 ≤ F (a / 2) := by
    refine le_of_tendsto h0 ?_
    have e : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 (a / 2) :=
      Ioo_mem_nhdsGT hh.1
    filter_upwards [e] with t ht
    exact (hmono ⟨ht.1, ht.2.trans hh.2⟩ hh ht.2).le
  exact h1.trans_lt (hmono hh ha (half_lt_self ha.1))

private lemma tendsto_root {F g : ℝ → ℝ} {z α₀ : ℝ} {l : Filter ℝ}
    (hmono : StrictMonoOn F (Set.Ioo 0 z)) (hα₀ : α₀ ∈ Set.Ioo 0 z)
    (hg : ∀ᶠ r in l, g r ∈ Set.Ioo 0 z)
    (hF : Tendsto (fun r => F (g r)) l (nhds (F α₀))) :
    Tendsto g l (nhds α₀) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hlt : max a (α₀ / 2) < α₀ := max_lt ha (half_lt_self hα₀.1)
    have hmem : max a (α₀ / 2) ∈ Set.Ioo 0 z :=
      ⟨lt_of_lt_of_le (half_pos hα₀.1) (le_max_right _ _), hlt.trans hα₀.2⟩
    have hFlt : F (max a (α₀ / 2)) < F α₀ := hmono hmem hα₀ hlt
    have e : ∀ᶠ r in l, F (max a (α₀ / 2)) < F (g r) := hF (Ioi_mem_nhds hFlt)
    filter_upwards [e, hg] with r h1 h3
    refine lt_of_le_of_lt (le_max_left a (α₀ / 2)) ?_
    by_contra hcon
    exact absurd (hmono.monotoneOn h3 hmem (not_lt.1 hcon)) (not_le.2 h1)
  · intro b hb
    have hz2 : α₀ < (α₀ + z) / 2 := by linarith [hα₀.2]
    have hlt : α₀ < min b ((α₀ + z) / 2) := lt_min hb hz2
    have hmem : min b ((α₀ + z) / 2) ∈ Set.Ioo 0 z :=
      ⟨hα₀.1.trans hlt, lt_of_le_of_lt (min_le_right _ _) (by linarith [hα₀.2])⟩
    have hFlt : F α₀ < F (min b ((α₀ + z) / 2)) := hmono hα₀ hmem hlt
    have e : ∀ᶠ r in l, F (g r) < F (min b ((α₀ + z) / 2)) := hF (Iio_mem_nhds hFlt)
    filter_upwards [e, hg] with r h1 h3
    refine lt_of_lt_of_le ?_ (min_le_left b ((α₀ + z) / 2))
    by_contra hcon
    exact absurd (hmono.monotoneOn hmem h3 (not_lt.1 hcon)) (not_le.2 h1)

private lemma tendsto_root_zero {F g : ℝ → ℝ} {z : ℝ} {l : Filter ℝ} (hz : 0 < z)
    (hmono : StrictMonoOn F (Set.Ioo 0 z))
    (h0 : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
    (hg : ∀ᶠ r in l, g r ∈ Set.Ioo 0 z)
    (hF : Tendsto (fun r => F (g r)) l (nhds 1)) :
    Tendsto g l (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hg] with r h3
      exact ha.trans h3.1
    · intro b hb
      have hmem : min b (z / 2) ∈ Set.Ioo 0 z :=
        ⟨lt_min hb (half_pos hz), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hz)⟩
      have hFlt : 1 < F (min b (z / 2)) := one_lt_of_mono hmono h0 hmem
      have e : ∀ᶠ r in l, F (g r) < F (min b (z / 2)) := hF (Iio_mem_nhds hFlt)
      filter_upwards [e, hg] with r h1 h3
      refine lt_of_lt_of_le ?_ (min_le_left b (z / 2))
      by_contra hcon
      exact absurd (hmono.monotoneOn hmem h3 (not_lt.1 hcon)) (not_le.2 h1)
  · filter_upwards [hg] with r h3
    exact h3.1

private lemma bessel_root (B : SphericalBesselDLMF) (ℓ : ℕ) {L : ℝ} (hL : 1 < L) :
    ∃ α : ℝ, 0 < α ∧ α < B.firstZero ℓ ∧
      (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) α / (α * B.j ℓ α) = L := by
  have hc : ContinuousOn
      (fun α : ℝ => (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) α / (α * B.j ℓ α))
      (Set.Ioo 0 (B.firstZero ℓ)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_const.mul (B.hj_cont (ℓ + 1))).continuousOn
    · exact (continuous_id.mul (B.hj_cont ℓ)).continuousOn
    · intro α hα
      exact (mul_pos hα.1 (B.hj_pos_below ℓ α hα.1 hα.2)).ne'
  obtain ⟨α, hα, h⟩ := exists_root (B.hfirstZero_pos ℓ) hc (B.hF_tendsto_zero ℓ)
    (B.hF_tendsto_top ℓ) hL
  exact ⟨α, hα.1, hα.2, h⟩

private lemma scale_alg {r x : ℝ} (hr : r ≠ 0) :
    3 / 4 * (r + 4 / 3) * ((3 / 4 * r) / x)⁻¹ = (r + 4 / 3) / r * x := by
  have h34 : (3 / 4 * r : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hr
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℝ, r⁻¹ = s ∧ s * r = 1 :=
    ⟨r⁻¹, rfl, inv_mul_cancel₀ hr⟩
  have h1 : x / (3 / 4 * r) = 4 / 3 * x * s := by
    rw [div_eq_iff h34]
    linear_combination (-x) * hsr
  rw [inv_div, h1, div_eq_mul_inv (r + 4 / 3) r, hs]
  ring

private lemma small_limit (B : SphericalBesselDLMF) (ℓ : ℕ) (hc : cosseratStiffness ℓ = 0)
    (g : ℝ → ℝ)
    (hg : ∀ r : ℝ, 0 < r → 0 < g r ∧ g r < B.firstZero ℓ ∧
      (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) (g r) / (g r * B.j ℓ (g r)) =
        (r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) :
    Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (g r) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5))) := by
  have hpos : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
  have hFr : ∀ r : ℝ, 0 < r →
      (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) (g r) / (g r * B.j ℓ (g r)) = 1 + 3 / 4 * r := by
    intro r hr
    rw [(hg r hr).2.2, hc, sub_zero, div_eq_iff (by norm_num)]
    ring
  have hlim1 : Tendsto (fun r : ℝ => 1 + 3 / 4 * r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun r : ℝ => 1 + 3 / 4 * r) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h : Tendsto (fun r : ℝ => 1 + 3 / 4 * r) (nhds 0) (nhds (1 + 3 / 4 * 0 : ℝ)) :=
      hcont.tendsto 0
    rw [show (1 + 3 / 4 * 0 : ℝ) = 1 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlimF : Tendsto
      (fun r : ℝ => (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) (g r) / (g r * B.j ℓ (g r)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine hlim1.congr' ?_
    filter_upwards [hpos] with r hr
    exact (hFr r hr).symm
  have hmem : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), g r ∈ Set.Ioo 0 (B.firstZero ℓ) := by
    filter_upwards [hpos] with r hr
    exact ⟨(hg r hr).1, (hg r hr).2.1⟩
  have hg0 : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_root_zero (B.hfirstZero_pos ℓ) (B.hF_strictMono ℓ) (B.hF_tendsto_zero ℓ) hmem hlimF
  have hasym := (B.hF_asymptotic ℓ).comp hg0
  have h1 : Tendsto (fun r : ℝ => (3 / 4 * r) / (g r) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5)))) := by
    refine hasym.congr' ?_
    filter_upwards [hpos] with r hr
    show ((2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) (g r) / (g r * B.j ℓ (g r)) - 1) / (g r) ^ 2 =
      (3 / 4 * r) / (g r) ^ 2
    rw [hFr r hr, add_sub_cancel_left]
  have hq : (1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5))) ≠ 0 := by positivity
  have h2 := h1.inv₀ hq
  have h3 : Tendsto (fun r : ℝ => 3 / 4 * (r + 4 / 3)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun r : ℝ => 3 / 4 * (r + 4 / 3)) :=
      continuous_const.mul (continuous_id.add continuous_const)
    have h : Tendsto (fun r : ℝ => 3 / 4 * (r + 4 / 3)) (nhds 0)
        (nhds (3 / 4 * (0 + 4 / 3) : ℝ)) := hcont.tendsto 0
    rw [show (3 / 4 * (0 + 4 / 3) : ℝ) = 1 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 := h3.mul h2
  have hval : 1 * (1 / ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5)))⁻¹ =
      (2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 5) := by
    rw [one_mul, one_div, inv_inv]
  rw [hval] at h4
  refine h4.congr' ?_
  filter_upwards [hpos] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  show 3 / 4 * (r + 4 / 3) * ((3 / 4 * r) / (g r) ^ 2)⁻¹ = (r + 4 / 3) / r * (g r) ^ 2
  exact scale_alg hr0

private theorem theorem_1_part3_asymptotes_of_bessel (B : SphericalBesselDLMF) :
    ∃ α₁ : ℕ → ℝ → ℝ,
      (∀ (ℓ : ℕ) (r : ℝ), 0 < r →
        0 < α₁ ℓ r ∧ α₁ ℓ r < B.firstZero ℓ ∧
        ((r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) * B.j ℓ (α₁ ℓ r) =
          (2 * (ℓ : ℝ) + 3) * (B.j (ℓ + 1) (α₁ ℓ r) / α₁ ℓ r) ∧
        ∀ α : ℝ, 0 < α → α < B.firstZero ℓ →
          ((r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) * B.j ℓ α =
            (2 * (ℓ : ℝ) + 3) * (B.j (ℓ + 1) α / α) →
          α = α₁ ℓ r) ∧
      Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (α₁ 0 r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 15) ∧
      Tendsto (fun r : ℝ => ((r + 4 / 3 : ℝ) / r) * (α₁ 1 r) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 35) ∧
      (∀ ℓ : ℕ, 2 ≤ ℓ →
        ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < B.firstZero ℓ ∧
          (4 / (4 - 3 * cosseratStiffness ℓ)) * B.j ℓ α₀ =
            (2 * (ℓ : ℝ) + 3) * (B.j (ℓ + 1) α₀ / α₀) ∧
          Tendsto (fun r : ℝ => (r + 4 / 3 : ℝ) * (α₁ ℓ r) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 / 3 : ℝ) * α₀ ^ 2))) := by
  have hex : ∀ (ℓ : ℕ) (r : ℝ), ∃ α : ℝ, 0 < r →
      (0 < α ∧ α < B.firstZero ℓ ∧
        (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) α / (α * B.j ℓ α) =
          (r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) := by
    intro ℓ r
    by_cases hr : 0 < r
    · have hden : 0 < (4 / 3 : ℝ) - cosseratStiffness ℓ := by linarith [cs_lt ℓ]
      have hL : 1 < (r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ) := by
        rw [one_lt_div hden]
        linarith [cs_nonneg ℓ]
      obtain ⟨α, hα⟩ := bessel_root B ℓ hL
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose α₁ hα₁ using hex
  refine ⟨α₁, ?_, ?_, ?_, ?_⟩
  · intro ℓ r hr
    obtain ⟨hp, hlt, hF⟩ := hα₁ ℓ r hr
    refine ⟨hp, hlt, (quot_iff hp (B.hj_pos_below ℓ _ hp hlt)).2 hF, ?_⟩
    intro α hα hαz h
    have hFα := (quot_iff hα (B.hj_pos_below ℓ α hα hαz)).1 h
    have he : (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) α / (α * B.j ℓ α) =
        (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) (α₁ ℓ r) / (α₁ ℓ r * B.j ℓ (α₁ ℓ r)) :=
      hFα.trans hF.symm
    exact (B.hF_strictMono ℓ).injOn ⟨hα, hαz⟩ ⟨hp, hlt⟩ he
  · have h := small_limit B 0 cs_zero (α₁ 0) (hα₁ 0)
    have e : (2 * ((0 : ℕ) : ℝ) + 3) * (2 * ((0 : ℕ) : ℝ) + 5) = 15 := by norm_num
    rw [e] at h
    exact h
  · have h := small_limit B 1 cs_one (α₁ 1) (hα₁ 1)
    have e : (2 * ((1 : ℕ) : ℝ) + 3) * (2 * ((1 : ℕ) : ℝ) + 5) = 35 := by norm_num
    rw [e] at h
    exact h
  · intro ℓ hℓ
    have hcpos := cs_pos ℓ hℓ
    have hclt := cs_lt ℓ
    have hden : 0 < (4 / 3 : ℝ) - cosseratStiffness ℓ := by linarith
    have hden' : 0 < 4 - 3 * cosseratStiffness ℓ := by linarith
    have hL : 1 < 4 / (4 - 3 * cosseratStiffness ℓ) := by
      rw [one_lt_div hden']
      linarith
    obtain ⟨α₀, h0, hz, hF0⟩ := bessel_root B ℓ hL
    refine ⟨α₀, h0, hz, (quot_iff h0 (B.hj_pos_below ℓ α₀ h0 hz)).2 hF0, ?_⟩
    have hpos : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
    have hmem : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        α₁ ℓ r ∈ Set.Ioo 0 (B.firstZero ℓ) := by
      filter_upwards [hpos] with r hr
      exact ⟨(hα₁ ℓ r hr).1, (hα₁ ℓ r hr).2.1⟩
    have hΛ : Tendsto (fun r : ℝ => (r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 / (4 - 3 * cosseratStiffness ℓ))) := by
      have hcont : Continuous
          (fun r : ℝ => (r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ)) :=
        (continuous_id.add continuous_const).div_const _
      have h : Tendsto (fun r : ℝ => (r + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ))
          (nhds 0) (nhds ((0 + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ))) :=
        hcont.tendsto 0
      have e : (0 + 4 / 3 : ℝ) / ((4 / 3 : ℝ) - cosseratStiffness ℓ) =
          4 / (4 - 3 * cosseratStiffness ℓ) := by
        rw [div_eq_div_iff hden.ne' hden'.ne']
        ring
      rw [e] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hlimF : Tendsto
        (fun r : ℝ => (2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) (α₁ ℓ r) / (α₁ ℓ r * B.j ℓ (α₁ ℓ r)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((2 * (ℓ : ℝ) + 3) * B.j (ℓ + 1) α₀ / (α₀ * B.j ℓ α₀))) := by
      rw [hF0]
      refine hΛ.congr' ?_
      filter_upwards [hpos] with r hr
      exact (hα₁ ℓ r hr).2.2.symm
    have ht : Tendsto (α₁ ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds α₀) :=
      tendsto_root (B.hF_strictMono ℓ) ⟨h0, hz⟩ hmem hlimF
    have hr1 : Tendsto (fun r : ℝ => r + 4 / 3) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (4 / 3 : ℝ)) := by
      have hcont : Continuous (fun r : ℝ => r + 4 / 3) := continuous_id.add continuous_const
      have h : Tendsto (fun r : ℝ => r + 4 / 3) (nhds 0) (nhds (0 + 4 / 3 : ℝ)) :=
        hcont.tendsto 0
      rw [zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact hr1.mul (ht.pow 2)

/-- Theorem 1(3d) (Exact smallest positive root and `K/G → 0⁺` critical asymptotes, Step 1.7):
with ZERO external Bessel hypotheses (using the from-scratch `sphericalBesselJ` and
`sphericalBesselFirstZero`), for every `ℓ : ℕ` and every ratio `r = K/G > 0`:
1. There exists a unique smallest positive root `α₁(ℓ, r) ∈ (0, z_{ℓ,1})` of the characteristic equation
   `(r + 4/3) / (4/3 - c_D(B₁, ℓ)) * j_ℓ(α) = (2ℓ + 3) j_{ℓ+1}(α) / α`.
2. For `ℓ = 0`: `lim_{r → 0⁺} ((r + 4/3) / r) * α₁(0, r)² = 15` (i.e. `γ_{0,1} R² / (κ_D K) → 15`).
3. For `ℓ = 1`: `lim_{r → 0⁺} ((r + 4/3) / r) * α₁(1, r)² = 35` (i.e. `γ_{1,1} R² / (κ_D K) → 35`).
4. For every `ℓ ≥ 2`: there exists a unique `α₀ ∈ (0, z_{ℓ,1})` solving the `r = 0` characteristic
   equation `(4 / (4 - 3 c_D(B₁, ℓ))) * j_ℓ(α₀) = (2ℓ + 3) j_{ℓ+1}(α₀) / α₀`, and
   `lim_{r → 0⁺} (r + 4/3) * α₁(ℓ, r)² = (4 / 3) * α₀² ∈ (0, ∞)`
   (i.e. `γ_{ℓ,1} R² / (κ_D G) → (4/3) α_{ℓ,1}(0)² ∈ (0, ∞)`). -/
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
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 / 3 : ℝ) * α₀ ^ 2))) :=
  theorem_1_part3_asymptotes_of_bessel concreteSphericalBessel

end PolymerGelSwelling

end
