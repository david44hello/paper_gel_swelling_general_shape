-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolymerGelSwelling.Defs
public import PolymerGelSwelling.IntegrabilityAndProjection
public import PolymerGelSwelling.Strengthening
public import PolymerGelSwelling.Proofs.AlgebraAMGM
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace PolymerGelSwelling

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators

set_option maxHeartbeats 1600000

private lemma flipInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    inner ℝ x y = inner ℝ y x := by
  rw [real_inner_comm]

private lemma normSumSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    flipInner y x]
  ring

private lemma normDiffSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    flipInner y x]
  ring

private lemma normSmulSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : ℝ) (x : H) :
    ‖a • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma orthogonalSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [normSumSq, h]
  ring

private lemma eqByInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H}
    (h : ∀ w : H, inner ℝ w x = inner ℝ w y) : x = y := by
  have hz : ‖x - y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, h, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

private lemma symmetricOfSA {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : H →L[ℝ] H)
    (hs : IsSelfAdjoint S) (x y : H) :
    inner ℝ x (S y) = inner ℝ y (S x) := by
  change ContinuousLinearMap.adjoint S = S at hs
  calc
    inner ℝ x (S y) =
        inner ℝ (ContinuousLinearMap.adjoint S x) y :=
      (ContinuousLinearMap.adjoint_inner_left S y x).symm
    _ = inner ℝ y (S x) := by rw [hs, flipInner]

private lemma quadraticGap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : ℝ) (p d : H) :
    a * (2 * inner ℝ p d - a * ‖d‖ ^ 2) =
      ‖p‖ ^ 2 - ‖p - a • d‖ ^ 2 := by
  rw [normDiffSq, inner_smul_right, normSmulSq]
  ring

private lemma quadraticUpper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a : ℝ} (ha : 0 < a) (p d : H) :
    2 * inner ℝ p d - a * ‖d‖ ^ 2 ≤ a⁻¹ * ‖p‖ ^ 2 := by
  rw [inv_mul_eq_div, le_div_iff₀ ha]
  linarith only [quadraticGap a p d, sq_nonneg ‖p - a • d‖]

private lemma complianceSupLe {Ω : Set E3} {K G : ℝ}
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω)
    {b : ℝ}
    (h : ∀ ed ∈ E, 2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed ≤ b) :
    complianceQ Ω K G E p ≤ b := by
  unfold complianceQ
  apply csSup_le
  · exact ⟨_, 0, E.zero_mem, rfl⟩
  · rintro r ⟨ed, hed, rfl⟩
    exact h ed hed

private lemma complianceUpperBy {Ω : Set E3} {K G a : ℝ}
    (ha : 0 < a) (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (he : ∀ ed ∈ E, a * ‖ed.2‖ ^ 2 ≤ elasticEnergy Ω K G ed)
    (p : L2Dom Ω) :
    complianceQ Ω K G E p ≤ a⁻¹ * ‖p‖ ^ 2 := by
  apply complianceSupLe
  intro ed hed
  exact le_trans (sub_le_sub_left (he ed hed) _) (quadraticUpper ha p ed.2)

private lemma basicPointUpper {Ω : Set E3} {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G) (p : L2Dom Ω)
    (ed : L2Mat Ω × L2Dom Ω) :
    2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed ≤ K⁻¹ * ‖p‖ ^ 2 := by
  unfold elasticEnergy
  have h : 0 ≤ 2 * G * ‖ed.1‖ ^ 2 := by positivity
  linarith only [h, quadraticUpper hK p ed.2]

private lemma complianceTrial {Ω : Set E3} {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω)
    (ed : L2Mat Ω × L2Dom Ω) (hed : ed ∈ E) :
    2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed ≤ complianceQ Ω K G E p := by
  unfold complianceQ
  apply le_csSup
  · refine ⟨K⁻¹ * ‖p‖ ^ 2, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact basicPointUpper hK hG p x
  · exact ⟨ed, hed, rfl⟩

private lemma complianceBounds {Ω : Set E3} {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω) :
    0 ≤ complianceQ Ω K G E p ∧
      complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2 := by
  constructor
  · have h := complianceTrial hK hG E p 0 E.zero_mem
    simpa [elasticEnergy] using h
  · exact complianceSupLe E p (fun ed _ => basicPointUpper hK hG p ed)

private def energyPair {Ω : Set E3} (K G : ℝ)
    (x y : L2Mat Ω × L2Dom Ω) : ℝ :=
  2 * G * inner ℝ x.1 y.1 + K * inner ℝ x.2 y.2

private lemma energyPair_comm {Ω : Set E3} (K G : ℝ)
    (x y : L2Mat Ω × L2Dom Ω) :
    energyPair K G x y = energyPair K G y x := by
  unfold energyPair
  rw [flipInner x.1 y.1, flipInner x.2 y.2]

private lemma energyPair_self {Ω : Set E3} (K G : ℝ)
    (x : L2Mat Ω × L2Dom Ω) :
    energyPair K G x x = elasticEnergy Ω K G x := by
  unfold energyPair elasticEnergy
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma energyExpand {Ω : Set E3} (K G : ℝ)
    (x y : L2Mat Ω × L2Dom Ω) (t : ℝ) :
    elasticEnergy Ω K G (x + t • y) =
      elasticEnergy Ω K G x + 2 * t * energyPair K G x y +
        t ^ 2 * elasticEnergy Ω K G y := by
  change 2 * G * ‖x.1 + t • y.1‖ ^ 2 + K * ‖x.2 + t • y.2‖ ^ 2 = _
  unfold energyPair elasticEnergy
  rw [normSumSq, normSumSq, inner_smul_right, inner_smul_right,
    normSmulSq, normSmulSq]
  ring

private lemma energyMidpoint {Ω : Set E3} (K G : ℝ)
    (p : L2Dom Ω) (x y : L2Mat Ω × L2Dom Ω) :
    elasticEnergy Ω K G (x - y) =
      4 * (2 * inner ℝ p (((1 / 2 : ℝ) • (x + y)).2) -
        elasticEnergy Ω K G ((1 / 2 : ℝ) • (x + y))) -
      2 * (2 * inner ℝ p x.2 - elasticEnergy Ω K G x) -
      2 * (2 * inner ℝ p y.2 - elasticEnergy Ω K G y) := by
  change 2 * G * ‖x.1 - y.1‖ ^ 2 + K * ‖x.2 - y.2‖ ^ 2 =
    4 * (2 * inner ℝ p ((1 / 2 : ℝ) • (x.2 + y.2)) -
      (2 * G * ‖(1 / 2 : ℝ) • (x.1 + y.1)‖ ^ 2 +
        K * ‖(1 / 2 : ℝ) • (x.2 + y.2)‖ ^ 2)) -
    2 * (2 * inner ℝ p x.2 - elasticEnergy Ω K G x) -
    2 * (2 * inner ℝ p y.2 - elasticEnergy Ω K G y)
  unfold elasticEnergy
  rw [normDiffSq, normDiffSq, inner_smul_right, inner_add_right,
    normSmulSq, normSmulSq, normSumSq, normSumSq]
  ring

private lemma complianceAttained {Ω : Set E3} {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω) :
    ∃ z ∈ E.topologicalClosure,
      2 * inner ℝ p z.2 - elasticEnergy Ω K G z = complianceQ Ω K G E p := by
  let F : L2Mat Ω × L2Dom Ω → ℝ :=
    fun z => 2 * inner ℝ p z.2 - elasticEnergy Ω K G z
  let Q := complianceQ Ω K G E p
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnear : ∀ n : ℕ, ∃ z ∈ E, Q - δ n < F z := by
    intro n
    by_contra! hn
    have hle : Q ≤ Q - δ n := by
      apply complianceSupLe E p
      exact hn
    have hd : 0 < δ n := by unfold δ; positivity
    linarith
  choose z hz hz' using hnear
  have hu (x : L2Mat Ω × L2Dom Ω) (hx : x ∈ E) : F x ≤ Q :=
    complianceTrial hK hG E p x hx
  have hdiff (m n : ℕ) :
      elasticEnergy Ω K G (z m - z n) ≤ 2 * δ m + 2 * δ n := by
    have hm := hu ((1 / 2 : ℝ) • (z m + z n))
      (E.smul_mem _ (E.add_mem (hz m) (hz n)))
    have hi := energyMidpoint K G p (z m) (z n)
    change elasticEnergy Ω K G (z m - z n) =
      4 * F ((1 / 2 : ℝ) • (z m + z n)) - 2 * F (z m) - 2 * F (z n) at hi
    linarith only [hi, hm, hz' m, hz' n]
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp : 0 < min (2 * G) K * ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (Iio_mem_nhds hp))
    refine ⟨N, ?_⟩
    intro m hm n hn
    have h1 : δ m < min (2 * G) K * ε ^ 2 / 4 := hN m hm
    have h2 : δ n < min (2 * G) K * ε ^ 2 / 4 := hN n hn
    have he : elasticEnergy Ω K G (z m - z n) < min (2 * G) K * ε ^ 2 := by
      linarith only [hdiff m n, h1, h2]
    change 2 * G * ‖(z m).1 - (z n).1‖ ^ 2 +
      K * ‖(z m).2 - (z n).2‖ ^ 2 < min (2 * G) K * ε ^ 2 at he
    rw [dist_eq_norm]
    change max ‖(z m).1 - (z n).1‖ ‖(z m).2 - (z n).2‖ < ε
    apply max_lt
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_left (2 * G) K) (sq_nonneg ε)
      have hn2 : 0 ≤ K * ‖(z m).2 - (z n).2‖ ^ 2 := by positivity
      have hs : ‖(z m).1 - (z n).1‖ ^ 2 < ε ^ 2 := by
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * G by positivity)
        linarith only [he, hmin, hn2]
      nlinarith only [hs, hε, norm_nonneg ((z m).1 - (z n).1)]
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_right (2 * G) K) (sq_nonneg ε)
      have hn1 : 0 ≤ 2 * G * ‖(z m).1 - (z n).1‖ ^ 2 := by positivity
      have hs : ‖(z m).2 - (z n).2‖ ^ 2 < ε ^ 2 := by
        apply lt_of_mul_lt_mul_left _ hK.le
        linarith only [he, hmin, hn1]
      nlinarith only [hs, hε, norm_nonneg ((z m).2 - (z n).2)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : x ∈ closure (E : Set (L2Mat Ω × L2Dom Ω)) :=
    isClosed_closure.mem_of_tendsto hx
      (Eventually.of_forall fun n => subset_closure (hz n))
  refine ⟨x, hmem, ?_⟩
  have hF : Continuous F := by
    unfold F elasticEnergy
    fun_prop
  have hlim : Tendsto (fun n => F (z n)) atTop (𝓝 (F x)) :=
    (hF.tendsto x).comp hx
  have hlower : Tendsto (fun n => Q - δ n) atTop (𝓝 Q) := by
    simpa using (tendsto_const_nhds (x := Q)).sub hδ
  change F x = Q
  apply le_antisymm
  · exact le_of_tendsto hlim (Eventually.of_forall fun n => hu (z n) (hz n))
  · exact le_of_tendsto_of_tendsto hlower hlim
      (Eventually.of_forall fun n => (hz' n).le)

private lemma linearTermZero {a b : ℝ}
    (h : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * b) : a = 0 := by
  by_contra ha
  have hp := sq_pos_of_ne_zero ha
  by_cases hb : 0 < b
  · have ht := h (a / b)
    field_simp at ht
    nlinarith
  · have ht := h a
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (le_of_not_gt hb)
    nlinarith only [ht, hn, hp]

private lemma complianceRepresenter {Ω : Set E3} {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) (p : L2Dom Ω) :
    ∃ z ∈ E.topologicalClosure,
      inner ℝ p z.2 = complianceQ Ω K G E p ∧
      ∀ y ∈ E.topologicalClosure, energyPair K G z y = inner ℝ p y.2 := by
  obtain ⟨z, hz, hzq⟩ := complianceAttained hK hG E p
  let F : L2Mat Ω × L2Dom Ω → ℝ :=
    fun y => 2 * inner ℝ p y.2 - elasticEnergy Ω K G y
  have hF : Continuous F := by
    unfold F elasticEnergy
    fun_prop
  have hu : closure (E : Set (L2Mat Ω × L2Dom Ω)) ⊆
      {y | F y ≤ complianceQ Ω K G E p} := by
    apply closure_minimal
    · intro y hy
      exact complianceTrial hK hG E p y hy
    · exact isClosed_le hF continuous_const
  have hv (y : L2Mat Ω × L2Dom Ω) (hy : y ∈ E.topologicalClosure) :
      energyPair K G z y = inner ℝ p y.2 := by
    have hl : inner ℝ p y.2 - energyPair K G z y = 0 := by
      apply linearTermZero (b := elasticEnergy Ω K G y)
      intro t
      have ht := hu (show z + t • y ∈ E.topologicalClosure from
        E.topologicalClosure.add_mem hz (E.topologicalClosure.smul_mem t hy))
      change 2 * inner ℝ p (z.2 + t • y.2) -
        elasticEnergy Ω K G (z + t • y) ≤ complianceQ Ω K G E p at ht
      rw [inner_add_right, inner_smul_right, energyExpand] at ht
      linarith only [ht, hzq]
    exact (sub_eq_zero.mp hl).symm
  refine ⟨z, hz, ?_, hv⟩
  have he := hv z hz
  rw [energyPair_self] at he
  linarith only [he, hzq]

theorem compliance_riesz_operator
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) :
    (∀ p : L2Dom Ω, 0 ≤ complianceQ Ω K G E p ∧ complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2) ∧
    ∃ S : L2Dom Ω →L[ℝ] L2Dom Ω,
      IsSelfAdjoint S ∧
      (∀ p : L2Dom Ω, inner ℝ p (S p) = complianceQ Ω K G E p) ∧
      (∀ (p : L2Dom Ω) (e : L2Mat Ω) (d : L2Dom Ω),
        (e, d) ∈ E →
        (∀ ed ∈ E, 2 * G * inner ℝ e ed.1 + K * inner ℝ d ed.2 = inner ℝ p ed.2) →
        S p = d) := by
  refine ⟨complianceBounds hK hG E, ?_⟩
  choose z hz hq hv using complianceRepresenter hK hG E
  have hsym (p q : L2Dom Ω) : inner ℝ p (z q).2 = inner ℝ q (z p).2 := by
    rw [← hv p (z q) (hz q), ← hv q (z p) (hz p), energyPair_comm]
  let L : L2Dom Ω →ₗ[ℝ] L2Dom Ω :=
    { toFun := fun p => (z p).2
      map_add' := by
        intro p q
        apply eqByInner
        intro w
        rw [hsym, inner_add_left, inner_add_right, hsym w p, hsym w q]
      map_smul' := by
        intro a p
        change (z (a • p)).2 = a • (z p).2
        apply eqByInner
        intro w
        rw [hsym, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
          hsym w p] }
  have hbound (p : L2Dom Ω) : ‖L p‖ ≤ K⁻¹ * ‖p‖ := by
    change ‖(z p).2‖ ≤ K⁻¹ * ‖p‖
    have he := hv p (z p) (hz p)
    rw [energyPair_self] at he
    unfold elasticEnergy at he
    have hn : 0 ≤ 2 * G * ‖(z p).1‖ ^ 2 := by positivity
    have hcs : inner ℝ p (z p).2 ≤ ‖p‖ * ‖(z p).2‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    by_cases hd : (z p).2 = 0
    · rw [hd, norm_zero]
      positivity
    · have hdpos := norm_pos_iff.mpr hd
      rw [inv_mul_eq_div, le_div_iff₀ hK]
      apply le_of_mul_le_mul_right _ hdpos
      linarith only [he, hn, hcs]
  let S : L2Dom Ω →L[ℝ] L2Dom Ω := L.mkContinuous K⁻¹ hbound
  have hS (p : L2Dom Ω) : S p = (z p).2 := rfl
  refine ⟨S, ?_, ?_, ?_⟩
  · change ContinuousLinearMap.adjoint S = S
    apply ContinuousLinearMap.ext
    intro p
    apply eqByInner
    intro q
    rw [flipInner q, ContinuousLinearMap.adjoint_inner_left, hS, hS, hsym]
  · intro p
    rw [hS]
    exact hq p
  · intro p e d hed hvar
    have hclosed :
        closure (E : Set (L2Mat Ω × L2Dom Ω)) ⊆
          {y | energyPair K G (e, d) y = inner ℝ p y.2} := by
      apply closure_minimal
      · intro y hy
        exact hvar y hy
      · apply isClosed_eq
        · unfold energyPair
          fun_prop
        · fun_prop
    have he : (e, d) ∈ E.topologicalClosure :=
      subset_closure (show (e, d) ∈ (E : Set _) from hed)
    rw [hS]
    apply eqByInner
    intro q
    have hd := hv q (e, d) he
    have hp : energyPair K G (e, d) (z q) = inner ℝ p (z q).2 :=
      hclosed (hz q)
    rw [hsym q p, ← hp, energyPair_comm]
    exact hd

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
      M⁻¹ * ‖p_perp‖ ^ 2 + complianceQ Ω K G E p_harm := by
  intro M
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨e, he, hid⟩ := hH02_plancherel p_perp hperp
  have hs : S p_perp = M⁻¹ • p_perp := by
    apply hS_riesz p_perp (M⁻¹ • e)
    · exact E.smul_mem M⁻¹ he
    · intro ed hed
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, hid ed hed]
      calc
        _ = (M⁻¹ * M) * inner ℝ p_perp ed.2 := by unfold M; ring
        _ = inner ℝ p_perp ed.2 := by rw [inv_mul_cancel₀ hM.ne', one_mul]
  have ho : inner ℝ p_harm p_perp = 0 := hperp p_harm hharm
  have hc : inner ℝ p_harm (S p_perp) = 0 := by
    rw [hs, inner_smul_right, ho, mul_zero]
  have hc' : inner ℝ p_perp (S p_harm) = 0 := by
    rw [symmetricOfSA S hS_sa, hc]
  refine ⟨hs, ?_⟩
  rw [← hS_Q, ← hS_Q, map_add, inner_add_left, inner_add_right,
    inner_add_right, hc, hc', hs, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma splitValue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {x y : H} (ho : inner ℝ x y = 0) :
    (K + (4 / 3 : ℝ) * G)⁻¹ * ‖x + y‖ ^ 2 +
        (4 * G / (3 * K * (K + (4 / 3 : ℝ) * G))) * ‖x‖ ^ 2 =
      K⁻¹ * ‖x‖ ^ 2 + (K + (4 / 3 : ℝ) * G)⁻¹ * ‖y‖ ^ 2 := by
  have hM : 0 < K + (4 / 3 : ℝ) * G := by positivity
  rw [orthogonalSq ho]
  field_simp <;> ring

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
    complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2 := by
  intro M p
  have hM : 0 < M := by unfold M; positivity
  have ho : inner ℝ p₁ p_tilde = 0 := hpt p₁ hp₁
  obtain ⟨e, he, hen⟩ := hNewtonian p_tilde hpt
  let d := K⁻¹ • p₁ + M⁻¹ • p_tilde
  have htrial : (M⁻¹ • e, d) ∈ E := by
    have h := E.add_mem (E.smul_mem K⁻¹ (hCK_mem p₁ hp₁))
      (E.smul_mem M⁻¹ he)
    change (K⁻¹ • (0 : L2Mat Ω) + M⁻¹ • e,
      K⁻¹ • p₁ + M⁻¹ • p_tilde) ∈ E at h
    rw [smul_zero, zero_add] at h
    exact h
  have hd : ‖d‖ ^ 2 =
      (K⁻¹) ^ 2 * ‖p₁‖ ^ 2 + (M⁻¹) ^ 2 * ‖p_tilde‖ ^ 2 := by
    have hdo : inner ℝ (K⁻¹ • p₁) (M⁻¹ • p_tilde) = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right, ho]
      ring
    unfold d
    rw [orthogonalSq hdo, normSmulSq, normSmulSq]
  have hi : inner ℝ p d = K⁻¹ * ‖p₁‖ ^ 2 + M⁻¹ * ‖p_tilde‖ ^ 2 := by
    unfold p d
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      flipInner p_tilde p₁, ho, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have heup : elasticEnergy Ω K G (M⁻¹ • e, d) ≤
      K⁻¹ * ‖p₁‖ ^ 2 + M⁻¹ * ‖p_tilde‖ ^ 2 := by
    change 2 * G * ‖M⁻¹ • e‖ ^ 2 + K * ‖d‖ ^ 2 ≤ _
    rw [normSmulSq, hd]
    calc
      _ ≤ 2 * G * ((M⁻¹) ^ 2 * ((2 / 3 : ℝ) * ‖p_tilde‖ ^ 2)) +
          K * ((K⁻¹) ^ 2 * ‖p₁‖ ^ 2 + (M⁻¹) ^ 2 * ‖p_tilde‖ ^ 2) := by
            gcongr
      _ = K⁻¹ * ‖p₁‖ ^ 2 + M⁻¹ * ‖p_tilde‖ ^ 2 := by
        have hk : K * (K⁻¹) ^ 2 = K⁻¹ := by field_simp
        have hm : M * (M⁻¹) ^ 2 = M⁻¹ := by field_simp
        calc
          _ = K * (K⁻¹) ^ 2 * ‖p₁‖ ^ 2 +
              M * (M⁻¹) ^ 2 * ‖p_tilde‖ ^ 2 := by unfold M; ring
          _ = _ := by rw [hk, hm]
  refine ⟨?_, (complianceBounds hK hG E p).2⟩
  have hs : M⁻¹ * ‖p‖ ^ 2 + (4 * G / (3 * K * M)) * ‖p₁‖ ^ 2 =
      K⁻¹ * ‖p₁‖ ^ 2 + M⁻¹ * ‖p_tilde‖ ^ 2 := splitValue hK hG ho
  rw [hs]
  apply le_trans _ (complianceTrial hK hG E p (M⁻¹ • e, d) htrial)
  change _ ≤ 2 * inner ℝ p d - elasticEnergy Ω K G (M⁻¹ • e, d)
  rw [hi]
  linarith only [heup]

private def HasSandwich (Ω : Set E3) (K G : ℝ)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω)) : Prop :=
  ∀ p : L2Dom Ω,
    ∃ (x y : L2Dom Ω), p = x + y ∧
      x ∈ affinePressureSubspace Ω ∧ y ∈ (affinePressureSubspace Ω)ᗮ ∧
      (K + (4 / 3 : ℝ) * G)⁻¹ * ‖p‖ ^ 2 +
        (4 * G / (3 * K * (K + (4 / 3 : ℝ) * G))) * ‖x‖ ^ 2 ≤
          complianceQ Ω K G E p ∧
      complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2

private lemma sandwichPositive {Ω : Set E3} {K G : ℝ}
    (hK : 0 < K) (hG : 0 < G)
    {E : Submodule ℝ (L2Mat Ω × L2Dom Ω)}
    (hSand : HasSandwich Ω K G E) (p : L2Dom Ω) (hp : p ≠ 0) :
    0 < complianceQ Ω K G E p := by
  obtain ⟨x, y, he, hx, hy, hl, hu⟩ := hSand p
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  exact lt_of_lt_of_le (by positivity) hl

private lemma dirichletLower {Ω : Set E3}
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hdir : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (p : L2Dom Ω) (hp : p ∈ V) (hp0 : p ≠ 0) :
    dirichletLambda1 Ω V dirE * ‖p‖ ^ 2 ≤ dirE p := by
  have hn : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp0) 2
  apply (le_div_iff₀ hn).mp
  unfold dirichletLambda1
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨q, hq, hq0, rfl⟩
    exact div_nonneg (hdir q hq hq0).le (sq_nonneg _)
  · exact ⟨p, hp, hp0, rfl⟩

private lemma rateTest {Ω : Set E3} {K G κ : ℝ}
    (hκ : 0 < κ)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hdir : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (hQ : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E p)
    (p : L2Dom Ω) (hp : p ∈ V) (hp0 : p ≠ 0) :
    fundamentalRate Ω K G κ E V dirE ≤ κ * (dirE p / complianceQ Ω K G E p) := by
  unfold fundamentalRate
  apply mul_le_mul_of_nonneg_left _ hκ.le
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨q, hq, hq0, rfl⟩
    exact div_nonneg (hdir q hq hq0).le (hQ q hq hq0).le
  · exact ⟨p, hp, hp0, rfl⟩

private lemma rateLower {Ω : Set E3} {K G κ a : ℝ}
    (hκ : 0 < κ) (ha : 0 < a)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hV : ∃ p ∈ V, p ≠ 0)
    (hdir : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (hQ : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E p)
    (hlam : 0 < dirichletLambda1 Ω V dirE)
    (hub : ∀ p, complianceQ Ω K G E p ≤ a⁻¹ * ‖p‖ ^ 2) :
    κ * a * dirichletLambda1 Ω V dirE ≤ fundamentalRate Ω K G κ E V dirE := by
  unfold fundamentalRate
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  apply le_csInf
  · obtain ⟨p, hp, hp0⟩ := hV
    exact ⟨_, p, hp, hp0, rfl⟩
  · rintro r ⟨p, hp, hp0, rfl⟩
    apply (le_div_iff₀ (hQ p hp hp0)).mpr
    have hu := hub p
    rw [inv_mul_eq_div, le_div_iff₀ ha] at hu
    calc
      _ = dirichletLambda1 Ω V dirE * (complianceQ Ω K G E p * a) := by ring
      _ ≤ dirichletLambda1 Ω V dirE * ‖p‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hu hlam.le
      _ ≤ dirE p := dirichletLower V dirE hdir p hp hp0

private lemma freeRateUpper {Ω : Set E3} {K G κ : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hdir : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (hSand : HasSandwich Ω K G E)
    (oneDom : L2Dom Ω) (hone : oneDom ∈ affinePressureSubspace Ω)
    (u : L2Dom Ω) (hu : u ∈ V) (hu0 : u ≠ 0)
    (heig : dirE u = dirichletLambda1 Ω V dirE * ‖u‖ ^ 2)
    (hint : 0 < inner ℝ oneDom u)
    (hlam : 0 < dirichletLambda1 Ω V dirE) :
    let M := K + (4 / 3 : ℝ) * G
    let L := dirichletLambda1 Ω V dirE
    let γ := ‖canonicalProjP1 Ω u‖ ^ 2 / ‖u‖ ^ 2
    0 < γ ∧ γ ≤ 1 ∧
      fundamentalRate Ω K G κ E V dirE ≤
        (κ * M * L) / (1 + (4 * G / (3 * K)) * γ) ∧
      (κ * M * L) / (1 + (4 * G / (3 * K)) * γ) < κ * M * L := by
  intro M L γ
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := hlam
  obtain ⟨x, y, hxy, hx, hy, hlo, hup⟩ := hSand u
  have hx_eq : x = canonicalProjP1 Ω u := by
    have h1 : x - canonicalProjP1 Ω u ∈ affinePressureSubspace Ω :=
      (affinePressureSubspace Ω).sub_mem hx (canonicalProjP1_mem Ω u)
    have h2 : x - canonicalProjP1 Ω u ∈ (affinePressureSubspace Ω)ᗮ := by
      have heq : x - canonicalProjP1 Ω u = (u - canonicalProjP1 Ω u) - y := by
        rw [hxy]; abel
      rw [heq]
      exact (affinePressureSubspace Ω)ᗮ.sub_mem (canonicalProjP1_sub_mem_orthogonal Ω u) hy
    have h0 : inner ℝ (x - canonicalProjP1 Ω u) (x - canonicalProjP1 Ω u) = 0 := h2 _ h1
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hoy : inner ℝ oneDom y = 0 := hy oneDom hone
  have hox : inner ℝ x y = 0 := hy x hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [hxy, h, zero_add, hoy] at hint
    exact (lt_irrefl _ hint)
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hγ_eq : γ = ‖x‖ ^ 2 / ‖u‖ ^ 2 := by dsimp only [γ]; rw [hx_eq]
  have hγ : 0 < γ := by rw [hγ_eq]; positivity
  have hγle : γ ≤ 1 := by
    rw [hγ_eq, div_le_iff₀ (by positivity : 0 < ‖u‖ ^ 2), one_mul, hxy, orthogonalSq hox]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let b := 1 + (4 * G / (3 * K)) * γ
  have hb1 : 1 < b := by
    unfold b
    exact lt_add_of_pos_right _ (by positivity)
  have hb : 0 < b := by linarith
  have hQ : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E p :=
    fun p _ hp => sandwichPositive hK hG hSand p hp
  have hqu := hQ u hu hu0
  have hscale : b * ‖u‖ ^ 2 ≤ M * complianceQ Ω K G E u := by
    calc
      _ = M * (M⁻¹ * ‖u‖ ^ 2 + (4 * G / (3 * K * M)) * ‖x‖ ^ 2) := by
        dsimp only [b]
        rw [hγ_eq]
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hM.le
  refine ⟨hγ, hγle, ?_, ?_⟩
  · apply le_trans (rateTest hκ E V dirE hdir hQ u hu hu0)
    change κ * (dirE u / complianceQ Ω K G E u) ≤ κ * M * L / b
    rw [heig, ← mul_div_assoc, div_le_div_iff₀ hqu hb]
    change κ * (L * ‖u‖ ^ 2) * b ≤ κ * M * L * complianceQ Ω K G E u
    linarith only [mul_le_mul_of_nonneg_left hscale (mul_pos hκ hL).le]
  · change κ * M * L / b < κ * M * L
    rw [div_lt_iff₀ hb]
    exact lt_mul_of_one_lt_right (by positivity) hb1

private lemma affineTimeBound {Ω : Set E3} {K G κ : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hκ : 0 < κ)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (V : Submodule ℝ (L2Dom Ω)) (dirE : L2Dom Ω → ℝ)
    (hdir : ∀ p ∈ V, p ≠ 0 → 0 < dirE p)
    (hSand : HasSandwich Ω K G E)
    (invLap : L2Dom Ω →L[ℝ] L2Dom Ω)
    (hinv_mem : ∀ f, invLap f ∈ V)
    (hinv_dir : ∀ f, dirE (invLap f) = inner ℝ (invLap f) f)
    (hinv_pos : ∀ f, f ≠ 0 → 0 < inner ℝ (invLap f) f)
    (hω : 0 < fundamentalRate Ω K G κ E V dirE)
    (ψ : L2Dom Ω) (hψ : ψ ∈ affinePressureSubspace Ω) (hψ0 : ψ ≠ 0) :
    (inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2) / (κ * K) ≤
      (fundamentalRate Ω K G κ E V dirE)⁻¹ := by
  let w := invLap ψ
  let I := inner ℝ ψ w
  have hI : 0 < I := by
    unfold I w
    rw [flipInner]
    exact hinv_pos ψ hψ0
  have hw0 : w ≠ 0 := by
    intro h
    unfold I at hI
    rw [h, inner_zero_right] at hI
    exact lt_irrefl _ hI
  have hw : w ∈ V := hinv_mem ψ
  have hde : dirE w = I := by
    unfold w I
    rw [hinv_dir, flipInner]
  have hQ : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E p :=
    fun p _ hp => sandwichPositive hK hG hSand p hp
  have hqw := hQ w hw hw0
  obtain ⟨x, y, hxy, hx, hy, hlo, hup⟩ := hSand w
  have horth : inner ℝ x y = 0 := hy x hx
  have hψy : inner ℝ ψ y = 0 := hy ψ hψ
  have hIx : I = inner ℝ ψ x := by
    unfold I
    rw [hxy, inner_add_right, hψy, add_zero]
  have hxq : K⁻¹ * ‖x‖ ^ 2 ≤ complianceQ Ω K G E w := by
    have hs := splitValue hK hG horth
    rw [← hxy] at hs
    rw [hs] at hlo
    exact le_trans (le_add_of_nonneg_right (by positivity)) hlo
  rw [inv_mul_eq_div, div_le_iff₀ hK] at hxq
  have hcs := pow_le_pow_left₀ (abs_nonneg (inner ℝ ψ x))
    (abs_real_inner_le_norm ψ x) 2
  rw [sq_abs, mul_pow] at hcs
  have hsq : I ^ 2 ≤ ‖ψ‖ ^ 2 * (complianceQ Ω K G E w * K) := by
    rw [hIx]
    exact hcs.trans (mul_le_mul_of_nonneg_left hxq (sq_nonneg _))
  have hr := rateTest hκ E V dirE hdir hQ w hw hw0
  rw [hde] at hr
  have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
  change I / ‖ψ‖ ^ 2 / (κ * K) ≤ (fundamentalRate Ω K G κ E V dirE)⁻¹
  have hmain :
      I * fundamentalRate Ω K G κ E V dirE ≤ ‖ψ‖ ^ 2 * (κ * K) := by
    calc
      _ ≤ I * (κ * (I / complianceQ Ω K G E w)) :=
        mul_le_mul_of_nonneg_left hr hI.le
      _ = κ * I ^ 2 / complianceQ Ω K G E w := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ hqw]
        linarith only [mul_le_mul_of_nonneg_left hsq hκ.le]
  rw [div_div, ← one_div (fundamentalRate Ω K G κ E V dirE),
    div_le_div_iff₀ (by positivity : 0 < ‖ψ‖ ^ 2 * (κ * K)) hω, one_mul]
  exact hmain

private lemma radiusVolume {Ω : Set E3} (hΩ : 0 < volReal Ω) :
    0 < equivBallRadius Ω ∧
    volReal Ω = (4 * Real.pi / 3) * (equivBallRadius Ω) ^ 3 := by
  let b := 3 * volReal Ω / (4 * Real.pi)
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < equivBallRadius Ω := by
    change 0 < b ^ ((1 : ℝ) / 3)
    exact Real.rpow_pos_of_pos hb _
  have hc : (equivBallRadius Ω) ^ 3 = b := by
    change (b ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = b
    calc
      _ = (b ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      _ = b ^ (((1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) :=
        (Real.rpow_mul hb.le _ _).symm
      _ = b := by norm_num
  refine ⟨hr, ?_⟩
  rw [hc]
  unfold b
  have hπ := Real.pi_pos
  field_simp <;> ring

private lemma hasSandwich_of_part1b
    {Ω : Set E3} {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hCK_mem : ∀ p₁ ∈ affinePressureSubspace Ω, ((0 : L2Mat Ω), p₁) ∈ E)
    (hNewtonian : ∀ p_tilde ∈ (affinePressureSubspace Ω)ᗮ,
      ∃ e_phi : L2Mat Ω, (e_phi, p_tilde) ∈ E ∧ ‖e_phi‖ ^ 2 ≤ (2 / 3 : ℝ) * ‖p_tilde‖ ^ 2) :
    HasSandwich Ω K G E := by
  intro p
  let p₁ := canonicalProjP1 Ω p
  let p_tilde := p - p₁
  have hp₁ : p₁ ∈ affinePressureSubspace Ω := canonicalProjP1_mem Ω p
  have hpt : p_tilde ∈ (affinePressureSubspace Ω)ᗮ := canonicalProjP1_sub_mem_orthogonal Ω p
  have hsum : p = p₁ + p_tilde := by dsimp only [p₁, p_tilde]; abel
  have h1b := theorem_1_part1b hK hG E hCK_mem hNewtonian hp₁ hpt
  rw [← hsum] at h1b
  exact ⟨p₁, p_tilde, hsum, hp₁, hpt, h1b.1, h1b.2⟩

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
      lamMaxP1 / (κ_D * K) ≤ τ₁) := by
  intro dirE M ω₁ τ₁ lam1 T_Ω γ_P1 lamMaxP1
  have hSand : HasSandwich Ω K G E := hasSandwich_of_part1b hK hG E hCK_mem hNewtonian
  have hu₁_pos_int : 0 < inner ℝ oneDom u₁ :=
    nonneg_nonzero_inner_one_pos hΩ_meas hΩ_fin oneDom u₁ hone_ae hu₁_nonneg hu₁_ne
  obtain ⟨hinv_dir, hinv_cs, _⟩ :=
    weak_poisson_torsion_identities V dirBilin hSym hAdd hSmul hPos invLap hinv_mem hinv_weak
  have hinv_pos : ∀ f : L2Dom Ω, f ≠ 0 → 0 < inner ℝ (invLap f) f := by
    intro f hf
    rw [← hinv_dir f]
    exact hPos (invLap f) (hinv_mem f) (hinv_inj f hf)
  have hinv_torsion : ∀ w ∈ V, (inner ℝ oneDom w) ^ 2 ≤ dirE w * inner ℝ oneDom (invLap oneDom) :=
    fun w hw => hinv_cs oneDom w hw
  have hdirE_pos : ∀ p ∈ V, p ≠ 0 → 0 < dirE p := hPos
  have hL : 0 < lam1 := hlam1_pos
  have hQ : ∀ p ∈ V, p ≠ 0 → 0 < complianceQ Ω K G E p :=
    fun p _ hp => sandwichPositive hK hG hSand p hp
  have hub : ∀ p : L2Dom Ω, complianceQ Ω K G E p ≤ K⁻¹ * ‖p‖ ^ 2 := by
    intro p
    obtain ⟨x, y, he, hx, hy, hl, hu⟩ := hSand p
    exact hu
  have hr : κ_D * K * lam1 ≤ ω₁ :=
    rateLower hκ hK E V dirE ⟨u₁, hu₁_mem, hu₁_ne⟩ hdirE_pos hQ hlam1_pos hub
  have hω : 0 < ω₁ := lt_of_lt_of_le (by positivity) hr
  have ht : ∀ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 →
      (inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2) / (κ_D * K) ≤ τ₁ := by
    intro ψ hψ hψ0
    exact affineTimeBound hK hG hκ E V dirE hdirE_pos hSand invLap
      hinv_mem hinv_dir hinv_pos hω ψ hψ hψ0
  obtain ⟨hR, hvol⟩ := radiusVolume hΩ_pos
  have hone0 : oneDom ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hone_norm
    linarith
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_⟩
  · exact freeRateUpper hK hG hκ E V dirE hdirE_pos hSand oneDom hone_mem
      u₁ hu₁_mem hu₁_ne hu₁_eig hu₁_pos_int hlam1_pos
  · change ω₁⁻¹ ≤ 1 / (κ_D * K * lam1)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hr
  · have hf : Real.pi ^ 2 / (equivBallRadius Ω) ^ 2 ≤ lam1 := hFaberKrahn
    rw [div_le_iff₀ (by positivity : 0 < (equivBallRadius Ω) ^ 2)] at hf
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (mul_pos hκ hK).le]
  · have htors : T_Ω ≤ (4 * Real.pi / 45) * (equivBallRadius Ω) ^ 5 := hPolya
    rw [div_le_iff₀ hΩ_pos]
    calc
      _ ≤ (4 * Real.pi / 45) * (equivBallRadius Ω) ^ 5 := htors
      _ = (equivBallRadius Ω) ^ 2 / 15 * volReal Ω := by
        rw [hvol]
        ring
  · have hb : BddAbove { r : ℝ | ∃ ψ ∈ affinePressureSubspace Ω, ψ ≠ 0 ∧
        r = inner ℝ ψ (invLap ψ) / ‖ψ‖ ^ 2 } := invLap_rayleigh_bddAbove invLap
    have htor : T_Ω ≤ inner ℝ oneDom (invLap oneDom) := by
      unfold T_Ω saintVenantTorsion
      apply csSup_le
      · exact ⟨_, u₁, hu₁_mem, hu₁_ne, rfl⟩
      · rintro r ⟨w, hw, hw0, rfl⟩
        rw [div_le_iff₀ (hdirE_pos w hw hw0)]
        rw [mul_comm]
        exact hinv_torsion w hw
    have hmax : inner ℝ oneDom (invLap oneDom) / ‖oneDom‖ ^ 2 ≤ lamMaxP1 :=
      le_csSup hb ⟨oneDom, hone_mem, hone0, rfl⟩
    constructor
    · calc
        T_Ω / (κ_D * K * volReal Ω) = (T_Ω / volReal Ω) / (κ_D * K) := by
          rw [div_div]
          congr 1
          ring
        _ ≤ (inner ℝ oneDom (invLap oneDom) / volReal Ω) / (κ_D * K) := by
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right htor hΩ_pos.le) (mul_pos hκ hK).le
        _ ≤ lamMaxP1 / (κ_D * K) := by
          rw [hone_norm] at hmax
          exact div_le_div_of_nonneg_right hmax (mul_pos hκ hK).le
    · rw [div_le_iff₀ (mul_pos hκ hK)]
      unfold lamMaxP1
      apply csSup_le
      · exact ⟨_, oneDom, hone_mem, hone0, rfl⟩
      · rintro r ⟨ψ, hψ, hψ0, rfl⟩
        exact (div_le_iff₀ (mul_pos hκ hK)).mp (ht ψ hψ hψ0)

private lemma symmetricDiagonalUnique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S T : H →L[ℝ] H) (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hq : ∀ x : H, inner ℝ x (S x) = inner ℝ x (T x)) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  apply eqByInner
  intro y
  have h := hq (x + y)
  rw [map_add, map_add, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right, inner_add_right, inner_add_right] at h
  linarith only [h, hq x, hq y, symmetricOfSA S hs x y, symmetricOfSA T ht x y]

private lemma symmetricNormBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hs : ∀ x y : H, inner ℝ x (T y) = inner ℝ y (T x))
    (hq : ∀ x : H, 0 ≤ inner ℝ x (T x) ∧ inner ℝ x (T x) ≤ c * ‖x‖ ^ 2) :
    ‖T‖ ≤ c := by
  have hp (x y : H) :
      4 * inner ℝ y (T x) ≤ 2 * c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have ha := (hq (x + y)).2
    have hb := (hq (x - y)).1
    have hn := mul_nonneg hc.le (sq_nonneg ‖x - y‖)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      hs x y, normSumSq] at ha
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hs x y] at hb
    rw [normDiffSq] at hn
    linarith only [ha, hb, hn]
  apply T.opNorm_le_bound hc.le
  intro x
  have h := hp (c • x) (T x)
  rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, normSmulSq] at h
  have hsq : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [h]
  nlinarith only [hsq, norm_nonneg (T x), mul_nonneg hc.le (norm_nonneg x)]

private lemma kornCompliance {Ω : Set E3} {K G C : ℝ}
    (hK : 0 < K) (hG : 0 < G)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hkorn : ∀ ed ∈ E, ∃ v ∈ affinePressureSubspace Ω,
      ‖ed.2 - v‖ ≤ Real.sqrt 3 * C * ‖ed.1‖)
    (p : L2Dom Ω) (hp : p ∈ (affinePressureSubspace Ω)ᗮ) :
    complianceQ Ω K G E p ≤ (3 * C ^ 2 / (2 * G)) * ‖p‖ ^ 2 := by
  apply complianceSupLe
  intro ed hed
  obtain ⟨v, hv, hdist⟩ := hkorn ed hed
  have ho : inner ℝ v p = 0 := hp v hv
  have ho' : inner ℝ p v = 0 := by rw [flipInner, ho]
  have hi : inner ℝ p ed.2 ≤ ‖p‖ * (Real.sqrt 3 * C * ‖ed.1‖) := by
    calc
      _ = inner ℝ p (ed.2 - v) := by rw [inner_sub_right, ho', sub_zero]
      _ ≤ ‖p‖ * ‖ed.2 - v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
  have hk : 0 ≤ K * ‖ed.2‖ ^ 2 := by positivity
  unfold elasticEnergy
  calc
    _ ≤ 2 * (‖p‖ * (Real.sqrt 3 * C * ‖ed.1‖)) - 2 * G * ‖ed.1‖ ^ 2 := by
      linarith only [hi, hk]
    _ ≤ (Real.sqrt 3 * C * ‖p‖) ^ 2 / (2 * G) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * G)]
      linarith only [sq_nonneg (Real.sqrt 3 * C * ‖p‖ - 2 * G * ‖ed.1‖)]
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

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
    ‖K • S - canonicalProjP1 Ω‖ ≤ (3 * C_CK ^ 2 / 2) * (K / G) := by
  let projP1 : L2Dom Ω →L[ℝ] L2Dom Ω := canonicalProjP1 Ω
  have hProj : ∀ p : L2Dom Ω,
      projP1 p ∈ affinePressureSubspace Ω ∧ p - projP1 p ∈ (affinePressureSubspace Ω)ᗮ :=
    fun p => ⟨canonicalProjP1_mem Ω p, canonicalProjP1_sub_mem_orthogonal Ω p⟩
  have hperp := kornCompliance hK hG E hKorn_quot
  obtain ⟨hb, R, hRsa, hRq, hRvar⟩ := compliance_riesz_operator hK hG E
  have heq : S = R := symmetricDiagonalUnique S R hS_sa hRsa
    (fun p => (hS_Q p).trans (hRq p).symm)
  have hfix (x : L2Dom Ω) (hx : x ∈ affinePressureSubspace Ω) :
      K • S x = x := by
    have hr : R x = K⁻¹ • x := by
      apply hRvar x (0 : L2Mat Ω)
      · have h := E.smul_mem K⁻¹ (hCK_mem x hx)
        change (K⁻¹ • (0 : L2Mat Ω), K⁻¹ • x) ∈ E at h
        rwa [smul_zero] at h
      · intro ed hed
        rw [inner_zero_left, inner_smul_left, RCLike.conj_to_real]
        field_simp <;> ring
    rw [heq, hr, smul_smul, mul_inv_cancel₀ hK.ne', one_smul]
  refine ⟨hperp, hfix, ?_⟩
  let T := K • S - projP1
  let c := (3 * C_CK ^ 2 / 2) * (K / G)
  have hc : 0 < c := by unfold c; positivity
  have hprojSym (x y : L2Dom Ω) :
      inner ℝ x (projP1 y) = inner ℝ y (projP1 x) := by
    have hx : inner ℝ (projP1 y) (x - projP1 x) = 0 :=
      (hProj x).2 _ (hProj y).1
    have hy : inner ℝ (projP1 x) (y - projP1 y) = 0 :=
      (hProj y).2 _ (hProj x).1
    rw [inner_sub_right] at hx hy
    rw [flipInner x, flipInner y, flipInner (projP1 y) (projP1 x)] at *
    linarith
  have hsym (x y : L2Dom Ω) : inner ℝ x (T y) = inner ℝ y (T x) := by
    change inner ℝ x (K • S y - projP1 y) = inner ℝ y (K • S x - projP1 x)
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      symmetricOfSA S hS_sa x y, hprojSym x y]
  have hT (p : L2Dom Ω) : T p = K • S (p - projP1 p) := by
    change K • S p - projP1 p = K • S (p - projP1 p)
    rw [map_sub, smul_sub, hfix _ (hProj p).1]
  have hdiag (p : L2Dom Ω) :
      inner ℝ p (T p) = K * complianceQ Ω K G E (p - projP1 p) := by
    let x := projP1 p
    let y := p - projP1 p
    have hx : x ∈ affinePressureSubspace Ω := (hProj p).1
    have hy : y ∈ (affinePressureSubspace Ω)ᗮ := (hProj p).2
    have ho : inner ℝ x y = 0 := hy x hx
    have hcross : inner ℝ x (S y) = 0 := by
      have h := congrArg (fun w => inner ℝ y w) (hfix x hx)
      change inner ℝ y (K • S x) = inner ℝ y x at h
      rw [inner_smul_right, flipInner y x, ho] at h
      rw [symmetricOfSA S hS_sa]
      exact (mul_eq_zero.mp h).resolve_left hK.ne'
    rw [hT, inner_smul_right, ← hS_Q]
    change K * inner ℝ p (S y) = K * inner ℝ y (S y)
    have hpy : p = x + y := by unfold x y; abel
    calc
      _ = K * inner ℝ (x + y) (S y) := by rw [← hpy]
      _ = _ := by rw [inner_add_left, hcross, zero_add]
  change ‖T‖ ≤ c
  apply symmetricNormBound T hc hsym
  intro p
  rw [hdiag]
  have horth : inner ℝ (projP1 p) (p - projP1 p) = 0 :=
    (hProj p).2 _ (hProj p).1
  have hnorm : ‖p - projP1 p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := orthogonalSq horth
    rw [add_sub_cancel] at h
    linarith only [h, sq_nonneg ‖projP1 p‖]
  constructor
  · exact mul_nonneg hK.le (hb _).1
  · calc
      _ ≤ K * ((3 * C_CK ^ 2 / (2 * G)) * ‖p - projP1 p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hperp _ (hProj p).2) hK.le
      _ = c * ‖p - projP1 p‖ ^ 2 := by unfold c; ring
      _ ≤ c * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm hc.le

theorem theorem_1_part2a_weyl_limit
    {C : ℝ} (hC : 0 ≤ C)
    (μ : ℕ → ℝ) (hμ_zero : ∀ k : ℕ, 4 ≤ k → μ k = 0)
    (tau_scaled : ℝ → ℕ → ℝ)
    (hWeyl : ∀ (r : ℝ) (k : ℕ), 0 < r → |tau_scaled r k - μ k| ≤ C * r) :
    (∀ k : ℕ, k < 4 → Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ k))) ∧
    (∀ k : ℕ, 4 ≤ k → Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  have hid : Tendsto (fun r : ℝ => r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hc : Tendsto (fun r : ℝ => C * r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hid
  have ht (k : ℕ) :
      Tendsto (fun r : ℝ => tau_scaled r k) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (μ k)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hc.eventually (Iio_mem_nhds hε)] with r hr hcr
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hWeyl r k hr) hcr
  refine ⟨fun k _ => ht k, ?_⟩
  intro k hk
  simpa only [hμ_zero k hk] using ht k

private lemma coerciveEnergy {Ω : Set E3} {K G c : ℝ}
    (hG : 0 < G) (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (hcoerc : ∀ ed ∈ E, c * ‖ed.2‖ ^ 2 ≤ 2 * ‖ed.1‖ ^ 2)
    (ed : L2Mat Ω × L2Dom Ω) (hed : ed ∈ E) :
    (K + c * G) * ‖ed.2‖ ^ 2 ≤ elasticEnergy Ω K G ed := by
  unfold elasticEnergy
  linarith only [mul_le_mul_of_nonneg_left (hcoerc ed hed) hG.le]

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
      1 / (κ_D * c_CK * G * dirichletLambda1 Ω V_mix dirE) := by
  have ha : 0 < K + c_CK * G := by positivity
  have hu : ∀ p : L2Dom Ω,
      complianceQ Ω K G E_clamp p ≤ (K + c_CK * G)⁻¹ * ‖p‖ ^ 2 :=
    complianceUpperBy ha E_clamp (coerciveEnergy hG E_clamp hcoerc)
  have hr := rateLower hκ ha E_clamp V_mix dirE hV_nontriv hdirE_pos
    hQ_pos hlam_pos hu
  refine ⟨hu, ?_, ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hr
  · apply one_div_le_one_div_of_le (by positivity)
    have h := mul_pos (mul_pos hκ hK) hlam_pos
    linarith only [h]

private lemma strictComplianceOfMean {Ω : Set E3} {K G a : ℝ}
    (ha : 0 < a)
    (E : Submodule ℝ (L2Mat Ω × L2Dom Ω))
    (oneDom : L2Dom Ω)
    (he : ∀ ed ∈ E, a * ‖ed.2‖ ^ 2 ≤ elasticEnergy Ω K G ed)
    (hzero : ∀ ed ∈ E, inner ℝ oneDom ed.2 = 0)
    (hmax : ∀ p : L2Dom Ω, ∃ ed ∈ E,
      complianceQ Ω K G E p = 2 * inner ℝ p ed.2 - elasticEnergy Ω K G ed)
    (p : L2Dom Ω) (hp : inner ℝ oneDom p ≠ 0) :
    complianceQ Ω K G E p < a⁻¹ * ‖p‖ ^ 2 := by
  obtain ⟨ed, hed, hq⟩ := hmax p
  have hne : p - a • ed.2 ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    apply hp
    rw [heq, inner_smul_right, hzero ed hed, mul_zero]
  have hpos : 0 < ‖p - a • ed.2‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hne) 2
  have hl : complianceQ Ω K G E p ≤ 2 * inner ℝ p ed.2 - a * ‖ed.2‖ ^ 2 := by
    rw [hq]
    exact sub_le_sub_left (he ed hed) _
  apply lt_of_le_of_lt hl
  rw [inv_mul_eq_div, lt_div_iff₀ ha]
  linarith only [quadraticGap a p ed.2, hpos]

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
      κ_D * M * lam1 < fundamentalRate Ω K G κ_D E_clamped V dirE) := by
  intro M lam1 γ_P1
  have hSand_free : HasSandwich Ω K G E_free :=
    hasSandwich_of_part1b hK hG E_free hCK_mem_free hNewtonian_free
  have hu₁_pos_int : 0 < inner ℝ oneDom u₁ :=
    nonneg_nonzero_inner_one_pos hΩ_meas hΩ_fin oneDom u₁ hone_ae hu₁_nonneg hu₁_ne
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < lam1 := hlam1_pos
  have he : ∀ ed ∈ E_clamped, M * ‖ed.2‖ ^ 2 ≤ elasticEnergy Ω K G ed :=
    coerciveEnergy hG E_clamped hH01_curl_div
  have hu : ∀ p : L2Dom Ω, complianceQ Ω K G E_clamped p ≤ M⁻¹ * ‖p‖ ^ 2 :=
    complianceUpperBy hM E_clamped he
  have hs : ∀ p : L2Dom Ω, inner ℝ oneDom p ≠ 0 →
      complianceQ Ω K G E_clamped p < M⁻¹ * ‖p‖ ^ 2 :=
    strictComplianceOfMean hM E_clamped oneDom he hH01_div_zero hLaxMilgram
  have hstrict : κ_D * M * lam1 < fundamentalRate Ω K G κ_D E_clamped V dirE := by
    rw [hp_min, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hκ
    rw [lt_div_iff₀ (hQclamp_pos p_star hp_mem hp_ne)]
    have hd : lam1 * ‖p_star‖ ^ 2 ≤ dirE p_star :=
      dirichletLower V dirE hdirE_pos p_star hp_mem hp_ne
    rcases hd.eq_or_lt with heq | hlt
    · have hsign := hp_eig_sign heq.symm
      have hq := hs p_star hsign
      rw [inv_mul_eq_div, lt_div_iff₀ hM] at hq
      linarith only [heq, mul_lt_mul_of_pos_left hq hL]
    · have hq := hu p_star
      rw [inv_mul_eq_div, le_div_iff₀ hM] at hq
      linarith only [hlt, mul_le_mul_of_nonneg_left hq hL.le]
  refine ⟨hu, hs, ?_⟩
  obtain ⟨hγ, hγle, hfree, hgap⟩ :=
    freeRateUpper hK hG hκ E_free V dirE hdirE_pos hSand_free
      oneDom hone_mem u₁ hu₁_mem hu₁_ne hu₁_eig hu₁_pos_int hlam1_pos
  exact ⟨hγ, hγle, hfree, hgap, hstrict⟩

end PolymerGelSwelling

end
