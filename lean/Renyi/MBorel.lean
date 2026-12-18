import Renyi.MCount

/-! # Exponentially small exceptional sets for finite labels -/
open Real MeasureTheory Finset Filter Topology
open scoped ENNReal Classical
namespace Astra.Stationary
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c : ℝ} {T : Ω → Ω}

lemma exponential_bc {E : ℕ → Set Ω} (hc : c < 0)
    (h : ∀ᶠ n : ℕ in atTop, P.real (E n) ≤ exp (a+c*n)) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∉ E n := by
  have hs : Summable (fun n => P.real (E n)) := by
    refine Summable.of_norm_bounded_eventually_nat ((summable_decrease hc).mul_left (exp a)) ?_
    filter_upwards [h] with n hn
    rwa [Real.norm_of_nonneg measureReal_nonneg,← exp_add]
  have hsum := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hs
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hsum
  exact ae_eventually_notMem (by rw [← hsum]; exact ENNReal.ofReal_ne_top)

namespace Code
variable (C : Code T) (P : Measure Ω) [IsProbabilityMeasure P]

lemma rare_on (n : ℕ) (s : Finset ℝ) {u : ℝ} (hu : 0 ≤ u) :
    P.real {x | C.read n x ∈ s ∧ C.mass P n (C.read n x) < u} ≤ s.card * u := by
  let t := s.filter (fun z => C.mass P n z < u)
  have he : {x | C.read n x ∈ s ∧ C.mass P n (C.read n x) < u} ⊆
      ⋃ z ∈ t, {x | C.read n x = z} := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨_,mem_filter.mpr hx,rfl⟩
  refine (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => u) fun _ hz => (mem_filter.mp hz).2.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hu

lemma rare_bc (s : ℕ → Finset ℝ) (h : ∀ n, ((s n).card:ℝ) ≤ exp (c+a*n)) (hb : a < b) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop, C.read n x ∈ s n → C.info P n x ≤ b := by
  let E (n : ℕ) := {x | C.read n x ∈ s n ∧ C.mass P n (C.read n x) < exp (-(b*n))}
  have he : ∀ n : ℕ, P.real (E n) ≤ exp (c+(a-b)*n) := by
    intro n
    refine (C.rare_on P n (s n) (exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right (h n) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  filter_upwards [exponential_bc (sub_neg.mpr hb) (Eventually.of_forall he)] with x hx
  filter_upwards [hx,eventually_gt_atTop 0] with n hn hn' hx'
  have hh : exp (-(b*n)) ≤ C.mass P n (C.read n x) :=
    le_of_not_gt fun ht => hn ⟨hx',ht⟩
  exact (C.common_iff P hn' x ((exp_pos _).trans_le hh)).mp
    (mem_filter.mpr ⟨C.mem n x,hh⟩)

lemma info_bounded :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop, C.info P n x ≤ C.size + 1 := by
  have hh := C.rare_bc P C.pool (c := 0) (a := C.size)
    (by simpa only [zero_add] using C.count) (lt_add_one _)
  filter_upwards [hh] with x hx
  filter_upwards [hx] with n hn
  exact hn (C.mem n x)

lemma paths_bc {δ : ℝ} {L : ℕ} (ha : 0 ≤ a) (hL : 0 < L)
    (hs : ∀ M, (∑ m ∈ Icc L M, exp ((b-a)*m)) ≤ 1/2)
    (M : ℕ) (hM : L ≤ M) (hc : a+C.penalty*δ < c) :
    ∀ᵐ x ∂P, (∀ n : ℕ, visits T (C.bad P b L M) n x ≤ n*δ) →
      ∀ᶠ n in atTop, C.info P n x ≤ c := by
  have hh := C.rare_bc P (fun n => C.paths (C.bad P b L M) n (n*δ))
    (c := C.size*M) (fun n => (C.count_paths P ha hL hs M hM n (n*δ)).trans_eq (by ring_nf)) hc
  filter_upwards [hh] with x hx h
  filter_upwards [hx] with n hn
  exact hn (C.path_mem _ _ (h n))

end Code
end
end Astra.Stationary
