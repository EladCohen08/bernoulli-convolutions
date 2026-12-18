import Renyi.LRate
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Controlling the mass of neighboring cells in the concave range -/
open Real Finset
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {q : ℝ}

lemma concave_sum {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hq : 0 < q)
    (hu : q ≤ 1) (s : Finset ι) :
    (∑ i ∈ s, f i)^q ≤ ∑ i ∈ s, f i ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq.ne']
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (sum_nonneg fun i _ => hf i) hq.le hu).trans
      (add_le_add le_rfl ih)

lemma neighbors_mass (β : ℝ) (n : ℕ) (i : ℤ) :
    near A β n i ≤ ∑ j ∈ Icc (-5:ℤ) 5, hist (wordLaw A n) (bin A β n) (i+j) := by
  unfold Orders.near hist Law.pr
  rw [← Law.sumE]
  apply Law.mono
  intro x
  by_cases h : |tip A β n x-i| ≤ 4
  · let j := bin A β n x - i
    have hj : j ∈ Icc (-5:ℤ) 5 := by
      have he : |(j:ℝ)| ≤ 5 := by
        unfold j
        push_cast
        rw [abs_le]
        have ha := abs_le.mp h
        have hh := abs_le.mp (bin_error A β n x)
        constructor <;> linarith
      exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast he : |j| ≤ 5))
    refine le_trans ?_ (single_le_sum (f := fun k => flag (bin A β n x = i+k))
      (fun _ _ => flag_nonneg _) hj)
    rw [flag_true h,flag_true (show bin A β n x = i+j by unfold j; ring)]
  rw [flag_false h]
  exact sum_nonneg fun _ _ => flag_nonneg _

lemma neighbors_small (β : ℝ) (n : ℕ) (hq : 0 < q) (hu : q ≤ 1) :
    Budget q (near A β n) (11*coarse A β q n) := by
  intro s
  refine le_trans (sum_le_sum (fun i _ => (rpow_le_rpow (near_nn A β n i)
    (neighbors_mass A β n i) hq.le).trans (concave_sum _ (fun j => hist_nn _ _ _) hq hu _))) ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => coarse A β q n) ?_).trans_eq ?_
  · intro j _
    exact (en_budget (wordLaw A n) (bin A β n) hq).reindex
      (c := fun i => i+j) (fun _ _ h => add_right_cancel h) s
  simp [sum_const,Int.card_Icc]

def toll (q : ℝ) := ((22:ℝ)^q⁻¹)

lemma toll_pos (q : ℝ) : 0 < toll q := by unfold toll; positivity

lemma absorb {p u : ℝ} (hp : 0 < p) (h : p ≤ u) (hq : 0 < q) :
    p^q ≤ toll q * (p * u^(q-1)) + u^q/22 := by
  have hu := hp.trans_le h
  have ht := toll_pos q
  have he : toll q ^ q = 22 := by
    rw [toll,← rpow_mul (by norm_num : (0:ℝ) ≤ 22),inv_mul_cancel₀ hq.ne',rpow_one]
  rcases le_total (toll q * p) u with h1|h1
  · apply le_add_of_nonneg_of_le (by positivity)
    have ha := rpow_le_rpow (by positivity) h1 hq.le
    rw [mul_rpow ht.le hp.le,he] at ha
    linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [← mul_assoc]
  refine (rpow_le_rpow hp.le h hq.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u^(q-1)))
  rw [mul_comm,← rpow_add_one hu.ne',sub_add_cancel]

lemma pay_neighbors (β : ℝ) (n : ℕ) (hq : 0 < q) (hu : q ≤ 1) :
    coarse A β q n ≤ 2*toll q*(wordLaw A n).E
      (fun x => near A β n (bin A β n x) ^ (q-1)) := by
  let f := hist (wordLaw A n) (bin A β n)
  let g := near A β n
  let S := univ.image (bin A β n)
  have ha (i) (h : i ∈ S) : 0 < f i := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    rw [show f _ = _ from hist_eq (wordLaw A n) (bin A β n) x]
    exact Law.cell_pos _ (Free.full_word A n) _ x
  have hh := sum_le_sum (s := S) fun i hi => absorb (ha i hi) (hist_near A β n i) hq
  rw [sum_add_distrib,← mul_sum,← sum_div] at hh
  have ht := neighbors_small A β n hq hu S
  have he : (wordLaw A n).E (fun x => near A β n (bin A β n x) ^ (q-1)) =
      ∑ i ∈ S, f i * g i^(q-1) := by
    rw [← hist_sum (wordLaw A n) (bin A β n) (fun i => g i ^ (q-1))]
    unfold f S
    congr 3
    exact Subsingleton.elim ..
  rw [he]
  have hc : coarse A β q n = ∑ i ∈ S, f i^q := by
    unfold coarse en S f
    congr 3
    exact Subsingleton.elim ..
  rw [hc]
  rw [hc] at ht
  change (∑ i ∈ S, g i^q) ≤ 11*(∑ i ∈ S, f i^q) at ht
  change (∑ i ∈ S, f i^q) ≤ toll q * (∑ i ∈ S, f i * g i ^ (q-1)) +
    (∑ i ∈ S, g i ^ q)/22 at hh
  linarith only [hh,ht]

end
end Astra.Low
