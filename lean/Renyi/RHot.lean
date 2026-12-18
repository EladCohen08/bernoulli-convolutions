import Renyi.RGrid
import Renyi.RGap

/-! # Total weight of expensive trajectories inside a translated interval -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open Filter
variable {β A M U : ℝ} {k : ℝ → ℝ} {s : Finset ℤ} {n : ℕ}

lemma sample_near (hb : 1 < β) (t : Tidy β k A) (hn : 0 < n) (ha : A ≤ log n)
    (hm : 0 < M) (hh : bounded β k n M) (hs : M/(n:ℝ)^2 < weights β k n s)
    (hp : 0 < weights β k n s) :
    NearOptimal (sample hp) β k (point (s := s) β n) n (3*log n) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · have he := profile_cap t (sample hp) (point (s := s) β n) 0
    have hz : 0 ≤ marginalH (sample hp) β (point (s := s) β n) 0 :=
      first_nonneg (P := sample hp) (grid_full _ _) (steps β (point (s := s) β n) 0)
    rw [Nat.cast_zero,zero_add,one_mul] at he
    linarith [t.apos]
  have hu := log_lt_log (div_pos hm (by positivity : 0 < (n:ℝ)^2)) hs
  rw [log_div hm.ne' (by positivity),log_pow,Nat.cast_ofNat] at hu
  refine (point_lower hb t hh hm hp hj' hj).trans ?_
  linarith

def Scarce (β : ℝ) (k : ℝ → ℝ) (A U : ℝ) (n : ℕ) :=
  ∀ M : ℝ, 0 < M → bounded β k n M → ∀ s : Finset ℤ,
    (∀ i ∈ s, -i ∈ s) → Pair (point (s := s) β n) →
      Early β k A (point (s := s) β n) n →
      (∀ i ∈ s, U*log (Nat.sqrt n) ≤ orbit β k (Nat.sqrt n) (β⁻¹^n * (i:ℝ))) →
      weights β k n s ≤ M/(n:ℝ)^2

theorem scarce (hb : 1 < β) (h : Tidy β k A) (hk : Function.Even k) (ht : Cutoff β k A) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n in atTop, Scarce β k A U n := by
  obtain ⟨U,hU,hu⟩ := ht 3 (by norm_num)
  refine ⟨U,hU,?_⟩
  have ht' := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)
  filter_upwards [hu,ht',eventually_gt_atTop 0] with n hn hn' hn0
  intro M hm hh s hs hp he hx
  by_contra! hw
  have h0 := (div_pos hm (by positivity : 0 < (n:ℝ)^2)).trans hw
  have hu' := hn (sample h0) (grid_full _ _) _ (sample_sym hs hk h0) hp he
    (sample_near hb h hn0 hn' hm hh hw h0)
  apply (not_le_of_gt hu')
  rw [profile_eq]
  exact ((sample h0).const _).ge.trans ((sample h0).mono fun i => hx i.val i.property)

def both (s : Finset ℤ) := s ∪ s.image Neg.neg
lemma both_cases {i : ℤ} : i ∈ both s ↔ i ∈ s ∨ -i ∈ s := by
  simp [both,neg_eq_iff_eq_neg]
lemma symm_both (s : Finset ℤ) (i : ℤ) (hi : i ∈ both s) : -i ∈ both s := by
  simp only [both_cases,neg_neg] at *
  exact hi.symm

lemma hot_cost (hk : Function.Even k) (h : Scarce β k A U n)
    (hm : 0 < M) (hh : bounded β k n M) (v : ℝ)
    (hv : ∀ i ∈ s, |β⁻¹^n * (i:ℝ) - v| ≤ 1)
    (he : ∀ j ≤ n, ∀ i ∈ s, charge β k j (β⁻¹^n * (i:ℝ)) ≤ A)
    (hx : ∀ i ∈ s, U*log (Nat.sqrt n) ≤ orbit β k (Nat.sqrt n) (β⁻¹^n * (i:ℝ))) :
    weights β k n s ≤ M/(n:ℝ)^2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (s := s) (t := both s) (f := fun i : ℤ => score β k n (i:ℝ)) subset_union_left
    (fun _ _ _ => (score_pos ..).le)) (h M hm hh (both s) (symm_both s) ?_ ?_ ?_)
  · refine ⟨fun b => if b then v else -v,?_⟩
    intro i
    rcases both_cases.mp i.property with hi|hi
    · exact ⟨true,hv _ hi⟩
    refine ⟨false,?_⟩
    change |β⁻¹^n * (i.val:ℝ) - -v| ≤ 1
    have ht := hv _ hi
    rw [Int.cast_neg,mul_neg,show -(β⁻¹^n * (i.val:ℝ))-v = -(β⁻¹^n * (i.val:ℝ)+v) by ring,abs_neg] at ht
    rw [sub_neg_eq_add]
    exact ht
  · intro j hj i
    rcases both_cases.mp i.property with hi|hi
    · exact he j hj _ hi
    have hu := he j hj _ hi
    simp only [Int.cast_neg,mul_neg,charge,hk _] at hu
    exact hu
  intro i hi
  rcases both_cases.mp hi with hi|hi
  · exact hx i hi
  have hu := hx _ hi
  simpa only [orbit,Int.cast_neg,mul_neg,hk _] using hu

end
end Astra.Translate
