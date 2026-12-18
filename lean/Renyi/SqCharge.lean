import Renyi.SqDiscard

/-!
# Energy expenditure on the retained geometric bins
-/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω A : Type} {c : ℕ → Ω → A} {f : ℕ → Ω → ℝ}
    {B L S i j n : ℕ} {s : ℕ → ℕ} {M a D : ℝ}

/-- Whenever two paths first differ, either the second path has
already incurred a fixed cost, or both paths together must pay
a large amount on every sufficiently late geometric window. -/
structure Spread (c : ℕ → Ω → A) (f : ℕ → Ω → ℝ) (B L : ℕ) (a D : ℝ) : Prop where
  base : 4 ≤ B
  apos : 0 < a
  dpos : 0 < D
  pos : ∀ i x, 0 ≤ f i x
  pay : ∀ (j : ℕ) (x y : Ω), c j y = c j x → c (j+1) y ≠ c (j+1) x →
    1 ≤ D * f j y ∨
      ∀ l ≥ L, a ≤ ∑ i ∈ bin B j l, (f i x + f i y)

def bill (f : ℕ → Ω → ℝ) (n j : ℕ) (x : Ω) :=
  ∑ i ∈ range n, toll j i * f i x

lemma bill_nn (hf : ∀ i x, 0 ≤ f i x) (n j : ℕ) (x : Ω) :
    0 ≤ bill f n j x := sum_nonneg fun i _ => mul_nonneg (toll_nonneg _ _) (hf i x)

lemma bill_le (hf : ∀ i x, 0 ≤ f i x) (n : ℕ) (x : Ω) :
    ∑ j ∈ range n, bill f n j x ≤ ∑ i ∈ range n, f i x := by
  unfold bill
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (hf i x) (toll_col i n)

lemma kept_inside (hb : 4 ≤ B) (hj : j ∈ events B S n s)
    (hi : i ∈ kept B s (events B S n s) j) :
    j ≤ i ∧ i ≤ j + rad B (s j) ∧ i < n := by
  obtain ⟨l,hl,_,h⟩ := kept_mem hi
  obtain ⟨h1,h2⟩ := bin_inside hb hl h
  exact ⟨h1.le,h2,h2.trans_lt (event_mem hj).2.2.1⟩


lemma usable_le (B : ℕ) (J : Finset ℕ) (s : ℕ → ℕ) (j : ℕ) :
    (usable B s J j).card ≤ s j := by
  have hh := card_le_card (show usable B s J j ⊆ slots (s j) from filter_subset ..)
  simp [slots] at hh
  omega

namespace Spread
variable (h : Spread c f B L a D)
include h

lemma kept_total (x : Ω) (S n : ℕ) (s : ℕ → ℕ) :
    ∑ j ∈ events B S n s, ∑ i ∈ kept B s (events B S n s) j, f i x ≤
      ∑ i ∈ range n, f i x := by
  rw [← sum_biUnion (kept_disjoint h.base s (events B S n s))]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h.pos i x)
  refine biUnion_subset.mpr fun j hj i hi => ?_
  exact mem_range.mpr (kept_inside h.base hj hi).2.2

lemma bill_pays (hm : 0 < M) (hsm : 12*M ≤ S) (hj : j ∈ events B S n s)
    {p : ℝ} (hp : (rad B (s j):ℝ)^16 ≤ p) (y : Ω) :
    M * (∑ i ∈ kept B s (events B S n s) j, f i y) ≤ bill f n j y * p := by
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hs : (S:ℝ) ≤ s j := by exact_mod_cast (event_mem hj).2.1
  rw [bill,sum_mul,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show kept B s (events B S n s) j ⊆ range n from
      fun i hi => mem_range.mpr (kept_inside h.base hj hi).2.2)
    (fun i _ _ => mul_nonneg (mul_nonneg (toll_nonneg _ _) (h.pos i y)) hp0))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h1,h2,_⟩ := kept_inside h.base hj hi
  have ht := pay_toll h.base h1 h2 (show s j ≤ 4*s j by omega) hp
    (show 6*M ≤ s j by linarith)
  have hsj : (1:ℝ) ≤ s j := by
    have : 0 < (s j:ℝ) := by linarith
    exact_mod_cast (show 1 ≤ s j from Nat.one_le_of_lt (by exact_mod_cast this))
  have ht' := (le_mul_of_one_le_right hm.le hsj).trans ht
  linarith only [mul_le_mul_of_nonneg_right ht' (h.pos i y)]

lemma charge_path (hm : 0 < M) (hsm : 12*M ≤ S) (hsd : 6*(M*a*D) ≤ S)
    (hL : L ≤ S) (hj : j ∈ events B S n s) {p : ℝ}
    (hp : (rad B (s j):ℝ)^16 ≤ p) (x y : Ω)
    (he : c j y = c j x) (hne : c (j+1) y ≠ c (j+1) x) :
    M * a * (usable B s (events B S n s) j).card ≤
      M * (∑ i ∈ kept B s (events B S n s) j, f i x) + bill f n j y * p := by
  have hs' := (event_mem hj).2.1
  have hs : (S:ℝ) ≤ s j := by exact_mod_cast hs'
  have ha := h.apos
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  rcases h.pay j x y he hne with ht|ht
  · have hh := pay_toll h.base (le_refl j) (Nat.le_add_right j (rad B (s j)))
      (show s j ≤ 4*s j by omega) hp (hsd.trans hs)
    apply le_add_of_nonneg_of_le (mul_nonneg hm.le (sum_nonneg fun i _ => h.pos i x))
    have hjn := mem_range.mpr (event_mem hj).1
    have hb := single_le_sum (f := fun i => toll j i * f i y)
      (fun i _ => mul_nonneg (toll_nonneg _ _) (h.pos i y)) hjn
    exact calc
      _ ≤ M*a*(s j) := by gcongr; exact usable_le ..
      _ ≤ M*a*(s j)*(D*f j y) := le_mul_of_one_le_right (by positivity) ht
      _ ≤ (toll j j * f j y)*p := by
        linarith only [mul_le_mul_of_nonneg_right hh (h.pos j y)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hp0
  have ht' : a * (usable B s (events B S n s) j).card ≤
      ∑ i ∈ kept B s (events B S n s) j, (f i x + f i y) := by
    unfold kept
    rw [sum_biUnion (fun _ _ _ _ hne => bins_disjoint h.base j hne)]
    simpa [mul_comm] using sum_le_sum (s := usable B s (events B S n s) j)
      (fun l hl => ht l (hL.trans (hs'.trans (mem_Ico.mp (mem_filter.mp hl).1).1)))
  rw [sum_add_distrib] at ht'
  linarith only [mul_le_mul_of_nonneg_left ht' hm.le,h.bill_pays hm hsm hj hp y]

end Spread
end
end Astra.Square
