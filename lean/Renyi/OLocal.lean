import Renyi.OBand

/-! # Local energy per parent and global submultiplicativity -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {q β : ℝ}

def child (β : ℝ) (n : ℕ) (u v : ℤ) := |(u:ℝ) - v / β^n| ≤ 2

lemma localize (hb : 1 < β) {m n : ℕ} (hs : 4 ≤ β^n) {u v : ℤ} (h : child β n u v) :
    near A β (m+n) v = ∑ x, ((wordLaw A m).w x * flag (|tip A β m x - u| ≤ 4)) *
      band (wordLaw A n) (tip A β n) (β^n * tip A β m x) v := by
  rw [band_append A hb]
  apply sum_congr rfl
  intro x _
  by_cases ht : band (wordLaw A n) (tip A β n) (β^n * tip A β m x) v = 0
  · simp only [ht,mul_zero]
  have he := abs_le.mp (band_loc A hb n _ v ht)
  have h4 : 4 / β^n ≤ 1 := (div_le_one (by linarith : 0 < β^n)).mpr hs
  rw [flag_true (show |tip A β m x - u| ≤ 4 by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]),mul_one]

lemma child_sum (hb : 1 < β) {m n : ℕ} (hs : 4 ≤ β^n) {u : ℤ} {s : Finset ℤ}
    (hc : ∀ v ∈ s, child β n u v) :
    ∑ v ∈ s, near A β (m+n) v ≤ 9 * near A β m u := by
  let w := fun x => (wordLaw A m).w x * flag (|tip A β m x - u| ≤ 4)
  let K := fun x => band (wordLaw A n) (tip A β n) (β^n * tip A β m x)
  rw [sum_congr rfl (fun v hv => localize A hb (m := m) hs (hc v hv)),sum_comm]
  change (∑ x, ∑ v ∈ s, w x*K x v) ≤ 9*∑ x, w x
  rw [mul_comm 9,sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (band_sum ..) (mul_nonneg ((wordLaw A m).pos x) (flag_nonneg _))

lemma child_en (hb : 1 < β) (hq : 1 < q) {m n : ℕ} (hs : 4 ≤ β^n) {u : ℤ} {s : Finset ℤ}
    (hc : ∀ v ∈ s, child β n u v) :
    ∑ v ∈ s, (near A β (m+n) v)^q ≤ (near A β m u)^q * ((13:ℝ)^q * coarse A β q n) := by
  let w := fun x => (wordLaw A m).w x * flag (|tip A β m x - u| ≤ 4)
  let K := fun x => band (wordLaw A n) (tip A β n) (β^n * tip A β m x)
  have hn (x) (_ : x ∈ univ) : 0 ≤ w x := mul_nonneg ((wordLaw A m).pos x) (flag_nonneg _)
  have he (x) (_ : x ∈ univ) : Budget q (K x) ((13:ℝ)^q*coarse A β q n) :=
    band_budget _ _ _ hq
  rewrite [sum_congr rfl (fun v hv => congrArg (fun r : ℝ => r^q)
    (localize A hb (m := m) hs (hc v hv)))]
  exact blend (K := K) hq.le hn (fun _ _ _ => band_nn ..) he s

lemma hist_near (β : ℝ) (n : ℕ) (i : ℤ) : hist (wordLaw A n) (bin A β n) i ≤ near A β n i :=
  Law.mono _ fun x => flag_mono fun h =>
    (show |tip A β n x - i| ≤ 4 by rw [← h]; linarith [bin_error A β n x])

lemma Budget.en_le {Ω I : Type} [Fintype Ω] {P : Law Ω} {c : Ω → I} {a : ℝ}
    (h : Budget q (hist P c) a) : en P c q ≤ a :=
  h (univ.image c)

lemma coarse_submult (hb : 1 < β) (hq : 1 < q) (m n : ℕ) :
    coarse A β q (m+n) ≤ ((13:ℝ)^(q-1)*13^q)*(coarse A β q m * coarse A β q n) := by
  let K := fun x => band (wordLaw A n) (tip A β n) (β^n * tip A β m x)
  have hk (x) (i) (hx : K x i ≠ 0) : |(bin A β m x:ℝ) - i/β^n| ≤ 6 := by
    have he := abs_le.mp (band_loc A hb n _ i hx)
    have hf := abs_le.mp (bin_error A β m x)
    have hn := one_le_pow₀ hb.le (n := n)
    have h4 : 4/β^n ≤ 4 := (div_le_iff₀ (by linarith : 0 < β^n)).mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hp : Budget q (pile (wordLaw A m).w (bin A β m)) (coarse A β q m) := by
    rw [pile_eq]; exact en_budget _ _ (by linarith)
  have h := rows hq (wordLaw A m).pos hp (K := K) (fun _ _ => band_nn ..)
    (mul_nonneg (by positivity) (coarse_pos A β q n).le)
    (fun _ => band_budget _ _ _ hq) (z := fun i => i/β^n) (by norm_num) hk
  have hf : Budget q (hist (wordLaw A (m+n)) (bin A β (m+n)))
      ((2*6+1:ℝ)^(q-1)*(coarse A β q m*(13^q*coarse A β q n))) :=
    h.mono (by linarith) (hist_nn _ _) fun i => (hist_near A β (m+n) i).trans_eq (band_append A hb m n i)
  refine hf.en_le.trans_eq ?_
  rw [show (2*6+1:ℝ) = 13 by norm_num]
  ring

end
end Astra.Orders
