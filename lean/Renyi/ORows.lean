import Renyi.OBlend

/-! # Transport of a coarse energy bound through local kernels -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] {q a b D : ℝ}

def pile (w : Ω → ℝ) (c : Ω → ℤ) (i : ℤ) := ∑ x ∈ univ.filter (fun x => c x = i), w x

lemma pile_eq (P : Law Ω) (c : Ω → ℤ) : pile P.w c = hist P c := by
  ext i
  simp only [pile,sum_filter,hist,Law.pr,Law.E,flag,mul_ite,mul_one,mul_zero]

lemma rows (hq : 1 < q) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {c : Ω → ℤ} (hc : Budget q (pile w c) a) {K : Ω → ℤ → ℝ}
    (hk : ∀ x i, 0 ≤ K x i) (hb : 0 ≤ b) (ha : ∀ x, Budget q (K x) b)
    {z : ℤ → ℝ} (hd : 0 ≤ D) (ho : ∀ x i, K x i ≠ 0 → |(c x:ℝ) - z i| ≤ D) :
    Budget q (fun i => ∑ x, w x*K x i) ((2*D+1)^(q-1)*(a*b)) := by
  let s := univ.image c
  let u := fun j i => ∑ x ∈ univ.filter (fun x => c x = j), w x*K x i
  have he : (fun i => ∑ x, w x*K x i) = fun i => ∑ j ∈ s, u j i := by
    ext i
    exact (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem c hx) _).symm
  rw [he]
  have h1 (j) (_ : j ∈ s) : Budget q (u j) ((pile w c j)^q*b) :=
    blend hq.le (fun x _ => hw x) (fun x _ => hk x) (fun x _ => ha x)
  have h2 (j) (_ : j ∈ s) (i) : 0 ≤ u j i := sum_nonneg fun x _ => mul_nonneg (hw x) (hk x i)
  have h3 (i) : ((s.filter fun j => u j i ≠ 0).card:ℝ) ≤ 2*D+1 := by
    refine neighbors hd (z := z i) fun j hj => ?_
    by_contra hn
    refine (mem_filter.mp hj).2 (sum_eq_zero fun x hx => ?_)
    have hz : K x i = 0 := by
      by_contra hh
      exact hn (by simpa only [(mem_filter.mp hx).2] using ho x i hh)
    rw [hz,mul_zero]
  apply (collect hq.le h2 (by positivity) h3 h1).weaken
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc s) hb) (by positivity)

lemma thicken (hq : 1 < q) {f g : ℤ → ℝ} (hf : Budget q f a) (hn : ∀ j, 0 ≤ f j)
    (hg : ∀ j, 0 ≤ g j) (k : ℕ)
    (h : ∀ i, g i ≤ ∑ j ∈ Icc (-(k:ℤ)) k, f (i+j)) :
    Budget q g ((2*(k:ℝ)+1)^q*a) := by
  let s := Icc (-(k:ℤ)) k
  have hc : (s.card:ℝ) = 2*(k:ℝ)+1 := by
    unfold s
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have ha (j : ℤ) (_ : j ∈ s) : Budget q (fun i => f (i+j)) a :=
    hf.reindex (fun _ _ he => add_right_cancel he)
  have hh := blend (w := fun _ => 1) hq.le (fun j _ => zero_le_one)
    (fun j _ i => hn (i+j)) ha
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,hc] at hh
  exact hh.mono (by linarith) hg h

lemma thicken_flag (P : Law Ω) (c : Ω → ℤ) (f : ℤ → Ω → Prop) (hq : 1 < q) (k : ℕ)
    (h : ∀ i x, f i x → |c x - i| ≤ (k:ℤ)) :
    Budget q (fun i => P.pr (f i)) ((2*(k:ℝ)+1)^q*en P c q) := by
  apply thicken hq (en_budget P c (by linarith)) (hist_nn P c)
    (fun i => P.nonneg fun _ => flag_nonneg _) k
  intro i
  unfold hist Law.pr
  rw [← P.sumE]
  apply P.mono
  intro x
  by_cases he : f i x
  · have hm := mem_Icc.mpr (abs_le.mp (h i x he))
    refine le_trans ?_ (single_le_sum (f := fun j => flag (c x = i+j)) (fun _ _ => flag_nonneg _) hm)
    simp [he]
  rw [flag_false he]
  exact sum_nonneg fun _ _ => flag_nonneg _

end
end Astra.Orders
