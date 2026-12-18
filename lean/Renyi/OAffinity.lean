import Renyi.OBranches

/-! # One-step contraction of Hellinger affinity -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α I : Type} [Fintype α] {A : Alphabet α} {β q r b : ℝ}
    {m n j : ℕ} {u : ℤ} {s : Finset ℤ} {W : ℕ → ℤ → ℝ}

def affinity (s : Finset I) (f g : I → ℝ) := ∑ i ∈ s, √(f i) * √(g i)

lemma affinity_le {s : Finset I} {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a b : ℝ} (ha : ∑ i ∈ s, f i ≤ a) (hb : ∑ i ∈ s, g i ≤ b) :
    affinity s f g ≤ √a * √b :=
  (Real.sum_sqrt_mul_sqrt_le s hf hg).trans (mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt hb)
    (sqrt_nonneg _) (sqrt_nonneg _))

lemma affinity_block {s : Finset I} {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a c e t M N : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N) (he : 0 ≤ e)
    (ha : ∑ i ∈ s, f i ≤ M*(a*c)) (ht : ∑ i ∈ s, g i ≤ fee*t*N)
    (hc : c*t ≤ b) (hea : e = a*fee) :
    affinity s f g ≤ √e * √b * (√M * √N) := by
  refine (affinity_le hf hg ha ht).trans ?_
  rw [← sqrt_mul ((sum_nonneg fun i _ => hf i).trans ha),← sqrt_mul he,← sqrt_mul hm,
    ← sqrt_mul' _ (mul_nonneg hm hn)]
  apply sqrt_le_sqrt
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc he)
    (mul_nonneg hm hn))
  rw [hea]; ring

def ticketC (q : ℝ) := √((13:ℝ)^q * fee) + √(9*fee)

lemma ticketC_pos (q : ℝ) : 0 < ticketC q := by
  unfold ticketC
  have := fee_pos
  positivity

lemma Flow.local_affinity (h : Flow (β^n) r W) (hb : 1 < β)
    (hn : 4 ≤ β^n) (hr : 0 ≤ r) (hq : 1 < q)
    (hz : coarse A β q n ≤ b) (hd : cut (β^n) r ^ (q-1) * exp (5*r) ≤ b)
    (hs : ∀ v ∈ s, child β n u v) (m j : ℕ) :
    affinity s (fun v => near A β (m+n) v ^ q) (W (j+1)) ≤
      ticketC q * √b * (√(near A β m u ^ q) * √(W j u)) := by
  let good := fun v => cut (β^n) r * near A β m u < near A β (m+n) v
  have h1 (v) (hv : v ∈ s.filter good) := hs v (mem_filter.mp hv).1
  have h2 (v) (hv : v ∈ s.filter fun v => ¬good v) := hs v (mem_filter.mp hv).1
  have hf (v) : 0 ≤ near A β (m+n) v ^ q := rpow_nonneg (near_nn ..) _
  have hm : 0 ≤ near A β m u ^ q := rpow_nonneg (near_nn ..) _
  have ha := child_en A hb hq (m := m) hn h1
  have ht := h.heavy (A := A) (m := m) hb hn h1 (fun v hv => (mem_filter.mp hv).2) j
  have h0 := fee_pos
  have he := affinity_block hf (h.nn _) hm (h.nn j u)
    (show 0 ≤ (13:ℝ)^q * fee by positivity) ha (t := 1) (by simpa only [mul_one] using ht)
    ((mul_one _).trans_le hz) rfl
  have ha' := light_en (A := A) (m := m) (r := r) hb hn hq h2
    (fun v hv => le_of_not_gt (mem_filter.mp hv).2)
  have ht' := h.all (by linarith) hr h2 j
  have he' := affinity_block hf (h.nn _) hm (h.nn j u)
    (show 0 ≤ 9 * fee by positivity) ha' ht' hd rfl
  unfold affinity ticketC
  rw [← sum_filter_add_sum_filter_not s good,add_mul,add_mul]
  exact add_le_add he he'

end
end Astra.Orders
