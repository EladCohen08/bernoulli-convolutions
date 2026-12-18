import Renyi.OInterp

/-! # Quantitative strictness of Young's inequality for the prefix observation -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α Ω : Type} [Fintype α] [Fintype Ω]
    {P : Law Ω} {X : Ω → ℤ} {β q g δ a U : ℝ} {n r : ℕ} {A : Alphabet α}

lemma Budget.blur_bound {b : ℝ} {f : ℤ → ℝ} (h : Budget q f b)
    (hq : 1 < q) (hf : ∀ i, 0 ≤ f i) (P : Law Ω) (X : Ω → ℤ) :
    Budget q (blur P X f) b := by
  have hh (x) (_ : x ∈ univ) : Budget q (fun i => f (i-X x)) b :=
    h.reindex (fun _ _ e => sub_left_inj.mp e)
  have he := blend hq.le (fun x _ => P.pos x) (fun _ _ _ => hf _) hh
  rw [P.total,one_rpow,one_mul] at he
  exact he

def tariff (q U a : ℝ) := 4/U^(q-1) + (4*U*mid q)^2 * exp (-a)

lemma paid (hq : 1 < q) (hu : 0 < U) (hh : Dispersed A β q δ g (2^r) n)
    (hp : P.Full) (hx : ∀ x, |(X x:ℝ)| ≤ β^n/2) (ha : ∀ v, hist P X v ≤ exp (-δ*n)) :
    Budget q (blur P X (hist (wordLaw A n) (bin A β n)))
      (coarse A β q n * tariff q U (g/2^r*n)) := by
  intro s
  let f := hist (wordLaw A n) (bin A β n)
  have hb : ∑ i ∈ s, P.E (fun x => f (i-X x)^q) ≤ coarse A β q n := by
    rw [← P.sumE]
    apply P.le
    intro x
    exact (en_budget (wordLaw A n) (bin A β n) (by linarith : 0 < q)).reindex
      (c := fun i => i-X x) (fun _ _ e => sub_left_inj.mp e) s
  have ht := square_blur A hq hh hp hx ha s
  have he (i) : (blur P X f i)^q ≤ (4/U^(q-1))*P.E (fun x => f (i-X x)^q) +
      (4*U*mid q)^2 * (blur P X (root A β q n) i)^2 :=
    interpolate P hq hu (f := fun x => f (i-X x)) (fun _ => hist_nn ..)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _))).trans_eq ?_
  rw [tariff,neg_mul]; ring

lemma cheap (hq : 1 < q) (hg : 0 < g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      tariff q (exp (g/4*n)) (g*n) ≤ exp (-c*n) := by
  let c := min (g/4) (g/8*(q-1))
  have hc : 0 < c := lt_min (by positivity) (by have := sub_pos.mpr hq; positivity)
  let K := 4+(4*mid q)^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_slope hc (log K)] with n hn
  have he1 : 4/exp (g/4*n)^(q-1) ≤ 4*exp (-2*c*n) := by
    rw [div_eq_mul_inv,rpow_def_of_pos (exp_pos _),log_exp,← exp_neg]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ g/8*(q-1) from min_le_right ..)
      (Nat.cast_nonneg n)]
  have he2 : (4*exp (g/4*n)*mid q)^2 * exp (-(g*n)) ≤ (4*mid q)^2 * exp (-2*c*n) := by
    rw [mul_right_comm, mul_pow, mul_assoc, sq (exp _),← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (show c ≤ g/4 from min_le_left ..) (Nat.cast_nonneg n)]
  refine (add_le_add he1 he2).trans ?_
  rw [← add_mul,← log_le_log_iff (mul_pos hk (exp_pos _)) (exp_pos _),
    log_mul hk.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith

def Young (A : Alphabet α) (β q δ c : ℝ) (n : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ), P.Full →
    (∀ x, |(X x:ℝ)| ≤ β^n/2) → (∀ v, hist P X v ≤ exp (-δ*n)) →
    Budget q (blur P X (hist (wordLaw A n) (bin A β n))) (coarse A β q n * exp (-c*n))

theorem Slope.young (h : Slope A β q a) (hb : 1 < β) (hq : 1 < q)
    (hl : a < (q-1)*log β) (hδ : 0 < δ) :
    ∃ (c : ℝ) (L : ℕ), 0 < c ∧ 0 < L ∧ ∀ᶠ k in atTop, Young A β q δ c (L*(k+1)) := by
  obtain ⟨g,L,r,hg,hL,hh⟩ := h.disperse hb hq hl hδ
  obtain ⟨c,hc,he⟩ := cheap hq (by positivity : 0 < g/2^r)
  have ht : Tendsto (fun k : ℕ => L*(k+1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hL)) tendsto_id
  refine ⟨c,L,hc,hL,?_⟩
  filter_upwards [hh,ht.eventually he] with k hu he'
  intro Ω _ P X hp hx ha
  exact (paid hq (exp_pos _) hu hp hx ha).weaken
    (mul_le_mul_of_nonneg_left he' (coarse_pos ..).le)

end
end Astra.Orders
#print axioms Astra.Orders.Slope.young
