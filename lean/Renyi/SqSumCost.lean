import Renyi.SqAdd

/-! # Cost of summing symmetric independent frequencies -/
open Real Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {k : ℝ → ℝ} {P : Law Ω} {X : Ω → ℝ} {A D δ : ℝ}

def Sym (P : Law Ω) (X : Ω → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, P.E (fun x => f (-X x)) = P.E (fun x => f (X x))

def AddCost (k : ℝ → ℝ) (D : ℝ) :=
  ∀ x y, k (x + y) + k (x - y) ≤ 2 * (k x + k y + D * k x * k y)

lemma Sym.scale (h : Sym P X) (t : ℝ) : Sym P (fun x => t * X x) := by
  intro f
  simpa only [mul_neg] using h (fun y => f (t*y))

lemma add_symmetric (h : Sym P X) (hk : AddCost k D) (z : ℝ) :
    P.E (fun x => k (z + X x)) ≤ k z + P.E (fun x => k (X x)) +
      D * k z * P.E (fun x => k (X x)) := by
  have ht := P.mono (fun x => hk z (X x))
  rw [P.add,P.mul,P.add,P.add,P.const,P.mul (D*k z)] at ht
  have he : P.E (fun x => k (z-X x)) = P.E (fun x => k (z+X x)) := by
    simpa only [sub_eq_add_neg] using h (fun y => k (z+y))
  rw [he] at ht
  linarith only [ht]

lemma sum_step (hs : Sym P X) (hk : AddCost k D)
    {s : Finset ι} {i : ι} (hi : i ∉ s) :
    (P.iid ι).E (fun x => k (∑ j ∈ insert i s, X (x j))) ≤
      (1 + D * P.E (fun x => k (X x))) *
        (P.iid ι).E (fun x => k (∑ j ∈ s, X (x j))) + P.E (fun x => k (X x)) := by
  let g := fun x : ι → Ω => ∑ j ∈ s, X (x j)
  have he (x : ι → Ω) (y : Ω) :
      ∑ j ∈ insert i s, X (update x i y j) = g x + X y := by
    rw [sum_insert hi,update_self,add_comm]
    exact congrArg (· + X y) (sum_congr rfl fun j hj => by
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])
  rw [← P.resample i]
  simp_rw [he]
  refine ((P.iid ι).mono fun x => add_symmetric hs hk (g x)).trans ?_
  rw [Law.add,Law.add,Law.const,Law.mul',Law.mul]
  change (_ + _ + _ * _) ≤ (1 + _) * (P.iid ι).E (fun x => k (g x)) + _
  exact le_of_eq (by ring)

private lemma accumulate {s u D A : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ s)
    (hd : 0 ≤ D) (hδ : 2*D*s ≤ 1)
    (h : u ≤ (1 + 2 * D * s) * s) :
    (1+D*A)*u + A ≤ (1+2*D*(s+A))*(s+A) := by
  have h1 : u ≤ 2*s := h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hδ hs])
  linarith only [h,mul_le_mul_of_nonneg_left h1 (mul_nonneg hd ha),
    mul_nonneg hd (sq_nonneg A),mul_nonneg (mul_nonneg hd ha) hs]

lemma sum_cost (hs : Sym P X) (hk : AddCost k D) (hd : 0 < D)
    (h0 : k 0 = 0) (hn : ∀ x, 0 ≤ k x) (s : Finset ι)
    (hδ : (s.card:ℝ) * P.E (fun x => k (X x)) ≤ δ) (ht : 2*D*δ ≤ 1) :
    (P.iid ι).E (fun x => k (∑ j ∈ s, X (x j))) ≤
      (1+2*D*δ) * (s.card * P.E (fun x => k (X x))) := by
  let u := P.E (fun x => k (X x))
  have hu : 0 ≤ u := P.nonneg fun _ => hn _
  have h : ∀ t : Finset ι, t.card * u ≤ δ →
      (P.iid ι).E (fun x => k (∑ j ∈ t, X (x j))) ≤
      (1+2*D*(t.card*u)) * (t.card*u) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [h0]
    | @insert i t hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      intro ht'
      have ht'' : t.card * u ≤ δ := by linarith
      apply (sum_step hs hk hi).trans
      exact accumulate hu (by positivity) hd.le
        ((mul_le_mul_of_nonneg_left ht'' (by positivity)).trans ht) (ih ht'')
  apply (h s hδ).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ
    (by positivity))) (mul_nonneg (Nat.cast_nonneg _) hu)

def out {ι : Type} [Fintype ι] (β : ℝ) (X : Ω → ℝ) (n : ℕ) (x : ι → Ω) :=
  ∑ i, steps β X n (x i)

def charge (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (y : ℝ) := ∑ i ∈ range n, k (β⁻¹^i*y)
lemma charge_steps {β : ℝ} (hb : 0 < β) (k : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    charge β k n (β^n*x) = ∑ i ∈ range n, k (β^(i+1)*x) := by
  unfold charge
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hn : i < n := mem_range.mp hi
  rw [← mul_assoc,inv_pow,mul_comm _ (β^n),← pow_sub₀ β hb.ne' (by omega : n - 1 - i ≤ n)]
  rw [show n - (n - 1 - i) = i+1 by omega]

lemma sum_charge {β : ℝ} (hb : 1 < β)
    (hs : Sym P X) (hk : AddCost k D) (hd : 0 < D) (h0 : k 0 = 0) (hn : ∀ x, 0 ≤ k x)
    (n : ℕ) (hδ : ∀ j ≤ n, Fintype.card ι * P.E (costs k β X j) ≤ δ)
    (ht : 2*D*δ ≤ 1) :
    (P.iid ι).E (fun x => charge β k n (out β X n x)) ≤
      (1+2*D*δ) * (Fintype.card ι * W P (costs k β X) (n+1)) := by
  have hβ : 0 < β := by linarith
  have he (x : ι → Ω) : charge β k n (out β X n x) =
      ∑ j ∈ range n, k (∑ i, steps β X (j+1) (x i)) := by
    unfold out steps
    simp_rw [← mul_sum]
    exact charge_steps hβ k n _
  simp_rw [he]
  rw [Law.sumE]
  have h1 (j : ℕ) (hj : j ∈ range n) :
      (P.iid ι).E (fun x => k (∑ i, steps β X (j+1) (x i))) ≤
      (1+2*D*δ) * (Fintype.card ι * P.E (costs k β X (j+1))) := by
    unfold costs steps
    simpa only [card_univ] using sum_cost (hs.scale (β^(j+1))) hk hd h0 hn
      (univ : Finset ι) (by rw [card_univ]; exact hδ _ (mem_range.mp hj)) ht
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum,← mul_sum,W,sum_range_succ']
  have hδ' : 0 ≤ δ := le_trans (mul_nonneg (Nat.cast_nonneg _) (P.nonneg fun _ => hn _))
    (hδ 0 (Nat.zero_le _))
  gcongr
  exact le_add_of_nonneg_right (P.nonneg fun _ => hn _)

end
end Astra.Square
