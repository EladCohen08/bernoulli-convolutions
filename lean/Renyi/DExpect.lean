import Renyi.DMany

/-! # A quantitative saving for the mean weight after independent shifts -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (P : Law Ω) (X : Ω → ℤ)
    {τ K δ c A η C : ℝ} {f : ℕ → ℤ → ℝ} {L N : ℕ}

lemma Tree.credit_final (h : Tree f A η C L) (hp : P.Full) (ha : 0 ≤ A)
    (hc : 0 ≤ C) (hl : 0 < L) (hm : Compatible τ K L)
    (r : ℤ) {n : ℕ} (hn : n ≤ N) :
    (P.iid ι).E (fun x => credit P X τ K η L n x * f N (shifted X r x)) ≤ C^2 * exp (A*N) := by
  let b := C * exp (A*(↑(N-n):ℝ))
  have hb : 0 ≤ b := by unfold b; positivity
  have he (x : ι → Ω) : credit P X τ K η L n x * f N (shifted X r x) ≤
      b * (credit P X τ K η L n x * f n (shifted X r x)) := by
    rw [mul_left_comm b]
    have hx := h.extend n (N-n) (shifted X r x)
    rw [Nat.add_sub_of_le hn] at hx
    exact mul_le_mul_of_nonneg_left hx (exp_pos _).le
  refine ((P.iid ι).mono he).trans ?_
  rw [Law.mul]
  refine (mul_le_mul_of_nonneg_left (h.credit_bound P X hp ha hl hm n r) hb).trans_eq ?_
  rw [show b * (C * exp (A*n)) = C^2 * (exp (A*(↑(N-n):ℝ)) * exp (A*n)) by unfold b; ring,
    ← exp_add,← mul_add,Nat.cast_sub hn,sub_add_cancel]

omit [DecidableEq ι] in
lemma Tree.cover (h : Tree f A η C L) (hc : 0 ≤ C) (hl : 0 < L)
    (hk : 0 ≤ K) (hm : 0 < (Fintype.card ι:ℝ)) (hK : K ≤ (Fintype.card ι:ℝ)*(δ/32))
    (hn : L ≤ N) (hn' : (L:ℝ) ≤ δ/32*N) (hs : c ≤ η*(δ/16)) (he : 0 ≤ η)
    (r : ℤ) (x : ι → Ω) :
    f N (shifted X r x) ≤ shortfall P X τ δ N x * (C*exp (A*N)) +
      exp (-c*N) * ∑ i ∈ range L, credit P X τ K η L (N-L+i) x * f N (shifted X r x) := by
  have hf := h.nn N (shifted X r x)
  by_cases hx : ∀ i, δ/8*N ≤ usage P X τ N (x i)
  · obtain ⟨i,hi,hh⟩ := many_mixed P X (τ := τ) (n := N-L) hl hk hm hK
      (by rw [Nat.sub_add_cancel hn]; exact hn') x (by rw [Nat.sub_add_cancel hn]; exact hx)
    rw [Nat.sub_add_cancel hn] at hh
    have ht : 1 ≤ exp (-c*N) * credit P X τ K η L (N-L+i) x := by
      rw [credit,← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N),
        mul_le_mul_of_nonneg_left hh he]
    refine le_add_of_nonneg_of_le (mul_nonneg (shortfall_nn ..) (by positivity)) ?_
    refine (le_mul_of_one_le_left hf ht).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => credit P X τ K η L (N-L+i) x * f N (shifted X r x))
        (fun _ _ => mul_nonneg (exp_pos _).le hf) hi) (exp_pos _).le
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hh : 1 ≤ shortfall P X τ δ N x := by
    rw [← flag_true hi]
    exact single_le_sum (f := fun i => flag (usage P X τ N (x i) < δ/8*N))
      (fun _ _ => flag_nonneg _) (mem_univ i)
  exact le_add_of_le_of_nonneg ((h.cap N _).trans (le_mul_of_one_le_left (by positivity) hh))
    (mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le hf))

theorem Tree.estimate (h : Tree f A η C L) (hc : 0 ≤ C) (hl : 0 < L)
    (ha : 0 ≤ A) (he : 0 ≤ η) (hδ : c ≤ δ/4) (hs : c ≤ η*(δ/16))
    (ht : √τ ≤ δ/8) (hn : L ≤ N) (hn' : (L:ℝ) ≤ δ/32*N)
    (hp : Noise P X 2 δ N) (hk : 0 ≤ K) (hh : Compatible τ K L)
    (hm : 0 < (Fintype.card ι:ℝ)) (hK : K ≤ (Fintype.card ι:ℝ)*(δ/32))
    (r : ℤ) :
    (P.iid ι).E (fun x => f N (shifted X r x)) ≤
      (2*(Fintype.card ι:ℝ)*C + L*C^2)*exp ((A-c)*N) := by
  refine ((P.iid ι).mono (h.cover P X hc hl hk hm hK hn hn' hs he (τ := τ) r)).trans ?_
  rw [Law.add,Law.mul',Law.mul,Law.sumE]
  have h1 := (shortfall_mean (ι := ι) P X hp ht).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδ) (Nat.cast_nonneg N)))
      (by norm_num)) hm.le)
  have h2 := sum_le_card_nsmul (range L) _ (C^2 * exp (A*N)) (fun i hi =>
    h.credit_final (ι := ι) P X hp.full ha hc hl hh r (n := N-L+i) (N := N)
      (by have := mem_range.mp hi; omega))
  rw [card_range,nsmul_eq_mul] at h2
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)).trans_eq ?_
  rw [show (A-c)*N = -c*N+A*N by ring,exp_add]
  ring

end
end Astra.Dyad
