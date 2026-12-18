import Renyi.SqRealize
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # Jensen's inequality at a finite even power and cosine multiplication -/
open Real Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {m : ℕ} {p : ℝ} {F X : Ω → ℝ}

namespace Law
variable (P : Law Ω)

lemma sq_mean (f : Ω → ℝ) : P.E f ^ 2 ≤ P.E (fun x => f x ^ 2) := by
  have h := P.nonneg (fun x => sq_nonneg (f x - P.E f))
  simp only [sub_sq,mul_assoc] at h
  rw [add,sub,mul,mul',const] at h
  linarith

lemma weighted_even (hm : 0 < m) (he : Even m) (hf : ∀ x, 0 ≤ F x) (hp : P.E F ≤ p)
    (f : Ω → ℝ) :
    P.E (fun x => F x * f x) ^ m ≤ p^(m-1) * P.E (fun x => F x * (f x)^m) := by
  have h0 := P.nonneg hf
  have hn : 0 ≤ P.E (fun x => F x * (f x)^m) :=
    P.nonneg fun x => mul_nonneg (hf _) (he.pow_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hp _) hn)
  rcases h0.eq_or_lt with hz|hz
  · have hx (x : Ω) : P.w x * F x = 0 := by
      exact le_antisymm ((single_le_sum (s := univ) (f := fun y => P.w y * F y)
        (fun i _ => mul_nonneg (P.pos i) (hf i)) (mem_univ x)).trans_eq hz.symm)
        (mul_nonneg (P.pos x) (hf x))
    simp only [E,← mul_assoc,hx,zero_mul,sum_const_zero,zero_pow hm.ne',mul_zero,le_refl]
  let w := fun x => P.w x * F x / P.E F
  have hw : ∑ x, w x = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hz.ne'
  have hh := he.convexOn_pow.map_sum_le (t := univ) (p := f)
    (fun x _ => div_nonneg (mul_nonneg (P.pos x) (hf x)) hz.le) hw (fun _ _ => Set.mem_univ _)
  have heq (v : Ω → ℝ) : ∑ x, w x • v x = P.E (fun x => F x * v x) / P.E F := by
    simp only [smul_eq_mul,w,div_mul_eq_mul_div,← sum_div,E,mul_assoc]
  rw [heq,heq,div_pow,div_le_iff₀ (by positivity)] at hh
  apply hh.trans_eq
  rw [show P.E F ^ m = P.E F ^ (m-1)*P.E F by
    rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp

lemma iid_cos (hs : Sym P X) (t : ℝ) (s : Finset ι) :
    (P.iid ι).E (fun x => cos ((∑ i ∈ s, X (x i))*t)) =
      P.E (fun x => cos (X x*t)) ^ s.card := by
  have h0 : P.E (fun x => sin (X x * t)) = 0 := by
    have h := hs (fun y => sin (y*t))
    simp only [neg_mul,sin_neg,E,mul_neg,sum_neg_distrib] at h
    unfold E
    linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let g := fun x : ι → Ω => ∑ j ∈ s, X (x j)
    have he (x : ι → Ω) (y : Ω) :
        ∑ j ∈ insert i s, X (update x i y j) = g x + X y := by
      rw [sum_insert hi,update_self,add_comm]
      exact congrArg (· + X y) (sum_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])
    rw [← P.resample i,card_insert_of_notMem hi,pow_succ]
    simp only [he,add_mul,cos_add,P.sub,P.mul,h0,mul_zero,sub_zero,Law.mul']
    unfold g
    rw [ih]

end Law

lemma sample_sym {β : ℝ} {k : ℝ → ℝ} (h0 : 0 < β) (hk : Function.Even k)
    (n : ℕ) : Sym (sample h0 k n) (coord β n) := by
  intro f
  let s := frame (β^n)
  have hmem (i : ℤ) (hi : i ∈ s) : -i ∈ s := by simpa [s,frame_mem] using hi
  have he (g : ℝ → ℝ) : (sample h0 k n).E (fun i => g (coord β n i)) =
      (∑ i ∈ s, score β k n i * g i) / mass β k n :=
    grid_E (s := s) (w := score β k n) (mass_pos h0 k n) (score_pos β k n) (fun i => g i)
  rw [he (fun x => f (-x)),he f]
  congr 1
  exact sum_bij' (fun i _ => -i) (fun i _ => -i) hmem hmem
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    (fun i _ => by rw [Int.cast_neg,score_even hk])

end
end Astra.Square
