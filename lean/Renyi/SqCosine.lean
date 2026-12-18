import Renyi.SqZero

/-! # The addition estimate for the logarithm of a positive cosine transform -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type} [Fintype Ω]

namespace Law
variable (P : Law Ω)

lemma cauchy (f g : Ω → ℝ) :
    P.E (fun x => f x * g x) ^ 2 ≤ P.E (fun x => f x ^ 2) * P.E (fun x => g x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => √(P.w x)*f x) (fun x => √(P.w x)*g x)
  simp only [mul_pow,Real.sq_sqrt (P.pos _),mul_mul_mul_comm (√(P.w _)) _ (√(P.w _)),
    ← sq (√(P.w _))] at h
  exact h

def trig (X : Ω → ℝ) (t : ℝ) := P.E (fun x => cos (t*X x))

lemma trig_one (X : Ω → ℝ) (t : ℝ) : P.trig X t ≤ 1 := P.le fun _ => cos_le_one _

lemma sin_cost (X : Ω → ℝ) (t : ℝ) :
    P.E (fun x => sin (t*X x)^2) ≤ 2*(1-P.trig X t) := by
  have hh (z : ℝ) : sin z^2 ≤ 2*(1-cos z) := by
    nlinarith [sin_sq_add_cos_sq z,sq_nonneg (1-cos z)]
  have he := P.mono (fun x => hh (t * X x))
  rw [mul,sub,const] at he
  exact he

lemma trig_near_mul (X : Ω → ℝ) (x y : ℝ)
    (hx : 0 ≤ P.trig X x) (hy : 0 ≤ P.trig X y) :
    (P.trig X x * P.trig X y)^2 - P.trig X (x+y) * P.trig X (x-y) ≤
      6 * (1-P.trig X x) * (1-P.trig X y) := by
  let c := fun t i => cos (t*X i)
  let s := fun t i => sin (t*X i)
  let a := P.E (fun i => c x i * c y i)
  let b := P.E (fun i => s x i * s y i)
  have he : P.trig X (x+y) = a-b := by
    simp only [trig,add_mul,cos_add,sub]; rfl
  have he' : P.trig X (x-y) = a+b := by
    simp only [trig,sub_mul,cos_sub,add]; rfl
  have h1 : b^2 ≤ 4*(1-P.trig X x)*(1-P.trig X y) := by
    have h := mul_le_mul (P.sin_cost X x) (P.sin_cost X y)
      (P.nonneg fun _ => sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr (P.trig_one X x)))
    exact (P.cauchy (s x) (s y)).trans (by unfold s; linarith only [h])
  have h2 : a ≥ P.trig X x + P.trig X y - 1 := by
    have h := P.nonneg (fun i => mul_nonneg
      (sub_nonneg.mpr (cos_le_one (x*X i))) (sub_nonneg.mpr (cos_le_one (y*X i))))
    simp only [sub_mul,mul_sub,one_mul,mul_one,P.sub,const] at h
    unfold a c trig
    linarith only [h]
  let u := P.trig X x * P.trig X y
  have hu : 0 ≤ u := mul_nonneg hx hy
  have hu1 : u ≤ 1 := (mul_le_of_le_one_left hy (P.trig_one X x)).trans (P.trig_one X y)
  have hd : u-a ≤ (1-P.trig X x)*(1-P.trig X y) := by unfold u; linarith
  have hh := mul_le_mul hd hu1 hu (mul_nonneg (sub_nonneg.mpr (P.trig_one X x))
    (sub_nonneg.mpr (P.trig_one X y)))
  rw [he,he']
  change u^2 - _ ≤ _
  linarith only [h1,hh,sq_nonneg (u-a)]

end Law

lemma minus_log_ge {x : ℝ} (h : 0 < x) : 1-x ≤ -log x := by
  linarith [log_le_sub_one_of_pos h]

lemma log_error {x y d : ℝ} (hx : 0 < x) (hy : d ≤ y) (hd : 0 < d)
    {M : ℝ} (hM : 0 ≤ M) (h : x-y ≤ M) : log x - log y ≤ M/d := by
  have hy' := hd.trans_le hy
  rw [← log_div hx.ne' hy'.ne']
  refine (log_le_sub_one_of_pos (div_pos hx hy')).trans ?_
  rw [div_sub_one hy'.ne']
  exact (div_le_div_of_nonneg_right h hy'.le).trans (div_le_div_of_nonneg_left hM hd hy)

lemma trig_cost (P : Law Ω) (X : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ t, δ ≤ P.trig X t) :
    AddCost (fun x => -log (P.trig X x)) (3/δ^2) := by
  intro x y
  have hp (t) := hδ.trans_le (hl t)
  have hm := P.trig_near_mul X x y (hp _).le (hp _).le
  have hn (t) := sub_nonneg.mpr (P.trig_one X t)
  have hd := mul_le_mul (minus_log_ge (hp x)) (minus_log_ge (hp y)) (hn y)
    ((hn x).trans (minus_log_ge (hp x)))
  have he : δ^2 ≤ P.trig X (x+y) * P.trig X (x-y) := by
    rw [sq]
    exact mul_le_mul (hl _) (hl _) hδ.le (hp _).le
  have hu := log_error (pow_pos (mul_pos (hp x) (hp y)) 2) he (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (hn x)) (hn y)) hm
  rw [log_pow,log_mul (hp _).ne' (hp _).ne',log_mul (hp _).ne' (hp _).ne'] at hu
  push_cast at hu
  field_simp at hu ⊢
  linarith only [hd,hu]

end
end Astra.Square
