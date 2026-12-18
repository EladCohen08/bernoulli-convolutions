import Renyi.SqReleaseBound

/-! # A fresh block absorbs the cost of a release, however long the delay -/
open Real Finset
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] {P Q : Law Ω} {B β r g C b A ε : ℝ}
    {X W : Ω → ℝ} {J : Finset ℕ} {n m : ℕ} {k : ℝ → ℝ}

def hit (B : ℝ) (x : ℝ) := flag (B*|x| ≤ 1/8)

structure Sieve (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (r g C : ℝ) : Prop where
  base : 64 ≤ B
  support : ∀ x, |X x| ≤ 1/512
  full : P.Full
  delays : Delays B X J
  pos : 0 < C
  ordinary : ∀ z, P.E (fun y => hit B (X y-z)) ≤ C
  now : ∀ z, exp g * P.E (fun y => flag (release P B X J r 0 y) * hit B (X y-z)) ≤ C
  later : ∀ d : ℕ, 0 < d → ∀ (x : Ω) (a : ℝ), exp g *
    (P.given (seen B X J d) x).E (fun y =>
      P.E (fun v => flag (release P B X J r d y) * hit B (B^d * X y + a + X v))) ≤ C

lemma smoothing (hb : 1 < β) (h0 : 0 < β) (hk : Function.Even k)
    (hm : 0 < m) (he : Even m) (ha : 0 < A)
    (hQ : ∀ z, ((sample h0 k n).iid (Fin m)).pr (fun x => totalIndex β n m x = z) ≤
      A * exp ((ε-log β)*n))
    (hX : Realizes β k n P X) {F : Ω → ℝ} (hf : ∀ x, 0 ≤ F x) (hf' : ∀ x, F x ≤ 1)
    (h : Q.Small F W (β^n) (exp (-b))) (hh : log (A*windowC*m) + ε*n - b ≤ -(2*m*g)) :
    exp g * Q.E (fun y => P.E (fun v => F y * hit (β^n) (W y+X v))) ≤ 2*mass β k n/β^n := by
  let f := fun y => F y * flag (|W y| ≤ 1/2)
  have hf0 (y) : 0 ≤ f y := mul_nonneg (hf _) (flag_nonneg _)
  have hf1 (y) : f y ≤ F y := mul_le_of_le_one_right (hf _) (flag_one _)
  have hsm : Q.Small f W (β^n) (1*exp (-b)) := by
    rw [one_mul]
    exact fun z => le_trans (Q.mono (fun y => mul_le_mul_of_nonneg_right
      (hf1 y) (flag_nonneg _))) (h z)
  have hx (y) (hy : 0 < f y) : |W y| ≤ 1/2 := by
    by_contra ha'
    rw [show f y = 0 by unfold f; rw [flag_false ha',mul_zero]] at hy
    exact (lt_irrefl _ hy)
  have hfl := flatten hb h0 hk hm he ha hQ hf0 (Q.le fun x => (hf1 x).trans (hf' x)) hsm hx hh
  have ht := (tail_average hb h0 hX Q W f hf0).trans
    (mul_le_mul_of_nonneg_left hfl (by have := mass_pos h0 k n; positivity))
  have hh' (y v : Ω) :
      f y * flag (β^n * |W y+X v-0| ≤ 1/8) = F y * hit (β^n) (W y+X v) := by
    rw [sub_zero,hit]
    by_cases hc : β^n * |W y+X v| ≤ 1/8
    · have hl := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hb.le (n := n))).trans hc
      have hw : |W y| ≤ 1/2 := by
        have hu := abs_sub (W y+X v) (X v)
        rw [add_sub_cancel_right] at hu
        linarith [hX.support v]
      simp only [f,flag_true hw,mul_one]
    rw [flag_false hc,mul_zero,mul_zero]
  rw [Law.closeMass,Law.prod_E,one_mul,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)] at ht
  simp_rw [hh'] at ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht]

lemma sieve_of_flat (hb : 1 < β) (h0 : 0 < β) (hk : Function.Even k) (hz : k 0 = 0)
    (hm : 0 < m) (he : Even m) (ha : 0 < A)
    (hQ : ∀ z, ((sample h0 k n).iid (Fin m)).pr (fun x => totalIndex β n m x = z) ≤
      A * exp ((ε-log β)*n))
    (hX : Realizes β k n P X) (hp : P.Full) (hB : 64 ≤ β^n)
    (hx : ∀ x, |X x| ≤ 1/512) (hJ : Delays (β^n) X J) (hr : 0 < r)
    (hr' : 35*r ≤ exp (-b)) (hg : g ≤ b)
    (hh : log (A*windowC*m) + ε*n - b ≤ -(2*m*g)) :
    Sieve P (β^n) X J r g (2*mass β k n/β^n) := by
  have h1 : 1 < β^n := by linarith
  refine ⟨hB,hx,hp,hJ,by have := mass_pos h0 k n; positivity,hX.small hb,?_,?_⟩
  · intro z
    obtain ⟨x⟩ : Nonempty Ω := by
      by_contra! h
      have he := P.total
      simp at he
    refine (mul_le_mul_of_nonneg_left (present_release P hp x h1 hr X J z)
      (exp_pos g).le).trans ?_
    rw [← mul_assoc (35:ℝ),← mul_assoc]
    have h2 := exp_le_exp.mpr (neg_le_neg hg)
    rw [Real.exp_neg g] at h2
    have he1 := mul_le_mul_of_nonneg_left (hr'.trans h2) (exp_pos g).le
    rw [mul_inv_cancel₀ (exp_pos g).ne'] at he1
    apply le_trans _ (peak_upper P hX hb hz)
    exact mul_le_of_le_one_left ((one_div_pos.mpr (pow_pos h0 n)).le.trans (peak_lower P _ X)) he1
  · intro d hd x a
    apply smoothing hb h0 hk hm he ha hQ hX (fun _ => flag_nonneg _) (fun _ => flag_one _) _ hh
    intro z
    have hw := small_release P hp x h1 hr X J d a z
    rw [threshold,ite_eq_right hd.ne',mul_one] at hw
    exact hw.trans hr'

end
end Astra.Square.Delay
