import Renyi.SqPrefix

/-! # A strict mass gain when the random prefix has small fine-scale concentrations -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β ε η d A : ℝ} {k : ℝ → ℝ} {n N R m : ℕ}
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {Q : Law Γ}
variable {X : Ω → ℝ} {Y : Γ → ℝ}

def FineAt (β : ℝ) (n R : ℕ) (η : ℝ) (P : Law Ω) (X : Ω → ℝ) :=
  ∀ w, β^n*smallPr P X (β^(n+R*n)) w ≤ exp (-(η*n))

def Fine (β : ℝ) (k : ℝ → ℝ) :=
  ∃ (R : ℕ) (η : ℝ), 0 < η ∧ ∃ᶠ n : ℕ in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Law Ω) (X : Ω → ℝ),
      Realizes β k n P X ∧ (∀ x, |X x| + β⁻¹^n * (1/8) ≤ 1/8) ∧ FineAt β n R η P X

lemma fine_finer (hb : 1 < β) (h : FineAt β n R η P X) (he : R*n ≤ N)
    (hz : k 0 = 0) (w : ℝ) :
    smallPr P X (β^(n+N)) w ≤ (2*mass β k n / β^n) * exp (-(η*n)) := by
  have h0 : 0 < β := by linarith
  have hm : 1 ≤ 2*mass β k n := by linarith [mass_one h0 hz n]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (smallPr ..)]
  refine le_trans ?_ ((h w).trans (le_mul_of_one_le_left (exp_pos _).le hm))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact P.mono fun x => flag_mono fun e => le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le (Nat.add_le_add_left he n))
      (abs_nonneg _)) e

lemma splice_gain (hb : 1 < β) (h0 : 0 < β) (hk : Function.Even k) (hz : k 0 = 0)
    (hx : Realizes β k n P X) (hy : Realizes β k N Q Y)
    (h : FineAt β n R η P X) (he : R*n ≤ N)
    (hm : 0 < m) (hm' : Even m) (ha : 0 < A)
    (hQ : ∀ z, ((sample h0 k N).iid (Fin m)).pr (fun x => totalIndex β N m x = z) ≤
      A * exp ((ε-log β)*N))
    (hh : log (A*windowC*m) + ε*N - η*n ≤ -(2*m*(d*n))) (z : ℝ) :
    smallPr (P.prod Q) (splice β n X Y) (β^(n+N)) z ≤
      (4 * mass β k n * mass β k N * exp (-(d*n))) / β^(n+N) := by
  let W := magnify β n X z
  have hf := flatten hb h0 hk hm hm' ha hQ (fun x => flag_nonneg _) (gateF_mass hx hb z)
    (gateF_small h0 z (fine_finer hb h he hz)) (gateF_support W) hh
  have ht := tail_average hb h0 hy P W (gateF W) (fun _ => flag_nonneg _)
  have hu := ht.trans (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (by norm_num) (mass_pos h0 k N).le))
  rw [gateF_splice hb hy,pow_add,le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hu (pow_pos h0 n).le
  rw [mul_left_comm (β^n) (2 * mass β k N),← mul_assoc (β^n) (_ / β^n),
    mul_div_cancel₀ _ (by positivity)] at h1
  unfold W at h1
  linarith only [h1]

lemma mass_gain (hb : 1 < β) (h0 : 0 < β) (hk : Function.Even k) (hz : k 0 = 0)
    (hx : Realizes β k n P X) (hy : Realizes β k N Q Y)
    (hx' : ∀ x, |X x| + β⁻¹^n * (1/8) ≤ 1/8)
    (h : FineAt β n R η P X) (he : R*n ≤ N)
    (hm : 0 < m) (hm' : Even m) (ha : 0 < A)
    (hQ : ∀ z, ((sample h0 k N).iid (Fin m)).pr (fun x => totalIndex β N m x = z) ≤
      A * exp ((ε-log β)*N))
    (hh : log (A*windowC*m) + ε*N - η*n ≤ -(2*m*(d*n))) :
    mass β k (n+N) ≤ (4*windowC) * mass β k n * mass β k N * exp (-(d*n)) := by
  have hs (x y) : |X x + β⁻¹^n*Y y| ≤ 1/8 := by
    refine (abs_add_le _ _).trans (le_trans ?_ (hx' x))
    rw [abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^n)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy.support y) (by positivity))
  have h1 := mass_pos h0 k n
  have h2 := mass_pos h0 k N
  refine ((hx.join hy hs).upper_mass hb (by positivity)
    (splice_gain hb h0 hk hz hx hy h he hm hm' ha hQ hh)).trans_eq ?_
  rw [mul_assoc windowC,mul_div_cancel₀ _ (by positivity)]
  ring

end
end Astra.Square
