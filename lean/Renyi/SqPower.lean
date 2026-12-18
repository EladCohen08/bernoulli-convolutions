import Renyi.SqJensen

/-! # An even moment of the Fourier transform against an arbitrary symmetric test -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {F X : Ω → ℝ} {Q : Law Γ} {Y : Γ → ℝ} {m : ℕ} {p R r : ℝ}

def both (F : Ω → ℝ) (w : Ω × Ω) := F w.1 * F w.2
def diff (X : Ω → ℝ) (w : Ω × Ω) := X w.1 - X w.2

namespace Law
variable (P : Law Ω)

lemma both_mean (F : Ω → ℝ) : (P.prod P).E (both F) = P.E F ^ 2 := by
  rw [prod_E]
  simp only [both,mul,mul',sq]

lemma wave_diff (F X : Ω → ℝ) (t : ℝ) :
    (P.prod P).wave (both F) (diff X) t =
      P.wave F X t ^ 2 + P.E (fun x => F x * sin (t * X x)) ^ 2 := by
  rw [wave,prod_E]
  simp only [both,diff,mul_sub,cos_sub,mul_add,mul_mul_mul_comm (F _) (F _),add,mul,mul',
    wave,sq]

lemma wave_diff_nonneg (F X : Ω → ℝ) (t : ℝ) :
    0 ≤ (P.prod P).wave (both F) (diff X) t := by
  rw [P.wave_diff]; positivity

lemma power_average (hs : Sym Q Y) (hm : 0 < m) (he : Even m)
    (hf : ∀ x, 0 ≤ F x) (hp : P.E F ≤ p) (X : Ω → ℝ) :
    Q.E (fun t => |P.wave F X (Y t)|) ^ (2*m) ≤
      (p^2)^(m-1) * (Q.iid (Fin m)).E (fun t =>
        (P.prod P).wave (both F) (diff X) (∑ i, Y (t i))) := by
  let D := P.prod P
  let a := fun w => Q.E (fun t => cos (Y t * diff X w))
  have h1 : Q.E (fun t => |P.wave F X (Y t)|) ^ 2 ≤ D.E (fun w => both F w * a w) := by
    unfold a
    simp_rw [← Q.mul]
    rw [D.swap]
    exact (Q.sq_mean _).trans (Q.mono fun t => by
      rw [sq_abs]
      change _ ≤ (P.prod P).wave (both F) (diff X) (Y t)
      rw [P.wave_diff]
      exact le_add_of_nonneg_right (sq_nonneg _))
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 m).trans ?_
  have hf' (w : Ω × Ω) : 0 ≤ both F w := mul_nonneg (hf _) (hf _)
  have hp' : D.E (both F) ≤ p^2 := (P.both_mean F).trans_le
    (pow_le_pow_left₀ (P.nonneg hf) hp 2)
  refine (D.weighted_even hm he hf' hp' a).trans_eq ?_
  congr 1
  change _ = (Q.iid (Fin m)).E (fun t => D.E (fun w => both F w *
    cos ((∑ i, Y (t i))*diff X w)))
  rw [Law.swap]
  apply D.cong
  intro w
  rw [Law.mul,Law.iid_cos _ hs,card_univ,Fintype.card_fin]

lemma diff_small (hf : ∀ x, 0 ≤ F x) (hp : P.E F ≤ p) (hr : 0 ≤ r)
    (h : P.Small F X R r) :
    (P.prod P).Small (both F) (diff X) R (p*r) := by
  intro z
  rw [closeMass,prod_E]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hr)
  rw [← mul']
  apply P.mono
  intro x
  simp only [both,diff,mul_assoc]
  rw [P.mul]
  apply mul_le_mul_of_nonneg_left _ (hf x)
  refine le_trans ?_ (h (X x-z))
  exact le_of_eq (P.cong fun y => by
    rw [show X x-X y-z = -(X y-(X x-z)) by ring,abs_neg])

lemma diff_upper (hR : 1 ≤ R) (hf : ∀ x, 0 ≤ F x) (hp : P.E F ≤ p) (hr : 0 ≤ r)
    (h : P.Small F X R r) (hx : ∀ x, 0 < F x → |X x| ≤ 1/2) :
    ∑ i ∈ frame R, (P.prod P).wave (both F) (diff X) i ≤ windowC * R * (p*r) := by
  have h1 (w : Ω × Ω) (hw : 0 < both F w) : |diff X w| ≤ 1 := by
    have h2 := pos_of_mul_pos_left hw (hf w.2)
    have h3 := pos_of_mul_pos_right hw (hf w.1)
    unfold diff
    linarith [abs_sub (X w.1) (X w.2),hx w.1 h2,hx w.2 h3]
  exact Law.upper_window _ hR (fun _ => mul_nonneg (hf _) (hf _)) h1
    (fun _ => P.wave_diff_nonneg F X _) (mul_nonneg ((P.nonneg hf).trans hp) hr)
    (P.diff_small hf hp hr h) 0 _ (fun i hi => by
      rw [sub_zero]; exact (frame_mem.mp hi).trans (by linarith))

end Law
end
end Astra.Square
