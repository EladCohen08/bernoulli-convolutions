import Overlap.Conjugate
import Overlap.Rate
import Nonunits

/-! # A pair of overlapping cylinders with disjoint finite continuations
The two words need not have equal probability. -/
open Polynomial Finset
namespace Astra.Overlap
open Information Density
noncomputable section

def Persistent (lam : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ u v : Fin m → Bool,
    |value m lam u - value m lam v| < lam^m * (1/(1-lam)) ∧
    ∀ n (x y : Fin n → Bool),
      value m lam u + lam^m * value n lam x ≠ value m lam v + lam^m * value n lam y

variable {a : ℝ} {z : ℂ}
private lemma words {t : ℝ} {v : ℂ} (h : Offset a z t v) (ha : 0 < a) :
    ∃ m : ℕ, ∃ u b : Fin m → Bool, value m a⁻¹ u - value m a⁻¹ b = (a⁻¹)^m*t := by
  induction h with
  | zero => exact ⟨0,fun _ => false,fun _ => false,by simp⟩
  | @step x w h i j hi hj ih =>
    obtain ⟨m,u,b,he⟩ := ih
    have digit (d : ℝ) (hd : d = 0 ∨ d = 1) : ∃ f, value 1 a⁻¹ f = d := by
      rcases hd with rfl|rfl
      · exact ⟨fun _ => false,by simp [value, Information.digits, dig]⟩
      · exact ⟨fun _ => true,by simp [value, Information.digits, dig]⟩
    obtain ⟨f,hf⟩ := digit i hi
    obtain ⟨g,hg⟩ := digit j hj
    refine ⟨m+1,Fin.append u f,Fin.append b g,?_⟩
    rw [append_value,append_value,hf,hg,pow_succ]
    rw [sub_eq_iff_eq_add.mp he]
    field_simp
    ring

private lemma escape (ha : 1 < a) (hint : IsIntegral ℤ a) (hz : aeval z (minpoly ℤ a) = 0)
    (hz' : 1 < ‖z‖) (n : ℕ) (x y : Fin n → Bool) {t : ℝ} {v : ℂ}
    (ho : Offset a z t v) (hv : ‖z‖/(‖z‖-1) < ‖v‖) :
    t + value n a⁻¹ x ≠ value n a⁻¹ y := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hd : 0 < ‖z‖-1 := by linarith
  induction n generalizing t v with
  | zero =>
    have ht : t ≠ 0 := by
      intro e
      obtain ⟨P,hp,hq⟩ := polynomial_of_offset ho
      have hh := (evaluation_iff hint hz P).mp (hp.trans e)
      rw [← hq,hh,norm_zero] at hv
      exact (not_lt_of_ge (by positivity)) hv
    simpa [value] using ht
  | succ n ih =>
    have hb (b : Bool) : dig b = 0 ∨ dig b = 1 := by cases b <;> simp [dig]
    have ho' := ho.step _ _ (hb (x 0)) (hb (y 0))
    have hh : ‖((dig (x 0):ℂ) - dig (y 0))‖ ≤ 1 := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact abs_dig_sub_le ..
    have hv' : ‖z‖/(‖z‖-1) < ‖z*(v+dig (x 0)-dig (y 0))‖ := by
      rw [norm_mul,add_sub_assoc]
      have hnorm := norm_sub_norm_le v (-((dig (x 0):ℂ) - dig (y 0)))
      rw [norm_neg,sub_neg_eq_add] at hnorm
      calc
        _ = ‖z‖ * (‖z‖/(‖z‖-1) - 1) := by field_simp; ring
        _ < _ := mul_lt_mul_of_pos_left (by linarith) hz0
    have he (u : Fin (n+1) → Bool) :
        value (n+1) a⁻¹ u = dig (u 0) + a⁻¹ * value n a⁻¹ (fun i => u i.succ) := by
      unfold value Information.digits
      rw [Fin.sum_univ_succ,mul_sum]
      simp [pow_succ',mul_assoc]
    intro eq
    rw [he,he] at eq
    apply ih (fun i => x i.succ) (fun i => y i.succ) ho' hv'
    have ha0 : 0 < a := by linarith
    field_simp at eq
    simp only [one_div] at eq
    linarith

/-- In the exact-overlap case there is always a persistent pair.
For a nonintegral reciprocal even the one-letter pair works. -/
theorem persistent (ha : 1 < a) (ha' : a < 2)
    (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) : Persistent a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hpos : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  by_cases hint : IsIntegral ℤ a
  · obtain ⟨z,hz,hz',hne⟩ := expanding ha hint hi hs
    obtain ⟨t,v,ho,ht,hv⟩ := conjugate_offsets ha ha' hint hz hz' hne (‖z‖/(‖z‖-1))
    obtain ⟨m,u,b,he⟩ := words ho ha0
    have hall (n : ℕ) (x y : Fin n → Bool) :
        value m a⁻¹ u + (a⁻¹)^m * value n a⁻¹ x ≠ value m a⁻¹ b + (a⁻¹)^m * value n a⁻¹ y := by
      intro h
      apply escape ha hint hz hz' n x y ho hv
      apply mul_left_cancel₀ (by positivity : (a⁻¹)^m ≠ 0)
      linarith
    refine ⟨m,?_,u,b,?_,hall⟩
    · by_contra! hn
      have e : m = 0 := by omega
      subst m
      exact hall 0 u b (by simp [value])
    · rw [he,abs_mul,abs_of_pos (by positivity : 0 < (a⁻¹)^m)]
      exact mul_lt_mul_of_pos_left ht (by positivity)
  have hd : NoOverlap a⁻¹ := noOverlap_of_inverse (by positivity) (by
    rw [inv_inv]; exact noOverlap_of_not_integral hint)
  refine ⟨1,one_pos,fun _ => true,fun _ => false,?_,?_⟩
  · simp only [value,Information.digits,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_mul,
      dig,ite_true,Bool.false_eq_true,ite_false,sub_zero,abs_one,pow_one]
    field_simp
    linarith
  · intro n x y h
    have e : value (1+n) a⁻¹ (Fin.append (fun _ => true) x) =
        value (1+n) a⁻¹ (Fin.append (fun _ => false) y) := by
      rw [append_value,append_value]; exact h
    have hi' : Function.Injective (value (1+n) a⁻¹) := value_injective hd _
    have f := congrFun (hi' e) (Fin.castAdd n (0 : Fin 1))
    simp at f

end
end Astra.Overlap
#print axioms Astra.Overlap.persistent
