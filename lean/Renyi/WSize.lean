import Renyi.GAll

/-! # Bounding prefix likelihoods from entropy and a counting estimate -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (β : ℝ)

def excess (n : ℕ) (x : Word α n) := log (prob A β⁻¹ n x) + n * log β

structure Size (K : ℝ) : Prop where
  base : 1 < β
  pos : 0 < K
  count : ∀ n, ((Renyi.atoms A β⁻¹ n).card : ℝ) ≤ K * β^n
  rate : log β ≤ Many.rate A β⁻¹

lemma excess_append {m n : ℕ} (x : Word α m) (y : Word α n) :
    excess A β m x + excess A β n y ≤ excess A β (m+n) (Fin.append x y) := by
  have h := log_le_log (mul_pos (Many.prob_pos A β⁻¹ m x) (Many.prob_pos A β⁻¹ n y))
    (Many.prob_append A β⁻¹ x y)
  rw [log_mul (Many.prob_pos ..).ne' (Many.prob_pos ..).ne'] at h
  unfold excess
  rw [Nat.cast_add]
  linarith

namespace Size
variable {A β} {K : ℝ} (h : Size A β K)
include h

lemma mean (n : ℕ) : (wordLaw A n).E (excess A β n) ≤ 0 := by
  have he : (wordLaw A n).E (fun x => log (prob A β⁻¹ n x)) = -Many.entropy A β⁻¹ n := by
    simp only [Law.E,Many.entropy,Overlap.observed,mul_neg,sum_neg_distrib,neg_neg]
    rfl
  unfold excess
  rw [Law.add,he,Law.const]
  linarith [mul_le_mul_of_nonneg_left h.rate (Nat.cast_nonneg (α := ℝ) n),
    Many.rate_le A β⁻¹ n]

lemma inverse (n : ℕ) :
    (wordLaw A n).E (fun x => exp (-excess A β n x)) ≤ K := by
  let p := Renyi.weight A β⁻¹ n
  have hb : 0 < β := zero_lt_one.trans h.base
  have hp (a) (ha : a ∈ Renyi.atoms A β⁻¹ n) :
      p a * exp (-(log (p a) + n*log β)) = (β^n)⁻¹ := by
    have ht : 0 < p a := Renyi.weight_pos _ _ ha
    rw [exp_neg,exp_add,exp_log ht,exp_nat_mul,exp_log hb,mul_inv,mul_inv_cancel_left₀ ht.ne']
  change ∑ x, (Many.letters A n).wt x *
    exp (-(log (p (val A n β⁻¹ x)) + n*log β)) ≤ K
  rw [← Renyi.grouped A β⁻¹ n (fun a => exp (-(log (p a)+n*log β)))]
  rw [sum_congr rfl hp,sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact h.count n

lemma floor_mean (n : ℕ) : -K ≤ (wordLaw A n).E (excess A β n) := by
  have ht := (wordLaw A n).nonneg (f := fun x => excess A β n x + exp (-excess A β n x))
    (fun x => by linarith [add_one_le_exp (-excess A β n x)])
  rw [Law.add] at ht
  linarith [h.inverse n]

end Size

end
end Astra.Spacing
