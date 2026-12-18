import Renyi.WCross

/-! # The counting estimate and entropy force a uniform bound on atom weights -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β K : ℝ} {m : ℕ}
namespace Size
variable (h : Size A β K)
include h

lemma premium_growth {y : Word α m} (hy : 16*K ≤ excess A β m y) (n k : ℕ) :
    premium A β K n (m+k) + (wordLaw A m).w y * (K/2) ≤
      premium A β K (n+m) k := by
  have ht := (wordLaw A n).mono (fun x => h.crossing hy x k)
  rw [Law.add,Law.mul,Law.sub,Law.sub,Law.const,Law.div,Law.div] at ht
  unfold premium
  rw [append_E A n m]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ((wordLaw A m).pos y))) ht
  linarith [h.positive n (m+k),h.inverse n]

theorem no_heavy (y : Word α m) : excess A β m y < 16*K := by
  by_contra! hy
  let d := (wordLaw A m).w y * (K/2)
  have hd : 0 < d := mul_pos (Many.positive ..) (half_pos h.pos)
  have it (j : ℕ) (n : ℕ) : premium A β K n (m*j) + j*d ≤ 2*K := by
    induction j generalizing n with
    | zero => simpa using h.premium_le n 0
    | succ j ih =>
      rw [Nat.mul_succ,Nat.add_comm (m*j) m,Nat.cast_succ]
      have ht : premium A β K n (m+m*j) + d ≤ premium A β K (n+m) (m*j) :=
        h.premium_growth hy n (m*j)
      linarith only [ht,ih (n+m)]
  obtain ⟨j,hj⟩ := exists_nat_gt (2*K/d)
  have h0 : 0 ≤ premium A β K 0 (m*j) := Law.nonneg _ fun _ => le_max_right ..
  linarith [it j 0,(div_lt_iff₀ hd).mp hj]

theorem peak {n : ℕ} {z : ℝ} (hz : z ∈ Renyi.atoms A β⁻¹ n) :
    β^n * Renyi.weight A β⁻¹ n z ≤ exp (16*K) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  have hb := zero_lt_one.trans h.base
  rw [Renyi.weight_at,← log_le_iff_le_exp (mul_pos (pow_pos hb n) (Many.prob_pos ..)),
    log_mul (by positivity) (Many.prob_pos ..).ne',log_pow,add_comm]
  exact (h.no_heavy x).le

end Size

end
end Astra.Spacing
