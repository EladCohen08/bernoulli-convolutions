import Many.Certificate

/-! # A modular lower certificate for any rational contraction -/
open Finset Real
open scoped Classical
namespace Astra.Many
open Overlap (observed)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α)
  {a b : ℤ} {C : ℝ} (D : α → ℤ)

private lemma integral_word (hb : b ≠ 0) (hd : ∀ i, C * A.d i = D i) (n : ℕ) (x : Word α n) :
    ∃ z : ℤ, (b:ℝ)^n * C * val A n (a / (b:ℝ)) x = z := by
  induction n with
  | zero => exact ⟨0,by simp [val]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (fun i => x i.succ)
    refine ⟨b^(n+1)*D (x 0) + a*z,?_⟩
    have h : val A (n+1) (a / (b:ℝ)) x = A.d (x 0) + a / (b:ℝ) *
        val A n (a / (b:ℝ)) (fun i => x i.succ) := by
      unfold val term
      rw [Fin.sum_univ_succ,mul_sum]
      simp [pow_succ',mul_assoc]
    rw [h]
    push_cast
    rw [← hd,← hz,pow_succ]
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    field_simp

/-- The residue mod a^m of the scaled prefix is readable from every longer sum. -/
theorem readable_mod (hb : b ≠ 0) (hc : IsCoprime a b) (hd : ∀ i, C * A.d i = D i)
    (m : ℕ) (z : Word α m → ℤ)
    (hz : ∀ u, (b:ℝ)^m * C * val A m (a / (b:ℝ)) u = z u) :
    Readable A (a / (b:ℝ)) (fun u => z u % a^m) := by
  intro n u v x y he
  obtain ⟨i,hi⟩ := integral_word A D (a := a) hb hd n x
  obtain ⟨j,hj⟩ := integral_word A D (a := a) hb hd n y
  have hid : (b:ℝ)^n * ((z v:ℝ) - z u) = (a:ℝ)^m * ((i:ℝ) - j) := by
    rw [← hz,← hz,← hi,← hj]
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    rw [div_pow] at he
    field_simp at he
    linear_combination -(b:ℝ)^n * C * he
  change z u ≡ z v [ZMOD a^m]
  apply Int.modEq_iff_dvd.mpr
  exact (hc.pow_left.pow_right (n := n)).dvd_of_dvd_mul_left ⟨i-j,by exact_mod_cast hid⟩

theorem residue_lower (hb : b ≠ 0) (hc : IsCoprime a b) (hl : 0 < a / (b:ℝ))
    (hd : ∀ i, C * A.d i = D i) :
    observed A.p (fun i => D i % a) ≤ rate A (a / (b:ℝ)) := by
  have h := readable_mod A D hb hc hd 1 (fun u => b * D (u 0)) (by
    intro u
    simp [val,term,mul_assoc,hd])
  let r (i : α) := D i % a
  have he (u v : Word α 1) :
      b * D (u 0) % a^1 = b * D (v 0) % a^1 ↔ r (u 0) = r (v 0) := by
    rw [pow_one]
    change b * D (u 0) ≡ b * D (v 0) [ZMOD a] ↔ D (u 0) ≡ D (v 0) [ZMOD a]
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,← mul_sub]
    exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  have h1 := label_bound A hl Nat.one_pos h
  rw [Overlap.observed_congr _ _ _ he,Nat.cast_one,one_mul] at h1
  refine le_trans (le_of_eq ?_) h1
  let e : α ≃ Word α 1 := (Equiv.funUnique (Fin 1) α).symm
  unfold observed Information.mass
  rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  simp [e,r,Tensor.Law.wt,letters]
  left
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split <;> simp_all

end
end Astra.Many
#print axioms Astra.Many.residue_lower
