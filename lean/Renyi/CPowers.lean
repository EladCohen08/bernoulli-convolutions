import Overlap.Conjugate

/-! # At least one of two consecutive powers retains the Mahler gap -/
open Polynomial
namespace Astra.Regularity

def Escapes (a : ℝ) := ¬ IsPisot a ∧ ¬ IsSalem a

variable {a : ℝ} {n : ℕ}

private lemma obstruction (hn : 0 < n) (h : ¬ Escapes (a^n)) :
    IsIntegral ℤ a ∧ ∀ z : ℂ, aeval z (minpoly ℤ a) = 0 → 1 < ‖z‖ →
      z^n = (a:ℂ)^n := by
  have ht : ∃ P : ℤ[X], Irreducible P ∧ (↑(a^n):ℂ) ∈ P.aroots ℂ ∧ P.Monic ∧
      ∀ z ∈ P.aroots ℂ, z ≠ (↑(a^n):ℂ) → ‖z‖ ≤ 1 := by
    by_cases hp : IsPisot (a^n)
    · obtain ⟨_,P,hi,hr,hm,hb⟩ := hp
      exact ⟨P,hi,hr,hm,fun z hz he => (hb z hz he).le⟩
    obtain ⟨_,P,hi,hr,hm,hb,_⟩ := of_not_not (fun he => h ⟨hp,he⟩ : ¬ ¬IsSalem (a^n))
    exact ⟨P,hi,hr,hm,hb⟩
  obtain ⟨P,hi,hr,hm,hb⟩ := ht
  have he : aeval (a^n) P = 0 := by
    have ht := (mem_aroots.mp hr).2
    change aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) (a^n)) P = 0 at ht
    rw [aeval_algHom_apply] at ht
    exact Complex.ofReal_eq_zero.mp ht
  have hI : IsIntegral ℤ a := IsIntegral.of_pow hn ⟨P,hm,he⟩
  refine ⟨hI,fun z hz hl => ?_⟩
  have hp : aeval (z^n) P = 0 := by
    have hh := (Overlap.evaluation_iff hI hz (P.comp (X^n))).mp (by simp [aeval_comp,he])
    simpa [aeval_comp] using hh
  rw [← Complex.ofReal_pow]
  by_contra ne
  have hle := hb (z^n) (mem_aroots.mpr ⟨hi.ne_zero,hp⟩) ne
  rw [norm_pow] at hle
  exact (one_lt_pow₀ hl hn.ne').not_ge hle

theorem Escapes.consecutive (h : Escapes a) (ha : 1 < a) (hn : 0 < n) :
    Escapes (a^n) ∨ Escapes (a^(n+1)) := by
  by_contra! bad
  obtain ⟨hi,h1⟩ := obstruction hn bad.1
  obtain ⟨z,hz,hu,hne⟩ := Overlap.expanding ha hi h.1 h.2
  have h2 := (obstruction (Nat.succ_pos n) bad.2).2 z hz hu
  rw [pow_succ,pow_succ,h1 z hz hu] at h2
  have h0 : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ha))
  exact hne (mul_left_cancel₀ (pow_ne_zero n h0) h2)

end Astra.Regularity
#print axioms Astra.Regularity.Escapes.consecutive
