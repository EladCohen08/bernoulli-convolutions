import Renyi.YPublic
import Renyi.MFEndpoints

/-! # Recovering good powers even when some powers are Pisot -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Polynomial
variable {β : ℝ}

lemma integral_of_exceptional (h : IsPisot β ∨ IsSalem β) :
    ∃ P : ℤ[X], P.Monic ∧ P ≠ 0 ∧ aeval β P = 0 ∧
      ∀ z ∈ P.aroots ℂ, z ≠ (β : ℂ) → ‖z‖ ≤ 1 := by
  have lift {P : ℤ[X]} (hz : (β : ℂ) ∈ P.aroots ℂ) : aeval β P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval β P) = 0
    rw [← aeval_algHom_apply]
    exact (mem_aroots.mp hz).2
  rcases h with ⟨_,P,hP,hz,h⟩|⟨_,P,hP,hz,h⟩
  · exact ⟨P,h.1,hP.ne_zero,lift hz,fun z hz hne => (h.2 z hz hne).le⟩
  exact ⟨P,h.1,hP.ne_zero,lift hz,h.2.1⟩

lemma different_powers {z : ℂ} (hz : z ≠ (β:ℂ)) (hb : 1 < β) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧ z^m ≠ (β:ℂ)^m := by
  by_cases h : z^(N+1) = (β:ℂ)^(N+1)
  · refine ⟨N+2,by omega,by omega,?_⟩
    rw [pow_succ,pow_succ (β:ℂ),h]
    exact fun e => hz (mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (zero_lt_one.trans hb).ne')) e)
  exact ⟨N+1,by omega,by omega,h⟩

lemma good_powers (hb : 1 < β) (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧ ¬ (IsPisot (β^m) ∨ IsSalem (β^m)) := by
  by_cases hi : IsIntegral ℤ β
  · obtain ⟨z,hz,hz',hn⟩ := Overlap.expanding hb hi hp hs
    obtain ⟨m,hm,hm',he⟩ := different_powers hn hb N
    refine ⟨m,hm,hm',fun h => ?_⟩
    obtain ⟨P,_,hP,hβ,hz''⟩ := integral_of_exceptional h
    have h0 := Overlap.evaluation_iff hi hz (P.comp (X^m))
    rw [aeval_comp,aeval_comp,aeval_X_pow,aeval_X_pow] at h0
    have h1 : ‖z^m‖ ≤ 1 := hz'' _ (mem_aroots.mpr ⟨hP,h0.mp hβ⟩) (by
      rwa [Complex.ofReal_pow])
    rw [norm_pow] at h1
    exact (one_lt_pow₀ hz' hm'.ne').not_ge h1
  refine ⟨N+1,by omega,by omega,fun h => ?_⟩
  obtain ⟨P,hm,_,he,_⟩ := integral_of_exceptional h
  exact hi (IsIntegral.of_pow (n := N+1) (by omega) ⟨P,hm,he⟩)

end
end Astra.Scenery
