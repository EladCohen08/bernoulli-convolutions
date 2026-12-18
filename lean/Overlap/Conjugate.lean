import Overlap.Descent
import Overlap.Algebraic

/-! # Conjugates of an algebraic integer supply both evaluation tests -/
open Polynomial
namespace Astra.Overlap
noncomputable section
variable {a : ℝ} {z : ℂ}

lemma polynomial_of_offset {t : ℝ} {v : ℂ} (h : Offset a z t v) :
    ∃ P : ℤ[X], aeval a P = t ∧ aeval z P = v := by
  induction h with
  | zero => exact ⟨0, map_zero _, map_zero _⟩
  | @step x w h i j hi hj ih =>
    obtain ⟨P,ha,hz⟩ := ih
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact ⟨X*P,by simp [ha],by simp [hz]⟩
    · exact ⟨X*(P-1),by simp [ha],by simp [hz]⟩
    · exact ⟨X*(P+1),by simp [ha],by simp [hz]⟩
    · exact ⟨X*P,by simp [ha],by simp [hz]⟩

lemma evaluation_iff (hi : IsIntegral ℤ a) (hz : aeval z (minpoly ℤ a) = 0) (P : ℤ[X]) :
    aeval a P = 0 ↔ aeval z P = 0 := by
  have hzi : IsIntegral ℤ z := ⟨_,minpoly.monic hi,hz⟩
  have hd := (minpoly.irreducible hzi).dvd_symm (minpoly.irreducible hi)
    (minpoly.isIntegrallyClosed_dvd hzi hz)
  constructor
  · intro h
    obtain ⟨Q,rfl⟩ := minpoly.isIntegrallyClosed_dvd hi h
    rw [map_mul,hz,zero_mul]
  · intro h
    obtain ⟨Q,rfl⟩ := hd.trans (minpoly.isIntegrallyClosed_dvd hzi h)
    rw [map_mul,minpoly.aeval,zero_mul]

theorem conjugate_offsets (ha : 1 < a) (ha' : a < 2) (hi : IsIntegral ℤ a)
    (hz : aeval z (minpoly ℤ a) = 0) (hz' : 1 < ‖z‖) (hne : z ≠ (a:ℂ)) (C : ℝ) :
    ∃ t v, Offset a z t v ∧ |t| < 1/(1-a⁻¹) ∧ C < ‖v‖ := by
  have ha0 : 0 < a := by linarith
  have h : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  refine Offset.unbounded ha ha' ?_ ?_ hz' hne ?_ ?_ C
  · rw [lt_div_iff₀ h,mul_sub,mul_one,mul_inv_cancel₀ ha0.ne']
    linarith
  · field_simp
    ring
  · intro x e
    obtain ⟨P,hx,hw⟩ := polynomial_of_offset e
    exact hx.symm.trans ((evaluation_iff hi hz P).mpr hw)
  · intro w e
    obtain ⟨P,hx,hw⟩ := polynomial_of_offset e
    have h1 := (evaluation_iff hi hz (P-1)).mp (by simp [hx])
    simpa [hw,sub_eq_zero] using h1

theorem expanding (ha : 1 < a) (hint : IsIntegral ℤ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) :
    ∃ z : ℂ, aeval z (minpoly ℤ a) = 0 ∧ 1 < ‖z‖ ∧ z ≠ (a:ℂ) := by
  have hm := minpoly.monic hint
  have hr := minpoly.irreducible hint
  have hx : (a:ℂ) ∈ (minpoly ℤ a).aroots ℂ := by
    refine mem_aroots.mpr ⟨hr.ne_zero, ?_⟩
    change aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) a) _ = 0
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  by_contra! hn
  have hle (z) (hz : z ∈ (minpoly ℤ a).aroots ℂ) (hne : z ≠ (a:ℂ)) : ‖z‖ ≤ 1 :=
    le_of_not_gt fun h => hne (hn _ (mem_aroots.mp hz).2 h)
  apply hi
  refine ⟨ha,_,hr,hx,hm,fun z hz hne => (hle z hz hne).lt_of_ne fun he => ?_⟩
  exact hs ⟨ha,_,hr,hx,hm,hle,z,hz,hne,he⟩

end
end Astra.Overlap
#print axioms Astra.Overlap.conjugate_offsets
#print axioms Astra.Overlap.expanding
