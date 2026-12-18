import Astra.Question

/-! # Algebraic reciprocals and a limit formulation of rapid decay

Use monic irreducible integer polynomials for the Pisot and Salem tests.
The distinguished real root is required to exceed one throughout.
-/
open Polynomial Filter Real MeasureTheory
open scoped Topology
namespace Astra

def IsPisot (a : ℝ) : Prop :=
  1 < a ∧ ∃ P : ℤ[X], Irreducible P ∧ (a:ℂ) ∈ P.aroots ℂ ∧ Inside P a

def IsSalem (a : ℝ) : Prop :=
  1 < a ∧ ∃ P : ℤ[X], Irreducible P ∧ (a:ℂ) ∈ P.aroots ℂ ∧ Boundary P a

private lemma irreducible_root {P : ℤ[X]} (hp : P ≠ 0) {a : ℂ} (h : aeval a P = 0) :
    ∃ Q : ℤ[X], Irreducible Q ∧ aeval a Q = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map (aeval a)).ne_zero h).elim
  | mul p q hp' hq ih =>
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).elim (fun h' => ⟨q,hq,h'⟩) (ih hp')

theorem integer_polynomial {a : ℝ} (h : IsAlgebraic ℚ a) :
    ∃ P : ℤ[X], Irreducible P ∧ 0 < P.leadingCoeff ∧ (a:ℂ) ∈ P.aroots ℂ := by
  obtain ⟨P,hp,hz⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h
  have he : aeval (a:ℂ) P = 0 := by
    change aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) a) P = 0
    rw [aeval_algHom_apply,hz,map_zero]
  obtain ⟨Q,hq,hr⟩ := irreducible_root hp he
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hq.ne_zero) with hl | hl
  · have hir : Irreducible (-Q) := by
      have ha := associated_mul_unit_right Q (-1) (isUnit_one.neg)
      simpa using ha.irreducible hq
    refine ⟨-Q,hir,by simpa using hl,mem_aroots.mpr ⟨hir.ne_zero,?_⟩⟩
    rw [map_neg,hr,neg_zero]
  exact ⟨Q,hq,hl,mem_aroots.mpr ⟨hq.ne_zero,hr⟩⟩

theorem limit_iff_fast (a : ℝ) :
    (∀ A : ℝ, 0 < A → Tendsto
      (fun t : ℝ => (log |t|)^A * ‖charFun (signLaw a) (t*π)‖)
      (comap abs atTop) (𝓝 0)) ↔ FastDecay a := by
  refine ⟨?_,fun h _ hA => fast_limit h hA⟩
  intro h A hA
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp
    ((h A hA).eventually_lt_const zero_lt_one))
  refine ⟨max R 2,fun t ht => ?_⟩
  have hl := log_pos (show 1 < |t| by linarith [(le_max_right _ _).trans ht])
  rw [rpow_neg hl.le,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (hR |t| ((le_max_left _ _).trans ht) t rfl).le

theorem classify (h : NonSalemClassification) {a : ℝ} (ha : 1 < a)
    (halg : IsAlgebraic ℚ a) (hs : ¬ IsSalem a) :
    FastDecay a ↔ ¬ IsPisot a ∨ a = 2 := by
  constructor
  · intro hf
    refine or_iff_not_imp_right.mpr fun hne hi => ?_
    obtain ⟨_,P,_,hz,hp⟩ := hi
    exact pisot_obstruction ha hz hp hne hf
  obtain ⟨P,hir,hp,hz⟩ := integer_polynomial halg
  intro he
  exact (h P a hir hp ha hz (fun hb => hs ⟨ha,P,hir,hz,hb⟩)).mpr
    (he.imp_left fun hn hi => hn ⟨ha,P,hir,hz,hi⟩)

end Astra
#print axioms Astra.integer_polynomial
#print axioms Astra.classify
