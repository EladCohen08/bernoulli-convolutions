import Many.Projection
import Renyi.WConj
import Renyi.WUltra

/-! # Detectors at the nonprincipal expanding places -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

open NumberField Polynomial IntermediateField
open Overlap (expanding)
variable {α : Type} [Fintype α] {a : ℝ} {A : Alphabet α}

private lemma linear_scale (L : ℝ →ₗ[ℚ⟮a⟯] ℚ⟮a⟯) (x : ℝ) :
    L (a*x) = AdjoinSimple.gen ℚ a * L x :=
  L.map_smul (AdjoinSimple.gen ℚ a) x

private lemma lift_conjugate (hint : IsIntegral ℤ a) {z : ℂ}
    (hz : aeval z (minpoly ℤ a) = 0) :
    ∃ σ : ℚ⟮a⟯ →ₐ[ℚ] ℂ, σ (AdjoinSimple.gen ℚ a) = z := by
  have hq : IsIntegral ℚ a := hint.tower_top
  let b := adjoin.powerBasis hq
  have hm : minpoly ℚ b.gen = minpoly ℚ a := by
    rw [← minpoly.algHom_eq (ℚ⟮a⟯).val (ℚ⟮a⟯).val.injective b.gen]
    unfold b
    rw [adjoin.powerBasis_gen]
    rfl
  have h0 : aeval z (minpoly ℚ b.gen) = 0 := by
    rw [hm]
    have e := minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ hint
    change minpoly ℚ a = _ at e
    rw [e,aeval_map_algebraMap,hz]
  exact ⟨b.lift z h0,by rw [← adjoin.powerBasis_gen hq]; exact b.lift_gen z h0⟩

def Escapes (A : Alphabet α) (a : ℝ) (D : Gauge a) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t, Offset A a t ∧ |t| < δ ∧ M < D.f t

lemma integral_escape (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A a ρ) (ha : 1 < a)
    (hint : IsIntegral ℤ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) :
    ∃ D : Gauge a, Escapes A a D := by
  obtain ⟨z,hz,hz',hne⟩ := expanding ha hint hi hs
  obtain ⟨σ,hσ⟩ := lift_conjugate hint hz
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ⟮a⟯ (one_ne_zero : (1:ℝ) ≠ 0)

  let g : ℝ →+ ℂ := σ.toAddMonoidHom.comp L.toAddMonoidHom
  have hg (x : ℝ) : g (a*x) = z*g x := by
    change σ (L (a*x)) = z*σ (L x)
    rw [linear_scale L,map_mul,hσ]
  let D : Gauge a := {
    f := fun x => ‖g x‖
    r := ‖z‖
    gt := hz'
    zero := by simp
    one := by change ‖σ (L 1)‖ = 1;rw [hL,map_one,norm_one]
    nn := fun x => norm_nonneg _
    add := fun x y => by rw [map_add];exact norm_add_le ..
    scale := fun x => by rw [hg,norm_mul] }
  exact ⟨D,fun _ hd M => complex_large h ha hd hg hne D (fun _ => rfl) M⟩

lemma finite_escape (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A a ρ) (ha : 1 < a)
    [NumberField ℚ⟮a⟯] (v : FinitePlace ℚ⟮a⟯) (hv : 1 < v (AdjoinSimple.gen ℚ a)) :
    ∃ D : Gauge a, Escapes A a D := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ⟮a⟯ (one_ne_zero : (1:ℝ) ≠ 0)
  let D : Gauge a := {
    f := fun x => v (L x)
    r := v (AdjoinSimple.gen ℚ a)
    gt := hv
    zero := by simp
    one := by rw [hL,map_one]
    nn := fun _ => apply_nonneg _ _
    add := fun x y => by rw [map_add];exact map_add_le_add ..
    scale := fun x => by rw [linear_scale L,map_mul] }
  refine ⟨D,fun _ hd M => ultra_large h ha hd D ?_ M⟩
  intro x y
  change v (L (x+y)) ≤ _
  rw [map_add]
  exact FinitePlace.add_le v _ _

theorem escape (hg : ∀ ρ : ℝ, 0 < ρ → ¬Gap A a ρ) (ha : 1 < a)
    (halg : IsAlgebraic ℚ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) :
    ∃ D : Gauge a, Escapes A a D := by
  by_cases hint : IsIntegral ℤ a
  · exact integral_escape hg ha hint hi hs
  obtain ⟨P,hir,hpP,hz⟩ := integer_polynomial halg
  have he : aeval a P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval a P) = 0
    rw [← aeval_algHom_apply]
    exact (mem_aroots.mp hz).2
  have h : Fourier.AlgBase a P := ⟨ha, hir, hpP, he, mahler_gap ha hpP hz
    (fun h => hi ⟨ha,P,hir,hz,h⟩) (fun h => hs ⟨ha,P,hir,hz,h⟩)⟩
  let _ := h.nf
  by_contra hn
  have hall (v : FinitePlace ℚ⟮a⟯) : max 1 (v (AdjoinSimple.gen ℚ a)) = 1 :=
    max_eq_left (le_of_not_gt fun hv => hn (finite_escape hg ha v hv))
  have hb := h.lead_le_finprod
  simp only [hall,finprod_one] at hb
  have hle : P.leadingCoeff ≤ 1 := by exact_mod_cast (le_abs_self _).trans hb
  exact hint ⟨P,show P.leadingCoeff = 1 by omega,he⟩

end
end Astra.Spacing
