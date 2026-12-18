import Astra.FactorGoal
import Astra.ElimB
import Astra.BivarHeight

/-! # Extract a short common factor through the given point

Factor the polynomial of smaller Y-degree, then use the vanishing
resultant to inherit the smaller X-degree from the other polynomial.
-/
open Polynomial NumberField Real
namespace Astra.Fourier
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

private lemma factor_at {P : BiPoly K} {x y : K} (hp : P ≠ 0) (hz : ev2 P x y = 0) :
    ∃ R : BiPoly K, Irreducible R ∧ R ∣ P ∧ ev2 R x y = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    have hv := (hu.map (mapRingHom (evalRingHom x))).map (evalRingHom y)
    exact (hv.ne_zero hz).elim
  | mul a r ha hir ih =>
    rw [ev2_mul] at hz
    rcases mul_eq_zero.mp hz with hr | h
    · exact ⟨r,hir,dvd_mul_right _ _,hr⟩
    obtain ⟨R,hR,hd,he⟩ := ih ha h
    exact ⟨R,hR,hd.trans (dvd_mul_left _ _),he⟩

private lemma normal_at {P : BiPoly K} {x y : K} (hp : P ≠ 0) (hz : ev2 P x y = 0) :
    ∃ R : BiPoly K, Irreducible R ∧ R ∣ P ∧ ev2 R x y = 0 ∧
      ∃ i j, (R.coeff i).coeff j = 1 := by
  obtain ⟨S,hs,hd,he⟩ := factor_at hp hz
  let a := S.leadingCoeff.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hs.ne_zero)
  let u : BiPoly K := C (C a⁻¹)
  have hu : IsUnit u := isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)))
  have hass := associated_mul_unit_right S u hu
  refine ⟨S*u,hass.irreducible hs,hass.symm.dvd.trans hd,by rw [ev2_mul,he,zero_mul],
    S.natDegree,S.leadingCoeff.natDegree,?_⟩
  unfold u
  rw [coeff_mul_C,coeff_mul_C]
  exact mul_inv_cancel₀ ha


theorem common_factor : FactorGoal K := by
  intro t
  let d := (Module.finrank ℚ K:ℝ)
  let B := (1+3*d)*(t+1)
  let E := elimC' K t
  let L := B + (2*B + d) + E * (B+1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hb : 1 ≤ B := by unfold B; nlinarith [(Nat.cast_nonneg (α := ℝ) t)]
  have he : 0 ≤ E := by unfold E elimC'; have := elimC_nonneg (K := K) t; positivity
  have hb0 : 0 < B := by linarith
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L,hl,?_⟩
  intro P Q n e H x y hp hq hpt hqt hpn hqe hen hph hqh hpx hqx hx
  have hh := (hph 0).nonneg
  let U := H+n+1
  have hu : 0 ≤ U := by unfold U; positivity
  have hnu : (n:ℝ)+1 ≤ U := by unfold U; linarith
  obtain ⟨R,hir,hrp,hrx,hnorm⟩ := normal_at hp hpx
  have hdeg := natDegree_le_of_dvd hrp hp
  have hhR := bivar_factor_height' hp hpt hpn hph hrp hnorm
  have hr : ∀ j, HtLe (R.coeff j) (B*U) := fun j => (hhR j).2
  have hdn : ∀ j, (R.coeff j).natDegree ≤ n := fun j => (hhR j).1
  have hpos : 0 < R.natDegree := by
    by_contra! h
    have hz := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have hne : R.coeff 0 ≠ 0 := fun h0 => hir.ne_zero (hz.trans (by rw [h0,map_zero]))
    rw [hz,ev2_C] at hrx
    have hrb := (hr 0).logHeight_root_le hne hrx
    have hlog : log ((R.coeff 0).natDegree : ℝ) ≤ U :=
      (log_le_self (Nat.cast_nonneg _)).trans
        ((show ((R.coeff 0).natDegree:ℝ) ≤ n by exact_mod_cast hdn 0).trans (by linarith))
    have hL : 2*B+d ≤ L := by unfold L; nlinarith
    apply hx.not_ge
    change Height.logHeight₁ x ≤ L*U
    change Height.logHeight₁ x ≤ 2 * (B * U) + d * log ((R.coeff 0).natDegree:ℝ) at hrb
    linarith only [hrb,mul_le_mul_of_nonneg_left hlog hd,mul_le_mul_of_nonneg_right hL hu]
  have hqH : ∀ j, HtLe (Q.coeff j) (B*U) := fun j =>
    (hqh j).mono (le_trans (by unfold U; linarith : H ≤ U) (le_mul_of_one_le_left hu hb))
  have hbound : E*(B*U+n+1) < Height.logHeight₁ x := by
    apply lt_of_le_of_lt _ hx
    have hL : E*(B+1) ≤ L := by unfold L; linarith
    exact (mul_le_mul_of_nonneg_left (show B*U+n+1 ≤ (B+1)*U by linarith) he).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL hu)
  have hrq := dvd_of_common_zero hr hqH hdn (fun j => (hqe j).trans hen) (hdeg.trans hpt)
    hqt hir hpos hbound hrx hqx
  have hL : B ≤ L := by unfold L; nlinarith
  exact ⟨R,hir,hpos,hdeg,bivar_dvd_coeff_natDegree_le hq hqe hrq,
    fun j => (hr j).mono (mul_le_mul_of_nonneg_right hL hu),hrx⟩

end
end Astra.Fourier
#print axioms Astra.Fourier.common_factor
