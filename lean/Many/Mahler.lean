import Many.Statements

/-! # Statement with the original Mahler gap as hypothesis -/
open MeasureTheory Real Polynomial
open scoped Classical
namespace Astra.Many
noncomputable section

private lemma disk_impossible {a : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F)
    {P : ℤ[X]} (hp : (a:ℂ) ∈ P.aroots ℂ) (hm : P.Monic)
    (hc : ∀ z ∈ P.aroots ℂ, z ≠ (a:ℂ) → ‖z‖ ≤ 1) : False := by
  have hi : IsIntegral ℤ (a:ℂ) := ⟨P,hm,(mem_aroots.mp hp).2⟩
  have hd := ((minpoly.irreducible hi).dvd_symm h.irred
    (minpoly.isIntegrallyClosed_dvd hi h.aeval_complex)).trans
      (minpoly.isIntegrallyClosed_dvd hi (mem_aroots.mp hp).2)
  have hd' := leadingCoeff_dvd_leadingCoeff hd
  rw [hm.leadingCoeff] at hd'
  have hl : F.leadingCoeff = 1 :=
    le_antisymm (Int.le_of_dvd (by norm_num) hd') h.lead_pos
  have ha := h.one_lt
  have hf : (a:ℂ) ∈ F.aroots ℂ := mem_aroots.mpr ⟨h.ne_zero,h.aeval_complex⟩
  have hnd : (F.aroots ℂ).Nodup := h.roots_nodup
  let g := fun z : ℂ => max 1 ‖z‖
  have he : (((F.aroots ℂ).erase (a:ℂ)).map g).prod = 1 := by
    apply Multiset.prod_eq_one
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    have hn : z ≠ (a:ℂ) := by rintro rfl; exact hnd.notMem_erase hz
    have hroot := (mem_aroots.mp (Multiset.mem_of_mem_erase hz)).2
    have hz' : z ∈ P.aroots ℂ := by
      refine mem_aroots.mpr ⟨hm.ne_zero,?_⟩
      obtain ⟨Q,hQ⟩ := hd
      rw [hQ,map_mul,hroot,zero_mul]
    exact max_eq_left (hc z hz' hn)
  have ht := h.lt_mahler
  rw [Fourier.mahler,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,hl,map_one,norm_one,
    one_mul] at ht
  change a < ((F.aroots ℂ).map g).prod at ht
  rw [← Multiset.cons_erase hf,Multiset.map_cons,Multiset.prod_cons,he,mul_one] at ht
  simp [g,Complex.norm_real,Real.norm_of_nonneg h.α_pos.le,max_eq_right ha.le] at ht

theorem mahler_classification {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)
    (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j)
    {a : ℝ} {F : ℤ[X]} (h : Fourier.AlgBase a F) (ha' : a < 2)
    (hd : ∀ i, IsAlgebraic ℚ (d i)) :
    (distribution μ d a⁻¹ ≪ volume ↔ log a < entropyRate μ d a⁻¹) ∧
    (Measure.MutuallySingular (distribution μ d a⁻¹) volume ↔ entropyRate μ d a⁻¹ ≤ log a) := by
  refine classification μ d hw hne h.one_lt ha' h.isIntegral.isAlgebraic ?_ ?_ hd
  · rintro ⟨_,P,_,hp,hm,hc⟩
    exact disk_impossible h hp hm fun z hz hn => (hc z hz hn).le
  · rintro ⟨_,P,_,hp,hm,hc,_⟩
    exact disk_impossible h hp hm hc

end
end Astra.Many
#print axioms Astra.Many.mahler_classification
