import Renyi.FiDual

/-! # An optimal tangent or a line through the entropy threshold -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {P : ℝ → ℝ} {q χ a b L t g : ℝ}

lemma optimum_near (h : optimum P χ q < g) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ P (q*t) - χ < g*t := by
  have : Nonempty (Set.Ioc (0:ℝ) 1) := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
  contrapose! h
  exact le_ciInf fun t => (le_div_iff₀ t.prop.1).mpr (h _ t.prop.1 t.prop.2)

/-- Strong duality, including the endpoint q = 0. -/
theorem optimum_attained (hc : ConvexOn ℝ (Set.Ici 0) P) (hχ : χ ≤ P 0)
    (hL : ∀ s, 0 ≤ s → P 0 - s*L ≤ P s) (hq : 0 ≤ q) :
    ∃ a b : ℝ, a ≤ L ∧ χ ≤ b ∧ b ≤ P 0 ∧ (∀ s, 0 < s → b ≤ P s + s*a) ∧
      optimum P χ q = b-χ-q*a := by
  have he (s : ℝ) (hs : 0 < s) : P 0 ≤ P s + s*L := by linarith only [hL s hs.le]
  have hb := line_lower hq hχ he le_rfl
  have hm {t : ℝ} := optimum_bound hχ hL hq (t := t)
  have ht := hm zero_lt_one le_rfl
  rw [one_mul,mul_one] at ht
  rcases hq.eq_or_lt with rfl|hq
  · exact ⟨L,P 0,le_rfl,hχ,le_rfl,he,le_antisymm (by linarith) hb⟩
  obtain ⟨a,ha⟩ := supporting_line hc hq
  have ha0 := ha 0 le_rfl
  rw [zero_mul,add_zero] at ha0
  by_cases h : χ ≤ P q + q*a
  · have h' : a ≤ L := le_of_mul_le_mul_left (by linarith only [ha0,hL q hq.le] : q*a ≤ q*L) hq
    exact ⟨a,P q+q*a,h',h,ha0,fun s hs => ha s hs.le,
      le_antisymm (by linarith only [ht]) (line_lower hq.le h (fun s hs => ha s hs.le) ha0)⟩
  let c := -optimum P χ q/q
  have hq' : q*c = -optimum P χ q := mul_div_cancel₀ _ hq.ne'
  have hL' : c ≤ L := le_of_mul_le_mul_left (by linarith only [hb,hχ,hq'] : q*c ≤ q*L) hq
  have hca : a ≤ c := le_of_mul_le_mul_left
    (by linarith only [not_le.mp h,ht,hq'] : q*a ≤ q*c) hq
  refine ⟨c,χ,hL',le_rfl,hχ,?_,by linarith only [hq']⟩
  intro s hs
  rcases le_or_gt s q with hs'|hs'
  · have h' := hm (div_pos hs hq) ((div_le_one hq).mpr hs')
    rw [mul_div_cancel₀ _ hq.ne'] at h'
    have hid : s*c = -(s/q * optimum P χ q) := by unfold c; ring
    linarith only [h',hid]
  have h' := mul_le_mul_of_nonneg_left hca (sub_nonneg.mpr hs'.le)
  linarith only [ha s hs.le,h',hq',ht]

end
end Astra.Fibres
