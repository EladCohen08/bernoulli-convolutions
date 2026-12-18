import Renyi.SpectrumStatement
import Renyi.LSigned

/-! # Evaluating the entropy transform at and above order one -/
open Real MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Astra.RandomSeries
noncomputable section

variable {h : ℝ≥0∞ → ℝ} {q : ℝ≥0∞} {u χ : ℝ}

lemma harmonic_one (q : ℝ≥0∞) : harmonic q 1 = q := by
  by_cases ht : q = ⊤
  · simp [harmonic,ht]
  rw [harmonic,ite_eq_right one_ne_zero,ite_eq_right ht]
  rw [mul_one,add_sub_cancel,div_one,ENNReal.ofReal_toReal ht]

lemma harmonic_at_one (u : ℝ) : harmonic 1 u = 1 := by
  by_cases e : u = 0 <;> simp [harmonic,e]

lemma harmonic_top (hu : 0 < u) (he : u < 1) :
    harmonic ⊤ u = ENNReal.ofReal (1/(1-u)) := by
  simp [harmonic,hu.ne',he.ne]

lemma harmonic_finite {r : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    harmonic (ENNReal.ofReal r) u = ENNReal.ofReal (r/(r+(1-r)*u)) := by
  simp [harmonic,hu.ne',ENNReal.toReal_ofReal hr]

lemma harmonic_above {r : ℝ} (hr : 1 < r) (hu : 0 < u) (he : u ≤ 1) :
    1 < r / (r + (1-r)*u) ∧ r / (r+(1-r)*u) ≤ r := by
  have h1 : 1 ≤ r+(1-r)*u := by nlinarith
  have hp : 0 < r+(1-r)*u := zero_lt_one.trans_le h1
  exact ⟨(one_lt_div hp).mpr (by nlinarith),div_le_self (by linarith) h1⟩

lemma harmonic_below {r : ℝ} (hr : 0 ≤ r) (he : r < 1) (hu : 0 < u) :
    0 ≤ r/(r+(1-r)*u) ∧ r/(r+(1-r)*u) < 1 := by
  have hp := mul_pos (sub_pos.mpr he) hu
  have ht : 0 < r+(1-r)*u := by linarith
  exact ⟨div_nonneg hr ht.le,(div_lt_one ht).mpr (by linarith)⟩

lemma transform_endpoint (hc : 0 < χ)
    (hh : ∀ u : ℝ, 0 < u → u < 1 → h q ≤ h (harmonic q u)) :
    transform h χ q = min 1 (h q/χ) := by
  have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  let f := fun t : Set.Icc (0:ℝ) 1 => 1-(t:ℝ)+(t:ℝ)*(h (harmonic q t)/χ)
  have hb (t : Set.Icc (0:ℝ) 1) : min 1 (h q/χ) ≤ f t := by
    rcases t.property.1.eq_or_lt with ht|ht
    · simpa only [f,← ht,sub_zero,zero_mul,add_zero] using min_le_left (1:ℝ) (h q/χ)
    rcases t.property.2.eq_or_lt with he|he
    · simpa only [f,he,harmonic_one,sub_self,one_mul,zero_add] using min_le_right (1:ℝ) (h q/χ)
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (h q/χ)) (sub_nonneg.mpr he.le)
    have h2 := mul_le_mul_of_nonneg_left ((min_le_right (1:ℝ) (h q/χ)).trans
      (div_le_div_of_nonneg_right (hh _ ht he) hc.le)) ht.le
    unfold f
    linarith only [h1,h2]
  have hbb : BddBelow (Set.range f) := ⟨_,by rintro _ ⟨t,rfl⟩; exact hb t⟩
  unfold transform
  refine le_antisymm (le_min ?_ ?_) (le_ciInf hb)
  · simpa only [f,zero_mul,sub_zero,add_zero] using ciInf_le hbb ⟨0,le_rfl,zero_le_one⟩
  simpa only [f,one_mul,sub_self,zero_add,harmonic_one] using ciInf_le hbb ⟨1,zero_le_one,le_rfl⟩

lemma transform_one (h : ℝ≥0∞ → ℝ) (hc : 0 < χ) :
    transform h χ 1 = min 1 (h 1 / χ) :=
  transform_endpoint hc (fun _ _ _ => by rw [harmonic_at_one])

lemma transform_top (hc : 0 < χ) (hh : ∀ r : ℝ, 1 < r → h ⊤ ≤ h (ENNReal.ofReal r)) :
    transform h χ ⊤ = min 1 (h ⊤ / χ) := by
  refine transform_endpoint hc fun u hu he => ?_
  rw [harmonic_top hu he]
  exact hh _ ((one_lt_div (sub_pos.mpr he)).mpr (by linarith))

lemma transform_high {r : ℝ} (hr : 1 < r) (hc : 0 < χ)
    (hh : ∀ v : ℝ, 1 < v → v ≤ r → h (ENNReal.ofReal r) ≤ h (ENNReal.ofReal v)) :
    transform h χ (ENNReal.ofReal r) = min 1 (h (ENNReal.ofReal r) / χ) := by
  refine transform_endpoint hc fun u hu he => ?_
  rw [harmonic_finite (zero_le_one.trans hr.le) hu]
  exact hh _ (harmonic_above hr hu he.le).1 (harmonic_above hr hu he.le).2

lemma transform_const_zero (hc : 0 < χ) (q : ℝ≥0∞) :
    transform (fun _ => 0) χ q = 0 := by
  rw [transform_endpoint hc (fun _ _ _ => le_rfl),zero_div,min_eq_right zero_le_one]

end
end Astra.RandomSeries
