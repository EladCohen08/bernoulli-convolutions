import Renyi.LDimension

/-! # Entropy, pressure and the scale of a block of letters -/
open Real Finset Filter Topology MeasureTheory
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet val)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {l q : ℝ} {m : ℕ}

/-- The lower-order spectrum uses the pressure of the unrounded sums.
The powers are taken after merging atoms of equal value. -/
def envelope (A : Alphabet α) (l q : ℝ) :=
  ⨅ t : Set.Icc q 1, (1-(t:ℝ))*log |l|⁻¹ + (t:ℝ)*exactPressure A l (q/t)

def lowDim (A : Alphabet α) (l q : ℝ) := envelope A l q / ((1-q)*log |l|⁻¹)

lemma envelope_inv (A : Alphabet α) {β : ℝ} (hb : 1 < β) (q : ℝ) :
    envelope A β⁻¹ q = pressure A β q := by
  simp only [envelope,abs_of_pos (by positivity : 0 < β⁻¹),inv_inv,pressure,line]

lemma scale_inf {ι : Type} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    {c : ℝ} (hc : 0 < c) : (⨅ i, c*f i) = c * ⨅ i, f i := by
  have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨i,rfl⟩; exact hf i⟩
  have hb' : BddBelow (Set.range (fun i => c*f i)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact mul_nonneg hc.le (hf i)⟩
  apply le_antisymm
  · apply (div_le_iff₀' hc).mp
    exact le_ciInf fun i => (div_le_iff₀' hc).mpr (ciInf_le hb' i)
  exact le_ciInf fun i => mul_le_mul_of_nonneg_left (ciInf_le hb i) hc.le

lemma exact_pressure_nn (A : Alphabet α) (l : ℝ) (hu : q ≤ 1) :
    0 ≤ exactPressure A l q :=
  ge_of_tendsto (exact_limit A l hu) (Eventually.of_forall fun n =>
    div_nonneg (exact_nonneg A _ hu n) (by positivity))

lemma envelope_nn (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hq : 0 ≤ q)
    (t : Set.Icc q 1) : 0 ≤ (1-(t:ℝ))*log |l|⁻¹ + (t:ℝ)*exactPressure A l (q/t) := by
  have hp := log_pos ((one_lt_inv₀ (abs_pos.mpr hl)).mpr hu)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hp.le)
    (mul_nonneg (hq.trans t.property.1)
      (exact_pressure_nn A l (order_le_one hq t.property)))

variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l m)

lemma grouped_all (q : ℝ) (n : ℕ) :
    Renyi.Z A l q (m*n) = Renyi.Z C.A (l^m) q n := by
  let f := fun t => (wordLaw A (m*n)).pr (fun x => val A (m*n) l x = t)
  have he (t) : f (offset C n + C.b * t) =
      (wordLaw C.A n).pr (fun y => val C.A n (l^m) y = t) := by
    unfold f Law.pr
    rw [grouped_expectation C n (fun u => flag (u = offset C n + C.b * t))]
    simp only [add_right_inj,mul_right_inj' C.pos.ne']
  rw [← exact_en,← exact_en,en_full (Free.full_word A _),en_full (Free.full_word C.A _)]
  simp_rw [Law.cell_eq]
  rw [grouped_expectation C n (fun t => f t ^ (q-1))]
  simp only [he]

lemma grouped_pressure (hm : 0 < m) (hu : q ≤ 1) :
    exactPressure C.A (l^m) q = m*exactPressure A l q := by
  have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have hh := ((exact_limit A l hu).comp ht).const_mul (m:ℝ)
  refine tendsto_nhds_unique (exact_limit C.A (l^m) hu) (hh.congr fun n => ?_)
  simp only [Function.comp_apply,grouped_all C,Nat.cast_mul]
  field_simp

lemma grouped_entropy (n : ℕ) : Many.entropy A l (m*n) = Many.entropy C.A (l^m) n :=
  tendsto_nhds_unique ((Renyi.H_to_Shannon A l (m*n)).congr fun t => by
    show Renyi.H A l (1+t) (m*n) = Renyi.H C.A (l^m) (1+t) n
    rw [Renyi.H,Renyi.H,grouped_all C]) (Renyi.H_to_Shannon C.A (l^m) n)

lemma grouped_rate (hm : 0 < m) : Many.rate C.A (l^m) = m*Many.rate A l := by
  have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have hh := ((Many.entropy_limit A l).comp ht).const_mul (m:ℝ)
  refine tendsto_nhds_unique (Many.entropy_limit C.A (l^m)) (hh.congr fun n => ?_)
  simp only [Function.comp_apply,grouped_entropy C,Nat.cast_mul]
  field_simp

theorem grouped_envelope (hl : l ≠ 0) (hu : |l| < 1) (hm : 0 < m) (hq : 0 ≤ q)
    (he : q ≤ 1) : envelope C.A (l^m) q = m*envelope A l q := by
  have : Nonempty (Set.Icc q 1) := ⟨⟨1,he,le_rfl⟩⟩
  unfold envelope
  rw [← scale_inf _ (envelope_nn A hl hu hq) (by positivity : 0 < (m:ℝ))]
  apply iInf_congr
  intro t
  rw [abs_pow,← inv_pow,log_pow,grouped_pressure C hm (order_le_one hq t.property)]
  ring

theorem grouped_dim (hl : l ≠ 0) (hu : |l| < 1) (hm : 0 < m) (hq : 0 ≤ q)
    (he : q ≤ 1) : lowDim C.A (l^m) q = lowDim A l q := by
  rw [lowDim,lowDim,grouped_envelope C hl hu hm hq he,abs_pow,← inv_pow,log_pow,
    mul_left_comm (1-q),mul_div_mul_left _ _ (by positivity : (m:ℝ) ≠ 0)]

end
end Astra.Low
