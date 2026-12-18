import Renyi.CWeak

/-! # Explicit density moments above two, without a separation condition -/
open Real MeasureTheory Filter Topology
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet law)
open Renyi (HasDensityIn F)
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s q : ℝ}

theorem density_moment_of_power {C D : ℝ} (H : Renyi.TailLaw μ C D)
    (hf : HasDensityIn μ 2) (hs : 1 < s) (hs' : s ≤ 2)
    (h : Integrable (fun t => ‖coeff μ t‖^s)) (hq : 1 ≤ q)
    (he : (q-1)*(s-1) < 1) : HasDensityIn μ q := by
  by_contra hn
  let d := (D*C^(q-1))⁻¹
  have hC := H.one_lt
  have hD := H.one_le
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr he)).eventually
      (eventually_gt_atTop ((momentCost μ s)^s / d^(s-1))))).exists
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have he' : (momentCost μ s)^s < b^(1-(q-1)*(s-1))*d^(s-1) :=
    (div_lt_iff₀ (by positivity : 0 < d^(s-1))).mp hb'
  have hh : d ≤ b^(q-1)*F μ b := H.lower hf.1 hq hn hb
  refine he'.not_ge (le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd.le hh (sub_pos.mpr hs).le)
    (by positivity : 0 ≤ b^(1-(q-1)*(s-1)))) ?_)
  rw [Real.mul_rpow (by positivity) (Renyi.F_nn _ _),← Real.rpow_mul hb0.le,← mul_assoc,
    ← Real.rpow_add hb0,sub_add_cancel,Real.rpow_one]
  exact weak_tail hf hs hs' h hb0

lemma select_order {u v : ℝ} (hu : 0 < u) (hq : 2 ≤ q)
    (hg : 2*(q-1)*u < q*v) :
    u < v ∧ ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ 2*u < s*v ∧ (q-1)*(s-1) < 1 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hv : u < v := lt_of_mul_lt_mul_left (a := q)
    ((show q*u ≤ 2*(q-1)*u from mul_le_mul_of_nonneg_right (by linarith) hu.le).trans_lt hg) hq0.le
  have hv' := hu.trans hv
  have hl : max 1 (2*u/v) < q/(q-1) := by
    rw [max_lt_iff,lt_div_iff₀ hq1,div_lt_div_iff₀ hv' hq1]
    constructor <;> linarith
  obtain ⟨s,hs,hs'⟩ := exists_between hl
  rw [max_lt_iff,div_lt_iff₀ hv'] at hs
  rw [lt_div_iff₀ hq1] at hs'
  refine ⟨hv,s,hs.1,?_,hs.2,by linarith⟩
  apply le_of_mul_le_mul_right _ hq1
  linarith

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- If q is at least two, h₂ > 2(1−1/q) log β implies an L^q density.
This is a sufficient condition. At q = 2 it recovers the square criterion. -/
theorem higher_of_entropy (A : Alphabet α) {β : ℝ}
    (hb : 1 < β) (ha : IsAlgebraic ℚ β) (hp : ¬ IsPisot β) (hd : ¬ IsSalem β)
    (hq : 2 ≤ q) (hg : 2*(q-1)*log β < q * Renyi.h A β⁻¹ 2) :
    HasDensityIn (law A β⁻¹) q := by
  obtain ⟨hg',s,hs,hs',hw,he⟩ := select_order (log_pos hb) hq hg
  have hf := (Square.square_and_log A hb ha hp hd hg').1
  obtain ⟨C,D,H⟩ := Renyi.tail_law A (by positivity) (inv_lt_one_of_one_lt₀ hb) hf.1
  have hi := fourier_moments A hb ha hp hd (zero_lt_one.trans hs) hs' hw 0
  simp only [Real.rpow_zero,one_mul] at hi
  refine density_moment_of_power H hf hs hs' ?_ (by linarith) he
  exact hi.comp_mul_left' (show -2*π ≠ 0 by positivity)

end
end Astra.Regularity
#print axioms Astra.Regularity.higher_of_entropy
