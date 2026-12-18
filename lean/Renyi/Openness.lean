import Renyi.TailLaw
import Renyi.Moments

/-! # An exact one-threshold test for density moments

The test uses a value of the tail of the unknown density. It is useful
for self-improvement and sharp lower bounds on tails. It is distinct
from a test on the finite input probabilities.
-/
open MeasureTheory Real Filter Topology
open scoped ENNReal Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {C D q : ℝ}

theorem TailLaw.powers (H : TailLaw μ C D) {v : ℝ} (hv : 1 ≤ v) (n : ℕ) :
    F μ ((C*v)^n) ≤ (D*F μ v)^n := by
  have h1 : 1 < C*v := lt_of_lt_of_le H.one_lt
    (le_mul_of_one_le_right (by linarith [H.one_lt]) hv)
  have hn : 0 ≤ D*F μ v := mul_nonneg (zero_le_one.trans H.one_le) (F_nn _ _)
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact measureReal_le_one
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (H.bound v _ hv (one_le_pow₀ h1.le)).trans (mul_le_mul_of_nonneg_left ih hn)

theorem TailLaw.test (H : TailLaw μ C D) (ha : μ ≪ volume) (hq : 1 ≤ q) :
    HasDensityIn μ q ↔ ∃ v : ℝ, 1 ≤ v ∧ (C*v)^(q-1) * (D * F μ v) < 1 := by
  have hc : 0 < C := by linarith [H.one_lt]
  have hp := sub_nonneg.mpr hq
  rw [moments_iff ha (by linarith)]
  constructor
  · intro hi
    have he := (tail_little_o hp hi).const_mul (C^(q-1)*D)
    rw [mul_zero] at he
    obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop (1:ℝ)).and (he.eventually
      (gt_mem_nhds zero_lt_one))).exists
    refine ⟨v,hv,?_⟩
    rw [Real.mul_rpow hc.le (by linarith)]
    change C^(q-1)*D*(v^(q-1)*F μ v) < 1 at hv'
    linarith only [hv']
  · rintro ⟨v,hv,hv'⟩
    exact geometric_moment hp (lt_of_lt_of_le H.one_lt (le_mul_of_one_le_right hc.le hv))
      (mul_nonneg (zero_le_one.trans H.one_le) (F_nn _ _)) (H.powers hv) hv'

theorem TailLaw.improve (H : TailLaw μ C D) (hq : 1 ≤ q) (hf : HasDensityIn μ q) :
    ∃ r : ℝ, q < r ∧ HasDensityIn μ r := by
  obtain ⟨v,hv,hv'⟩ := (H.test hf.1 hq).mp hf
  have hc : 0 < C*v := mul_pos (by linarith [H.one_lt]) (by linarith)
  have hcont : Continuous (fun r : ℝ => (C*v)^(r-1) * (D * F μ v)) := by fun_prop
  have ht : ∀ᶠ r in 𝓝[>] q, (C*v)^(r-1) * (D * F μ v) < 1 :=
    ((hcont.tendsto q).eventually (gt_mem_nhds hv')).filter_mono nhdsWithin_le_nhds
  have ht' : ∀ᶠ r in 𝓝[>] q, q < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (ht'.and ht).exists
  exact ⟨r,hr,(H.test hf.1 (hq.trans hr.le)).mpr ⟨v,hv,hr'⟩⟩

theorem TailLaw.lower (H : TailLaw μ C D) (ha : μ ≪ volume) (hq : 1 ≤ q)
    (hf : ¬ HasDensityIn μ q) {v : ℝ} (hv : 1 ≤ v) :
    (D * C^(q-1))⁻¹ ≤ v^(q-1) * F μ v := by
  have hc : 0 < C := by linarith [H.one_lt]
  have hd : 0 < D := by linarith [H.one_le]
  have hn : 1 ≤ (C*v)^(q-1) * (D * F μ v) :=
    le_of_not_gt fun h => hf ((H.test ha hq).mpr ⟨v,hv,h⟩)
  rw [Real.mul_rpow hc.le (by linarith)] at hn
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith only [hn]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l : ℝ}

/-- There is no largest finite admissible exponent. The case q = 1
recovers higher integrability of absolutely continuous laws. -/
theorem improve (hl : 0 < l) (hu : l < 1) (hq : 1 ≤ q)
    (hf : HasDensityIn (law A l) q) : ∃ r : ℝ, q < r ∧ HasDensityIn (law A l) r := by
  obtain ⟨C,D,ht⟩ := tail_law A hl hu hf.1
  exact ht.improve hq hf

theorem higher (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume) :
    ∃ q : ℝ, 1 < q ∧ HasDensityIn (law A l) q :=
  improve A hl hu le_rfl ⟨ha,by simpa only [ENNReal.ofReal_one,memLp_one_iff_integrable] using density_int (law A l)⟩

end
end Astra.Renyi
#print axioms Astra.Renyi.improve
#print axioms Astra.Renyi.higher
#print axioms Astra.Renyi.TailLaw.test
