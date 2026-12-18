import Renyi.Transfer
import Renyi.Lists

/-!
# Endpoint obstructions

In the uniform-list case the strict criterion requires only an L^q
density and a strict Shannon gap. With at most C n^s prefixes on a list,
the borderline logarithmic moment s(q-1) suffices.
-/
open MeasureTheory Real Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l q u s C : ℝ}

theorem excess_diverges (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hk : CheapLists A l) (hg : log l⁻¹ < rate A l)
    (hf : HasDensityIn (law A l) q) (hw : 0 ≤ u) (hi : LogMoment (law A l) q u) :
    Tendsto (fun n : ℕ => (q-1)*(H A l q n - n * log l⁻¹) - u * log n) atTop atTop := by
  obtain ⟨r,hr,hrq,hrg⟩ := order_from_Shannon A l hl hk hq hg
  have ht := weighted_vanish A hl hu hr hrq hrg hf hw hi
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)^u * R A l q n) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (R_pos A hl _ _)
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht')).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change -log ((n:ℝ)^u * R A l q n) = _
  rw [log_mul (by positivity) (R_pos A hl _ _).ne',log_rpow (by positivity),log_R A hl hq]
  ring

theorem strict_log (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hC : 0 < C) (hs : 0 ≤ s) (hk : PolyLists A l C s) (hg : log l⁻¹ < rate A l)
    (hf : HasDensityIn (law A l) q) (hi : LogMoment (law A l) q (s*(q-1))) :
    log l⁻¹ < h A l q := by
  have hq' := sub_pos.mpr hq
  have ht := excess_diverges A hl hu hq (poly_cheap A hC hk) hg hf
    (mul_nonneg hs hq'.le) hi
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (eventually_gt_atTop ((q-1)*log C)))).exists
  refine (certificate A hl hq hC hk _).mpr ⟨n,hn,?_⟩
  apply lt_of_mul_lt_mul_left (a := q-1) _ hq'.le
  change (q-1)*log C < (q-1)*(H A l q n - n * log l⁻¹) - s*(q-1) * log n at hn'
  linarith only [hn']

theorem strict (hl : 0 < l) (hu : l < 1) (hq : 1 < q)
    (hC : 0 < C) (hk : UniformLists A l C) (hg : log l⁻¹ < rate A l)
    (hf : HasDensityIn (law A l) q) : log l⁻¹ < h A l q :=
  strict_log A hl hu hq hC le_rfl (uniform_poly A l hk) hg hf
    (by rw [zero_mul]; exact logMoment_zero (by linarith) hf)

end
end Astra.Renyi
#print axioms Astra.Renyi.strict
#print axioms Astra.Renyi.strict_log
