import Renyi.FiShort
import Renyi.FiTail
import Renyi.FiTypical

/-! # Lists below conditional entropy miss the exact prefix almost surely -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

lemma shrink_card (s : Finset ℝ) {D E : ℝ → Set ℝ} (h : ∀ v, D v ⊆ E v) (x : ℝ) :
    ((s.filter (fun v => x ∈ D v)).card : ℝ) ≤ ((s.filter (fun v => x ∈ E v)).card : ℝ) := by
  refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
  obtain ⟨hv,hx⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,h v hx⟩

/-- The list may depend on the exact real value of the infinite series.
Its entries are distinct finite sums, even if several words represent one sum. -/
theorem miss (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hac : law A l ≪ volume)
    (hb : b < Many.rate A l - log |l|⁻¹) (E : ℕ → ℝ → Set ℝ)
    (hm : ∀ n v, MeasurableSet (E n v)) (hc : ∀ (n : ℕ) (x : ℝ),
      (((atoms A l n).filter (fun v => x ∈ E n v)).card : ℝ) ≤ exp (b*n)) :
    ∀ᵐ ω ∂seqLaw A, ∀ᶠ n : ℕ in atTop, Many.series A l ω ∉ E n (read A l n ω) := by
  let S := (law A l).support
  have hs : MeasurableSet S := Measure.isClosed_support.measurableSet
  have hf : volume S ≠ ⊤ := by
    unfold S
    rw [coding A hl hu]
    exact (image_compact A hu).measure_lt_top.ne
  let D (n : ℕ) (v : ℝ) := E n v ∩ S
  have hm' (n v) : MeasurableSet (D n v) := (hm n v).inter hs
  obtain ⟨d,hd,hd'⟩ := exists_between (show b + log |l|⁻¹ < Many.rate A l by linarith)
  let a := (d-b-log |l|⁻¹)/2
  have ha : 0 < a := by unfold a;linarith
  have he : ∀ᶠ n : ℕ in atTop, (seqLaw A).real
      (short A l n (exp (-d*n)) (exp (a*n)) (D n)) ≤
      exp (log (volume.real S+1)+(-a)*n) := by
    apply Eventually.of_forall
    intro n
    refine (short_bound A hl hu hac n (exp_pos _) (exp_pos _) (hm' n)
      (fun _ => measure_ne_top_of_subset Set.inter_subset_right hf)).trans ?_
    have hc' := volume_list (atoms A l n) hs hf (hm' n) (fun _ => Set.inter_subset_right)
      (b := exp (b*n)) (fun x => le_trans (shrink_card _ (D := D n) (E := E n)
        (fun _ => Set.inter_subset_left) x) (hc n x))
    refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans ?_
    rw [exp_add,exp_log (by positivity),mul_comm (volume.real S+1),← mul_assoc,← exp_add,
      ← exp_add,← exp_add,show -d*n+a*n+log |l|⁻¹*n+b*n = -a*n by unfold a;ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  filter_upwards [Stationary.exponential_bc (neg_neg_of_pos ha) he,
    light_ae A hl hu hd',tail_density A hl hu hac ha] with ω hω ht hdens
  filter_upwards [hω,ht,hdens] with n hn ht' hd' using fun H => hn ⟨ht',hd',H,by
    unfold S; rw [coding A hl hu]; exact Set.mem_range_self ω⟩

end
end Astra.Fibres
