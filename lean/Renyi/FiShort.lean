import Renyi.FiList

/-! # A finite bound for success with short lists -/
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

open Renyi (density)
variable {E : ℝ → Set ℝ} {S : Set ℝ} {r : ℝ}

def short (A : Alphabet α) (l : ℝ) (n : ℕ) (r t : ℝ) (E : ℝ → Set ℝ) :=
  {ω | weight A l n (read A l n ω) ≤ r ∧ density (law A l) (rest A l n ω) ≤ t ∧
    Many.series A l ω ∈ E (read A l n ω)}

lemma short_bound (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hac : law A l ≪ volume)
    (n : ℕ) (hr : 0 < r) (ht : 0 < t) (hm : ∀ v, MeasurableSet (E v))
    (he : ∀ v, volume (E v) ≠ ⊤) :
    (seqLaw A).real (short A l n r t E) ≤
      r * t * exp (log |l|⁻¹*n) * ∑ v ∈ atoms A l n, volume.real (E v) := by
  let G (v : ℝ) := (fun y => v+l^n*y) ⁻¹' E v
  let F (v : ℝ) := G v ∩ {y | density (law A l) y ≤ t}
  have hm' (v) : MeasurableSet (F v) :=
    ((hm v).preimage (by fun_prop : Measurable (fun y : ℝ => v+l^n*y))).inter
      (measurableSet_le (Renyi.density_meas _) measurable_const)
  have hf (v) : volume (G v) ≠ ⊤ := by
    unfold G
    rw [volume_inverse (pow_ne_zero n hl)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (he v)
  let s := (atoms A l n).filter (fun v => weight A l n v ≤ r)
  have hs : short A l n r t E ⊆ ⋃ v ∈ s, (read A l n) ⁻¹' {v} ∩ rest A l n ⁻¹' F v := by
    intro ω hω
    refine Set.mem_iUnion₂.mpr ⟨_,mem_filter.mpr ⟨read_mem A l n ω,hω.1⟩,rfl,?_,hω.2.1⟩
    change val A n l (first n ω) + l^n * rest A l n ω ∈ E (read A l n ω)
    rw [show val A n l (first n ω) + l^n * rest A l n ω = Many.series A l ω from
      (split_series A hu n ω).symm]
    exact hω.2.2
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun v =>
    r*t*exp (log |l|⁻¹*n)*volume.real (E v)) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  intro v hv
  have h := mem_filter.mp hv
  have hL : (law A l).real (F v) ≤ t * volume.real (G v) :=
    (Renyi.density_upper hac (hm' v) (measure_ne_top_of_subset Set.inter_subset_left (hf v))
      (fun _ hx => hx.2)).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left (hf v)) ht.le)
  rw [joint A l n v (hm' v)]
  refine (mul_le_mul h.2 hL measureReal_nonneg hr.le).trans_eq ?_
  unfold G
  rw [volume_pre hl]
  ring

end
end Astra.Fibres
