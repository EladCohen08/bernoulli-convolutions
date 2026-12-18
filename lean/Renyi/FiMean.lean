import Renyi.FiPartition

/-! # Lebesgue average of the fibre partition function -/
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

lemma Z_mean (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (q : ℝ) (n : ℕ) :
    Integrable (Z A l q n) ∧
    (∫ x, Z A l q n x) =
      Renyi.Z A l q n * |l|^n * volume.real (law A l).support := by
  let K := (law A l).support
  let F (v x : ℝ) := weight A l n v ^ q * (branch K (l^n) v).indicator (1 : ℝ → ℝ) x
  have hk : IsCompact K := compact_support A hl hu
  have h (v : ℝ) := branch_compact hk (l^n) v
  have hI (v) : Integrable (F v) := by
    apply Integrable.const_mul
    exact (integrable_indicator_iff (h v).measurableSet).mpr
      (integrableOn_const (h v).measure_lt_top.ne)
  have he : Z A l q n = fun x => ∑ v ∈ atoms A l n, F v x := by
    funext x
    simp only [Z,prefixes,compatible,sum_filter,F,K,Set.indicator,Pi.one_apply,mul_ite,mul_zero,mul_one]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun v _ => hI v),?_⟩
  rw [integral_finsetSum _ (fun v _ => hI v),Renyi.Z,sum_mul,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  unfold F
  rw [integral_const_mul,
    integral_indicator_one (h v).measurableSet,branch_volume (pow_ne_zero n hl),abs_pow]
  exact (mul_assoc _ _ _).symm

lemma Z_vanish (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (hx : x ∉ (law A l).support) (q : ℝ) (n : ℕ) : Z A l q n x = 0 := by
  have he : prefixes A l n x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun v hv => hx ?_
    obtain ⟨hv1,y,hy,rfl⟩ := mem_prefixes.mp hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv1
    exact insert_word hl hu w hy
  rw [Z,he,sum_empty]

lemma Z_bounded (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1)
    (q : ℝ) (n : ℕ) (ht : 0 < t) :
    volume {x | t ≤ Z A l q n x} ≠ ⊤ := by
  apply measure_ne_top_of_subset _ (compact_support A hl hu).measure_lt_top.ne
  intro x hx
  by_contra hh
  exact ht.not_ge ((show t ≤ Z A l q n x from hx).trans_eq (Z_vanish A hl hu hh q n))

end
end Astra.Fibres
