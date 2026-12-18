import Renyi.FiSplit
import Renyi.MBorel

/-! # Almost-sure upper estimates on exact cylinder mass for either sign -/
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

lemma near_right (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hb : b < Many.rate A l) :
    ∃ q : ℝ, 1 < q ∧ b < Renyi.h A l q := by
  obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
  have hl' := sq_pos_of_ne_zero hl
  have hu' : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  obtain ⟨K,s,hK,hk⟩ := Renyi.all_lists C.A hl' hu'
  have hr : 2*b < Many.rate C.A (l^2) := by
    rw [Low.grouped_rate C (by decide),Nat.cast_ofNat]; linarith only [hb]
  obtain ⟨q,hq,_,he⟩ := Renyi.order_from_Shannon C.A _ hl'
    (Renyi.poly_cheap C.A hK hk) (by norm_num : (1:ℝ) < 2) hr
  rw [grouped_h C (by decide) hq,Nat.cast_ofNat] at he
  exact ⟨q,hq,by linarith only [he]⟩

lemma heavy_sum (A : Alphabet α) (l b : ℝ) (hq : 1 < q) (n : ℕ) :
    (seqLaw A).real {ω | exp (-b*n) < weight A l n (read A l n ω)} ≤
      exp ((q-1)*(b-Renyi.h A l q)*n) := by
  let S := (atoms A l n).filter (fun w => exp (-b*n) < weight A l n w)
  have hs : {ω | exp (-b*n) < weight A l n (read A l n ω)} ⊆
      ⋃ v ∈ S, (read A l n) ⁻¹' {v} := by
    intro ω hω
    exact Set.mem_iUnion₂.mpr ⟨_,mem_filter.mpr ⟨read_mem _ _ _ _,hω⟩,rfl⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp_rw [read_mass]
  have hq' := sub_pos.mpr hq
  have he : exp (-b*n)^(q-1) * (∑ v ∈ S, weight A l n v) ≤ Renyi.Z A l q n := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (g := fun v => weight A l n v ^ q) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hv _ =>
        rpow_nonneg (Renyi.weight_pos A l hv).le _))
    intro v hv
    have h := mem_filter.mp hv
    have hp := Renyi.weight_pos A l h.1
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (exp_pos _).le h.2.le hq'.le) hp.le).trans_eq ?_
    rw [← rpow_add_one hp.ne',sub_add_cancel]
  refine le_of_mul_le_mul_left (he.trans ?_) (by positivity)
  rw [rpow_def_of_pos (exp_pos _),log_exp,← exp_add,← log_le_iff_le_exp (Renyi.z_pos ..)]
  have hh := (le_div_iff₀ hq').mp (Renyi.rate_le_block A l hq n)
  linarith only [hh]

lemma light_ae (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hb : b < Many.rate A l) :
    ∀ᵐ ω ∂seqLaw A, ∀ᶠ n : ℕ in atTop,
      weight A l n (read A l n ω) ≤ exp (-b*n) := by
  obtain ⟨q,hq,he⟩ := near_right A hl hu hb
  have ht := mul_neg_of_pos_of_neg (sub_pos.mpr hq) (sub_neg.mpr he)
  have hh := Stationary.exponential_bc (P := seqLaw A)
    (E := fun n => {ω | exp (-b*n) < weight A l n (read A l n ω)}) (a := 0)
    ht (Eventually.of_forall fun n => by rw [zero_add];exact heavy_sum A l b hq n)
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with n hn using le_of_not_gt hn

end
end Astra.Fibres
