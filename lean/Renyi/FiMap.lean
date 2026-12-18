import Renyi.FiSelect
import Renyi.RVGroup

/-! # Mapping the selected block values to compatible prefixes of the original system -/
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

variable (C : Grouping A l m) {R : Law (Word α m)} {k : ℕ}

omit [MeasurableSingletonClass α] in
lemma point_split (hu : l^m < 1) (k : ℕ) (v y : ℝ) :
    send C k v + l^(m*k)*point C y = point C (v+(l^m)^k*y) := by
  rw [send,point,point,Orders.offset,← sum_mul,geom_sum_eq hu.ne,pow_mul,
    show l^m-1 = -(1-l^m) by ring,div_neg]
  have ht := sub_pos.mpr hu
  field_simp
  ring

lemma point_support (hm : 0 < m) (hu : |l| < 1) (hy : y ∈ (law C.A (l^m)).support) :
    point C y ∈ (law A l).support := by
  rw [signed_group C hm hu,support_affine _ _ C.pos]
  exact Set.mem_image_of_mem _ hy

lemma send_mem (hm : 0 < m) (hu : |l| < 1)
    (hv : v ∈ compatible (selected C a k) (law C.A (l^m)).support ((l^m)^k) x) :
    send C k v ∈ heavy A l (m*k) (exp (-a*((m:ℝ)*k))) (point C x) := by
  obtain ⟨hs,y,hy,rfl⟩ := mem_compatible.mp hv
  obtain ⟨hv,he⟩ := mem_filter.mp hs
  refine mem_heavy.mpr ⟨mem_prefixes.mpr ⟨?_,_,point_support C hm hu hy,
    point_split C ((le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hu hm.ne')) k _ y⟩,he⟩
  obtain ⟨w,_,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz⟩ := Low.grouped_range C w
  exact mem_image.mpr ⟨z,mem_univ _,hz⟩

lemma send_card (hm : 0 < m) (hu : |l| < 1) (k : ℕ) (x : ℝ) :
    (compatible (selected C a k) (law C.A (l^m)).support ((l^m)^k) x).card ≤
      (heavy A l (m*k) (exp (-a*((m:ℝ)*k))) (point C x)).card := by
  refine card_le_card_of_injOn (send C k) (fun _ h => send_mem C hm hu h) ?_
  intro v _ w _ h
  exact mul_left_cancel₀ C.pos.ne' (add_left_cancel h)

end
end Astra.Fibres
