import Renyi.FiSurplus

/-! # A strict lower bound for the growth of exact images -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

variable [MeasurableSpace α] [MeasurableSingletonClass α]
open Renyi (radius radius_pos)

theorem apart_surplus (hl : l ≠ 0) (hu : |l| < 1) (hm : 0 < m)
    {u v : Word α m} (h : Spacing.Apart A l u v)
    (hi : 0 < volume (piece A l (m,val A m l u) ∩ piece A l (m,val A m l v))) :
    -log |l| < Low.rates A l 0 := by
  let w := (m,val A m l u)
  let z := (m,val A m l v)
  have hw : node A l w := ⟨hm,mem_image_of_mem _ (mem_univ u)⟩
  have hz : node A l z := ⟨hm,mem_image_of_mem _ (mem_univ v)⟩
  have hne : w ≠ z := by
    intro he
    have he' : val A m l u = val A m l v := congrArg Prod.snd he
    exact h m u u (by rw [he'])
  have hap : apart A l w z := by
    intro n _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hx'
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp hb
    exact h _ s t he.symm
  exact surplus hl hu hw hz hne hap (ENNReal.toReal_pos hi.ne'
    ((piece_compact A hl hu w).inter (piece_compact A hl hu z)).measure_lt_top.ne)

lemma open_branch (A : Alphabet α) (hl : 1/2 < l) (hu : l < 1) (m : ℕ) (v : ℝ) :
    Set.Ioo v (v+l^m*(1/(1-l))) ⊆ piece A l (m,v) := by
  intro x hx
  have hp : 0 < l := by linarith
  have h : 0 < l^m := by positivity
  refine ⟨(x-v)/l^m,interval_support A hl hu ⟨div_pos (sub_pos.mpr hx.1) h,?_⟩,?_⟩
  · rw [div_lt_iff₀ h]
    linarith only [hx.2]
  change v + l^m*((x-v)/l^m) = x
  rw [mul_div_cancel₀ _ h.ne']
  ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem interval_surplus (A : Alphabet α) (hb : 1 < β) (hb' : β < 2)
    (ha : IsAlgebraic ℚ β) (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    log β < Low.rates A β⁻¹ 0 := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hl : 1/2 < β⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) (by linarith : 0 < β)]
    exact hb'
  have hu := inv_lt_one_of_one_lt₀ hb
  have hn : 0 < β⁻¹ := by positivity
  obtain ⟨m,hm,u,v,h,h'⟩ := Many.persistent A hb hb' ha hp hs
  have he : -log |β⁻¹| = log β := by rw [abs_of_pos hn,log_inv,neg_neg]
  rw [← he]
  refine apart_surplus hn.ne' ((abs_of_pos hn).trans_lt hu) hm (u := u) (v := v) h' ?_
  refine lt_of_lt_of_le ?_ (measure_mono (Set.inter_subset_inter
    (open_branch A hl hu _ _) (open_branch A hl hu _ _)))
  rw [Set.Ioo_inter_Ioo,Real.volume_Ioo,ENNReal.ofReal_pos,sub_pos,max_lt_iff]
  have h0 : 0 < β⁻¹^m * (1/(1-β⁻¹)) := mul_pos (pow_pos hn _) (one_div_pos.mpr (sub_pos.mpr hu))
  rw [abs_lt] at h
  constructor <;> rw [lt_min_iff] <;> constructor <;> linarith

#print axioms interval_surplus

end
end Astra.Fibres
