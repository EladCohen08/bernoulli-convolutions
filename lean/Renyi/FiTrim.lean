import Renyi.FiSelect

/-! # Truncation retains a representative of at least the same mass -/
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

open Renyi (fiber total productWeight weight_pos)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma truncate (hv : v ∈ atoms A l (n+m)) :
    ∃ w ∈ fiber A l n m v, weight A l (n+m) v ≤ weight A l n w.1 := by
  let S := fiber A l n m v
  have h (w : ℝ × ℝ) (hw : w ∈ S) : w.2 ∈ atoms A l m :=
    (mem_product.mp (mem_filter.mp hw).1).2
  have hi : Set.InjOn (Prod.snd : ℝ × ℝ → ℝ) (↑S : Set (ℝ × ℝ)) := by
    intro w hw z hz he
    have he' := (mem_filter.mp hw).2.trans (mem_filter.mp hz).2.symm
    unfold Renyi.total at he'
    rw [he] at he'
    exact Prod.ext (add_right_cancel he') he
  have hs : (∑ w ∈ S, weight A l m w.2) ≤ 1 := by
    rw [← sum_image hi,← Renyi.weights_sum A l m]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ hx _ => (weight_pos _ _ hx).le)
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact h w hw
  have ht := weight_pos _ _ hv
  have he : weight A l (n+m) v = ∑ w ∈ S, productWeight A l n m w :=
    Renyi.weight_concat _ _ _ _ _ hv
  have hS : S.Nonempty := nonempty_of_ne_empty fun hz => ht.ne' (by rw [he,hz,sum_empty])
  by_contra! hn
  have hh : (∑ w ∈ S, productWeight A l n m w) < ∑ w ∈ S, weight A l (n+m) v * weight A l m w.2 :=
    sum_lt_sum_of_nonempty hS (fun w hw =>
      mul_lt_mul_of_pos_right (hn w hw) (weight_pos _ _ (h w hw)))
  rw [← mul_sum,← he] at hh
  exact hh.not_ge (mul_le_of_le_one_right ht.le hs)

lemma trim_card (hl : l ≠ 0) (hu : |l| < 1) (n m : ℕ) (x : ℝ) (ht : t ≤ u) :
    (heavy A l (n+m) u x).card ≤ (heavy A l n t x).card * (atoms A l m).card := by
  rw [← card_product]
  refine le_trans (card_le_card (t := ((heavy A l n t x) ×ˢ (atoms A l m)).image
    (Renyi.total l n)) ?_) card_image_le
  intro v hv
  obtain ⟨hp,hv'⟩ := mem_heavy.mp hv
  obtain ⟨hc,y,hy,he⟩ := mem_prefixes.mp hp
  obtain ⟨w,hw,he'⟩ := truncate hc
  obtain ⟨hw,hz⟩ := mem_filter.mp hw
  obtain ⟨h1,h2⟩ := mem_product.mp hw
  refine mem_image.mpr ⟨w,mem_product.mpr ⟨mem_heavy.mpr ⟨mem_prefixes.mpr
    ⟨h1,w.2 + l^m*y,?_,?_⟩,ht.trans (hv'.trans he')⟩,h2⟩,hz⟩
  · obtain ⟨z,_,hz'⟩ := mem_image.mp h2
    exact (show w.2 + l^m*y ∈ (law A l).support by rw [← hz'];exact insert_word hl hu z hy)
  · rw [← he,← hz,pow_add]
    unfold Renyi.total
    ring

end
end Astra.Fibres
