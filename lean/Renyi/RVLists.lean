import Renyi.RVRecover

/-! # Polynomial ambiguity of prefixes in either orientation -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma pad_right (A : Alphabet α) (l : ℝ) (x : Word α n) :
    ∃ y : Word α (2*n), val A (2*n) l y = val A n l x := by
  rw [two_mul]
  refine ⟨Fin.append x (fun _ => A.left),?_⟩
  rw [Many.append_value]
  simp [Many.val,Many.term,A.zero]

lemma list_even (C : Grouping A l 2)
    (h : Many.ListBound C.A (l^2) (val C.A m (l^2)) K) :
    Many.ListBound A l (val A (2*m) l) K := by
  intro n z
  obtain ⟨S,hS,hh⟩ := h n ((z - offset C m - (l^2)^m*offset C n)/C.b)
  refine ⟨S.image (fun x => offset C m + C.b*x),
    (Nat.cast_le.mpr card_image_le).trans hS,fun x y he => ?_⟩
  obtain ⟨u,hu⟩ := Oriented.ungrouped_range C x
  obtain ⟨y',hy⟩ := pad_right A l y
  obtain ⟨v,hv⟩ := Oriented.ungrouped_range C y'
  refine mem_image.mpr ⟨_,hh u v ?_,hu.symm⟩
  rw [← he,← hy,hu,hv,pow_mul,eq_div_iff C.pos.ne']
  ring

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma list_extend (h : Many.ListBound A l (val A m l) K) :
    Many.ListBound A l (val A (m+1) l) (K * Fintype.card α) := by
  intro n z
  obtain ⟨S,hS,hh⟩ := h (1+n) z
  refine ⟨(S ×ˢ univ).image (fun x : ℝ × α => x.1+l^m*A.d x.2),?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_product,card_univ,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
  intro x y he
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv (α := α) m 1).surjective x
  change val A (m+1) l (Fin.append u v) + _ = z at he
  rw [Many.append_value,pow_succ] at he
  have h' := hh u (Fin.append v y) (by rw [Many.append_value,pow_one];linarith only [he])
  refine mem_image.mpr ⟨(val A m l u,v 0),mem_product.mpr ⟨h',mem_univ _⟩,?_⟩
  change _ = val A (m+1) l (Fin.append u v)
  rw [Many.append_value]
  simp [Many.val,Many.term]

lemma list_eventually (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (C : ℝ) (s : ℕ), 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      Many.ListBound A l (val A m l) (C * (m:ℝ)^(s:ℝ)) := by
  have : Nonempty α := ⟨A.left⟩
  obtain ⟨B⟩ := grouping A l (show 0 < 2 by decide)
  have hb : l^2 < 1 := by rw [← sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  obtain ⟨K,s,hK,h⟩ := Renyi.all_lists B.A (sq_pos_of_ne_zero hl) hb
  refine ⟨K * Fintype.card α,s,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  let k := m/2
  have hk : 0 < k := by unfold k;omega
  have hle : K*(k:ℝ)^(s:ℝ) ≤ K*(m:ℝ)^(s:ℝ) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (by unfold k;omega)) (by positivity)) hK.le
  have he := list_even B (h k hk)
  intro n z
  have h1 : K*(k:ℝ)^(s:ℝ)*(Fintype.card α:ℝ) ≤
      K*Fintype.card α*(m:ℝ)^(s:ℝ) := by
    rw [mul_right_comm K (Fintype.card α:ℝ)]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  rcases (show m = 2*k ∨ m = 2*k+1 by unfold k;omega) with hm'|hm'
  · obtain ⟨L,hL,hL'⟩ := he n z
    refine ⟨L,hL.trans ((le_mul_of_one_le_right (by positivity)
      (Nat.one_le_cast.mpr Fintype.card_pos)).trans h1),?_⟩
    rw [hm']
    exact hL'
  obtain ⟨L,hL,hL'⟩ := list_extend he n z
  refine ⟨L,hL.trans h1,?_⟩
  rw [hm']
  exact hL'

end
end Astra.Scenery
