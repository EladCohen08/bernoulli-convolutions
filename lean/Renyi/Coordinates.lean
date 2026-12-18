import Renyi.Lists

/-!
# Exact observations with arbitrary real digits

The real digits span a finite-dimensional space over the contraction
field. Every exact equality projects onto every coordinate. No estimate
on distances between distinct sums in the original real embedding is
needed for this construction.
-/
open Real NumberField Module IntermediateField Finset
open scoped Classical
namespace Astra.Renyi
open Many Many.Gaps
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (L : IntermediateField ℚ ℝ)

def digitSpan := Submodule.span L (Set.range A.d)
def digitRank := finrank L (digitSpan A L)

lemma rank_le : digitRank A L ≤ Fintype.card α :=
  finrank_range_le_card (R := L) A.d

variable (x : L)

lemma scalar_eq (m : ℕ) (y : ℝ) : (x:ℝ)^m * y = x^m • y := by
  simp [IntermediateField.smul_def]

lemma val_mem (n : ℕ) (u : Word α n) : val A n x u ∈ digitSpan A L := by
  apply Submodule.sum_mem
  intro i _
  unfold Many.term
  rw [scalar_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u i,rfl⟩)

lemma coordinates :
    ∃ P : Fin (digitRank A L) → (ℝ →ₗ[L] L), ∀ a ∈ digitSpan A L, ∀ b ∈ digitSpan A L,
      (∀ i, P i a = P i b) → a = b := by
  let V := digitSpan A L
  have : FiniteDimensional L V := FiniteDimensional.span_of_finite L (Set.finite_range A.d)
  have : Module.Free L V := Module.Free.of_divisionRing _ _
  let B := Module.finBasis L V
  choose P hP using fun i => LinearMap.exists_extend (B.coord i)
  refine ⟨P,fun a ha b hb he => ?_⟩
  have h : (⟨a,ha⟩ : V) = ⟨b,hb⟩ := by
    apply B.ext_elem
    intro i
    rw [← Basis.coord_apply,← Basis.coord_apply,← hP i]
    exact he i
  exact congrArg Subtype.val h

variable (p : ℝ →ₗ[L] L)

lemma coord_smul (m : ℕ) (y : ℝ) : p ((x:ℝ)^m * y) = x^m * p y := by
  rw [scalar_eq,map_smul,smul_eq_mul]

lemma coord_val (n : ℕ) (u : Word α n) :
    p (val A n x u) = ∑ j : Fin n, x^(j:ℕ) * p (A.d (u j)) := by
  simp only [Many.val,Many.term,map_sum,coord_smul]

lemma coord_diff (n : ℕ) (u v : Word α n) :
    p (val A n x u) - p (val A n x v) = diff (p ∘ A.d) x n u v := by
  simp only [coord_val,← sum_sub_distrib,diff,Function.comp_apply,mul_sub]

lemma coord_bound (hl : 0 < (x:ℝ)) (hu : (x:ℝ) < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (v : Word α n), |(p (val A n x v):ℝ)| ≤ B := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => |(p (A.d i):ℝ)|)).bddAbove
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM ⟨A.left,rfl⟩)
  have := sub_pos.mpr hu
  refine ⟨1/(1-(x:ℝ))*M,by positivity,fun n v => ?_⟩
  rw [coord_val]
  change |L.val _| ≤ _
  simp only [map_sum,map_mul,map_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hl.le hu
  rw [Nat.Ico_zero_eq_range,pow_zero,← Fin.sum_univ_eq_sum_range] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hm)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_pos (pow_pos (show 0 < L.val x from hl) _)]
  exact mul_le_mul_of_nonneg_left (hM ⟨v j,rfl⟩) (pow_pos hl _).le

variable [NumberField L]

theorem coord_gap (hl : 0 < (x:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n (u v : Word α m) (s t : Word α n), 0 < m →
      val A m x u + (x:ℝ)^m * val A n x t = val A m x v + (x:ℝ)^m * val A n x s →
      p (val A m x u) ≠ p (val A m x v) →
      1 ≤ |(p (val A n x s):ℝ) - (p (val A n x t):ℝ)| * (C * (m:ℝ)^unitCount x) := by
  let f := Complex.ofRealHom.comp L.val.toRingHom
  have hx : x ≠ 0 := by intro he; simp [he] at hl
  obtain ⟨C,hC,hg⟩ := spacing (p ∘ A.d) x hx (InfinitePlace.mk f)
  refine ⟨C,hC,fun m n u v s t hm he hne => ?_⟩
  have hproj := congrArg p he
  rw [map_add,map_add,coord_smul,coord_smul] at hproj
  have hc : scaled (p ∘ A.d) x m u v = diff (p ∘ A.d) x n s t := by
    rw [scaled,← coord_diff,← coord_diff,inv_pow,inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hx)]
    linarith
  have hn : scaled (p ∘ A.d) x m u v ≠ 0 := by
    rw [scaled,← coord_diff]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx)) (sub_ne_zero.mpr hne)
  have H := hg m n u v s t hm hc hn
  rw [hc,← coord_diff,InfinitePlace.apply] at H
  change 1 ≤ ‖((↑(p (val A n x s) - p (val A n x t)):ℝ):ℂ)‖ * _ at H
  rw [Complex.norm_real,Real.norm_eq_abs] at H
  exact H

end
end Astra.Renyi
#print axioms Astra.Renyi.coord_gap
