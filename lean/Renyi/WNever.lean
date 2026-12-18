import Renyi.WPlace

/-! # Two prefix pairs that cannot coalesce under extension -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {β δ s t v : ℝ} {m n : ℕ} {A : Alphabet α}

def Apart (A : Alphabet α) (l : ℝ) (x y : Word α m) : Prop :=
  ∀ n (u v : Word α n),
    val A m l x + l^m * val A n l u ≠ val A m l y + l^m * val A n l v

lemma words_apart (hb : 1 < β) (D : Gauge β) (ht : Offset A β t)
    (hh : ∀ n (u v : Word α n), D.f (val A n β⁻¹ u - val A n β⁻¹ v) < D.f t) :
    ∃ m, 0 < m ∧ ∃ x y : Word α m,
      β^m*(val A m β⁻¹ x-val A m β⁻¹ y) = t ∧ Apart A β⁻¹ x y := by
  obtain ⟨m,x,y,rfl⟩ := ht
  have hp : 0 < β := by linarith
  have hap : Apart A β⁻¹ x y := by
    intro n u v he
    have heq : β^m*(val A m β⁻¹ x-val A m β⁻¹ y) =
        val A n β⁻¹ v - val A n β⁻¹ u := by
      rw [show val A m β⁻¹ x-val A m β⁻¹ y =
        (β⁻¹)^m*(val A n β⁻¹ v-val A n β⁻¹ u) by linarith only [he],
        inv_pow,mul_inv_cancel_left₀ (pow_ne_zero m hp.ne')]
    exact (hh n v u).ne (congrArg D.f heq.symm)
  refine ⟨m,?_,x,y,rfl,hap⟩
  by_contra! hn
  have : m = 0 := by omega
  subst m
  exact hap 0 x y (by simp [Many.val])

lemma apart_exists (A : Alphabet α) (hb : 1 < β) :
    ∃ m, 0 < m ∧ ∃ x y : Word α m, Apart A β⁻¹ x y := by
  let D : Gauge β := ⟨abs,β,hb,abs_zero,abs_one,abs_nonneg,abs_add_le,
    fun x => by rw [abs_mul,abs_of_pos (zero_lt_one.trans hb)]⟩
  obtain ⟨M,hM⟩ := suffix_bound A hb D
  obtain ⟨t,ht,hh⟩ := D.unbounded A hb M
  obtain ⟨m,hm,x,y,_,hap⟩ := words_apart hb D ht (fun n u v => (hM n u v).trans_lt hh)
  exact ⟨m,hm,x,y,hap⟩

theorem close_apart (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A β ρ) (hb : 1 < β)
    (ha : IsAlgebraic ℚ β) (hi : ¬ IsPisot β) (hs : ¬ IsSalem β) (hd : 0 < δ) :
    ∃ m, 0 < m ∧ ∃ x y : Word α m,
      |β^m*(val A m β⁻¹ x-val A m β⁻¹ y)| < δ ∧ Apart A β⁻¹ x y := by
  obtain ⟨D,hD⟩ := escape h hb ha hi hs
  obtain ⟨M,hM⟩ := suffix_bound A hb D
  obtain ⟨t,ht,he,hh⟩ := hD δ hd M
  obtain ⟨m,hm,x,y,rfl,hap⟩ := words_apart hb D ht (fun n u v => (hM n u v).trans_lt hh)
  exact ⟨m,hm,x,y,he,hap⟩

end
end Astra.Spacing
