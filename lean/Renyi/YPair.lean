import Renyi.YGap

/-! # Transporting small noncoalescing differences through a two-letter block -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}
variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

lemma occur_pair (hl : |l| = β⁻¹) (h : Occur A β (2*n) t) :
    Occur C.A (β^2) n (t/C.b) := by
  obtain ⟨x,y,rfl⟩ := h
  let d := val A (2*n) β⁻¹ x - val A (2*n) β⁻¹ y
  obtain ⟨⟨u,v⟩,he⟩ := (diff_pair C n (d/C.b)).mp
    ⟨(x,y),by rw [mul_div_cancel₀ _ C.pos.ne',hl];rfl⟩
  rw [pair_l hl] at he
  refine ⟨u,v,?_⟩
  rw [pow_mul,mul_div_assoc]
  exact congrArg ((β^2)^n * ·) he

lemma close_pair (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hi : ¬ IsPisot β) (hs : ¬ IsSalem β) (hd : 0 < δ)
    (hac : Many.law C.A ((β^2)⁻¹) ≪ volume) :
    ∃ m, 0 < m ∧ ∃ x y : Word (Word α 2) m,
      |(β^2)^m*(val C.A m ((β^2)⁻¹) x-val C.A m ((β^2)⁻¹) y)| < δ ∧
      Apart C.A ((β^2)⁻¹) x y := by
  have hp : 0 < β := by linarith
  obtain ⟨D,hD⟩ := escape (no_gap C hl hb ha hi hs hac) hb ha hi hs
  obtain ⟨M,hM⟩ := suffix_bound A hb D
  obtain ⟨t,⟨m,ht⟩,he,hh⟩ := hD _ (mul_pos hd C.pos) M
  have hm : 0 < m := by
    by_contra! hn
    have : m = 0 := by omega
    subst m
    obtain ⟨x,y,rfl⟩ := ht
    exact hh.not_ge (by simpa using hM 0 x y)
  have ho : Occur A β (2*m) t := by
    simpa only [two_mul,mul_zero,zero_add] using (Occur.zero A β m).join ht hb
  obtain ⟨x,y,hx⟩ := occur_pair C hl ho
  refine ⟨m,hm,x,y,by rw [hx,abs_div,abs_of_pos C.pos];exact (div_lt_iff₀ C.pos).mpr he,?_⟩
  intro n u v hv
  let d := val C.A n ((β^2)⁻¹) v - val C.A n ((β^2)⁻¹) u
  have hd' : d = t/C.b := by
    rw [← hx,show val C.A m ((β^2)⁻¹) x - val C.A m ((β^2)⁻¹) y =
        ((β^2)⁻¹)^m*d by unfold d;linarith only [hv],
      inv_pow,mul_inv_cancel_left₀ (by positivity)]
  obtain ⟨⟨a,b⟩,hab⟩ := (diff_pair C n d).mpr ⟨(v,u),by rw [pair_l hl];rfl⟩
  rw [hl,hd',mul_div_cancel₀ _ C.pos.ne'] at hab
  rw [← hab] at hh
  exact hh.not_ge (hM (2*n) a b)

end
end Astra.Oriented
