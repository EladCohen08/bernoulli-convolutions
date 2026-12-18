import Renyi.YStrict

/-! # Moment estimates at fine scales in either orientation -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}
open Resolution
variable {q : ℝ}

lemma distinct_abs {K : ℕ} (h : Distinct K |l|) : Distinct K l := by
  rcases le_total 0 l with hl|hl
  · rwa [abs_of_nonneg hl] at h
  rw [abs_of_nonpos hl] at h
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n x y hxy => ?_⟩
  let u := fun i : Fin n => if Even i.val then x i else y i
  let v := fun i : Fin n => if Even i.val then y i else x i
  have hne : u ≠ v := by
    intro e
    apply hxy
    funext i
    have he := congrFun e i
    unfold u v at he
    split at he
    · exact he
    exact he.symm
  have he : integerVal K (-l) n u-integerVal K (-l) n v =
      integerVal K l n x-integerVal K l n y := by
    simp only [integerVal,seriesVal,← sum_sub_distrib,u,v]
    apply sum_congr rfl
    intro i _
    split
    · rename_i h
      rw [h.neg_pow]
    · rename_i h
      rw [(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  exact (hC n _ _ hne).trans_eq (congrArg abs he)

lemma near_signed (hl : |l| = β⁻¹) (hb : 1 < β) (hq : 1 < q)
    (hh : log β ≤ Renyi.h A l q) (hd : 0 < δ) :
    ∃ F : ℝ, ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, exp (F*n) ≤ T →
      moment A l q n T ≤ exp (-((q-1)*log β-δ)*n) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨C⟩ := grouping A l (by decide : 0 < 2)
  have hh' : log (β^2) ≤ Renyi.h C.A ((β^2)⁻¹) q := by
    rw [log_pow,← pair_l hl,grouped_h C (by decide) hq,Nat.cast_ofNat]
    linarith
  have hp := log_pos hb
  have hq' := sub_pos.mpr hq
  let t := min (δ/(q-1)) (log β/2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht' : 0 < log β-t := by unfold t; linarith [min_le_right (δ/(q-1)) (log β/2)]
  have hb' : 1 < β^2 := one_lt_pow₀ hb (by decide)
  have hs : Surplus C.A (l^2) q ((2:ℕ)* (log β-t)) := by
    rw [pair_l hl]
    obtain ⟨N,hN⟩ := eventually_atTop.mp (near_rate hb' hq hh' (mul_pos hq' ht))
    refine ⟨log (β^2),(q-1)*t,log_pos hb',mul_pos hq' ht,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn T hT
    rw [log_power (by positivity : 0 < β^2)] at hT
    refine (hN n hn T hT).trans_eq ?_
    rw [log_pow,Nat.cast_ofNat];ring_nf
  obtain ⟨F,ε,_,he,hF⟩ := Surplus.unblock C (by decide) hq ht' hs
  refine ⟨F,?_⟩
  filter_upwards [hF] with n hn T hT
  refine (hn T hT).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  have ht'' : (q-1)*t ≤ δ := (le_div_iff₀' hq').mp (min_le_left _ _)
  linarith

end
end Astra.Oriented
