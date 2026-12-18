import Renyi.YNear

/-! # Fine Rényi surplus for signed contractions -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
open Resolution
open Many (Alphabet val letters)
open Regularity (Join)
variable {α γ ι : Type} [Fintype α] [Fintype γ] [Fintype ι] {A : Alphabet α}
  {B : Alphabet γ} {D : Alphabet ι} {q β l a b u : ℝ} {n : ℕ}

theorem signed_join (J : Join A B D a b) (ha : 0 < a) (hb : 0 < b)
    (hl : |l| = β⁻¹) (hβ : 1 < β) (hr : Reserve β) (hq : 1 < q) (hh : log β ≤ Renyi.h B l q) :
    Surplus D l q (log β) := by
  obtain ⟨K,hk,hd⟩ := hr
  rw [← hl] at hd
  obtain ⟨δ,r,C,hδ,hp⟩ := (distinct_abs hd).peaks (zero_lt_one.trans hβ) hk A
  obtain ⟨ε,he,hg⟩ := gain hq hδ (log β) r
  obtain ⟨U,hU⟩ := near_signed hl hβ hq hh he
  obtain ⟨F,hF,ht⟩ := enlarge (max C U) ha hb
  refine ⟨F,ε/2,hF,half_pos he,?_⟩
  filter_upwards [hp,hg,ht,hU,
    eventually_slope (half_pos he) (log (5^(q-1)))] with n hn hg' ht' hy hc T hT
  obtain ⟨h1,h2⟩ := ht' T hT
  have h3 : exp (C*n) ≤ T*a := le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Nat.cast_nonneg _))) h1
  have h4 : exp (U*n) ≤ T*b := by
    exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Nat.cast_nonneg _))) h2
  refine (join_grid J hq T (hg' _ _ _ _ (hn _ h3) (hy _ h4))).trans ?_
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith

variable (A) in
theorem signed_surplus (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hq : 1 < q)
    (hh : log β < Renyi.h A l q) :
    Surplus A l q (log β) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨L,hr,hL,he⟩ := ((powers hb ha hp hs).and_eventually
    ((eventually_gt_atTop 2).and
      (eventually_slope (sub_pos.mpr hh) (Renyi.H A l q 2)))).exists
  obtain ⟨m,hm,rfl⟩ : ∃ m, 0 < m ∧ L = 2+m := ⟨L-2,by omega,by omega⟩
  obtain ⟨C⟩ := grouping A l (by decide : 0 < 2)
  obtain ⟨B⟩ := grouping A l hm
  obtain ⟨D⟩ := grouping A l (by omega : 0 < 2+m)
  let J := Regularity.combine C B D
  have h1 := J.rate (l^(2+m)) hq
  rw [grouped_h D (by omega) hq] at h1
  have h2 := Regularity.one_piece C (l^(2+m)) hq
  have h3 : log (β^(2+m)) ≤ Renyi.h B.A (l^(2+m)) q := by
    rw [log_pow]; linarith only [he,h1,h2]
  apply Surplus.unblock D (by omega) hq (log_pos hb)
  rw [← log_pow]
  exact signed_join J (div_pos C.pos D.pos)
    (div_pos (mul_pos (by rw [← sq_abs,hl];positivity) B.pos) D.pos)
    (by rw [abs_pow,hl,inv_pow]) (one_lt_pow₀ hb (by omega)) hr hq h3

end
end Astra.Oriented
