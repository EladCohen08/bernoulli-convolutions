import Renyi.SqSign

/-! # Two lower bounds for the probability of a close pair -/
open Real Finset Filter Topology MeasureTheory
open scoped Classical
namespace Astra.Square
open Many (Alphabet Word law)
open Renyi (radius radius_pos)
noncomputable section

theorem Law.pigeonhole {Ω κ : Type} [Fintype Ω] (P : Law Ω) (c : Ω → κ)
    (s : Finset κ) (hs : ∀ x, c x ∈ s) :
    1 ≤ (s.card:ℝ) * P.tie c c := by
  let p := fun i => P.pr (fun x => c x = i)
  have he : ∑ i ∈ s, p i = 1 := by
    unfold p pr
    rw [← P.sumE,← P.const 1]
    apply P.cong
    intro x
    rw [sum_eq_single_of_mem (c x) (hs x),flag_true rfl]
    exact fun _ _ h => flag_false (Ne.symm h)
  rw [P.tie_sum _ _ s hs]
  have h1 : (∑ i ∈ s, p i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (p i)^2 := sq_sum_le_card_mul_sum_sq
  rw [he,one_pow] at h1
  simpa only [sq,p] using h1

variable {α : Type} [Fintype α] (A : Alphabet α) {β a l r : ℝ}

lemma pair_lower (hb : 1 < β) (n : ℕ) :
    1 ≤ 3 * β^n * collision A β⁻¹ n (radius β⁻¹ n) := by
  have h0 : 0 < β := by linarith
  have hu := inv_lt_one_of_one_lt₀ hb
  have hl := inv_pos.mpr h0
  let d := radius β⁻¹ n
  have hd : 0 < d := radius_pos hl hu n
  let t := fun x => Many.val A n β⁻¹ x / d
  let c := fun x => ⌊t x⌋
  have hc (x) : c x ∈ frame (β^n) := by
    have hX : 0 ≤ Many.val A n β⁻¹ x :=
      sum_nonneg fun i _ => mul_nonneg (pow_pos hl _).le (A.lo _)
    have hy : Many.val A n β⁻¹ x ≤ ∑ i ∈ range n, β⁻¹ ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_le_sum fun i _ => mul_le_of_le_one_right (pow_pos hl _).le (A.hi _)
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hl.le hu
    rw [Nat.Ico_zero_eq_range,pow_zero] at hg
    have h1 : 0 ≤ c x := Int.floor_nonneg.mpr (div_nonneg hX hd.le)
    rw [frame_mem,abs_of_nonneg (show 0 ≤ (c x:ℝ) by exact_mod_cast h1)]
    refine (Int.floor_le (t x)).trans ((div_le_iff₀ hd).mpr ((hy.trans hg).trans_eq ?_))
    unfold d radius
    rw [inv_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have hm : (wordLaw A n).tie c c ≤ collision A β⁻¹ n d := by
    apply Law.mono
    intro w
    apply flag_mono
    intro h
    have he : ⌊t w.1⌋ = ⌊t w.2⌋ := h
    have h1 := Int.floor_le (t w.1)
    have h2 := Int.lt_floor_add_one (t w.1)
    rw [he] at h1 h2
    have h3 : |t w.1 - t w.2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (t w.2),Int.lt_floor_add_one (t w.2)]
    unfold t at h3
    rw [← sub_div,abs_div,abs_of_pos hd,div_le_one hd] at h3
    exact h3
  refine ((wordLaw A n).pigeonhole c _ hc).trans
    (mul_le_mul ?_ hm (Law.nonneg _ (fun _ => flag_nonneg _)) (by positivity))
  exact (frame_card (by positivity : 0 ≤ β^n)).trans (by linarith [one_le_pow₀ hb.le (n := n)])

lemma collision_abs (l : ℝ) (n : ℕ) (r : ℝ) :
    collision A l n r = collision A |l| n r := by
  rcases le_total 0 l with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,collision_neg]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma sampled_bounds (ha : |l| = β⁻¹) (hb : 1 < β) (n : ℕ) :
    let d := radius β⁻¹ n
    let c := correlation (law A l) (3*d)
    Renyi.Z A β⁻¹ 2 n ≤ c ∧ 1 ≤ 3*β^n*c ∧ c ≤ collision A β⁻¹ n (5*d) := by
  have hr := radius_pos (show 0 < β⁻¹ by positivity) (inv_lt_one_of_one_lt₀ hb) n
  have hh := corr_sandwich A ha (inv_lt_one_of_one_lt₀ hb) n (3*radius β⁻¹ n)
  rw [show 3*radius β⁻¹ n - 2*radius β⁻¹ n = radius β⁻¹ n by ring,
    show 3*radius β⁻¹ n + 2*radius β⁻¹ n = 5*radius β⁻¹ n by ring,
    collision_abs A l,collision_abs A l,ha] at hh
  exact ⟨(exact_collision A β⁻¹ n).symm.trans_le ((collision_mono A _ n hr.le).trans hh.1),
    (pair_lower A hb n).trans (mul_le_mul_of_nonneg_left hh.1 (by positivity)),hh.2⟩

end
end Astra.Square
