import Renyi.SqPairs

/-! # Translating a small interval costs at most a factor of three -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

namespace Law
variable {Ω : Type} [Fintype Ω] (P : Law Ω)
def tie {κ : Type} (c d : Ω → κ) :=
  (P.prod P).pr (fun w => c w.1 = d w.2)

lemma tie_sum {κ : Type} (c d : Ω → κ) (s : Finset κ) (hs : ∀ x, c x ∈ s) :
    P.tie c d = ∑ i ∈ s, P.pr (fun x => c x = i) * P.pr (fun y => d y = i) := by
  have he (x y : Ω) :
      flag (c x = d y) = ∑ i ∈ s, flag (c x = i)*flag (d y = i) := by
    rw [sum_eq_single_of_mem (c x) (hs x)]
    · rw [flag_true rfl,one_mul]; exact congrArg flag (propext eq_comm)
    intro j _ hj
    simp [Ne.symm hj]
  unfold tie pr
  rw [prod_E]
  simp only [he]
  simp_rw [P.sumE s (fun i y => _ * flag (d y = i)),P.mul]
  rw [P.sumE s (fun i x => flag (c x = i)*_)]
  exact sum_congr rfl fun i _ => P.mul' _ _

lemma tie_le {κ : Type} (c d : Ω → κ) : P.tie c d ≤ (P.tie c c + P.tie d d)/2 := by
  let s := univ.image c ∪ univ.image d
  have hc (x : Ω) : c x ∈ s := mem_union_left _ (mem_image_of_mem c (mem_univ x))
  have hd (x : Ω) : d x ∈ s := mem_union_right _ (mem_image_of_mem d (mem_univ x))
  rw [tie_sum _ c d s hc,tie_sum _ c c s hc,tie_sum _ d d s hd,← sum_add_distrib,sum_div]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (P.pr (fun x => c x = i) - P.pr (fun y => d y = i))]

lemma translated (X : Ω → ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    (P.prod P).pr (fun w => |X w.1 - X w.2 - z| ≤ r) ≤
      3 * (P.prod P).pr (fun w => |X w.1-X w.2| ≤ r) := by
  let c := fun (z : ℝ) (i : ℤ) (x : Ω) => ⌊(X x-z)/r⌋ + i
  let A := (P.prod P).pr (fun w => |X w.1-X w.2| ≤ r)
  have hh (u : ℝ) (i : ℤ) : P.tie (c u i) (c u i) ≤ A := by
    apply Law.mono
    intro w
    apply flag_mono
    intro he
    have h1 : ⌊(X w.1-u)/r⌋ = ⌊(X w.2-u)/r⌋ := add_right_cancel he
    have h2 := Int.floor_le ((X w.1-u)/r)
    have h3 := Int.lt_floor_add_one ((X w.1-u)/r)
    rw [h1] at h2 h3
    have h4 : |(X w.1-u)/r-(X w.2-u)/r| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le ((X w.2-u)/r),Int.lt_floor_add_one ((X w.2-u)/r)]
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hr,div_le_one hr] at h4
    exact h4
  have he (j : ℤ) : P.tie (c z 0) (c 0 j) ≤ A :=
    (P.tie_le _ _).trans (by linarith [hh z 0,hh 0 j])
  let s := Icc (-1:ℤ) 1
  refine le_trans ?_ ((sum_le_sum (s := s) (fun j _ => he j)).trans_eq ?_)
  · unfold tie pr
    rw [← Law.sumE]
    apply Law.mono
    intro w
    by_cases h : |X w.1 - X w.2 - z| ≤ r
    · let i := ⌊(X w.1-z)/r⌋
      let j := ⌊(X w.2-0)/r⌋
      have h0 : |(X w.1-z)/r-(X w.2-0)/r| ≤ 1 := by
        rw [← sub_div,show X w.1-z-(X w.2-0) = X w.1-X w.2-z by ring,
          abs_div,abs_of_pos hr,div_le_one hr]
        exact h
      have ht : |(i:ℝ)-j| < 2 := by
        rw [abs_lt]
        unfold i j
        constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,
          Int.floor_le ((X w.1-z)/r),Int.lt_floor_add_one ((X w.1-z)/r),
          Int.floor_le ((X w.2-0)/r),Int.lt_floor_add_one ((X w.2-0)/r)]
      have h5 : |i-j| < 2 := by exact_mod_cast ht
      rw [abs_lt] at h5
      have hi : i-j ∈ s := mem_Icc.mpr (by omega)
      refine le_trans ?_ (single_le_sum (fun a _ => flag_nonneg _) hi)
      have he' : c z 0 w.1 = c 0 (i-j) w.2 := by
        change i+0 = j+(i-j)
        omega
      rw [flag_true he']
      exact flag_one _
    simp only [flag_false h]
    exact sum_nonneg fun _ _ => flag_nonneg _
  rw [sum_const,show s.card = 3 by decide,nsmul_eq_mul]
  norm_num
  rfl

end Law
end
end Astra.Square
