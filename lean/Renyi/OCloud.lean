import Renyi.OWeighted

/-! # Perturbing a grid and paying for a marked part of the law -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] {P : Law Ω} {F : Ω → ℝ}
    {q a b g : ℝ} {u v : ℤ → ℝ}

lemma Budget.plus (h : Budget q u a) (k : Budget q v a) (hq : 1 < q)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    Budget q (fun i => u i + v i) (2^q*a) := by
  let f := fun b : Bool => if b then v else u
  have hf (i : Bool) (_ : i ∈ univ) : Budget q (f i) a := by cases i <;> assumption
  have hn (i : Bool) (_ : i ∈ univ) : ∀ j, 0 ≤ f i j := by cases i <;> assumption
  have hh := blend (w := fun _ => 1) hq.le (fun _ _ => zero_le_one) hn hf
  simpa [f,add_comm] using hh

lemma Budget.bonus (hq : 1 < q) {X : Ω → ℤ} {T : Ω → Prop}
    (h : Budget q (hist P X) a)
    (k : Budget q (batch P X (fun x => flag (T x))) (a * exp (-(g*q)))) :
    Budget q (batch P X (fun x => exp (g*flag (T x)))) (2^q*a) := by
  let f := fun x => flag (T x)
  have hf (x) : 0 ≤ f x := flag_nonneg _
  have hn (i) := batch_nn P X hf i
  have hu := k.mul hn (exp_pos g).le
  rw [rpow_def_of_pos (exp_pos _),log_exp,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,
    mul_one] at hu
  refine (h.plus hu hq (hist_nn _ _) (fun i => mul_nonneg (exp_pos _).le (hn i))).mono
    (by linarith) (batch_nn _ _ (fun _ => (exp_pos _).le)) (fun i => ?_)
  unfold batch hist Law.pr
  rw [← P.mul,← P.add]
  apply P.mono
  intro x
  refine (mul_le_mul_of_nonneg_right (Delay.bump _ _) (flag_nonneg _)).trans_eq ?_
  ring

lemma round_err (x : ℝ) : |x-⌊x⌋| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x]

lemma cloud (hq : 1 < q) {X : Ω → ℤ} {V : Ω → ℝ}
    (hf : ∀ x, 0 ≤ F x) (h : Budget q (batch P X F) a)
    (he : ∀ x, |V x-X x| ≤ 2) (z : ℝ) :
    Budget q (batch P (fun x => ⌊z+V x⌋) F) (9^q * a) := by
  have hh := h.reindex (c := fun i => i-⌊z⌋) (fun _ _ h => sub_left_inj.mp h)
  rw [show (9:ℝ) = 2*(↑(4:ℕ):ℝ)+1 by norm_num]
  refine thicken hq hh (fun _ => batch_nn _ _ hf _) (batch_nn _ _ hf) 4 fun i => ?_
  unfold batch
  rw [← P.sumE]
  apply P.mono
  intro x
  by_cases hx : ⌊z+V x⌋ = i
  · let j := X x + ⌊z⌋ - i
    have hm : j ∈ Icc (-((4:ℕ):ℤ)) ((4:ℕ):ℤ) := by
      have ht := round_err (z+V x)
      rw [hx] at ht
      have hh : |(j:ℝ)| ≤ 4 := by
        unfold j
        push_cast
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp (he x)).1,
          (abs_le.mp (he x)).2,(abs_le.mp (round_err z)).1,(abs_le.mp (round_err z)).2]
      exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh))
    refine le_trans ?_ (single_le_sum (f := fun k => F x*flag (X x = i+k-⌊z⌋))
      (fun _ _ => mul_nonneg (hf _) (flag_nonneg _)) hm)
    rw [flag_true hx,flag_true (show X x = i+j-⌊z⌋ by unfold j; ring)]
  rw [flag_false hx,mul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (hf _) (flag_nonneg _)

end
end Astra.Orders
