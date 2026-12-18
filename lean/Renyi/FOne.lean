import Renyi.FMove

/-! # One step of the backwards estimate for a small ball -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
  {n M J N r : ℕ} {S : Test A β δ} {W : Window S n r M J}

def pastLaw (A : Alphabet α) (M N : ℕ) := (wordLaw A M).iid (Fin N)

namespace Schedule
variable (V : Schedule W N) (t : ℕ)

/-- Only the activity pattern, up to and including the current time, is visible. -/
def Known (F : (Fin N → Word α M) → ℝ) :=
  ∀ x y, (∀ s ≤ t, V.light s x = V.light s y) → F x = F y

variable [Nonempty (Fin N)]

lemma resample_witness (F : (Fin N → Word α M) → ℝ) :
    (pastLaw A M N).E (fun x => (V.cond (V.witness t x) t x).E
      (fun y => F (V.renew (V.witness t x) x y))) = (pastLaw A M N).E F := by
  let f := fun (i : Fin N) x => if V.witness t x = i then F x else 0
  have he (x) : (∑ i, f i x) = F x := by simp [f]
  suffices (pastLaw A M N).E (fun x => (V.cond (V.witness t x) t x).E
      (fun y => F (V.renew (V.witness t x) x y))) =
      (pastLaw A M N).E (fun x => ∑ i, f i x) by simpa only [he]
  rw [Law.sumE]
  have h (i : Fin N) : (pastLaw A M N).E (f i) =
      (pastLaw A M N).E (fun x => if V.witness t x = i then
        (V.cond i t x).E (fun y => F (V.renew i x y)) else 0) := by
    unfold pastLaw
    rw [← V.resample i t (f i)]
    apply Law.cong
    intro x
    have ee : (V.cond i t x).E (fun y => f i (V.renew i x y)) =
        (V.cond i t x).E (fun y => if V.witness t x = i then F (V.renew i x y) else 0) := by
      apply le_antisymm <;> apply Law.mono' <;> intro y hy <;>
        simp only [f,witness_same hy,le_refl]
    rw [ee]
    by_cases hi : V.witness t x = i <;> simp [hi]
  rw [sum_congr rfl (fun i _ => h i),← Law.sumE]
  exact Law.cong _ fun x => by simp

lemma refresh (F : (Fin N → Word α M) → ℝ) :
    (pastLaw A M N).E (fun x => if V.light t x then
      (V.cond (V.witness t x) t x).E (fun y => F (V.renew (V.witness t x) x y)) else F x) =
      (pastLaw A M N).E F := by
  let a := fun x => if V.light t x then F x else 0
  let b := fun x => if V.light t x then 0 else F x
  have he (x) : a x + b x = F x := by by_cases hx : V.light t x <;> simp [hx,a,b]
  have hh : (pastLaw A M N).E F = (pastLaw A M N).E a + (pastLaw A M N).E b := by
    rw [← Law.add]
    exact Law.cong _ fun x => (he x).symm
  rw [hh,← V.resample_witness t a,← Law.add]
  apply Law.cong
  intro x
  let i := V.witness t x
  have hu : (V.cond i t x).E (fun y => a (V.renew i x y)) =
      (V.cond i t x).E (fun y => if V.light t x then F (V.renew i x y) else 0) := by
    apply le_antisymm <;> apply Law.mono' <;> intro y hy <;>
      simp only [a,light_same hy le_rfl,le_refl]
  unfold i at hu
  rw [hu]
  by_cases hx : V.light t x <;> simp [b,hx]

variable {V t} {d l : ℕ} {F : (Fin N → Word α M) → ℝ}

lemma one_ball (hl : t < (l+1)*M) (hd : t+d = (l+1)*M)
    (hk : V.Known t F) (hf : ∀ x, 0 ≤ F x)
    {u : ℝ} (hu : u ≤ S.T.ξ*β^d) (hs : u ≤ β^d) (z : ℝ) :
    (pastLaw A M N).E (fun x => F x * exp (loss S.T.L * flag (V.light t x)) *
      flag (|old A β l x-z| ≤ u)) ≤
    (pastLaw A M N).E (fun x => F x * flag (|old A β l x-z| ≤ 2*β^d)) := by
  rw [← V.refresh t]
  apply Law.mono
  intro x
  by_cases ha : V.light t x
  · rw [ite_eq_left ha]
    let i := V.witness t x
    have hi : V.lit i t x := witness_lit ha
    let H := fun y => |old A β l (V.renew i x y)-z| ≤ u
    have he : (V.cond i t x).E (fun y => F (V.renew i x y) *
        exp (loss S.T.L * flag (V.light t (V.renew i x y))) * flag (H y)) =
        F x * exp (loss S.T.L) * (V.cond i t x).pr H := by
      rw [Law.pr,← Law.mul]
      apply le_antisymm <;> apply Law.mono' <;> intro y hy <;>
        simp only [hk _ _ (fun _ h => light_same hy h),light_same hy le_rfl,
          flag_true ha,mul_one,le_refl]
    refine he.trans_le ?_
    by_cases hh : |old A β l x-z| ≤ 2*β^d
    · rw [flag_true hh,mul_one,mul_assoc]
      apply mul_le_of_le_one_right (hf x)
      exact (mul_le_mul_of_nonneg_left (hit hi hl hd hu z)
        (exp_pos (loss S.T.L)).le).trans_eq (retained S.T.hpL)
    rw [flag_false hh,mul_zero]
    suffices (V.cond i t x).pr H ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hf x) (exp_pos _).le) this
    rw [Law.pr,← (V.cond i t x).const 0]
    apply Law.mono'
    intro y hy
    apply le_of_eq
    apply flag_false
    intro he'
    apply hh
    have hm := moves_little hi.1 hl hd hy
    rw [abs_sub_comm] at hm
    exact (abs_sub_le _ (old A β l (V.renew i x y)) _).trans
      ((add_le_add hm (le_trans he' hs)).trans_eq (two_mul _).symm)
  rw [ite_eq_right ha,flag_false ha,mul_zero,exp_zero,mul_one]
  have hb := S.hb
  exact mul_le_mul_of_nonneg_left (flag_mono (fun h => le_trans h
    (hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))))) (hf x)

end Schedule
end
end Astra.Free
