import Renyi.GPowers
import Renyi.GScale
import Renyi.CSelect

/-! # A separated reserve forces a strict moment surplus -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Many (Alphabet val letters)
open Regularity (Join)
variable {α γ ι : Type} [Fintype α] [Fintype γ] [Fintype ι] {A : Alphabet α}
  {B : Alphabet γ} {D : Alphabet ι} {q β l a b u : ℝ} {n : ℕ}

lemma join_grid (J : Join A B D a b) (hq : 1 < q) (T : ℝ)
    (h : Budget q (blur (wordLaw A n) (digit (T*a) (val A n l))
      (hist (wordLaw B n) (digit (T*b) (val B n l)))) u) :
    moment D l q n T ≤ 5^(q-1)*u := by
  let z := T * ∑ i : Fin n, l^i.val * J.c
  let X := fun x => T*a*val A n l x
  let Y := fun y => T*b*val B n l y
  have he : hist (wordLaw D n) (digit T (val D n l)) =
      hist ((wordLaw A n).prod (wordLaw B n)) (fun w => ⌊z + X w.1 + Y w.2⌋) := by
    ext i
    unfold hist Law.pr Law.E
    rw [← (J.word n).sum_comp]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    change (letters D n).wt (J.word n (x,y)) * flag (⌊T*val D n l (J.word n (x,y))⌋ = i) =
      (letters A n).wt x * (letters B n).wt y * flag (⌊z+X x+Y y⌋ = i)
    rw [J.product,J.position]
    simp only [z,X,Y,mul_add,mul_assoc]
  unfold moment
  apply Budget.en_le
  rw [he]
  exact sum_regrid hq X Y z h

lemma log_power (hb : 0 < β) (n : ℕ) : exp (log β * n) = β^n := by
  rw [mul_comm,exp_nat_mul,exp_log hb]

theorem surplus_of_join (J : Join A B D a b) (ha : 0 < a) (hb : 0 < b)
    (hβ : 1 < β) (hr : Reserve β) (hq : 1 < q) (hh : log β ≤ Renyi.h B β⁻¹ q) :
    Surplus D β⁻¹ q (log β) := by
  obtain ⟨K,hk,hd⟩ := hr
  obtain ⟨δ,r,C,hδ,hp⟩ := hd.peaks (zero_lt_one.trans hβ) hk A
  obtain ⟨ε,he,hg⟩ := gain hq hδ (log β) r
  obtain ⟨F,hF,ht⟩ := enlarge (max C (log β)) ha hb
  refine ⟨F,ε/2,hF,half_pos he,?_⟩
  filter_upwards [hp,hg,ht,near_rate hβ hq hh he,
    eventually_slope (half_pos he) (log (5^(q-1)))] with n hn hg' ht' hy hc T hT
  obtain ⟨h1,h2⟩ := ht' T hT
  have h3 : exp (C*n) ≤ T*a := le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Nat.cast_nonneg _))) h1
  have h4 : β^n ≤ T*b := by
    rw [← log_power (zero_lt_one.trans hβ)]
    exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Nat.cast_nonneg _))) h2
  refine (join_grid J hq T (hg' _ _ _ _ (hn _ h3) (hy _ h4))).trans ?_
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith

end
end Astra.Resolution
