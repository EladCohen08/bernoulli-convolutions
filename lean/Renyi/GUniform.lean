import Renyi.GTile
import Renyi.SqMain

/-! # Scaling the integer alphabet to the unit interval -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {N : ℕ} {l : ℝ}

def unitGrid (hn : 0 < N) : Many.Alphabet (Fin (N+1)) where
  p _ := ((N:ℝ)+1)⁻¹
  pos _ := by positivity
  total := by simp [mul_inv_cancel₀ (show (N:ℝ)+1 ≠ 0 by positivity)]
  d i := i.val / (N:ℝ)
  lo i := by positivity
  hi i := (div_le_one (show (0:ℝ)<N by positivity)).mpr (by exact_mod_cast (show i.val ≤ N by omega))
  left := ⟨0,by omega⟩
  right := ⟨N,by omega⟩
  zero := by simp
  one := by simp [div_self (show (N:ℝ) ≠ 0 by positivity)]

lemma unit_value (hn : 0 < N) (l : ℝ) (n : ℕ) (x : Fin n → Fin (N+1)) :
    Many.val (unitGrid hn) n l x = integerVal (N+1) l n x / N := by
  simp only [Many.val,Many.term,unitGrid,integerVal,seriesVal,Finset.sum_div,mul_div_assoc]

lemma of_injective (hn : 0 < N) (hl : IsAlgebraic ℚ l)
    (hi : ∀ n, Function.Injective (integerVal (N+1) l n)) :
    Distinct (N+1) l := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hd (i : Fin (N+1)) : IsAlgebraic ℚ ((unitGrid hn).d i) := by
    simpa [unitGrid] using isAlgebraic_algebraMap (A := ℝ) (i.val/(N:ℚ))
  obtain ⟨C,hC⟩ := Many.separated (unitGrid hn) hl hd
  refine ⟨C,fun n x y he => ?_⟩
  have hh := hC n x y
  rw [unit_value,unit_value,← sub_div,abs_div,abs_of_pos (show 0 < (N:ℝ) by positivity)] at hh
  have he' := (hi n).ne he
  exact (hh ((div_left_inj₀ (by positivity : (N:ℝ) ≠ 0)).not.mpr he')).trans
    (div_le_self (abs_nonneg _) hp)

end
end Astra.Resolution
