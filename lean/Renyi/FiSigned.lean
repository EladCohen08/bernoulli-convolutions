import Renyi.FiMeet

/-! # The binary lower bound applies to signed contractions and every normalized alphabet -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

def fair : Alphabet Bool := Renyi.binary (p := 1/2) (by norm_num) (by norm_num)

/-- Complement the binary digits at the negative coefficients. This translates
the binary image at positive ratio into the image of the signed alphabet. -/
lemma binary_sub (A : Alphabet α) (l : ℝ) (n : ℕ) :
    population fair |l| n ≤ population A l n := by
  let c (i : Fin n) : ℝ := if 0 ≤ l^(i:ℕ) then 0 else l^(i:ℕ)
  let shift := ∑ i : Fin n, c i
  let f (v : ℝ) := v + shift
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  have hs : (atoms fair |l| n).image f ⊆ atoms A l n := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    let u : Word α n := fun i => if 0 ≤ l^(i:ℕ) then
      (if w i then A.right else A.left) else (if w i then A.left else A.right)
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    unfold f shift Many.val
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold Many.term
    rw [← abs_pow]
    by_cases h : 0 ≤ l^(i:ℕ)
    · cases hw : w i <;> simp [u,c,h,hw,abs_of_nonneg h,fair,Renyi.binary,Density.dig,A.one,A.zero]
    · cases hw : w i <;> simp [u,c,h,hw,abs_of_neg (lt_of_not_ge h),fair,Renyi.binary,
        Density.dig,A.one,A.zero]
  have hc := card_le_card hs
  rw [card_image_of_injective _ hf] at hc
  unfold population
  exact_mod_cast hc

theorem signed_surplus (A : Alphabet α) (hl : |l| = β⁻¹) (hb : 1 < β) (hb' : β < 2)
    (ha : IsAlgebraic ℚ β) (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    log β < Low.rates A l 0 := by
  refine (interval_surplus fair hb hb' ha hp hs).trans_le ?_
  rw [← hl]
  refine le_of_tendsto_of_tendsto (population_limit fair |l|) (population_limit A l) ?_
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (log_le_log (zero_lt_one.trans_le (one_population ..)) (binary_sub A l n)) (by positivity)

#print axioms signed_surplus

end
end Astra.Fibres
