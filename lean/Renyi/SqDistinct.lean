import Renyi.SqMain
import Renyi.Binary
import Overlap.Algebraic

/-! # Exact moment tests for collision-free systems and Bernoulli convolutions -/
open Real Finset MeasureTheory
open scoped Classical
namespace Astra.Renyi
open Many Density
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {p l q : ℝ}

lemma z_injective {n : ℕ} (hi : Function.Injective (val A n l)) (q : ℝ) :
    Z A l q n = (∑ i, A.p i ^ q)^n := by
  have hw (x : Word α n) : weight A l n (val A n l x) = (letters A n).wt x := by
    simp only [weight,fiberMass,hi.eq_iff]
    simp
  rw [Z,atoms,sum_image hi.injOn]
  simp_rw [hw]
  calc
    _ = ∑ x : Word α n, ∏ i, (A.p (x i))^q := by
      apply sum_congr rfl
      intro x _
      exact (Real.finsetProd_rpow univ (fun i => A.p (x i)) (fun i _ => (A.pos (x i)).le) q).symm
    _ = ∏ _ : Fin n, (∑ i, A.p i ^ q) :=
      (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ i => A.p i ^ q)).symm
    _ = _ := by simp

lemma h_injective (hi : ∀ n, Function.Injective (val A n l)) (q : ℝ) :
    h A l q = -log (∑ i, A.p i ^ q) / (q-1) := by
  have he (n : ℕ) : H A l q (n+1) / ((n:ℝ)+1) = -log (∑ i, A.p i ^ q) / (q-1) := by
    rw [H,z_injective A (hi _) q,Real.log_pow,Nat.cast_succ,neg_mul_eq_mul_neg,
      mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]
  simp only [h,he,ciInf_const]

lemma binary_h (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) (q : ℝ) :
    h (binary hp hp') l q = -log (p^q+(1-p)^q) / (q-1) := by
  have hi (n : ℕ) : Function.Injective (val (binary hp hp') n l) := Overlap.value_injective hd n
  simpa [binary,wt,add_comm] using h_injective _ hi q

lemma nonexceptional (hl : 1/2 < l) (hu : l < 1) (hd : NoOverlap l) :
    ¬ IsPisot l⁻¹ ∧ ¬ IsSalem l⁻¹ := by
  have hl0 : 0 < l := by linarith
  have ha := (one_lt_inv₀ hl0).mpr hu
  have ha' : l⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith
  have hd' : NoOverlap (l⁻¹)⁻¹ := by rwa [inv_inv]
  constructor
  · rintro ⟨_,P,_,hz,hm,hc⟩
    exact collision_of_closed_disk ha ha' hz hm (fun z h ne => (hc z h ne).le) hd'
  · rintro ⟨_,P,_,hz,hm,hc,_⟩
    exact collision_of_closed_disk ha ha' hz hm hc hd'

lemma binary_d (hp : 0 < p) (hp' : p < 1) (i : Bool) :
    IsAlgebraic ℚ ((binary hp hp').d i) := by
  cases i
  · exact isAlgebraic_zero
  · exact isAlgebraic_one

theorem binary_square_iff (hl : 1/2 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l)
    (hd : NoOverlap l) (hp : 0 < p) (hp' : p < 1) :
    HasDensityIn (bernoulliConv l p) 2 ↔ p^2+(1-p)^2 < l := by
  have hl0 : 0 < l := by linarith
  have ha' : l⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith
  obtain ⟨h1,h2⟩ := nonexceptional hl hu hd
  have he := Square.square_iff _ ((one_lt_inv₀ hl0).mpr hu) ha' ha.inv h1 h2 (binary_d hp hp')
  rw [inv_inv,binary_law,binary_h hd hp hp',Real.log_inv] at he
  norm_num at he
  rw [he,Real.log_lt_log_iff (by positivity) hl0]

theorem square_two_thirds (hp : 0 < p) (hp' : p < 1) :
    HasDensityIn (bernoulliConv (2/3) p) 2 ↔ |p - 1/2| < √3 / 6 := by
  have ha : IsAlgebraic ℚ (2/3:ℝ) := by
    simpa using isAlgebraic_algebraMap (A := ℝ) (2/3:ℚ)
  have hd : NoOverlap (2/3) := by
    apply noOverlap_of_not_integral
    intro hi
    have ht : IsIntegral ℤ (((2/3:ℚ)):ℝ) := by norm_num; exact hi
    rw [isIntegral_ratCast_iff] at ht
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
    change (z:ℚ) = 2/3 at hz
    have he : 3*z = 2 := by exact_mod_cast (show 3*(z:ℚ) = 2 by rw [hz]; norm_num)
    omega
  rw [binary_square_iff (by norm_num) (by norm_num) ha hd hp hp',
    lt_div_iff₀ (by norm_num : (0:ℝ)<6),Real.lt_sqrt (by positivity),mul_pow,sq_abs]
  constructor <;> intro h <;> nlinarith

end
end Astra.Renyi
#print axioms Astra.Renyi.binary_square_iff
#print axioms Astra.Renyi.square_two_thirds
