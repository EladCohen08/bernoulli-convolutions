import Renyi.CJoin

/-! # A Fourier factorization that allows coincidences in a real digit set -/
open MeasureTheory Filter Topology Finset Real
open Complex (I)
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet law factor)
noncomputable section

variable {α γ δ : Type} [Fintype α] [Fintype γ] [Fintype δ]
  {A : Alphabet α} {B : Alphabet γ} {C : Alphabet δ} {a b : ℝ} (J : Join A B C a b)

include J in
lemma Join.norm_factor (x : ℝ) :
    ‖Many.factor C x‖ = ‖Many.factor A (a*x)‖ * ‖Many.factor B (b*x)‖ := by
  have h : Many.factor C x =
      Complex.exp (((x*J.c:ℝ):ℂ)*I) * (Many.factor A (a*x) * Many.factor B (b*x)) := by
    unfold Many.factor
    rw [← J.e.sum_comp,Fintype.sum_prod_type,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [J.d,J.wt,show x*(J.c+a*A.d i+b*B.d j) =
      x*J.c+(a*x)*(A.d i)+(b*x)*(B.d j) by ring]
    simp only [Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [h,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul]

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [MeasurableSpace δ] [MeasurableSingletonClass δ]

include J in
theorem Join.norm_char {r : ℝ} (hr : 0 < r) (hu : r < 1) (x : ℝ) :
    ‖charFun (law C r) x‖ =
      ‖charFun (law A r) (a*x)‖ * ‖charFun (law B r) (b*x)‖ := by
  refine tendsto_nhds_unique (Many.tendsto_prod_charFun C hr.le hu x).norm
    (((Many.tendsto_prod_charFun A hr.le hu (a*x)).norm.mul
      (Many.tendsto_prod_charFun B hr.le hu (b*x)).norm).congr fun n => ?_)
  simp only [norm_prod,J.norm_factor,mul_assoc,prod_mul_distrib]

omit [MeasurableSpace γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    [MeasurableSingletonClass δ] in
lemma group_norm {r : ℝ} {k : ℕ} (C : Orders.Grouping A r k)
    (hr : 0 < r) (hu : r < 1) (hk : 0 < k) (x : ℝ) :
    ‖charFun (law A r) x‖ = ‖charFun (law C.A (r^k)) (C.b*x)‖ := by
  have he := Orders.grouped_law C hk ((abs_of_pos hr).trans_lt hu) (by positivity)
  let y := C.c / (1-r^k)
  rw [he,show (fun z : ℝ => C.c/(1-r^k)+C.b*z) =
    (fun z => y+z) ∘ (fun z => C.b*z) from rfl,← Measure.map_map
    (by fun_prop) (by fun_prop),charFun_map_const_add,norm_mul,Complex.norm_exp_ofReal_mul_I,
    mul_one,charFun_map_mul]

end
end Astra.Regularity
