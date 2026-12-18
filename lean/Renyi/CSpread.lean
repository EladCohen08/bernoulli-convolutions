import Renyi.CPeriodic

/-! # Interleaving all translates of one periodic subseries -/
open Real Finset MeasureTheory Filter Topology
open Complex (I)
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet Word letters law)
open Orders (Grouping)
noncomputable section

lemma split_range_prod (f : ℕ → ℝ) (k n : ℕ) :
    ∏ i ∈ range n, ∏ j ∈ range k, f (k*i+j) = ∏ v ∈ range (k*n), f v := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,Nat.mul_succ,prod_range_add]

lemma spread_prod (f : ℕ → ℝ) (m k n : ℕ) :
    ∏ j ∈ range k, ∏ i ∈ range n, ∏ r ∈ range m, f (k*i+j+r) =
      ∏ r ∈ range m, ∏ v ∈ range (k*n), f (v+r) := by
  rw [Finset.prod_comm]
  simp_rw [show ∀ i : ℕ, ∏ j ∈ range k, ∏ r ∈ range m, f (k*i+j+r) =
    ∏ r ∈ range m, ∏ j ∈ range k, f (k*i+j+r) from fun _ => Finset.prod_comm]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun r _ => split_range_prod (fun v => f (v+r)) k n

variable {α : Type} [Fintype α] {A : Alphabet α} {l : ℝ} {m : ℕ}

lemma word_factor (A : Alphabet α) (l t : ℝ) (m : ℕ) :
    (∑ x, ((letters A m).wt x:ℂ) * Complex.exp (((t * Many.val A m l x:ℝ):ℂ)*I)) =
      ∏ i ∈ range m, Many.factor A (t*l^i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  unfold Many.factor
  rw [Fintype.prod_sum (κ := fun _ : Fin m => α)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,← Complex.exp_sum]
  simp only [Tensor.Law.wt,letters,Many.val,Many.term,mul_sum,Complex.ofReal_prod,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc,sum_mul]

variable [MeasurableSpace α] [MeasurableSingletonClass α] (B : Grouping A l m)

lemma group_factor (t : ℝ) :
    ‖Many.factor B.A (B.b*t)‖ = ∏ i ∈ range m, ‖Many.factor A (t*l^i)‖ := by
  have he : (∏ i ∈ range m, Many.factor A (t*l^i)) =
      Complex.exp (((t*B.c:ℝ):ℂ)*I) * Many.factor B.A (B.b*t) := by
    rw [← word_factor,Many.factor,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [B.weights,Orders.bundle_weight,B.digits,show t*(B.c+B.b*B.A.d x) =
      t*B.c+(B.b*t)*B.A.d x by ring,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [← norm_prod,he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

lemma spread_lower (hl : 0 < l) (hu : l < 1) (k n : ℕ) (t : ℝ) :
    ‖charFun (law A l) t‖^m ≤
    ∏ j ∈ range k, ‖∏ i ∈ range n, Many.factor B.A ((B.b*(t*l^j))*(l^k)^i)‖ := by
  let f := fun i : ℕ => ‖Many.factor A (t*l^i)‖
  have hx (j i : ℕ) : ‖Many.factor B.A ((B.b*(t*l^j))*(l^k)^i)‖ =
      ∏ r ∈ range m, f (k*i+j+r) := by
    rw [mul_assoc B.b,group_factor B]
    refine prod_congr rfl fun r _ => ?_
    unfold f
    rw [pow_add,pow_add,pow_mul]
    ring_nf
  simp_rw [norm_prod,hx]
  rw [spread_prod,← card_range m,← prod_const,card_range]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
  have hi : Set.InjOn (fun v : ℕ => v+r) (range (k*n)) := fun _ _ _ _ e =>
    Nat.add_right_cancel e
  have ht := Many.norm_charFun_le_prod A hl.le hu t ((range (k*n)).image fun v => v+r)
  rw [prod_image hi] at ht
  exact ht

end
end Astra.Regularity
