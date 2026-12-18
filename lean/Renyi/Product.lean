import Renyi.Atoms

/-! # Concatenating two exact observations -/

open Finset Real
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

def pairs (m n : ℕ) := (atoms A l m) ×ˢ (atoms A l n)
def productWeight (m n : ℕ) (p : ℝ × ℝ) := weight A l m p.1 * weight A l n p.2
def total (m : ℕ) (p : ℝ × ℝ) := p.1 + l^m * p.2
def fiber (m n : ℕ) (z : ℝ) := (pairs A l m n).filter (fun p => total l m p = z)

lemma product_pos {m n : ℕ} {p} (hp : p ∈ pairs A l m n) :
    0 < productWeight A l m n p :=
  mul_pos (weight_pos _ _ (mem_product.mp hp).1) (weight_pos _ _ (mem_product.mp hp).2)

lemma total_mem (m n : ℕ) (p) (hp : p ∈ pairs A l m n) :
    total l m p ∈ atoms A l (m+n) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨Fin.append u v,mem_univ _,append_value A l u v⟩

lemma product_grouped (m n : ℕ) (g : ℝ → ℝ) :
    ∑ a ∈ atoms A l (m+n), weight A l (m+n) a * g a =
    ∑ p ∈ pairs A l m n, productWeight A l m n p * g (total l m p) := by
  rw [grouped,← (Fin.appendEquiv (α := α) m n).sum_comp, Fintype.sum_prod_type,
    pairs,sum_product]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,append_wt,append_value,productWeight,total,mul_assoc]
  simp_rw [← mul_sum]
  rw [grouped A l m (fun x => ∑ y ∈ atoms A l n, weight A l n y * g (x+l^m*y))]
  exact sum_congr rfl fun u _ => congrArg _ (grouped A l n
    (fun y => g (val A m l u + l^m*y))).symm

lemma weight_concat (m n : ℕ) (z : ℝ) (hz : z ∈ atoms A l (m+n)) :
    weight A l (m+n) z = ∑ p ∈ fiber A l m n z, productWeight A l m n p := by
  have h := product_grouped A l m n (fun a => if a = z then 1 else 0)
  simpa [fiber,sum_filter,mul_ite,hz] using h

lemma z_product (q : ℝ) (m n : ℕ) :
    ∑ z ∈ atoms A l (m+n), ∑ p ∈ fiber A l m n z, productWeight A l m n p ^ q =
      Z A l q m * Z A l q n := by
  unfold fiber
  rw [sum_fiberwise_of_maps_to (total_mem A l m n),pairs,sum_product,Z,Z,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y hy =>
    Real.mul_rpow (weight_pos _ _ hx).le (weight_pos _ _ hy).le

lemma z_lower {q : ℝ} (hq : 1 < q) (m n : ℕ) :
    Z A l q m * Z A l q n ≤ Z A l q (m+n) := by
  rw [← z_product]
  refine sum_le_sum fun z hz => ?_
  rw [weight_concat A l m n z hz]
  exact sum_pow_le (fun _ hp => (product_pos A l (mem_filter.mp hp).1).le) hq

lemma fiber_card (hl : 0 < l) {m : ℕ} {K : ℝ}
    (hk : ListBound A l (val A m l) K) (n : ℕ) (z : ℝ) :
    ((fiber A l m n z).card:ℝ) ≤ K := by
  obtain ⟨L,hL,hm⟩ := hk n z
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)) hL
  · rintro ⟨x,y⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact hm u v he
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ ht (rfl : x = u)
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm
    have hy : y = v := mul_left_cancel₀ (pow_pos hl m).ne' (add_left_cancel he)
    rw [hy]

lemma z_upper (hl : 0 < l) {q : ℝ} (hq : 1 < q) {m : ℕ} {K : ℝ}
    (hk : ListBound A l (val A m l) K) (n : ℕ) :
    Z A l q (m+n) ≤ K ^ (q-1) * (Z A l q m * Z A l q n) := by
  rw [← z_product,mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [weight_concat A l m n z hz]
  have hp : ∀ p ∈ fiber A l m n z, 0 ≤ productWeight A l m n p :=
    fun _ h => (product_pos A l (mem_filter.mp h).1).le
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hq.le hp).trans ?_
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) (fiber_card A l hl hk n z) (by linarith))
    (sum_nonneg fun p h => Real.rpow_nonneg (hp p h) _)

end
end Astra.Renyi
