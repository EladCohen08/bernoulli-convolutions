import Renyi.OFront

/-! # Exponential rewards indexed by a single delay -/
open Finset Real Function
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section

variable {Ω : Type} {T : ℕ → Ω → Prop} {N d m H K : ℕ} {g : ℝ} {J : Finset ℕ}

def count (T : ℕ → Ω → Prop) (d m : ℕ) (w : Fin N → Ω) :=
  ∑ i : Fin N, if i.val+d < m then flag (T d (w i)) else 0

def purse (T : ℕ → Ω → Prop) (g : ℝ) (d m : ℕ) (w : Fin N → Ω) :=
  exp (g * count T d m w)

lemma purse_pos (T : ℕ → Ω → Prop) (g : ℝ) (d m : ℕ) (w : Fin N → Ω) : 0 < purse T g d m w :=
  exp_pos _

lemma purse_initial (T : ℕ → Ω → Prop) (g : ℝ) (d : ℕ) (w : Fin N → Ω) :
    purse T g d 0 w = 1 := by simp [purse,count]

lemma purse_free (T : ℕ → Ω → Prop) (g : ℝ) {i : Fin N} (h : m ≤ i.val+d)
    (w : Fin N → Ω) (v : Ω) :
    purse T g d m (update w i v) = purse T g d m w := by
  unfold purse count
  refine congrArg (fun b : ℝ => exp (g*b)) (sum_congr rfl fun j _ => ?_)
  by_cases e : j=i
  · simp [e,not_lt.mpr h]
  rw [update_of_ne e]

lemma purse_early (T : ℕ → Ω → Prop) (g : ℝ) (hm : m < d) (w : Fin N → Ω) :
    purse T g d (m+1) w = purse T g d m w := by
  unfold purse count
  refine congrArg (fun b : ℝ => exp (g*b)) (sum_congr rfl fun i _ => ?_)
  rw [ite_eq_right (by omega : ¬ i.val+d < m+1),ite_eq_right (by omega : ¬ i.val+d < m)]

lemma purse_step (T : ℕ → Ω → Prop) (g : ℝ) {i : Fin N} (h : i.val+d = m)
    (w : Fin N → Ω) :
    purse T g d (m+1) w = purse T g d m w * exp (g*flag (T d (w i))) := by
  let f := fun j : Fin N => flag (T d (w j))
  have he (j : Fin N) : (if j.val+d < m+1 then f j else 0) =
      (if j.val+d < m then f j else 0) + if j=i then f i else 0 := by
    by_cases hj : j=i
    · simp [hj,h]
    rw [ite_eq_right hj,add_zero]
    have hn : j.val ≠ i.val := fun e => hj (Fin.ext e)
    simp only [show j.val+d < m+1 ↔ j.val+d < m by omega]
  unfold purse count
  rw [sum_congr rfl (fun j _ => he j),sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),
    mul_add,exp_add]

lemma purse_total (ht : ∀ x, ∃ d ∈ J, T d x) (hj : ∀ d ∈ J, d ≤ H)
    (w : Fin (H+H) → Ω) :
    H ≤ ∑ d ∈ J, count T d (H+H) w := by
  let f := fun (i : Fin (H+H)) d => if i.val+d < H+H then flag (T d (w i)) else 0
  have hf (i d) : 0 ≤ f i d := by unfold f; split; exact flag_nonneg _; exact le_rfl
  let U := univ.filter fun i : Fin (H+H) => i.val < H
  have hm : U.card = H := by
    have he : U = univ.image (fun i : Fin H => i.castAdd H) := by
      ext i
      simp only [U,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · exact fun h => ⟨⟨i,h⟩,rfl⟩
      rintro ⟨i,rfl⟩
      exact i.isLt
    rw [he,card_image_of_injective _ (Fin.castAdd_injective H _),card_univ,Fintype.card_fin]
  have hx (i) (hi : i ∈ U) : 1 ≤ ∑ d ∈ J, f i d := by
    obtain ⟨d,hd,he⟩ := ht (w i)
    refine le_trans ?_ (single_le_sum (f := f i) (fun _ _ => hf _ _) hd)
    have hu := Nat.add_lt_add_of_lt_of_le (mem_filter.mp hi).2 (hj d hd)
    simp [f,hu,he]
  have he := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul,hm,mul_one] at he
  unfold count
  rw [sum_comm]
  exact he.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    sum_nonneg fun _ _ => hf _ _)

lemma purse_pay (ht : ∀ x, ∃ d ∈ J, T d x) (hj : ∀ d ∈ J, d ≤ H) (hk : J.card ≤ K)
    (hn : J.Nonempty) (hg : 0 ≤ g) (w : Fin (H+H) → Ω) :
    exp (g*H/K) ≤ ∑ d ∈ J, purse T g d (H+H) w := by
  obtain ⟨d,hd,hmax⟩ := J.exists_max_image (fun d => count T d (H+H) w) hn
  have hp : 0 < (K:ℝ) := by exact_mod_cast (card_pos.mpr hn).trans_le hk
  have hx : 0 ≤ count T d (H+H) w :=
    sum_nonneg fun i _ => by split; exact flag_nonneg _; exact le_rfl
  have hh := (purse_total ht hj w).trans (sum_le_card_nsmul J _ _ hmax)
  rw [nsmul_eq_mul] at hh
  refine le_trans ?_ (single_le_sum (f := fun d => purse T g d (H+H) w)
    (fun _ _ => (purse_pos ..).le) hd)
  rw [purse,exp_le_exp,div_le_iff₀ hp,mul_assoc,mul_comm (count ..)]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hx)) hg

end
end Astra.Orders
