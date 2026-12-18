import Renyi.FSmall

/-! # Inserting a constrained subword at an arbitrary position -/
open Finset Real
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {Ω : Type} [Fintype Ω] {P : Law Ω} {q a b D : ℝ} {F : Ω → ℝ}
  {c d : Ω → ℤ}

lemma move_budget (hq : 1 < q) (hf : ∀ x, 0 ≤ F x) (h : Budget q (batch P c F) a)
    {z : ℤ → ℝ} (hd : 0 ≤ D) (he : ∀ x, |(c x:ℝ) - z (d x)| ≤ D) :
    Budget q (batch P d F) ((2*D+1)^(q-1)*a) := by
  rw [← pile_batch] at h
  have h' := rows hq (fun x => mul_nonneg (P.pos x) (hf x)) h
    (K := fun x i => flag (d x = i)) (fun _ _ => flag_nonneg _) zero_le_one
    (fun _ => point hq _) (z := z) hd (by
      intro x i hi
      have hi' : d x = i := Classical.byContradiction fun hn => hi (flag_false hn)
      rw [← hi']; exact he x)
  rw [mul_one] at h'
  simp only [mul_assoc] at h'
  exact h'

lemma affine_budget (hq : 1 < q) (hf : ∀ x, 0 ≤ F x) (X Y : Ω → ℝ)
    (h : Budget q (batch P (fun x => ⌊X x⌋) F) a)
    (hb : 1 ≤ b) (z : ℝ) (he : ∀ x, Y x = z + b*X x) :
    Budget q (batch P (fun x => ⌊Y x⌋) F) ((5:ℝ)^(q-1)*a) := by
  have h0 : 0 < b := by linarith
  rw [show (5:ℝ) = 2*2+1 by norm_num]
  refine move_budget hq hf h (z := fun i => (i-z)/b) (by norm_num) ?_
  intro x
  have hy := Int.floor_le (Y x)
  have hy' := Int.lt_floor_add_one (Y x)
  have hh : |X x - (⌊Y x⌋-z)/b| ≤ 1 := by
    rw [← mul_le_mul_iff_left₀ h0,← abs_of_pos h0,← abs_mul,abs_of_pos h0,
      sub_mul,div_mul_cancel₀ _ h0.ne']
    apply abs_le.mpr
    constructor <;> linarith [he x]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
    Int.floor_le (X x),Int.lt_floor_add_one (X x)]

lemma mean_budget (P : Law Ω) (hq : 1 < q) {I : Type} {K : Ω → I → ℝ}
    (hn : ∀ x i, 0 ≤ K x i) (hb : ∀ x, Budget q (K x) a) :
    Budget q (fun i => P.E (fun x => K x i)) a := by
  have hh := blend (s := univ) hq.le (fun x _ => P.pos x) (fun x _ => hn x) (fun x _ => hb x)
  rwa [P.total,one_rpow,one_mul] at hh

variable {α : Type} [Fintype α] {A : Alphabet α} {n M J k d' : ℕ} {β δ : ℝ}
    {S : Test A β δ} {s : Finset ℕ}

lemma Cut.insert_budget (C : Cut A β n M d') (hq : 1 < q)
    (hd : d'+n ≤ M) (h : S.thin n M J s k) :
    Budget q (batch (wordLaw A M) (Orders.bin A β M)
      (fun x => flag (S.allowed M J s k (C.read x))))
      ((5:ℝ)^(q-1)*smallCost A β q δ n) := by
  let f := fun x : Word α n => flag (S.allowed M J s k x)
  let Y := fun x y => tip A β M (C.put x y)
  let K := fun x => batch (wordLaw A n) (fun y => ⌊Y x y⌋) f
  have hK (x : Word α M) : Budget q (K x) ((5:ℝ)^(q-1)*smallCost A β q δ n) := by
    refine affine_budget hq (fun _ => flag_nonneg _) (tip A β n) (Y x) (sub_budget hq h)
      (one_le_pow₀ (n := M-(d'+n)) S.hb.le)
      (β^M * (block A β M x - β⁻¹^d'*block A β n (C.read x))) ?_
    intro y
    have h0 : 0 < β := by linarith [S.hb]
    have ht : β^M * β⁻¹^d' = β^(M-(d'+n))*β^n := by
      rw [inv_pow,← div_eq_mul_inv,div_eq_iff (by positivity)]
      rw [← pow_add,← pow_add,show M-(d'+n)+n+d'=M by omega]
    unfold Y tip
    rw [C.change]
    linear_combination (block A β n y) * ht
  have h1 := mean_budget (wordLaw A M) hq
    (K := K) (fun _ => batch_nn _ _ fun _ => flag_nonneg _) hK
  refine h1.mono (by linarith) (batch_nn _ _ (fun _ => flag_nonneg _)) ?_
  intro i
  unfold batch
  rw [← C.replace]
  exact le_of_eq (Law.cong _ fun x => Law.cong _ fun y => by
    simp only [C.get,f,Y,Orders.bin])

end
end Astra.Free
