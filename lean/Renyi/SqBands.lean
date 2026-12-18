import Renyi.SqSpan

/-! # Only boundedly many bands of distances occur for a finite alphabet

Band j contains distances between B^(-j-1)/128 and B^(-j)/128.
For a block of n digits we take B = β^n. The bound counts occupied
bands. There is no bound on the last index.
-/
open NumberField Height Real Finset IntermediateField
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} {B β : ℝ} {n : ℕ}

def Occupied (B : ℝ) (X : Ω → ℝ) (j : ℕ) :=
  ∃ x y, B^j * |X x-X y| ≤ 1/128 ∧ 1/128 < B^(j+1) * |X x-X y|

structure Delays (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) : Prop where
  zero : 0 ∈ J
  has : ∀ j : ℕ, Occupied B X j → j ∈ J

namespace Scales

lemma band_gap {i j M : ℕ} (hb : 1 ≤ B) (hij : i + 1 + M ≤ j)
    {x y : ℝ} (hx : 1/128 < B^(i+1) * |x|) (hy : B^j * |y| ≤ 1/128) :
    B^M * |y| ≤ |x| := by
  apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < B) (i+1))
  rw [← mul_assoc,← pow_add]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hij) (abs_nonneg y))
    (hy.trans hx.le)

lemma color_bound (S : Set ℕ) (M m : ℕ) (hm : 0 < M)
    (h : ∀ I : Finset ℕ, ↑I ⊆ S →
      (∀ i ∈ I, ∀ j ∈ I, i < j → i+M ≤ j) → I.card ≤ m) :
    ∃ J : Finset ℕ, J.card ≤ M*m+1 ∧ 0 ∈ J ∧ ∀ j ∈ S, j ∈ J := by
  have ht (I : Finset ℕ) (hi : ↑I ⊆ S) : I.card ≤ M*m := by
    have hg : ∀ i ∈ I, i%M ∈ range M := fun i _ => mem_range.mpr (Nat.mod_lt _ hm)
    have hh (r : ℕ) : (I.filter fun i => i%M = r).card ≤ m := by
      apply h _ (fun _ h => hi (mem_filter.mp h).1)
      intro i he j hf hlt
      have heq : Nat.ModEq M j i := (mem_filter.mp hf).2.trans (mem_filter.mp he).2.symm
      exact le_of_not_gt fun hy => hlt.not_ge (heq.le_of_lt_add hy)
    have hv := sum_le_sum (s := range M) (fun i _ => hh i)
    simpa using (sum_fiberwise_of_maps_to hg (fun _ => (1:ℕ))).symm.trans_le
      (by simpa using hv : (∑ r ∈ range M, ∑ _i ∈ I with _i%M = r, (1:ℕ)) ≤ M*m)
  have hf : S.Finite := by
    by_contra hbad
    obtain ⟨I,hi,hc⟩ := Set.Infinite.exists_subset_card_eq hbad (M*m+1)
    have := ht I hi
    omega
  exact ⟨insert 0 hf.toFinset,(card_insert_le ..).trans (Nat.add_le_add_right
    (ht _ (fun _ h => hf.mem_toFinset.mp h)) _),mem_insert_self ..,
    fun _ h => mem_insert_of_mem (hf.mem_toFinset.mpr h)⟩

variable (L : IntermediateField ℚ ℝ) [NumberField L] [Fintype ι]

theorem delays_from_coeff (hb : 1 < β) {C : ℝ} (hc : 0 < C) :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ z : ι → ℝ, ∀ (Ω : Type) (_ : Nonempty Ω) (X : Ω → ℝ),
      (∀ x y, ∃ v : ι → L, (∀ a, logHeight₁ (v a) ≤ C*n) ∧ X x-X y = form L univ z v) →
      ∃ J, J.card ≤ K ∧ Delays (β^n) X J := by
  obtain ⟨D,_,h⟩ := short_chain (ι := ι) L (Fintype.card ι) hc
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (exp D) hb
  refine ⟨(M+1)*Fintype.card ι+1,?_⟩
  intro n hn z Ω _ X hx
  have hp : exp (D*n) ≤ (β^n)^M := by
    rw [mul_comm,exp_nat_mul,← pow_mul, mul_comm n M,pow_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hM.le n
  have hg (I : Finset ℕ) (hi : ↑I ⊆ {j | Occupied (β^n) X j})
      (hr : ∀ i ∈ I, ∀ j ∈ I, i < j → i+(M+1) ≤ j) : I.card ≤ Fintype.card ι := by
    have h1 (i : ℕ) (he : i ∈ I) : ∃ v : ι → L, (∀ a, logHeight₁ (v a) ≤ C*n) ∧
        (β^n)^i * |form L univ z v| ≤ 1/128 ∧ 1/128 < (β^n)^(i+1) * |form L univ z v| := by
      obtain ⟨x,y,hx',hy⟩ := hi he
      obtain ⟨v,hv,e⟩ := hx x y
      exact ⟨v,hv,e ▸ hx',e ▸ hy⟩
    choose! v hv hw using h1
    apply h n hn univ (by simp) z I v hv
    · intro i he
      by_contra! h0
      have heq := le_antisymm h0 (abs_nonneg _)
      have := (hw i he).2
      rw [heq,mul_zero] at this
      norm_num at this
    · intro i he j he' hij
      refine (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans ?_
      have := hr i he j he' hij
      exact band_gap (one_le_pow₀ hb.le) (by omega : i+1+M ≤ j) (hw i he).2 (hw j he').1
  obtain ⟨J,hJ,h0,hj⟩ := color_bound _ _ _ (Nat.succ_pos M) hg
  exact ⟨J,hJ,h0,hj⟩

end Scales
end
end Astra.Square
