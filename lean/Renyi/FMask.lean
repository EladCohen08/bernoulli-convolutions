import Renyi.FSample

/-!
# Sparse masks allow few exact values per bin at most starting positions

A common mask is imposed on the *absolute* time axis. A separate exceptional
set is permitted at every starting position. No independence of the
different subwords of a word is used in this argument.
-/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
open Orders (block)
noncomputable section
variable {α I : Type} [Fintype α] {A : Alphabet α} {n M J : ℕ} {β δ : ℝ}

lemma select_values {Ω : Type} [Fintype Ω] (X : Ω → ℝ) (E : Ω → Prop) [DecidablePred E]
    {h : ℕ} (hh : h ≤ ((univ.filter E).image X).card) :
    ∃ f : Fin h → Ω, (∀ i, E (f i)) ∧ Function.Injective (X ∘ f) := by
  let s := (univ.filter E).image X
  have hl : Fintype.card (Fin h) ≤ Fintype.card s := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hh
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hl
  have ha (i : Fin h) : ∃ x, E x ∧ X x = (v i).val := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (v i).property
    exact ⟨x,(mem_filter.mp hx).2,he⟩
  choose f hf hf' using ha
  refine ⟨f,hf,fun i j he => v.injective (Subtype.ext ?_)⟩
  exact (hf' i).symm.trans (he.trans (hf' j))

namespace Test
variable (S : Test A β δ)

def allowed (M J : ℕ) (s : Finset ℕ) (k : ℕ) (x : Word α n) :=
  ∑ j ∈ Ico M J, flag (S.occ j x ∧ k+j ∉ s) ≤ S.T.ε/2*n

def thin (n M J : ℕ) (s : Finset ℕ) (k : ℕ) :=
  ∀ c : ℤ, (((univ.filter (fun x => S.allowed M J s k x ∧
    Orders.bin A β n x = c)).image (block A β n)).card:ℝ) ≤ exp (3*δ*n)

variable {s : Finset ℕ}

lemma sample_dense {k : ℕ} (hd : ¬S.thin n M J s k) :
    ∃ f : Fin (⌊exp (3*δ*n)⌋₊+1) → Word α n, (∀ i, S.allowed M J s k (f i)) ∧
      (∀ i j, Orders.bin A β n (f i) = Orders.bin A β n (f j)) ∧
      Function.Injective (block A β n ∘ f) := by
  unfold thin at hd
  push Not at hd
  obtain ⟨c,hc⟩ := hd
  have hh := (Nat.floor_lt (exp_pos _).le).mpr hc
  obtain ⟨f,hf,hf'⟩ := select_values (block A β n)
    (fun x => S.allowed M J s k x ∧ Orders.bin A β n x = c) (Nat.succ_le_of_lt hh)
  exact ⟨f,fun i => (hf i).1,fun i j => (hf i).2.trans (hf j).2.symm,hf'⟩

variable [Fintype I]

lemma mask (hn : n ≤ M) (hm : M ≤ J) (hJ : Resolved β (block A β n) J)
    (hgap : log 41 + (M-n:ℕ)*log β ≤ δ*n)
    (k : I → ℕ) (hk : Function.Injective k) (hd : ∀ i, ¬S.thin n M J s (k i)) :
    S.T.ε*Fintype.card I ≤ 2*S.cap*s.card := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    rw [Fintype.card_eq_zero,Nat.cast_zero,mul_zero]
    have := S.cap_pos
    positivity
  | inr he =>
    by_contra! h
    let a := ⌊exp (3*δ*n)⌋₊+1
    have ha : 0 < a := Nat.succ_pos _
    have hi : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
    choose f hf hc hinj using fun i => S.sample_dense (hd i)
    let w : I × Fin a → Word α n := fun x => f x.1 x.2
    let R := uniformPair I (Fin a)
    have hb : log a ≤ R.CI (Orders.bin A β n ∘ w) (block A β n ∘ w) := by
      have hb' := lower_sample (Orders.bin A β n ∘ w) (block A β n ∘ w) hc hinj
      rw [Fintype.card_fin] at hb'
      exact hb'
    have hs := mask_squared (W := Fin a) s k hk
      (fun j x => S.occ j (w x)) (Ico M J)
      (fun x => S.occ_bound (w x) M J) (E := S.T.ε/2*n) (fun x => hf x.1 x.2)
    have hy : (s.card:ℝ)/Fintype.card I*S.cap ≤ S.T.ε/2 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity : 0 < (Fintype.card I:ℝ))).mpr (by linarith)
    have hs' : ∑ j ∈ Ico M J, (R.pr (fun x => S.occ j (w x)))^2 ≤ S.T.ε*n := by
      refine hs.trans ?_
      linarith only [mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) n)]
    have ht := hb.trans (S.check uniformPair_full w hn hm hJ hgap hs')
    have hz : exp (3*δ*n) < (a:ℝ) := by
      unfold a
      rw [Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact hz.not_ge ((log_le_iff_le_exp (by positivity : 0 < (a:ℝ))).mp ht)

end Test
end
end Astra.Free
