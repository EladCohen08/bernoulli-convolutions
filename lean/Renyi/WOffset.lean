import Renyi.WDrop

/-! # The arithmetic of normalized prefix differences -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {β δ s t v : ℝ} {m n : ℕ} {A : Alphabet α}

def Occur (A : Alphabet α) (β : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ x y : Word α n, β^n * (val A n β⁻¹ x - val A n β⁻¹ y) = t

def Offset (A : Alphabet α) (β t : ℝ) : Prop := ∃ n, Occur A β n t

def Shift (A : Alphabet α) (β : ℝ) (m : ℕ) (s : ℝ) : Prop :=
  ∀ n ≤ m, ∀ t, Occur A β n t → Offset A β (t+s)

lemma Occur.zero (A : Alphabet α) (β : ℝ) (n : ℕ) : Occur A β n 0 :=
  ⟨fun _ => A.left,fun _ => A.left,by simp⟩

lemma Occur.neg (h : Occur A β n t) : Occur A β n (-t) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨y,x,by ring⟩

lemma Occur.join (hx : Occur A β m s) (hy : Occur A β n t) (hb : 1 < β) :
    Occur A β (m+n) (β^n*s+t) := by
  obtain ⟨x,y,rfl⟩ := hx
  obtain ⟨u,v,rfl⟩ := hy
  have hp : 0 < β := by linarith
  refine ⟨Fin.append x u,Fin.append y v,?_⟩
  rw [Many.append_value,Many.append_value,pow_add,inv_pow]
  field_simp
  ring

lemma Occur.scale (h : Occur A β m s) (hb : 1 < β) (n : ℕ) :
    Occur A β (m+n) (β^n*s) := by
  simpa only [add_zero] using h.join (Occur.zero _ _ n) hb

lemma offset_power (A : Alphabet α) (hb : 1 < β) (n : ℕ) :
    Offset A β (β^(n+1)) := by
  have h : Occur A β 1 β := ⟨fun _ => A.right,fun _ => A.left,by
    simp [Many.val,Many.term,A.one,A.zero]⟩
  exact ⟨1+n,by simpa only [pow_succ] using h.scale hb n⟩

lemma Shift.mem (h : Shift A β m s) : Offset A β s := by
  simpa only [zero_add] using h 0 (Nat.zero_le _) 0 (Occur.zero _ _ _)

lemma Shift.neg (h : Shift A β m s) : Shift A β m (-s) := by
  intro n hn t ht
  obtain ⟨k,hk⟩ := h n hn _ ht.neg
  exact ⟨k,by simpa [add_comm] using hk.neg⟩

lemma Occur.shift (h : Occur A β m s) (hb : 1 < β) {k : ℕ} (hk : n ≤ k) :
    Shift A β n (β^k*s) := by
  intro l hl t ht
  have he := (h.scale hb (k-l)).join ht hb
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (hl.trans hk),add_comm (β^k*s)] at he
  exact ⟨_,he⟩

lemma small_occur (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A β ρ) (hb : 1 < β)
    (hd : 0 < δ) : ∃ m s, Occur A β m s ∧ 0 < s ∧ s < δ := by
  have he := h δ hd
  unfold Gap at he
  push Not at he
  obtain ⟨m,x,y,hs,hn⟩ := he
  have hp : 0 < β := by linarith
  let t := β^m*(val A m β⁻¹ x-val A m β⁻¹ y)
  have ho : Occur A β m t := ⟨x,y,rfl⟩
  have ht : 0 < |t| := abs_pos.mpr (mul_ne_zero (pow_ne_zero _ hp.ne') (sub_ne_zero.mpr hn))
  refine ⟨m,|t|,?_,ht,by rw [show |t| = _ from abs_mul _ _,abs_of_pos (pow_pos hp m)];exact hs⟩
  rcases le_total 0 t with h'|h'
  · rwa [abs_of_nonneg h']
  · rw [abs_of_nonpos h']
    exact ho.neg

lemma padded_shifts (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A β ρ) (hb : 1 < β)
    (hd : 0 < δ) (n : ℕ) :
    ∃ s, δ/β < s ∧ s ≤ δ ∧ Shift A β n s ∧ Shift A β n (β*s) := by
  have hp : 0 < β := by linarith
  obtain ⟨m,t,ht,ht0,ht1⟩ := small_occur h hb
    (show 0 < δ/β^n by positivity)
  have hn : β^n < δ/t := by
    rw [lt_div_iff₀ ht0,mul_comm]
    exact (lt_div_iff₀ (pow_pos hp n)).mp ht1
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans hn.le) hb
  have hnk : n ≤ k := by
    by_contra! hh
    exact hk'.not_ge (hn.le.trans' (pow_le_pow_right₀ hb.le hh))
  refine ⟨β^k*t,?_,(le_div_iff₀ ht0).mp hk,ht.shift hb hnk,?_⟩
  · rw [div_lt_iff₀ hp]
    rw [div_lt_iff₀ ht0,pow_succ] at hk'
    linarith only [hk']
  · rw [← mul_assoc,← pow_succ']
    exact ht.shift hb (Nat.le_succ_of_le hnk)

end
end Astra.Spacing
