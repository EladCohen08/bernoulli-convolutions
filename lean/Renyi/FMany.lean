import Renyi.FOne

/-! # An exponential estimate for a small ball with many active scales -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
  {n M J N r K : ℕ} {S : Test A β δ} {W : Window S n r M J}

structure Skip (S : Test A β δ) (K : ℕ) : Prop where
  pos : 0 < K
  double : 2 ≤ β^K
  room : 2 ≤ S.T.ξ*β^K

lemma skip_exists (S : Test A β δ) : ∃ K, Skip S K := by
  have hp := S.T.hpξ
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (max 2 (2/S.T.ξ)) S.hb
  have hd := (le_max_left _ _).trans hK.le
  have hk : 0 < K := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at hd; norm_num at hd
  exact ⟨K,hk,hd,(div_le_iff₀' hp).mp ((le_max_right _ _).trans hK.le)⟩

namespace Schedule
variable (V : Schedule W N)

def hits (s : Finset ℕ) (x : Fin N → Word α M) := ∑ t ∈ s, flag (V.light t x)

variable {V} [Nonempty (Fin N)] {F : (Fin N → Word α M) → ℝ}
    {l d : ℕ} {s : Finset ℕ}

lemma many_ball (hk : Skip S K)
    (hf : ∀ x, 0 ≤ F x) (hw : V.Known (l*M) F)
    (hd : d ≤ M) (hl : ∀ t ∈ s, l*M ≤ t)
    (hr : ∀ t ∈ s, t+K+d ≤ (l+1)*M)
    (hs : ∀ t ∈ s, ∀ t' ∈ s, t < t' → t+K ≤ t') (z : ℝ) :
    (pastLaw A M N).E (fun x => F x * exp (loss S.T.L * V.hits s x) *
      flag (|old A β l x-z| ≤ 2*β^d)) ≤
    (pastLaw A M N).E (fun x => F x * flag (|old A β l x-z| ≤ 2*β^M)) := by
  have hb := S.hb
  induction s using Finset.induction_on_max generalizing d with
  | empty =>
    apply Law.mono
    intro x
    simp only [hits,sum_empty,mul_zero,exp_zero,mul_one]
    exact mul_le_mul_of_nonneg_left (flag_mono fun h => h.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hd) (by norm_num))) (hf x)
  | insert t s hmax ih =>
    have ht : t ∉ s := fun h => lt_irrefl _ (hmax t h)
    have hlo := hl _ (mem_insert_self t s)
    have hhi := hr _ (mem_insert_self t s)
    have hK := hk.pos
    let a := (l+1)*M-t
    have ha : t+a = (l+1)*M := Nat.add_sub_of_le (by omega)
    have ha' : a ≤ M := by rw [Nat.succ_mul] at ha; omega
    have he : β^K*β^d ≤ β^a := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hb.le (by omega)
    have h1 : 2*β^d ≤ β^a :=
      (mul_le_mul_of_nonneg_right hk.double (by positivity)).trans he
    have h2 : 2*β^d ≤ S.T.ξ*β^a := by
      refine (mul_le_mul_of_nonneg_right hk.room (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he S.T.hpξ.le
    let G := fun x => F x * exp (loss S.T.L * V.hits s x)
    have hg : V.Known t G := by
      intro x y h
      have he : V.hits s x = V.hits s y :=
        sum_congr rfl fun i hi => congrArg flag (h i (hmax i hi).le)
      simp only [G,he,hw x y (fun i hi => h i (hi.trans hlo))]
    have h3 := one_ball (V := V) (l := l) (t := t) (by omega) ha hg
      (fun x => mul_nonneg (hf x) (exp_pos _).le) h2 h1 z
    refine le_trans (le_of_eq ?_) (h3.trans (ih ha'
      (fun i hi => hl i (mem_insert_of_mem hi)) ?_ ?_))
    · apply Law.cong
      intro x
      simp only [G,hits,sum_insert ht,mul_add,exp_add]
      ring
    · intro i hi
      have hi' := hs i (mem_insert_of_mem hi) t (mem_insert_self ..) (hmax i hi)
      omega
    exact fun i hi j hj => hs i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)

lemma threshold_ball (hk : Skip S K)
    (hf : ∀ x, 0 ≤ F x) (hw : V.Known (l*M) F)
    (hl : ∀ t ∈ s, l*M ≤ t)
    (hr : ∀ t ∈ s, t+K ≤ (l+1)*M)
    (hs : ∀ t ∈ s, ∀ t' ∈ s, t < t' → t+K ≤ t') (z c : ℝ) :
    (pastLaw A M N).E (fun x => F x * flag (c ≤ V.hits s x) *
      flag (|old A β l x-z| ≤ 1)) ≤
    exp (-(loss S.T.L*c)) *
      (pastLaw A M N).E (fun x => F x * flag (|old A β l x-z| ≤ 2*β^M)) := by
  rw [exp_neg,le_inv_mul_iff₀ (exp_pos _),← Law.mul]
  refine le_trans ?_ (many_ball hk hf hw (Nat.zero_le _) hl hr hs z)
  apply Law.mono
  intro x
  by_cases hh : c ≤ V.hits s x
  · rw [flag_true hh,mul_one,mul_left_comm,← mul_assoc]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hh (loss_pos S.T.hpL).le)) (hf x)
    · exact flag_mono fun h => h.trans (by norm_num)
    · exact flag_nonneg _
    exact mul_nonneg (hf x) (exp_pos _).le
  rw [flag_false hh,mul_zero,zero_mul,mul_zero]
  exact mul_nonneg (mul_nonneg (hf x) (exp_pos _).le) (flag_nonneg _)

end Schedule
end
end Astra.Free
