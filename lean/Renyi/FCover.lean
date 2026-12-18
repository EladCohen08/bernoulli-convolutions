import Renyi.FRange

/-! # A high score on one of the two grids and one residue class -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ ζ θ : ℝ}
  {n M J N r K : ℕ} {S : Test A β δ} {W : Window S n r M J}

lemma hits_le (V : Schedule W N) (e : Fin K) (hθ : 0 ≤ θ) (l : Fin N)
    (x : Fin N → Word α M) :
    V.hits (track M l.val e) x ≤ θ*M + M*flag (V.good e θ l x) := by
  by_cases h : V.good e θ l x
  · rw [flag_true h,mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => flag_one _)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    refine (card_le_card (filter_subset ..)).trans ?_
    rw [Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]
  rw [flag_false h,mul_zero,add_zero]
  exact le_of_not_ge h

namespace Window
variable (W : Window S n r M J) (x : Fin N → Word α M) (v : Fin N → Fin (r+1))

lemma few_hits (hθ : 0 ≤ θ) (p : Bool × Fin K)
    (h : score ((W.survey v p.1).good p.2 θ) N x ≤ θ*N) :
    ∑ i : Fin N, W.weight x v i.val p ≤ 2*θ*N*M := by
  rw [score_end] at h
  refine (sum_le_sum fun i _ => hits_le (W.survey v p.1) p.2 hθ i x).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) M)]

lemma big_score (hk : Skip S K) (hN : 0 < N) (hz : 0 < ζ) (hθ : 0 ≤ θ)
    (he : 16*K*θ ≤ ζ) (hm : (K:ℝ) ≤ ζ/4*M) (hj : (J:ℝ) ≤ ζ/4*N*M)
    (h : ζ*N*M ≤ ((W.allTimes x v).card:ℝ)) :
    ∃ p : Bool × Fin K, θ*N ≤ score ((W.survey v p.1).good p.2 θ) N x := by
  by_contra! hn
  have ht := h.trans (W.total_count x v hk)
  have hu := sum_le_sum (s := univ) (fun p _ => W.few_hits x v hθ p (hn p).le)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hM := W.positive
  have h1 := mul_le_mul_of_nonneg_right he (show 0 ≤ (N:ℝ)*M by positivity)
  have h2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)
  linarith only [h1,h2,ht,hu,hj,show 0 < ζ*N*M by positivity]

lemma path_cover (hk : Skip S K) (hN : 0 < N) (hz : 0 < ζ) (hθ : 0 ≤ θ)
    (he : 16*K*θ ≤ ζ) (hm : (K:ℝ) ≤ ζ/4*M) (hj : (J:ℝ) ≤ ζ/4*N*M)
    (ha : 8*S.cap*ζ*M ≤ S.T.ε*(r+1)) (hb : 8*ζ*M ≤ S.T.ε*n) :
    (∃ v : Fin N → Fin (r+1), ∃ p : Bool × Fin K,
      θ*N ≤ score ((W.survey v p.1).good p.2 θ) N x) ∨
    ∃ s ⊆ range (N*M+J), (s.card:ℝ) ≤ ζ*N*M ∧ N/2 ≤ score (entry (W.pass s)) N x := by
  rcases W.alternative x ha hb with ⟨v,hv⟩|⟨s,hs,hs',hh⟩
  · exact Or.inl ⟨v,W.big_score x v hk hN hz hθ he hm hj hv⟩
  exact Or.inr ⟨s,hs,hs',by rw [score_end]; exact hh⟩

end Window
end
end Astra.Free
