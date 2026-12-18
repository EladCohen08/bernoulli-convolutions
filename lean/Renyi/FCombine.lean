import Renyi.FOptions
import Renyi.OJoin

/-! # A strict saving at one arbitrarily long multiple of the block length -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ ζ θ q η c g b γ u : ℝ}
  {n M J N r K : ℕ} {S : Test A β δ}

def Saves (A : Alphabet α) (β q γ : ℝ) (M N : ℕ) :=
  coarse A β q (M*N) ≤
    2^q * (exp (-(γ*M*N))^q * (stepFactor q * coarse A β q M)^N)

lemma horizon (hz : 0 < ζ) (hM : 0 < M) (J : ℕ) :
    ∃ N : ℕ, 0 < N ∧ J ≤ N*M ∧ (J:ℝ) ≤ ζ/4*N*M := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (J:ℝ) (J/(ζ/4)))
  have ht : (J:ℝ) < N := (le_max_left _ _).trans_lt hN
  have ht' : J/(ζ/4) < N := (le_max_right _ _).trans_lt hN
  have hj : J < N := by exact_mod_cast ht
  exact ⟨N,by omega,hj.le.trans (Nat.le_mul_of_pos_right _ hM),
    ((div_lt_iff₀' (by positivity)).mp ht').le.trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM))⟩

lemma toll_le (hq : 1 < q) {C : ℝ} (hc : 0 ≤ C) :
    7^(q-1)*Orders.toll q C ≤ stepFactor q * C := by
  have h : (1:ℝ) ≤ 9^q := one_le_rpow (by norm_num) (by linarith)
  unfold Orders.toll stepFactor
  exact (le_mul_of_one_le_left (by positivity)
    h).trans_eq (by ring)

namespace Window
variable (W : Window S n r M J)
include W

theorem combine (hk : Skip S K) (hq : 1 < q) (hB : 64 ≤ β^M) (hg : 0 < g)
    (hL : lowCost A β q δ n r ≤ coarse A β q M * exp (-(g*M*q)))
    (hu : 0 ≤ u) (hu' : 16*exp (-u) ≤ g) (huz : 8*u*ζ ≤ g)
    (hz : 0 < ζ) (ha : 8*S.cap*ζ*M ≤ S.T.ε*(r+1)) (hb : 8*ζ*M ≤ S.T.ε*n)
    (hθ : 0 ≤ θ) (he : 16*K*θ ≤ ζ) (hm : (K:ℝ) ≤ ζ/4*M)
    (hy : Young A β q η c M) (het : 2*η = loss S.T.L*θ)
    (hbp : 0 < b) (hc : b*q ≤ c) (hd : b ≤ η)
    (hs : log (r+1:ℝ)+log (2*K:ℝ) ≤ b*θ/2*M)
    (hγ : γ ≤ g/4) (hγ' : γ ≤ b*θ/2) :
    ∃ N : ℕ, 0 < N ∧ Saves A β q γ M N := by
  obtain ⟨N,hN,hJ,hj⟩ := horizon hz W.positive J
  let Y := block A β M
  let P := wordLaw A M
  let F := fun (a : Choices r K N) =>
    pay ((W.survey a.1 a.2.1).good a.2.2 θ) (b*M) N
  let G := fun (s : Finset ℕ) => pay (entry (W.pass (N := N) s)) (g*M) N
  let D := (stepFactor q * coarse A β q M)^N
  have hp := coarse_pos A β q M
  have hh := stepFactor_pos q
  have hD : 0 ≤ D := by unfold D; positivity
  have h1 (a : Choices r K N) :
      Budget q (batch (P.iid (Fin N)) (slot (β^M) Y N) (F a)) D := by
    exact (W.survey a.1 a.2.1).high_bank a.2.2 hk hq hB hy het
      (by linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) M)])
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  have h2 (s : Finset ℕ) :
      Budget q (batch (P.iid (Fin N)) (slot (β^M) Y N) (G s)) D := by
    refine (W.low_bank (N := N) hq hB s hL).weaken ?_
    unfold D
    exact pow_le_pow_left₀ (by unfold Orders.toll; positivity) (toll_le hq hp.le) _
  have hs1 : ((univ : Finset (Choices r K N)).card:ℝ) ≤ exp (b*θ*M*N-γ*M*N) := by
    rw [card_univ]
    exact (choices_size hN hk.pos hs).trans (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hγ' (show 0 ≤ (M:ℝ)*N by positivity)]))
  have hs2 : ((masks M N J ζ).card:ℝ) ≤ exp (g/2*M*N-γ*M*N) :=
    (mask_size hu hJ hu' huz).trans (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right hγ (show 0 ≤ (M:ℝ)*N by positivity)]))
  refine ⟨N,hN,?_⟩
  rw [Saves,chunks_energy A hq]
  refine options hq hD (F := F) (G := G) (fun _ _ => (exp_pos _).le)
    (fun _ _ => (exp_pos _).le) h1 hs1 h2 hs2 ?_
  intro x
  rcases W.path_cover x hk hN hz hθ he hm hj ha hb with ⟨v,p,hv⟩ | ⟨s,hs,hc,hr⟩
  · refine Or.inl ⟨(v,p),mem_univ _,exp_le_exp.mpr ?_⟩
    change b*θ*M*N ≤ b*M*score ((W.survey v p.1).good p.2 θ) N x
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ b*M by positivity)]
  refine Or.inr ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩,exp_le_exp.mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ g*M by positivity)]

end Window
end
end Astra.Free
