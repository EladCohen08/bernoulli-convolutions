import Renyi.FAdvice

/-! # Uniform parameters for the sparse scale test -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {β C δ : ℝ} {m : ℕ}

lemma tiny (A : ℝ) (h : 0 < δ) : ∃ x : ℝ, 0 < x ∧ A*x ≤ δ := by
  have ha : 0 < max A 1 := by positivity
  exact ⟨δ/max A 1,by positivity,(mul_le_mul_of_nonneg_right (le_max_left A 1)
    (by positivity : 0 ≤ δ/max A 1)).trans_eq (mul_div_cancel₀ _ ha.ne')⟩

lemma large (A : ℝ) (h : 0 < δ) : ∃ n : ℕ, 0 < n ∧ A / n ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (A/δ) 0)
  have hn' := lt_of_le_of_lt (le_max_right _ _) hn
  have hn'' := lt_of_le_of_lt (le_max_left _ _) hn
  exact ⟨n,Nat.cast_pos.mp hn',(div_le_iff₀ hn').mpr ((div_lt_iff₀' h).mp hn'').le⟩

lemma afford_edges (m : ℕ) {M A : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ A) (h : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∃ U : ℕ, 0 < U ∧ edgeRate m M R U*A ≤ δ := by
  obtain ⟨r,hr,hr'⟩ := large (M*m*A) (half_pos h)
  have hr0 : 0 < (r:ℝ) := by positivity
  obtain ⟨U,hu,hu'⟩ := large ((r:ℝ)*m*A) (half_pos h)
  refine ⟨r,hr0,U,hu,?_⟩
  have h1 : exp (-(r:ℝ))*M*m*A ≤ δ/2 := by
    rw [exp_neg,mul_assoc _ M,mul_assoc,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left (by positivity) hr0
      (by linarith [add_one_le_exp r])).trans hr'
  unfold edgeRate
  rw [add_mul,div_mul_eq_mul_div]
  exact (add_le_add hu' h1).trans_eq (add_halves _)

lemma choose_resolution (hb : 1 < β) {z : ℝ} (hz : 0 < z) :
    ∃ k : ℕ, 1 ≤ z*β^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/z) hb
  exact ⟨k,((div_lt_iff₀' hz).mp hk).le⟩

def allowance (C : ℝ) (k : ℕ) (L : ℝ) := 2*k*C / loss L
def errors (C : ℝ) (k : ℕ) (L : ℝ) := 2*k*C / L
def reserve (C : ℝ) (k l : ℕ) (L : ℝ) :=
  allowance C l L + errors C k L + errors C l L

structure Plan (β C : ℝ) (m : ℕ) (δ : ℝ) where
  L : ℝ
  η : ℝ
  ξ : ℝ
  k : ℕ
  l : ℕ
  R : ℝ
  U : ℕ
  t : ℝ
  ε : ℝ
  hpL : 0 < L
  hpξ : 0 < ξ
  hpR : 0 ≤ R
  hpU : 0 < U
  hpt : 0 < t
  hpε : 0 < ε
  finer : ξ ≤ η
  depth : 1 ≤ η*β^k
  depth' : 1 ≤ ξ*β^l
  usual : m*(16*β*(2*η)) ≤ 1/16
  sharp : m*(16*β*(2*ξ)) ≤ mesh U
  cost : edgeRate m (width β) R U * allowance C k L +
    R*(m:ℝ)^2*(t*reserve C k l L + ε/t) + quietRate m (width β)*errors C k L ≤ δ

lemma plan_exists (hb : 1 < β) (hC : 0 ≤ C) (m : ℕ) (hd : 0 < δ) :
    Nonempty (Plan β C m δ) := by
  have hq : 0 < δ/4 := by positivity
  obtain ⟨η,hη,hu⟩ := tiny (m*(16*β*2)) (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨k,hk⟩ := choose_resolution hb hη
  obtain ⟨L,hL,he⟩ := large (quietRate m (width β) * (2*k*C)) hq
  have hl0 : 0 < (L:ℝ) := by positivity
  have ha : 0 ≤ allowance C k L := by
    unfold allowance
    have := loss_pos hl0
    positivity
  obtain ⟨R,hR,U,hU,hedge⟩ := afford_edges m (width_pos β).le ha hq
  obtain ⟨y,hy,hy'⟩ := tiny (m*(16*β*2)) (mesh_bounds hU).1
  let ξ := min y η
  have hξ : 0 < ξ := lt_min hy hη
  obtain ⟨l,hl⟩ := choose_resolution hb hξ
  obtain ⟨t,ht,ht'⟩ := tiny (R*m^2*reserve C k l L) hq
  obtain ⟨ε,hε,hε'⟩ := tiny (R*m^2/t) hq
  refine ⟨L,η,ξ,k,l,R,U,t,ε,hl0,hξ,hR.le,hU,ht,hε,min_le_right _ _,hk,hl,?_,?_,?_⟩
  · linarith only [hu]
  · have he' := (mul_le_mul_of_nonneg_left (show ξ ≤ y from min_le_left _ _)
      (by positivity : 0 ≤ (m:ℝ)*(16*β*2))).trans hy'
    linarith only [he']
  · have h1 : quietRate m (width β) * errors C k L ≤ δ/4 := by
      rwa [errors,← mul_div_assoc]
    rw [mul_add (R * (m:ℝ)^2), ← mul_div_assoc]
    rw [div_mul_eq_mul_div] at hε'
    linarith only [hedge,h1,ht',hε']

end
end Astra.Free
