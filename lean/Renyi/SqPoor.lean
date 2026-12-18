import Renyi.SqSample

/-! # Under positive growth, low conditional variance is exponentially costly -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type} [Fintype Ω]
def defect (P : Law Ω) (B b : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ)
    (n : ℕ) (x : Ω) := ∑ j ∈ range n, P.poor B b Y c j x

variable {β U K γ d τ : ℝ} {k : ℝ → ℝ}

lemma poor_moment {l a n : ℕ} (hb : 1 < β) (h0 : 0 < β) (hn : ∀ x, 0 ≤ k x)
    (hu : Wide β k U) (hU : 0 < U) (hl : Gentle β k K) (hK : 0 ≤ K)
    {c : ℕ → Points β (l*n) → ℤ} (ht : Tiles (β^l) (unitX β (l*n)) c)
    (ha : a ≤ l) {δ D F : ℝ} (hd : ∀ n : ℕ, log (mass β k n) ≤ (γ+δ)*n+D)
    (hf : excess γ F β k) (hd0 : 0 < d) (hr : 2*d ≤ γ+δ) (hr' : d ≤ log β) :
    let P := sample h0 k (l*n)
    P.E (fun x => exp (d*a*defect P (β^l) (β^a) (unitX β (l*n)) c n x)) ≤
      exp ((Law.Z K U D + δ*l)*n + (log 63 + K*3 + F)) + exp (log 2*n) := by
  intro P
  let Y := unitX β (l*n)
  have hp : P.Full := sample_full _ _ _
  have he : exp (2*(d*a)) ≤ (β^a)^2 := by
    rw [← le_log_iff_exp_le (by positivity),log_pow,log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg a)]
  have h1 := aim_moment hb h0 hn hu hU hl hK ht ha hd hf
    (show 2*(d*a) ≤ (γ+δ)*a by nlinarith)
  have h2 := P.misses hp ht (pow_pos h0 a) he n
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← P.add]
  apply P.mono
  intro x
  let A := ∑ j ∈ range n, 2*(d*a)*flag (P.aim (β^l) (β^a) Y c j x)
  let D' := ∑ j ∈ range n, 2*(d*a)*flag (P.miss (β^l) (β^a) Y c j x)
  have hh : 2*(d*a*defect P (β^l) (β^a) Y c n x) ≤ A+D' := by
    unfold A D' defect
    rw [← mul_assoc,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (P.poor_pay hp ht (pow_pos h0 l) (pow_pos h0 a)
      (pow_le_pow_right₀ hb.le ha) j x) (by positivity)
  change exp (d*a*defect P (β^l) (β^a) Y c n x) ≤ exp A + exp D'
  rcases le_total A D' with h|h
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
  exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le

structure Regular (β : ℝ) (k : ℝ → ℝ) (U K : ℝ) : Prop where
  base : 1 < β
  nonneg : ∀ x, 0 ≤ k x
  zero : k 0 = 0
  wide : Wide β k U
  one : 1 ≤ U
  gentle : Gentle β k K
  pos : 0 ≤ K

lemma Regular.pos_base (h : Regular β k U K) : 0 < β := zero_lt_one.trans h.base

/-- One choice of constants works at every number of blocks. -/
lemma few_poor (h : Regular β k U K) (hg : Growth β k γ) (hd0 : 0 < d)
    (hr : 2*d ≤ γ) (hr' : d ≤ log β) {H : ℕ} (hH : 1 ≤ H) (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ᶠ a : ℕ in atTop, ∀ n : ℕ, ∀ c : ℕ → Points β ((H*a)*n) → ℤ,
      Tiles (β^(H*a)) (unitX β ((H*a)*n)) c →
      let P := sample h.pos_base k ((H*a)*n)
      P.E (fun x => exp (d*a*defect P (β^(H*a)) (β^a) (unitX β ((H*a)*n)) c n x)) ≤
        exp (τ*a*n+C) := by
  have h1 : (0:ℝ) < H := by exact_mod_cast hH
  let δ := τ / (2*H)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨D,hD⟩ := hg.2 δ hd
  obtain ⟨F,hF⟩ := hg.1
  let M := |log 63+K*3+F|
  let R := max (Law.Z K U D) (log 2)
  refine ⟨log 2+M,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*R/τ))]
    with a ha n c hc
  have e : 2*R ≤ a*τ := (div_le_iff₀ hτ).mp ha
  have e1 : Law.Z K U D + δ * ↑(H*a) ≤ τ*a := by
    have hz : δ * (H:ℝ) = τ/2 := by unfold δ; field_simp
    push_cast
    rw [← mul_assoc,hz]
    linarith [show Law.Z K U D ≤ R from le_max_left _ _]
  have e2 : log 2 ≤ τ*a := by nlinarith [show log 2 ≤ R from le_max_right _ _]
  refine (poor_moment h.base h.pos_base h.nonneg h.wide (zero_lt_one.trans_le h.one)
    h.gentle h.pos hc (Nat.le_mul_of_pos_left a hH) hD hF hd0 (by linarith) hr').trans ?_
  rw [show τ*a*n+(log 2+M) = log 2+(τ*a*n+M) by ring,exp_add (log 2),
    exp_log (by norm_num : (0:ℝ)<2),two_mul]
  exact add_le_add (exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right e1
      (Nat.cast_nonneg n)) (le_abs_self _)))
    (exp_le_exp.mpr (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right e2
      (Nat.cast_nonneg n)) (abs_nonneg _)))

end
end Astra.Square
