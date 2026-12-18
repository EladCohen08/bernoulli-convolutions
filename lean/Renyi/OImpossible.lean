import Renyi.OQualify

/-! # The slope forbids a uniform saving on arbitrarily long blocks -/
open Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α}
    {β q a g : ℝ} {K : ℕ}

def fixedCost (q : ℝ) := (7:ℝ)^(q-1)*(9^q*2^q)

lemma no_saving (h : Slope A β q a) (hq : 1 < q) (hg : 0 < g) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H →
      ¬ (exp (g*n*H/K))^q * coarse A β q (n*(H+H)) ≤
        (K:ℝ)^q * (7^(q-1)*toll q (coarse A β q n))^(H+H) := by
  have hq0 : 0 < q := by linarith
  have hK : 0 < (K:ℝ) := by positivity
  let u := g*q/(8*K)
  have hu : 0 < u := by unfold u; positivity
  have hD : 0 < fixedCost q := by unfold fixedCost; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.lower hu)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    h.eventually (eventually_gt_nhds (show a-u < a by linarith)),
    eventually_slope (by positivity : 0 < 4*u) (q*log K + 2*log (fixedCost q))]
    with n hn hn' hx hy H hH he
  have hw := (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp hx
  have h1 := hN (n*(H+H)) (hn.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hp := coarse_pos A β q n
  have hf := coarse_pos A β q (n*(H+H))
  rw [show 7^(q-1)*toll q (coarse A β q n) = fixedCost q * coarse A β q n by
    unfold fixedCost toll; ring] at he
  have ht := log_le_log (mul_pos (by positivity) hf) he
  rw [log_mul (by positivity) hf.ne',log_rpow (exp_pos _),log_exp,
    log_mul (by positivity) (by positivity),log_rpow hK,log_pow,log_mul hD.ne' hp.ne'] at ht
  have h2 : q * (g*n*H/K) = 8*u*n*H := by unfold u; field_simp
  rw [h2] at ht
  push_cast at ht h1
  have h3 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have h4 := le_mul_of_one_le_right (mul_nonneg hq0.le
    (log_nonneg (by exact_mod_cast hk : 1 ≤ (K:ℝ)))) h3
  linarith only [h4,h1,ht,mul_lt_mul_of_pos_right hw (by positivity : 0 < (H:ℝ)),
    mul_lt_mul_of_pos_right hy (by positivity : 0 < (H:ℝ))]

lemma impossible_offer (h : Slope A β q a) (hq : 1 < q) (hg : 0 < g) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ, J.card ≤ K → ∀ T,
      ¬ Offer (wordLaw A n) q (β^n) (block A β n) J T (g*n) (toll q (coarse A β q n)) := by
  filter_upwards [no_saving h hq hg hk] with n hn J hJ T hh
  let H := J.max' ⟨0,hh.delays.zero⟩ + 1
  apply hn H (Nat.succ_pos _)
  rw [chunks_energy A hq]
  exact hh.loss (fun d hd => Nat.le_succ_of_le (Finset.le_max' J d hd)) hJ

end
end Astra.Orders
