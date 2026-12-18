import Renyi.DYoung

/-! # A submultiplicative slope cannot drop by a fixed exponential factor -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter Topology

def Rate (f : ℕ → ℝ) (a : ℝ) :=
  Tendsto (fun n : ℕ => log (f n) / n) atTop (𝓝 a)

variable {f : ℕ → ℝ} {D a b c ε : ℝ}

lemma rate_exists (hf : ∀ n, 1 ≤ f n) (hd : 1 ≤ D)
    (h : ∀ n m, f (n+m) ≤ D*(f n*f m)) : ∃ a : ℝ, Rate f a := by
  have hp (n : ℕ) := zero_lt_one.trans_le (hf n)
  have hd' := zero_lt_one.trans_le hd
  let g := fun n => log (f n) + log D
  have hs : Subadditive g := by
    intro i j
    have hx := log_le_log (hp _) (h i j)
    rw [log_mul hd'.ne' (mul_pos (hp i) (hp j)).ne',log_mul (hp i).ne' (hp j).ne'] at hx
    unfold g
    linarith
  have hb : BddBelow (Set.range fun n : ℕ => g n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (add_nonneg (log_nonneg (hf n)) (log_nonneg hd)) (Nat.cast_nonneg n)
  refine ⟨hs.lim,?_⟩
  have hh := (hs.tendsto_lim hb).sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log D))
  rw [sub_zero] at hh
  apply hh.congr
  intro n
  unfold g
  ring

lemma Rate.upper (h : Rate f a) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, log (f n) < (a+ε)*n := by
  filter_upwards [h.eventually (eventually_lt_nhds (show a < a+ε by linarith)),
    eventually_gt_atTop 0] with n hn hn'
  exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn

lemma Rate.lower (h : Rate f a) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, (a-ε)*n < log (f n) := by
  filter_upwards [h.eventually (eventually_gt_nhds (show a-ε < a by linarith)),
    eventually_gt_atTop 0] with n hn hn'
  exact (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn

lemma Rate.deny (h : Rate f a) (hf : ∀ n, 1 ≤ f n) (hc : 0 < c) (hd : 0 < D)
    (he : ∀ᶠ n : ℕ in atTop, f (n+2*n) ≤ D * exp (-c*n) * (f n * f (2*n))) : False := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ 2*n by omega)) tendsto_id
  have ht' : Tendsto (fun n : ℕ => n+2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ n+2*n by omega)) tendsto_id
  have h0 : 0 < c/12 := by positivity
  obtain ⟨n,hn,hs,hu,hw,hl⟩ := (he.and ((eventually_slope (show 0 < c/2 by positivity)
    (log D)).and ((h.upper h0).and ((ht.eventually (h.upper h0)).and
      (ht'.eventually (h.lower h0)))))).exists
  have hp (n : ℕ) := zero_lt_one.trans_le (hf n)
  have hx := log_le_log (hp _) hn
  rw [log_mul (by positivity) (mul_pos (hp _) (hp _)).ne',log_mul hd.ne' (exp_pos _).ne',
    log_mul (hp _).ne' (hp _).ne',log_exp] at hx
  push_cast at hw hl
  linarith

end
end Astra.Dyad
