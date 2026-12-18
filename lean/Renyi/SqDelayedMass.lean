import Renyi.SqDelayCount
import Renyi.SqBlockLaw

/-! # A gain in Fourier mass by delayed revelation of digits -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {β r g γ : ℝ} {X : Ω → ℝ}
    {J : Finset ℕ} {K H n : ℕ} {k : ℝ → ℝ}

theorem mass_drop (hb : 1 < β) (hx : Realizes β k n P X) (hs : Sym P X)
    (h : Sieve P (β^n) X J r g (2*mass β k n/β^n)) (hg : 0 ≤ g)
    (he : ∀ y, ∃ d ∈ J, release P (β^n) X J r d y)
    (hj : ∀ d ∈ J, d ≤ H) (hk : J.card ≤ K) :
    log (mass β k (n*(H+H))) ≤
      log (windowC*67*K) + (H+H:ℕ) * (log 4 + log (mass β k n)) - g*H/K := by
  have h0 : 0 < β := by linarith
  have hK : 0 < K := lt_of_lt_of_le (card_pos.mpr ⟨0,h.delays.zero⟩) hk
  have hm := mass_pos h0 k n
  have hw := windowC_pos
  have hr := blocks_realize hx hs h.base h.support (H+H)
  have hu (z : ℝ) := widen _ _ (by positivity : 0 < (β^n)^(H+H)) (narrow h hg he hj hk) z
  simp only [← pow_mul] at hu
  have hh := hr.upper_mass hb (by positivity) hu
  have heq : mass β k (n*(H+H)) ≤
      (windowC*67*K)*(4*mass β k n)^(H+H) / exp (g*H/K) := by
    apply hh.trans_eq
    rw [pow_mul,show 2*(2*mass β k n/β^n) = 4*mass β k n/β^n by ring,div_pow]
    field_simp
  apply (log_le_log (mass_pos h0 k _) heq).trans_eq
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) hm.ne',log_exp]

theorem loss (hb : 1 < β) (hx : Realizes β k n P X) (hs : Sym P X)
    (h : Sieve P (β^n) X J r g (2*mass β k n/β^n)) (hg : 0 ≤ g) (hr : 0 < r)
    (hm : ∀ y, P.cell X y ≤ r^J.card * peak P (β^n) X)
    (hk : J.card ≤ K) (hG : Growth β k γ) :
    g / K ≤ 2*(log 4 + log (mass β k n) - γ*n)+1 := by
  obtain ⟨C,hC⟩ := hG.1
  obtain ⟨t,ht⟩ := exists_nat_gt (log (windowC*67*K)+C)
  let H := J.max' ⟨0,h.delays.zero⟩ + t + 1
  have hj : ∀ d ∈ J, d ≤ H := by
    intro d hd
    have := le_max' J d hd
    unfold H; omega
  have hu : log (windowC*67*K)+C ≤ H := by
    apply ht.le.trans
    exact_mod_cast (show t ≤ H by unfold H; omega)
  have hB : 1 < β^n := by linarith [h.base]
  have he := fun y => has_release P h.full h.delays hB h.support hr y (hm y)
  have h1 := mass_drop hb hx hs h hg he hj hk
  have h2 := hC (n*(H+H))
  have hH : 0 < (H:ℝ) := by unfold H; positivity
  apply le_of_mul_le_mul_right _ hH
  rw [div_mul_eq_mul_div]
  push_cast at h1 h2
  linarith only [h1,h2,hu]

lemma growth_forbids_loss (hG : Growth β k γ) (hg : 0 < g) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ¬ g*n / K ≤ 2*(log 4 + log (mass β k n) - γ*n)+1 := by
  let e := g/(4*K)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨M,hM⟩ := hG.2 e he
  have heq : g/K = 4*e := by unfold e; field_simp
  filter_upwards [eventually_slope he (2*(log 4+M)+1)] with n hn h
  rw [← div_mul_eq_mul_div,heq] at h
  linarith only [h,hM n,hn,mul_nonneg he.le (Nat.cast_nonneg n)]

end
end Astra.Square.Delay
