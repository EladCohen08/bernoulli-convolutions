import Renyi.SqDelayedMass

/-! # Fourier growth is limited by exact atom probabilities

No lower bound is required on the least nonzero spacing. Instead the
number of occupied bands must be bounded independently of block length.
-/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

def BlockBound (β : ℝ) (k : ℝ → ℝ) (s : ℝ) :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Law Ω) (X : Ω → ℝ) (J : Finset ℕ),
      P.Full ∧ Sym P X ∧ Realizes β k n P X ∧ (∀ x, |X x| ≤ 1/512) ∧
      J.card ≤ K ∧ Delays (β^n) X J ∧ ∀ x, P.cell X x ≤ exp (-(s*n))

variable {β γ s U L : ℝ} {k : ℝ → ℝ}

namespace Delay
variable {Ω : Type} [Fintype Ω] {P : Law Ω} {X : Ω → ℝ} {n : ℕ} {δ : ℝ}

lemma atom_peak (hx : Realizes β k n P X) (hb : 1 < β)
    {C : ℝ} (hg : γ*n ≤ log (mass β k n)+C)
    {j : ℕ} (hh : C + log windowC + δ*n*j ≤ (s+γ-log β)*n) :
    exp (-(s*n)) ≤ exp (-(δ*n))^j * peak P (β^n) X := by
  have h0 : 0 < β := by linarith
  have hp := (one_div_pos.mpr (pow_pos h0 n)).trans_le (peak_lower P _ X)
  have hw := windowC_pos
  have he := log_le_log (mass_pos h0 k n) (hx.upper_mass hb hp.le (peak_dominates P _ X))
  rw [log_mul (by positivity) hp.ne',log_mul hw.ne' (by positivity),log_pow] at he
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_mul (by positivity) hp.ne',log_pow,log_exp]
  linarith only [he,hg,hh]

theorem growth_bound (h : Regular β k U L) (hk : Function.Even k)
    (hs : BlockBound β k s) (hγ : 0 < γ) (hg : Growth β k γ) :
    γ ≤ log β-s := by
  by_contra! hbad
  obtain ⟨K,hK,hb⟩ := hs
  obtain ⟨C,hC⟩ := hg.1
  let δ := (s+γ-log β)/(2*K)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have heq : 2*δ*K = s+γ-log β := by unfold δ; field_simp
  obtain ⟨l,m,hl,hm,he,A,ha,hQ⟩ := flat_of_growth h hγ hg (δ/8) (by positivity)
  let g := δ/(8*m)
  have hg0 : 0 < g := by unfold g; positivity
  have hg1 : g*8*m = δ := by unfold g; field_simp
  have hg2 : g ≤ δ/2 := by
    have h1 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ m by exact_mod_cast hm) hg0.le
    linarith
  have ht : Tendsto (fun i : ℕ => l*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hl) tendsto_id
  have hu := (tendsto_pow_atTop_atTop_of_one_lt h.base).eventually (eventually_ge_atTop 64)
  have hall := hb.and (hu.and ((growth_forbids_loss hg hg0 hK).and (
    (eventually_slope (by positivity : 0 < δ*K) (C+log windowC)).and (
    (eventually_slope (by positivity : 0 < δ/2) (log 35)).and
    (eventually_slope (by positivity : 0 < δ/8) (log (A*windowC*m)))))))
  obtain ⟨i,⟨Ω,inst,P,X,J,hp,hsym,hx,hx',hj,hJ,hu'⟩,hB,hloss,h1,h2,h3⟩ := (ht.eventually hall).exists
  let n := l*i
  have h4 : 35*exp (-(δ*n)) ≤ exp (-(δ/2*n)) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_exp]
    unfold n
    linarith only [h2]
  have h5 : log (A*windowC*m) + δ/8*n - δ/2*n ≤ -(2*m*(g*n)) := by
    unfold n
    linarith only [h3,congrArg (fun x : ℝ => x*(l*i:ℕ)) hg1]
  have hv := sieve_of_flat h.base h.pos_base hk h.zero hm he ha (hQ i) hx hp hB hx' hJ
    (exp_pos _) h4 (mul_le_mul_of_nonneg_right hg2 (Nat.cast_nonneg n)) h5
  apply hloss
  apply loss h.base hx hsym hv (by positivity) (exp_pos _) _ hj hg
  intro y
  refine (hu' y).trans (atom_peak hx h.base (hC _) ?_)
  have h6 := mul_le_mul_of_nonneg_left (show (J.card:ℝ) ≤ K by exact_mod_cast hj)
    (by positivity : 0 ≤ δ*n)
  unfold n at h6
  linarith only [h1,h6,congrArg (fun x : ℝ => x*(l*i:ℕ)) heq]

end Delay

theorem pressure_bound (h : Regular β k U L) (hk : Function.Even k)
    (hs : BlockBound β k s) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ n : ℕ, log (mass β k n) ≤ (max 0 (log β-s)+a)*n+C := by
  by_cases hh : Subexp β k
  · obtain ⟨C,hC⟩ := hh a ha
    exact ⟨C,fun n => (hC n).trans (by gcongr; exact le_add_of_nonneg_left (le_max_left _ _))⟩
  obtain ⟨γ,hγ,hg⟩ := positive_growth h.base h.wide h.gentle h.pos h.one h.zero hh
  have hu := (Delay.growth_bound h hk hs hγ hg).trans (le_max_right 0 _)
  obtain ⟨C,hC⟩ := hg.2 a ha
  exact ⟨C,fun n => (hC n).trans (by gcongr)⟩

theorem subexp_of_blocks (h : Regular β k U L) (hk : Function.Even k)
    (hs : BlockBound β k s) (he : log β ≤ s) :
    Subexp β k := by
  intro a ha
  simpa only [max_eq_left (sub_nonpos.mpr he),zero_add] using pressure_bound h hk hs a ha

end
end Astra.Square
#print axioms Astra.Square.pressure_bound
