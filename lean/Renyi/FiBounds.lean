import Renyi.FiOptimum
import Renyi.FiUpper

/-! # Matching almost-sure bounds on the weighted sums -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

variable (A) (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hh : log β < Low.rates A l 0)
include hl hb ha hp hs hh

omit ha hp hs hh in
lemma growth_upper (hq : 0 ≤ q) (hg : growth A l (log β) q < b) :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∀ᶠ n in atTop, exponent A l q x n < b := by
  have ht := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  obtain ⟨u,hu,hu',hs⟩ := optimum_near hg
  have hs' : freeEnergy A l (q*u) - log |l|⁻¹ < b*u := by rwa [hl,inv_inv]
  filter_upwards [ae_restrict_of_ae (upper A hn ht (mul_nonneg hq hu.le) hs'),
    ae_restrict_mem Measure.isClosed_support.measurableSet] with x hx hx'
  filter_upwards [hx,eventually_gt_atTop 0] with n he hn'
  have h := (log_lt_log (rpow_pos_of_pos (Z_pos hn ht hx' q n) u)
    ((power_le A l q n x hu hu').trans_lt he))
  rw [log_rpow (Z_pos hn ht hx' q n),log_exp] at h
  rw [exponent,div_lt_iff₀ (by positivity : (0:ℝ) < n)]
  exact lt_of_mul_lt_mul_left (by linarith only [h]) hu.le

lemma growth_strict_lower (hq : 0 ≤ q) (hg : b < growth A l (log β) q) :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∀ᶠ n in atTop, b < exponent A l q x n := by
  obtain ⟨a,d,hχ,hline,hg⟩ := strict_line hh hq hg
  obtain ⟨u,hu,hu'⟩ := ((show Continuous (fun u => d-log β-q*u)
    by fun_prop).continuousAt.eventually (eventually_gt_nhds hg)).exists_gt
  obtain ⟨v,hv,hv'⟩ := exists_between (show b+q*u < d-log β by linarith only [hu'])
  filter_upwards [heavy_lower A hl hb ha hp hs hline hχ hu hv'] with x hx
  filter_upwards [hx,eventually_gt_atTop 0] with n hn he
  have hn0 : 0 < (n:ℝ) := by positivity
  have h := (mul_lt_mul_of_pos_right hn (rpow_pos_of_pos (exp_pos (-u*n)) q)).trans_le
    (Z_heavy A l n x hq (exp_pos _))
  rw [rpow_def_of_pos (exp_pos _),log_exp,← exp_add] at h
  rw [exponent,lt_div_iff₀ hn0]
  have h' := log_lt_log (exp_pos _) h
  rw [log_exp] at h'
  linarith only [h',mul_lt_mul_of_pos_right hv hn0]

lemma fixed_order (hq : 0 ≤ q) :
    ∀ᵐ x ∂volume.restrict (law A l).support,
      Tendsto (exponent A l q x) atTop (𝓝 (growth A l (log β) q)) := by
  let g := growth A l (log β) q
  have h1 := ae_all_iff.mpr fun r : {r : ℚ // (r:ℝ) < g} =>
    growth_strict_lower A hl hb ha hp hs hh hq r.prop
  have h2 := ae_all_iff.mpr fun r : {r : ℚ // g < (r:ℝ)} =>
    growth_upper A hl hb hq r.prop
  filter_upwards [h1,h2] with x hx hx'
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hc
    filter_upwards [hx ⟨r,hr'⟩] with n hn using hr.trans hn
  intro c hc
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hc
  filter_upwards [hx' ⟨r,hr⟩] with n hn using hn.trans hr'

end
end Astra.Fibres
