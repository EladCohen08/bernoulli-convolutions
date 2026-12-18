import Renyi.DMake

/-! # No exponential concentration on the low binary digits -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter Topology
namespace Family
variable (W : Family) {a η ε : ℝ}

lemma top_nonpos (hs : W.Sparse η) (he : 0 < η) (ha : Rate W.top a) : a ≤ 0 := by
  by_contra! h
  let δ := a/8
  have hd : 0 < δ := by unfold δ; positivity
  let c := min (δ/16) (η*δ/64)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : 4*c ≤ δ/4 := by linarith only [show c ≤ δ/16 from min_le_left ..]
  have hc2 : 4*c ≤ η*(δ/16) := by linarith only [show c ≤ η*δ/64 from min_le_right ..]
  obtain ⟨q,hq⟩ := exists_gt (max (1:ℝ) (max (log 2 / δ) (2*log 2 / c)))
  obtain ⟨hq1,hq2,hq3⟩ := (max_lt_iff.mp hq).imp_right max_lt_iff.mp
  have hl : log 2 ≤ δ*q := ((div_lt_iff₀' hd).mp hq2).le
  have hq' : log 2 ≤ q*c/2 := by linarith [(div_lt_iff₀ hc).mp hq3]
  obtain ⟨C,L,hC,hL,hT⟩ := W.make hs he ha hc
  obtain ⟨u,hu,hs'⟩ := hT.young hC hL h.le he hc hd hc1 hc2 hq1 hq'
    (W.energy_lower hq1 ha (by linarith : a-c/2 < a))
  exact W.rate_drop hq1 hd hl hu (W.energy_lower hq1 ha (by unfold δ; linarith : 4*δ < a)) hs'

theorem no_concentration (hs : W.Sparse η) (he : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, W.mass n r ≤ exp (ε*n) := by
  obtain ⟨a,h⟩ := rate_exists W.top_ge W.one W.submul_top
  have ha := W.top_nonpos hs he h
  filter_upwards [h.upper hε] with n hn r
  refine (W.le_top n r).trans ((log_le_iff_le_exp (zero_lt_one.trans_le (W.top_ge n))).mp ?_)
  linarith [mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg n)]

theorem uniform (hs : W.Sparse η) (he : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (r : ℤ), W.mass n r ≤ C * exp (ε*n) := by
  obtain ⟨B,hB⟩ := finite_overhead (fun n => log (W.top n)) ε (by
    filter_upwards [W.no_concentration hs he hε] with n hn
    obtain ⟨r,_,hr⟩ := W.attain n
    exact (log_le_iff_le_exp (zero_lt_one.trans_le (W.top_ge n))).mpr (hr.trans_le (hn r)))
  refine ⟨exp B,exp_pos _,fun n r => (W.le_top n r).trans ?_⟩
  rw [← exp_add,add_comm B]
  exact (log_le_iff_le_exp (zero_lt_one.trans_le (W.top_ge n))).mp (hB n)
end Family

end
end Astra.Dyad
#print axioms Astra.Dyad.Family.no_concentration
#print axioms Astra.Dyad.Family.uniform
