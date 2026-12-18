import Astra.Clip

/-! # The clipped prefix estimate (5)

The number of intervening scales may grow as a fixed positive power
of the number of letters. Their exceptional masses add in L¹.
-/
open MeasureTheory Filter Real
open scoped Topology
namespace Astra.Information
noncomputable section

theorem absorb {ε : ℝ} (hε : 0 < ε) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, (L:ℝ) ≤ (n:ℝ)^(ε/2) →
      D * (n:ℝ)^(-ε) * L ≤ 1/2 := by
  have ht := (tendsto_rpow_neg_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := ht.const_mul D
  rw [mul_zero] at hd
  filter_upwards [eventually_gt_atTop 0, hd.eventually_le_const (by norm_num :
    (0:ℝ) < 1/2)] with n hn hd'
  intro L hL
  refine (mul_le_mul_of_nonneg_left hL (show 0 ≤ D * (n:ℝ)^(-ε) by positivity)).trans ?_
  rw [mul_assoc,← rpow_add (by positivity),show -ε + ε/2 = -(ε/2) by ring]
  exact hd'

theorem clipped_prefix (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hsur : log (1 / lam) < binEntropy p) {R : ℝ} (hR : 0 < R) :
    ∃ δ > (0:ℝ), ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ r > (0:ℝ), ∀ L : ℕ, (L:ℝ) ≤ (n:ℝ)^δ →
        lam^n * exp (-√(n:ℝ)) ≤ r → scale r L ≤ lam^n →
        Clipped (prefixLaw hp hp' lam n) r (scale r L) P (Q * L * (n:ℝ)^(-R)) := by
  obtain ⟨C,hC,ε,hε,hband⟩ := psi_band lam h0 h1 hdist hp hp' hsur hR
  obtain ⟨A,hA,he⟩ := bell_lower
  obtain ⟨M,hM,hphi⟩ := phi_tail
  obtain ⟨B,hB,_,hpsi⟩ := psi_kernel
  have hc : 0 < cost A := by
    have : 0 < A := by linarith
    unfold cost
    positivity
  refine ⟨ε/2,by positivity,B*2*cost A*M,by positivity,B*2*cost A*C*π,by positivity,?_⟩
  filter_upwards [hband,absorb hε _ hc.le] with n hn hn'
  intro r hr L hL hl hu
  have hs (j : ℕ) (hj : j < L) :
      scale r (j+1) ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n) :=
    ⟨hl.trans (by simpa [scale] using scale_mono hr (Nat.zero_le (j+1))),
      (scale_mono hr (show j+1 ≤ L from hj)).trans hu⟩
  choose! H hmass _ hbound hmix using fun j hj => hn _ (hs j hj)
  have h : BandFamily (prefixLaw hp hp' lam n) H r L M ((n:ℝ)^(-ε)) C := by
    refine ⟨prefix_atomic _ _ _ _,fun i hi => (hmix i hi).choose_spec.atomic,hphi,hM.le,
      by positivity,hC.le,?_⟩
    intro j hj x
    have hs' := scale_pos hr (j+1)
    have hb := mul_le_mul_of_nonneg_left (hbound j hj x) (inv_pos.mpr hs').le
    unfold smear
    rw [abs_mul,abs_of_pos (inv_pos.mpr hs')]
    exact hb.trans_eq (by ring)
  exact h.clip hr hA he (hn' L hL) hB.le hpsi hmass

end
end Astra.Information
#print axioms Astra.Information.clipped_prefix
