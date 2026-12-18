import Renyi.FSetup

/-!
# The exact coarse moment rate without a separation assumption

Two strict losses cannot occur simultaneously. A loss compared to the
ambient rate yields an inverse Young estimate. A loss compared to exact
entropy makes the small-union option inexpensive. The estimates for the
two options contradict the definition of the limiting rate.
-/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β a q : ℝ}

theorem identify (h : Slope A β q a) (hb : 1 < β) (hq : 1 < q) :
    a = (q-1)*min (log β) (Renyi.h A β⁻¹ q) := by
  have hq0 : 0 < q := by linarith
  have hq1 := sub_pos.mpr hq
  rw [mul_min_of_nonneg _ _ hq1.le]
  obtain ⟨h1,h2⟩ := h.ceiling hb hq
  apply (le_min h1 h2).eq_or_lt.resolve_right
  intro hl
  obtain ⟨hL,hE⟩ := lt_min_iff.mp hl
  let H := (q-1)*Renyi.h A β⁻¹ q
  let D := (H-a)/5
  have hD : 0 < D := div_pos (sub_pos.mpr hE) (by norm_num)
  obtain ⟨δ,hδ,hδ'⟩ := tiny (3*(q-1)) hD
  obtain ⟨g,hg,hg'⟩ := tiny q hD
  obtain ⟨κ,hκ,hκ',hχ,hH⟩ := choose_shift hD hδ (log β) H
  have hlow := low_afford h hq hD (δ := δ) (g := g) (by linarith only [hδ'])
    (by linarith only [hg']) hH (by change 5*D ≤ H-a; unfold D; linarith)
  obtain ⟨S⟩ := test_exists A hb hδ
  obtain ⟨u,ζ,hu,hu',hz,huz,ha,hb'⟩ := choose_mask S hg hκ
  obtain ⟨K,hK⟩ := skip_exists S
  obtain ⟨θ,hθ,hθ'⟩ := tiny (16*K) hz
  let η := loss S.T.L*θ/2
  have hη : 0 < η := half_pos (mul_pos (loss_pos S.T.hpL) hθ)
  obtain ⟨c,L,hc,hL',hyoung⟩ := h.young hb hq hL hη
  let b := min η (c/q)
  have hbp : 0 < b := by unfold b; positivity
  have hbc : b*q ≤ c := (le_div_iff₀ hq0).mp (min_le_right ..)
  let γ := min (g/4) (b*θ/2)
  have hγ : 0 < γ := by unfold γ; positivity
  have hex : ∀ᶠ M : ℕ in atTop, Young A β q η c M → False := by
    filter_upwards [eventually_gt_atTop 0,hlow,forbidden h hq hγ,
      (tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop 64),
      eventually_slope (by positivity : 0 < ζ/4) K,
      eventually_slope (by positivity : 0 < δ/4) (log 41),
      log_afford (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 < b*θ/2) (log (2*K:ℝ))]
      with M hM hlow' hno hB hm hM' hs hy
    obtain ⟨n,r,J,W,hr,h3,h4⟩ := window_for S hδ hM hM'.le hκ hκ' hχ ha hb'
    have hr' : r ≤ M := W.short.le
    have h5 : log (r+1:ℝ)+log (2*K:ℝ) ≤ b*θ/2*M := by
      linarith only [hs r hr']
    obtain ⟨N,hN,hyes⟩ := W.combine hK hq hB hg (hlow' n r W.size hr)
      hu hu' huz hz h3 h4 hθ.le hθ' hm.le hy (by unfold η; ring) hbp hbc
      (min_le_left ..) h5 (show γ ≤ g/4 from min_le_left ..) (min_le_right ..)
    exact hno N hN hyes
  have ht : Tendsto (fun k : ℕ => L*(k+1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hL')) tendsto_id
  obtain ⟨k,hy,hno⟩ := (hyoung.and (ht.eventually hex)).exists
  exact hno hy

theorem exact_rate (A : Alphabet α) (hb : 1 < β) (hq : 1 < q) :
    Tendsto (fun n : ℕ => -log (coarse A β q n)/n) atTop
      (𝓝 ((q-1)*min (log β) (Renyi.h A β⁻¹ q))) := by
  obtain ⟨a,h⟩ := has_slope A hb hq
  rw [← identify h hb hq]
  exact h

end
end Astra.Free
#print axioms Astra.Free.identify
#print axioms Astra.Free.exact_rate
