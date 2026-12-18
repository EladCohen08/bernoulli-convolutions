import Many.Tail

open MeasureTheory Filter Real
open scoped Classical Topology
namespace Astra.Many
open Information
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α)
variable [MeasurableSpace α] [MeasurableSingletonClass α]

section
omit [MeasurableSpace α] [MeasurableSingletonClass α]
theorem prefix_band (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (hsur : log (1 / lam) < H) {u : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hu : Annular M u) (ht : ∀ x, |u x| ≤ M * bell x ^ 2)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        ∃ H : TestLaw, H 1 ≤ (n:ℝ)^(-R) ∧
          (∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ H f ∧ H f ≤ prefixTest A lam n f) ∧
          (∀ x, |prefixTest A lam n (testAt x s u)| ≤
            (n:ℝ)^(-ε) * prefixTest A lam n (testAt x s bell) +
              2 * M * H (testAt x s bell)) ∧
          (∃ I : Set ℝ, Mixture I 0 H) := by
  obtain ⟨c,hc,h⟩ := independent_pairs A lam h0 h1 hdist hsur
  obtain ⟨a,ha,hpair⟩ := h (1/64) (by norm_num) R hR
  obtain ⟨ε,hε,he⟩ := saving_power (M := M) ha.1 ha.2.le hc
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,hpair] with n he' hn
  intro s hs
  have hl : (0:ℝ) < lam := h0
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  obtain ⟨G,H,hid,hG,hH,herr⟩ := hn s hs
  rw [hid]
  refine ⟨H,herr,fun f hf => ⟨hH.positive _ hf,le_add_of_nonneg_left (hG.positive _ hf)⟩,
    ?_,_,hH⟩
  intro x
  have hb : ∀ y, 0 ≤ testAt x s bell y := fun _ => (bell_pos _).le
  have hv := Averaged.start hu ht a
  have hg := hG.contraction_bound ha.1 ha.2.le hs' hM hv x
  have hh := hH.contraction_bound ha.1 ha.2.le hs' hM hv x
  have hs0 : saving a 0 = 2 := by simp [saving]
  rw [zero_add,hs0] at hh
  rw [Pi.add_apply,Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add (hg.trans ?_) (hh.trans_eq (by ring)))
  exact mul_le_mul he' (le_add_of_nonneg_right (hH.positive _ hb))
    (hG.positive _ hb) (by positivity)

theorem psi_band (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (hsur : log (1 / lam) < H) {R : ℝ} (hR : 0 < R) :
    ∃ C > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        ∃ H : TestLaw, H 1 ≤ (n:ℝ)^(-R) ∧
          (∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ H f ∧ H f ≤ prefixTest A lam n f) ∧
          (∀ x, |prefixTest A lam n (testAt x s psi)| ≤
            (n:ℝ)^(-ε) * prefixTest A lam n (testAt x s bell) +
              C * H (testAt x s bell)) ∧
          (∃ I : Set ℝ, Mixture I 0 H) := by
  obtain ⟨M,hM,hu,ht⟩ := psi_kernel
  exact ⟨2*M,by positivity,prefix_band A lam h0 h1 hdist hsur hM.le hu ht hR⟩

theorem clipped_prefix (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (hsur : log (1 / lam) < H) {R : ℝ} (hR : 0 < R) :
    ∃ δ > (0:ℝ), ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ r > (0:ℝ), ∀ L : ℕ, (L:ℝ) ≤ (n:ℝ)^δ →
        lam^n * exp (-√(n:ℝ)) ≤ r → scale r L ≤ lam^n →
        Clipped (prefixTest A lam n) r (scale r L) P (Q * L * (n:ℝ)^(-R)) := by
  obtain ⟨C,hC,ε,hε,hband⟩ := psi_band A lam h0 h1 hdist hsur hR
  obtain ⟨M₀,hA,he⟩ := bell_lower
  obtain ⟨M,hM,hphi⟩ := phi_tail
  obtain ⟨B,hB,_,hpsi⟩ := psi_kernel
  have hc : 0 < cost M₀ := by
    have : 0 < M₀ := by linarith
    unfold cost
    positivity
  refine ⟨ε/2,by positivity,B*2*cost M₀*M,by positivity,B*2*cost M₀*C*π,by positivity,?_⟩
  filter_upwards [hband,absorb hε _ hc.le] with n hn hn'
  intro r hr L hL hl hu
  have hs (j : ℕ) (hj : j < L) :
      scale r (j+1) ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n) :=
    ⟨hl.trans (by simpa [scale] using scale_mono hr (Nat.zero_le (j+1))),
      (scale_mono hr (show j+1 ≤ L from hj)).trans hu⟩
  choose! H hmass _ hbound hmix using fun j hj => hn _ (hs j hj)
  have h : BandFamily (prefixTest A lam n) H r L M ((n:ℝ)^(-ε)) C := by
    refine ⟨prefix_atomic _ _ _,fun i hi => (hmix i hi).choose_spec.atomic,hphi,hM.le,
      by positivity,hC.le,?_⟩
    intro j hj x
    have hs' := scale_pos hr (j+1)
    have hb := mul_le_mul_of_nonneg_left (hbound j hj x) (inv_pos.mpr hs').le
    unfold smear
    rw [abs_mul,abs_of_pos (inv_pos.mpr hs')]
    exact hb.trans_eq (by ring)
  exact h.clip hr hA he (hn' L hL) hB.le hpsi hmass

end
open Analysis Density

private lemma exceptional (k : ℕ) {j n L : ℕ} (hj : 0 < j) (hn : j ≤ n) (hl : L ≤ n)
    {Q : ℝ} (hQ : 0 < Q) :
    Q * L * (n:ℝ)^(-((k+1:ℕ):ℝ)) ≤ Q * (1 / (j:ℝ)^k) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hj.trans_le hn
  have hj0 : (0:ℝ) < j := by positivity
  rw [rpow_neg hn0.le, rpow_natCast, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ.le
  refine le_trans (mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ n by exact_mod_cast hl)
    (by positivity)) ?_
  rw [show (n:ℝ) * ((n:ℝ)^k * n)⁻¹ = 1/(n:ℝ)^k by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hj0.le (by exact_mod_cast hn) _)

theorem separated_band (lam : ℝ) (hl : 0 < lam) (hl' : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (half : 1/2 < lam) (hsur : log (1 / lam) < H)
    (hf : FourierDecay (law A lam)) (k : ℕ) :
    ∃ K : ℝ, ∀ᶠ j : ℕ in atTop,
      bandMass (law A lam) j ≤ K * (1 / (j:ℝ)^k) := by
  let B := 1 / (1 - lam)
  obtain ⟨δ,hδ,P,hP,Q,hQ,hclip⟩ := clipped_prefix A lam hl hl' hdist hsur
    (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))
  obtain ⟨d,hd,hfit⟩ := choose_scales half hl' hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hclip
  have htail := tail_saving hf hd k
  refine ⟨(2 * envelopeCost B + 1) * π * P + (1 + mass phi) * Q,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,hfit,htail]
    with j hj hjN hfit' ht
  obtain ⟨n,L,hn,hL,hLn,hLd,hlow,hs,hS⟩ := hfit'
  have hc := hN n (hjN.trans hn) _ (rad_pos _) L hL hlow hs
  have hr : rad j ≤ scale (rad j) L := by
    simpa [scale] using scale_mono (rad_pos j) (Nat.zero_le L)
  have hv := one_le_pow₀ (show (1:ℝ) ≤ j by exact_mod_cast hj) (n := k)
  have h := filtered_prefix (prefix_atomic A lam n) (prefix_mass A lam n)
    (scale_pos (rad_pos j) L) (rad_pos j) hr hP hc (support_bound A hl hl')
    (pow_pos hl n) hS hv (ht _ _ hLd hs)
  unfold bandMass
  rw [show rad (j+1) = rad j / 2 by unfold rad; rw [pow_succ]; ring]
  simp_rw [band_eq A hl hl' n (rad_pos j)]
  exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (exceptional k hj hn hLn hQ)
    (add_nonneg zero_le_one (mass_nonneg phi)))).trans_eq (by unfold B; ring))

/-- Absorb the finitely many exceptional indices into a single constant. -/
private lemma extend_bound (f : ℕ → ℝ) (K : ℝ)
    (h : ∀ᶠ j : ℕ in atTop, f j ≤ K * (1 / (j:ℝ)^2)) :
    ∃ C : ℝ, ∀ j : ℕ, f j ≤ C * (1 / ((j+1:ℕ):ℝ)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := ((Finset.range (N+1)).finite_toSet.image
    (fun j : ℕ => f j * ((j+1:ℕ):ℝ)^2)).bddAbove
  refine ⟨max B (4 * |K|),fun j => ?_⟩
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  by_cases hj : j ≤ N
  · exact (hB ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩).trans (le_max_left _ _)
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hK := (hN j (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at hK
  have hg : ((j+1:ℕ):ℝ)^2 ≤ 4 * (j:ℝ)^2 := by push_cast; nlinarith
  apply le_trans _ (le_max_right _ _)
  rcases le_total 0 (f j) with hp | hn
  · linarith only [hK,mul_le_mul_of_nonneg_left hg hp]
  exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (by positivity)

/-- Super-logarithmic Fourier decay plus entropy at a single linear
resolution per block. No separation hypothesis. -/
theorem density_of_fine {lam H : ℝ} (hl : 1/2 < lam) (hu : lam < 1)
    (hf : Fine A lam H)
    (hs : log (1 / lam) < H) (hdec : FourierDecay (law A lam)) :
    law A lam ≪ volume := by
  obtain ⟨K,h⟩ := separated_band A lam (by linarith) hu hf hl hs hdec 2
  exact ac_of_band_decay ⟨phi,phi_cont,phi_int,phi_mass,extend_bound _ K h⟩

end
end Astra.Many
#print axioms Astra.Many.density_of_fine
