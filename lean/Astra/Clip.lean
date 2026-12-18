import Astra.Maximum

/-! # Clipping the exceptional terms in the maximal estimate -/
open MeasureTheory Real Finset
namespace Astra.Information
noncomputable section

lemma psi_int : Integrable psi :=
  ((phi_int.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)).const_mul 2).sub phi_int

lemma smear_cont (F : TestLaw) (h : Atomic F) {u : ℝ → ℝ} (hu : Continuous u) (s : ℝ) :
    Continuous (smear F u s) := by
  unfold smear
  apply continuous_const.mul
  induction h with
  | zero => exact continuous_const
  | point x => exact hu.comp (show Continuous (fun y => (y-x)/s) by fun_prop)
  | add _ _ ih ih' => exact ih.add ih'
  | scale ha _ ih => exact continuous_const.mul ih

lemma psi_cont : Continuous psi := by
  unfold psi
  have := phi_cont
  fun_prop

theorem split_envelope {f g e : ℝ → ℝ}
    (hfC : Continuous f) (hgC : Continuous g)
    (hf : Integrable f) (hg : Integrable g) (he : Integrable e) (hg0 : ∀ x, 0 ≤ g x) (he0 : ∀ x, 0 ≤ e x)
    (hh : ∀ x, |f x| ≤ g x + e x) :
    ∃ u v : ℝ → ℝ, f = u + v ∧ Integrable u ∧ Integrable v ∧ Continuous u ∧ Continuous v ∧
      (∀ x, |u x| ≤ g x) ∧ (∫ x, |v x|) ≤ ∫ x, e x := by
  let u := fun x => max (-g x) (min (g x) (f x))
  have hu : Integrable u := hg.neg.sup (hg.inf hf)
  have hv := hf.sub hu
  have huc : Continuous u := hgC.neg.max (hgC.min hfC)
  refine ⟨u,f-u,?_,hu,hv,huc,hfC.sub huc,?_,integral_mono hv.abs he ?_⟩
  · abel
  · intro x
    unfold u
    rw [abs_le]
    specialize hg0 x
    grind
  intro x
  have := abs_le.mp (hh x)
  change |f x - max (-g x) (min (g x) (f x))| ≤ e x
  rw [abs_le]
  specialize hg0 x
  specialize he0 x
  grind

def Clipped (F : TestLaw) (r S P Q : ℝ) : Prop :=
  ∃ u v : ℝ → ℝ, smear F psi r = u + v ∧ Integrable u ∧ Integrable v ∧ Continuous u ∧ Continuous v ∧
    (∀ x, |u x| ≤ P * smear F bell S x) ∧ (∫ x, |v x|) ≤ Q

theorem BandFamily.clip {F : TestLaw} {H : ℕ → TestLaw} {L : ℕ} {M E C r A B η : ℝ}
    (h : BandFamily F H r L M E C) (hr : 0 < r)
    (ha : 1 ≤ A) (he : ∀ x, bell x ≤ 2 * A^3 * (∫ y, bell y * phi (x-A*y)))
    (hsmall : cost A * E * L ≤ 1/2) (hB : 0 ≤ B) (hpsi : ∀ x, |psi x| ≤ B * bell x ^ 2)
    (hh : ∀ j < L, H j 1 ≤ η) :
    Clipped F r (scale r L) (B * 2 * cost A * M) (B * 2 * cost A * C * π * L * η) := by
  have hc : 0 < cost A := by
    have : 0 < A := by linarith
    unfold cost
    positivity
  let e := fun j => smear (H j) bell (scale r (j+1))
  let D := B * 2 * cost A * C
  have hD : 0 ≤ D := mul_nonneg (by positivity) h.cpos
  have hi (j) (hj : j ∈ range L) : Integrable (e j) :=
    (smear_integral (h.residual _ (mem_range.mp hj)) bell_int (scale_pos hr _)).1
  have hbound : (∫ x, D * ∑ j ∈ range L, e j x) ≤ D * π * L * η := by
    rw [integral_const_mul,integral_finsetSum _ hi]
    have hb (j) (hj : j ∈ range L) : (∫ x, e j x) ≤ π * η := by
      have hj' := mem_range.mp hj
      unfold e
      rw [(smear_integral (h.residual _ hj') bell_int (scale_pos hr _)).2,bell_mass]
      exact mul_le_mul_of_nonneg_left (hh _ hj') pi_pos.le
    have ht := sum_le_sum hb
    rw [sum_const,card_range,nsmul_eq_mul] at ht
    exact (mul_le_mul_of_nonneg_left ht hD).trans_eq (by ring)
  have hu := (smear_integral h.base psi_int hr).1
  have hg := (smear_integral h.base bell_int (scale_pos hr L)).1.const_mul (B * 2 * cost A * M)
  have hge (x) : 0 ≤ B * 2 * cost A * M * smear F bell (scale r L) x :=
    mul_nonneg (mul_nonneg (by positivity) h.mpos) (smear_pos h.base (scale_pos hr L) x)
  obtain ⟨u,v,hid,hiu,hiv,huc,hvc,hux,hv⟩ := split_envelope
    (smear_cont _ h.base psi_cont _) (continuous_const.mul (smear_cont _ h.base bell_cont _))
    hu hg
    ((integrable_finsetSum _ hi).const_mul D) hge
    (fun x => mul_nonneg hD (sum_nonneg fun j hj =>
      smear_pos (h.residual j (mem_range.mp hj)) (scale_pos hr _) x)) (fun x =>
      (smear_abs h.base hB hpsi hr x).trans
        ((mul_le_mul_of_nonneg_left (h.maximum hr ha he hsmall x) hB).trans_eq (by
          unfold D e; simp only [Pi.mul_apply]; ring)))
  exact ⟨u,v,hid,hiu,hiv,huc,hvc,hux,hv.trans hbound⟩

end
end Astra.Information
#print axioms Astra.Information.BandFamily.clip
