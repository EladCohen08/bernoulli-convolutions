import Overlap.Full

/-! # The two branches have a common part of positive mass -/
open MeasureTheory Filter Real Finset
namespace Astra.Overlap
open Information Density
noncomputable section
variable {p lam : ℝ} (hp : 0 < p) (hu : p < 1)
variable {m : ℕ} {f : ℝ → ℝ}

def branch (lam : ℝ) (f : ℝ → ℝ) (u : Word m) (x : ℝ) :=
  (coin m p hp hu).wt u * f ((x-value m lam u)/lam^m) / lam^m

lemma branch_int (hl : 0 < lam) (hf : Integrable f) (u : Word m) :
    Integrable (branch hp hu lam f u) :=
  (((hf.comp_div (pow_pos hl m).ne').comp_sub_right _).const_mul _).div_const _

lemma branch_mass (hl : 0 < lam) (hf : ∫ x, f x = 1) (u : Word m) :
    ∫ x, branch hp hu lam f u x = (coin m p hp hu).wt u := by
  unfold branch
  rw [integral_div,integral_const_mul,show (∫ x, f ((x - value m lam u) / lam^m)) =
      ∫ x, f (x / lam^m) by
        simpa only [sub_eq_add_neg] using
          integral_add_right_eq_self (fun x => f (x/lam^m)) (-value m lam u),
      Measure.integral_comp_div,hf,smul_eq_mul,abs_of_pos (pow_pos hl m),mul_one,
      mul_div_cancel_right₀ _ (pow_pos hl m).ne']

lemma branch_nonneg (hl : 0 < lam) (hf : ∀ x, 0 ≤ f x) (u : Word m) (x : ℝ) :
    0 ≤ branch hp hu lam f u x :=
  div_nonneg (mul_nonneg (positive ..).le (hf _)) (pow_pos hl _).le

lemma branch_pos (hl : 0 < lam) {B : ℝ}
    (hf : ∀ᵐ x ∂volume, x ∈ Set.Ioo 0 B → 0 < f x) (u : Word m) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioo (value m lam u) (value m lam u + lam^m * B) →
      0 < branch hp hu lam f u x := by
  let E := {x | ¬(x ∈ Set.Ioo 0 B → 0 < f x)}
  have hE : volume E = 0 := ae_iff.mp hf
  have h' : ∀ᵐ x ∂volume, (x-value m lam u)/lam^m ∉ E := by
    rw [ae_iff]
    simp only [not_not]
    change volume ((fun x => (x-value m lam u)/lam^m) ⁻¹' E) = 0
    have e : (fun x => (x-value m lam u)/lam^m) =
        (fun x => -value m lam u / lam^m + (lam^m)⁻¹*x) := by
      funext x
      ring
    rw [e,volume_affine _ (by positivity),hE,mul_zero]
  filter_upwards [h'] with x hx
  rintro ⟨h1,h2⟩
  have h3 : 0 < f ((x-value m lam u)/lam^m) := by
    by_contra hn
    exact hx fun h => hn (h ⟨div_pos (sub_pos.mpr h1) (pow_pos hl _),
      (div_lt_iff₀ (pow_pos hl _)).mpr (by linarith)⟩)
  exact div_pos (mul_pos (positive ..) h3) (pow_pos hl _)

lemma common_mass (hl : 0 < lam) {B : ℝ} (hn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hf : ∀ᵐ x ∂volume, x ∈ Set.Ioo 0 B → 0 < f x) (u v : Word m)
    (hd : |value m lam u - value m lam v| < lam^m * B) :
    0 < ∫ x, min (branch hp hu lam f u x) (branch hp hu lam f v x) := by
  have hn' := branch_nonneg (m := m) hp hu hl hn
  have hi' := branch_int (m := m) hp hu hl hi
  apply (integral_pos_iff_support_of_nonneg (fun x => le_min (hn' u x) (hn' v x))
    ((hi' u).inf (hi' v))).mpr
  let l := max (value m lam u) (value m lam v)
  let r := min (value m lam u + lam^m*B) (value m lam v + lam^m*B)
  have h : l < r := by
    obtain ⟨h1,h2⟩ := abs_lt.mp hd
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  refine lt_of_lt_of_le (show 0 < volume (Set.Ioo l r) by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)) (measure_mono_ae ?_)
  filter_upwards [branch_pos hp hu hl hf u,branch_pos hp hu hl hf v] with x h1 h2
  intro hx
  obtain ⟨⟨h3,h4⟩,⟨h5,h6⟩⟩ := And.intro (max_lt_iff.mp hx.1) (lt_min_iff.mp hx.2)
  exact (lt_min (h1 ⟨h3,h5⟩) (h2 ⟨h4,h6⟩)).ne'

end
end Astra.Overlap
#print axioms Astra.Overlap.common_mass
