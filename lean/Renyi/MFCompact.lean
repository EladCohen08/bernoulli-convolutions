import Renyi.MFTilt

/-! # Uniform supporting-line bounds from pointwise pressure convergence -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

variable {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b ε : ℝ}

lemma compact_support_line (hm : ∀ n, Antitone (f n))
    (ht : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hh : ∀ t : ℝ, 0 < t → b ≤ F t + t*a) (he : 0 < ε) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) T, b-ε ≤ f n t + t*(a+ε) := by
  let U (u : Set.Ioi (0:ℝ)) := {t : ℝ | t < u ∧ (u-t)*a < ε/2}
  have ho (u) : IsOpen (U u) :=
    (isOpen_lt continuous_id (continuous_const (y := (u:ℝ)))).inter
      (isOpen_lt (by fun_prop : Continuous (fun t : ℝ => ((u:ℝ)-t)*a)) continuous_const)
  have hc : Set.Icc (0:ℝ) T ⊆ ⋃ u, U u := by
    intro t hx
    have h : ∀ᶠ y in 𝓝 t, (y-t)*a < ε/2 :=
      (show Continuous (fun y : ℝ => (y-t)*a) by fun_prop).continuousAt.eventually
        (eventually_lt_nhds (by simpa using half_pos he : (t-t)*a < ε/2))
    obtain ⟨u,hu,hu'⟩ := h.exists_gt
    exact Set.mem_iUnion.mpr ⟨⟨u,hx.1.trans_lt hu⟩,hu,hu'⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  have he' : ∀ᶠ n in atTop, ∀ u ∈ S, F u - ε/2 < f n u := by
    rw [Finset.eventually_all]
    intro u _
    exact (ht u (le_of_lt u.property)).eventually (eventually_gt_nhds (by linarith))
  filter_upwards [he'] with n hn
  intro t h
  obtain ⟨u,hu,hu'⟩ := Set.mem_iUnion₂.mp (hS h)
  linarith only [hu'.2,hh u u.property,hn u hu,hm n hu'.1.le,mul_nonneg h.1 he.le]

lemma uniform_support_line (hm : ∀ n, Antitone (f n))
    (ht : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hh : ∀ t : ℝ, 0 < t → b ≤ F t + t*a) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop,
      f n 0 ≤ f n T + T*(a+ε) ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, b-ε ≤ f n t + t*(a+ε) := by
  obtain ⟨T,hT⟩ := exists_gt (max 0 ((F 0-b+1)/ε))
  have hpos := (le_max_left _ _).trans_lt hT
  have hlarge := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hT)
  have hgap : F 0 < F T + T*(a+ε) := by linarith [hh T hpos]
  have hd := (ht 0 le_rfl).eventually_lt ((ht T hpos.le).add_const (T*(a+ε))) hgap
  refine ⟨T,hpos,?_⟩
  filter_upwards [hd,compact_support_line hm ht hh he T] with n hn hn' using ⟨hn.le,hn'⟩

end
end Astra.Multifractal
