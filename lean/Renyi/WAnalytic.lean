import Renyi.WScore

/-! # Only finitely many zeros occur in a compact frequency range -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (β : ℝ) (Q m : ℕ)

lemma analytic : AnalyticOnNhd ℝ (spec A β Q m) Set.univ := by
  have he : spec A β Q m = ((twin A).iid (Fin m)).wave (fun _ => 1)
      (series β (phase A Q) m) := funext fun t => (spec_wave ..).symm
  rw [he]
  intro x _
  unfold Law.wave Law.E
  apply Finset.analyticAt_fun_sum
  intro y _
  exact analyticAt_const.mul (analyticAt_const.mul
    (Real.analyticAt_cos.comp (analyticAt_id.mul analyticAt_const)))

lemma spec_cont : Continuous (spec A β Q m) :=
  continuous_iff_continuousAt.mpr fun x => (analytic A β Q m x (Set.mem_univ x)).continuousAt

lemma zeros (R : ℝ) :
    {x ∈ Set.Icc (-R) R | spec A β Q m x = 0}.Finite := by
  by_contra hi
  obtain ⟨x,_,hx⟩ := isCompact_Icc.isCountablyCompact.exists_accPt_of_infinite
    (show {x ∈ Set.Icc (-R) R | spec A β Q m x = 0} ⊆ Set.Icc (-R) R from
      fun _ h => h.1) hi
  have he : spec A β Q m = fun _ => 0 :=
    (analytic A β Q m).eq_of_frequently_eq analyticOnNhd_const
      ((accPt_iff_frequently_nhdsNE.mp hx).mono fun _ h => h.2)
  have he' := congrFun he 0
  rw [← spec_wave] at he'
  simp [Law.wave] at he'

end
end Astra.Spacing
