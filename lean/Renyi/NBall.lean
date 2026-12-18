import Renyi.NProject
import Renyi.MPositive

/-! # Ball moments controlled from exact block probabilities -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary.Path
open Orders Square
open Many (Alphabet Word val first seqLaw)
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l D q : ℝ} {m : ℕ}
    (U : Path T l α) {P : Measure Ω} [IsProbabilityMeasure P] {R : Law (Word α m)}

lemma moment_cmp (C : Grouping U.A l m) (hr : R.Full) (hm : 0 < m)
    (hD : 0 < D) (hd : U.code.Decoupled P m D)
    (h : ∀ z, U.code.mass P m z ≤ 2*hist R (val U.A m l) z)
    (hq : 1 < q) (k : ℕ) :
    moment (U.image P) q ((l^m)^k) ≤
      exp (q*log (2*D)*k)*moment (reference C hr) q ((U.stretch C+width C)*(l^m)^k) := by
  let r := (l^m)^k
  let X := U.image P
  let Q := reference C hr
  let u := (U.stretch C+width C)*r
  let z := (2*D)^k
  let G := fun a => U.bridge P r a ^ (q-1)
  have hz : 0 < z := by unfold z; positivity
  have hi := U.compare C hr hD hd h k G (fun _ => rpow_nonneg measureReal_nonneg _)
  have he : exp (q*log (2*D)*k) = z*z^(q-1) := by
    rw [← power_step hz.le hq,Real.rpow_def_of_pos hz]
    unfold z
    rw [log_pow]
    congr 1
    ring
  rw [he,mul_assoc]
  refine le_trans ?_ (hi.trans (mul_le_mul_of_nonneg_left ?_ hz.le))
  · have hv := moment_integrable X hq r
    change (∫ x, X.real (closedBall x r) ^ (q-1) ∂P.map U.project) ≤ _
    rw [integral_map U.measurable_project.aemeasurable hv.aestronglyMeasurable]
    refine integral_mono_of_nonneg (ae_of_all _ (fun _ => rpow_nonneg measureReal_nonneg _))
      (U.code.integrable_read P (m*k) G) ?_
    exact ae_of_all _ fun x => rpow_le_rpow measureReal_nonneg (U.bridge_left P m k x)
      (sub_nonneg.mpr hq.le)
  have hv := moment_integrable Q hq u
  change _ ≤ z^(q-1) * (∫ y, Q.real (closedBall y u) ^ (q-1) ∂(seqLaw
    (Low.reweight C hr)).map (draw C))
  rw [integral_map (measurable_draw C).aemeasurable hv.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_mono (word_int C hr k G)
    ((hv.comp_measurable (measurable_draw C)).const_mul _) ?_
  intro y
  refine (rpow_le_rpow measureReal_nonneg (U.bridge_right C hr hm hD hd h k y)
    (sub_nonneg.mpr hq.le)).trans_eq ?_
  exact Real.mul_rpow hz.le measureReal_nonneg

lemma moment_own (P : Measure Ω) [IsProbabilityMeasure P] (hq : 1 < q) (n : ℕ) :
    U.code.Z P q n ≤ moment (U.image P) q ((2*(1/(1-l)))*l^n) := by
  let r := (2*(1/(1-l)))*l^n
  have hi := moment_integrable (U.image P) hq r
  rw [Code.Z,Table.energy_eq _ _ hq,moment]
  conv_rhs => arg 1; rw [image]
  rw [integral_map U.measurable_project.aemeasurable hi.aestronglyMeasurable]
  refine integral_mono ((U.code.table n).integrable P
    (fun z => (U.code.table n).mass P z ^ (q-1))) (hi.comp_measurable U.measurable_project) ?_
  exact fun x => rpow_le_rpow measureReal_nonneg (U.own_mass P n x) (sub_nonneg.mpr hq.le)

end
end Astra.Stationary.Path
