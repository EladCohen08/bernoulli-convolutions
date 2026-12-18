import Renyi.RVGeometry

/-! # Strong law for the information cost under a new letter law -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open ProbabilityTheory
open Many (letterLaw seqLaw series first)
open Renyi (radius)

lemma average (A : Alphabet α) (F : α → ℝ) :
    ∀ᵐ ω ∂seqLaw A, Tendsto (fun n : ℕ => (∑ i ∈ range n, F (ω i)) / n)
      atTop (𝓝 ((single A).E F)) := by
  let X : ℕ → (ℕ → α) → ℝ := fun i ω => F (ω i)
  have hm : Measurable F := measurable_of_countable _
  have hm' (i) : Measurable (X i) := hm.comp (measurable_pi_apply _)
  have he (i) : (seqLaw A).map (fun ω => ω i) = letterLaw A :=
    Measure.infinitePi_map_eval (fun _ : ℕ => letterLaw A) i
  have hi : iIndepFun X (seqLaw A) := iIndepFun_infinitePi (fun _ => hm)
  have hid (i) : IdentDistrib (X i) (X 0) (seqLaw A) (seqLaw A) := by
    refine ⟨(hm' i).aemeasurable,(hm' 0).aemeasurable,?_⟩
    change (seqLaw A).map (F ∘ fun ω => ω i) = (seqLaw A).map (F ∘ fun ω => ω 0)
    rw [← Measure.map_map hm (measurable_pi_apply _),← Measure.map_map hm
      (measurable_pi_apply _),he,he]
  have het : (∫ ω, X 0 ω ∂seqLaw A) = (single A).E F := by
    have hh := integral_map (μ := seqLaw A) (measurable_pi_apply 0).aemeasurable
      hm.aestronglyMeasurable
    rw [he,integral_fintype Integrable.of_finite] at hh
    simp only [measureReal_def,Many.single,ENNReal.toReal_ofReal (A.pos _).le,smul_eq_mul] at hh
    exact hh.symm
  have h := strong_law_ae_real X (Integrable.of_finite.comp_measurable (measurable_pi_apply _))
    (fun _ _ h => hi.indepFun h) hid
  rwa [het] at h

lemma code_mass (A : Alphabet α) (hu : |l| < 1) (n : ℕ) (ω : ℕ → α) :
    exp (-(∑ i ∈ range n, (single A).info A.d (ω i))) ≤
      (law A l).real (closedBall (series A l ω) (2*radius |l| n)) := by
  refine le_trans ?_ (cylinder A hu n ω)
  rw [← Fin.sum_univ_eq_sum_range]
  apply iid_info (single A) A.pos A.d (first n ω) (val A n l)
  intro z hz
  exact sum_congr rfl fun i _ => congrArg (fun t => l^i.val*t) (hz i)

lemma tilted_cost {B : Alphabet α} (hd : B.d = A.d) (hu : |l| < 1)
    (hc : (single B).E ((single A).info A.d) < a) :
    ∀ᵐ x ∂law B l, ∀ᶠ n : ℕ in atTop,
      exp (-a*n) ≤ (law A l).real (closedBall x (2*radius |l| n)) := by
  have hm : MeasurableSet {x | ∀ᶠ n : ℕ in atTop,
      exp (-a*n) ≤ (law A l).real (closedBall x (2*radius |l| n))} := by
    simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const
        (Proximity.measurable_mass _ _)
  apply (ae_map_iff (Many.measurable_series B l).aemeasurable hm).mpr
  filter_upwards [average B ((single A).info A.d)] with ω hω
  have hx : series B l ω = series A l ω := by simp only [Many.series,hd]
  rw [hx]
  filter_upwards [hω.eventually (eventually_lt_nhds hc),eventually_gt_atTop 0] with n hn hn'
  apply le_trans _ (code_mass A hu n ω)
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le

end
end Astra.Scenery
