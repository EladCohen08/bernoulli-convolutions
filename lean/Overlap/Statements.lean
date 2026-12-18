import Overlap.Pure
import Overlap.Stress

/-! # Public statement with the probability law and the entropy expanded
This file checks the interface independently of the abbreviations for
the law, weights, value and rate used inside the proof. -/
open MeasureTheory ProbabilityTheory Real Finset
open scoped Classical
namespace Astra.Overlap
noncomputable section

def distribution (lam p : ℝ) (hp : 0 < p) (hq : p < 1) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ =>
    bernoulliMeasure true false (⟨p,hp.le,hq.le⟩ : Set.Icc (0:ℝ) 1))).map
    (fun ω : ℕ → Bool => ∑' i, lam^i * (if ω i then (1:ℝ) else 0))

def H (lam p : ℝ) (n : ℕ) : ℝ :=
  let S (u : Fin n → Bool) := ∑ j : Fin n, lam^(j:ℕ) * (if u j then (1:ℝ) else 0)
  let W (u : Fin n → Bool) := ∏ j, if u j then p else 1-p
  ∑ u, W u * -log (∑ v, if S v = S u then W v else 0)

def h (lam p : ℝ) := ⨅ n : ℕ, H lam p (n+1) / ((n:ℝ)+1)

theorem classification {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hs : ¬ IsSalem a) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    (distribution a⁻¹ p hp hq ≪ volume ↔ log a < h a⁻¹ p) ∧
    (Measure.MutuallySingular (distribution a⁻¹ p hp hq) volume ↔ h a⁻¹ p ≤ log a) := by
  have e : distribution a⁻¹ p hp hq = Density.bernoulliConv a⁻¹ p := by
    unfold distribution Density.bernoulliConv Density.bitsMeasure Density.bitMeasure
    rw [Set.projIcc_of_mem _ ⟨hp.le,hq.le⟩]
    rfl
  have eh : h a⁻¹ p = rate hp hq a⁻¹ := rfl
  rw [e,eh]
  exact ⟨non_salem_iff ha ha' halg hs hp hq,singular_iff ha ha' halg hs hp hq⟩

end
end Astra.Overlap
#print axioms Astra.Overlap.classification
