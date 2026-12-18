import Renyi.FiMany
import Renyi.FiTilt
import Renyi.RVStrong

/-! # Cost-constrained continuations and the block selection -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

variable (C : Grouping A l m) {R : Law (Word α m)} {k : ℕ}

/-- Distinct partial sums of expansions of x. -/
def prefixes (A : Alphabet α) (l : ℝ) (n : ℕ) (x : ℝ) :=
  compatible (atoms A l n) (law A l).support (l^n) x

/-- Partial sums on the fibre whose unconditional probability is at least t. -/
def heavy (A : Alphabet α) (l : ℝ) (n : ℕ) (t x : ℝ) :=
  (prefixes A l n x).filter (fun v => t ≤ weight A l n v)

omit [MeasurableSingletonClass α] in
lemma mem_heavy :
    v ∈ heavy A l n t x ↔ v ∈ prefixes A l n x ∧ t ≤ weight A l n v := mem_filter

omit [MeasurableSingletonClass α] in
lemma mem_prefixes : v ∈ prefixes A l n x ↔ v ∈ atoms A l n ∧
    ∃ y ∈ (law A l).support, v+l^n*y = x := mem_compatible

def send (k : ℕ) (v : ℝ) := offset C k+C.b*v
def point (x : ℝ) := C.c/(1-l^m)+C.b*x

def selected (a : ℝ) (k : ℕ) := (atoms C.A (l^m) k).filter (fun v =>
    exp (-a*((m:ℝ)*k)) ≤ weight A l (m*k) (send C k v))

lemma selection (hr : R.Full) (ha : R.E ((wordLaw A m).info (val A m l)) < a*m) :
    ∀ᵐ ω ∂seqLaw (Low.reweight C hr), ∀ᶠ k : ℕ in atTop,
      read (Low.reweight C hr) (l^m) k ω ∈ selected C a k := by
  let B := Low.reweight C hr
  let F := (wordLaw A m).info (val A m l)
  have he : (single B).E F < a*m := ha
  filter_upwards [average B F] with ω hω
  filter_upwards [hω.eventually (eventually_lt_nhds he),eventually_gt_atTop 0] with k hk hk'
  have hn : 0 < (k:ℝ) := by positivity
  have hh := (div_lt_iff₀ hn).mp hk
  rw [← Fin.sum_univ_eq_sum_range] at hh
  obtain ⟨y,hy,hcost⟩ := grouped_mass C (first k ω)
  change read C.A (l^m) k ω ∈ selected C a k
  apply mem_filter.mpr
  refine ⟨read_mem _ _ _ _,?_⟩
  change val A (m*k) l y = send C k (read C.A (l^m) k ω) at hy
  rw [← hy]
  refine le_trans ?_ hcost
  rw [exp_le_exp,neg_mul,neg_le_neg_iff,← mul_assoc]
  exact hh.le

end
end Astra.Fibres
