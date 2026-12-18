import Renyi.FiAll

/-! # Partition sums on a fibre, with collisions counted once -/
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

/-- A finite sum over those distinct values that have a genuine infinite tail. -/
def Z (A : Alphabet α) (l q : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ v ∈ prefixes A l n x, weight A l n v ^ q

def exponent (A : Alphabet α) (l q x : ℝ) (n : ℕ) := log (Z A l q n x)/n

omit [MeasurableSingletonClass α] in
lemma Z_zero (A : Alphabet α) (l : ℝ) (n : ℕ) (x : ℝ) :
    Z A l 0 n x = (prefixes A l n x).card := by simp [Z]

omit [MeasurableSingletonClass α] in
lemma Z_nn (A : Alphabet α) (l q : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ Z A l q n x :=
  sum_nonneg fun _ h => rpow_nonneg (Renyi.weight_pos A l (mem_prefixes.mp h).1).le _

lemma Z_pos (hl : l ≠ 0) (hu : |l| < 1) (hx : x ∈ (law A l).support) (q : ℝ) (n : ℕ) :
    0 < Z A l q n x := by
  rw [coding A hl hu] at hx
  obtain ⟨ω,rfl⟩ := hx
  refine sum_pos (fun _ h => rpow_pos_of_pos (Renyi.weight_pos A l (mem_prefixes.mp h).1) _)
    ⟨read A l n ω,mem_compatible.mpr ⟨read_mem _ _ _ _,reaches A hl hu n ω⟩⟩

omit [MeasurableSingletonClass α] in
lemma Z_anti (A : Alphabet α) (l : ℝ) (n : ℕ) (x : ℝ) :
    Antitone (fun q => Z A l q n x) := by
  intro q r h
  refine sum_le_sum fun v hv => rpow_le_rpow_of_exponent_ge
    (Renyi.weight_pos A l (mem_prefixes.mp hv).1) ?_ h
  rw [← Renyi.weights_sum A l n]
  exact single_le_sum (fun _ he => (Renyi.weight_pos A l he).le) (mem_prefixes.mp hv).1

omit [MeasurableSingletonClass α] in
lemma power_le (A : Alphabet α) (l q : ℝ) (n : ℕ) (x : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    Z A l q n x ^ t ≤ Z A l (q*t) n x := by
  have h (v : ℝ) : 0 ≤ weight A l n v := by
    apply sum_nonneg
    intro w _
    split
    · exact (Many.positive _ _ _).le
    exact le_rfl
  unfold Z
  simp_rw [rpow_mul (h _) q t]
  exact Low.concave_sum _ (fun v => rpow_nonneg (h v) _) ht ht' _

omit [MeasurableSingletonClass α] in
lemma Z_heavy (A : Alphabet α) (l : ℝ) (n : ℕ) (x : ℝ) (hq : 0 ≤ q) (ht : 0 < t) :
    ((heavy A l n t x).card : ℝ)*t^q ≤ Z A l q n x := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun v => weight A l n v ^ q)
    (fun _ hv => rpow_le_rpow ht.le (mem_heavy.mp hv).2 hq)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun v hv _ =>
    rpow_nonneg (Renyi.weight_pos A l (mem_prefixes.mp hv).1).le _)

end
end Astra.Fibres
