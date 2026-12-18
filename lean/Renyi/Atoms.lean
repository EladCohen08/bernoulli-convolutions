import Many.Bounds

/-!
# Exact finite observations

Sums below run over the image of the observation. We collect all the
probabilities over each fiber before taking a real power.
-/

open Finset Real Filter Topology
open scoped Classical
namespace Astra.Renyi
open Many Information
noncomputable section

section Reindex

variable {ι κ : Type*}

def fiberMass (s : Finset ι) (w : ι → ℝ) (f : ι → κ) (a : κ) : ℝ :=
  ∑ i ∈ s, if f i = a then w i else 0

lemma group_sum (s : Finset ι) (w : ι → ℝ) (f : ι → κ) (g : κ → ℝ) :
    ∑ a ∈ s.image f, fiberMass s w f a * g a = ∑ i ∈ s, w i * g (f i) := by
  simp only [fiberMass, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (f i) (mem_image_of_mem _ hi)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]

lemma fiber_pos (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (f : ι → κ) {a : κ} (ha : a ∈ s.image f) : 0 < fiberMass s w f a := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  refine sum_pos' (fun j hj => ?_) ⟨i,hi,by simp [hw i hi]⟩
  split
  · exact (hw j hj).le
  · exact le_rfl

lemma sum_pow_le {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {q : ℝ} (hq : 1 < q) :
    ∑ i ∈ s, w i ^ q ≤ (∑ i ∈ s, w i) ^ q := by
  have h (a : ℝ) (ha : 0 ≤ a) : a ^ q = a * a ^ (q-1) := by
    conv_lhs => rw [show q = 1 + (q-1) by ring, Real.rpow_add' ha (by linarith),Real.rpow_one]
  rw [h _ (sum_nonneg hw),sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [h _ (hw i hi)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hw i hi) (single_le_sum hw hi) (by linarith)) (hw i hi)

end Reindex

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

def atoms (n : ℕ) := univ.image (val A n l)
def weight (n : ℕ) := fiberMass univ (letters A n).wt (val A n l)
def Z (q : ℝ) (n : ℕ) := ∑ a ∈ atoms A l n, weight A l n a ^ q
def H (q : ℝ) (n : ℕ) := -log (Z A l q n) / (q-1)
def h (q : ℝ) := ⨅ n : ℕ, H A l q (n+1) / ((n:ℝ)+1)

lemma weight_at (n : ℕ) (u : Word α n) :
    weight A l n (val A n l u) = prob A l n u := rfl

lemma weight_pos {n : ℕ} {a : ℝ} (ha : a ∈ atoms A l n) : 0 < weight A l n a :=
  fiber_pos _ (fun i _ => positive A _ i) _ ha

lemma grouped (n : ℕ) (g : ℝ → ℝ) :
    ∑ a ∈ atoms A l n, weight A l n a * g a =
      ∑ u, (letters A n).wt u * g (val A n l u) :=
  group_sum univ (letters A n).wt (val A n l) g

lemma weights_sum (n : ℕ) : ∑ a ∈ atoms A l n, weight A l n a = 1 := by
  simpa only [mul_one,Tensor.Law.mass_one] using grouped A l n (fun _ => 1)

lemma entropy_eq (n : ℕ) :
    entropy A l n = ∑ a ∈ atoms A l n, weight A l n a * -log (weight A l n a) :=
  (grouped A l n (fun a => -log (weight A l n a))).symm

lemma z_pos (q : ℝ) (n : ℕ) : 0 < Z A l q n := by
  have : Nonempty (Word α n) := ⟨fun _ => A.left⟩
  exact sum_pos (fun _ ha => rpow_pos_of_pos (weight_pos A l ha) _)
    (univ_nonempty.image _)

lemma z_le_one {q : ℝ} (hq : 1 < q) (n : ℕ) : Z A l q n ≤ 1 :=
  (sum_pow_le (fun _ ha => (weight_pos A l ha).le) hq).trans_eq
    (by rw [weights_sum,one_rpow])

lemma H_nonneg {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 ≤ H A l q n :=
  div_nonneg (neg_nonneg.mpr (log_nonpos (z_pos A l q n).le (z_le_one A l hq n))) (by linarith)

end
end Astra.Renyi
