import Renyi.FiWordPressure

/-! # Disjoint descendants at unequal depths -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

def node (A : Alphabet α) (l : ℝ) (w : ℕ × ℝ) : Prop :=
  0 < w.1 ∧ w.2 ∈ atoms A l w.1

def descendants (A : Alphabet α) (l : ℝ) (n : ℕ) (w : ℕ × ℝ) :=
  (atoms A l (n-w.1)).image (fun v => w.2 + l^w.1*v)

def apart (A : Alphabet α) (l : ℝ) (w z : ℕ × ℝ) : Prop :=
  ∀ n : ℕ, w.1 ≤ n → z.1 ≤ n → Disjoint (descendants A l n w) (descendants A l n z)

def front (A : Alphabet α) (l : ℝ) (S : Finset (ℕ × ℝ)) : Prop :=
  (∀ w ∈ S, node A l w) ∧ (S : Set (ℕ × ℝ)).Pairwise (apart A l)

lemma descendants_sub (hw : node A l w) (hn : w.1 ≤ n) :
    descendants A l n w ⊆ atoms A l n := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have ht := Renyi.total_mem A l w.1 (n-w.1) (w.2,v) (mem_product.mpr ⟨hw.2,hv⟩)
  rwa [Nat.add_sub_of_le hn] at ht

lemma descendants_card (A : Alphabet α) (hl : l ≠ 0) (n : ℕ) (w : ℕ × ℝ) :
    (descendants A l n w).card = (atoms A l (n-w.1)).card :=
  card_image_of_injective _ (fun _ _ he => mul_left_cancel₀ (pow_ne_zero _ hl) (add_left_cancel he))

def population (A : Alphabet α) (l : ℝ) (n : ℕ) : ℝ := (atoms A l n).card

lemma one_population (A : Alphabet α) (l : ℝ) (n : ℕ) : 1 ≤ population A l n := by
  have hp : 0 < (atoms A l n).card := card_pos.mpr ⟨_,read_mem A l n (fun _ => A.left)⟩
  unfold population
  exact_mod_cast hp

lemma front_pop (hl : l ≠ 0) (hS : front A l S) (hn : S.sup Prod.fst ≤ n) :
    ∑ w ∈ S, population A l (n-w.1) ≤ population A l n := by
  have hlen (w) (hw : w ∈ S) : w.1 ≤ n := (le_sup hw).trans hn
  have hd : (S : Set (ℕ × ℝ)).PairwiseDisjoint (descendants A l n) :=
    fun w hw z hz hne => hS.2 hw hz hne n (hlen w hw) (hlen z hz)
  have hsub : S.biUnion (descendants A l n) ⊆ atoms A l n := by
    intro x hx
    obtain ⟨w,hw,hx'⟩ := mem_biUnion.mp hx
    exact descendants_sub (hS.1 w hw) (hlen w hw) hx'
  have h := card_le_card hsub
  simp_rw [card_biUnion hd,descendants_card A hl] at h
  unfold population
  exact_mod_cast h

lemma population_limit (A : Alphabet α) (l : ℝ) :
    Tendsto (fun n : ℕ => log (population A l n)/n) atTop (𝓝 (Low.rates A l 0)) := by
  have h := freeBlock_limit A l 0 le_rfl
  rw [zero_energy] at h
  simpa [freeBlock,exact_en,Renyi.Z,population] using h

end
end Astra.Fibres
