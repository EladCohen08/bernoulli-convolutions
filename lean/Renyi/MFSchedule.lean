import Renyi.MFFamilies

/-! # Choose increasingly accurate families on a slowly changing schedule -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet)

variable {α : Type} [Fintype α] {A : Alphabet α} {l a b : ℝ}

/-- The length of the next block is negligible compared with the length so far. -/
structure Scheme (A : Alphabet α) (l a b : ℝ) where
  len : ℕ → ℕ
  slack : ℕ → ℝ
  S : ℕ → Finset ℝ
  pos : ∀ i, 0 < len i
  family : ∀ i, Family A l (a+slack i) (b-slack i) (len i) (S i)
  slack_pos : ∀ i, 0 < slack i
  accurate : Tendsto slack atTop (𝓝 0)
  slow : ∀ᶠ i : ℕ in atTop, (len i:ℝ) ≤ slack i * i

theorem Families.scheme (h : Families A l a b) : Nonempty (Scheme A l a b) := by
  let e := fun j : ℕ => 1/((j:ℝ)+1)
  choose m hm F hF using fun j => h (e j) (by unfold e; positivity)
  let j := fun i => Nat.findGreatest (fun t => m t * (t+1) ≤ i) i
  have ht : Tendsto j atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (m k * (k+1))]
      with i hi hi' using Nat.le_findGreatest hi hi'
  refine ⟨⟨m ∘ j,e ∘ j,F ∘ j,fun i => hm _,fun i => hF _,fun i => ?_,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht,?_⟩⟩
  · simp only [Function.comp_def,e]; positivity
  filter_upwards [eventually_ge_atTop (m 0 * (0+1))] with i hi
  have he : m (j i) * (j i+1) ≤ i :=
    Nat.findGreatest_spec (P := fun t => m t * (t+1) ≤ i) (Nat.zero_le i) hi
  simp only [Function.comp_def,e,div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast he)

namespace Scheme
variable (C : Scheme A l a b)

/-- Number of original letters preceding block k. -/
def start (k : ℕ) := ∑ i ∈ range k, C.len i

def loss (k : ℕ) := ∑ i ∈ range k, C.slack i * (C.len i:ℝ)

lemma step (k : ℕ) : C.start (k+1) = C.start k + C.len k := sum_range_succ _ _

lemma grows : StrictMono C.start :=
  strictMono_nat_of_lt_succ fun i => by rw [C.step]; exact Nat.lt_add_of_pos_right (C.pos i)

lemma length_limit : Tendsto (fun n => (C.start n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp C.grows.tendsto_atTop

lemma nonempty (i : ℕ) : (C.S i).Nonempty := by
  have hc := (exp_pos _).trans_le (C.family i).count
  exact Finset.card_pos.mp (by exact_mod_cast hc)

end Scheme

end
end Astra.Multifractal
