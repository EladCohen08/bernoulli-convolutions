import Renyi.MFSeparated

/-! # A packing theorem for arbitrary exact-overlap pressure profiles -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)
variable {α : Type} [Fintype α] (A : Alphabet α) {l a b ε : ℝ}

def Families (l a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ S : Finset ℝ, Family A l (a+ε) (b-ε) n S

theorem families_of_pressure (hl : 0 < l) (hu : l < 1) (hb : b ≤ log l⁻¹)
    (hh : ∀ t : ℝ, 0 < t → b ≤ freeEnergy A l t + t*a) :
    Families A l a b := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  intro ε he
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨K,s,hK,hk⟩ := Renyi.all_lists A hl hu
  obtain ⟨m,hm,hm',R,hr,hc,hH⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((Renyi.cost_small (log K) s).eventually (eventually_lt_nhds hδ)).and
      (block_approximation A l hh hδ))).exists
  have hm0 : 0 < (m:ℝ) := by positivity
  have hh' := (div_lt_iff₀ hm0).mp hm'
  rw [← log_rpow hm0,← log_mul hK.ne' (rpow_pos_of_pos hm0 _).ne'] at hh'
  obtain ⟨C⟩ := grouping A l hm
  have hrate := Low.rate_block C hr hl
    (mul_pos hK (rpow_pos_of_pos hm0 _)) (hk m hm)
  have h1 : R.E ((wordLaw A m).info (val A m l)) < (a+ε)*m :=
    hc.trans_lt (mul_lt_mul_of_pos_right (by linarith) hm0)
  have h2 : (b-ε)*m < min (log (l^m)⁻¹) (Many.rate (Low.reweight C hr) (l^m)) := by
    rw [← inv_pow,log_pow]
    refine lt_min ?_ ?_
    · rw [mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) hm0
    linarith only [hH,hrate,hh',mul_pos he hm0]
  obtain ⟨k,hk',h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (return_family C hl hu hm hr h1 h2)).exists
  exact ⟨m*k,Nat.mul_pos hm hk',h⟩

end
end Astra.Multifractal
