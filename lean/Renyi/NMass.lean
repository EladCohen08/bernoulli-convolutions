import Renyi.MJoint
import Renyi.OEnergy

/-! # Power sums of finite observations on a probability space -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Table
noncomputable section
variable {Ω X Y : Type} [MeasurableSpace Ω]
    (A : Table Ω X) (B : Table Ω Y) (P : Measure Ω) [IsProbabilityMeasure P] {q : ℝ}

def energy (q : ℝ) := ∑ z ∈ A.pool, A.mass P z ^ q

lemma epos (q : ℝ) : 0 < A.energy P q := by
  obtain ⟨x,hx⟩ := (A.positive P).exists
  exact sum_pos' (fun _ _ => Real.rpow_nonneg measureReal_nonneg _)
    ⟨A.read x,A.mem x,rpow_pos_of_pos hx _⟩

lemma ele (hq : 1 < q) : A.energy P q ≤ 1 := by
  refine (Renyi.sum_pow_le (fun _ _ => measureReal_nonneg) hq).trans_eq ?_
  change (∑ i ∈ A.pool, A.mass P i)^q = 1
  rw [A.total P,one_rpow]

lemma energy_eq (hq : 1 < q) :
    A.energy P q = ∫ x, A.mass P (A.read x) ^ (q-1) ∂P := by
  rw [A.expected P (fun z => A.mass P z ^ (q-1))]
  exact sum_congr rfl fun _ _ => Orders.power_step measureReal_nonneg hq

lemma refine_energy (h : ∀ x y, A.read x = A.read y → B.read x = B.read y) (hq : 1 < q) :
    A.energy P q ≤ B.energy P q := by
  rw [A.energy_eq P hq,B.energy_eq P hq]
  refine integral_mono (A.integrable P (fun z => A.mass P z^(q-1)))
    (B.integrable P (fun z => B.mass P z^(q-1))) ?_
  intro x
  exact rpow_le_rpow measureReal_nonneg
    (measureReal_mono (fun y hy => h y x hy) (measure_ne_top _ _)) (sub_nonneg.mpr hq.le)

lemma cardinal (hq : 1 < q) :
    1 ≤ (A.pool.card:ℝ) ^ (q-1) * A.energy P q := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg A.pool hq.le
    (f := A.mass P) (fun _ _ => measureReal_nonneg)
  rwa [A.total P,one_rpow] at h

lemma fiber_sum {f : X → Y} (h : ∀ x, B.read x = f (A.read x)) (z : Y) :
    B.mass P z = ∑ a ∈ A.pool with f a = z, A.mass P a := by
  let g (a) := if f a = z then (1:ℝ) else 0
  have he : (fun x => g (A.read x)) = {x | B.read x = z}.indicator (1 : Ω → ℝ) := by
    ext x
    simp [g,Set.indicator,h]
  have ht := A.expected P g
  rw [he,integral_indicator_one (B.event _)] at ht
  rw [sum_filter]
  simpa only [mass,g,mul_ite,mul_one,mul_zero] using ht

lemma few_energy {f : X → Y} {K : ℝ} (h : ∀ x, B.read x = f (A.read x))
    (hk : 0 ≤ K) (hh : ∀ z ∈ B.pool, ∃ L : Finset X, L.card ≤ K ∧
      ∀ x, B.read x = z → A.read x ∈ L) (hq : 1 < q) :
    B.energy P q ≤ K ^ (q-1) * A.energy P q := by
  let g (z : Y) := A.pool.filter (fun a => f a = z)
  have ht (z : Y) (hz : z ∈ B.pool) :
      B.mass P z ^ q ≤ K^(q-1) * ∑ a ∈ g z, A.mass P a ^ q := by
    obtain ⟨L,hL,he⟩ := hh z hz
    have hm : B.mass P z = ∑ a ∈ (g z ∩ L), A.mass P a := by
      rw [A.fiber_sum B P h]
      symm
      apply sum_subset inter_subset_left
      intro a ha hn
      have hh' : {x | A.read x = a} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        change A.read x = a at hx
        apply hn
        refine mem_inter.mpr ⟨ha,?_⟩
        have hb : B.read x = z := by rw [h,hx]; exact (mem_filter.mp ha).2
        exact hx ▸ he x hb
      rw [mass,hh',measureReal_empty]
    rw [hm]
    refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hq.le
      (fun _ _ => measureReal_nonneg)).trans ?_
    refine mul_le_mul (rpow_le_rpow (by positivity)
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hL) (sub_nonneg.mpr hq.le))
      (sum_le_sum_of_subset_of_nonneg inter_subset_left
        (fun _ _ _ => rpow_nonneg measureReal_nonneg _))
      (sum_nonneg fun _ _ => rpow_nonneg measureReal_nonneg _) (by positivity)
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold g
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_ite_eq]
  split <;> first | exact le_rfl | exact rpow_nonneg measureReal_nonneg _

end
end Astra.Stationary.Table
