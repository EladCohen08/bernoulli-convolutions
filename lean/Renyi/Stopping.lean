import Renyi.LocalTail

/-! # Stopping at the first large ball average -/
open MeasureTheory Real Metric Filter Topology
open scoped ENNReal Classical
namespace Astra.Renyi
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l t : ℝ}

lemma first_good (hl : 0 < l) (hu : l < 1) (ha : μ ≪ volume) {k : ℕ}
    (hk : l^k < 1/6) :
    ∀ᵐ x ∂μ, 2*t < density μ x → ∃ n : ℕ,
      4*t*radius l (k*n) < μ.real (closedBall x (radius l (k*n))) := by
  have htend : Tendsto (fun n : ℕ => radius l (k*n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => radius_pos hl hu _⟩
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_pos hl k).le
      (by linarith : l^k < 1)
    simpa only [radius,pow_mul,zero_mul] using h.mul_const (1/(1-l))
  apply ha.ae_le
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,μ.rnDeriv_lt_top volume] with x hx hx'
  intro he
  have h := (ENNReal.tendsto_toReal hx'.ne).comp (hx.comp htend)
  obtain ⟨n,hn⟩ := (h.eventually (lt_mem_nhds he)).exists
  have hr := radius_pos hl hu (k*n)
  change 2*t < (μ (closedBall x (radius l (k*n))) / volume (closedBall x (radius l (k*n)))).toReal at hn
  rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity),
    lt_div_iff₀ (by positivity)] at hn
  exact ⟨n,by rw [measureReal_def]; linarith⟩

def Good (μ : Measure ℝ) (t D : ℝ) (x r : ℝ) : Prop :=
  4*t*r < μ.real (closedBall x r) ∧ μ.real (closedBall x (6*r)) ≤ D*t*r

theorem stopping (hl : 0 < l) (hu : l < 1) (ha : μ ≪ volume) {k : ℕ}
    (hk : l^k < 1/6) (ht : 1 ≤ t) :
    ∀ᵐ x ∂μ, 2*t < density μ x → ∃ m : ℕ, Good μ t (4/l^k) x (radius l m) := by
  filter_upwards [first_good (t := t) hl hu ha hk] with x hx
  intro hh
  let P (n : ℕ) := 4*t*radius l (k*n) < μ.real (closedBall x (radius l (k*n)))
  have h : ∃ n, P n := hx hh
  let n := Nat.find h
  have hn : P n := Nat.find_spec h
  have hn0 : n ≠ 0 := by
    intro he
    rw [he] at hn
    have hb : (1:ℝ) ≤ 1/(1-l) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hm : 1 ≤ t * (1/(1-l)) := one_le_mul_of_one_le_of_one_le ht hb
    have he' := hn.trans_le measureReal_le_one
    simp only [Nat.mul_zero,radius,pow_zero,one_mul] at he'
    linarith
  have hp : ¬ P (n-1) := Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos)
  have hid : radius l (k*n) = l^k * radius l (k*(n-1)) := by
    have hmul : k*n = k + k*(n-1) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le (Nat.pos_of_ne_zero hn0)]
      rw [mul_add]
      exact congrArg (· + k*(n-1)) (Nat.mul_one k)
    rw [radius,hmul,pow_add,radius,mul_assoc]
  have ht' : 6 * radius l (k*n) ≤ radius l (k*(n-1)) := by
    rw [hid,← mul_assoc]
    exact mul_le_of_le_one_left (radius_pos hl hu _).le (by linarith)
  refine ⟨k*n,hn,(measureReal_mono (closedBall_subset_closedBall ht')).trans ?_⟩
  refine (le_of_not_gt hp).trans_eq ?_
  rw [hid]
  have := pow_pos hl k
  field_simp

end
end Astra.Renyi
#print axioms Astra.Renyi.stopping
