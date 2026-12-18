import Renyi.LTransfer

/-! # Exact pressure of the observed cells at all orders from zero to one -/
open Real Filter Topology
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β q b K : ℝ} {m : ℕ}

lemma list_one (hk : Many.ListBound A β⁻¹ (val A m β⁻¹) K) : 1 ≤ K := by
  let u : Word α m := fun _ => A.left
  obtain ⟨S,hS,hs⟩ := hk m (val A m β⁻¹ u + β⁻¹^m * val A m β⁻¹ u)
  have h : 0 < S.card := Finset.card_pos.mpr ⟨_,hs u u rfl⟩
  exact le_trans (by exact_mod_cast h : (1:ℝ) ≤ S.card) hS

theorem lower (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) (h : b < pressure A β q) :
    ∀ᶠ n : ℕ in atTop, b < log (coarse A β q n)/n := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨C,s,hC,hk⟩ := Renyi.all_lists A (show 0 < β⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hb)
  obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Renyi.cost_small (log C) s).eventually
      (eventually_lt_nhds (sub_pos.mpr h)))).exists
  have hk' := hk m hm
  have hK := list_one A hk'
  have hh := (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp he
  rw [← log_rpow (by positivity : 0 < (m:ℝ)),
    ← log_mul hC.ne' (by positivity : (m:ℝ)^(s:ℝ) ≠ 0)] at hh
  have ht := mul_le_of_le_one_left (log_nonneg hK) (by linarith : 1-q ≤ 1)
  apply lower_block hb hm hq hu hK hk'
  linarith only [hh,ht,pressure_le_block A hb hq hu hm]

theorem exact_rate (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Tendsto (fun n : ℕ => log (coarse A β q n)/n) atTop (𝓝 (pressure A β q)) :=
  tendsto_order.mpr ⟨fun _ h => lower A hb hq hu h,fun _ h => upper A hb hq hu h⟩

theorem finite_estimate (hb : 1 < β) (hm : 0 < m) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hk : Many.ListBound A β⁻¹ (val A m β⁻¹) K) :
    blockValue A β q m - (1-q)*log K ≤ m*pressure A β q ∧
      m*pressure A β q ≤ blockValue A β q m := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  refine ⟨?_,pressure_le_block A hb hq hu hm⟩
  by_contra! h
  have h' := (lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mpr h
  obtain ⟨b,h1,h2⟩ := exists_between h'
  have ht := (lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mp h2
  obtain ⟨_,hl,hh⟩ := ((lower_block hb hm hq hu (list_one A hk) hk ht).and
    (upper A hb hq hu h1)).exists
  exact hl.not_ge hh.le

theorem pressure_nonneg (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) : 0 ≤ pressure A β q :=
  ge_of_tendsto (exact_rate A hb hq hu) (Eventually.of_forall fun n =>
    div_nonneg (log_nonneg (full_energy_ge_one (Free.full_word A n) _ hu)) (by positivity))

end
end Astra.Low
#print axioms Astra.Low.exact_rate
#print axioms Astra.Low.finite_estimate
