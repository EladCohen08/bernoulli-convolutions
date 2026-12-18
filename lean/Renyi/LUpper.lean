import Renyi.LShannon
import Renyi.LExact

/-! # An upper bound at every intermediate order -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {q β t : ℝ}

def line (β q t : ℝ) := (1-t)*log β + t*exactPressure A β⁻¹ (q/t)

def pressure (β q : ℝ) := ⨅ t : Set.Icc q 1, line A β q t

def blockValue (β q : ℝ) (m : ℕ) :=
  optimum (wordLaw A m) (val A m β⁻¹) q (m * log β)

lemma order_le_one (hq : 0 ≤ q) (h : t ∈ Set.Icc q 1) : q/t ≤ 1 := by
  rcases (hq.trans h.1).eq_or_lt with e|e
  · simp [← e]
  exact (div_le_one e).mpr h.1

lemma line_nonneg (hb : 1 < β) (hq : 0 ≤ q) (ht : t ∈ Set.Icc q 1) :
    0 ≤ line A β q t := by
  have he := order_le_one hq ht
  have hh : 0 ≤ exactPressure A β⁻¹ (q/t) :=
    ge_of_tendsto (exact_limit A β⁻¹ he) (Eventually.of_forall fun n =>
      div_nonneg (exact_nonneg A _ he n) (by positivity))
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (log_pos hb).le)
    (mul_nonneg (hq.trans ht.1) hh)

lemma pressure_le_line (hb : 1 < β) (hq : 0 ≤ q) (ht : t ∈ Set.Icc q 1) :
    pressure A β q ≤ line A β q t := by
  refine ciInf_le (f := fun t : Set.Icc q 1 => line A β q t) ⟨0,?_⟩ ⟨t,ht⟩
  rintro _ ⟨s,rfl⟩
  exact line_nonneg A hb hq s.property

lemma pressure_le_block (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1)
    {m : ℕ} (hm : 0 < m) : (m:ℝ)*pressure A β q ≤ blockValue A β q m := by
  have : Nonempty (Set.Icc q 1) := ⟨⟨1,hu,le_rfl⟩⟩
  refine le_ciInf fun t => ?_
  have ht := t.property
  have hh := mul_le_mul_of_nonneg_left (pressure_le_line A hb hq ht)
    (show (0:ℝ) ≤ m by positivity)
  have he := (le_div_iff₀ (show (0:ℝ) < m by positivity)).mp
    (exact_le A β⁻¹ (order_le_one hq ht) hm)
  have hs := mul_le_mul_of_nonneg_left he (hq.trans ht.1)
  unfold line at hh
  rw [dual,exact_en]
  linarith only [hh,hs]

lemma finite_upper (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) (ht : t ∈ Set.Icc q 1)
    (n : ℕ) :
    log (coarse A β q n) ≤ (1-t)*(n*log β+log 3)+t*log (Renyi.Z A β⁻¹ (q/t) n) := by
  let P := wordLaw A n
  let c := bin A β n
  let R := tilt (Free.full_word A n) c q
  have hr : R.Full := tilt_full _ _ _
  let T := n*log β+log 3
  have h1 : R.H c ≤ min T (R.H (val A n β⁻¹)) := le_min (entropy_cap A hb hr)
    (R.H_mono hr (fun _ _ h => by simp only [c,Orders.bin,tip,Orders.block,h]))
  have hh := score_le_dual (Free.full_word A n) hr (val A n β⁻¹) T hq ht
  change log (en P c q) ≤ _
  rw [← tilt_eq (Free.full_word A n)]
  rw [score,dual,exact_en] at hh
  exact (sub_le_sub (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu)) le_rfl).trans hh

lemma upper (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) {b : ℝ} (h : pressure A β q < b) :
    ∀ᶠ n : ℕ in atTop, log (coarse A β q n)/n < b := by
  have : Nonempty (Set.Icc q 1) := ⟨⟨1,hu,le_rfl⟩⟩
  obtain ⟨t,ht⟩ := not_forall.mp (show ¬ ∀ t : Set.Icc q 1, b ≤ line A β q t from
    fun H => h.not_ge (le_ciInf H))
  have hg := exact_limit A β⁻¹ (order_le_one hq t.property)
  have hf := (((tendsto_const_nhds (x := log β) (f := atTop)).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log 3))).const_mul (1-(t:ℝ))).add
    (hg.const_mul (t:ℝ))
  rw [add_zero] at hf
  filter_upwards [hf.eventually (eventually_lt_nhds (lt_of_not_ge ht)),
    eventually_gt_atTop 0] with n hn hn'
  apply lt_of_le_of_lt _ hn
  have hh := div_le_div_of_nonneg_right (finite_upper A hb hq hu t.property n)
    (by positivity : 0 ≤ (n:ℝ))
  rw [add_div,mul_div_assoc,mul_div_assoc (t:ℝ),add_div,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at hh
  exact hh

end
end Astra.Low
