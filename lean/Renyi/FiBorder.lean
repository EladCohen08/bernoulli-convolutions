import Renyi.FiBounded

/-! # The zero-growth boundary and the exact weak separation dichotomy -/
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

variable [MeasurableSpace α] [MeasurableSingletonClass α]
open Renyi (radius radius_pos)

lemma count_floor (hl : l ≠ 0) (hu : |l| < 1) (hv : 0 < volume (law A l).support) :
    log |l|⁻¹ ≤ Low.rates A l 0 := by
  by_contra! h
  have : NeZero (volume.restrict (law A l).support) :=
    ⟨fun hz => hv.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) hz)⟩
  have he := upper A hl hu le_rfl (show freeEnergy A l 0 - log |l|⁻¹ < 0 by
    rw [zero_energy]; exact sub_neg.mpr h)
  obtain ⟨x,hx,hx'⟩ := ((ae_restrict_mem Measure.isClosed_support.measurableSet).and
    (ae_restrict_of_ae (s := (law A l).support) he)).exists
  obtain ⟨n,hn⟩ := hx'.exists
  have hp := Z_pos hl hu hx 0 n
  rw [Z_zero,Nat.cast_pos] at hp
  rw [Z_zero,zero_mul,exp_zero] at hn
  exact hn.not_ge (by exact_mod_cast hp)

def bounded (A : Alphabet α) (l : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x n, ((prefixes A l n x).card : ℝ) ≤ C

lemma bounded_zero (hn : l ≠ 0) (hu : |l| < 1) (h : bounded A l)
    {x : ℝ} (hx : x ∈ (law A l).support) :
    Tendsto (fun n : ℕ => log ((prefixes A l n x).card : ℝ)/n) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h
  have ht : Tendsto (fun n : ℕ => log C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (count_nonnegative A hn hu hx) (fun n => ?_)
  have hp := Z_pos hn hu hx 0 n
  rw [Z_zero] at hp
  exact div_le_div_of_nonneg_right (log_le_log hp (hC x n)) (by positivity)

variable (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hv : 0 < volume (law A l).support)
include hl hb ha hp hs hv

/-- With support of positive length, only two behaviours occur.
At equality even the worst fibre has uniformly bounded distinct counts. -/
theorem boundary :
    (Low.rates A l 0 = log β ↔ ∃ ρ, 0 < ρ ∧ Spacing.Gap A β ρ) ∧
    (Low.rates A l 0 = log β ↔ bounded A l) := by
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hg : Low.rates A l 0 = log β → ∃ ρ, 0 < ρ ∧ Spacing.Gap A β ρ := by
    intro he
    by_contra! h
    exact (surplus_of_no_gap hl hb ha hp hs hv h).ne he.symm
  have hg' : (∃ ρ, 0 < ρ ∧ Spacing.Gap A β ρ) → bounded A l := by
    rintro ⟨_,hr,h⟩
    exact bounded_prefixes hl hb hr h
  have hh : bounded A l → Low.rates A l 0 = log β := by
    intro h
    have hb' := count_floor hn hu hv
    rw [hl,inv_inv] at hb'
    rcases hb'.eq_or_lt with he|he
    · exact he.symm
    have : NeZero (volume.restrict (law A l).support) :=
      ⟨fun hz => hv.ne' (by simpa using congrArg (fun μ : Measure ℝ => μ Set.univ) hz)⟩
    obtain ⟨x,hx,hx'⟩ := ((ae_restrict_mem Measure.isClosed_support.measurableSet).and
      (count_limit A hl hb ha hp hs he)).exists
    exact sub_eq_zero.mp (tendsto_nhds_unique hx' (bounded_zero hn hu h hx))
  exact ⟨⟨hg,hh ∘ hg'⟩,⟨hg' ∘ hg,hh⟩⟩

theorem count_full :
    ∀ᵐ x ∂volume.restrict (law A l).support,
      Tendsto (fun n : ℕ => log ((prefixes A l n x).card : ℝ)/n) atTop
        (𝓝 (Low.rates A l 0 - log β)) := by
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hf := count_floor hn hu hv
  rw [hl,inv_inv] at hf
  rcases hf.eq_or_lt with he|he
  · have h := (boundary hl hb ha hp hs hv).2.mp he.symm
    rw [← he,sub_self]
    filter_upwards [ae_restrict_mem Measure.isClosed_support.measurableSet] with x hx
    exact bounded_zero hn hu h hx
  exact count_limit A hl hb ha hp hs he

#print axioms boundary
#print axioms count_full

end
end Astra.Fibres
