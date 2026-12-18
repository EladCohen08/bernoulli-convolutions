import Renyi.FiVolume

/-! # Uniformly bounded multiplicity under weak separation -/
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

open Spacing (Gap)

lemma bounded_prefixes (hl : |l| = β⁻¹) (hb : 1 < β) {ρ : ℝ} (hr : 0 < ρ) (hg : Gap A β ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x n, ((prefixes A l n x).card : ℝ) ≤ C := by
  have hp := zero_lt_one.trans hb
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  let B := 1/(1-|l|)
  have hB : 0 < B := one_div_pos.mpr (sub_pos.mpr hu)
  refine ⟨2*(B/ρ+1)+1,by positivity,fun x n => ?_⟩
  let f (t : ℝ) := ⌊β^n*t/ρ⌋
  have he (s t : ℝ) (h' : f s = f t) : β^n*|s-t| < ρ := by
    have hs := Int.lt_floor_add_one (β^n*s/ρ)
    have ht := Int.lt_floor_add_one (β^n*t/ρ)
    unfold f at h'
    rw [h'] at hs
    have hl' := Int.floor_le (β^n*s/ρ)
    rw [h'] at hl'
    rw [← abs_of_pos (pow_pos hp n),← abs_mul,abs_lt]
    constructor <;> linarith [(le_div_iff₀ hr).mp hl',
      (le_div_iff₀ hr).mp (Int.floor_le (β^n*t/ρ)),
      (div_lt_iff₀ hr).mp hs,(div_lt_iff₀ hr).mp ht]
  have hi : Set.InjOn f (prefixes A l n x) := by
    intro s hs t ht e
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_prefixes.mp hs).1
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_prefixes.mp ht).1
    obtain ⟨a,b,hab⟩ := abs_gap A l n u v
    rw [hl] at hab
    exact sub_eq_zero.mp (hab.symm.trans (sub_eq_zero.mpr
      (hg n a b (by rw [hab]; exact he _ _ e))))
  rw [← card_image_of_injOn hi]
  apply neighbors (z := β^n*x/ρ) (by positivity)
  intro i hi'
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi'
  have h : |t-x| ≤ |l|^n*B := by
    rw [abs_sub_comm,← Real.dist_eq]
    exact mem_closedBall.mp (piece_bound A hn hu (n,t) (mem_prefixes.mp ht).2)
  have hd : |β^n*t/ρ-β^n*x/ρ| ≤ B/ρ := by
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hr,abs_of_pos (pow_pos hp n)]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [hl,inv_pow,← div_eq_inv_mul] at h
    exact (le_div_iff₀' (by positivity)).mp h
  unfold f
  rw [abs_le] at hd ⊢
  constructor <;> linarith [Int.floor_le (β^n*t/ρ),Int.lt_floor_add_one (β^n*t/ρ)]

lemma count_nonnegative (A : Alphabet α) (hn : l ≠ 0) (hu : |l| < 1)
    {x : ℝ} (hx : x ∈ (law A l).support) (n : ℕ) :
    0 ≤ log ((prefixes A l n x).card : ℝ) / n := by
  have hp := Z_pos hn hu hx 0 n
  rw [Z_zero,Nat.cast_pos] at hp
  exact div_nonneg (log_nonneg (by exact_mod_cast hp)) (by positivity)

end
end Astra.Fibres
