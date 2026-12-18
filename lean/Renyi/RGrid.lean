import Renyi.RCutoff

/-! # Gibbs samples from a general finite set of frequencies -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section
variable {β A M : ℝ} {k : ℝ → ℝ} {n r : ℕ} {s : Finset ℤ}

def weights (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (s : Finset ℤ) :=
  ∑ j ∈ s, score β k n j
def bounded (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (M : ℝ) :=
  ∀ m < n, ∀ (z : ℝ) (s : Finset ℤ), (∀ j ∈ s, |(j:ℝ)-z| ≤ β^m) →
    weights β k m s ≤ M

def sample (h : 0 < weights β k n s) :=
  gridLaw s (score β k n) h (score_pos β k n)
def point (β : ℝ) (n : ℕ) (i : ↥s) := β⁻¹^n * i.val

lemma sample_sym (hmem : ∀ i ∈ s, -i ∈ s) (hk : Function.Even k) (h : 0 < weights β k n s) : Sym (sample h) (point (s := s) β n) := by
  intro f
  rw [show (sample h).E (fun i => f (-point (s := s) β n i)) =
      (∑ j ∈ s, score β k n j * f (-(β⁻¹^n * j))) / weights β k n s
      from grid_E (s := s) (w := score β k n) h (score_pos β k n) (fun i => f (-(β⁻¹^n * i)))]
  have he : (sample h).E (fun i => f (point (s := s) β n i)) =
      (∑ j ∈ s, score β k n j * f (β⁻¹^n * j)) / weights β k n s :=
    grid_E (s := s) (w := score β k n) h (score_pos β k n) (fun i => f (β⁻¹^n * i))
  rw [he]
  congr 1
  apply sum_bij' (fun i _ => -i) (fun i _ => -i) hmem hmem
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  intro i _
  rw [Int.cast_neg,score_even hk β n,mul_neg]

lemma sample_info (h : 0 < weights β k n s) :
    (sample h).H (fun i => i.val) =
      (sample h).E (fun i => charge β k n i) + log (weights β k n s) := by
  rw [Law.H_injective _ Subtype.val_injective,← (sample h).const (log (weights β k n s)),← Law.add]
  refine Law.cong _ fun i => ?_
  change -log (score β k n i / weights β k n s) = _
  rw [log_div (score_pos _ _ _ _).ne' h.ne',score_log]
  ring

lemma point_scale (hb : 1 < β) (hr : r ≤ n) (i : ↥(s)) :
    steps β (point (s := s) β n) r i = β⁻¹^(n-r) * i := by
  have h0 : 0 < β := by linarith
  rw [steps,point,inv_pow,inv_pow,pow_sub₀ β h0.ne' hr,mul_inv_rev,inv_inv,mul_assoc]

lemma prefix_point (hb : 1 < β) (hr : r ≤ n) (t : Tidy β k A) (i : ↥(s)) :
    ∑ j ∈ range (r+1), k (β^j * point (s := s) β n i) ≤ charge β k n i - charge β k (n-r) i + A := by
  have he : charge β k n i = charge β k (n-r) i +
      charge β k r (steps β (point (s := s) β n) r i) := by
    rw [point_scale hb hr,← charge_split,Nat.sub_add_cancel hr]
  rw [he,add_sub_cancel_left,steps,charge_steps (by linarith : 0 < β),sum_range_succ']
  exact add_le_add le_rfl (t.cap _)

lemma point_fibre (hb : 1 < β) (hl : bounded β k n M) (hr' : 0 < r) (hr : r ≤ n) (i : ↥(s)) :
    ∑ j ∈ branch (fun x => ⌊steps β (point (s := s) β n) r x⌋) (fun x => x.val) i,
      score β k (n-r) j ≤ M := by
  have h0 : 0 < β := by linarith
  let R := β^(n-r)
  let z := (⌊steps β (point (s := s) β n) r i⌋:ℝ)
  have hR : 0 < R := by unfold R; positivity
  apply hl (n-r) (by omega) (z * R)
  intro j hj
  obtain ⟨x,hx,rfl⟩ := in_branch.mp hj
  have h1 := Int.floor_le (steps β (point (s := s) β n) r x)
  have h2 := Int.lt_floor_add_one (steps β (point (s := s) β n) r x)
  change ⌊steps β (point (s := s) β n) r x⌋ = ⌊steps β (point (s := s) β n) r i⌋ at hx
  rw [hx,point_scale hb hr x,inv_pow,inv_mul_eq_div] at h1 h2
  have hh : 0 ≤ (x.val:ℝ)-z*R := sub_nonneg.mpr ((le_div_iff₀ hR).mp h1)
  rw [abs_of_nonneg hh]
  have ht : (x.val:ℝ) < (z+1)*R := (div_lt_iff₀ hR).mp h2
  change _ ≤ R
  linarith

lemma point_lower (hb : 1 < β) (t : Tidy β k A) (hl : bounded β k n M) (hm : 0 < M)
    (h : 0 < weights β k n s) (hr' : 0 < r) (hr : r ≤ n) :
    profile (sample h) k β (point (s := s) β n) r ≤ marginalH (sample h) β (point (s := s) β n) r +
      (A + log M - log (weights β k n s)) := by
  let P := sample h
  let c := fun x => ⌊steps β (point (s := s) β n) r x⌋
  have hp : P.Full := grid_full _ _
  have h1 := P.conditional_cross hp c (fun x => x.val) (fun i : ℤ => score β k (n-r) i)
    (fun _ => exp_pos _) hm (point_fibre hb hl hr' hr)
  rw [P.CI_refined hp (fun _ _ e => congrArg c (Subtype.ext e)),sample_info h] at h1
  simp only [score_log,neg_neg] at h1
  have h2 := P.mono (prefix_point hb hr t)
  rw [P.add,P.sub,P.const] at h2
  rw [profile_eq]
  change P.E _ ≤ P.H c + _
  change P.E _ + _ - P.H c ≤ P.E _ + _ at h1
  linarith only [h1,h2]

end
end Astra.Translate
