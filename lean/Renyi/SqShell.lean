import Renyi.SqUpper
import Renyi.SqBarrier

/-! # The law of a sampled frequency on a geometric shell -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β M U A : ℝ} {k : ℝ → ℝ} {n r : ℕ}

def band (β : ℝ) (n : ℕ) := (frame (β^n)).filter fun i : ℤ => β^n < β*|(i:ℝ)|
def energy (β : ℝ) (k : ℝ → ℝ) (n : ℕ) := ∑ i ∈ band β n, score β k n i

def gridLaw (s : Finset ℤ) (w : ℝ → ℝ) (h : 0 < ∑ i ∈ s, w i) (hw : ∀ t, 0 < w t) :
    Law s where
  w i := w i / (∑ j ∈ s, w j)
  pos _ := (div_pos (hw _) h).le
  total := by
    rw [← sum_div,Finset.sum_coe_sort s (fun i => w i)]
    exact div_self h.ne'

lemma grid_full {s : Finset ℤ} {w : ℝ → ℝ} (h : 0 < ∑ i ∈ s, w i) (hw : ∀ t, 0 < w t) :
    (gridLaw s w h hw).Full := fun _ => div_pos (hw _) h

lemma grid_E {s : Finset ℤ} {w : ℝ → ℝ} (h : 0 < ∑ i ∈ s, w i) (hw : ∀ t, 0 < w t)
    (f : ℤ → ℝ) :
    (gridLaw s w h hw).E (fun x => f x) =
      (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) := by
  unfold Law.E gridLaw
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [Finset.sum_coe_sort s (fun i => w i * f i)]

def shellLaw (h : 0 < energy β k n) :=
  gridLaw (band β n) (score β k n) h (score_pos β k n)
def start (β : ℝ) (n : ℕ) (i : ↥(band β n)) := β⁻¹^n * i

lemma start_size (hb : 1 < β) (n : ℕ) (i : ↥(band β n)) :
    1 ≤ β * |start β n i| ∧ |start β n i| ≤ 1 := by
  have h0 : 0 < β := by linarith
  obtain ⟨hi,hi'⟩ := mem_filter.mp i.property
  rw [start,inv_pow,abs_mul,abs_of_pos (by positivity : 0 < (β^n)⁻¹),
    inv_mul_eq_div,← mul_div_assoc,one_le_div (by positivity),div_le_one (by positivity)]
  exact ⟨hi'.le,frame_mem.mp hi⟩

lemma score_even (hk : Function.Even k) (β : ℝ) (n : ℕ) : Function.Even (score β k n) := by
  intro t
  simp only [score,charge,mul_neg,hk _]

lemma shell_sym (hk : Function.Even k) (h : 0 < energy β k n) : Sym (shellLaw h) (start β n) := by
  intro f
  rw [show (shellLaw h).E (fun i => f (-start β n i)) =
      (∑ j ∈ band β n, score β k n j * f (-(β⁻¹^n * j))) / energy β k n
      from grid_E (s := band β n) (w := score β k n) h (score_pos β k n) (fun i => f (-(β⁻¹^n * i)))]
  have he : (shellLaw h).E (fun i => f (start β n i)) =
      (∑ j ∈ band β n, score β k n j * f (β⁻¹^n * j)) / energy β k n :=
    grid_E (s := band β n) (w := score β k n) h (score_pos β k n) (fun i => f (β⁻¹^n * i))
  rw [he]
  congr 1
  have hmem (i : ℤ) (hi : i ∈ band β n) : -i ∈ band β n := by
    simpa [band,frame_mem] using hi
  apply sum_bij' (fun i _ => -i) (fun i _ => -i) hmem hmem
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  intro i _
  rw [Int.cast_neg,score_even hk β n,mul_neg]

lemma shell_info (h : 0 < energy β k n) :
    (shellLaw h).H (fun i => i.val) =
      (shellLaw h).E (fun i => charge β k n i) + log (energy β k n) := by
  rw [Law.H_injective _ Subtype.val_injective,← (shellLaw h).const (log (energy β k n)),← Law.add]
  refine Law.cong _ fun i => ?_
  change -log (score β k n i / energy β k n) = _
  rw [log_div (score_pos _ _ _ _).ne' h.ne',score_log]
  ring

lemma start_scale (hb : 1 < β) (hr : r ≤ n) (i : ↥(band β n)) :
    steps β (start β n) r i = β⁻¹^(n-r) * i := by
  have h0 : 0 < β := by linarith
  rw [steps,start,inv_pow,inv_pow,pow_sub₀ β h0.ne' hr,mul_inv_rev,inv_inv,mul_assoc]

lemma prefix_charge (hb : 1 < β) (hr : r ≤ n) (t : Tidy β k A) (i : ↥(band β n)) :
    ∑ j ∈ range (r+1), k (β^j * start β n i) ≤ charge β k n i - charge β k (n-r) i + A := by
  have he : charge β k n i = charge β k (n-r) i +
      charge β k r (steps β (start β n) r i) := by
    rw [start_scale hb hr,← charge_split,Nat.sub_add_cancel hr]
  rw [he,add_sub_cancel_left,steps,charge_steps (by linarith : 0 < β),sum_range_succ']
  exact add_le_add le_rfl (t.cap _)

lemma shell_fibre (hb : 1 < β) (hl : Local β k U) (hr : r ≤ n)
    (hM : mass β k (n-r) ≤ M) (hU : 0 < U) (i : ↥(band β n)) :
    ∑ j ∈ branch (fun x => ⌊steps β (start β n) r x⌋) (fun x => x.val) i,
      score β k (n-r) j ≤ U * M := by
  have h0 : 0 < β := by linarith
  let R := β^(n-r)
  let z := (⌊steps β (start β n) r i⌋:ℝ)
  have hR : 0 < R := by unfold R; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hM hU.le)
  apply hl _ (z * R)
  intro j hj
  obtain ⟨x,hx,rfl⟩ := in_branch.mp hj
  have h1 := Int.floor_le (steps β (start β n) r x)
  have h2 := Int.lt_floor_add_one (steps β (start β n) r x)
  change ⌊steps β (start β n) r x⌋ = ⌊steps β (start β n) r i⌋ at hx
  rw [hx,start_scale hb hr x,inv_pow,inv_mul_eq_div] at h1 h2
  have hh : 0 ≤ (x.val:ℝ)-z*R := sub_nonneg.mpr ((le_div_iff₀ hR).mp h1)
  rw [abs_of_nonneg hh]
  have ht : (x.val:ℝ) < (z+1)*R := (div_lt_iff₀ hR).mp h2
  change _ ≤ R
  linarith

lemma shell_lower (hb : 1 < β) (t : Tidy β k A) (hl : Local β k U) (hU : 0 < U)
    (h : 0 < energy β k n) (hr : r ≤ n) (hM : mass β k (n-r) ≤ M) :
    profile (shellLaw h) k β (start β n) r ≤ marginalH (shellLaw h) β (start β n) r +
      (A + log (U*M) - log (energy β k n)) := by
  let P := shellLaw h
  let c := fun x => ⌊steps β (start β n) r x⌋
  have hp : P.Full := grid_full _ _
  have hm := (mass_pos (show 0 < β by linarith) k _).trans_le hM
  have h1 := P.conditional_cross hp c (fun x => x.val) (fun i : ℤ => score β k (n-r) i)
    (fun _ => exp_pos _) (mul_pos hU hm) (shell_fibre hb hl hr hM hU)
  rw [P.CI_refined hp (fun _ _ e => congrArg c (Subtype.ext e)),shell_info h] at h1
  simp only [score_log,neg_neg] at h1
  have h2 := P.mono (prefix_charge hb hr t)
  rw [P.add,P.sub,P.const] at h2
  rw [profile_eq]
  change P.E _ ≤ P.H c + _
  change P.E _ + _ - P.H c ≤ P.E _ + _ at h1
  linarith only [h1,h2]

end
end Astra.Square
