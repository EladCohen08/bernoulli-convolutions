import Renyi.LDual

/-! # Information dimension on the natural mesh -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β q : ℝ}

lemma entropy_cap (hb : 1 < β) {n : ℕ} {R : Law (Word α n)}
    (hr : R.Full) : R.H (bin A β n) ≤ (n:ℝ)*log β + log 3 := by
  have hp : 0 < β := by linarith
  let S := univ.image (bin A β n)
  have hr' : (S.card : ℝ) ≤ 3*β^n := by
    apply le_trans (neighbors (z := 0) (R := β^n) (by positivity) ?_)
    · linarith [one_le_pow₀ hb.le (n := n)]
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    have he := abs_le.mp (block_bound A hb n x)
    have ht := Int.floor_le (tip A β n x)
    have hl : 0 ≤ block A β n x :=
      mul_nonneg (amp_pos hb).le (sum_nonneg fun i _ =>
        mul_nonneg (pow_nonneg (by positivity) _) (A.lo _))
    have h0 : 0 ≤ bin A β n x := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hl)
    rw [sub_zero,abs_of_nonneg (by exact_mod_cast h0 : (0:ℝ) ≤ bin A β n x)]
    exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hS : 0 < S.card :=
    card_pos.mpr ⟨_,mem_image_of_mem (bin A β n) (mem_univ (fun _ => A.left))⟩
  refine (R.H_small hr _ S (fun _ => mem_image_of_mem _ (mem_univ _))).trans
    ((log_le_log (by positivity) hr').trans_eq ?_)
  rw [log_mul (by norm_num) (by positivity),log_pow,add_comm]

def meshH (β : ℝ) (n : ℕ) := (wordLaw A n).H (bin A β n)

lemma mesh_le (n : ℕ) : meshH A β n ≤ Many.entropy A β⁻¹ n :=
  (wordLaw A n).H_mono (Free.full_word A n)
    (c := bin A β n) (d := val A n β⁻¹)
    (fun _ _ h => by simp only [Orders.bin,Orders.tip,Orders.block,h])

lemma entropy_vs_en {Ω I : Type} [Fintype Ω] {P : Law Ω} (hp : P.Full)
    (c : Ω → I) (hq : 1 < q) : -log (en P c q) / (q-1) ≤ P.H c := by
  have hh := variational hp hp c (show 0 ≤ q by linarith)
  have hc : cost P P = 0 := by
    unfold cost
    have h (x) : log (P.w x / P.w x) = 0 := by rw [div_self (hp x).ne',log_one]
    simp only [h,Law.const]
  rw [hc] at hh
  rw [div_le_iff₀ (by linarith : 0 < q-1)]
  linarith

/-- At order one the ordinary entropy of the observed cells suffices. -/
theorem mesh_limit (hb : 1 < β) :
    Tendsto (fun n : ℕ => meshH A β n/n) atTop
      (𝓝 (min (log β) (Many.rate A β⁻¹))) := by
  have h0 : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  have ht : Tendsto (fun q => min (log β) (Renyi.h A β⁻¹ q)) (𝓝[>] 1)
      (𝓝 (min (log β) (Many.rate A β⁻¹))) :=
    tendsto_const_nhds.min (Renyi.right_limit A h0 hu)
  refine tendsto_order.mpr ⟨fun b h => ?_,fun b h => ?_⟩
  · have hst : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
    obtain ⟨s,hs,he⟩ := (hst.and
      (ht.eventually (eventually_gt_nhds h))).exists
    have hs' : 1 < s := hs
    have h1 := (Free.exact_rate A hb hs').div_const (s-1)
    rw [mul_div_cancel_left₀ _ (sub_pos.mpr hs').ne'] at h1
    filter_upwards [h1.eventually (eventually_gt_nhds he)] with n hn
    apply hn.trans_le
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right
      (entropy_vs_en (Free.full_word A n) (bin A β n) hs') (by positivity)
  have ht' := ((tendsto_const_nhds (x := log β) (f := atTop)).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log 3))).min
    (Many.entropy_limit A β⁻¹)
  rw [add_zero] at ht'
  filter_upwards [ht'.eventually (eventually_lt_nhds h),eventually_gt_atTop 0] with n hn hn'
  refine lt_of_le_of_lt (le_min ?_ (div_le_div_of_nonneg_right (mesh_le A n) (by positivity))) hn
  have hh := div_le_div_of_nonneg_right (entropy_cap A hb (Free.full_word A n))
    (by positivity : 0 ≤ (n:ℝ))
  rwa [add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at hh

end
end Astra.Low
#print axioms Astra.Low.mesh_limit
