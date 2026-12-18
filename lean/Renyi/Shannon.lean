import Renyi.Rate

/-! # Passing through order one

For the lower bound it suffices to have one block with small decoding cost.
For the upper bound one can take any block, with no arithmetic assumption.
-/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

@[simp] lemma z_one (n : ℕ) : Z A l 1 n = 1 := by
  simp only [Z,Real.rpow_one,weights_sum]

theorem H_to_Shannon (n : ℕ) :
    Tendsto (fun t => H A l (1+t) n) (𝓝[>] (0:ℝ)) (𝓝 (entropy A l n)) := by
  have hz : HasDerivAt (fun r => Z A l r n) (-entropy A l n) 1 := by
    rw [entropy_eq,← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum (A := fun a r => weight A l n a ^ r) ?_
    intro a ha
    have hd := HasDerivAt.const_rpow (weight_pos A l ha) (hasDerivAt_id' (1:ℝ))
    simpa only [Real.rpow_one,mul_one,one_mul,mul_neg,neg_neg,mul_comm] using hd
  have ht := (hz.log (z_pos A l 1 n).ne').neg.tendsto_slope_zero_right
  simp only [Pi.neg_apply,z_one,Real.log_one,neg_zero,sub_zero,div_one,neg_neg,smul_eq_mul] at ht
  simpa only [H,add_sub_cancel_left,div_eq_inv_mul] using ht

lemma exists_order (hl : 0 < l) {q b : ℝ} (hq : 1 < q)
    {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 < K)
    (hk : ListBound A l (val A m l) K)
    (hb : m * b + log K < entropy A l m) :
    ∃ r : ℝ, 1 < r ∧ r < q ∧ b < h A l r := by
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < q - 1 :=
    (eventually_lt_nhds (sub_pos.mpr hq)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hq',ht'⟩ := (h0.and (hu.and
    ((H_to_Shannon A l m).eventually (lt_mem_nhds hb)))).exists
  change _ < H A l (1+t) m at ht'
  have hr : 1 < 1+t := by linarith
  refine ⟨1+t,hr,by linarith,?_⟩
  exact lt_of_mul_lt_mul_left (by linarith only [ht',
    (rate_bounds A l hl hr hm hK hk).1] : m * b < m * h A l (1+t)) (by positivity)

/-- The cost of identifying a prefix among the compatible exact sums is sublinear. -/
def CheapLists : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (K : ℝ), 0 < m ∧ 0 < K ∧
    ListBound A l (val A m l) K ∧ log K < m * ε

def UniformLists (K : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ListBound A l (val A m l) K

theorem uniform_cheap {K : ℝ} (hK : 0 < K) (hk : UniformLists A l K) :
    CheapLists A l := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (log K / ε))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hm
  have hpos : 0 < m := by exact_mod_cast hm
  exact ⟨m,K,hpos,hK,hk m hpos,(div_lt_iff₀ hε).mp hm'⟩

theorem order_from_Shannon (hl : 0 < l) (hk : CheapLists A l)
    {q b : ℝ} (hq : 1 < q) (hb : b < rate A l) :
    ∃ r : ℝ, 1 < r ∧ r < q ∧ b < h A l r := by
  obtain ⟨m,K,hm,hK,hlist,hcost⟩ := hk (rate A l - b) (sub_pos.mpr hb)
  apply exists_order A l hl hq hm hK hlist
  linarith only [rate_le A l m, hcost]

end
end Astra.Renyi
#print axioms Astra.Renyi.order_from_Shannon
