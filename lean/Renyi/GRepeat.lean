import Renyi.GContract

/-! # A power of two suffices for strict packing -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω : Type} [Fintype Ω] {K : ℕ}

theorem repeated {B : ℝ} (hB : 0 < B) (hK : B < K) (P : Law Ω) (hp : P.Full)
    (d : Ω → ℝ) (h0 : ∃ u, d u = 0) (h1 : ∃ v, d v = 1) :
    ∃ (δ : ℝ) (r : ℕ), 0 < δ ∧
      Pack (P.iid (Fin (2^r))) (column d (2^r)) K (exp (-(log B+2*δ))) := by
  have hk := hB.trans hK
  have hk' : 0 < K := by exact_mod_cast hk
  let δ := (log K-log B)/4
  have hd := (log_lt_log hB hK)
  have hd' : 0 < δ := by unfold δ; linarith
  have hz : (K:ℝ)⁻¹ < exp (-(log B+2*δ)) := by
    rw [← exp_log hk,← exp_neg, exp_lt_exp]
    unfold δ
    linarith
  obtain ⟨a,ha,hak,hm⟩ := minorant P hp d h0 h1 hk'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hak)
    (sub_lt_self 1 (show 0 < a*K by positivity))
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hz))).exists
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (K*n) (by norm_num : 1 < (2:ℕ))
  refine ⟨δ,r,hd',?_⟩
  have h := (pack_many hk' ha hm n).extend (2^r-K*n)
  rw [Nat.sub_add_cancel hr.le] at h
  intro f hf D hD hu
  refine (h f hf D hD hu).trans (mul_le_mul_of_nonneg_right ?_ hD)
  exact (lt_sub_iff_add_lt'.mp hn).le

end
end Astra.Resolution
