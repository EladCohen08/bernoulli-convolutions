import Renyi.Shannon

/-! # Polynomial-size lists and block certificates -/
open Real Filter Topology
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

/-- C controls the constant and s is a real polynomial growth exponent. -/
def PolyLists (C s : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ListBound A l (val A m l) (C * (m:ℝ)^s)

lemma uniform_poly {K : ℝ} (hk : UniformLists A l K) : PolyLists A l K 0 := by
  simpa only [UniformLists,PolyLists,rpow_zero,mul_one] using hk

variable {l C s q : ℝ}

lemma cost_small (E s : ℝ) :
    Tendsto (fun n : ℕ => (E+s*log n)/(n:ℝ)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (hn.const_div_atTop E).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).const_mul s)
  simpa only [add_div,mul_div_assoc,Function.comp_def,id,mul_zero,add_zero] using ht

theorem poly_cheap (hC : 0 < C) (hk : PolyLists A l C s) : CheapLists A l := by
  intro ε hε
  obtain ⟨m,hm,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((cost_small (log C) s).eventually (gt_mem_nhds hε))).exists
  refine ⟨m,C * (m:ℝ)^s,hm,by positivity,hk m hm,?_⟩
  rw [log_mul hC.ne' (by positivity),log_rpow (by positivity),mul_comm (m:ℝ)]
  exact (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp hb

theorem poly_bounds (hl : 0 < l) (hq : 1 < q)
    (hC : 0 < C) (hk : PolyLists A l C s) {m : ℕ} (hm : 0 < m) :
    H A l q m - (log C + s * log m) ≤ m * h A l q ∧ m * h A l q ≤ H A l q m := by
  have h' := rate_bounds A l hl hq hm (by positivity) (hk m hm)
  rwa [log_mul hC.ne' (by positivity),log_rpow (by positivity)] at h'

theorem certificate (hl : 0 < l) (hq : 1 < q)
    (hC : 0 < C) (hk : PolyLists A l C s) (b : ℝ) :
    b < h A l q ↔ ∃ m : ℕ, 0 < m ∧ m * b + (log C + s * log m) < H A l q m := by
  constructor
  · intro hb
    obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((cost_small (log C) s).eventually (gt_mem_nhds (sub_pos.mpr hb)))).exists
    have hc := (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp hm'
    exact ⟨m,hm,by linarith only [hc,rate_le_block A l hq m]⟩
  · rintro ⟨m,hm,hb⟩
    apply lt_of_mul_lt_mul_left (a := (m:ℝ)) _ (by positivity)
    linarith only [hb,(poly_bounds A hl hq hC hk hm).1]

end
end Astra.Renyi
#print axioms Astra.Renyi.certificate
