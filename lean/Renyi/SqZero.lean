import Renyi.SqGain

/-! # The fine collision bound forces zero exponential growth -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β d γ U K : ℝ} {k : ℝ → ℝ} {R : ℕ}

lemma eventually_slope {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b < a*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (b/a))]
    with n hn
  exact (div_lt_iff₀' ha).mp hn

lemma growth_forbids (h0 : 0 < β) (hg : Growth β k γ) (hd : 0 < d) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, N ≤ (R+1)*n →
      ¬mass β k (n+N) ≤ (4*windowC)*mass β k n*mass β k N*exp (-(d*n)) := by
  let δ := d / (2*(R+2))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*(R+2) = d/2 := by unfold δ; field_simp
  obtain ⟨C,hC⟩ := hg.1
  obtain ⟨D,hD⟩ := hg.2 δ hδ
  filter_upwards [eventually_slope (half_pos hd) (C+2*D+log (4*windowC))] with n hn N hN h
  have hw := windowC_pos
  have h1 := mass_pos h0 k n
  have h2 := mass_pos h0 k N
  have hh := log_le_log (mass_pos h0 k (n+N)) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) h2.ne',
    log_mul (by positivity) h1.ne',log_exp] at hh
  have h3 : (N:ℝ) ≤ (R+1:ℝ)*n := by exact_mod_cast hN
  have h4 := hC (n+N)
  rw [Nat.cast_add] at h4
  linarith only [h4,hh,hD n,hD N,hn,mul_le_mul_of_nonneg_left h3 hδ.le,
    congrArg (fun x : ℝ => x*n) he]

lemma block_length {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (R : ℕ) :
    ∃ i : ℕ, R*n ≤ l*i ∧ l*i ≤ (R+1)*n := by
  refine ⟨R*n/l+1,?_⟩
  have h1 := Nat.mod_add_div (R*n) l
  have h2 := Nat.mod_lt (R*n) hl
  rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul]
  omega

theorem subexp_of_fine (h : Regular β k U K) (hk : Function.Even k)
    (rep : Represents β k) (hf : Fine β k) : Subexp β k := by
  by_contra hs
  obtain ⟨γ,hγ,hg⟩ := positive_growth h.base h.wide h.gentle h.pos h.one h.zero hs
  obtain ⟨R,η,hη,hf⟩ := hf
  let ε := η / (4*(R+1))
  have hε : 0 < ε := by unfold ε; positivity
  have h1 : ε*(R+1) = η/4 := by unfold ε; field_simp
  obtain ⟨l,m,hl,hm,he,A,ha,hQ⟩ := flat_of_growth h hγ hg ε hε
  let d := η/(8*m)
  have hd : 0 < d := by unfold d; positivity
  have h2 : 2*m*d = η/4 := by unfold d; field_simp; ring
  have ht := (growth_forbids h.pos_base hg hd R).and
    ((eventually_ge_atTop l).and (eventually_slope (half_pos hη) (log (A*windowC*m))))
  obtain ⟨n,⟨Ω,inst,P,X,hx,hx',hX⟩,hbad,hn,hn'⟩ := (hf.and_eventually ht).exists
  obtain ⟨i,hi,hi'⟩ := block_length hl hn R
  obtain ⟨Γ,ins,Q,Y,hy⟩ := rep (l*i)
  apply hbad (l*i) hi'
  refine mass_gain h.base h.pos_base hk h.zero hx hy hx' hX hi hm he ha (hQ i) ?_
  have h3 : (↑(l*i):ℝ) ≤ (R+1:ℝ)*n := by exact_mod_cast hi'
  linarith only [hn',mul_le_mul_of_nonneg_left h3 hε.le,
    congrArg (fun x : ℝ => x*n) h1,congrArg (fun x : ℝ => x*n) h2]

end
end Astra.Square
#print axioms Astra.Square.subexp_of_fine
