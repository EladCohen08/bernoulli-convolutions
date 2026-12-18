import Renyi.SqHalve

/-! # A logarithmic information deficit on every high-frequency shell -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

def Diverges (β : ℝ) (k : ℝ → ℝ) :=
  ∀ U : ℝ, 0 < U → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 1 ≤ β*|x| → |x| ≤ 1 →
    U * log n ≤ ∑ j ∈ range (n+1), k (β^j*x)

def Barrier (β : ℝ) (k : ℝ → ℝ) :=
  ∀ B : ℝ, 0 < B → ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full → ∀ X : Ω → ℝ,
    Sym P X → (∀ x, 1 ≤ β*|X x|) → (∀ x, |X x| ≤ 1) →
      ¬NearOptimal P β k X N (B * log N)

variable {β A g δ : ℝ} {k : ℝ → ℝ}

lemma log_sqrt {N : ℕ} (hN : 4 ≤ N) : log N ≤ 4 * log (Nat.sqrt N) := by
  have h : 2 ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN
  have h1 : N ≤ Nat.sqrt N ^ 4 := by
    have hh : Nat.sqrt N + 1 ≤ Nat.sqrt N ^ 2 := by nlinarith
    exact (Nat.lt_succ_sqrt' N).le.trans <| (Nat.pow_le_pow_left hh 2).trans_eq (by ring)
  have h2 := log_le_log (show 0 < (N:ℝ) by exact_mod_cast (by omega : 0 < N))
    (show (N:ℝ) ≤ (Nat.sqrt N : ℝ)^4 by exact_mod_cast h1)
  rw [log_pow] at h2
  push_cast at h2
  exact h2

theorem barrier (hb : 1 < β) (h : Tidy β k A) (hg : 0 < g) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hc : Discount β k g δ) (hf : Diverges β k) :
    Barrier β k := by
  obtain ⟨C,hC,hh⟩ := halve hb h hg hd hd' hc
  intro B hB
  let U := (8*B+1)/g
  obtain ⟨n0,h0⟩ := eventually_atTop.mp (hf U (by unfold U; positivity))
  obtain ⟨L,hL⟩ := exists_nat_gt (exp (2*C+4*g*A))
  filter_upwards [eventually_ge_atTop (n0^2), eventually_ge_atTop (L^2),
    eventually_ge_atTop 4] with N hn hNL hN
  intro Ω _ P hp X hs h1 hx he
  let r := Nat.sqrt N
  have hr : 2 ≤ r := Nat.le_sqrt'.mpr hN
  have hr' : r^2 ≤ N := Nat.sqrt_le' N
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrL : L ≤ r := Nat.le_sqrt'.mpr hNL
  have hrn : n0 ≤ r := Nat.le_sqrt'.mpr hn
  have hrlog : 2*C+4*g*A < log r :=
    (lt_log_iff_exp_lt hr0).mpr (hL.trans_le (by exact_mod_cast hrL))
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one h.apos
  have hcap (i : ℕ) : g * profile P k β X i ≤ ((i:ℝ)+1)*(g*A) :=
    (mul_le_mul_of_nonneg_left (profile_cap h P X i) hg.le).trans_eq (by ring)
  have hrec (i : ℕ) (hi : 0 < i) (hi' : 2*i ≤ N) :
      g * profile P k β X i ≤ g * profile P k β X (2*i) / 16 + (C + B*log N) := by
    linarith only [hh P hp X hs hx N _ he i hi hi']
  have hup := backwards (add_nonneg hC (mul_nonneg hB.le (log_nonneg hN1)))
    (mul_pos hg hA).le hcap hrec (r := r) (by omega) (by nlinarith)
  have hu : g * profile P k β X r ≤ 2*(C+B*log N)+4*g*A := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < N)
    have ht : (r:ℝ)^2 ≤ N := by exact_mod_cast hr'
    linarith only [hup,mul_le_mul_of_nonneg_right ht (mul_pos hg hA).le]
  have hlo : U * log r ≤ profile P k β X r := by
    rw [profile_eq]
    apply le_trans (P.const _).ge
    exact P.mono fun x => h0 _ hrn _ (h1 x) (hx x)
  have hmul : g*U = 8*B+1 := mul_div_cancel₀ _ hg.ne'
  have hl : (8*B+1)*log r ≤ g * profile P k β X r := by
    rw [← hmul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo hg.le
  have hlog : log N ≤ 4 * log r := log_sqrt hN
  linarith only [hl,hu,hrlog,mul_le_mul_of_nonneg_left hlog hB.le]

theorem barrier_of_upper {C D q : ℝ} (hb : 1 < β) (hc : Controls k C) (hd : 0 < D)
    (hz : k 0 = 0) (hk : AddCost k D) (hw : RapidWindows β k)
    (hq : 0 < q) (hq1 : q < 1) (hu : Upper β k q)
    (ht : Tidy β k A) (hf : Diverges β k) : Barrier β k := by
  obtain ⟨g,δ,hg,hδ,hδ',h⟩ := amplify hb hc hd hz hk hw hq hq1 hu
  exact barrier hb ht hg hδ hδ' h hf

end
end Astra.Square
#print axioms Astra.Square.barrier_of_upper
