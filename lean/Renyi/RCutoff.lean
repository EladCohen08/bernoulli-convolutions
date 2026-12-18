import Renyi.RHalve

/-! # Frequency profiles at the square-root scale -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section
open Filter
variable {β A g δ : ℝ} {k : ℝ → ℝ}

def Cutoff (β : ℝ) (k : ℝ → ℝ) (A : ℝ) :=
  ∀ B : ℝ, 0 < B → ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full → ∀ X : Ω → ℝ,
    Sym P X → Pair X → Early β k A X N → NearOptimal P β k X N (B*log N) →
    profile P k β X (Nat.sqrt N) < U * log (Nat.sqrt N)

theorem cutoff (hb : 1 < β) (h : Tidy β k A) (hg : 0 < g) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hc : Improves β k g δ) :
    Cutoff β k A := by
  obtain ⟨C,hC,hh⟩ := double_time hb h hg hd hd' hc
  intro B hB
  let U := (8*(B+2)+1)/g
  refine ⟨U,by unfold U; positivity,?_⟩
  obtain ⟨L,hL⟩ := exists_nat_gt (exp (2*C+4*g*A))
  filter_upwards [eventually_ge_atTop (L^2),
    eventually_ge_atTop 4] with N hNL hN
  intro Ω _ P hp X hs hpair hx he
  let r := Nat.sqrt N
  have hr : 2 ≤ r := Nat.le_sqrt'.mpr hN
  have hr' : r^2 ≤ N := Nat.sqrt_le' N
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrL : L ≤ r := Nat.le_sqrt'.mpr hNL
  have hrlog : 2*C+4*g*A < log r :=
    (lt_log_iff_exp_lt hr0).mpr (hL.trans_le (by exact_mod_cast hrL))
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one h.apos
  have hcap (i : ℕ) : g * profile P k β X i ≤ ((i:ℝ)+1)*(g*A) :=
    (mul_le_mul_of_nonneg_left (profile_cap h P X i) hg.le).trans_eq (by ring)
  have hrec (i : ℕ) (hi : 0 < i) (hi' : 2*i ≤ N) :
      g * profile P k β X i ≤ g * profile P k β X (2*i) / 16 + (C + (B+2)*log N) := by
    linarith only [hh P hp X hs hpair N hx _ he i hi hi']
  have hup := backwards (add_nonneg hC (mul_nonneg (show 0 ≤ B+2 by positivity) (log_nonneg hN1)))
    (mul_pos hg hA).le hcap hrec (r := r) (by omega) (by nlinarith)
  have hu : g * profile P k β X r ≤ 2*(C+(B+2)*log N)+4*g*A := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < N)
    have ht : (r:ℝ)^2 ≤ N := by exact_mod_cast hr'
    linarith only [hup,mul_le_mul_of_nonneg_right ht (mul_pos hg hA).le]

  have hmul : g*U = 8*(B+2)+1 := mul_div_cancel₀ _ hg.ne'
  apply (mul_lt_mul_iff_right₀ hg).mp
  rw [← mul_assoc g U,hmul]
  have hlog : log N ≤ 4 * log r := log_sqrt hN
  change g * profile P k β X r < _ * log r
  linarith only [hu,hrlog,mul_le_mul_of_nonneg_left hlog (show 0 ≤ B+2 by positivity)]

theorem cutoff_of_vertical {C D q : ℝ} (hb : 1 < β) (hc : Controls k C) (hd : 0 < D)
    (hz : k 0 = 0) (hk : AddCost k D) (hw : RapidWindows β k)
    (hq : 0 < q) (hq1 : q < 1) (hu : Vertical β k q) (ht : Tidy β k A) :
    Cutoff β k A := by
  obtain ⟨g,δ,hg,hδ,hδ',h⟩ := improve hb hc hd hz hk hw hq hq1 hu
  exact cutoff hb ht hg hδ hδ' h

end
end Astra.Translate
#print axioms Astra.Translate.cutoff_of_vertical
