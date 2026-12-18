import Renyi.RUpper

/-! # Entropy gain from independent copies with unbounded starting position -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section
def Improves (β : ℝ) (k : ℝ → ℝ) (g δ : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ J : ℝ, 0 ≤ J ∧
    ∀ (n m : ℕ) {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full →
      ∀ X : Ω → ℝ, Sym P X →
      0 < m → m ≤ n+1 →
      (m = 1 ∨ ∀ j ≤ n, m * P.E (costs k β X j) ≤ δ) →
        marginalH P β X n ≤ (1-g) * profile P k β X n + η * n / m + J + 2*first P X

variable {β C D q g δ η : ℝ} {k : ℝ → ℝ}

private lemma discount_arithmetic {H W B Z n m q J F Y : ℝ} (hw : 0 ≤ W) (hm : 1 ≤ m)
    (hc : q * B + g ≤ 1 - g) (hj : 0 ≤ J) (hF : F ≤ Y)
    (h1 : m * H ≤ Z + m * (F + g * W))
    (h2 : Z ≤ q * (B * (m * W)) + η * n + J) :
    H ≤ (1-g)*W + η*n/m + (J+Y) := by
  have hm' : 0 < m := by linarith
  apply le_of_mul_le_mul_left _ hm'
  rw [mul_add,mul_add,mul_div_cancel₀ _ hm'.ne']
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hc (mul_nonneg hm'.le hw),
    mul_le_mul_of_nonneg_left hF hm'.le,mul_le_mul_of_nonneg_right hm hj]

theorem improve (hb : 1 < β) (hc : Controls k C) (hd : 0 < D)
    (hz : k 0 = 0) (hk : AddCost k D) (hw : RapidWindows β k)
    (hq : 0 < q) (hq1 : q < 1) (hu : Vertical β k q) :
    ∃ g δ : ℝ, 0 < g ∧ 0 < δ ∧ δ ≤ 1 ∧ Improves β k g δ := by
  let g := (1-q)/4
  have hg : 0 < g := by unfold g; linarith
  obtain ⟨w,d,F,hw0,hw1,hd',hadd⟩ := retain hb hc hw hg
  let δ := min 1 (min d (g/(2*D)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hdd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hdd' : δ ≤ g/(2*D) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hdd'
  have h2 : 2 * D * δ ≤ 1 := by unfold g at *; linarith
  have h3 : q*(1+2*D*δ)+g ≤ 1-g := by
    have ht := mul_le_mul_of_nonneg_right hq1.le (show 0 ≤ 2*D*δ by positivity)
    unfold g at *
    linarith
  refine ⟨g,δ,hg,hδ,min_le_left _ _,?_⟩
  intro η hη
  obtain ⟨J,hJ⟩ := hu w hw0 hw1 η hη
  obtain ⟨K,hK⟩ := hu 1 zero_lt_one le_rfl η hη

  let Z := |J| + (|F| + |K| + 1)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hb0 : 0 < β := by linarith
  refine ⟨Z,hZ,?_⟩
  intro n m Ω _ P hp X hs hm _ hcost
  have hf := first_nonneg hp X
  rcases hcost with rfl|hcost
  · have h4 := hK n P hp (steps β X n)
    simp only [div_one,steps,mul_div_cancel_left₀ _ (pow_pos hb0 n).ne'] at h4
    have h5 := charge_le_profile hb hc.pos P X n
    have h6 : q ≤ 1-g := by unfold g; linarith
    have h7 : K ≤ Z := by unfold Z; linarith [le_abs_self K,abs_nonneg J,abs_nonneg F]
    rw [Nat.cast_one,div_one]
    have ht := (mul_le_mul_of_nonneg_left h5 hq.le).trans
      (mul_le_mul_of_nonneg_right h6 (profile_pos hc.pos P β X n))
    unfold steps at ht
    unfold marginalH steps first at *
    linarith only [ht,h4,h7,hf]
  have hc' (j : ℕ) (hj : j ≤ n) :
      (Fintype.card (Fin m) : ℝ) * P.E (costs k β X j) ≤ δ := by
    rw [Fintype.card_fin]
    exact hcost j hj
  have ha := hadd (ι := Fin m) P hp X n (fun j hj => (hc' j hj.le).trans hdd)
  have h4 := hJ n (P.iid (Fin m)) (P.iid_full hp) (out β X n)
  have hx (x : Fin m → Ω) : out β X n x / β^n = ∑ i, X (x i) := by
    rw [out]
    simp only [steps,← mul_sum,mul_div_cancel_left₀ _ (pow_pos hb0 n).ne']
  simp_rw [hx] at h4
  have h5 := sum_charge hb hs hk hd hz hc.pos n hc' h2
  rw [Fintype.card_fin] at ha h5
  have hlow := sum_floor (m := m) hp X
  let s := (P.iid (Fin m)).H (snapshot β w X n)
  let H := marginalH P β X n
  let B := profile P k β X n
  have hu' : s ≤ q*((1+2*D*δ)*((m:ℝ)*B)) + η*n + J + (m:ℝ)*(first P X + 1) :=
    h4.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h5 hq.le)
      le_rfl) le_rfl) hlow)
  have hv : (m:ℝ)*H ≤ q*((1+2*D*δ)*((m:ℝ)*B)) + η*n + |J| +
      m*(2*first P X + F + 1 + g*B) := by
    change (m:ℝ)*H ≤ s + m * (first P X + F + g*B) at ha
    linarith only [ha,hu',le_abs_self J]
  have hh := discount_arithmetic (g := g) (η := η) (profile_pos hc.pos P β X n)
    (show 1 ≤ (m:ℝ) by exact_mod_cast hm) h3 (abs_nonneg J)
    (show 2*first P X + F + 1 ≤ 2*first P X + |F| + |K|+1 by
      linarith [le_abs_self F,abs_nonneg K]) hv le_rfl
  unfold Z
  linarith only [hh]

end
end Astra.Translate
