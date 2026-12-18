import Renyi.SqRoll

/-! # Amplifying a sparse law into one of positive cost per step -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

/-- An entropy upper bound with slack in the cost. The additive error
can have an arbitrarily small slope, uniformly in the finite law. -/
def Upper (β : ℝ) (k : ℝ → ℝ) (q : ℝ) :=
  ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ η : ℝ, 0 < η → ∃ J : ℝ,
    ∀ (n : ℕ) {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full →
      ∀ Y : Ω → ℝ, (∀ x, |Y x| ≤ ((n:ℝ)+1)*β^n) →
        P.H (fun x => ⌊Y x / w⌋) ≤ q * P.E (fun x => charge β k n (Y x)) + η*n + J

/-- Uniform gap, including a one-copy alternative for high marginal costs. -/
def Discount (β : ℝ) (k : ℝ → ℝ) (g δ : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ J : ℝ, 0 ≤ J ∧
    ∀ (n m : ℕ) {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full →
      ∀ X : Ω → ℝ, Sym P X → (∀ x, |X x| ≤ 1) →
      0 < m → m ≤ n+1 →
      (m = 1 ∨ ∀ j ≤ n, m * P.E (costs k β X j) ≤ δ) →
        marginalH P β X n ≤ (1-g) * profile P k β X n + η * n / m + J

variable {β C D q g δ w η F J : ℝ} {k : ℝ → ℝ}
    {Ω ι : Type} [Fintype Ω] [Fintype ι] {P : Law Ω} {X : Ω → ℝ} {n m : ℕ}

omit [Fintype Ω] in
lemma out_range (hb : 1 < β) (hx : ∀ x, |X x| ≤ 1) (hm : Fintype.card ι ≤ n+1)
    (x : ι → Ω) : |out β X n x| ≤ ((n:ℝ)+1)*β^n := by
  have h0 : 0 < β := by linarith
  unfold out
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => β^n) fun i _ => ?_).trans ?_
  · rw [steps,abs_mul,abs_of_pos (pow_pos h0 n)]
    exact mul_le_of_le_one_right (by positivity) (hx _)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

omit [Fintype Ω] in
lemma step_range (hb : 1 < β) (hx : ∀ x, |X x| ≤ 1) (n : ℕ)
    (x : Ω) : |steps β X n x| ≤ ((n:ℝ)+1)*β^n := by
  have h0 : 0 < β := by linarith
  rw [steps,abs_mul,abs_of_pos (pow_pos h0 n),mul_comm (β^n)]
  exact mul_le_mul_of_nonneg_right ((hx x).trans (by simp)) (by positivity)

private lemma combine {H W B Z n m q J F Y : ℝ} (hw : 0 ≤ W) (hm : 1 ≤ m)
    (hc : q * B + g ≤ 1 - g) (hj : 0 ≤ J) (hF : F ≤ Y)
    (h1 : m * H ≤ Z + m * (F + g * W))
    (h2 : Z ≤ q * (B * (m * W)) + η * n + J) :
    H ≤ (1-g)*W + η*n/m + (J+Y) := by
  have hm' : 0 < m := by linarith
  apply le_of_mul_le_mul_left _ hm'
  rw [mul_add,mul_add,mul_div_cancel₀ _ hm'.ne']
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hc (mul_nonneg hm'.le hw),
    mul_le_mul_of_nonneg_left hF hm'.le,mul_le_mul_of_nonneg_right hm hj]

theorem amplify (hb : 1 < β) (hc : Controls k C) (hd : 0 < D)
    (hz : k 0 = 0) (hk : AddCost k D) (hw : RapidWindows β k)
    (hq : 0 < q) (hq1 : q < 1) (hu : Upper β k q) :
    ∃ g δ : ℝ, 0 < g ∧ 0 < δ ∧ δ ≤ 1 ∧ Discount β k g δ := by
  let g := (1-q)/4
  have hg : 0 < g := by unfold g; linarith
  obtain ⟨w,d,F,hw0,hw1,hd',hadd⟩ := informative_add hb hc hw hg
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
  let Z := |J| + (|F| + |K|)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨Z,hZ,?_⟩
  intro n m Ω _ P hp X hs hx hm hm' hcost
  rcases hcost with rfl|hcost
  · have h4 := hK n P hp (steps β X n) (step_range hb hx n)
    simp only [div_one] at h4
    have h5 := charge_le_profile hb hc.pos P X n
    have h6 : q ≤ 1-g := by unfold g; linarith
    have h7 : K ≤ Z := by unfold Z; linarith [le_abs_self K,abs_nonneg J,abs_nonneg F]
    rw [Nat.cast_one,div_one]
    apply h4.trans
    exact add_le_add (add_le_add ((mul_le_mul_of_nonneg_left h5 hq.le).trans
      (mul_le_mul_of_nonneg_right h6 (profile_pos hc.pos P β X n))) le_rfl) h7
  have hc' (j : ℕ) (hj : j ≤ n) :
      (Fintype.card (Fin m) : ℝ) * P.E (costs k β X j) ≤ δ := by
    rw [Fintype.card_fin]
    exact hcost j hj
  have ha := hadd (ι := Fin m) P hp X hx n (fun j hj => (hc' j hj.le).trans hdd)
  have h4 := hJ n (P.iid (Fin m)) (P.iid_full hp) (out β X n)
    (out_range hb hx (by simp [hm']))
  have h5 := sum_charge hb hs hk hd hz hc.pos n hc' h2
  rw [Fintype.card_fin] at ha h5
  exact combine (g := g) (η := η) (profile_pos hc.pos P β X n) (by exact_mod_cast hm)
    h3 (abs_nonneg J) (show F ≤ |F|+|K| by linarith [le_abs_self F,abs_nonneg K]) ha
      (h4.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h5 hq.le) le_rfl)
        (le_abs_self J)))

end
end Astra.Square
#print axioms Astra.Square.amplify
