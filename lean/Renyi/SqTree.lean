import Renyi.SqLaw

/-! # Conditional information and a finite branching inequality -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω A B : Type} [Fintype Ω]

def branch (c : Ω → A) (d : Ω → B) (x : Ω) :=
  (univ.filter fun y => c y = c x).image d

structure Tree (c : ℕ → Ω → A) (M : ℝ) : Prop where
  nested : ∀ j, Reads (c (j+1)) (c j)
  width : ∀ j x, ((branch (c j) (c (j+1)) x).card : ℝ) ≤ M

lemma Tree.earlier {c : ℕ → Ω → A} {M : ℝ} (h : Tree c M) {i j : ℕ} (hij : i ≤ j) :
    Reads (c j) (c i) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ e => e
  | succ j _ ih => exact fun x y e => ih x y (h.nested j x y e)

namespace Law
variable (P : Law Ω)

def chance (c : Ω → A) (d : Ω → B) (x : Ω) := P.cell d x / P.cell c x
def gain (c : Ω → A) (d : Ω → B) (x : Ω) := -log (P.chance c d x)

lemma chance_pos (h : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    0 < P.chance c d x := div_pos (P.cell_pos h d x) (P.cell_pos h c x)

lemma chance_le (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c) (x : Ω) :
    P.chance c d x ≤ 1 := (div_le_one (P.cell_pos h c x)).mpr (P.cell_mono hd x)

lemma chance_reads {c : Ω → A} {d : Ω → B} (hd : Reads d c) :
    Reads d (P.chance c d) := by
  intro x y e
  unfold chance
  rw [P.cell_congr e,P.cell_congr (hd x y e)]

lemma gain_nonneg (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c) (x : Ω) :
    0 ≤ P.gain c d x :=
  neg_nonneg.mpr (log_nonpos (P.chance_pos h c d x).le (P.chance_le h hd x))

lemma cell_given (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c) {x y : Ω}
    (he : c y = c x) : (P.given c x).cell d y = P.chance c d y := by
  simp only [cell,Information.mass,given_w _ h,chance]
  simp only [he]
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : d z = d y
  · simp [hz,(hd z y hz).trans he]
  simp [hz]

lemma chance_test (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c) (x : Ω) :
    (P.given c x).pr (fun y => d y = d x) = P.chance c d x := by
  rw [← cell_eq]
  exact P.cell_given h hd rfl

lemma gain_eq (h : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    P.gain c d x = P.info d x - P.info c x := by
  rw [gain,chance,log_div (P.cell_pos h d x).ne' (P.cell_pos h c x).ne',info,info]
  ring

lemma cell_sum (d : Ω → B) (x : Ω) :
    ∑ y ∈ univ.filter (fun y => d y = d x), P.w y = P.cell d x := by
  simp [cell,Information.mass,sum_filter]

/-- Cross entropy on a fibre. The test can have mass outside the range
of the observation, so only an upper bound on its total mass is needed. -/
lemma fibre_test (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c)
    (x : Ω) (g : B → ℝ) :
    (P.given c x).E (fun y => g (d y) / P.chance c d y) =
      ∑ a ∈ branch c d x, g a := by
  set U := univ.filter (fun y => c y = c x)
  have hsub : (P.given c x).E (fun y => g (d y) / P.chance c d y) =
      ∑ y ∈ U, (P.given c x).w y * (g (d y) / P.chance c d y) := by
    symm
    exact sum_subset (subset_univ _) fun y hy he => by
      have h' : c y ≠ c x := fun hh => he (mem_filter.mpr ⟨hy,hh⟩)
      simp [given_w _ h,h']
  rw [hsub,← sum_fiberwise_of_maps_to (t := branch c d x) (g := d)
    (fun y hy => mem_image_of_mem d hy)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have hx := (mem_filter.mp hz).2
  have He : U.filter (fun y => d y = d z) = univ.filter (fun y => d y = d z) := by
    ext y
    simp only [U,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun e => (hd y z e).trans hx
  rw [He]
  have hf (y : Ω) (hy : y ∈ univ.filter (fun y => d y = d z)) :
      (P.given c x).w y * (g (d y) / P.chance c d y) =
      (P.given c x).w y * (g (d z) / P.chance c d z) := by
    rw [(mem_filter.mp hy).2,P.chance_reads hd y z (mem_filter.mp hy).2]
  rw [sum_congr rfl hf,← sum_mul,cell_sum,P.cell_given h hd hx,
    mul_div_cancel₀ _ (P.chance_pos h c d z).ne']

lemma capacity (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c)
    (x : Ω) : (P.given c x).E (fun y => (P.chance c d y)⁻¹) =
      ((branch c d x).card : ℝ) := by
  simpa [one_div] using P.fibre_test h hd x (fun _ => (1:ℝ))

lemma payment (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c)
    {M : ℝ} (hw : ∀ x, ((branch c d x).card : ℝ) ≤ M)
    {f : Ω → ℝ} (hf : Reads c f) (hn : ∀ x, 0 ≤ f x) :
    P.E (fun x => f x * (P.chance c d x)⁻¹) ≤ M * P.E f := by
  rw [← P.tower_mul h hf,← P.mul]
  apply P.mono
  intro x
  rw [P.capacity h hd,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hw x) (hn x)

lemma pay_const (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c)
    {M : ℝ} (hw : ∀ x, ((branch c d x).card : ℝ) ≤ M) :
    P.E (fun x => (P.chance c d x)⁻¹) ≤ M := by
  simpa using P.payment h hd hw (f := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)

lemma pay_given (h : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c)
    {M : ℝ} (hw : ∀ x, ((branch c d x).card : ℝ) ≤ M) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    P.E (fun x => (P.given c x).E f * (P.chance c d x)⁻¹) ≤ M * P.E f := by
  have hr : Reads c (fun x => (P.given c x).E f) :=
    fun x y he => by dsimp; rw [P.given_congr he]
  simpa [P.tower h c f] using P.payment h hd hw hr (fun x => nonneg _ hf)

end Law
end
end Astra.Square
