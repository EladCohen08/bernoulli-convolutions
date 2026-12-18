import Renyi.FGrid

/-!
# Testing a finite law for dispersion

At an active cell even the best choice of center leaves a prescribed
positive fraction outside the target radius. In every other cell a fixed
choice of center has a much smaller exceptional set.
-/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

def loss (L : ℝ) := -log (1-exp (-L))
lemma miss_pos {L : ℝ} (hL : 0 < L) : 0 < 1-exp (-L) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
lemma loss_pos {L : ℝ} (hL : 0 < L) : 0 < loss L :=
  neg_pos.mpr (log_neg (miss_pos hL) (sub_lt_self _ (exp_pos _)))
lemma retained {L : ℝ} (hL : 0 < L) : exp (loss L)*(1-exp (-L)) = 1 := by
  rw [loss,exp_neg,exp_log (miss_pos hL),inv_mul_cancel₀ (miss_pos hL).ne']

variable {Ω : Type} [Fintype Ω] (P : Law Ω) (β : ℝ) (X : Ω → ℝ)
    (L η : ℝ) (g : Bool) (j : ℕ)

def label (x : Ω) := grid β g j (X x)
def focus (x : Ω) := P.given (label β X g j) x
def within (z : ℝ) (x : Ω) := |β^j * X x - z| ≤ η
def dispersed (Q : Law Ω) :=
  ∀ z : ℝ, Q.pr (within β X η j z) ≤ 1-exp (-L)
def pickCenter (Q : Law Ω) :=
  Classical.epsilon (fun z : ℝ => 1-exp (-L) < Q.pr (within β X η j z))

def active (x : Ω) := dispersed β X L η j (focus P β X g j x)
def center (x : Ω) := pickCenter β X L η j (focus P β X g j x)
def miss (x : Ω) := ¬active P β X L η g j x ∧
    2*η < |β^j * X x - center P β X L η g j x|
def onEither (x : Ω) := ∃ g, active P β X L η g j x
def failEither (x : Ω) := ∃ g, miss P β X L η g j x

variable {P β X L η g j} {η' : ℝ} {k : ℕ}

lemma active_reads : Reads (label β X g j) (active P β X L η g j) := by
  intro x y he
  unfold active focus
  rw [P.given_congr he]

lemma center_reads : Reads (label β X g j) (center P β X L η g j) := by
  intro x y he
  unfold center focus
  rw [P.given_congr he]

lemma small_active (h : η' ≤ η) (x : Ω) (ha : active P β X L η g j x) :
    active P β X L η' g j x :=
  fun z => (prob_le _ (a := within β X η' j z) (b := within β X η j z)
    (fun _ hh => le_trans hh h)).trans (ha z)

lemma small_either (h : η' ≤ η) (x : Ω) (ha : onEither P β X L η j x) :
    onEither P β X L η' j x :=
  let ⟨g,hg⟩ := ha
  ⟨g,small_active h x hg⟩

lemma center_good {x : Ω} (ha : ¬active P β X L η g j x) :
    1-exp (-L) < (focus P β X g j x).pr
      (within β X η j (center P β X L η g j x)) := by
  unfold active dispersed at ha
  push Not at ha
  exact Classical.epsilon_spec ha

omit [Fintype Ω] in
lemma label_nested (hb : 1 < β) (h : j ≤ k) : Reads (label β X g k) (label β X g j) :=
  fun _ _ he => grid_nest hb h he

omit [Fintype Ω] in
lemma child_diameter (hb : 1 < β) (hk : 1 ≤ η*β^k) {x y : Ω}
    (h : label β X g (j+k) y = label β X g (j+k) x) :
    |β^j * X y - β^j * X x| ≤ η := by
  have h1 : β^(j+k)* |X y-X x| ≤ 1 := grid_close h
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < β^j)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < β^k)
  rw [pow_add] at h1
  exact le_trans (by rw [mul_right_comm]; exact h1) hk

lemma active_gain (hp : P.Full) (hb : 1 < β) (hk : 1 ≤ η*β^k)
    (x : Ω) (ha : active P β X L η g j x) :
    loss L ≤ P.gain (label β X g j) (label β X g (j+k)) x := by
  unfold loss Law.gain
  apply neg_le_neg
  apply log_le_log (P.chance_pos hp _ _ x)
  rw [← P.chance_test hp (label_nested hb (Nat.le_add_right j k))]
  exact (prob_le _ (fun _ hh => child_diameter hb hk hh)).trans (ha (β^j * X x))

lemma miss_gain (hp : P.Full) (hb : 1 < β) (hk : 1 ≤ η*β^k)
    (x : Ω) (ha : miss P β X L η g j x) :
    L ≤ P.gain (label β X g j) (label β X g (j+k)) x := by
  unfold Law.gain
  rw [le_neg,log_le_iff_le_exp (P.chance_pos hp _ _ x)]
  let Q := focus P β X g j x
  let h := within β X η j (center P β X L η g j x)
  have he : Q.pr (fun y => ¬h y) = 1-Q.pr h := by
    unfold Law.pr
    simp only [flag_not,Q.sub,Q.const]
  have hn : Q.pr (fun y => ¬h y) ≤ exp (-L) := by
    rw [he]
    have h' : 1-exp (-L) < Q.pr h := center_good ha.1
    linarith
  rw [← P.chance_test hp (label_nested hb (Nat.le_add_right j k))]
  refine le_trans (prob_le Q ?_) hn
  intro y hy h'
  have ht := child_diameter hb hk (g := g) (j := j) (X := X) hy
  rw [abs_sub_comm] at ht
  exact ha.2.not_ge ((abs_sub_le _ (β^j * X y) _).trans
    ((add_le_add ht h').trans_eq (two_mul η).symm))

end
end Astra.Free
