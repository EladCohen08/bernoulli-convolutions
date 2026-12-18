import Renyi.SqTree

/-! # Conditional information with arbitrary finite-valued observations -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section
variable {Ω A B C D : Type}
def pair (c : Ω → A) (d : Ω → B) := fun x => (c x,d x)

lemma pair_left (c : Ω → A) (d : Ω → B) : Reads (pair c d) c :=
  fun _ _ e => congrArg Prod.fst e
lemma pair_right (c : Ω → A) (d : Ω → B) : Reads (pair c d) d :=
  fun _ _ e => congrArg Prod.snd e
lemma Reads.trans {c : Ω → A} {d : Ω → B} {e : Ω → C} (h : Reads c d) (g : Reads d e) :
    Reads c e := fun _ _ ex => g _ _ (h _ _ ex)
lemma Reads.both {c : Ω → A} {d : Ω → B} {e : Ω → C} (h : Reads c d) (g : Reads c e) :
    Reads c (pair d e) := fun _ _ ex => Prod.ext (h _ _ ex) (g _ _ ex)
lemma reads_id (c : Ω → A) : Reads c c := fun _ _ e => e

namespace Law
variable [Fintype Ω] (P : Law Ω)
def prob (c : Ω → A) (d : Ω → B) (x : Ω) := P.chance c (pair c d) x
def inc (c : Ω → A) (d : Ω → B) (x : Ω) := -log (P.prob c d x)
def CI (c : Ω → A) (d : Ω → B) := P.E (P.inc c d)

lemma prob_pos (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    0 < P.prob c d x := P.chance_pos hp _ _ _
lemma prob_le (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    P.prob c d x ≤ 1 := P.chance_le hp (pair_left c d) x
lemma prob_cond (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    (P.given c x).cell d x = P.prob c d x := by
  rw [prob,← P.cell_given hp (pair_left c d) (x := x) rfl,cell_eq,cell_eq]
  apply P.given_cong hp
  intro y hy
  simp [pair,hy]
lemma prob_refined {c : Ω → A} {d : Ω → B} (h : Reads d c) (x : Ω) :
    P.prob c d x = P.chance c d x := by
  have h1 := P.cell_mono (pair_right c d) x
  have h2 := P.cell_mono (h.both (reads_id d)) x
  unfold prob chance
  rw [le_antisymm h1 h2]
lemma inc_nn (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    0 ≤ P.inc c d x := P.gain_nonneg hp (pair_left c d) x
lemma inc_refined {c : Ω → A} {d : Ω → B} (h : Reads d c) :
    P.inc c d = P.gain c d := by
  ext x
  rw [inc,gain,P.prob_refined h]
lemma prob_reads {c : Ω → A} {d : Ω → B} {x y : Ω} (h : c x = c y) (hd : d x = d y) :
    P.prob c d x = P.prob c d y :=
  P.chance_reads (pair_left c d) _ _ (Prod.ext h hd)
lemma inc_reads {c : Ω → A} {d : Ω → B} {x y : Ω} (h : c x = c y) (hd : d x = d y) :
    P.inc c d x = P.inc c d y := by rw [inc,inc,P.prob_reads h hd]

lemma H_mono (hp : P.Full) {c : Ω → A} {d : Ω → B} (h : Reads d c) :
    P.H c ≤ P.H d := by
  exact P.mono fun x => neg_le_neg (log_le_log (P.cell_pos hp _ x) (P.cell_mono h x))

lemma H_eq (hp : P.Full) {c : Ω → A} {d : Ω → B} (h : Reads d c) (h' : Reads c d) :
    P.H c = P.H d := le_antisymm (P.H_mono hp h) (P.H_mono hp h')

lemma CI_eq (hp : P.Full) (c : Ω → A) (d : Ω → B) :
    P.CI c d = P.H (pair c d) - P.H c := by
  change P.E (P.gain c (pair c d)) = _
  simp only [H,← P.sub]
  exact P.cong (P.gain_eq hp c (pair c d))

lemma CI_refined (hp : P.Full) {c : Ω → A} {d : Ω → B} (hd : Reads d c) :
    P.CI c d = P.H d - P.H c := by
  rw [P.CI_eq hp,P.H_eq hp (hd.both (reads_id d)) (pair_right c d)]

lemma CI_cond (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω) :
    (P.given c x).E (P.inc c d) = (P.given c x).H d := by
  apply P.given_cong hp
  intro y hy
  rw [inc,info,← P.given_congr hy,P.prob_cond hp]

lemma branch_count (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω)
    (u : B → ℝ) :
    (P.given c x).E (fun y => u (d y) / P.prob c d y) = ∑ b ∈ branch c d x, u b := by
  have h1 : branch c (pair c d) x =
      (branch c d x).image (fun b => (c x,b)) := by
    ext t
    simp only [branch,mem_image,mem_filter,mem_univ,true_and,pair]
    constructor
    · rintro ⟨y,he,rfl⟩
      exact ⟨d y,⟨y,he,rfl⟩,by rw [he]⟩
    rintro ⟨b,⟨y,he,rfl⟩,rfl⟩
    exact ⟨y,he,by rw [he]⟩
  have h2 := P.fibre_test hp (pair_left c d) x (fun t => u t.2)
  rw [h1,sum_image (by exact fun _ _ _ _ e => congrArg Prod.snd e)] at h2
  exact h2

lemma cond_gibbs (hp : P.Full) (c : Ω → A) (d : Ω → B) (x : Ω)
    (u : B → ℝ) (hu : ∀ y, c y = c x → 0 < u (d y)) :
    (P.given c x).E (P.inc c d) ≤
      (P.given c x).E (fun y => -log (u (d y))) + (∑ b ∈ branch c d x, u b) - 1 := by
  let Q := P.given c x
  rw [← P.branch_count hp c d x u,← Q.add,← Q.const 1,← Q.sub]
  refine P.given_mono hp fun y hy => ?_
  have h1 := P.prob_pos hp c d y
  have h2 := hu y hy
  have h := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne'] at h
  unfold inc
  linarith only [h]

lemma cond_reduces (hp : P.Full) {c : Ω → A} {e : Ω → C} (he : Reads e c) (d : Ω → B)
    (x : Ω) :
    (P.given e x).E (P.inc e d) ≤ (P.given e x).E (P.inc c d) := by
  let u := fun b => (P.given c x).pr (fun z => d z = b)
  have h1 (y : Ω) (hy : e y = e x) : u (d y) = P.prob c d y := by
    unfold u
    rw [← cell_eq,← P.given_congr (he y x hy),P.prob_cond hp]
  have h2 : (∑ b ∈ branch e d x, u b) ≤ 1 := by
    unfold u pr
    rw [← sumE]
    apply le
    intro y
    simp only [flag]
    rw [sum_ite_eq]
    split <;> norm_num
  have h3 := P.cond_gibbs hp e d x u fun y hy => (h1 y hy).symm ▸ P.prob_pos hp c d y
  apply h3.trans
  have hh : (P.given e x).E (fun y => -log (u (d y))) = (P.given e x).E (P.inc c d) :=
    P.given_cong hp fun y hy => by rw [h1 y hy,inc]
  linarith only [hh,h2]

lemma CI_reduces (hp : P.Full) {c : Ω → A} {e : Ω → C} (he : Reads e c) (d : Ω → B) :
    P.CI e d ≤ P.CI c d := by
  simpa only [CI,P.tower hp] using P.mono (P.cond_reduces hp he d)

lemma CI_chain (hp : P.Full) (c : Ω → A) (d : Ω → B) (e : Ω → C) :
    P.CI c (pair d e) = P.CI c d + P.CI (pair c d) e := by
  have hh : P.H (pair c (pair d e)) = P.H (pair (pair c d) e) := by
    apply P.H_eq hp <;> intro x y <;> simp only [pair,Prod.mk.injEq,and_assoc] <;> exact id
  rw [P.CI_eq hp,P.CI_eq hp,P.CI_eq hp,hh]
  ring

lemma CI_subadd (hp : P.Full) (c : Ω → A) (d : Ω → B) (e : Ω → C) :
    P.CI c (pair d e) ≤ P.CI c d + P.CI c e := by
  rw [P.CI_chain hp]
  exact add_le_add le_rfl (P.CI_reduces hp (pair_left c d) _)

lemma CI_eq_of (hp : P.Full) (c : Ω → A) {d : Ω → B} {e : Ω → C}
    (hd : ∀ x y, c x = c y → e x = e y → d x = d y)
    (he : ∀ x y, c x = c y → d x = d y → e x = e y) :
    P.CI c d = P.CI c e := by
  rw [P.CI_eq hp,P.CI_eq hp]
  congr 1
  exact P.H_eq hp ((pair_left c e).both (fun x y h =>
    hd x y (pair_left _ _ x y h) (pair_right _ _ x y h)))
    ((pair_left c d).both (fun x y h => he x y (pair_left _ _ x y h) (pair_right _ _ x y h)))

end Law
end
end Astra.Square
