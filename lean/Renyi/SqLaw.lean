import Astra.BlockEntropy

/-! # Finite laws and conditional averaging on arbitrary finite partitions -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

variable {Ω A B : Type} [Fintype Ω]

def flag (p : Prop) : ℝ := if p then 1 else 0
@[simp] lemma flag_true {p : Prop} (hp : p) : flag p = 1 := ite_eq_left hp
@[simp] lemma flag_false {p : Prop} (hp : ¬p) : flag p = 0 := ite_eq_right hp
lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
lemma flag_one (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [hp,h hp]
  · rw [flag_false hp]; exact flag_nonneg q
lemma flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [h]
lemma flag_not (p : Prop) : flag (¬p) = 1-flag p := by
  by_cases h : p <;> simp [h]

def Reads (c : Ω → A) (f : Ω → B) := ∀ x y, c x = c y → f x = f y

namespace Law
variable (P : Law Ω)

def Full := ∀ x, 0 < P.w x
def E (f : Ω → ℝ) := ∑ x, P.w x * f x
def cell (c : Ω → A) (x : Ω) := Information.mass P.w c x
def pr (p : Ω → Prop) := P.E (fun x => flag (p x))
def info (c : Ω → A) (x : Ω) := -log (P.cell c x)
def H (c : Ω → A) := P.E (P.info c)

lemma mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x)
lemma mono' {f g : Ω → ℝ} (h : ∀ x, 0 < P.w x → f x ≤ g x) : P.E f ≤ P.E g := by
  apply sum_le_sum
  intro x _
  rcases (P.pos x).eq_or_lt with hx|hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le
lemma cong {f g : Ω → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g := congrArg P.E (funext h)
lemma nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun x _ => mul_nonneg (P.pos x) (h x)
@[simp] lemma const (a : ℝ) : P.E (fun _ => a) = a := by
  simp only [E,← sum_mul,P.total,one_mul]
lemma le {f : Ω → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : P.E f ≤ a :=
  (P.mono (g := fun _ => a) h).trans_eq (P.const a)
lemma add (f g : Ω → ℝ) : P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E,mul_add,sum_add_distrib]
lemma sub (f g : Ω → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E,mul_sub,sum_sub_distrib]
lemma mul (a : ℝ) (f : Ω → ℝ) : P.E (fun x => a * f x) = a * P.E f := by
  simp only [E,mul_sum,mul_left_comm a]
lemma mul' (f : Ω → ℝ) (a : ℝ) : P.E (fun x => f x * a) = P.E f * a := by
  simp only [E,← mul_assoc,← sum_mul]
lemma div (f : Ω → ℝ) (a : ℝ) : P.E (fun x => f x / a) = P.E f / a := by
  simp only [E,← mul_div_assoc,← sum_div]
lemma sumE {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E,mul_sum]
  rw [sum_comm]
lemma swap {Γ : Type} [Fintype Γ] (Q : Law Γ) (f : Ω → Γ → ℝ) :
    P.E (fun x => Q.E (fun y => f x y)) = Q.E (fun y => P.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm ..

lemma cell_eq (c : Ω → A) (x : Ω) : P.cell c x = P.pr (fun y => c y = c x) := by
  simp [cell,Information.mass,pr,E,flag,mul_ite]
lemma cell_pos (h : P.Full) (c : Ω → A) (x : Ω) : 0 < P.cell c x :=
  Information.mass_pos h c x
lemma cell_congr {c : Ω → A} {x y : Ω} (h : c x = c y) : P.cell c x = P.cell c y := by
  simp only [cell,Information.mass,h]
lemma cell_mono {c : Ω → A} {d : Ω → B} (h : Reads c d) (x : Ω) :
    P.cell c x ≤ P.cell d x := by
  rw [cell_eq,cell_eq]
  exact P.mono fun y => flag_mono (h y x)

def given (c : Ω → A) (x : Ω) : Law Ω :=
  if h : 0 < P.cell c x then
    { w := fun y => (if c y = c x then P.w y else 0) / P.cell c x
      pos := fun y => div_nonneg (by split; exact P.pos y; exact le_rfl) h.le
      total := by
        rw [← sum_div]
        exact div_self h.ne' }
  else P

lemma given_w (h : P.Full) (c : Ω → A) (x y : Ω) :
    (P.given c x).w y = (if c y = c x then P.w y else 0) / P.cell c x := by
  simp [given,P.cell_pos h]
lemma given_congr {c : Ω → A} {x y : Ω} (he : c x = c y) :
    P.given c x = P.given c y := by
  unfold given
  simp only [he,P.cell_congr he]
lemma given_mono (h : P.Full) {c : Ω → A} {x : Ω} {f g : Ω → ℝ}
    (hf : ∀ y, c y = c x → f y ≤ g y) :
    (P.given c x).E f ≤ (P.given c x).E g := by
  apply mono'
  intro y hy
  apply hf
  by_contra he
  simp [given_w _ h,he] at hy
lemma given_cong (h : P.Full) {c : Ω → A} {x : Ω} {f g : Ω → ℝ}
    (hf : ∀ y, c y = c x → f y = g y) :
    (P.given c x).E f = (P.given c x).E g :=
  le_antisymm (P.given_mono h fun y hy => (hf y hy).le)
    (P.given_mono h fun y hy => (hf y hy).ge)
lemma given_mul (h : P.Full) {c : Ω → A} (x : Ω) {f : Ω → ℝ} (hf : Reads c f) (g : Ω → ℝ) :
    (P.given c x).E (fun y => f y * g y) = f x * (P.given c x).E g := by
  rw [← mul]
  exact P.given_cong h fun y hy => by rw [hf y x hy]

lemma tower (h : P.Full) (c : Ω → A) (f : Ω → ℝ) :
    P.E (fun x => (P.given c x).E f) = P.E f := by
  simp only [E,given_w _ h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he (x : Ω) : P.w x * ((if c y = c x then P.w y else 0) / P.cell c x * f y) =
      (if c x = c y then P.w x else 0) * (P.w y * f y / P.cell c y) := by
    by_cases hx : c x = c y
    · rw [ite_eq_left hx.symm,ite_eq_left hx,P.cell_congr hx]; ring
    rw [ite_eq_right hx,ite_eq_right (Ne.symm hx)]
    simp
  simp_rw [he]
  rw [← sum_mul]
  exact mul_div_cancel₀ _ (P.cell_pos h c y).ne'

lemma tower_mul (h : P.Full) {c : Ω → A} {f : Ω → ℝ} (hf : Reads c f) (g : Ω → ℝ) :
    P.E (fun x => f x * (P.given c x).E g) = P.E (fun x => f x * g x) := by
  simp_rw [← P.given_mul h _ hf g]
  exact P.tower h c _

lemma event_weight (h : P.Full) {c : Ω → A} {f : Ω → ℝ} (hf : Reads c f)
    (hn : ∀ x, 0 ≤ f x) {p : Ω → Prop} {r : ℝ}
    (hp : ∀ x, (P.given c x).pr p ≤ r) :
    P.E (fun x => flag (p x) * f x) ≤ r * P.E f := by
  simp_rw [← P.mul,mul_comm (flag _)]
  rw [← P.tower_mul h hf]
  exact P.mono fun x => by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left (hp x) (hn x)

end Law
end
end Astra.Square
