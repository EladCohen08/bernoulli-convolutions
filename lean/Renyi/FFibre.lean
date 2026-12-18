import Renyi.FSlot

/-! # The energy bound on one fiber of the preceding histogram -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {Q : Law Γ}
  {Z F : Ω → ℝ} {T : Ω → Prop} {B q a g : ℝ}

def row (P : Law Ω) (Q : Law Γ) (B : ℝ) (Z : Ω → ℝ) (Y : Γ → ℝ)
    (G : Ω → ℝ) (v : ℤ) :=
  P.E (fun x => G x * Q.pr (fun y => ⌊B*Z x + B*Y y⌋ = v))

lemma row_nn (P : Law Ω) (Q : Law Γ) (B : ℝ) (Z : Ω → ℝ) (Y : Γ → ℝ)
    {G : Ω → ℝ} (hg : ∀ x, 0 ≤ G x) (v : ℤ) : 0 ≤ row P Q B Z Y G v :=
  P.nonneg fun x => mul_nonneg (hg x) (prob_nn ..)

lemma row_shift (P : Law Ω) (Q : Law Γ) (B : ℝ) (Z : Ω → ℝ) (Y : Γ → ℝ)
    (hq : 1 < q) {G : Ω → ℝ} (hg : ∀ x, 0 ≤ G x) (i : ℤ)
    (h : Budget q (shade P G (localOld B Z i) (hist Q (digit B Y))) a) :
    Budget q (row P Q B Z Y G) (9^q*a) := by
  let X := fun w : Ω × Γ => digit B Y w.2 + localOld B Z i w.1
  let V := fun w : Ω × Γ => B*Z w.1-centerAt B i + B*Y w.2
  have hb : batch (P.prod Q) X (fun w => G w.1) =
      shade P G (localOld B Z i) (hist Q (digit B Y)) := by
    ext j
    rw [batch,Law.prod_E,shade]
    simp only [Law.mul,hist,Law.pr,X,eq_sub_iff_add_eq]
  have he (w) : |V w-X w| ≤ 2 := by
    have h1 := abs_le.mp (toward_error (B*Z w.1-centerAt B i))
    have h2 := abs_le.mp (round_err (B*Y w.2))
    unfold X
    rw [Int.cast_add]
    unfold V digit localOld
    apply abs_le.mpr
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  rw [← hb] at h
  have hc := cloud (P := P.prod Q) (X := X) (V := V) (F := fun w => G w.1)
    hq (fun w => hg w.1) h he (centerAt B i)
  have hh : (fun w => ⌊centerAt B i + V w⌋) = fun w => ⌊B*Z w.1 + B*Y w.2⌋ := by
    funext w; unfold V; ring_nf
  rw [hh] at hc
  have hx : row P Q B Z Y G =
      batch (P.prod Q) (fun w => ⌊B*Z w.1 + B*Y w.2⌋) (fun w => G w.1) := by
    ext v
    simp only [row,batch,Law.pr,Law.prod_E,Law.mul]
  rw [hx]
  exact hc

def weighted (P : Law Ω) (Q : Law Γ) (B : ℝ) (Z : Ω → ℝ) (Y : Γ → ℝ)
    (F : Ω → ℝ) (T : Ω → Prop) (g : ℝ) (i : ℤ) :=
  row P Q B Z Y (fun x => part F Z i x * exp (g*flag (T x)))

lemma row_loc {Y : Γ → ℝ} (hb : 64 ≤ B) (hy : ∀ y, |Y y| ≤ 1/512)
    {i v : ℤ} (h : weighted P Q B Z Y F T g i v ≠ 0) : |(i:ℝ)-v/B| ≤ 3 := by
  by_contra hn
  apply h
  refine (P.cong ?_).trans (P.const 0)
  intro x
  by_cases he : ⌊Z x⌋ = i
  · suffices Q.pr (fun y => ⌊B*Z x+B*Y y⌋ = v) = 0 by rw [this,mul_zero]
    refine (Q.cong ?_).trans (Q.const 0)
    intro y
    apply flag_false
    intro hv
    apply hn
    rw [← hv,← he]
    apply anchor hb
    rw [abs_mul,abs_of_pos (by linarith : 0 < B)]
    exact mul_le_of_le_one_right (by linarith) ((hy _).trans (by norm_num))
  simp [part,he]

variable {α : Type} [Fintype α] {A : Alphabet α} {η β c : ℝ} {M : ℕ}

lemma row_paid (h : Young A β q η c M) (hq : 1 < q) (hb : 0 < β^M)
    (hf : ∀ x, 0 ≤ F x)
    (ha : ∀ z, P.E (fun x => F x * flag (T x)*flag (|β^M*Z x-z| ≤ 1)) ≤
      exp (-(2*η*M))*P.E (fun x => F x*flag (|β^M*Z x-z| ≤ 2*β^M)))
    (hc : g*q ≤ c*M) (hd : g ≤ η*M) (i : ℤ) :
    Budget q (weighted P (wordLaw A M) (β^M) Z (block A β M) F T g i)
      (around P (β^M) Z F i ^ q * Orders.toll q (coarse A β q M)) := by
  have hh := reward h hq (part_nonneg (Z := Z) hf i) (part_le hb hf i) T
    (local_size hb) (local_atom hb hf (exp_pos _).le ha i) hc hd
  have hh' := row_shift P (wordLaw A M) (β^M) Z (block A β M) hq
    (G := fun x => part F Z i x * exp (g * flag (T x)))
    (fun x => mul_nonneg (part_nonneg hf i x) (exp_pos _).le) i hh
  exact hh'.weaken (by unfold Orders.toll; exact le_of_eq (by ring))

end
end Astra.Free
