import Renyi.SqCode

/-! # Entropy bounds from a sum of positive weights on each fibre -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω A B : Type} [Fintype Ω]
namespace Law
variable (P : Law Ω)

theorem conditional_cross (hp : P.Full) (c : Ω → A) (d : Ω → B) (w : B → ℝ)
    (hw : ∀ t, 0 < w t) {M : ℝ} (hm : 0 < M)
    (hs : ∀ x, (∑ t ∈ branch c d x, w t) ≤ M) :
    P.CI c d ≤ P.E (fun x => -log (w (d x))) + log M := by
  have ht (x : Ω) : (P.given c x).E (P.inc c d) ≤
      (P.given c x).E (fun y => -log (w (d y))) + log M := by
    have h1 := P.cond_gibbs hp c d x (fun b => w b / M)
      (fun y _ => div_pos (hw (d y)) hm)
    have he (y : Ω) : -log (w (d y)/M) = -log (w (d y)) + log M := by
      rw [log_div (hw _).ne' hm.ne']; ring
    simp_rw [he] at h1
    rw [add,const,← sum_div] at h1
    linarith only [h1,(div_le_one hm).mpr (hs x)]
  have hh := P.mono ht
  rw [P.tower hp c,P.add,P.tower hp c,P.const] at hh
  exact hh

lemma H_injective {d : Ω → B} (hd : Function.Injective d) :
    P.H d = P.E (fun x => -log (P.w x)) := by
  apply P.cong
  intro x
  simp [info,cell,Information.mass,hd.eq_iff]

lemma H_small (hp : P.Full) (d : Ω → B) (S : Finset B)
    (hs : ∀ x, d x ∈ S) : P.H d ≤ log S.card :=
  Information.initial_entropy hp P.total d S hs

lemma H_width (hp : P.Full) (d : Ω → ℤ) (K : ℕ) (hs : ∀ x, |d x| ≤ (K:ℤ)) :
    P.H d ≤ log (2*(K:ℝ)+1) := by
  have h := P.H_small hp d (Icc (-(K:ℤ)) K) (fun x => mem_Icc.mpr (abs_le.mp (hs x)))
  rw [Int.card_Icc,show ((K:ℤ)+1 - -K).toNat = 2*K+1 by omega] at h
  simpa using h

lemma H_quantize (hp : P.Full) (Y : Ω → ℝ) {w : ℝ} (hw : 0 < w) :
    P.H (fun x => ⌊Y x / w⌋) ≤
      P.H (fun x => ⌊Y x⌋) + log (2* (⌈1/w⌉₊:ℝ) + 3) := by
  apply (P.H_split hp _ _).trans
  apply add_le_add le_rfl
  apply P.CI_card hp _ _ (by positivity)
  intro x
  let z := ⌊Y x / w⌋
  let r : ℤ := (⌈1/w⌉₊:ℤ)+1
  have hs : branch (fun y => ⌊Y y⌋) (fun y => ⌊Y y / w⌋) x ⊆ Icc (z-r) (z+r) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
    have h1 := Int.floor_le (Y y)
    have h2 := Int.lt_floor_add_one (Y y)
    change ⌊Y y⌋ = ⌊Y x⌋ at hy
    rw [hy] at h1 h2
    have hlo : (Y x-1)/w ≤ Y y/w :=
      div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (Y x)]) hw.le
    have hhi : Y y/w ≤ (Y x+1)/w :=
      div_le_div_of_nonneg_right (by linarith [Int.floor_le (Y x)]) hw.le
    rw [sub_div] at hlo
    rw [add_div] at hhi
    have h3 : (z:ℝ) ≤ Y x/w := Int.floor_le _
    have h4 : Y x/w < (z:ℝ)+1 := Int.lt_floor_add_one _
    have h5 : 1/w+1 ≤ (r:ℝ) := by
      unfold r; push_cast; linarith [Nat.le_ceil (1/w)]
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    apply Int.floor_le_iff.mpr
    push_cast
    linarith
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Int.card_Icc,show (z+r+1-(z-r)).toNat = 2*⌈1/w⌉₊+3 by unfold r; omega]
  simp

end Law
end
end Astra.Square
