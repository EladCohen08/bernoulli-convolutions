import Renyi.FStep

/-! # Refining a finite partition while conditioning on the exact sum -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {Ω C : Type} {m j : ℕ} {X : Ω → ℝ} {β u : ℝ} {c : Ω → C}

def level (β : ℝ) (X : Ω → ℝ) (j : ℕ) (x : Ω) := 16 * β^j * X x
def Fine (β : ℝ) (X : Ω → ℝ) (j : ℕ) (c : Ω → C) :=
  ∀ x y, c x = c y → |level β X j x - level β X j y| ≤ 1
def tup (m : ℕ) (c : Ω → C) (x : Fin m → Ω) (i : Fin m) := c (x i)
def obs (m : ℕ) (X : Ω → ℝ) (c : Ω → C) := pair (total m X) (tup m c)
def residual (β : ℝ) (X : Ω → ℝ) (j : ℕ) (z : Ω → ℝ) (x : Ω) :=
  level β X (j+1) x - z x

variable {z z' : Ω → ℝ} {a : Ω → Prop}

lemma obs_coord (m : ℕ) (X : Ω → ℝ) (c : Ω → C) (i : Fin m) :
    Reads (obs m X c) (fun x => c (x i)) :=
  fun _ _ h => congrFun (pair_right _ _ _ _ h) i

lemma obs_active (ha : Reads c a) : Reads (obs m X c) (someOn m a) := by
  intro x y h
  exact congrArg Exists (funext fun i => ha _ _ (obs_coord m X c i _ _ h))

lemma obs_total (hz : Reads c z) : Reads (obs m X c) (total m (residual β X j z)) := by
  have he (x : Fin m → Ω) : total m (residual β X j z) x =
      16 * β^(j+1) * total m X x - total m z x := by
    unfold total residual level
    rw [sum_sub_distrib,mul_sum]
  intro x y h
  have hh : total m z x = total m z y :=
    sum_congr rfl fun i _ => hz _ _ (obs_coord m X c i _ _ h)
  rw [he,he,hh,show total m X x = total m X y from pair_left _ _ _ _ h]

lemma obs_alert (hz : Reads c z) :
    Reads (obs m X c) (alert m (residual β X j z)) := by
  intro x y h
  unfold alert
  rw [obs_total (β := β) (j := j) hz _ _ h]

lemma obs_guess (ha : Reads c a) (hz : Reads c z) (hz' : Reads c z') (i : Fin m) :
    Reads (obs m X c) (guess u (residual β X j z) (residual β X j z') a i) := by
  intro x y h
  have hi := obs_coord m X c i _ _ h
  unfold guess
  rw [ha _ _ hi,obs_total (β := β) (j := j) hz' _ _ h]
  simp only [residual,hz _ _ hi,hz' _ _ hi,sub_sub_sub_cancel_left]

lemma floor_close {s t : ℝ} (he : ⌊s⌋ = ⌊t⌋) : |s-t| ≤ 1 := by
  have h1 := Int.lt_floor_add_one s
  have h2 := Int.floor_le s
  rw [he] at h1 h2
  apply abs_le.mpr
  constructor <;> linarith [Int.lt_floor_add_one t,Int.floor_le t]

lemma fine_next (hz : Reads c z) :
    Fine β X (j+1) (pair c (code u (residual β X j z))) := by
  intro x y he
  have h := floor_close (s := residual β X j z x + u)
    (t := residual β X j z y + u) (pair_right c (code u (residual β X j z)) x y he)
  rwa [add_sub_add_right_eq_sub,residual,residual,hz _ _ (pair_left _ _ _ _ he),
    sub_sub_sub_cancel_right] at h

variable [Fintype Ω]

lemma floor_width (f : Ω → ℝ) {B : ℝ} (h : ∀ x y, c x = c y → |f x-f y| ≤ B)
    (x : Ω) : ((branch c (fun y => ⌊f y⌋) x).card:ℝ) ≤ width B := by
  let z := ⌊f x⌋
  let r : ℤ := (⌈B⌉₊:ℤ) + 3
  have hs : branch c (fun y => ⌊f y⌋) x ⊆ Icc (z-r) (z+r) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := in_branch.mp ht
    have hh : |(⌊f y⌋:ℝ) - (z:ℝ)| ≤ (r:ℝ) := by
      have hu := abs_le.mp (h y x hy)
      unfold z r
      push_cast
      apply abs_le.mpr
      constructor <;> linarith [Nat.le_ceil B,Int.floor_le (f x),
        Int.lt_floor_add_one (f x),Int.floor_le (f y),Int.lt_floor_add_one (f y)]
    have hh' : |⌊f y⌋ - z| ≤ r := by exact_mod_cast hh
    exact mem_Icc.mpr (by obtain ⟨h₁,h₂⟩ := abs_le.mp hh'; omega)
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Int.card_Icc,show (z + r + 1 - (z-r)).toNat = 2 * ⌈B⌉₊ + 7 by unfold r; omega]
  simp [width]

lemma obs_width (hb : 1 < β) (hf : Fine β X j c) (hz : Reads c z)
    (i : Fin m) (x : Fin m → Ω) :
    ((branch (obs m X c) (fun y => code u (residual β X j z) (y i)) x).card:ℝ) ≤ width β := by
  refine floor_width (c := obs m X c) (B := β) (fun y => residual β X j z (y i) + u) ?_ x
  intro y v he
  have hi := obs_coord m X c i _ _ he
  rw [add_sub_add_right_eq_sub,residual,residual,hz _ _ hi,sub_sub_sub_cancel_right]
  have he' (s : Ω) : level β X (j+1) s = β * level β X j s := by
    unfold level
    rw [pow_succ]; ring
  rw [he',he',← mul_sub,abs_mul,abs_of_pos (by linarith : 0 < β)]
  exact mul_le_of_le_one_right (by linarith) (hf _ _ hi)

end
end Astra.Free
