import Renyi.OUniform

/-! # Iterating Cauchy–Schwarz for convolution by integer shifts -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ) {H : ℤ → ℝ} {s : Finset ℤ}

def blur (f : ℤ → ℝ) (i : ℤ) := P.E fun x => f (i-X x)
def delta (X : Ω → ℤ) (x : Ω × Ω) := X x.2 - X x.1
def covar (H : ℤ → ℝ) (s : Finset ℤ) := ∑ i ∈ s, H i * blur P X H i

structure Window (H : ℤ → ℝ) (s : Finset ℤ) (b : ℝ) : Prop where
  nn : ∀ i, 0 ≤ H i
  off : ∀ i, i ∉ s → H i = 0
  weight : ∑ i ∈ s, H i ^ 2 = b

variable {b : ℝ}

lemma Window.restrict (h : Window H s b) {f : ℤ → ℝ} (hn : ∀ i, 0 ≤ f i) (u : Finset ℤ) :
    ∑ i ∈ u, H i * f i ≤ ∑ i ∈ s, H i * f i := by
  calc
    _ = ∑ i ∈ u ∩ s, H i * f i := by
      symm
      exact sum_subset inter_subset_left fun i hi hh => by
        rw [h.off i (fun he => hh (mem_inter.mpr ⟨hi,he⟩)),zero_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun i _ _ => mul_nonneg (h.nn i) (hn i)

lemma Window.blur_sq (h : Window H s b) (u : Finset ℤ) :
    ∑ i ∈ u, (blur P X H i)^2 ≤ covar (P.prod P) (delta X) H s := by
  let Q := P.prod P
  have he (i) : blur P X H i ^ 2 =
      Q.E (fun w => H (i-X w.1)*H (i-X w.2)) := by
    unfold blur Q
    rw [Law.prod_E]
    simp only [Law.mul,Law.mul',sq]
  simp_rw [he]
  rw [← Q.sumE,covar]
  simp_rw [blur,← Law.mul]
  rw [← Law.sumE]
  apply Law.mono
  intro w
  let c := fun i => i-X w.1
  have hi : Function.Injective c := fun _ _ he => sub_left_inj.mp he
  have hh := h.restrict (f := fun j => H (j-delta X w)) (fun _ => h.nn _) (u.image c)
  rw [sum_image hi.injOn] at hh
  simpa only [c,delta,show ∀ i a b : ℤ, i-a-(b-a)=i-b from fun _ _ _ => by ring] using hh

lemma Window.square (h : Window H s b) :
    covar P X H s ^ 2 ≤ b * covar (P.prod P) (delta X) H s := by
  have he := sum_mul_sq_le_sq_mul_sq s H (blur P X H)
  rw [h.weight] at he
  refine he.trans (mul_le_mul_of_nonneg_left (h.blur_sq P X s) ?_)
  rw [← h.weight]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma Noise.diff {β δ : ℝ} {n : ℕ} (hp : P.Full)
    (hx : ∀ x, |(X x:ℝ)| ≤ β^n/2) (hh : ∀ v, hist P X v ≤ exp (-δ*n)) :
    Noise (P.prod P) (delta X) β δ n := by
  refine ⟨fun x => mul_pos (hp x.1) (hp x.2),fun x => ?_,fun v => ?_⟩
  · rw [delta,Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [hx x.1,hx x.2])
  rw [hist,Law.pr,Law.prod_E]
  apply P.le
  intro x
  exact (P.mono (g := fun y => flag (X y = v+X x))
    (fun y => flag_mono fun he => sub_eq_iff_eq_add.mp he)).trans (hh _)

end
end Astra.Orders
