import Renyi.ORepeat

/-! # Seeding the dispersion estimate with the exact squared vector -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {Ω : Type} [Fintype Ω] {P : Law Ω} {X : Ω → ℤ} {H : ℤ → ℝ} {s : Finset ℤ}
variable {b : ℝ}

def tilted (h : Window H s b) (hb : 0 < b) : Law s where
  w j := H j ^ 2 / b
  pos _ := by positivity
  total := by
    rw [← sum_div,Finset.sum_coe_sort s (fun j => H j ^ 2),h.weight,div_self hb.ne']

lemma tilted_mass (h : Window H s b) (hb : 0 < b) (v : ℤ) :
    hist (tilted h hb) (fun j => j.val) v = H v ^ 2 / b := by
  simp only [hist,Law.pr,Law.E,tilted]
  rw [Finset.sum_coe_sort s (fun j => H j ^ 2 / b * flag (j=v))]
  by_cases hv : v ∈ s
  · rw [sum_eq_single_of_mem _ hv,flag_true rfl,mul_one]
    exact fun i _ hi => by rw [flag_false hi,mul_zero]
  rw [h.off v hv]
  rw [sum_eq_zero fun i hi => by rw [flag_false (show i ≠ v by rintro rfl; contradiction),
    mul_zero]]
  simp

lemma tilted_travel (h : Window H s b) (hb : 0 < b) {m : ℕ} (v : ℤ) :
    b * hist ((tilted h hb).prod (P.iid (Fin m))) (travel X (fun j => j.val)) v =
    (P.iid (Fin m)).E (fun y => H (v-addUp X m y)^2) := by
  rw [hist,Law.pr,Law.prod_E,Law.swap,← Law.mul]
  apply Law.cong
  intro y
  have he : (tilted h hb).E (fun i => flag (travel X (fun j => j.val) (i,y) = v)) =
      H (v-addUp X m y)^2 / b := by
    rw [← tilted_mass h hb]
    simp only [hist,Law.pr,travel,shifted,addUp,eq_sub_iff_add_eq]
  rw [he,mul_div_cancel₀ _ hb.ne']

lemma tilted_bound (h : Window H s b) (hb : 0 < b) {m : ℕ} :
    recur P X H s m ≤ √b * affinity s (fun v => H v ^ 2)
      (hist ((tilted h hb).prod (P.iid (Fin m))) (travel X (fun j => j.val))) := by
  unfold recur covar affinity
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [sqrt_sq (h.nn v),mul_left_comm (√b),← sqrt_mul hb.le,tilted_travel h hb]
  apply mul_le_mul_of_nonneg_left _ (h.nn _)
  exact (le_sqrt_of_sq_le (Law.sq_mean _ _))

variable {α : Type} [Fintype α] (A : Alphabet α) {q β g δ : ℝ} {n r : ℕ}

def root (β q : ℝ) (n : ℕ) (v : ℤ) := √(density A β q n v)

lemma root_square (β q : ℝ) (n : ℕ) (v : ℤ) :
    root A β q n v ^ 2 = density A β q n v := sq_sqrt (density_nn ..)

lemma root_window (β : ℝ) (hq : 1 < q) (n : ℕ) :
    Window (root A β q n) (univ.image (bin A β n)) (coarse A β q n) := by
  refine ⟨fun _ => sqrt_nonneg _,fun i hi => ?_,?_⟩
  · have he : hist (wordLaw A n) (bin A β n) i = 0 := by
      refine (Law.cong _ (f := fun x => flag (bin A β n x = i)) (g := fun _ => 0)
        (fun x => flag_false fun e => hi (mem_image.mpr ⟨x,mem_univ _,e⟩))).trans (Law.const ..)
    rw [root,density,he,zero_rpow (by linarith : q ≠ 0),sqrt_zero]
  simp_rw [root_square]
  unfold density coarse en
  congr 2
  exact Subsingleton.elim ..

lemma square_blur (hq : 1 < q) (hh : Dispersed A β q δ g (2^r) n)
    (hp : P.Full) (hx : ∀ x, |(X x:ℝ)| ≤ β^n/2) (ha : ∀ v, hist P X v ≤ exp (-δ*n))
    (s : Finset ℤ) :
    ∑ i ∈ s, (blur P X (root A β q n) i)^2 ≤ coarse A β q n * exp (-(g/2^r)*n) := by
  have hw := root_window A β hq n
  have hb := coarse_pos A β q n
  have hn := Noise.diff P X hp hx ha
  refine (hw.blur_sq P X s).trans ?_
  rw [show -(g/2^r)*(n:ℝ) = (-g*n)/2^r by ring]
  apply hw.iteration _ _ hb (delta_sym P X) r
  refine (tilted_bound hw hb).trans ?_
  simp_rw [root_square]
  refine (mul_le_mul_of_nonneg_left (hh hn _ _ _) (sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc,mul_self_sqrt hb.le]

end
end Astra.Orders
