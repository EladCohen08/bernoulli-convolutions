import Renyi.OOffset

/-! # Integer observations at the last incomplete generation -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β : ℝ} {n m d L : ℕ}

def project (b : ℝ) (v : ℤ) := ⌊(v:ℝ)/b⌋

lemma project_error (b : ℝ) (v : ℤ) : |(project b v:ℝ) - v/b| ≤ 1 := by
  unfold project
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((v:ℝ)/b),Int.lt_floor_add_one ((v:ℝ)/b)]

lemma project_sum {b B : ℝ} (hb : 1 ≤ b) (hu : b ≤ B) (f : ℤ → ℝ) (hf : ∀ v, 0 ≤ f v)
    (s : Finset ℤ) :
    ∑ v ∈ s, f (project b v) ≤ 3*B*∑ u ∈ s.image (project b), f u := by
  have hp : 0 < b := by linarith
  rw [← sum_fiberwise_of_maps_to (t := s.image (project b)) (g := project b)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  apply sum_le_sum
  intro u _
  let t := s.filter fun v => project b v = u
  have hh : (t.card:ℝ) ≤ 3*B := by
    refine (neighbors (z := b*u) hp.le fun v hv => ?_).trans (by linarith)
    have h := project_error b v
    rw [(mem_filter.mp hv).2,abs_sub_comm] at h
    rw [← mul_div_cancel₀ (v:ℝ) hp.ne',← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le h
  rw [sum_congr rfl (fun v hv => congrArg f (mem_filter.mp hv).2),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hh (hf _)

lemma project_mass (hb : 1 < β) (hn : n = m+d) (v : ℤ) :
    hist (wordLaw A n) (bin A β n) v ≤ near A β m (project (β^d) v) := by
  subst n
  have hp : 0 < β^d := by positivity
  rw [hist,Law.pr,append_E]
  apply Law.mono
  intro x
  apply Law.le
  intro y
  apply flag_mono
  intro h
  have hf := bin_error A β (m+d) (Fin.append x y)
  rw [h,append_tip A hb] at hf
  have hh : |tip A β m x + block A β d y - v/β^d| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',mul_add,mul_one]
    exact hf.trans (one_le_pow₀ hb.le)
  have ht := abs_le.mp (project_error (β^d) v)
  have hy := abs_le.mp (block_bound A hb d y)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

def density (β q : ℝ) (n : ℕ) (v : ℤ) := hist (wordLaw A n) (bin A β n) v ^ q

lemma density_nn (β q : ℝ) (n : ℕ) (v : ℤ) : 0 ≤ density A β q n v :=
  rpow_nonneg (hist_nn ..) _

lemma density_sum (β : ℝ) {q : ℝ} (hq : 1 < q) (n : ℕ) (s : Finset ℤ) :
    ∑ v ∈ s, density A β q n v ≤ coarse A β q n :=
  en_budget _ _ (by linarith) s

lemma sparse_terminal {q a d' ε : ℝ} {o k : ℕ} (hb : 1 < β) (hq : 1 < q)
    (hs : Sparse A β q a d' ε L) {W : ℕ → ℤ → ℝ} (hw : Flow (β^L) (d'*L) W)
    (ho : o ≤ L) (s : Finset ℤ) :
    affinity s (density A β q (L*(k+1))) (fun v => W k (project (β^(L-o)) v)) ≤
    3*β^L * (exp ((ε-a/2)*(L:ℝ)*k)*entry q) := by
  let f := fun u => √(near A β (o+L*k) u^q) * √(W k u)
  have hn : L*(k+1) = o+L*k+(L-o) := by rw [Nat.mul_succ]; omega
  calc
    _ ≤ ∑ v ∈ s, f (project (β^(L-o)) v) := by
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (sqrt_le_sqrt
        (rpow_le_rpow (hist_nn ..) (project_mass A hb hn v) (by linarith))) (sqrt_nonneg _)
    _ ≤ _ := (project_sum (one_le_pow₀ hb.le)
      (pow_le_pow_right₀ hb.le (Nat.sub_le L o)) f (fun _ => by unfold f; positivity) s).trans
      (mul_le_mul_of_nonneg_left (hs W hw o k _) (by positivity))

end
end Astra.Orders
