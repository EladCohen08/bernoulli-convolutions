import Renyi.OAffinity

/-! # Affinity decay over successive generations at a subcritical slope -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β q r a d ε b : ℝ}
    {n : ℕ} {W : ℕ → ℤ → ℝ}

def entry (q : ℝ) := √((11:ℝ)^q)*√(16*wire)
lemma entry_pos (q : ℝ) : 0 < entry q := by
  have ht : 0 < wire := zero_lt_one.trans_le wire_ge
  unfold entry
  positivity

lemma Flow.iterate (h : Flow (β^n) r W) (hb : 1 < β)
    (hn : 4 ≤ β^n) (hr : 0 ≤ r) (hq : 1 < q)
    (hz : coarse A β q n ≤ b) (hd : cut (β^n) r ^ (q-1) * exp (5*r) ≤ b)
    (o k : ℕ) (s : Finset ℤ) :
    affinity s (fun v => near A β (o+n*k) v ^ q) (W k) ≤
      (ticketC q * √b)^k * entry q := by
  induction k generalizing s with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,pow_zero,one_mul]
    have hh := (near_budget A β hq o s).trans (mul_le_of_le_one_right
      (by positivity) (show coarse A β q o ≤ 1 from en_one _ _ hq))
    exact affinity_le (fun _ => rpow_nonneg (near_nn ..) _) (h.nn _) hh (h.initial _)
  | succ k ih =>
    let f := fun i : ℤ => ⌊(i:ℝ)/β^n⌋
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (s.image f))
      (mul_nonneg (ticketC_pos q).le (sqrt_nonneg _)))
    unfold affinity
    rw [← sum_fiberwise_of_maps_to (t := s.image f) (g := f)
      (fun i hi => mem_image_of_mem _ hi),mul_sum]
    apply sum_le_sum
    intro u _
    apply h.local_affinity hb hn hr hq hz hd
    intro v hv
    rw [← (mem_filter.mp hv).2]
    unfold child f
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((v:ℝ)/β^n),Int.lt_floor_add_one ((v:ℝ)/β^n)]

def Sparse (A : Alphabet α) (β q a d ε : ℝ) (n : ℕ) :=
  ∀ W : ℕ → ℤ → ℝ, Flow (β^n) (d*n) W → ∀ o k : ℕ, ∀ s : Finset ℤ,
    affinity s (fun v => near A β (o+n*k) v ^ q) (W k) ≤
      exp ((ε-a/2)*(n:ℝ)*k) * entry q

lemma cut_formula (hb : 0 < β) (q d : ℝ) (n : ℕ) :
    cut (β^n) (d*n) ^ (q-1) * exp (5*(d*n)) =
    exp ((5*d*q-(q-1)*log β)*n) := by
  rw [rpow_def_of_pos (cut_pos (by positivity) _),cut,log_div (exp_pos _).ne'
    (by positivity),log_exp,log_pow,← exp_add]
  congr 1
  ring

lemma sqrt_ex (x : ℝ) : √(exp x) = exp (x/2) := by
  apply (sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le).mpr
  rw [sq,← exp_add,add_halves]

lemma Slope.sparse (h : Slope A β q a) (hb : 1 < β) (hq : 1 < q)
    (hl : a < (q-1)*log β) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Sparse A β q a d ε n := by
  have hp : 0 < q := by linarith
  let d := ((q-1)*log β - a)/(5*q)
  have hd : 5*d*q = (q-1)*log β - a := by unfold d; field_simp
  refine ⟨d,div_pos (sub_pos.mpr hl) (by positivity),fun ε he => ?_⟩
  obtain ⟨C,_,hC⟩ := h.upper (half_pos he)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop 4),
    eventually_slope (half_pos he) C,eventually_slope (half_pos he) (log (ticketC q))]
    with n hn hc ht W hw o k s
  have hz : coarse A β q n ≤ exp ((ε-a)*n) := by
    rw [← log_le_log_iff (coarse_pos ..) (exp_pos _),log_exp]
    linarith only [hc,hC n]
  have h1 : cut (β^n) (d*n) ^ (q-1) * exp (5*(d*n)) ≤ exp ((ε-a)*n) := by
    rw [cut_formula (by linarith : 0 < β),hd,exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  have h2 : ticketC q * √(exp ((ε-a)*n)) ≤ exp ((ε-a/2)*n) := by
    rw [sqrt_ex,← log_le_log_iff (mul_pos (ticketC_pos q) (exp_pos _)) (exp_pos _),
      log_mul (ticketC_pos q).ne' (exp_pos _).ne',log_exp,log_exp]
    linarith
  have hd' : 0 < d := div_pos (sub_pos.mpr hl) (by positivity)
  refine (hw.iterate hb hn (by positivity) hq hz h1 o k s).trans ?_
  rw [mul_comm (_*(n:ℝ)) (k:ℝ),exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (ticketC_pos _).le (sqrt_nonneg _)) h2 _) (entry_pos q).le

end
end Astra.Orders
