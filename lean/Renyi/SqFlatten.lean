import Renyi.SqPower

/-! # Flattening a weighted prefix by a flat sum of frequency samples -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {F X : Ω → ℝ}
variable {β ε A p r : ℝ} {m N : ℕ} {k : ℝ → ℝ}

lemma Law.discrete_bound (P : Law Ω) (X : Ω → ℤ) (s : Finset ℤ) (hs : ∀ x, X x ∈ s)
    (h : ∀ i, P.pr (fun x => X x = i) ≤ A) (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    P.E (fun x => f (X x)) ≤ A * ∑ i ∈ s, f i := by
  have he (x : Ω) : f (X x) = ∑ i ∈ s, flag (X x = i) * f i := by
    rw [sum_eq_single_of_mem (X x) (hs x)]
    · simp
    intro j _ hj
    simp [Ne.symm hj]
  simp_rw [he]
  rw [P.sumE s (fun i x => flag (X x = i) * f i),mul_sum]
  exact sum_le_sum fun i _ => by rw [P.mul']; exact mul_le_mul_of_nonneg_right (h i) (hf i)

lemma total_range (β : ℝ) (N m : ℕ) (x : Fin m → Points β N) :
    totalIndex β N m x ∈ frame (m * β^N) := by
  rw [frame_mem,totalIndex,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) fun i _ =>
    frame_mem.mp (x i).property).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

def average (h0 : 0 < β) (k : ℝ → ℝ) (N : ℕ) (P : Law Ω) (F X : Ω → ℝ) :=
  (sample h0 k N).E (fun t => |P.wave F X (coord β N t)|)

lemma average_nonneg (h0 : 0 < β) (k : ℝ → ℝ) (N : ℕ) (P : Law Ω) (F X : Ω → ℝ) :
    0 ≤ average h0 k N P F X := Law.nonneg _ fun _ => abs_nonneg _

lemma flatten_power (hb : 1 < β) (h0 : 0 < β) (hk : Function.Even k)
    (hm : 0 < m) (he : Even m) (ha : 0 < A)
    (hQ : ∀ z, ((sample h0 k N).iid (Fin m)).pr (fun x => totalIndex β N m x = z) ≤
      A * exp ((ε-log β)*N))
    (hf : ∀ x, 0 ≤ F x) (hp : P.E F ≤ p) (hr : 0 ≤ r)
    (h : P.Small F X (β^N) (p*r)) (hx : ∀ x, 0 < F x → |X x| ≤ 1/2) :
    average h0 k N P F X ^ (2*m) ≤
      p^(2*m) * (A*windowC*m) * (exp (ε*N)*r) := by
  let Q := sample h0 k N
  let f := fun j : ℤ => (P.prod P).wave (both F) (diff X) j
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 := one_le_pow₀ hb.le (n := N)
  have hp0 := (P.nonneg hf).trans hp
  have h' : P.Small F X (m*β^N) (p*r) := by
    intro z
    refine le_trans ?_ (h z)
    apply P.mono
    intro x
    apply mul_le_mul_of_nonneg_left _ (hf x)
    apply flag_mono
    intro e
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1)
      (abs_nonneg _)) e
  have h3 := P.diff_upper (one_le_mul_of_one_le_of_one_le h1 h2) hf hp
    (mul_nonneg hp0 hr) h' hx
  have h4 := (Q.iid (Fin m)).discrete_bound _ _ (total_range β N m) hQ f
    (fun _ => P.wave_diff_nonneg _ _ _)
  refine (Law.power_average P (sample_sym h0 hk N) hm he hf hp X).trans ?_
  have h5 := mul_le_mul_of_nonneg_left
    (h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    (show 0 ≤ (p^2)^(m-1) by positivity)
  have hh (x : Fin m → Points β N) :
      ∑ i, coord β N (x i) = (totalIndex β N m x:ℝ) := by
    simp [coord,totalIndex]
  simp_rw [hh]
  refine h5.trans_eq ?_
  have he1 : exp ((ε-log β)*N) * β^N = exp (ε*N) := by
    rw [← exp_log (pow_pos h0 N),log_pow,← exp_add]
    congr 1; ring
  have he2 : (p^2)^(m-1)*p^2 = p^(2*m) := by
    rw [← pow_succ,Nat.sub_add_cancel hm,pow_mul]
  rw [← he2,← he1]
  ring

lemma flatten (hb : 1 < β) (h0 : 0 < β) (hk : Function.Even k)
    (hm : 0 < m) (he : Even m) (ha : 0 < A)
    (hQ : ∀ z, ((sample h0 k N).iid (Fin m)).pr (fun x => totalIndex β N m x = z) ≤
      A * exp ((ε-log β)*N))
    (hf : ∀ x, 0 ≤ F x) (hp : P.E F ≤ p)
    {d c : ℝ} (h : P.Small F X (β^N) (p*exp (-d)))
    (hx : ∀ x, 0 < F x → |X x| ≤ 1/2)
    (hh : log (A*windowC*m) + ε*N - d ≤ -(2*m*c)) :
    average h0 k N P F X ≤ p * exp (-c) := by
  have hu := windowC_pos
  have hp0 := (P.nonneg hf).trans hp
  have h2 : A*windowC*m * (exp (ε*N)*exp (-d)) ≤ exp (-c)^(2*m) := by
    rw [← exp_nat_mul,← exp_add,← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity),log_exp]
    push_cast
    linarith
  apply le_of_pow_le_pow_left₀ (by positivity : 2*m ≠ 0) (by positivity)
  rw [mul_pow]
  refine (flatten_power hb h0 hk hm he ha hQ hf hp (exp_pos _).le h hx).trans ?_
  rw [mul_assoc (p^_)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end
end Astra.Square
