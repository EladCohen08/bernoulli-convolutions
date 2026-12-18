import Renyi.SqWindowInput
import Renyi.SqShift
import Renyi.SqAdd

/-! # Applying the Mahler-gap estimate to pairs of trajectories -/
open Real Polynomial Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β d C : ℝ} {k : ℝ → ℝ} {F : ℤ[X]}

lemma rapid_of_input (hb : 1 < β) (hd : 0 < d) (hw : WindowInput β d)
    (hc : Controls k C) : RapidWindows β k := by
  intro U hu
  obtain ⟨ρ,e,hρ,hwin⟩ := hw
  have hC := hc.const
  obtain ⟨m,_,hm⟩ := Fourier.exists_m_lam hρ (show 0 < U*C/d^2 by positivity)
  obtain ⟨L0,h0⟩ := hwin m
  obtain ⟨r,K,hn⟩ := normalize_gap hb
  let p := min (ρ/((m:ℝ)+1)) 1
  let Λ := ⌈8/p⌉₊+1
  let B := Λ^2
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := min_le_right _ _
  have hΛ : 8 ≤ Λ := by
    have hh := (div_le_iff₀ hp).mp (Nat.le_ceil (8/p))
    have hh' : (8:ℝ) ≤ Λ := by
      unfold Λ
      push_cast
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg ⌈8/p⌉₊ : (0:ℝ) ≤ _) hp']
    exact_mod_cast hh'
  have hB : 4 ≤ B := by unfold B; nlinarith
  have hbudget : 2*C*(U*log B) ≤ ((m:ℝ)+1)*d^2 := by
    change 4 * (U*C/d^2) * log Λ ≤ (m:ℝ)+1 at hm
    unfold B
    rw [Nat.cast_pow,log_pow]
    push_cast
    field_simp at hm
    linarith only [hm]
  refine ⟨B,L0+e+r+K+1,hB,?_⟩
  intro x y hxy hyx l hl
  obtain ⟨q,ξ,hq,hξ,hξ',he⟩ := hn (x-y) hxy hyx
  let L := Λ * B^(2*l)
  let s := ⌊p * L / 4⌋₊
  let V := deviations β d ξ s (L+e)
  obtain ⟨hL,hfit⟩ := window_scales hp hp' (Λ := Λ) rfl hl
  have hv : m < V.card := h0 L hL ξ hξ hξ'
  let g := fun i => k (β^i*x) + k (β^i*y)
  let φ := fun t : ℕ => t+r-q
  have hsub (t : ℕ) (ht : t ∈ V) : φ t ∈ bin B 0 l :=
    (hfit t (mem_filter.mp ht).1).2 q hq
  have hinj : Set.InjOn φ V := by
    intro t ht u hu e
    have ht' := (hfit t (mem_filter.mp ht).1).1
    have hu' := (hfit u (mem_filter.mp hu).1).1
    unfold φ at e
    omega
  have hpay (t : ℕ) (ht : t ∈ V) : d^2 ≤ 2*C*g (φ t) := by
    apply cost_difference hc hd
    rw [← mul_sub,he t (hfit t (mem_filter.mp ht).1).1]
    exact (mem_filter.mp ht).2
  have h1 := sum_le_sum hpay
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h1
  have h2 : ∑ t ∈ V, g (φ t) ≤ ∑ i ∈ bin B 0 l, g i := by
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hsub)
      (fun i _ _ => add_nonneg (hc.pos _) (hc.pos _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*C)
  have h3 : (m:ℝ) + 1 ≤ V.card := by exact_mod_cast hv
  exact hbudget.trans ((mul_le_mul_of_nonneg_right h3 (sq_nonneg d)).trans
    (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))))

theorem algebraic_windows (h : Fourier.AlgBase β F) (hc : Controls k C) :
    RapidWindows β k :=
  rapid_of_input h.one_lt (one_div_pos.mpr (Fourier.coeffSum_pos h.ne_zero)) (window_input h) hc

def Forced (β : ℝ) (k : ℝ → ℝ) :=
  ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 1 ≤ β*x → x ≤ 1 →
    A * log n ≤ ∑ i ∈ range (n+1), k (β^i*x)

theorem algebraic_forced (h : Fourier.AlgBase β F) (hc : Controls k C) :
    Forced β k := by
  let d := 1 / Fourier.coeffSum F
  have hd : 0 < d := one_div_pos.mpr (Fourier.coeffSum_pos h.ne_zero)
  have hC := hc.const
  intro A hA
  obtain ⟨n0,h0⟩ := h.many (2*A*C/d^2) (by positivity)
  filter_upwards [eventually_ge_atTop (n0+4)] with n hn
  intro x hx hx'
  let V := Fourier.devSet β (β*x) d (n-1)
  have hv : 2*A*C/d^2 * log ↑(n-1) ≤ (V.card:ℝ) :=
    h0 (n-1) (by omega) _ ⟨hx,mul_le_of_le_one_right h.α_pos.le hx'⟩
  have hn1 : n ≤ (n-1)^2 := by
    have h1 : n-1 ≥ 3 := by omega
    nlinarith [show n-1+1 = n by omega]
  have hn2 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := log_le_log hn2 (show (n:ℝ) ≤ (↑(n-1):ℝ)^2 by exact_mod_cast hn1)
  rw [log_pow] at hl
  push_cast at hl
  have hpay (i : ℕ) (hi : i ∈ V) : d^2 ≤ C * k (β^(i+1)*x) := by
    apply le_trans _ (hc.lower _)
    apply pow_le_pow_left₀ hd.le
    rw [pow_succ,mul_assoc,mul_comm (β^i)]
    exact (mem_filter.mp hi).2
  have h1 := sum_le_sum hpay
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h1
  have h2 : ∑ i ∈ V, k (β^(i+1)*x) ≤ ∑ i ∈ range (n+1), k (β^i*x) := by
    rw [sum_range_succ']
    refine le_add_of_le_of_nonneg ?_ (hc.pos _)
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hc.pos _)
    intro i hi
    have h3 := (mem_Icc.mp (mem_filter.mp hi).1).2
    exact mem_range.mpr (by omega)
  field_simp at hv
  apply le_of_mul_le_mul_left _ hC
  linarith only [hv,h1,mul_le_mul_of_nonneg_left h2 hC.le,
    mul_le_mul_of_nonneg_left hl (mul_pos hC hA).le]

end
end Astra.Square
#print axioms Astra.Square.algebraic_windows
#print axioms Astra.Square.algebraic_forced
