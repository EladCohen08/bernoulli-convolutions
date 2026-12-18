import Astra.Fourier.RecurCore

/-!
# Section 2 → Section 3: building the window data from `ξ α^j`

`RealSetup K` fixes a number field `K ∋ a`, an integer polynomial `F` with `F(a) = 0`,
`F(0) ≠ 0`, a real place `w₀` with `w₀(a) = α > 1` a simple root of `F`, and the
genericity condition that `w₀` is the only infinite place sending `a` to `α`.

`mkCore` turns a choice of `ξ ∈ [1, α]` and a cell pattern `(n, G, J, D)` with no deviations
outside the first `D` slots of each cell into `CoreData`, together with `IntData`,
with all bounds linear in `D + 1` (constant `κ`), and the gap `|f(x) - y|_{w₀} ≥ 1`
once `α^J |F'(α)| ≥ 1 + H_F d B^d`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

/-- Polynomial with prescribed coefficients `c₀, …, c_{n-1}`. -/
def polyOf {R : Type*} [Semiring R] (c : ℕ → R) (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range n, Polynomial.C (c i) * X ^ i

lemma coeff_polyOf {R : Type*} [Semiring R] (c : ℕ → R) (n k : ℕ) :
    (polyOf c n).coeff k = if k < n then c k else 0 := by
  rw [polyOf, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exact absurd (Finset.mem_range.mpr h) hk
  · refine Finset.sum_eq_zero (fun i hi => ?_)
    have : k ≠ i := by have := Finset.mem_range.mp hi; omega
    simp [this]

lemma natDegree_polyOf {R : Type*} [Semiring R] (c : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (polyOf c n).natDegree < n := by
  rw [polyOf]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) (fun i hi => ?_))
    (by omega)
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le i).trans ?_)
  have := Finset.mem_range.mp hi; omega

variable {K : Type*} [Field K] [NumberField K]

/-- The fixed algebraic data. -/
structure RealSetup (K : Type*) [Field K] [NumberField K] where
  a : K
  F : ℤ[X]
  α : ℝ
  w0 : InfinitePlace K
  hmult : w0.mult = 1
  hc0 : F.coeff 0 ≠ 0
  hFa : aeval a F = 0
  hFα : aeval α F = 0
  hα1 : 1 < α
  hα : w0.embedding a = (α : ℂ)
  hgen : ∀ w : InfinitePlace K, w.embedding a = (α : ℂ) → w = w0
  hF' : aeval (α : ℂ) (derivative F) ≠ 0

namespace RealSetup

variable (S : RealSetup K)

def d : ℕ := S.F.natDegree
def Hs : ℝ := coeffSum S.F
def Bx : ℝ := ∑ w : InfinitePlace K, max 1 (w S.a)
def Bi : ℝ := ∑ w : InfinitePlace K, max 1 (w S.a⁻¹)
def Fd : ℝ := ‖aeval (S.α : ℂ) (derivative S.F)‖
def Cz : ℝ := log (1 + S.Hs * S.d * S.Bx ^ S.d + S.α * S.Fd)

lemma F_ne_zero : S.F ≠ 0 := by
  intro h; exact S.hc0 (by rw [h, coeff_zero])

lemma a_ne_zero : S.a ≠ 0 := by
  intro h
  have := S.hα
  rw [h, map_zero] at this
  have h2 : S.α = 0 := by exact_mod_cast this.symm
  linarith [S.hα1]

lemma α_pos : 0 < S.α := by linarith [S.hα1]

lemma w0_a : S.w0 S.a = S.α := by
  rw [← InfinitePlace.norm_embedding_eq, S.hα, Complex.norm_real,
    Real.norm_of_nonneg S.α_pos.le]

lemma Hs_pos : 0 < S.Hs := coeffSum_pos S.F_ne_zero

lemma Fd_pos : 0 < S.Fd := norm_pos_iff.mpr S.hF'

lemma le_Bx (w : InfinitePlace K) : max 1 (w S.a) ≤ S.Bx :=
  Finset.single_le_sum (f := fun w : InfinitePlace K => max 1 (w S.a))
    (fun _ _ => max_one_nonneg _) (Finset.mem_univ w)

lemma le_Bi (w : InfinitePlace K) : max 1 (w S.a⁻¹) ≤ S.Bi :=
  Finset.single_le_sum (f := fun w : InfinitePlace K => max 1 (w S.a⁻¹))
    (fun _ _ => max_one_nonneg _) (Finset.mem_univ w)

lemma one_le_Bx : 1 ≤ S.Bx := (le_max_left _ _).trans (S.le_Bx S.w0)
lemma one_le_Bi : 1 ≤ S.Bi := (le_max_left _ _).trans (S.le_Bi S.w0)

lemma exp_Cz : exp S.Cz = 1 + S.Hs * S.d * S.Bx ^ S.d + S.α * S.Fd := by
  rw [Cz, exp_log]
  have := S.Hs_pos; have := S.one_le_Bx; have := S.α_pos; have := S.Fd_pos
  positivity

lemma E_le_exp_Cz : S.Hs * (S.d * S.Bx ^ S.d) ≤ exp S.Cz := by
  rw [exp_Cz]; have := S.α_pos; have := S.Fd_pos; nlinarith

lemma Cz_nonneg : 0 ≤ S.Cz := by
  have h := S.E_le_exp_Cz
  rw [Cz]
  refine log_nonneg ?_
  have := S.Hs_pos; have := S.one_le_Bx; have := S.α_pos; have := S.Fd_pos
  have : 0 ≤ S.Hs * S.d * S.Bx ^ S.d := by positivity
  nlinarith [mul_pos S.α_pos S.Fd_pos]

/-- `b = F(0) a⁻¹ ∈ 𝓞 K`. -/
def b : 𝓞 K :=
  ⟨(S.F.coeff 0 : K) * S.a⁻¹, isIntegral_c0_mul_inv S.a_ne_zero S.hFa S.hc0⟩

lemma b_coe : ((S.b : 𝓞 K) : K) = (S.F.coeff 0 : K) * S.a⁻¹ := rfl

def Bh : ℝ := max 1 (house ((S.b : 𝓞 K) : K))

lemma one_le_Bh : 1 ≤ S.Bh := le_max_left _ _

/-- The size constant `κ` (depends only on the setup). -/
def κ : ℝ := S.Cz + 1 + log S.Bi + log S.Bh + log (S.Hs + 1)

lemma κ_nonneg : 0 ≤ S.κ := by
  have := S.Cz_nonneg
  have := log_nonneg S.one_le_Bi; have := log_nonneg S.one_le_Bh
  have := log_nonneg (show (1 : ℝ) ≤ S.Hs + 1 by linarith [S.Hs_pos])
  unfold κ; linarith

lemma abs_c0_le : |(S.F.coeff 0 : ℝ)| ≤ S.Hs := by
  rw [Hs, coeffSum_eq_range]
  exact Finset.single_le_sum (f := fun k => |(S.F.coeff k : ℝ)|) (fun _ _ => abs_nonneg _)
    (by simp)

/-! ### The window bounds -/

/-- The size parameter `Λ` of a window with cell head length `D`. -/
def ΛW (D : ℕ) : ℝ := S.Cz + log (D + 1) + D * log S.Bi + log (S.Hs + 1)

lemma exp_ΛW (D : ℕ) :
    exp (S.ΛW D) = exp S.Cz * ((D + 1) * (S.Bi ^ D * (S.Hs + 1))) := by
  have := S.one_le_Bi; have := S.Hs_pos
  rw [ΛW, exp_add, exp_add, exp_add, exp_log (by positivity), exp_log (by positivity),
    ← log_pow, exp_log (by positivity)]
  ring

lemma ΛW_nonneg (D : ℕ) : 0 ≤ S.ΛW D := by
  have := S.Cz_nonneg
  have := log_nonneg S.one_le_Bi
  have := log_nonneg (show (1 : ℝ) ≤ S.Hs + 1 by linarith [S.Hs_pos])
  have := log_nonneg (show (1 : ℝ) ≤ D + 1 by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
  unfold ΛW; positivity

lemma one_le_exp_Cz : 1 ≤ exp S.Cz := one_le_exp S.Cz_nonneg

lemma exp_Cz_le_ΛW (D : ℕ) : exp S.Cz ≤ exp (S.ΛW D) := by
  rw [exp_ΛW]
  have := S.one_le_Bi; have := S.Hs_pos
  have h1 : 1 ≤ (D + 1 : ℝ) * (S.Bi ^ D * (S.Hs + 1)) := by
    have : 1 ≤ S.Bi ^ D := one_le_pow₀ S.one_le_Bi
    have : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    have : 1 ≤ S.Bi ^ D * (S.Hs + 1) := by nlinarith
    nlinarith
  have := exp_pos S.Cz
  nlinarith

lemma hfI_W (ξ : ℝ) (J G D n : ℕ) (w : InfinitePlace K) :
    pnorm w.1 (cellf S.a S.F (rnd ξ S.α) J G D n) ≤ exp (S.ΛW D) := by
  have hHs := S.Hs_pos
  have hB : (D : ℝ) * (S.Bi ^ D * S.Hs) ≤ exp (S.ΛW D) := by
    rw [exp_ΛW]
    have h1 : (D : ℝ) * (S.Bi ^ D * S.Hs) ≤ (D + 1) * (S.Bi ^ D * (S.Hs + 1)) := by
      have : 0 ≤ S.Bi ^ D := pow_nonneg (by linarith [S.one_le_Bi]) _
      gcongr <;> linarith
    have h2 : 0 ≤ (D + 1 : ℝ) * (S.Bi ^ D * (S.Hs + 1)) := by
      have : 0 ≤ S.Bi ^ D := pow_nonneg (by linarith [S.one_le_Bi]) _
      positivity
    nlinarith [S.one_le_exp_Cz]
  refine pnorm_le w.1 ((by positivity : (0 : ℝ) ≤ 0).trans (by
    have : 0 ≤ S.Bi ^ D := pow_nonneg (by linarith [S.one_le_Bi]) _
    positivity) |>.trans hB) (fun i => ?_)
  rw [coeff_cellf]
  split_ifs
  · have h := inf_cellc_le w S.a S.F (rnd ξ S.α) (U := S.Hs)
      (fun j => (abs_us_le S.F S.hFα j).trans (by
        have := coeffSum_nonneg S.F; unfold Hs; linarith)) J G D i
    refine h.trans (le_trans ?_ hB)
    gcongr
    exact S.le_Bi w
  · rw [map_zero]
    exact le_trans (by have : 0 ≤ S.Bi ^ D := pow_nonneg (by linarith [S.one_le_Bi]) _
                       positivity) hB

lemma hfF_W (ξ : ℝ) (J G D n : ℕ) (v : FinitePlace K) :
    pnorm v.1 (cellf S.a S.F (rnd ξ S.α) J G D n) ≤ max 1 (v S.a⁻¹) ^ D := by
  refine pnorm_le v.1 (pow_nonneg (max_one_nonneg _) _) (fun i => ?_)
  rw [coeff_cellf]
  split_ifs
  · exact fin_cellc_le v S.a S.F (rnd ξ S.α) J G D i
  · rw [map_zero]; exact pow_nonneg (max_one_nonneg _) _

lemma hZI_W (ξ : ℝ) (D : ℕ) (w : InfinitePlace K) (hw : w ≠ S.w0) (j : ℕ) :
    w (Zs S.a S.F (rnd ξ S.α) j) ≤ exp (S.ΛW D) := by
  have hne : w.embedding S.a ≠ (S.α : ℂ) := fun h => hw (S.hgen w h)
  refine (inf_Zs_le w S.hFa S.hFα hne j).trans (le_trans ?_ ((S.E_le_exp_Cz).trans
    (S.exp_Cz_le_ΛW D)))
  have := S.Hs_pos
  change S.Hs * (S.d * max 1 (w S.a) ^ S.d) ≤ S.Hs * (S.d * S.Bx ^ S.d)
  gcongr
  exact S.le_Bx w

lemma hy0_W {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ S.α) (D J : ℕ) :
    S.w0 (Zs S.a S.F (rnd ξ S.α) J) ≤ exp (S.ΛW D) * S.w0 S.a ^ J := by
  have h : S.w0 (Zs S.a S.F (rnd ξ S.α) J) ≤ ξ * S.α ^ J * S.Fd +
      S.Hs * (S.d * max 1 S.α ^ S.d) := w0_Zs_le S.w0 (F := S.F) hξ0 S.α_pos.le S.hα (a := S.a) J
  rw [S.w0_a]
  have hαJ : 1 ≤ S.α ^ J := one_le_pow₀ S.hα1.le
  have hE : S.Hs * (S.d * max 1 S.α ^ S.d) ≤ S.Hs * S.d * S.Bx ^ S.d := by
    have := S.Hs_pos
    have hm : max 1 S.α ≤ S.Bx := by rw [← S.w0_a]; exact S.le_Bx S.w0
    have : max 1 S.α ^ S.d ≤ S.Bx ^ S.d := pow_le_pow_left₀ (max_one_nonneg _) hm _
    have : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ‹max 1 S.α ^ S.d ≤ S.Bx ^ S.d›
      this) S.Hs_pos.le
    linarith [show S.Hs * S.d * S.Bx ^ S.d = S.Hs * (S.d * S.Bx ^ S.d) by ring]
  have hFd := S.Fd_pos
  have h1 : ξ * S.α ^ J * S.Fd ≤ S.α ^ J * (S.α * S.Fd) := by
    have : 0 ≤ S.α ^ J * S.Fd := by positivity
    nlinarith
  have hE0 : 0 ≤ S.Hs * S.d * S.Bx ^ S.d := by
    have := S.Hs_pos; have := S.one_le_Bx; positivity
  have h2 : S.Hs * S.d * S.Bx ^ S.d ≤ S.α ^ J * (S.Hs * S.d * S.Bx ^ S.d) := by nlinarith
  have h3 : S.w0 (Zs S.a S.F (rnd ξ S.α) J) ≤ S.α ^ J * exp S.Cz := by
    rw [exp_Cz]
    nlinarith
  calc S.w0 (Zs S.a S.F (rnd ξ S.α) J) ≤ S.α ^ J * exp S.Cz := h3
    _ ≤ S.α ^ J * exp (S.ΛW D) :=
        mul_le_mul_of_nonneg_left (S.exp_Cz_le_ΛW D) (by linarith)
    _ = _ := mul_comm _ _

lemma hZF_W (ξ : ℝ) (v : FinitePlace K) (j : ℕ) :
    v (Zs S.a S.F (rnd ξ S.α) j) ≤ max 1 (v S.a) ^ S.d :=
  fin_Zs_le v S.a S.F _ j

lemma hcell_W {ξ : ℝ} {J G D n : ℕ}
    (hdev : ∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
      distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) :
    ∀ i < n, ∀ s, D ≤ s → s < G → us S.F (rnd ξ S.α) (J + i * G + s) = 0 :=
  fun i hi s h1 h2 => us_eq_zero S.F S.F_ne_zero S.hFα _ (hdev i hi s h1 h2)

/-! ### The window as `CoreData` -/

/-- The window data. -/
def mkCore (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ S.α) (n G J D : ℕ) (hn : 1 ≤ n) (hDG : D ≤ G)
    (hdev : ∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
      distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) : CoreData K where
  α := S.a
  w0 := S.w0
  hmult := S.hmult
  hα1 := by rw [S.w0_a]; exact S.hα1
  n := n
  G := G
  J := J
  D := D
  d0 := S.d
  f := cellf S.a S.F (rnd ξ S.α) J G D n
  y := -Zs S.a S.F (rnd ξ S.α) J
  z := Zs S.a S.F (rnd ξ S.α) (J + n * G)
  Λ := S.ΛW D
  hΛ := S.ΛW_nonneg D
  hn := hn
  hfdeg := natDegree_cellf _ _ _ _ _ _ hn
  hfI := S.hfI_W ξ J G D n
  hfF := S.hfF_W ξ J G D n
  hyI := fun w hw => by
    show w.1 (-_) ≤ _; rw [AbsoluteValue.map_neg]; exact S.hZI_W ξ D w hw J
  hy0 := by show S.w0.1 (-_) ≤ _; rw [AbsoluteValue.map_neg]; exact S.hy0_W hξ0 hξ D J
  hyF := fun v => by show v.1 (-_) ≤ _; rw [AbsoluteValue.map_neg]; exact S.hZF_W ξ v J
  hzI := fun w hw => S.hZI_W ξ D w hw _
  hzF := fun v => S.hZF_W ξ v _
  hxyz := central_identity S.a_ne_zero S.hFa _ hDG (S.hcell_W hdev)

/-- The gap `|f(x) - y|_{w₀} = |x^n z|_{w₀} ≥ 1` for large `J`. -/
lemma gap_W {ξ : ℝ} (hξ1 : 1 ≤ ξ) {n G J D : ℕ} (hDG : D ≤ G)
    (hdev : ∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
      distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs)
    (hJ : 1 + S.Hs * S.d * S.Bx ^ S.d ≤ S.α ^ J * S.Fd) :
    1 ≤ S.w0 ((cellf S.a S.F (rnd ξ S.α) J G D n).eval (S.a⁻¹ ^ G) -
      -Zs S.a S.F (rnd ξ S.α) J) := by
  rw [central_identity S.a_ne_zero S.hFa _ hDG (S.hcell_W hdev), map_mul, map_pow, map_pow,
    map_inv₀, S.w0_a]
  have h : ξ * S.α ^ (J + n * G) * S.Fd - S.Hs * (S.d * max 1 S.α ^ S.d) ≤
      S.w0 (Zs S.a S.F (rnd ξ S.α) (J + n * G)) :=
    w0_Zs_ge S.w0 (F := S.F) (by linarith) S.α_pos.le S.hα (a := S.a) _
  have hα := S.α_pos
  set q := (S.α⁻¹ ^ G) ^ n with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ S.hα1.le))
  have hqα : q * S.α ^ (J + n * G) = S.α ^ J := by
    rw [hq, ← pow_mul, inv_pow, pow_add, mul_comm G n]
    field_simp
  have hE : S.Hs * (S.d * max 1 S.α ^ S.d) ≤ S.Hs * S.d * S.Bx ^ S.d := by
    have hm : max 1 S.α ≤ S.Bx := by rw [← S.w0_a]; exact S.le_Bx S.w0
    have : max 1 S.α ^ S.d ≤ S.Bx ^ S.d := pow_le_pow_left₀ (max_one_nonneg _) hm _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this
      (Nat.cast_nonneg S.d : (0 : ℝ) ≤ S.d)) S.Hs_pos.le
    linarith [show S.Hs * S.d * S.Bx ^ S.d = S.Hs * (S.d * S.Bx ^ S.d) by ring]
  have hE0 : 0 ≤ S.Hs * (S.d * max 1 S.α ^ S.d) := by
    have := S.Hs_pos; positivity
  have hFd := S.Fd_pos
  have h1 : q * (ξ * S.α ^ (J + n * G) * S.Fd) = ξ * S.α ^ J * S.Fd := by
    rw [← hqα]; ring
  have h2 : S.α ^ J * S.Fd ≤ ξ * S.α ^ J * S.Fd := by
    have : 0 ≤ S.α ^ J * S.Fd := by positivity
    nlinarith
  have h3 : q * S.Hs * (S.d * max 1 S.α ^ S.d) ≤ S.Hs * (S.d * max 1 S.α ^ S.d) := by
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h hq0.le
  nlinarith

/-! ### Integrality data -/

/-- `g_i = ∑_{s<D} b^{s+1} c₀^{D-1-s} u_{J+iG+s}`. -/
def gW (ξ : ℝ) (J G D n : ℕ) : (𝓞 K)[X] :=
  polyOf (fun i => ∑ s ∈ Finset.range D, S.b ^ (s + 1) *
    ((S.F.coeff 0 : ℤ) : 𝓞 K) ^ (D - 1 - s) *
      ((us S.F (rnd ξ S.α) (J + i * G + s) : ℤ) : 𝓞 K)) n

/-- `d = c₀^D`. -/
def dW (D : ℕ) : 𝓞 K := ((S.F.coeff 0 : ℤ) : 𝓞 K) ^ D

def HgW (D : ℕ) : ℝ := (D + 1) * S.Bh ^ D * (S.Hs + 1) ^ (D + 1)
def HdW (D : ℕ) : ℝ := (S.Hs + 1) ^ D

lemma dW_coe (D : ℕ) : ((S.dW D : 𝓞 K) : K) = (S.F.coeff 0 : K) ^ D := by
  rw [dW, RingOfIntegers.coe_eq_algebraMap, map_pow, map_intCast]

lemma hf_W (ξ : ℝ) (J G D n : ℕ) :
    cellf S.a S.F (rnd ξ S.α) J G D n =
      Polynomial.C (((S.dW D : 𝓞 K) : K)⁻¹) * toK (S.gW ξ J G D n) := by
  ext k
  rw [coeff_C_mul, toK, coeff_map, gW, coeff_polyOf, coeff_cellf, dW_coe]
  split_ifs with hk
  · simp only [cellc, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hs' : s < D := Finset.mem_range.mp hs
    rw [show algebraMap (𝓞 K) K S.b = (S.F.coeff 0 : K) * S.a⁻¹ from rfl]
    have hc : (S.F.coeff 0 : K) ≠ 0 := Int.cast_ne_zero.mpr S.hc0
    have e : (S.F.coeff 0 : K) ^ (s + 1) * (S.F.coeff 0 : K) ^ (D - 1 - s) =
        (S.F.coeff 0 : K) ^ D := by rw [← pow_add]; congr 1; omega
    calc S.a⁻¹ ^ (s + 1) * (us S.F (rnd ξ S.α) (J + k * G + s) : K)
        = ((S.F.coeff 0 : K) ^ D)⁻¹ * ((S.F.coeff 0 : K) ^ (s + 1) *
            (S.F.coeff 0 : K) ^ (D - 1 - s)) *
            (S.a⁻¹ ^ (s + 1) * (us S.F (rnd ξ S.α) (J + k * G + s) : K)) := by
          rw [e, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
      _ = _ := by ring
  · simp

lemma hdH_W (D : ℕ) : house ((S.dW D : 𝓞 K) : K) ≤ S.HdW D := by
  rw [dW_coe, house_pow, house_intCast, HdW]
  have h := S.abs_c0_le
  refine pow_le_pow_left₀ (by positivity) ?_ D
  push_cast; linarith

lemma house_zero' : house (0 : K) = 0 := by simp [house]

lemma hgH_W (ξ : ℝ) (J G D n i : ℕ) :
    house (((S.gW ξ J G D n).coeff i : 𝓞 K) : K) ≤ S.HgW D := by
  have hHs := S.Hs_pos
  have hBh := S.one_le_Bh
  have hT : 0 ≤ S.Bh ^ D * (S.Hs + 1) ^ (D + 1) := by positivity
  have hHg : (D : ℝ) * (S.Bh ^ D * (S.Hs + 1) ^ (D + 1)) ≤ S.HgW D := by
    rw [HgW]; nlinarith
  rw [gW, coeff_polyOf]
  split_ifs with hi
  · rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    refine (house_sum_le_sum_house _ _).trans (le_trans ?_ hHg)
    have hB : ∀ s ∈ Finset.range D, house (algebraMap (𝓞 K) K (S.b ^ (s + 1) *
        ((S.F.coeff 0 : ℤ) : 𝓞 K) ^ (D - 1 - s) *
        ((us S.F (rnd ξ S.α) (J + i * G + s) : ℤ) : 𝓞 K))) ≤
          S.Bh ^ D * (S.Hs + 1) ^ (D + 1) := by
      intro s hs
      have hs' : s + 1 ≤ D := Finset.mem_range.mp hs
      rw [map_mul, map_mul, map_pow, map_pow, map_intCast, map_intCast]
      refine (house_mul_le _ _).trans ?_
      have h1 : house ((algebraMap (𝓞 K) K S.b) ^ (s + 1)) ≤ S.Bh ^ D :=
        (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hBh hs'))
      have h2 : house ((S.F.coeff 0 : K) ^ (D - 1 - s)) ≤ (S.Hs + 1) ^ D := by
        rw [house_pow, house_intCast]
        have := S.abs_c0_le
        refine (pow_le_pow_left₀ (by positivity) (show ((|S.F.coeff 0| : ℤ) : ℝ) ≤ S.Hs + 1 by
          push_cast; linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have h3 : house ((us S.F (rnd ξ S.α) (J + i * G + s) : ℤ) : K) ≤ S.Hs + 1 := by
        rw [house_intCast]
        have := abs_us_le S.F S.hFα (ξ := ξ) (J + i * G + s)
        have := coeffSum_nonneg S.F
        push_cast; unfold Hs at hHs ⊢; linarith
      have h12 := (house_mul_le _ _).trans (mul_le_mul h1 h2 (house_nonneg _)
        (pow_nonneg (by linarith) _))
      calc house ((algebraMap (𝓞 K) K S.b) ^ (s + 1) * (S.F.coeff 0 : K) ^ (D - 1 - s)) *
            house ((us S.F (rnd ξ S.α) (J + i * G + s) : ℤ) : K)
          ≤ (S.Bh ^ D * (S.Hs + 1) ^ D) * (S.Hs + 1) :=
            mul_le_mul h12 h3 (house_nonneg _) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hB).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [RingOfIntegers.coe_eq_algebraMap, map_zero, house_zero']
    exact le_trans (by positivity) hHg

lemma one_le_HgW (D : ℕ) : 1 ≤ S.HgW D := by
  have := S.Hs_pos; have := S.one_le_Bh
  have h1 : 1 ≤ S.Bh ^ D := one_le_pow₀ S.one_le_Bh
  have h2 : 1 ≤ (S.Hs + 1) ^ (D + 1) := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  rw [HgW]
  have := one_le_mul_of_one_le_of_one_le h3 h1
  exact one_le_mul_of_one_le_of_one_le this h2

lemma one_le_HdW (D : ℕ) : 1 ≤ S.HdW D := one_le_pow₀ (by linarith [S.Hs_pos])

/-- The integrality data of the window. -/
def mkInt (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ S.α) (n G J D : ℕ) (hn : 1 ≤ n) (hDG : D ≤ G)
    (hdev : ∀ i < n, ∀ s, D ≤ s → s < G → ∀ k ≤ S.d,
      distZ (ξ * S.α ^ (J + i * G + s + k)) < 1 / S.Hs) :
    IntData (S.mkCore ξ hξ0 hξ n G J D hn hDG hdev) where
  g := S.gW ξ J G D n
  d := S.dW D
  Hg := S.HgW D
  Hd := S.HdW D
  hd := pow_ne_zero _ (Int.cast_ne_zero.mpr S.hc0)
  hHg := S.one_le_HgW D
  hHd := S.one_le_HdW D
  hgH := S.hgH_W ξ J G D n
  hdH := S.hdH_W D
  hf := S.hf_W ξ J G D n
  hgdeg := natDegree_polyOf _ hn

/-! ### Size constants are linear in `D + 1` -/

lemma log_le_succ (D : ℕ) : log ((D : ℝ) + 1) ≤ D + 1 := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by positivity); linarith

lemma ΛW_le (D : ℕ) : S.ΛW D ≤ S.κ * (D + 1) := by
  have hCz := S.Cz_nonneg
  have hBi := log_nonneg S.one_le_Bi
  have hBh := log_nonneg S.one_le_Bh
  have hH := log_nonneg (show (1 : ℝ) ≤ S.Hs + 1 by linarith [S.Hs_pos])
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have := log_le_succ D
  rw [ΛW, κ]
  nlinarith [mul_nonneg hCz hD, mul_nonneg hBi hD, mul_nonneg hBh hD, mul_nonneg hH hD]

lemma log_HgW_le (D : ℕ) : log (S.HgW D) ≤ S.κ * (D + 1) := by
  have hCz := S.Cz_nonneg
  have hBi := log_nonneg S.one_le_Bi
  have hBh := log_nonneg S.one_le_Bh
  have hH := log_nonneg (show (1 : ℝ) ≤ S.Hs + 1 by linarith [S.Hs_pos])
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have := log_le_succ D
  have := S.Hs_pos; have := S.one_le_Bh
  rw [HgW, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, κ]
  push_cast
  nlinarith [mul_nonneg hCz hD, mul_nonneg hBi hD, mul_nonneg hBh hD, mul_nonneg hH hD]

lemma log_HdW_le (D : ℕ) : log (S.HdW D) ≤ S.κ * (D + 1) := by
  have hCz := S.Cz_nonneg
  have hBi := log_nonneg S.one_le_Bi
  have hBh := log_nonneg S.one_le_Bh
  have hH := log_nonneg (show (1 : ℝ) ≤ S.Hs + 1 by linarith [S.Hs_pos])
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  rw [HdW, log_pow, κ]
  nlinarith [mul_nonneg hCz hD, mul_nonneg hBi hD, mul_nonneg hBh hD, mul_nonneg hH hD]

end RealSetup

end Astra.Fourier
