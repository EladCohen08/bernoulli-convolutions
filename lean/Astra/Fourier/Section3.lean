import Astra.Fourier.Window

/-!
# Section 3: many deviations in every window (case `M > α²`)

* `dirichlet_int`: simultaneous Dirichlet approximation by pigeonhole — for positions
  `p_t` (`t ∈ T`), some `1 ≤ k ≤ A^{|T|}` has `A |k p_t - q_t L| < L` for all `t`.
* `cell_of_approx`: with `k' = M k`, `G = ⌊L/k'⌋`, every position is
  `p - G + w = Q G + r` with `d ≤ r < D` (`w = E + d`, `D = 2E + d + 1`).
* `window_count`: a window `[s, s + L + d)` with `s = ⌊ρ' L⌋` contains at least `c log L`
  deviations.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

/-- Simultaneous Dirichlet approximation for integer positions. -/
lemma dirichlet_int (T : Finset ℕ) (p : ℕ → ℕ) {L A : ℕ} (hL : 0 < L) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ A ^ T.card ∧
      ∀ t ∈ T, ∃ q : ℤ, (A : ℤ) * |(k : ℤ) * p t - q * L| < L := by
  classical
  let f : ℕ → (T → Fin A) := fun k t =>
    ⟨A * ((k * p t) % L) / L, by
      rw [Nat.div_lt_iff_lt_mul hL]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hL) hA⟩
  have hcard : (Finset.univ : Finset (T → Fin A)).card < (Finset.range (A ^ T.card + 1)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Finset.card_range]
    omega
  obtain ⟨k1, hk1, k2, hk2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun _ _ => Finset.mem_univ _)
  have hk1' := Finset.mem_range.mp hk1
  have hk2' := Finset.mem_range.mp hk2
  -- the core estimate for an ordered pair
  have key : ∀ a b : ℕ, a < b → f a = f b → ∀ t ∈ T,
      ∃ q : ℤ, (A : ℤ) * |((b - a : ℕ) : ℤ) * p t - q * L| < L := by
    intro a b hab hf t ht
    have h := congrFun hf ⟨t, ht⟩
    simp only [f, Fin.mk.injEq] at h
    set ra := (a * p t) % L
    set rb := (b * p t) % L
    have hra : ra < L := Nat.mod_lt _ hL
    have hrb : rb < L := Nat.mod_lt _ hL
    have ea := Nat.div_add_mod (a * p t) L
    have eb := Nat.div_add_mod (b * p t) L
    set Q := A * ra / L
    have e1 : L * Q + (A * ra) % L = A * ra := Nat.div_add_mod (A * ra) L
    have e2 := Nat.div_add_mod (A * rb) L
    rw [← h] at e2
    have m1 := Nat.mod_lt (A * ra) hL
    have m2 := Nat.mod_lt (A * rb) hL
    refine ⟨((b * p t / L : ℕ) : ℤ) - ((a * p t / L : ℕ) : ℤ), ?_⟩
    have hdiff : ((b - a : ℕ) : ℤ) * p t - (((b * p t / L : ℕ) : ℤ) - ((a * p t / L : ℕ) : ℤ)) * L
        = (rb : ℤ) - ra := by
      have : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := by push_cast [hab.le]; ring
      rw [this]
      have ea' : (L : ℤ) * ((a * p t / L : ℕ) : ℤ) + (ra : ℤ) = (a : ℤ) * p t := by
        exact_mod_cast ea
      have eb' : (L : ℤ) * ((b * p t / L : ℕ) : ℤ) + (rb : ℤ) = (b : ℤ) * p t := by
        exact_mod_cast eb
      linear_combination ea' - eb'
    rw [hdiff]
    have e1' : (L : ℤ) * Q + ((A * ra) % L : ℕ) = A * ra := by exact_mod_cast e1
    have e2' : (L : ℤ) * Q + ((A * rb) % L : ℕ) = A * rb := by exact_mod_cast e2
    have m1' : (((A * ra) % L : ℕ) : ℤ) < L := by exact_mod_cast m1
    have m2' : (((A * rb) % L : ℕ) : ℤ) < L := by exact_mod_cast m2
    have h0 : (0 : ℤ) ≤ (((A * ra) % L : ℕ) : ℤ) := Nat.cast_nonneg _
    have h0' : (0 : ℤ) ≤ (((A * rb) % L : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [← abs_of_nonneg (show (0 : ℤ) ≤ A by positivity), ← abs_mul, abs_lt]
    constructor <;> nlinarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨k2 - k1, by omega, by omega, key k1 k2 h heq⟩
  · exact ⟨k1 - k2, by omega, by omega, key k2 k1 h heq.symm⟩

lemma q_bounds {A k L p q : ℤ} (hA : 1 ≤ A) (hk : 1 ≤ k) (hL : 0 < L) (hp0 : 0 ≤ p)
    (hpL : p ≤ 2 * L - 1) (hq : A * |k * p - q * L| < L) : 0 ≤ q ∧ q ≤ 2 * k := by
  have h1 : |k * p - q * L| < L := lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hA) hq
  rw [abs_lt] at h1
  have hkp : 0 ≤ k * p := mul_nonneg (by linarith) hp0
  have hkp2 : k * p ≤ k * (2 * L - 1) := mul_le_mul_of_nonneg_left hpL (by linarith)
  constructor
  · by_contra h
    push Not at h
    have : q * L ≤ -1 * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
    linarith
  · by_contra h
    push Not at h
    have : (2 * k + 1) * L ≤ q * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
    nlinarith

lemma err_bound {A M k L G ρ0 E0 r0 p q : ℤ} (hA : 1 ≤ A) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hLz : M * k * G + ρ0 = L) (hρ0 : 0 ≤ ρ0) (hρ : ρ0 < M * k)
    (hEz : A * E0 + r0 = M * (G + 1)) (hr0 : r0 < A) (hq0 : 0 ≤ q) (hq1 : q ≤ 2 * k)
    (hq : A * |k * p - q * L| < L) :
    |p - M * q * G| < E0 + 2 * (M * k) + 1 := by
  set K' := M * k with hK'
  have hK'0 : 0 < K' := by rw [hK']; nlinarith
  set η := k * p - q * L with hη
  set e := p - M * q * G with he
  have hke : K' * e = M * η + M * q * ρ0 := by
    rw [he, hη, hK', ← hLz]; ring
  have hAη : |A * η| < L := by rw [abs_mul, abs_of_nonneg (by linarith)]; exact hq
  rw [abs_lt] at hAη
  have hML : M * L < M * (K' * (G + 1)) := by
    apply mul_lt_mul_of_pos_left _ (by linarith); rw [← hLz]; linarith
  have hMη1 : M * (A * η) < M * L := mul_lt_mul_of_pos_left hAη.2 (by linarith)
  have hMη2 : -(M * L) < M * (A * η) := by
    have := mul_lt_mul_of_pos_left hAη.1 (show 0 < M by linarith); linarith
  have hqρ : q * ρ0 ≤ (2 * k) * K' :=
    mul_le_mul hq1 hρ.le hρ0 (by linarith)
  have hAMqρ : A * (M * (q * ρ0)) ≤ A * (M * ((2 * k) * K')) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact mul_le_mul_of_nonneg_left hqρ (by linarith)
  have hAMqρ0 : 0 ≤ A * (M * (q * ρ0)) := by
    apply mul_nonneg (by linarith); exact mul_nonneg (by linarith) (mul_nonneg hq0 hρ0)
  have hAKe : A * (K' * e) = M * (A * η) + A * (M * (q * ρ0)) := by rw [hke]; ring
  have hup : K' * (A * e) < K' * (M * (G + 1) + 2 * A * K') := by
    have : A * (M * ((2 * k) * K')) = K' * (2 * A * K') := by rw [hK']; ring
    nlinarith
  have hlo : K' * (-(M * (G + 1) + 2 * A * K')) < K' * (A * e) := by
    have : M * (K' * (G + 1)) = K' * (M * (G + 1)) := by ring
    nlinarith
  have h1 := lt_of_mul_lt_mul_left hup hK'0.le
  have h2 := lt_of_mul_lt_mul_left hlo hK'0.le
  have hAE : M * (G + 1) + 2 * A * K' < A * (E0 + 2 * K' + 1) := by nlinarith
  rw [abs_lt]
  constructor
  · by_contra hc; push Not at hc
    have : A * e ≤ A * (-(E0 + 2 * K' + 1)) := mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  · by_contra hc; push Not at hc
    have : A * (E0 + 2 * K' + 1) ≤ A * e := mul_le_mul_of_nonneg_left hc (by linarith)
    linarith

/-- Positions approximated as in `dirichlet_int` land in the cell heads. -/
lemma cell_of_approx {L d M A k p G E : ℕ} {q : ℤ} (hL : 0 < L) (hA : 0 < A) (hM : 0 < M)
    (hk : 1 ≤ k) (hdL : d ≤ L) (hp : p < L + d)
    (hq : (A : ℤ) * |(k : ℤ) * p - q * L| < L) (hG : G = L / (M * k))
    (hE : E = M * (G + 1) / A + 2 * (M * k) + 1) :
    ∃ Q r : ℤ, (p : ℤ) - G + (E + d) = Q * G + r ∧ (d : ℤ) < r ∧ r < 2 * E + d := by
  have hk' : 0 < M * k := Nat.mul_pos hM hk
  have hLd := Nat.div_add_mod L (M * k)
  rw [← hG] at hLd
  have hρ := Nat.mod_lt L hk'
  have hEd := Nat.div_add_mod (M * (G + 1)) A
  have hEm := Nat.mod_lt (M * (G + 1)) hA
  have hLz : (M : ℤ) * k * G + ((L % (M * k) : ℕ) : ℤ) = L := by
    have := congrArg (Nat.cast : ℕ → ℤ) hLd
    simp only [Nat.cast_add, Nat.cast_mul] at this; linarith
  have hρz : ((L % (M * k) : ℕ) : ℤ) < M * k := by exact_mod_cast hρ
  have hEz : (A : ℤ) * ((M * (G + 1) / A : ℕ) : ℤ) + ((M * (G + 1) % A : ℕ) : ℤ) =
      M * (G + 1) := by exact_mod_cast hEd
  have hEmz : ((M * (G + 1) % A : ℕ) : ℤ) < A := by exact_mod_cast hEm
  have hpL : (p : ℤ) ≤ 2 * L - 1 := by omega
  obtain ⟨hq0, hq1⟩ := q_bounds (A := A) (k := k) (L := L) (p := p) (q := q)
    (by exact_mod_cast hA) (by exact_mod_cast hk) (by exact_mod_cast hL) (Nat.cast_nonneg _)
    hpL hq
  have herr := err_bound (by exact_mod_cast hA) (by exact_mod_cast hM) (by exact_mod_cast hk)
    hLz (Nat.cast_nonneg _) hρz hEz hEmz hq0 hq1 hq
  have hEz' : (E : ℤ) = ((M * (G + 1) / A : ℕ) : ℤ) + 2 * (M * k) + 1 := by
    rw [hE]; push_cast; ring
  rw [← hEz', abs_lt] at herr
  refine ⟨M * q - 1, (p : ℤ) - M * q * G + E + d, by ring, by linarith, by linarith⟩

/-- Cells avoid all marked positions. -/
lemma hdev_of_cells {P : ℕ → Prop} {s L d n G J D E w : ℕ}
    (hJ : J + w = s + G) (hw : w = E + d) (hD : D = 2 * E + d + 1) (hreg : J + n * G ≤ s + L)
    (hcell : ∀ t, s ≤ t → t < s + L + d → P t → ∃ Q r : ℤ,
      ((t - s : ℕ) : ℤ) - G + (E + d) = Q * G + r ∧ (d : ℤ) < r ∧ r < 2 * E + d) :
    ∀ i < n, ∀ s', D ≤ s' → s' < G → ∀ k ≤ d, ¬ P (J + i * G + s' + k) := by
  intro i hi s' h1 h2 k hk hP
  have hwG : w ≤ G := by omega
  have hJs : s ≤ J := by omega
  have hiG : i * G + G ≤ n * G := by
    have := Nat.mul_le_mul_right G (show i + 1 ≤ n by omega); linarith [this]
  obtain ⟨Q, r, he, hr1, hr2⟩ := hcell (J + i * G + s' + k) (by omega) (by omega) hP
  have hcast : (((J + i * G + s' + k) - s : ℕ) : ℤ) = (J : ℤ) + i * G + s' + k - s := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at he
  have hJz : (J : ℤ) + w = s + G := by exact_mod_cast hJ
  have hwz : (w : ℤ) = E + d := by exact_mod_cast hw
  have hDz : (D : ℤ) = 2 * E + d + 1 := by exact_mod_cast hD
  have h1z : (D : ℤ) ≤ s' := by exact_mod_cast h1
  have h2z : (s' : ℤ) < G := by exact_mod_cast h2
  have hkz : (k : ℤ) ≤ d := by exact_mod_cast hk
  have key : ((i : ℤ) - Q) * G = r - s' - k := by linear_combination he - hJz + hwz
  have hlo : -(G : ℤ) < ((i : ℤ) - Q) * G := by rw [key]; linarith
  have hhi : ((i : ℤ) - Q) * G < 0 := by rw [key]; linarith
  rcases le_or_gt ((i : ℤ) - Q) (-1) with h | h
  · have : ((i : ℤ) - Q) * G ≤ -1 * G := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
    linarith
  · have : (0 : ℤ) * G ≤ ((i : ℤ) - Q) * G := mul_le_mul_of_nonneg_right (by linarith)
      (Nat.cast_nonneg _)
    linarith

end Astra.Fourier
