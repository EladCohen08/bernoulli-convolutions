import Renyi.SqTree
import Renyi.SqPack

/-!
# A summable bound for overlaps between unlikely transitions

Use the conditional reciprocal probability as a budget. A telescoping
kernel controls both rows and columns. This avoids any unbounded sum
over transition probabilities in the formal argument.
-/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

def rem (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
def toll (j i : ℕ) := rem (i-j) - rem (i+1-j)

lemma rem_le_one (i : ℕ) : rem i ≤ 1 := inv_le_one_of_one_le₀ (by simp)
lemma rem_nonneg (i : ℕ) : 0 ≤ rem i := by unfold rem; positivity
lemma toll_nonneg (j i : ℕ) : 0 ≤ toll j i := by
  unfold toll rem
  apply sub_nonneg.mpr
  exact (inv_anti₀ (by positivity) (by gcongr; omega))
lemma toll_zero {i j : ℕ} (h : i < j) : toll j i = 0 := by
  simp [toll,Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h.le]

lemma toll_row (j n : ℕ) : ∑ i ∈ range n, toll j i ≤ 1 := by
  unfold toll
  rw [sum_range_sub' (fun i => rem (i-j))]
  exact (sub_le_self _ (rem_nonneg _)).trans (rem_le_one _)

lemma toll_col (i n : ℕ) : ∑ j ∈ range n, toll j i ≤ 1 := by
  have he (j : ℕ) : toll j i = rem (i+1-(j+1))-rem (i+1-j) := by simp [toll]
  simp_rw [he]
  rw [sum_range_sub (fun j => rem (i+1-j))]
  exact (sub_le_self _ (rem_nonneg _)).trans (rem_le_one _)

lemma toll_lower {i j R : ℕ} (hr : 1 ≤ R) (hij : j ≤ i) (hi : i ≤ j+R) :
    1 ≤ toll j i * (6 * (R:ℝ)^2) := by
  have he : i + 1 - j = (i-j)+1 := by omega
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hd : ((i-j:ℕ):ℝ) ≤ R := by exact_mod_cast (show i-j ≤ R by omega)
  unfold toll rem
  rw [he,Nat.cast_add,Nat.cast_one]
  set d : ℝ := ↑(i-j)
  have hd0 : 0 ≤ d := by positivity
  rw [show (d+1)⁻¹ - (d+1+1)⁻¹ = ((d+1)*(d+1+1))⁻¹ by field_simp; ring,
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul (show d+1 ≤ 2*R by linarith)
    (show d+1+1 ≤ 3*R by linarith) (by linarith : 0 ≤ d+1+1)
      (by positivity : (0:ℝ) ≤ 2*R)]

def sev (B : ℕ) (g : ℝ) := ⌊g / (64 * log B)⌋₊
def marked (S s : ℕ) : ℝ := if S ≤ s then (s:ℝ) else 0

lemma marked_nn (S s : ℕ) : 0 ≤ marked S s := by unfold marked; split <;> simp
lemma rad_gt {B : ℕ} (hb : 4 ≤ B) (s : ℕ) : s < rad B s := by
  have hh : s < 2^s := Nat.lt_two_pow_self
  exact hh.trans_le ((Nat.pow_le_pow_left (show 2 ≤ B by omega) s).trans
    (Nat.pow_le_pow_right (by omega) (by omega : s ≤ 4*s)))

lemma price_ge {B : ℕ} (hb : 4 ≤ B) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ((rad B (sev B (-log p)) : ℕ):ℝ)^16 ≤ p⁻¹ := by
  have hB : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hn : 0 ≤ -log p := neg_nonneg.mpr (log_nonpos hp.le hp')
  have hB' : 0 < log B := log_pos hB
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 64 * log B)).mp
    (Nat.floor_le (show 0 ≤ -log p / (64 * log B) by positivity))
  unfold rad sev
  rw [Nat.cast_pow,← Real.log_le_log_iff (by positivity) (by positivity),
    log_pow,log_pow,log_inv,Nat.cast_mul]
  push_cast
  linarith only [h]

lemma gain_le {B S : ℕ} (hb : 4 ≤ B) (hs : 1 ≤ S) {g : ℝ} :
    flag (64 * log B * S ≤ g) * g ≤ 128 * log B * marked S (sev B g) := by
  have h : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  by_cases h1 : 64 * log B * S ≤ g
  · have h2 := (le_div_iff₀ (by positivity : (0:ℝ) < 64 * log B)).mpr
      (show (S:ℝ) * (64 * log B) ≤ g by linarith)
    have h3 := Nat.le_floor h2
    have h4 := (div_lt_iff₀ (by positivity : (0:ℝ) < 64 * log B)).mp
      (Nat.lt_floor_add_one (g / (64 * log B)))
    have h5 : (1:ℝ) ≤ (sev B g:ℝ) := by exact_mod_cast hs.trans h3
    rw [flag_true h1,one_mul,marked,ite_eq_left (show S ≤ sev B g from h3)]
    unfold sev at h5 ⊢
    nlinarith only [h4,mul_le_mul_of_nonneg_left h5 h.le]
  rw [flag_false h1,zero_mul]
  exact mul_nonneg (by positivity) (marked_nn _ _)

lemma toll_price {B s t j i : ℕ} (hb : 4 ≤ B)
    (hji : j ≤ i) (hi : i ≤ j + rad B s) (hst : s ≤ 4*t)
    {p : ℝ} (hp : (rad B t : ℝ)^16 ≤ p) :
    6 * (s:ℝ)^2 ≤ toll j i * (36 * p) := by
  let R := rad B s
  have hs : s < R := rad_gt hb s
  have hh := toll_lower (show 1 ≤ R by omega) hji hi
  have hr : (R:ℝ)^4 ≤ p := by
    apply le_trans _ hp
    exact_mod_cast (show R^4 ≤ rad B t ^ 16 by
      unfold R rad
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (s:ℝ) ≤ R := by exact_mod_cast hs.le
  calc
    _ ≤ 6 * (R:ℝ)^2 := by gcongr
    _ ≤ 6 * (R:ℝ)^2 * (toll j i * (6*(R:ℝ)^2)) :=
      le_mul_of_one_le_right (by positivity) hh
    _ = toll j i * (36 * (R:ℝ)^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) (toll_nonneg _ _)

lemma pay_toll {B s t j i : ℕ} (hb : 4 ≤ B)
    (hji : j ≤ i) (hi : i ≤ j + rad B s) (hst : s ≤ 4*t)
    {p D : ℝ} (hp : (rad B t : ℝ)^16 ≤ p) (hd : 6 * D ≤ s) :
    D * s ≤ toll j i * p := by
  have h := toll_price hb hji hi hst hp
  linarith only [h,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg s : (0:ℝ) ≤ s)]

def events (B S n : ℕ) (s : ℕ → ℕ) :=
  (range n).filter fun j => S ≤ s j ∧ j + rad B (s j) < n ∧
    ∀ i, Hit B s j i → 4 * s i ≤ s j

lemma event_mem {B S n j : ℕ} {s : ℕ → ℕ} (hj : j ∈ events B S n s) :
    j < n ∧ S ≤ s j ∧ j + rad B (s j) < n ∧ ∀ i, Hit B s j i → 4 * s i ≤ s j :=
  ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

lemma events_proper {B S : ℕ} (hb : 4 ≤ B) (hs : 2 ≤ S) (n : ℕ) (s : ℕ → ℕ) :
    Proper B s (events B S n s) where
  base := hb
  high := fun _ hj => hs.trans (event_mem hj).2.1
  nested := fun _ hj _ _ => (event_mem hj).2.2.2 _

end
end Astra.Square
