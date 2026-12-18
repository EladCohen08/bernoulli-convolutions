import Renyi.FiNormalized

/-! # Individual digit words on a fibre and real powers of their probabilities -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

def normalizer (A : Alphabet α) (q : ℝ) := ∑ i, A.p i ^ q

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma normalizer_pos (A : Alphabet α) (q : ℝ) : 0 < normalizer A q :=
  sum_pos (fun i _ => rpow_pos_of_pos (A.pos i) q) ⟨A.left,mem_univ _⟩

/-- Raise each letter probability to a real power, then normalize. -/
def escort (A : Alphabet α) (q : ℝ) : Alphabet α where
  p i := (A.p i)^q / normalizer A q
  pos i := div_pos (rpow_pos_of_pos (A.pos i) _) (normalizer_pos A _)
  total := by rw [← sum_div]; exact div_self (normalizer_pos A q).ne'
  d := A.d
  lo := A.lo
  hi := A.hi
  left := A.left
  right := A.right
  zero := A.zero
  one := A.one

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma zero_formula (A : Alphabet α) (l : ℝ) :
    Low.rates A l 0 = ⨅ n : ℕ, log ((atoms A l (n+1)).card:ℝ) / ((n:ℝ)+1) := by
  simp [Low.rates,Renyi.h,Renyi.H,Renyi.Z]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma escort_zero (A : Alphabet α) (l q : ℝ) :
    Low.rates (escort A q) l 0 = Low.rates A l 0 := by
  rw [zero_formula,zero_formula]
  rfl

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma escort_mass (A : Alphabet α) (q : ℝ) (w : Word α n) :
    normalizer A q ^ n * (Many.letters (escort A q) n).wt w =
      (Many.letters A n).wt w ^ q := by
  change normalizer A q ^ n * (∏ i, ((A.p (w i))^q / normalizer A q)) =
    (∏ i, A.p (w i))^q
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (pow_ne_zero n (normalizer_pos A _).ne')]
  exact Real.finsetProd_rpow _ (fun i => A.p (w i)) (fun i _ => (A.pos _).le) q

/-- In this set different words with equal value count separately. -/
def words (A : Alphabet α) (l : ℝ) (n : ℕ) (x : ℝ) :=
  univ.filter (fun w : Word α n => x ∈ branch (law A l).support (l^n) (val A n l w))

def wordZ (A : Alphabet α) (l q : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ w ∈ words A l n x, (Many.letters A n).wt w ^ q

def wordExponent (A : Alphabet α) (l q x : ℝ) (n : ℕ) := log (wordZ A l q n x)/n

/-- Exact finite identity, even when the observation is many-to-one. -/
lemma word_identity (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (q : ℝ) (n : ℕ) (x : ℝ) :
    wordZ A l q n x = normalizer A q ^ n * Z (escort A q) l 1 n x := by
  let K := (law A l).support
  let f (v : ℝ) := if x ∈ branch K (l^n) v then (1:ℝ) else 0
  have he : (law (escort A q) l).support = K := common_support rfl hl hu
  have h := Renyi.grouped (escort A q) l n f
  simp only [f,mul_ite,mul_one,mul_zero,← sum_filter] at h
  simp only [Z,prefixes,compatible,he,rpow_one]
  rw [h,mul_sum,wordZ,words]
  refine sum_congr rfl fun w _ => ?_
  exact (escort_mass A q w).symm

end
end Astra.Fibres
