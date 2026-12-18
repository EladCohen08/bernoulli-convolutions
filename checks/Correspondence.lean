import Audit

/-!
A reading check for manuscripts 01 and 05. This file is outside the proof
manifest. None of the research modules imports it. We expose the two-sample
collision probability, the random series, the finite prefix counts, and the
order of weighting and grouping directly. The only purpose of the proofs
in this file is to match these statements to the archived declarations.
-/
open Finset Real Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace Reading

/-- For an algebraic real b > 1, exclude exactly the case of a monic
irreducible integer polynomial whose other roots lie in the closed disk. -/
def gap (b : ℝ) : Prop :=
  ¬ ∃ P : Polynomial ℤ, Irreducible P ∧ (b : ℂ) ∈ P.aroots ℂ ∧ P.Monic ∧
    ∀ z ∈ P.aroots ℂ, z ≠ (b : ℂ) → ‖z‖ ≤ 1

variable {β l : ℝ}
private theorem excludes (hg : gap β) : ¬ Astra.IsPisot β ∧ ¬ Astra.IsSalem β := by
  constructor
  · rintro ⟨_,P,hi,hr,hm,hd⟩
    exact hg ⟨P,hi,hr,hm,fun z hz he => (hd z hz he).le⟩
  · rintro ⟨_,P,hi,hr,hm,hd,_⟩
    exact hg ⟨P,hi,hr,hm,hd⟩

section Sums
variable {α : Type} [Fintype α] [MeasurableSpace α]
    (p : Measure α) (d : α → ℝ) (r : ℝ)

def partialValue {n : ℕ} (u : Fin n → α) := ∑ j : Fin n, r^(j : ℕ) * d (u j)
def chance {n : ℕ} (u : Fin n → α) := ∏ j, p.real {u j}

def information (n : ℕ) : ℝ :=
  ∑ u : Fin n → α, chance p u *
    -log (∑ w : Fin n → α, if partialValue d r w = partialValue d r u then chance p w else 0)

/-- Two independent words are sampled *before* the equality test. -/
def coincidence (n : ℕ) : ℝ :=
  ∑ u : Fin n → α, ∑ w : Fin n → α,
    if partialValue d r w = partialValue d r u then chance p u * chance p w else 0

def shannonRate : ℝ := ⨅ n : ℕ, information p d r (n+1) / ((n : ℝ) + 1)
def squareRate : ℝ := ⨅ n : ℕ, -log (coincidence p d r (n+1)) / ((n : ℝ) + 1)

def infiniteLaw [IsProbabilityMeasure p] : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => p)).map (fun ω : ℕ → α => ∑' j : ℕ, r^j * d (ω j))

open Astra.RandomSeries in
private theorem entropy_one (n : ℕ) : entropy p d r 1 n = information p d r n := by
  rw [entropy, ite_eq_right ENNReal.one_ne_top, ite_eq_left rfl]
  rfl

open Astra.RandomSeries in
private theorem entropy_two (n : ℕ) : entropy p d r 2 n = -log (coincidence p d r n) := by
  have h : coincidence p d r n =
      ∑ u : Fin n → α, weight p u * atom p d r u := by
    unfold coincidence atom
    simp only [mul_sum, mul_ite, mul_zero]
    rfl
  rw [h,entropy]
  norm_num [blockEntropy]

/-- Signed ratios, repeated letters and zero probabilities are allowed.
Both limit statements are included, so using infima cannot change the test. -/
theorem densityTests [MeasurableSingletonClass α] [IsProbabilityMeasure p]
    (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β) (hg : gap β) :
    Tendsto (fun n : ℕ => information p d l n / n) atTop (𝓝 (shannonRate p d l)) ∧
    Tendsto (fun n : ℕ => -log (coincidence p d l n) / n) atTop (𝓝 (squareRate p d l)) ∧
    (infiniteLaw p d l ≪ volume ↔ log β < shannonRate p d l) ∧
    (Measure.MutuallySingular (infiniteLaw p d l) volume ↔ shannonRate p d l ≤ log β) ∧
    ((infiniteLaw p d l ≪ volume ∧
       MemLp (fun x => ((infiniteLaw p d l).rnDeriv volume x).toReal) 2 volume) ↔
       log β < squareRate p d l) := by
  obtain ⟨hp, hs⟩ := excludes hg
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have h := Astra.RandomSeries.spectrum p d hn (hl.trans_lt (inv_lt_one_of_one_lt₀ hb))
  have h1 := (h 1).1
  have h2 := (h 2).1
  have hac := Astra.RandomSeries.absolute_continuity p d hl hb ha hp hs
  have hsing := Astra.RandomSeries.singularity p d hl hb ha hp hs
  have hsquare := Astra.RandomSeries.square_integrability p d hl hb ha hp hs
  simp only [Astra.RandomSeries.profile, entropy_one, entropy_two] at h1 h2 hac hsing hsquare
  refine ⟨h1,h2,hac,hsing,?_⟩
  rw [Astra.Renyi.HasDensityIn, show ENNReal.ofReal 2 = 2 by norm_num] at hsquare
  exact hsquare
end Sums

section Binary
def active (b : ℝ) (n : ℕ) (x : ℝ) :=
  univ.filter (fun w : Fin n → Bool => ∃ ω : ℕ → Bool, (fun j : Fin n => ω j) = w ∧
    (∑' j : ℕ, (b⁻¹)^(j+1) * (if ω j then (1:ℝ) else 0)) = x)

def binaryValue (b : ℝ) (n : ℕ) (w : Fin n → Bool) :=
  ∑ i : Fin n, (b⁻¹)^((i:ℕ)+1) * (if w i then (1:ℝ) else 0)

def positions (b : ℝ) (n : ℕ) (x : ℝ) := (active b n x).image (binaryValue b n)

/-- Distinct and repeated counts use precisely the same words and the
same point. The base is written explicitly, in the convention starting at j = 1. -/
theorem twoCounts :
    let b : ℝ := √((1+√5)/2)
    0 < log b ∧ log b < log (2/b) ∧
    ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1/(b-1))),
      Tendsto (fun n : ℕ => log ((positions b n x).card : ℝ) / n) atTop (𝓝 (log b)) ∧
      Tendsto (fun n : ℕ => log ((active b n x).card : ℝ) / n) atTop (𝓝 (log (2/b))) :=
  Astra.Fibres.TestCase.two_rates.2
def allPositions (b : ℝ) (n : ℕ) :=
  (univ : Finset (Fin n → Bool)).image (binaryValue b n)

/-- Every word has probability (1/2)^n. Information is computed only
after all word probabilities for the same sum have been combined. -/
def fairInformation (b : ℝ) (n : ℕ) : ℝ :=
  ∑ u : Fin n → Bool, (1/2 : ℝ)^n * -log
    (∑ v : Fin n → Bool, if binaryValue b n v = binaryValue b n u then (1/2 : ℝ)^n else 0)

open Astra.Fibres in
private theorem allPositions_eq (hb : 1 < β) (n : ℕ) :
    ((allPositions β n).card : ℝ) = population fair β⁻¹ n := by
  have he : binaryValue β n = (fun v => β⁻¹ * v) ∘ Astra.Many.val fair n β⁻¹ :=
    funext (beta_value β)
  rw [allPositions,he,← image_image,card_image_of_injective _ (mul_right_injective₀
    (by positivity : β⁻¹ ≠ 0))]
  rfl

open Astra.Fibres in
private theorem fairInformation_eq (hb : 1 < β) (n : ℕ) :
    fairInformation β n = Astra.Many.entropy fair β⁻¹ n := by
  have hw : (Astra.Many.letters fair n).wt = fun _ => (1/2 : ℝ)^n := by
    have hw' (i : Bool) : fair.p i = 1/2 := by
      cases i <;> norm_num [fair,Astra.Renyi.binary,Astra.Density.wt]
    funext u
    change (∏ i, fair.p (u i)) = _
    simp [hw']
  rw [Astra.Many.entropy, hw]
  symm
  apply Astra.Overlap.observed_congr _ _ (binaryValue β n)
  intro u v
  change _ ↔ betaValue β n u = betaValue β n v
  rw [beta_value,beta_value,mul_right_inj' (by positivity : β⁻¹ ≠ 0)]

open Astra.Fibres in
/-- A collision refers to two actual finite binary words with the same
sum. The same pair of exponential rates works for almost every x. -/
theorem multiplicity (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β) (hg : gap β) :
    ∃ h₀ h₁ η γ : ℝ,
      Tendsto (fun n : ℕ => log ((allPositions β n).card : ℝ) / n) atTop (𝓝 h₀) ∧
      Tendsto (fun n : ℕ => fairInformation β n / n) atTop (𝓝 h₁) ∧
      η = h₀ - log β ∧ 0 < η ∧ η ≤ γ ∧ γ ≤ log (2/β) ∧
      (γ = log (2/β) ↔ log β ≤ h₁) ∧
      (η < γ ↔ ∃ n : ℕ, ∃ u v : Fin n → Bool, u ≠ v ∧ binaryValue β n u = binaryValue β n v) ∧
      ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1/(β-1))),
        Tendsto (fun n : ℕ => log ((positions β n x).card : ℝ) / n) atTop (𝓝 η) ∧
        Tendsto (fun n : ℕ => log ((active β n x).card : ℝ) / n) atTop (𝓝 γ) := by
  obtain ⟨hp, hs⟩ := excludes hg
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := beta_counts hb hu ha hp hs
  refine ⟨imageEntropy β, fairEntropy β, imageEntropy β - log β, expansionRate β,
    ?_, ?_, rfl, h₁,h₂,h₃,h₄,?_,h₅⟩
  · simp only [allPositions_eq hb]
    exact population_limit fair β⁻¹
  · simp only [fairInformation_eq hb]
    exact Astra.Many.entropy_limit fair β⁻¹
  rw [beta_gain hb hu ha hp hs]
  have hv {n : ℕ} (w : Fin n → Bool) :
      binaryValue β n w = β⁻¹ * Astra.Many.val fair n β⁻¹ w := beta_value β w
  constructor
  · intro hc
    obtain ⟨n,u,v,hne,he⟩ := fair_collision hc
    exact ⟨n,u,v,hne,by rw [hv,hv,he]⟩
  · rintro ⟨n,u,v,hne,he⟩ hd
    rw [hv,hv] at he
    have hi : Function.Injective (Astra.Many.val fair n β⁻¹) :=
      Astra.Overlap.value_injective hd n
    exact hne (hi (mul_left_cancel₀ (by positivity : β⁻¹ ≠ 0) he))
end Binary

section Weighted
variable {α : Type} [Fintype α] (A : Astra.Many.Alphabet α) (r : ℝ)

/-- The alphabet record contains the probabilities and digits, the two
endpoints 0 and 1, and proofs of normalization and positivity. -/
def allValues (d : α → ℝ) (r : ℝ) (n : ℕ) :=
  (univ : Finset (Fin n → α)).image (partialValue d r)
def totalAt (w : α → ℝ) (d : α → ℝ) (r : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑ u : Fin n → α, if partialValue d r u = v then ∏ i, w (u i) else 0

def pressuresAt (w : α → ℝ) (d : α → ℝ) (r t : ℝ) (n : ℕ) : ℝ :=
  log (∑ v ∈ allValues d r n, totalAt w d r n v ^ t) / n
def F (w : α → ℝ) (d : α → ℝ) (r t : ℝ) := limUnder atTop (pressuresAt w d r t)
def G (w : α → ℝ) (d : α → ℝ) (r χ q : ℝ) :=
  ⨅ t : Set.Ioc (0:ℝ) 1, (F w d r (q*t.val) - χ)/t.val
def tilted (w : α → ℝ) (q : ℝ) (i : α) := w i ^ q / ∑ j, w j ^ q
def K (d : α → ℝ) (r : ℝ) :=
  Set.range (fun ω : ℕ → α => ∑' j : ℕ, r^j * d (ω j))

def extendible (d : α → ℝ) (r : ℝ) (n : ℕ) (x : ℝ) :=
  univ.filter (fun w : Fin n → α => ∃ ω : ℕ → α, (fun i : Fin n => ω i) = w ∧
    (∑' j : ℕ, r^j * d (ω j)) = x)

open Astra Astra.Fibres Astra.Multifractal

private theorem exactLimit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (pressuresAt A.p A.d r t) atTop (𝓝 (freeEnergy A r t)) := by
  have h := freeBlock_limit A r t ht
  simp only [freeBlock, Orders.exact_en] at h
  exact h

theorem limitExists {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (pressuresAt A.p A.d r t) atTop (𝓝 (F A.p A.d r t)) := by
  have h := exactLimit A r ht
  rw [F,h.limUnder_eq]
  exact h

private theorem infimum (χ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    G A.p A.d r χ q = growth A r χ q := by
  unfold G growth optimum
  apply iInf_congr
  intro t
  rw [F,(exactLimit A r (mul_nonneg hq t.prop.1.le)).limUnder_eq]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem words_match (hn : l ≠ 0) (hu : |l| < 1) (n : ℕ) (x : ℝ) :
    extendible A.d l n x = words A l n x := by
  ext w
  rw [extendible,mem_filter,and_iff_right (mem_univ _),word_iff hn hu]
  rfl

/-- Almost every point for length, then *all* permitted orders. The
first sum merges probabilities by value, the second keeps all words.
The right-hand sides use only probabilities, digits and the ratio. -/
theorem weighted (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hg : gap β) (hh : log β < F A.p A.d l 0) :
    0 < volume (K A.d l) ∧
    ∀ᵐ x ∂volume.restrict (K A.d l),
      (∀ q : ℝ, 0 ≤ q →
        Tendsto (fun n : ℕ => log (∑ v ∈ (extendible A.d l n x).image (partialValue A.d l),
          totalAt A.p A.d l n v ^ q) / n) atTop (𝓝 (G A.p A.d l (log β) q))) ∧
      (∀ q : ℝ, Tendsto (fun n : ℕ =>
        log (∑ w ∈ extendible A.d l n x, (∏ i, A.p (w i)) ^ q) / n)
        atTop (𝓝 (log (∑ i, A.p i ^ q) + G (tilted A.p q) A.d l (log β) 1))) := by
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  obtain ⟨hp, hs⟩ := excludes hg
  rw [F,(exactLimit A l (le_refl (0:ℝ))).limUnder_eq,zero_energy] at hh
  have h := pressures A hl hb ha hp hs hh
  have hK : K A.d l = (Many.law A l).support := (Scenery.coding A hn hu).symm
  rw [hK]
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with x hx
  constructor
  · intro q hq
    rw [infimum A l (log β) hq]
    have hz := hx.1 q hq
    unfold Astra.Fibres.exponent Astra.Fibres.Z at hz
    simp only [prefix_image] at hz
    simp only [words_match A hn hu]
    exact hz
  · intro q
    have he : log β < Low.rates (escort A q) l 0 := by rwa [escort_zero]
    have H := regular_rates (escort A q) hn hu
    rw [hl,inv_inv] at H
    have hw : log (∑ i, A.p i ^ q) + G (tilted A.p q) A.d l (log β) 1 =
        wordGrowth A l (log β) q := by
      change log (normalizer A q) + G (escort A q).p (escort A q).d l (log β) 1 = _
      rw [infimum _ _ _ zero_le_one,growth_one H he.le,wordGrowth,neg_mul,
        mul_comm _ (log β),← sub_eq_add_neg]
    rw [hw]
    simp only [words_match A hn hu]
    exact hx.2 q
end Weighted

end Reading
end
#check Reading.densityTests
#print axioms Reading.densityTests
#check Reading.twoCounts
#print axioms Reading.twoCounts
#check Reading.multiplicity
#print axioms Reading.multiplicity
#check Reading.limitExists
#print axioms Reading.limitExists
#check Reading.weighted
#print axioms Reading.weighted
