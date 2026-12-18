import Renyi.MBorel

/-! # Information at a point cannot increase after deleting a fixed prefix -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}

def localRate (x : Ω) := liminf (fun n => C.info P n x) atTop

omit [IsProbabilityMeasure P] in
lemma localRate_meas : Measurable (C.localRate P) := Measurable.liminf (C.info_meas P)

def regular (x : Ω) : Prop :=
  (∀ n, 0 < C.mass P n (C.read n x)) ∧
  ∀ᶠ n in atTop, C.info P n x ≤ C.size + 1

lemma regular_ae : ∀ᵐ x ∂P, C.regular P x :=
  (ae_all_iff.mpr (C.mass_positive P)).and (C.info_bounded P)

omit [IsProbabilityMeasure P] in
lemma common_often {x : Ω} (hr : C.regular P x) (h : C.localRate P x < a) :
    ∀ L : ℕ, ∃ n, L ≤ n ∧ C.read n x ∈ C.common P a n := by
  have hh := frequently_lt_of_liminf_lt
    (isBoundedUnder_of_eventually_le hr.2).isCoboundedUnder_ge h
  intro L
  obtain ⟨n,hn,he⟩ := frequently_atTop.mp hh (L+1)
  exact ⟨n,by omega,(C.common_iff P (by omega : 0 < n) x (hr.1 n)).mpr he.le⟩

lemma lower_bound (x : Ω) :
    IsBoundedUnder (· ≥ ·) atTop (fun n => C.info P n x) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => C.info_nn P n x)

lemma localRate_nn {x : Ω} (hr : C.regular P x) : 0 ≤ C.localRate P x :=
  le_liminf_of_le (isBoundedUnder_of_eventually_le hr.2).isCoboundedUnder_ge
    (Eventually.of_forall fun n => C.info_nn P n x)

def suffixes (a : ℝ) (m n : ℕ) :=
  (C.pool m ×ˢ C.common P a (m+n)).image fun p => Function.invFun (C.merge m p.1) p.2

lemma suffixes_size (a : ℝ) (m n : ℕ) :
    ((C.suffixes P a m n).card:ℝ) ≤ exp ((C.size+a)*m+a*n) := by
  unfold suffixes
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,Nat.cast_mul]
  refine (mul_le_mul (C.count m) (C.common_size P a (m+n)) (by positivity)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_add,Nat.cast_add]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
lemma suffix_mem {m n : ℕ} {x : Ω} (h : C.read (m+n) x ∈ C.common P a (m+n)) :
    C.read n (T^[m] x) ∈ C.suffixes P a m n := by
  refine mem_image.mpr ⟨(C.read m x,C.read (m+n) x),mem_product.mpr ⟨C.mem _ _,h⟩,?_⟩
  dsimp
  rw [C.append]
  exact Function.leftInverse_invFun (C.cancel _ _) _

variable {P}

lemma shift_between (hT : MeasurePreserving T P P) (m : ℕ) (hab : a < b) :
    ∀ᵐ x ∂P, C.localRate P x < a → C.localRate P (T^[m] x) ≤ b := by
  have he := C.rare_bc P (C.suffixes P a m) (C.suffixes_size P a m) hab
  filter_upwards [C.regular_ae P,(hT.iterate m).quasiMeasurePreserving.ae he] with x hr hx h
  apply liminf_le_of_frequently_le _ (C.lower_bound P _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  apply frequently_atTop.mpr
  intro K
  obtain ⟨i,hi,hit⟩ := C.common_often P hr h (m+N+K)
  let j := i-m
  have hj : m+j = i := Nat.add_sub_of_le (by omega)
  rw [← hj] at hit
  exact ⟨j,by unfold j; omega,hN j (by unfold j; omega) (C.suffix_mem P hit)⟩

theorem rate_shift (hT : MeasurePreserving T P P) :
    ∀ᵐ x ∂P, ∀ m : ℕ, C.localRate P (T^[m] x) ≤ C.localRate P x := by
  refine ae_all_iff.mpr fun m => ?_
  have h : ∀ᵐ x ∂P, ∀ a b : ℚ, (a:ℝ) < b → C.localRate P x < a →
      C.localRate P (T^[m] x) ≤ b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : (a:ℝ) < b
    · exact (C.shift_between hT m hab).mono (fun _ hx _ => hx)
    exact ae_of_all P fun _ he => (hab he).elim
  filter_upwards [h] with x hx
  by_contra! hh
  obtain ⟨a,h1,h2⟩ := exists_rat_btwn hh
  obtain ⟨b,h3,h4⟩ := exists_rat_btwn h2
  exact h4.not_ge (hx a b h3 h1)

end
end Astra.Stationary.Code
