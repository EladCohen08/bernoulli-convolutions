import Renyi.MJoint

/-! # Finite entropy estimates for a stationary observation -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {D K : ℝ}

def table (n : ℕ) : Table Ω ℝ := ⟨C.pool n,C.read n,C.mem n,C.event_meas n⟩
def H (P : Measure Ω) (n : ℕ) := (C.table n).H P

def after (ht : Measurable T) (m n : ℕ) : Table Ω ℝ :=
  ⟨C.pool n,C.read n ∘ T^[m],fun x => C.mem n (T^[m] x),fun z => (ht.iterate m) (C.event_meas n z)⟩

def Boundary (m : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, ∀ z : ℝ, ∃ L : Finset ℝ, L.card ≤ K ∧ ∀ x,
    C.read (m+n) x = z → C.read m x ∈ L

def Decoupled (P : Measure Ω) (m : ℕ) (D : ℝ) : Prop :=
  ∀ n : ℕ, ∀ z w : ℝ, P.real {x | C.read m x = z ∧ C.read n (T^[m] x) = w} ≤
    D*(C.mass P m z*C.mass P n w)

omit [IsProbabilityMeasure P] in
lemma after_mass (hT : MeasurePreserving T P P) (m n : ℕ) (z : ℝ) :
    (C.after hT.measurable m n).mass P z = C.mass P n z := by
  change P.real (T^[m] ⁻¹' {x | C.read n x = z}) = _
  rw [measureReal_def,← Measure.map_apply (hT.iterate m).measurable (C.event_meas n z),
    (hT.iterate m).map_eq]
  rfl

lemma after_H (hT : MeasurePreserving T P P) (m n : ℕ) :
    (C.after hT.measurable m n).H P = C.H P n := by
  unfold H Table.H Table.surprise
  rw [Table.expected _ P (fun z => -log ((C.after hT.measurable m n).mass P z)),
    Table.expected _ P (fun z => -log ((C.table n).mass P z))]
  simp_rw [C.after_mass hT]
  rfl

lemma subadd (hT : MeasurePreserving T P P) (m n : ℕ) :
    C.H P (m+n) ≤ C.H P m + C.H P n := by
  rw [← C.after_H hT m n]
  refine le_trans ?_ ((C.table m).subadd (C.after hT.measurable m n) P)
  refine Table.mono _ _ _ ?_
  intro x y h
  obtain ⟨h1,h2⟩ := Prod.mk.inj (show (C.read m x,C.read n (T^[m] x)) =
    (C.read m y,C.read n (T^[m] y)) from h)
  change C.read (m+n) x = C.read (m+n) y
  rw [C.append,C.append,h1,h2]

lemma boundary_loss (ht : Measurable T) (hK : 0 < K) (hk : C.Boundary m K)
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    ((C.table m).joint (C.after ht m n)).H P ≤ C.H P (m+n)+log K := by
  refine Table.few _ (C.table (m+n)) P hK ?_
  intro z _
  obtain ⟨L,hL,he⟩ := hk n z
  refine ⟨L.image (fun w => (w,Function.invFun (C.merge m w) z)),
    (Nat.cast_le.mpr card_image_le).trans hL,?_⟩
  intro x hx
  change C.read (m+n) x = z at hx
  refine mem_image.mpr ⟨_,he x hx,?_⟩
  change (C.read m x,Function.invFun (C.merge m (C.read m x)) z) =
    (C.read m x,C.read n (T^[m] x))
  rw [← hx,C.append,Function.leftInverse_invFun (C.cancel m _)]

lemma near_add (hT : MeasurePreserving T P P) (hK : 0 < K) (hk : C.Boundary m K)
    (hD : 0 < D) (hd : C.Decoupled P m D) (n : ℕ) :
    C.H P m + C.H P n ≤ C.H P (m+n) + log K + log D := by
  rw [← C.after_H hT m n]
  refine le_trans ((C.table m).quasi (C.after hT.measurable m n) P hD ?_)
    (add_le_add_left (C.boundary_loss hT.measurable hK hk P n) _)
  intro x
  rw [C.after_mass hT]
  have he := hd n (C.read m x) (C.read n (T^[m] x))
  unfold Table.mass
  simp only [Table.joint,table,after,Function.comp_apply,Prod.mk.injEq]
  exact he

end
end Astra.Stationary.Code
