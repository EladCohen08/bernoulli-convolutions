import Renyi.SqJoint
import Astra.Tensor

/-! # Independent copies of a finite probability space -/
open Real Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω A : Type} [Fintype Ω]
namespace Law
variable (P : Law Ω)

def tensor (ι : Type) : Tensor.Law ι Ω := ⟨fun _ => P.w,fun _ => P.pos,fun _ => P.total⟩
def iid (ι : Type) [Fintype ι] [DecidableEq ι] : Law (ι → Ω) :=
  ⟨(P.tensor ι).wt,(P.tensor ι).wt_nonneg,(P.tensor ι).mass_one⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma iid_w (x : ι → Ω) : (P.iid ι).w x = ∏ i, P.w (x i) := rfl
lemma iid_full (hp : P.Full) : (P.iid ι).Full :=
  fun x => prod_pos fun i _ => hp (x i)

lemma resample (i : ι) (f : (ι → Ω) → ℝ) :
    (P.iid ι).E (fun x => P.E (fun y => f (update x i y))) = (P.iid ι).E f :=
  (P.tensor ι).mean_avg i f

lemma marginal (i : ι) (f : Ω → ℝ) :
    (P.iid ι).E (fun x => f (x i)) = P.E f := by
  simpa using (P.resample i (fun x => f (x i))).symm

lemma independent (i : ι) (f : Ω → ℝ) {g : (ι → Ω) → ℝ}
    (hg : ∀ x y, g (update x i y) = g x) :
    (P.iid ι).E (fun x => f (x i) * g x) = P.E f * (P.iid ι).E g := by
  rw [← P.resample i]
  simp only [update_self,hg,P.mul',mul]

lemma coord_cell (i : ι) (d : Ω → A) (x : ι → Ω) :
    (P.iid ι).cell (fun y => d (y i)) x = P.cell d (x i) := by
  rw [cell_eq,cell_eq]
  exact P.marginal i (fun z => flag (d z = d (x i)))

lemma coord_gain {B : Type} (i : ι) (c : Ω → A) (d : Ω → B) (x : ι → Ω) :
    (P.iid ι).inc (fun z => c (z i)) (fun z => d (z i)) x = P.inc c d (x i) := by
  unfold inc prob chance
  change -log ((P.iid ι).cell (fun z => pair c d (z i)) x / _) = _
  rw [coord_cell,coord_cell]

lemma coord_active {B : Type} (i : ι) (c : Ω → A) (d u : Ω → B) (T : ℝ) (x : ι → Ω) :
    (P.iid ι).active (fun z => c (z i)) (fun z => d (z i)) (fun z => u (z i)) T x =
      P.active c d u T (x i) := by
  apply propext
  unfold active
  simp_rw [P.coord_gain]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y i,h⟩
  rintro ⟨y,h⟩
  exact ⟨update x i y,by simpa using h⟩

lemma coord_rare {B : Type} (i : ι) (c : Ω → A) (d : Ω → B) (T : ℝ) :
    (P.iid ι).E ((P.iid ι).rare (fun z => c (z i)) (fun z => d (z i)) T) =
    P.E (P.rare c d T) := by
  refine Eq.trans ?_ (P.marginal i _)
  exact Law.cong _ fun x => by rw [rare,rare,coord_gain]

lemma joint_cell (c : ι → Ω → A) (x : ι → Ω) :
    (P.iid ι).cell (fun z i => c i (z i)) x = ∏ i, P.cell (c i) (x i) := by
  unfold cell Information.mass
  rw [Fintype.prod_sum (κ := fun _ : ι => Ω) (fun i y => if c i y = c i (x i) then P.w y else 0)]
  apply sum_congr rfl
  intro y _
  by_cases he : ∀ i, c i (y i) = c i (x i)
  · rw [ite_eq_left (funext he),P.iid_w]
    exact prod_congr rfl fun i _ => (ite_eq_left (he i)).symm
  rw [ite_eq_right (fun e => he (congrFun e))]
  push Not at he
  obtain ⟨i,hi⟩ := he
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

lemma joint_entropy (hp : P.Full) (c : ι → Ω → A) :
    (P.iid ι).H (fun z i => c i (z i)) = ∑ i, P.H (c i) := by
  have he (x : ι → Ω) : (P.iid ι).info (fun z i => c i (z i)) x =
      ∑ i, P.info (c i) (x i) := by
    rw [info,P.joint_cell,log_prod (fun i _ => (P.cell_pos hp (c i) (x i)).ne'),← sum_neg_distrib]
    rfl
  unfold H
  rw [← funext (fun x => (he x).symm),sumE]
  exact sum_congr rfl fun i _ => P.marginal i (P.info (c i))

lemma joint_square (s : Finset ι) (f : ι → Ω → ℝ)
    (h0 : ∀ i, P.E (f i) = 0) :
    (P.iid ι).E (fun x => (∑ i ∈ s, f i (x i))^2) =
      ∑ i ∈ s, P.E (fun y => f i y ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let g := fun (x : ι → Ω) => ∑ j ∈ s, f j (x j)
    have hg (x : ι → Ω) (y : Ω) : g (update x i y) = g x := by
      apply sum_congr rfl
      intro j hj
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    have he := P.independent i (f i) hg
    rw [h0 i,zero_mul] at he
    have hx := P.marginal i (fun y => f i y ^ 2)
    simp only [sum_insert hi,add_sq,mul_assoc]
    rw [add,add,mul,hx,he,ih]
    ring

end Law
end
end Astra.Square
