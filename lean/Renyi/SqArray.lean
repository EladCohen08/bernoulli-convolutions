import Renyi.SqCopies

/-! # Independent coordinates with different laws, including conditional products -/
open Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω A ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

def bundle (P : ι → Law Ω) : Law (ι → Ω) :=
  let T : Tensor.Law ι Ω := ⟨fun i => (P i).w,fun i => (P i).pos,fun i => (P i).total⟩
  ⟨T.wt,T.wt_nonneg,T.mass_one⟩

lemma Law.iid_given (P : Law Ω) (hp : P.Full) (c : Ω → A) (x : ι → Ω) :
    (P.iid ι).given (fun y i => c (y i)) x = bundle (fun i => P.given c (x i)) := by
  have extw (B D : Law (ι → Ω)) (h : B.w = D.w) : B = D := by
    cases B; cases D; congr
  apply extw
  funext y
  change _ = ∏ i, (P.given c (x i)).w (y i)
  simp_rw [Law.given_w _ (P.iid_full hp),P.given_w hp]
  rw [prod_div_distrib,P.joint_cell (fun _ : ι => c)]
  congr 1
  by_cases he : ∀ i, c (y i) = c (x i)
  · rw [ite_eq_left (funext he),P.iid_w]
    exact prod_congr rfl fun i _ => (ite_eq_left (he i)).symm
  rw [ite_eq_right (fun e => he (congrFun e))]
  push Not at he
  obtain ⟨i,hi⟩ := he
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

variable (P : ι → Law Ω)
lemma bundle_avg (i : ι) (f : (ι → Ω) → ℝ) :
    (bundle P).E (fun x => (P i).E (fun y => f (update x i y))) = (bundle P).E f :=
  let T : Tensor.Law ι Ω := ⟨fun j => (P j).w,fun j => (P j).pos,fun j => (P j).total⟩
  T.mean_avg i f

def acc (Y : ι → Ω → ℝ) (x : ι → Ω) := ∑ i, Y i (x i)
def sumVar (Y : ι → Ω → ℝ) := ∑ i, (P i).E (fun b => Y i b ^ 2)

lemma isolated (Y : ι → Ω → ℝ) (i : ι) (f g : ℝ → ℝ) :
    (bundle P).E (fun x => f (Y i (x i)) * g (acc Y x - Y i (x i))) =
    (P i).E (fun b => f (Y i b)) * (bundle P).E (fun x => g (acc Y x - Y i (x i))) := by
  have he (x : ι → Ω) (b : Ω) :
      acc Y (update x i b) - Y i (update x i b i) = acc Y x - Y i (x i) := by
    unfold acc
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ
      (fun j => Y j (x j)) (mem_univ i), add_sub_cancel_left,add_sub_cancel_left]
    exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [← bundle_avg P i]
  simp_rw [he,update_self,Law.mul',Law.mul]

lemma stein_identity {Y : ι → Ω → ℝ} (hY : ∀ i, (P i).E (Y i) = 0) (f : ℝ → ℝ) :
    (bundle P).E (fun x => acc Y x * f (acc Y x)) =
      ∑ i, (bundle P).E (fun x => Y i (x i) * (f (acc Y x) - f (acc Y x - Y i (x i)))) := by
  have he (i : ι) :
      (bundle P).E (fun x => Y i (x i) * f (acc Y x - Y i (x i))) = 0 := by
    simpa [hY] using isolated P Y i (fun u => u) f
  simp_rw [mul_sub,Law.sub,he,sub_zero]
  rw [← Law.sumE]
  exact Law.cong _ fun x => by rw [← sum_mul]; rfl

lemma variance_acc {Y : ι → Ω → ℝ} (hY : ∀ i, (P i).E (Y i) = 0) :
    (bundle P).E (fun x => acc Y x ^ 2) = sumVar P Y := by
  simp_rw [sq]
  rw [stein_identity P hY (fun x => x)]
  apply sum_congr rfl
  intro i _
  simp only [sub_sub_cancel]
  rw [← bundle_avg P i]
  simp [sq]

end
end Astra.Square
