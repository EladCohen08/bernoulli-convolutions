import Renyi.OStein

/-! # The variance-rewarded concentration profile of a sum -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable (P : Law Ω) {B t r D : ℝ} {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

def spread (B t : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : ι → Ω) :=
  (∑ i, P.vari B Y c j (x i)) / t^2

def accumulated (B t : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (x : ι → Ω) :=
  ∑ i ∈ range j, spread P B t Y c i x

def lens (B t z D : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (v : ℤ) (x : ι → Ω) :=
  pot 1 (P.off B t z Y c j x - D*v)

def beam (ι : Type) [Fintype ι] [DecidableEq ι] (B t z D r : ℝ)
    (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) (v : ℤ) :=
  (P.iid ι).E fun x => exp (r*accumulated P B t Y c j x) * lens P B t z D Y c j v x

omit [DecidableEq ι] in
lemma spread_read (B t : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ) (j : ℕ) :
    Reads (observe ι c j) (spread P B t Y c j) := by
  intro x y he
  unfold spread
  congr 1
  exact sum_congr rfl fun i _ => by rw [Law.vari,Law.vari,P.given_congr (congrFun he i)]

omit [DecidableEq ι] in
lemma accumulated_read (ht : Tiles B Y c) (j : ℕ) : Reads (observe ι c j)
    (accumulated P B t Y c j) := by
  have hn (j) : Reads (observe ι c (j+1)) (observe ι c j) :=
    fun x y h => funext fun i => ht.nest j _ _ (congrFun h i)
  exact read_sum hn (fun j x y h => spread_read P _ _ _ _ j x y (hn j x y h)) j

omit [DecidableEq ι] in
lemma off_expand (hb : 0 < B) (t z : ℝ) (Y : Ω → ℝ) (c : ℕ → Ω → ℤ)
    (j : ℕ) (x : ι → Ω) :
    P.off B t z Y c (j+1) x =
    B * (P.off B t z Y c j x + ∑ i, P.move B Y c j (x i)/t) := by
  unfold Law.off Law.move
  rw [← sum_div,sum_sub_distrib,← sum_div,pow_succ]
  field_simp
  ring

lemma beam_step (hp : P.Full) (hb : 1 ≤ B) (ht : 2*B ≤ t) (hm : (Fintype.card ι:ℝ) = t^2)
    (hc : Tiles B Y c) (hd : 1/4 ≤ D) (hu : D ≤ 1/2) (hr : 0 ≤ r)
    {u : ℤ} {s : Finset ℤ} (h : ∀ v ∈ s, |(u:ℝ) - v/B| ≤ 2) (z : ℝ)
    (j : ℕ) (x : ι → Ω) :
    exp (r*spread P B t Y c j x) * ((P.iid ι).given (observe ι c j) x).E
      (fun y => ∑ v ∈ s, lens P B t z D Y c (j+1) v y) ≤
    fare B r s.card * lens P B t z D Y c j u x := by
  have hB : 0 < B := by linarith
  have ht' : 0 < t := by linarith
  let Q := fun i => P.given (c j) (x i)
  let F := fun (_ : ι) y => P.move B Y c j y / t
  have hF (i : ι) : (Q i).E (F i) = 0 := by
    unfold F Q
    rw [Law.div,P.move_center hp hB hc,zero_div]
  have hU (i : ι) (y : Ω) : |F i y| ≤ B⁻¹ := by
    unfold F
    rw [abs_div,abs_of_pos ht',div_le_iff₀ ht',inv_mul_eq_div,le_div_iff₀ hB]
    exact (mul_le_mul_of_nonneg_right (P.move_bound hp hB hc j y) hB.le).trans ht
  have hv : sumVar Q F ≤ 4 := (P.move_variance hp hB hc hm ht' 1 j x).2
  have hv' : spread P B t Y c j x = sumVar Q F := by
    simp only [spread,sumVar,Q,F,Law.vari,div_pow,Law.div,← sum_div]
  rw [hv']
  refine le_trans (le_of_eq ?_) (stein_grid Q hF hU hv hb hd hu hr h (P.off B t z Y c j x))
  congr 1
  refine Eq.trans ?_ (congrArg (fun R : Law (ι → Ω) => R.E (fun y => ∑ v ∈ s,
    pot 1 (B*(P.off B t z Y c j x + acc F y)-D*v))) (P.iid_given hp (c j) x))
  apply Law.given_cong _ (P.iid_full hp)
  intro y hy
  have h1 : P.off B t z Y c j y = P.off B t z Y c j x := by
    unfold Law.off
    rw [sum_congr rfl (fun i _ => P.forecast_reads (B := B) (Y := Y)
      j (y i) (x i) (congrFun hy i))]
  apply sum_congr rfl
  intro v _
  rw [lens,off_expand P hB,h1]
  rfl

end
end Astra.Orders
