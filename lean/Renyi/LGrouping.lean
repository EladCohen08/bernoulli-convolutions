import Renyi.LShannon

/-! # Entropy of an arbitrary repeated block law -/
open Real Finset MeasureTheory
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {m : ℕ} {l K : ℝ} (C : Grouping A l m)
    {R : Law (Word α m)} (hr : R.Full)

/-- Keep the normalized positions, and change the probability of each whole block. -/
def reweight (C : Grouping A l m) (hr : R.Full) : Alphabet (Word α m) :=
  { C.A with p := R.w, pos := hr, total := R.total }

lemma grouped_weights : single C.A = wordLaw A m := by
  have h : C.A.p = (wordLaw A m).w :=
    funext fun i => (C.weights i).trans (bundle_weight A m i)
  have ext {Y : Type} [Fintype Y] {Q P : Law Y} (e : Q.w = P.w) : Q = P := by
    cases Q; cases P; congr
  exact ext h

lemma grouped_range {k : ℕ} (y : Word (Word α m) k) :
    ∃ v : Word α (m*k), val A (m*k) l v = offset C k + C.b*val C.A k (l^m) y := by
  let z := offset C k + C.b*val C.A k (l^m) y
  have h := grouped_expectation C k (fun t => flag (t = z))
  by_contra! hh
  have he : (wordLaw A (m*k)).E (fun x => flag (val A (m*k) l x = z)) = 0 := by
    refine ((wordLaw A _).cong (g := fun _ => 0) (fun x => flag_false (hh x))).trans
      (Law.const _ _)
  rw [h] at he
  have hp : 0 < (wordLaw C.A k).E (fun x => flag (offset C k + C.b*val C.A k (l^m) x = z)) :=
    sum_pos' (fun _ _ => mul_nonneg ((wordLaw C.A k).pos _) (flag_nonneg _))
      ⟨y,mem_univ _,by simpa [z] using Free.full_word C.A _ y⟩
  exact hp.ne' he

lemma block_list (hk : Many.ListBound A l (val A m l) K) :
    Many.ListBound (reweight C hr) (l^m)
      (fun w : Word (Word α m) 1 => val A m l (w 0)) K := by
  intro k z
  obtain ⟨S,hS,hs⟩ := hk (m*k) (C.c + l^m*offset C k + C.b*z)
  refine ⟨S,hS,fun u y he => ?_⟩
  obtain ⟨v,hv⟩ := grouped_range C y
  apply hs (u 0) v
  change val C.A 1 (l^m) u + (l^m)^1 * val C.A k (l^m) y = z at he
  have hu : val C.A 1 (l^m) u = C.A.d (u 0) := by simp [Many.val,Many.term]
  rw [hu,pow_one] at he
  rw [hv,← he,C.digits]
  ring

lemma rate_block (hl : 0 < l) (hK : 0 < K)
    (hk : Many.ListBound A l (val A m l) K) :
    R.H (val A m l) - log K ≤ Many.rate (reweight C hr) (l^m) := by
  have hh := Many.list_bound (reweight C hr) (pow_pos hl m) (by decide) hK (block_list C hr hk)
  have he : (R.iid (Fin 1)).H (fun w => val A m l (w 0)) = R.H (val A m l) := by
    unfold Law.H Law.info
    simp only [Law.coord_cell]
    exact R.marginal 0 (fun x => -log (R.cell (val A m l) x))
  rw [← he]
  rw [Nat.cast_one,one_mul] at hh
  exact hh

end
end Astra.Low
