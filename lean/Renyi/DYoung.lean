import Renyi.DAffinity

/-! # Strict Young inequality for the finite dyadic observations -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter
variable {Ω : Type} [Fintype Ω] {P : Law Ω} {X : Ω → ℤ}
    {a A η C c δ g q U : ℝ} {r n L : ℕ} {f : ℕ → ℤ → ℝ}

lemma spread_wave (hf : ∀ j i, 0 ≤ f j i) (hq : 1 < q) (hb : 0 < powerSum f q n)
    (hh : Distinctive f q δ g (2^r) n) (hp : P.Full)
    (hx : ∀ x, |(X x:ℝ)| ≤ 2^n/2) (ha : ∀ v, hist P X v ≤ exp (-δ*n))
    (s : Finset ℤ) :
    ∑ i ∈ s, (blur P X (wave f q n) i)^2 ≤ powerSum f q n * exp (-(g/2^r)*n) := by
  have hw := wave_window hf hq n
  have hn := Noise.diff P X hp hx ha
  refine (hw.blur_sq P X s).trans ?_
  rw [show -(g/2^r)*(n:ℝ) = (-g*n)/2^r by ring]
  apply hw.iteration _ _ hb (delta_sym P X) r
  refine (tilted_bound hw hb).trans ?_
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
    (hh hn (tilted hw hb) (fun j => j.val)) (sqrt_nonneg (powerSum f q n))) ?_)
  · apply le_of_eq
    congr 1
    exact sum_congr rfl fun i hi => by dsimp only; rw [wave_square hf hi]
  rw [← mul_assoc,mul_self_sqrt hb.le]

lemma spread_slice (hf : ∀ j i, 0 ≤ f j i) (hq : 1 < q) (hb : 0 < powerSum f q n)
    (hu : 0 < U) (hh : Distinctive f q δ g (2^r) n)
    (hp : P.Full) (hx : ∀ x, |(X x:ℝ)| ≤ 2^n/2) (ha : ∀ v, hist P X v ≤ exp (-δ*n)) :
    Budget q (blur P X (slice f n)) (powerSum f q n * tariff q U (g/2^r*n)) := by
  intro s
  let F := slice f n
  have he : ∑ i ∈ s, P.E (fun x => F (i-X x)^q) ≤ powerSum f q n := by
    rw [← P.sumE]
    apply P.le
    intro x
    exact (slice_budget hf hq n).reindex (c := fun i => i-X x) (fun _ _ e => sub_left_inj.mp e) s
  have ht := spread_wave hf hq hb hh hp hx ha s
  have hz (i) : (blur P X F i)^q ≤ (4/U^(q-1))*P.E (fun x => F (i-X x)^q) +
      (4*U*mid q)^2 * (blur P X (wave f q n) i)^2 :=
    interpolate P hq hu (f := fun x => F (i-X x)) (fun _ => slice_nn hf ..)
  refine (sum_le_sum fun i _ => hz i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _))).trans_eq ?_
  rw [tariff,neg_mul]; ring

def Strong (f : ℕ → ℤ → ℝ) (q δ u : ℝ) (n : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ), P.Full →
    (∀ x, |(X x:ℝ)| ≤ 2^n/2) → (∀ v, hist P X v ≤ exp (-δ*n)) →
    Budget q (blur P X (slice f n)) (powerSum f q n * exp (-u*n))

theorem Tree.young (h : Tree f (a+c) η C L) (hC : 0 < C) (hl : 0 < L)
    (ha : 0 ≤ a) (he : 0 < η) (hc : 0 < c) (hd : 0 < δ)
    (hδ : 4*c ≤ δ/4) (hs : 4*c ≤ η*(δ/16))
    (hq : 1 < q) (hlarge : log 2 ≤ q*c/2)
    (hp : ∀ᶠ n : ℕ in atTop, exp ((a-c/2)*q*n) ≤ powerSum f q n) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ n in atTop, Strong f q δ u n := by
  obtain ⟨r,hr⟩ := h.damp hC hl ha he hc hd hδ hs
  obtain ⟨u,hu,ht⟩ := cheap hq (by positivity : 0 < c/4/2^r)
  refine ⟨u,hu,?_⟩
  filter_upwards [hp,ht,hr,eventually_slope (by positivity : 0 < c/2) (log 2)]
    with n hn ht' hr' h'
  intro Ω _ P X hP hx hv
  have hb := lt_of_lt_of_le (exp_pos _) hn
  exact (spread_slice h.nn hq hb (exp_pos _) (hr'.affinity_bound hq h.nn hlarge hn h')
    hP hx hv).weaken (mul_le_mul_of_nonneg_left ht' hb.le)

end
end Astra.Dyad
#print axioms Astra.Dyad.Tree.young
