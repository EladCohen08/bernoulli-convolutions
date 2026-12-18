import Many.Pair

open MeasureTheory Finset Filter Real
open scoped Classical Topology
namespace Astra.Many
open Information
open Overlap (observed observed_congr)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α)

def Placed (lam : ℝ) (l start : ℕ) (a b s ε : ℝ) : Prop :=
  ∃ r : (Fin l → α) → ℝ,
    (∀ x, 0 ≤ r x ∧ r x ≤ (letters A l).wt x) ∧
    Paired (fun x y => lam^start * |val A l lam x - val A l lam y| ∈ Set.Icc (a*s) (b*s))
      ((letters A l).wt - r) ∧ ∑ x, r x ≤ ε

theorem place_group {lam : ℝ} (hl : 0 < lam) (hl' : lam < 1)
    {γ D ε b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    {C B r n m : ℕ} (hn : B * r ≤ n)
    (hlo : -log lam + 2 ≤ (γ * log 2 - -log lam) * C)
    (hhi : D * log 2 * C ≤ -log lam * B)
    (hδ : n * log lam - log (b*s) ∈ Set.Icc (0 : ℝ) (2 * r))
    (h : BlockPair A lam (C*r) m γ D ε) :
    ∃ j, j + C * r ≤ n - r ∧ n - B * r ≤ j ∧
      Placed A lam (C*r) j (lam*b/2^m) b s ε := by
  obtain ⟨v,hv,hv',w,hw,hpair,hloss⟩ := h
  obtain ⟨i,hi,hi',h1,h2⟩ := find_offset (neg_pos.mpr (log_neg hl hl')) hlo hhi
    hv hv' hδ.1 hδ.2
  have he := scale_match hl hs hb (hi'.trans hn) m h1 h2
  refine ⟨n-i, by omega, by omega,w,hw,hpair.mono ?_,hloss⟩
  intro x y hxy
  exact ⟨he.1.le.trans (mul_le_mul_of_nonneg_left hxy.1.le (by positivity)),
    (mul_le_mul_of_nonneg_left hxy.2.le (by positivity)).trans he.2⟩

def Packed (lam : ℝ) (n k : ℕ) (a b s ε : ℝ) : Prop :=
  ∃ j l : Fin k → ℕ, (∀ i, 0 < l i ∧ j i + l i ≤ n) ∧
    (∀ i i', i < i' → j i' + l i' ≤ j i) ∧
    ∀ i, Placed A lam (l i) (j i) a b s ε

theorem pack_groups {lam : ℝ} (hl : 0 < lam) (hl' : lam < 1)
    {γ D ε b s : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    {C B n m : ℕ} (hC : 0 < C) (hB : 1 < B)
    (hlo : -log lam + 2 ≤ (γ * log 2 - -log lam) * C)
    (hhi : D * log 2 * C ≤ -log lam * B)
    (hs : s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n))
    (hn : 4 ≤ √(n:ℝ)) (hn' : -log b ≤ √(n:ℝ))
    (h : ∀ l : ℕ, √(n:ℝ) ≤ l → BlockPair A lam l m γ D ε) :
    Packed A lam n (groupCount B n) (lam*b/2^m) b s ε := by
  let r := radius B n
  have hm : Monotone r := radius_mono hB _
  have hr (i) : √(n:ℝ) ≤ (r i : ℝ) := by
    have hi := hm (Nat.zero_le i)
    simp only [r,radius,pow_zero,one_mul] at hi
    exact (Nat.le_ceil _).trans (by exact_mod_cast hi)
  have hrpos (i) : 0 < r i := by exact_mod_cast (show (0:ℝ) < r i by linarith [hr i])
  have hpos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hpair (i : Fin (groupCount B n)) :=
    place_group A hl hl' hb hpos
      (show B * r i ≤ n by rw [← radius_succ]; exact (hm i.isLt).trans (fits hB hn))
      hlo hhi (required_offset hl hb hb' hs hn' (hr i))
      (h (C * r i) ((hr i).trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hC)))
  choose j hj hj' hjp using hpair
  refine ⟨j,fun i => C * r i, fun i => ⟨Nat.mul_pos hC (hrpos i),
    (hj i).trans (Nat.sub_le _ _)⟩, ?_,hjp⟩
  intro i i' he
  apply (hj i').trans
  refine le_trans (Nat.sub_le_sub_left ?_ n) (hj' i)
  rw [← radius_succ]
  exact hm he


variable {I : Set ℝ} {z C : ℝ} (lam : ℝ)
theorem prefix_append (n m : ℕ) :
    prefixTest A lam (n+m) = extendBy (prefixTest A lam n)
      (fun y => lam^n * val A m lam y) (letters A m).wt := by
  ext f
  have he (x : Fin n → α) (y : Fin m → α) :
      val A (n+m) lam (Fin.append x y) = val A n lam x + lam^n * val A m lam y := by
    unfold val term
    rw [Fin.sum_univ_add,mul_sum]
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right,pow_add,mul_assoc]
  have hw (x : Fin n → α) (y : Fin m → α) :
      (letters A (n+m)).wt (Fin.append x y) =
        (letters A n).wt x * (letters A m).wt y := by
    unfold Tensor.Law.wt
    rw [Fin.prod_univ_add]
    simp [letters]
  unfold prefixTest Tensor.Law.mean extendBy
  rw [← (Fin.appendEquiv (α := α) n m).sum_comp, Fintype.sum_prod_type, sum_comm]
  rw [Finset.sum_apply]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, he, hw, Pi.smul_apply,
    smul_eq_mul, Information.translate, mul_sum]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

theorem weighted_append {n : ℕ} (h : Weighted I z (prefixTest A lam n) C) (m : ℕ) :
    Weighted I z (prefixTest A lam (n+m)) C := by
  rw [prefix_append]
  have he := h.extend (fun y => lam^n * val A m lam y) _ (letters A m).wt_nonneg
  rwa [Tensor.Law.mass_one,one_mul] at he

theorem weighted_placed {n m : ℕ} (h : Weighted I z (prefixTest A lam n) C)
    (hl : 0 < lam) (hz : 0 ≤ z) {ε : ℝ} (r : (Fin m → α) → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hloss : ∑ x, r x ≤ ε)
    (hpairs : Paired (fun x y => lam^n * |val A m lam x - val A m lam y| ∈ I)
      ((letters A m).wt - r)) :
    ∃ C', C' ≤ C * (z + ε) ∧ Weighted I z (prefixTest A lam (n+m)) C' := by
  let X := fun x => lam^n * val A m lam x
  let w := (letters A m).wt
  have he := h.extend_pair X (w := w - r) (hpairs.mono (by
    intro x y hxy
    simpa only [X,← mul_sub, abs_mul, abs_of_pos (pow_pos hl n)] using hxy))
  have he' := he.add (h.extend X r hr)
  have hid : extendBy (prefixTest A lam n) X (w-r) +
      extendBy (prefixTest A lam n) X r = extendBy (prefixTest A lam n) X w := by
    simp [extendBy,Pi.sub_apply,sub_smul,sum_sub_distrib]
  rw [hid] at he'
  rw [prefix_append]
  refine ⟨_,?_,he'⟩
  have hC := (h.basic hz).2
  have hW : ∑ x, w x = 1 := Tensor.Law.mass_one _
  simp only [Pi.sub_apply,sum_sub_distrib,hW]
  linarith only [mul_le_mul_of_nonneg_left hloss hC,
    mul_nonneg (sum_nonneg (s := univ) (fun x _ => hr x)) (mul_nonneg hC hz)]

variable {a b s ε : ℝ} {lam : ℝ}
theorem prefix_zero (lam : ℝ) :
    prefixTest A lam 0 = atom 0 := by
  ext f
  simp [prefixTest, Tensor.Law.mean, Tensor.Law.wt, val, atom]

theorem weighted (hl : 0 < lam) (hz : 0 ≤ z) (hε : 0 ≤ ε)
    {n k : ℕ} (h : Packed A lam n k a b s ε) :
    ∃ C ≤ (z+ε)^k, Weighted (Set.Icc (a*s) (b*s)) z (prefixTest A lam n) C := by
  induction k generalizing n with
  | zero =>
    refine ⟨1,by simp,?_⟩
    have he : Weighted (Set.Icc (a*s) (b*s)) z (prefixTest A lam 0) 1 :=
      by rw [prefix_zero]; exact .point _
    simpa only [zero_add] using weighted_append A lam he n
  | succ k ih =>
    obtain ⟨j,l,hj,ho,hh⟩ := h
    have hpack : Packed A lam (j 0) k a b s ε :=
      ⟨fun i => j i.succ,fun i => l i.succ,fun i =>
        ⟨(hj i.succ).1,ho 0 i.succ (Fin.succ_pos _)⟩,
        fun _ _ h => ho _ _ (Fin.succ_lt_succ_iff.mpr h),fun i => hh i.succ⟩
    obtain ⟨C,hC,hF⟩ := ih hpack
    obtain ⟨r,hr,hpair,hloss⟩ := hh 0
    obtain ⟨C',hC',hF'⟩ := weighted_placed A lam hF hl hz r (fun x => (hr x).1) hloss hpair
    refine ⟨C',hC'.trans ?_,?_⟩
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    have hx := weighted_append A lam hF' (n - (j 0 + l 0))
    rwa [Nat.add_sub_of_le (hj 0).2] at hx
lemma prefix_atomic (lam : ℝ) (n : ℕ) :
    Atomic (prefixTest A lam n) := by
  unfold prefixTest Tensor.Law.mean
  induction (univ : Finset (Fin n → α)) using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact .add (.scale ((letters A n).wt_nonneg x) (.point (val A n lam x))) ih

theorem prefix_mass (lam : ℝ) (n : ℕ) :
    prefixTest A lam n 1 = 1 := by
  simp [prefixTest, Tensor.Law.mean, Tensor.Law.mass_one]

theorem entropy_packing (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (hsur : log (1 / lam) < H) :
    ∃ c > (0:ℝ), ∀ b ∈ Set.Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∃ a ∈ Set.Ioo (0:ℝ) b,
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        Packed A lam n ⌊c * log n⌋₊ a b s ε := by
  have hl : (0:ℝ) < lam := h0
  have hl' : lam < 1 := h1
  obtain ⟨γ,D,_,hγ,_,hpairs⟩ := entropy_pair A lam h0 h1 hdist hsur
  rw [one_div,log_inv] at hγ
  obtain ⟨C,B,hC,hB,hlo,hhi⟩ := group_constants (D := D) (neg_pos.mpr (log_neg hl hl')) hγ
  have hlog := log_pos (show (1:ℝ) < B by exact_mod_cast hB)
  refine ⟨1 / (4 * log B), by positivity, fun b hb ε hε => ?_⟩
  obtain ⟨m,hm⟩ := (hpairs ε hε).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  have hb0 := hb.1
  refine ⟨lam * b / 2^m, ⟨by positivity, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
      (by nlinarith)
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 4, ht.eventually_ge_atTop (-log b),
    ht.eventually_ge_atTop (N:ℝ)] with n hn hn' hn''
  intro s hs
  exact pack_groups A hl hl' hb.1 hb.2 hC hB hlo hhi hs hn hn'
    (fun l h => hN l (by exact_mod_cast hn''.trans h))

theorem independent_pairs (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    {H : ℝ} (hdist : Fine A lam H)
    (hsur : log (1 / lam) < H) :
    ∃ c > (0:ℝ), ∀ b > (0:ℝ), ∀ R > (0:ℝ), ∃ a ∈ Set.Ioo (0:ℝ) b,
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        ∃ G H : TestLaw, prefixTest A lam n = G + H ∧
          Mixture (Set.Icc (a*s) (b*s)) ⌊c * log n⌋₊ G ∧
          Mixture (Set.Icc (a*s) (b*s)) 0 H ∧ H 1 ≤ (n:ℝ)^(-R) := by
  obtain ⟨c,hc,h⟩ := entropy_packing A lam h0 h1 hdist hsur
  refine ⟨c/4,by positivity,fun b hb R hR => ?_⟩
  obtain ⟨z,hz,hm⟩ := moment_choice hc hR
  obtain ⟨a,ha,hpack⟩ := h (min b 1) ⟨lt_min hb zero_lt_one,min_le_right _ _⟩ z hz.1
  refine ⟨a,⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩,?_⟩
  filter_upwards [hm,hpack] with n hn he
  intro s hs
  have hl : (0 : ℝ) < lam := h0
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hP : Packed A lam n ⌊c * log n⌋₊ a b s z := by
    obtain ⟨j,l,hjl,ho,hg⟩ := he s hs
    refine ⟨j,l,hjl,ho,fun i => ?_⟩
    obtain ⟨w,hw,hpair,hw'⟩ := hg i
    exact ⟨w,hw,hpair.mono (fun _ _ hxy => ⟨hxy.1, hxy.2.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hs'.le)⟩),hw'⟩
  obtain ⟨_,hC,hF⟩ := weighted A hl hz.1.le hz.1.le hP
  obtain ⟨G,H,hid,hG,hH,herr⟩ := hF.extract hz.1.le hz.2.le ⌊c/4 * log n⌋₊
  exact ⟨G,H,hid,hG,hH, le_of_mul_le_mul_right (herr.trans (hC.trans hn))
    (pow_pos hz.1 _)⟩

end
end Astra.Many
#print axioms Astra.Many.independent_pairs
