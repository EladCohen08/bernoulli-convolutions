import Renyi.DPeak

/-! # The ternary paths of an integer frequency -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Path

abbrev Letter := Fin 3
abbrev Word (n : ℕ) := Fin n → Letter

def digit (i : Letter) : ℤ := i.val

def code : List Letter → ℤ
  | [] => 0
  | i :: w => 2^w.length * digit i + 3*code w

def step (i : Letter) (z : ℝ) := (2*z + digit i) / 3

def finish : List Letter → ℝ → ℝ
  | [], z => z
  | i :: w, z => finish w (step i z)

def bill (k : ℝ → ℝ) : List Letter → ℝ → ℝ
  | [], _ => 0
  | i :: w, z => k (step i z) + bill k w (step i z)

lemma code_append (v w : List Letter) :
    code (v ++ w) = 2^w.length * code v + 3^v.length * code w := by
  induction v with
  | nil => simp [code]
  | cons i v ih =>
    rw [List.cons_append,code,ih,code,List.length_append,List.length_cons,pow_add,pow_succ]
    ring

lemma bill_append (k : ℝ → ℝ) (v w : List Letter) (z : ℝ) :
    bill k (v ++ w) z = bill k v z + bill k w (finish v z) := by
  induction v generalizing z with
  | nil => simp [bill,finish]
  | cons i v ih =>
    rw [List.cons_append,bill,ih,bill,finish,add_assoc]

lemma code_inj {v w : List Letter} (hl : v.length = w.length) (h : code v = code w) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons i v ih =>
    cases w with
    | nil => simp at hl
    | cons j w =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [code,code,hl] at h
      have hc : IsCoprime (3:ℤ) (2^w.length) :=
        (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_right
      have hd : 3 ∣ (digit i - digit j) :=
        hc.dvd_of_dvd_mul_left ⟨code w - code v,by linarith⟩
      obtain ⟨d,hd⟩ := hd
      have he : i = j := by
        unfold digit at hd
        have hh : d = 0 := by omega
        apply Fin.ext
        omega
      subst j
      rw [ih hl (by linarith)]

lemma step_range (i : Letter) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 2) :
    step i z ∈ Set.Icc (0:ℝ) 2 := by
  have hi : (0:ℝ) ≤ digit i ∧ (digit i:ℝ) ≤ 2 := by
    exact_mod_cast (show 0 ≤ digit i ∧ digit i ≤ 2 by unfold digit; omega)
  rw [step,Set.mem_Icc]
  constructor <;> linarith [hz.1,hz.2]

lemma finish_range (w : List Letter) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 2) :
    finish w z ∈ Set.Icc (0:ℝ) 2 := by
  induction w generalizing z with
  | nil => exact hz
  | cons i w ih => exact ih (step_range i hz)

lemma terminal (w : List Letter) (z : ℝ) :
    3^w.length * finish w z = 2^w.length*z + code w := by
  induction w generalizing z with
  | nil => simp [finish,code]
  | cons i w ih =>
    rw [List.length_cons,pow_succ',pow_succ',mul_assoc,finish,ih,step,code]
    push_cast
    ring

def value {n : ℕ} (w : Word n) := code (List.ofFn w)

lemma value_inj (n : ℕ) : Function.Injective (@value n) := by
  intro v w h
  exact List.ofFn_injective (code_inj (by simp) h)

lemma value_size {n : ℕ} (w : Word n) : |value w| ≤ 2*3^n := by
  have ht := terminal (List.ofFn w) 0
  rw [List.length_ofFn,mul_zero,zero_add] at ht
  have he := finish_range (List.ofFn w) (Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2))
  have hp : (0:ℝ) < 3^n := by positivity
  have hh : |(code (List.ofFn w):ℝ)| ≤ 2*3^n := by
    rw [← ht,abs_mul,abs_of_pos hp,abs_of_nonneg he.1,mul_comm]
    exact mul_le_mul_of_nonneg_right he.2 hp.le
  unfold value
  exact_mod_cast hh

lemma value_append {n m : ℕ} (x : Word n) (y : Word m) :
    value (Fin.append x y) = 2^m * value x + 3^n * value y := by
  rw [value,List.ofFn_add,code_append]
  simp [value,Fin.append_right]

end Path

end
end Astra.Dyad
