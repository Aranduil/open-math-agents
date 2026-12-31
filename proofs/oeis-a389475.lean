import OMAStatements.S_oeis_a389475
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Finset Int Polynomial


open OMA.S_oeis_a389475

def convZ (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

lemma conv_cast (f g : ℕ → ℤ) (n : ℕ) :
    conv (fun k => (f k : ℚ)) (fun k => (g k : ℚ)) n = (convZ f g n : ℚ) := by
  unfold conv convZ
  push_cast
  rfl

/-- Unfolding `a389475 (n + 2)` without `attach`. -/
lemma a389475_succ_succ (n : ℕ) :
    a389475 (n + 2) =
      ((if (n + 3) % 2 = 0 then (3 : ℚ) ^ ((n + 3) / 2) * a389475 ((n + 3) / 2) else 0) -
        (∑ i ∈ Finset.Icc 2 (n + 1), a389475 i * a389475 (n + 3 - i)) +
        2 * (∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.Icc 1 (n + 2 - i),
          a389475 i * a389475 j * a389475 (n + 3 - i - j))) / 2 := by
  rw [a389475]
  have h1 : (∑ i ∈ (Finset.Icc 2 (n + 1)).attach, a389475 i.1 * a389475 (n + 3 - i.1)) =
      ∑ i ∈ Finset.Icc 2 (n + 1), a389475 i * a389475 (n + 3 - i) :=
    sum_attach (Finset.Icc 2 (n + 1)) (fun i => a389475 i * a389475 (n + 3 - i))
  have h2 : (∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
        ∑ j ∈ (Finset.Icc 1 (n + 2 - i.1)).attach,
          a389475 i.1 * a389475 j.1 * a389475 (n + 3 - i.1 - j.1)) =
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.Icc 1 (n + 2 - i),
        a389475 i * a389475 j * a389475 (n + 3 - i - j) := by
    trans (∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
        ∑ j ∈ Finset.Icc 1 (n + 2 - i.1), a389475 i.1 * a389475 j * a389475 (n + 3 - i.1 - j))
    · apply sum_congr rfl
      intro i _
      exact sum_attach (Finset.Icc 1 (n + 2 - i.1))
        (fun j => a389475 i.1 * a389475 j * a389475 (n + 3 - i.1 - j))
    · exact sum_attach (Finset.Icc 1 (n + 1))
        (fun i => ∑ j ∈ Finset.Icc 1 (n + 2 - i), a389475 i * a389475 j * a389475 (n + 3 - i - j))
  rw [h1, h2]

lemma conv_a389475_sq (n : ℕ) :
    conv a389475 a389475 (n + 3) =
      2 * a389475 (n + 2) + ∑ i ∈ Finset.Icc 2 (n + 1), a389475 i * a389475 (n + 3 - i) := by
  unfold conv
  have h0 : a389475 0 = 0 := by rw [a389475]
  have h1 : a389475 1 = 1 := by rw [a389475]
  have hsplit : Finset.range (n + 4) =
      insert 0 (insert 1 (insert (n + 2) (insert (n + 3) (Finset.Icc 2 (n + 1))))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit]
  rw [sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
  have hs1 : n + 3 - 1 = n + 2 := by omega
  have hs2 : n + 3 - (n + 2) = 1 := by omega
  have hs3 : n + 3 - (n + 3) = 0 := by omega
  rw [hs1, hs2, hs3, h0, h1]
  ring

lemma conv_a389475_cube (n : ℕ) :
    conv (conv a389475 a389475) a389475 (n + 3) =
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.Icc 1 (n + 2 - i),
        a389475 i * a389475 j * a389475 (n + 3 - i - j) := by
  have h0 : a389475 0 = 0 := by rw [a389475]
  unfold conv
  -- Reflect the outer sum and remove the zero endpoints.
  have hsum_range (m : ℕ) :
      ∑ k ∈ range (m + 1), (∑ i ∈ range (k + 1), a389475 i * a389475 (k - i)) * a389475 (m - k) =
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1 - i), a389475 i * a389475 j * a389475 (m - i - j) := by
    rw [←sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.add_sub_cancel,show m-(m-i)=i by omega,show m-i+1=m+1-i by omega,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [hsum_range (n + 3)]
  -- Drop zero terms where i = 0, i ≥ n + 2, j = 0, or j = n + 3 - i
  have hdrop_i : ∑ i ∈ range (n + 4),
        ∑ j ∈ range (n + 4 - i), a389475 i * a389475 j * a389475 (n + 3 - i - j) =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        ∑ j ∈ range (n + 4 - i), a389475 i * a389475 j * a389475 (n + 3 - i - j) := by
    symm
    apply sum_subset (fun i hi => by
      simp only [mem_Icc, mem_range] at hi ⊢; omega)
    intro i hi hnot
    simp only [mem_range, mem_Icc] at hi hnot
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    have hcases : i = 0 ∨ i = n + 2 ∨ i = n + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp [h0]
    · have hjcases : j = 0 ∨ j = 1 := by omega
      rcases hjcases with rfl | rfl
      · simp [h0]
      · rw [show n + 3 - (n + 2) - 1 = 0 by omega, h0]; ring
    · have hj0 : j = 0 := by omega
      subst hj0; simp [h0]
  rw [hdrop_i]
  apply sum_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  symm
  apply sum_subset (fun j hj => by
    simp only [mem_Icc, mem_range] at hj ⊢; omega)
  intro j hj hnot
  simp only [mem_range, mem_Icc] at hj hnot
  have hcases : j = 0 ∨ j = n + 3 - i := by omega
  rcases hcases with rfl | rfl
  · simp [h0]
  · rw [show n + 3 - i - (n + 3 - i) = 0 by omega, h0]; ring

/-- `a389475` satisfies the exact functional equation `A(3*x^2) = 2*x^2 + A(x)^2 - 2*A(x)^3`. -/
lemma func_eq (m : ℕ) :
    (if m % 2 = 0 then (3 : ℚ) ^ (m / 2) * a389475 (m / 2) else 0) =
      (if m = 2 then 2 else 0) + conv a389475 a389475 m - 2 * conv (conv a389475 a389475) a389475 m := by
  match m with
  | 0 =>
    simp [conv, a389475]
  | 1 =>
    simp [conv, sum_range_succ, a389475]
  | 2 =>
    simp [conv, sum_range_succ, a389475]
    norm_num
  | n + 3 =>
    rw [if_neg (by omega : n + 3 ≠ 2), zero_add, conv_a389475_sq n, conv_a389475_cube n, a389475_succ_succ n]
    ring

/-- Integrality: every `a389475 n` is an integer, proved by pairing off-diagonal terms in `s2` mod 2. -/
lemma a389475_is_int : ∀ n : ℕ, ∃ z : ℤ, a389475 n = (z : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨0, by rw [a389475]; norm_num⟩
    | 1 => exact ⟨1, by rw [a389475]; norm_num⟩
    | n + 2 =>
      -- Build an integer function agreeing with a389475 on all k < n + 2
      have hfn : ∀ k : ℕ, ∃ z : ℤ, k < n + 2 → a389475 k = (z : ℚ) := fun k => by
        by_cases hk : k < n + 2
        · rcases ih k hk with ⟨z, hz⟩; exact ⟨z, fun _ => hz⟩
        · exact ⟨0, fun h => absurd h hk⟩
      choose z hz using hfn
      set lhsZ : ℤ := if (n + 3) % 2 = 0 then (3 : ℤ) ^ ((n + 3) / 2) * z ((n + 3) / 2) else 0
      set s2Z : ℤ := ∑ i ∈ Finset.Icc 2 (n + 1), z i * z (n + 3 - i)
      set s3Z : ℤ := ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.Icc 1 (n + 2 - i),
        z i * z j * z (n + 3 - i - j)
      have hcast_eq : a389475 (n + 2) = ((lhsZ - s2Z + 2 * s3Z : ℤ) : ℚ) / 2 := by
        rw [a389475_succ_succ n]
        congr 1
        push_cast [lhsZ, s2Z, s3Z]
        have h : (n+3)/2<n+2 := by omega
        rw [hz _ h]
        congr 2
        · exact sum_congr rfl fun i hi => by
            rw [mem_Icc] at hi
            rw [hz i (by omega),hz (n+3-i) (by omega)]
        · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
          rw [mem_Icc] at hi hj
          rw [hz i (by omega),hz j (by omega),hz (n+3-i-j) (by omega)]
      -- Subtract the diagonal before pairing terms in characteristic two.
      have heven : (2:ℤ) ∣ lhsZ-s2Z := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [Int.cast_sub,sub_eq_zero]
        let f (i : ℕ) : ZMod 2 := z i * z (n+3-i)
        let g (i : ℕ) : ZMod 2 := if i=n+3-i then z i else 0
        have e : (∑ i∈Icc 2 (n+1), f i) = ∑ i∈Icc 2 (n+1), g i := by
          rw [←sub_eq_zero,←sum_sub_distrib]
          refine sum_involution (fun i _ => n+3-i) ?_ ?_ ?_ ?_
          · intro i hi
            rw [mem_Icc] at hi
            have : n+3-(n+3-i)=i := by omega
            simp only [f,g,this]
            by_cases h : i=n+3-i
            · rw [←h]
              simp [show ∀ x : ZMod 2,x+x=0 by decide]
            simp [h,Ne.symm h,mul_comm,show ∀ x : ZMod 2,x+x=0 by decide]
          · intro i _ h e
            apply h
            simp [f,g,e,show ∀ x : ZMod 2,x*x=x by decide]
          · intro i hi; rw [mem_Icc] at hi ⊢; omega
          · intro i hi; rw [mem_Icc] at hi; omega
        simp only [s2Z,Int.cast_sum,Int.cast_mul]
        change _ = ∑ i∈Icc 2 (n+1),f i
        rw [e,sum_eq_single ((n+3)/2)]
        · by_cases h : (n+3)%2=0
          · simp [lhsZ,h,g,show n+3-(n+3)/2=(n+3)/2 by omega,show (3:ZMod 2)=1 by decide]
          simp [lhsZ,h,g,show (n+3)/2≠n+3-(n+3)/2 by omega]
        · intro i _ h; exact if_neg (by omega)
        · intro h; rw [mem_Icc] at h; exact if_neg (by omega)
      rcases heven with ⟨q, hq⟩
      refine ⟨q + s3Z, ?_⟩
      rw [hcast_eq, hq]
      push_cast
      ring

/-- Frobenius in `Polynomial (ZMod 3)`: `convZ (convZ z z) z n ≡ (if 3 ∣ n then z (n/3) else 0) (mod 3)`. -/
lemma triple_convZ_zmod3 (z : ℕ → ℤ) (n : ℕ) :
    (convZ (convZ z z) z n : ZMod 3) = if 3 ∣ n then (z (n / 3) : ZMod 3) else 0 := by
  let P : Polynomial (ZMod 3) := ∑ m ∈ range (n + 1), Polynomial.C (z m : ZMod 3) * Polynomial.X ^ m
  have hPcoeff : ∀ k ≤ n, P.coeff k = (z k : ZMod 3) := by
    intro k hk
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  have hP2coeff : ∀ k ≤ n, (P * P).coeff k = (convZ z z k : ZMod 3) := by
    intro k hk
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * P.coeff j)]
    unfold convZ; push_cast
    apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    rw [hPcoeff i (by omega), hPcoeff (k - i) (by omega)]
  have hP3coeff : (P ^ 3).coeff n = (convZ (convZ z z) z n : ZMod 3) := by
    rw [show P ^ 3 = (P * P) * P by ring, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P * P).coeff i * P.coeff j)]
    have hR : (convZ (convZ z z) z n : ZMod 3) =
        ∑ i ∈ range (n + 1), (convZ z z i : ZMod 3) * (z (n - i) : ZMod 3) := by
      simp only [convZ, cast_sum, cast_mul]
    rw [hR]
    apply sum_congr rfl; intro i hi; rw [mem_range] at hi
    rw [hP2coeff i (by omega), hPcoeff (n - i) (by omega)]
  have hFrob : P ^ 3 = ∑ m ∈ range (n + 1),
      Polynomial.C (z m : ZMod 3) * Polynomial.X ^ (3 * m) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hsum : (∑ m ∈ range (n + 1), Polynomial.C (z m : ZMod 3) * Polynomial.X ^ m) ^ 3 =
        ∑ m ∈ range (n + 1), (Polynomial.C (z m : ZMod 3) * Polynomial.X ^ m) ^ 3 :=
      map_sum (frobenius (Polynomial (ZMod 3)) 3) _ _
    rw [show P ^ 3 = _ from hsum]
    apply sum_congr rfl; intro m _
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm m 3, ZMod.pow_card]
  rw [← hP3coeff, hFrob]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3, sum_eq_single (n / 3)]
    · have heq : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
      simp [heq]
    · intro m _ hne
      have hne3 : n ≠ 3 * m := fun h => hne (by omega)
      simp [hne3]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  · rw [if_neg h3]
    apply sum_eq_zero; intro m _
    have hne3 : n ≠ 3 * m := fun h => h3 ⟨m, h⟩
    simp [hne3]

theorem OMA.solution : type_of% @OMA.S_oeis_a389475.main := by
  refine ⟨func_eq, ?_⟩
  choose z hz using a389475_is_int
  have hfun : a389475 = fun k => (z k : ℚ) := funext hz
  have hconv2 : ∀ n, conv a389475 a389475 n = (convZ z z n : ℚ) := fun n => by
    rw [hfun, conv_cast]
  have hconv3 : ∀ n, conv (conv a389475 a389475) a389475 n = (convZ (convZ z z) z n : ℚ) := fun n => by
    have h2 : conv a389475 a389475 = fun k => (convZ z z k : ℚ) := funext hconv2
    rw [h2, hfun, conv_cast]
  intro n
  have hz0 : z 0 = 0 := by have := hz 0; rw [a389475] at this; exact_mod_cast this.symm
  have hfe := func_eq n
  rw [hconv2 n,hconv3 n,hz (n/2)] at hfe
  have eq : (if n%2=0 then (3:ℤ)^(n/2)*z (n/2) else 0) =
      (if n=2 then 2 else 0)+convZ z z n-2*convZ (convZ z z) z n := by
    split_ifs at hfe ⊢ <;> exact_mod_cast hfe
  have e : (3:ℤ) ∣ (if n%2=0 then (3:ℤ)^(n/2)*z (n/2) else 0) := by
    split
    · by_cases h : n/2=0
      · simp [h,hz0]
      exact dvd_mul_of_dvd_left (dvd_pow_self 3 h) _
    simp
  rw [eq] at e
  have u : convZ (convZ z z) z n % 3=(if 3 ∣ n then z (n/3) else 0)%3 := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ 3).mp
    rw [triple_convZ_zmod3]
    split <;> simp
  rw [hconv3,hconv2,hz n,hz (n/3)]
  simp only [Rat.den_intCast,Rat.num_intCast]
  refine ⟨trivial,trivial,trivial,u,?_⟩
  split_ifs at * <;> omega
