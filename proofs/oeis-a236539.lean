import OMAStatements.S_oeis_a236539
import Mathlib

/- oeis-a236539 (29 root pts). Root assembly of the reduction tree: R1
(H1 -> H2 -> root) joined with the sub-reduction R1.H2.R3 (H1 -> H2 -> R1.H2),
plus the three accepted step proofs R1.H1, R1.H2.R3.H1 and R1.H2.R3.H2. All
five files are included verbatim below except: each file's import lines are
dropped, and the three step files' final theorems are renamed
oeis_a236539_R1_H1 / oeis_a236539_R1_H2_R3_H1 / oeis_a236539_R1_H2_R3_H2 so that
this file's single root theorem is the only one of its kind. The five files
declare pairwise disjoint namespaces and no declaration extends a Mathlib
namespace, so they are concatenated at top level with no enclosing wrapper.
Every set_option value is copied verbatim from the source files. The single
assembly theorem at the end applies the R1 reduction main to the renamed R1.H1
step proof and to the R1.H2 fact derived by applying the R1.H2.R3 reduction
main to the two renamed R3 step proofs. -/

/-! The source asks for uniqueness among all Fibonacci-sided integer-area triangles.
The triangle inequality forces equal sides. The case of two shorter equal sides is
Harborth and Kemnitz's first theorem (Fibonacci Triangles, 1990). For a shorter
base and two equal longer sides, the remaining hypothesis only needs to exclude
pairs not already ruled out by the powers of two in their indices. -/

namespace OMA.R_oeis_a236539_R1



/-- Three distinct positive Fibonacci lengths cannot form a nondegenerate triangle. -/
theorem fibonacci_triangle_isosceles (i j k : ℕ)
    (hij : Nat.fib i ≤ Nat.fib j) (hjk : Nat.fib j ≤ Nat.fib k)
    (ht : Nat.fib k < Nat.fib i + Nat.fib j) :
    Nat.fib i = Nat.fib j ∨ Nat.fib j = Nat.fib k := by
  by_contra! h
  have h₁ : i < j := lt_of_not_ge fun h' => h.1 (le_antisymm hij (Nat.fib_mono h'))
  have h₂ : j < k := lt_of_not_ge fun h' => h.2 (le_antisymm hjk (Nat.fib_mono h'))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hsum : Nat.fib i + Nat.fib (j+1) ≤ Nat.fib (j+2) := by
    rw [Nat.fib_add_two]
    have := Nat.fib_mono (by omega : i ≤ j)
    omega
  exact (not_lt_of_ge (hsum.trans (Nat.fib_mono (by omega : j+2 ≤ k)))) ht




private theorem prime_three_factor : ∀ a : ℕ, a % 4 = 3 →
    ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ a := by
  apply Nat.recOnMul
  · norm_num
  · norm_num
  · exact fun p hp h => ⟨p,hp,h,dvd_rfl⟩
  · intro a b ha hb hh
    have h : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [Nat.mul_mod] at hh
      have aa := Nat.mod_lt a (by decide : 0 < 4)
      have bb := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *
    rcases h with h | h
    · obtain ⟨p,hp,he,hd⟩ := ha h
      exact ⟨p,hp,he,dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p,hp,he,hd⟩ := hb h
      exact ⟨p,hp,he,dvd_mul_of_dvd_right hd _⟩

private theorem fib_mod_four_six (n : ℕ) :
    Nat.fib (n+6) % 4 = Nat.fib n % 4 := by
  have step (j : ℕ) : Nat.fib (j+6) = 5 * Nat.fib j + 8 * Nat.fib (j+1) := by
    rw [@Nat.fib_add_two (j+4), @Nat.fib_add_two (j+3), @Nat.fib_add_two (j+2),
        @Nat.fib_add_two (j+1), @Nat.fib_add_two j]
    omega
  rw [step]
  omega

private theorem fib_mod_four_reduce (n : ℕ) : Nat.fib n % 4 = Nat.fib (n%6) % 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ n)
      rw [Nat.add_comm 6 j, fib_mod_four_six, ih j (by omega)]
      congr 2
      omega

private theorem two_pow_mod_six (a : ℕ) :
    2^(a+1) % 6 = 2 ∨ 2^(a+1) % 6 = 4 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ (2:ℕ) (a+1)]; omega

private theorem dyadic_prime (a : ℕ) (h : ℕ) (hh : h=2^(a+1)) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ Nat.fib (2*h) ∧ ¬ p ∣ Nat.fib h := by
  let L := 2 * Nat.fib (h+1) - Nat.fib h
  have hn := Nat.fib_le_fib_succ (n:=h)
  have hu : L % 4 = 3 := by
    have ha := fib_mod_four_reduce h
    have hb := fib_mod_four_reduce (h+1)
    have hf := two_pow_mod_six a
    rw [← hh] at hf
    dsimp [L]
    rcases hf with he | he
    · rw [he] at ha
      rw [show (h+1)%6 = 3 by omega] at hb
      change Nat.fib h % 4 = 1 at ha
      change Nat.fib (h+1) % 4 = 2 at hb
      omega
    · rw [he] at ha
      rw [show (h+1)%6 = 5 by omega] at hb
      change Nat.fib h % 4 = 3 at ha
      change Nat.fib (h+1) % 4 = 1 at hb
      omega
  obtain ⟨p,hp,hp4,hd⟩ := prime_three_factor L hu
  refine ⟨p,hp,hp4,?_,?_⟩
  · rw [Nat.fib_two_mul]
    exact dvd_mul_of_dvd_right hd _
  · intro hd'
    have : p ∣ 2 * Nat.fib (h+1) := by
      have h := dvd_add hd hd'
      dsimp [L] at h
      rwa [Nat.sub_add_cancel (by omega)] at h
    rcases hp.dvd_mul.mp this with h2 | hs
    · have := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    · have hdiv := Nat.dvd_gcd hd' hs
      rw [(Nat.fib_coprime_fib_succ h).gcd_eq_one] at hdiv
      exact hp.not_dvd_one hdiv

/-- A uniform obstruction for any mismatched pair of dyadic index valuations.
The index of the repeated length is divisible by `2^(s+2)`, and the base index is not. -/
theorem fibonacci_dyadic_obstruction (s m n A : ℕ)
    (hm : 2^(s+2) ∣ m) (hn : ¬ 2^(s+2) ∣ n)
    (area : 16*A^2 + Nat.fib n ^ 4 = 4 * Nat.fib n ^ 2 * Nat.fib m ^ 2) : False := by
  obtain ⟨p,hp,hp4,hpd,hpnd⟩ := dyadic_prime s _ rfl
  have hmul : 2*2^(s+1) = (2:ℕ)^(s+2) := by rw [pow_succ (2:ℕ) (s+1),Nat.mul_comm]
  rw [hmul] at hpd
  have hm' : p ∣ Nat.fib m := hpd.trans (Nat.fib_dvd _ _ hm)
  have hn' : ¬p ∣ Nat.fib n := by
    intro hd
    have h := Nat.dvd_gcd hpd hd
    rw [← Nat.fib_gcd] at h
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2^(s+2)) n)
    have hne : j ≠ s+2 := by
      intro hjj
      apply hn
      rw [hjj] at he
      have hdvd := Nat.gcd_dvd_right (2^(s+2)) n
      rwa [he] at hdvd
    rw [he] at h
    exact hpnd (h.trans (Nat.fib_dvd _ _ (pow_dvd_pow 2 (by omega : j ≤ s+1))))
  let : Fact p.Prime := ⟨hp⟩
  have hm0 : (Nat.fib m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hm'
  have hn0 : (Nat.fib n : ZMod p) ≠ 0 := fun h => hn' ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have he : 16*(A : ZMod p)^2 + (Nat.fib n : ZMod p)^4 =
      4*(Nat.fib n : ZMod p)^2*(Nat.fib m : ZMod p)^2 := by
    simpa using congrArg (fun x : ℕ => (x : ZMod p)) area
  rw [hm0] at he
  have hsq : (4*(A : ZMod p))^2 = -((Nat.fib n : ZMod p)^2)^2 := by linear_combination he
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (pow_ne_zero _ hn0) hsq hp4


/-- The precise sorted-side Heron test used in OEIS A236539, with two longer sides equal. -/
theorem fibonacci_dyadic_heron (s m n A : ℕ)
    (hm : 2^(s+2) ∣ m) (hn : ¬2^(s+2) ∣ n) (hlen : Nat.fib n ≤ Nat.fib m) :
    16 * A^2 ≠ (Nat.fib n + Nat.fib m + Nat.fib m) *
      (Nat.fib n + Nat.fib m - Nat.fib m) * (Nat.fib n + Nat.fib m - Nat.fib m) *
      (Nat.fib m + Nat.fib m - Nat.fib n) := by
  intro h
  apply fibonacci_dyadic_obstruction s m n A hm hn
  simp only [Nat.add_sub_cancel] at h
  generalize hb : Nat.fib n = b at *
  generalize hu : Nat.fib m = u at *
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hlen
  rw [hv] at h ⊢
  rw [show b+v+(b+v)-b = b+v+v by omega] at h
  rw [h]
  ring


/-- Equal shorter sides, including the equilateral boundary. -/
def H1 : Prop := ∀ i k A : ℕ, 0 < Nat.fib i → Nat.fib i ≤ Nat.fib k →
  Nat.fib k < Nat.fib i + Nat.fib i → 0 < A →
  16*A^2 = (Nat.fib i+Nat.fib i+Nat.fib k) * (Nat.fib i+Nat.fib i-Nat.fib k) *
    (Nat.fib i+Nat.fib k-Nat.fib i) * (Nat.fib i+Nat.fib k-Nat.fib i) →
  Nat.fib i = 5 ∧ Nat.fib k = 8 ∧ A = 12

/-- Equal longer sides, restricted to the dyadically admissible indices. -/
def H2 : Prop := ∀ i j A : ℕ, 0 < Nat.fib i → Nat.fib i < Nat.fib j → 0 < A →
  (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  16*A^2 ≠ (Nat.fib i+Nat.fib j+Nat.fib j) * (Nat.fib i+Nat.fib j-Nat.fib j) *
    (Nat.fib i+Nat.fib j-Nat.fib j) * (Nat.fib j+Nat.fib j-Nat.fib i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236539.main := by
  intro h₁ h₂ a b c A
  constructor
  · rintro ⟨ha, hab, hbc, ht, hA, ⟨i,rfl⟩, ⟨j,rfl⟩, ⟨k,rfl⟩, h⟩
    by_cases hi : Nat.fib i = Nat.fib j
    · rw [← hi] at hbc ht h ⊢
      obtain ⟨h5,h8,h12⟩ := h₁ i k A ha hbc ht hA h
      exact ⟨h5,h5,h8,h12⟩
    · have hj := (fibonacci_triangle_isosceles i j k hab hbc ht).resolve_left hi
      rw [← hj] at h
      exfalso
      apply h₂ i j A ha (lt_of_le_of_ne hab hi) hA _ h
      intro s hs
      by_contra hns
      exact fibonacci_dyadic_heron s j i A hs hns hab h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨by decide,by decide,by decide,by decide,by decide,
      ⟨5,by decide⟩,⟨5,by decide⟩,⟨6,by decide⟩,by decide⟩

end OMA.R_oeis_a236539_R1

/-!
Step oeis-a236539.R1.H1: an integer-area triangle with two equal shorter Fibonacci sides is (5, 5, 8).
Credit: @xor2k
Heron reduces the case to `fib m * L (m+3)` being a square (L the Lucas numbers), so `L (m+3)` is a
square or twice a square. Cohn's elementary argument (the identity `L (c+2b) + L c = L b * L (c+b)`
for even `b` and primes `p = 3 mod 4` dividing `L k`) leaves only `L 6 = 2 * 3^2`, i.e. (5, 5, 8).
-/

namespace OMA.StepCohnLucasSquares

open Real

def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n+2) => luc (n+1) + luc n

theorem luc_add_two (n : ℕ) : luc (n+2) = luc (n+1) + luc n := rfl

theorem luc_real : ∀ n : ℕ, (luc n : ℝ) = goldenRatio ^ n + goldenConj ^ n
  | 0 => by norm_num [luc]
  | 1 => by
    have := goldenRatio_add_goldenConj
    simp only [luc, pow_one, Nat.cast_one]
    linarith
  | (n+2) => by
    rw [luc_add_two, Nat.cast_add, luc_real (n+1), luc_real n]
    linear_combination (-goldenRatio ^ n) * goldenRatio_sq - goldenConj ^ n * goldenConj_sq

theorem luc_T1 (c b : ℕ) (hb : b % 2 = 0) : luc (c + 2*b) + luc c = luc b * luc (c + b) := by
  have h : (goldenRatio * goldenConj) ^ b = 1 := by
    rw [goldenRatio_mul_goldenConj]
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
    rw [pow_mul]
    norm_num
  have : (luc (c + 2*b) : ℝ) + luc c = luc b * luc (c + b) := by
    rw [luc_real, luc_real, luc_real, luc_real]
    generalize goldenRatio = a at h ⊢
    generalize goldenConj = z at h ⊢
    linear_combination (-(a ^ c + z ^ c)) * h
  exact_mod_cast this

theorem luc_fib : ∀ n : ℕ, luc (n+1) = Nat.fib n + Nat.fib (n+2)
  | 0 => by decide
  | 1 => by decide
  | (n+2) => by
    show luc (n+3) = Nat.fib (n+2) + Nat.fib (n+4)
    have a : luc (n+3) = luc (n+2) + luc (n+1) := luc_add_two (n+1)
    have b : luc (n+2) = Nat.fib (n+1) + Nat.fib (n+3) := luc_fib (n+1)
    have c : luc (n+1) = Nat.fib n + Nat.fib (n+2) := luc_fib n
    have f2 : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
    have f3 : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
    have f4 : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
    omega

theorem luc_fib_rel (m : ℕ) : luc (m+3) = 3 * Nat.fib m + 4 * Nat.fib (m+1) := by
  have b : luc (m+3) = Nat.fib (m+2) + Nat.fib (m+4) := luc_fib (m+2)
  have f2 : Nat.fib (m+2) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
  have f3 : Nat.fib (m+3) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two
  have f4 : Nat.fib (m+4) = Nat.fib (m+2) + Nat.fib (m+3) := Nat.fib_add_two
  omega

-- Two matching initial residues determine the entire shifted recurrence.
theorem luc_period (d t : ℕ) (h₀ : luc t % d = 2 % d)
    (h₁ : luc (t + 1) % d = 1 % d) (n : ℕ) : luc n % d = luc (n % t) % d := by
  have shift : Function.Periodic (fun i => luc i % d) t := by
    intro i
    change luc (i + t) % d = luc i % d
    rw [add_comm]
    induction i using Nat.twoStepInduction with
    | zero => exact h₀
    | one => exact h₁
    | more i a b =>
      rw [← add_assoc, luc_add_two, luc_add_two i, Nat.add_mod, add_assoc t i 1,
        a, b, ← Nat.add_mod]
  exact (shift.map_mod_nat n).symm

theorem luc_mod4 (n : ℕ) : luc n % 4 = luc (n % 6) % 4 :=
  luc_period 4 6 (by decide) (by decide) n

theorem luc_mod3 (n : ℕ) : luc n % 3 = luc (n % 8) % 3 :=
  luc_period 3 8 (by decide) (by decide) n

theorem luc_mod8 (n : ℕ) : luc n % 8 = luc (n % 12) % 8 :=
  luc_period 8 12 (by decide) (by decide) n

theorem luc_k_mod4 (k : ℕ) (h2 : k % 2 = 0) (h3 : k % 3 ≠ 0) : luc k % 4 = 3 := by
  rw [luc_mod4]
  rcases (by omega : k % 6 = 2 ∨ k % 6 = 4) with h | h <;> rw [h] <;> decide

theorem luc_even_mod4 (n : ℕ) (h2 : n % 2 = 0) : luc n % 4 = 2 ∨ luc n % 4 = 3 := by
  rw [luc_mod4]
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4) with h | h | h <;> rw [h] <;> decide

theorem luc_even_idx (n : ℕ) (h : luc n % 2 = 0) : n % 6 = 0 ∨ n % 6 = 3 := by
  have h4 := luc_mod4 n
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)
    with e | e | e | e | e | e <;> rw [e] at h4 <;> norm_num [luc] at h4 <;> omega

theorem luc_k_mod3 (k : ℕ) (h : k % 4 = 0) : luc k % 3 ≠ 0 := by
  rw [luc_mod3]
  rcases (by omega : k % 8 = 0 ∨ k % 8 = 4) with e | e <;> rw [e] <;> decide

theorem luc_odd_mod8 (n : ℕ) (h : n % 6 = 3) : luc n % 8 = 4 := by
  rw [luc_mod8]
  rcases (by omega : n % 12 = 3 ∨ n % 12 = 9) with e | e <;> rw [e] <;> decide

theorem prime_three_factor : ∀ a : ℕ, a % 4 = 3 →
    ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ a := by
  apply Nat.recOnMul
  · norm_num
  · norm_num
  · exact fun p hp h => ⟨p, hp, h, dvd_rfl⟩
  · intro a b ha hb hh
    have h : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [Nat.mul_mod] at hh
      have aa := Nat.mod_lt a (by decide : 0 < 4)
      have bb := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *
    rcases h with h | h
    · obtain ⟨p, hp, he, hd⟩ := ha h
      exact ⟨p, hp, he, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p, hp, he, hd⟩ := hb h
      exact ⟨p, hp, he, dvd_mul_of_dvd_right hd _⟩

theorem final_contra (M : ℕ) (hM : M % 4 = 3) (x : ℤ) (u : ℕ) (hu : Nat.Coprime u M)
    (h : (M : ℤ) ∣ x ^ 2 + (u : ℤ) ^ 2) : False := by
  obtain ⟨p, hp, hp4, hpM⟩ := prime_three_factor M hM
  have : Fact p.Prime := ⟨hp⟩
  have hpu : ¬ p ∣ u := by
    intro hd
    have hc : Nat.Coprime p u := (Nat.Coprime.coprime_dvd_right hpM hu).symm
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)
  have h0 : ((x ^ 2 + (u : ℤ) ^ 2 : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.mpr hpM).trans h
  push_cast at h0
  have hu0 : (u : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpu
  have hxy : (x : ZMod p) ^ 2 = -(u : ZMod p) ^ 2 := by linear_combination h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hu0 hxy hp4

theorem decomp (d : ℕ) (hd : 0 < d) (h4 : 4 ∣ d) :
    ∃ k t, d = 2*k + 4*k*t ∧ 0 < k ∧ k % 2 = 0 ∧ k % 3 ≠ 0 ∧ (8 ∣ d → k % 4 = 0) := by
  obtain ⟨e, d', h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 3 (by norm_num)
  have hodd : Odd (3 ^ e) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := hodd
  have hcop : ∀ q, Nat.Coprime q 3 → q ∣ 3 ^ e * d' → q ∣ d' :=
    fun q hq hqd => (Nat.Coprime.pow_right e hq).dvd_of_dvd_mul_left hqd
  obtain ⟨j, rfl⟩ := hcop 4 (by decide) h4
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp at hd
    · exact h0
  refine ⟨2 * j, t, ?_, by omega, by omega, by omega, ?_⟩
  · rw [ht]; ring
  · intro h8
    have := hcop 8 (by decide) h8
    omega

theorem cong_step (c k : ℕ) (hk : k % 2 = 0) : (luc k : ℤ) ∣ luc (c + 2*k) + luc c :=
  ⟨luc (c + k), by exact_mod_cast luc_T1 c k hk⟩

theorem cong_period (c k t : ℕ) (hk : k % 2 = 0) :
    (luc k : ℤ) ∣ (luc (c + 4*k*t) : ℤ) - luc c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := cong_step (c + 4*k*t) k hk
    have h2 := cong_step (c + 4*k*t + 2*k) k hk
    have e1 : c + 4*k*(t+1) = c + 4*k*t + 2*k + 2*k := by ring
    rw [e1]
    have key := dvd_add (dvd_sub h2 h1) ih
    rwa [show ∀ a b c d : ℤ, a + b - (b + c) + (c - d) = a - d from
      fun a b c d => by ring] at key

theorem cong_odd (r k t : ℕ) (hk : k % 2 = 0) :
    (luc k : ℤ) ∣ (luc (r + 2*k + 4*k*t) : ℤ) + luc r := by
  have key := dvd_add (cong_period (r + 2*k) k t hk) (cong_step r k hk)
  rwa [show ∀ a b c : ℤ, a - b + (b + c) = a + c from
    fun a b c => by ring] at key

theorem sq_mod4 (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases x % 4 <;> simp

theorem two_sq_mod8 (y : ℕ) : (2 * y ^ 2) % 8 = 0 ∨ (2 * y ^ 2) % 8 = 2 := by
  rw [Nat.mul_mod, Nat.pow_mod]
  have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases y % 8 <;> simp

theorem coprime_two (M : ℕ) (h : M % 4 = 3) : Nat.Coprime 2 M :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)

theorem coprime_six (M : ℕ) (h : M % 4 = 3) (h3 : M % 3 ≠ 0) : Nat.Coprime 6 M := by
  have a := coprime_two M h
  have b : Nat.Coprime 3 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  exact Nat.Coprime.mul_left a b

theorem luc_sq (n x : ℕ) (h : luc n = x ^ 2) : n = 1 ∨ n = 3 := by
  by_contra hne
  have hx : (luc n : ℤ) = (x : ℤ) ^ 2 := by exact_mod_cast h
  rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3) with h2 | h2 | h2
  · have h1 := luc_even_mod4 n h2
    have h3 := sq_mod4 x
    omega
  · obtain ⟨k, t, hd, hk0, hk2, hk3, -⟩ := decomp (n - 1) (by omega) (by omega)
    have hn : 1 + 2*k + 4*k*t = n := by omega
    have hc := cong_odd 1 k t hk2
    rw [hn, hx] at hc
    have e1 : (luc 1 : ℤ) = ((1 : ℕ) : ℤ) ^ 2 := by norm_num [luc]
    rw [e1] at hc
    exact final_contra (luc k) (luc_k_mod4 k hk2 hk3) x 1 (Nat.coprime_one_left _) hc
  · obtain ⟨k, t, hd, hk0, hk2, hk3, -⟩ := decomp (n - 3) (by omega) (by omega)
    have hn : 3 + 2*k + 4*k*t = n := by omega
    have hc := cong_odd 3 k t hk2
    rw [hn, hx] at hc
    have e1 : (luc 3 : ℤ) = ((2 : ℕ) : ℤ) ^ 2 := by norm_num [luc]
    rw [e1] at hc
    have hk := luc_k_mod4 k hk2 hk3
    exact final_contra (luc k) hk x 2 (coprime_two _ hk) hc

theorem luc_two_sq (n y : ℕ) (h : luc n = 2 * y ^ 2) : n = 0 ∨ n = 6 := by
  by_contra hne
  have hy : 2 * (luc n : ℤ) = ((2 * y : ℕ) : ℤ) ^ 2 := by
    rw [show (luc n : ℤ) = 2 * (y : ℤ) ^ 2 by exact_mod_cast h]
    push_cast
    ring
  rcases luc_even_idx n (by omega) with h6 | h6
  · rcases (by omega : n % 4 = 0 ∨ n % 8 = 6 ∨ n % 8 = 2) with h4 | h4 | h4
    · obtain ⟨k, t, hd, hk0, hk2, hk3, -⟩ := decomp n (by omega) (by omega)
      have hc := cong_odd 0 k t hk2
      rw [show 0 + 2*k + 4*k*t = n by omega] at hc
      have hk := luc_k_mod4 k hk2 hk3
      apply final_contra (luc k) hk ((2 * y : ℕ) : ℤ) 2 (coprime_two _ hk)
      rw [← hy]
      have e0 : (luc 0 : ℤ) = 2 := by norm_num [luc]
      rw [e0] at hc
      have := dvd_mul_of_dvd_right hc 2
      rwa [show (2 : ℤ) * (luc n + 2) = 2 * luc n + ((2 : ℕ) : ℤ) ^ 2 by push_cast; ring] at this
    · obtain ⟨k, t, hd, hk0, hk2, hk3, hk8⟩ := decomp (n - 6) (by omega) (by omega)
      have hk4 := hk8 (by omega)
      have hc := cong_odd 6 k t hk2
      rw [show 6 + 2*k + 4*k*t = n by omega] at hc
      have hk := luc_k_mod4 k hk2 hk3
      apply final_contra (luc k) hk ((2 * y : ℕ) : ℤ) 6 (coprime_six _ hk (luc_k_mod3 k hk4))
      rw [← hy]
      have e0 : (luc 6 : ℤ) = 18 := by norm_num [luc]
      rw [e0] at hc
      have := dvd_mul_of_dvd_right hc 2
      rwa [show (2 : ℤ) * (luc n + 18) = 2 * luc n + ((6 : ℕ) : ℤ) ^ 2 by push_cast; ring] at this
    · obtain ⟨k, t, hd, hk0, hk2, hk3, hk8⟩ := decomp (n + 6) (by omega) (by omega)
      have hk4 := hk8 (by omega)
      have hper := cong_period (2*k - 6) k t hk2
      rw [show 2*k - 6 + 4*k*t = n by omega] at hper
      have hbase : (luc k : ℤ) ∣ (luc (2*k - 6) : ℤ) + 18 := by
        rcases (by omega : k = 4 ∨ 8 ≤ k) with e | e
        · subst e
          norm_num [luc]
        · have h1 := luc_T1 6 (k - 6) (by omega)
          rw [show 6 + 2*(k-6) = 2*k - 6 by omega, show 6 + (k-6) = k by omega,
            show luc 6 = 18 by decide] at h1
          exact Dvd.intro_left (luc (k - 6) : ℤ) (by exact_mod_cast h1.symm)
      have hc := dvd_add hper hbase
      rw [show ∀ a b : ℤ, a - b + (b + 18) = a + 18 from fun a b => by ring] at hc
      have hk := luc_k_mod4 k hk2 hk3
      apply final_contra (luc k) hk ((2 * y : ℕ) : ℤ) 6 (coprime_six _ hk (luc_k_mod3 k hk4))
      rw [← hy]
      have := dvd_mul_of_dvd_right hc 2
      rwa [show (2 : ℤ) * (luc n + 18) = 2 * luc n + ((6 : ℕ) : ℤ) ^ 2 by push_cast; ring] at this
  · have h8 := luc_odd_mod8 n h6
    have := two_sq_mod8 y
    omega

theorem coprime_sq (a b s : ℕ) (hab : Nat.Coprime a b) (h : a * b = s ^ 2) : ∃ y, b = y ^ 2 := by
  have h' : b * a = s ^ 2 := by rw [Nat.mul_comm]; exact h
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab.symm) h'

theorem dvd_four (g : ℕ) (h : g ∣ 4) : g = 1 ∨ g = 2 ∨ g = 4 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases g <;> omega

theorem fib_luc_sq (m s : ℕ) (hm : 0 < m) (h : Nat.fib m * luc (m+3) = s ^ 2) :
    ∃ y, luc (m+3) = y ^ 2 ∨ luc (m+3) = 2 * y ^ 2 := by
  have hF : 0 < Nat.fib m := Nat.fib_pos.mpr hm
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (Nat.fib m) (luc (m+3)) := ⟨_, rfl⟩
  have hgF : g ∣ Nat.fib m := hg ▸ Nat.gcd_dvd_left _ _
  have hgL : g ∣ luc (m+3) := hg ▸ Nat.gcd_dvd_right _ _
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ hF
  have hg4 : g ∣ 4 := by
    have h1 : g ∣ 3 * Nat.fib m + 4 * Nat.fib (m+1) := by rw [← luc_fib_rel]; exact hgL
    have h2 : g ∣ 4 * Nat.fib (m+1) := (Nat.dvd_add_right (dvd_mul_of_dvd_right hgF 3)).mp h1
    have cop : Nat.Coprime g (Nat.fib (m+1)) :=
      Nat.Coprime.coprime_dvd_left hgF (Nat.fib_coprime_fib_succ m)
    exact cop.dvd_of_dvd_mul_right h2
  obtain ⟨F', hF'⟩ := hgF
  obtain ⟨L', hL'⟩ := hgL
  have cop : Nat.Coprime F' L' := by
    have e : g * Nat.gcd F' L' = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hF', ← hL', ← hg, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg0 e
  rw [hF', hL'] at h
  have hgs : g ∣ s := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨F' * L', by rw [← h]; ring⟩
  obtain ⟨s', hs'⟩ := hgs
  have e2 : F' * L' = s' ^ 2 := by
    have : g ^ 2 * (F' * L') = g ^ 2 * s' ^ 2 := by
      calc g ^ 2 * (F' * L') = g * F' * (g * L') := by ring
        _ = s ^ 2 := h
        _ = g ^ 2 * s' ^ 2 := by rw [hs']; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg0 2) this
  obtain ⟨y, hy⟩ := coprime_sq F' L' s' cop e2
  rcases dvd_four g hg4 with e | e | e
  · exact ⟨y, Or.inl (by rw [hL', hy, e]; ring)⟩
  · exact ⟨y, Or.inr (by rw [hL', hy, e])⟩
  · exact ⟨2 * y, Or.inl (by rw [hL', hy, e]; ring)⟩

theorem key (m s : ℕ) (hm : 0 < m) (h : Nat.fib m * luc (m+3) = s ^ 2) : m = 3 := by
  obtain ⟨y, hy | hy⟩ := fib_luc_sq m s hm h
  · rcases luc_sq _ _ hy with h1 | h1 <;> omega
  · rcases luc_two_sq _ _ hy with h1 | h1 <;> omega

theorem no_three_sq (x y : ℕ) (hy : 0 < y) (h : x ^ 2 = 3 * y ^ 2) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx : x ≠ 0 := by
    rintro rfl
    have : 0 < 3 * y ^ 2 := by positivity
    omega
  have h3 := congrArg (padicValNat 3) h
  rw [padicValNat.pow, padicValNat.mul (by norm_num) (pow_ne_zero 2 hy.ne'), padicValNat.pow,
    padicValNat_self] at h3
  omega

theorem h1_proof : OMA.R_oeis_a236539_R1.H1 := by
  intro i k A ha hle hlt hA h
  rw [show Nat.fib i + Nat.fib k - Nat.fib i = Nat.fib k by omega] at h
  rcases hle.eq_or_lt with heq | hlt'
  · exfalso
    rw [← heq, show Nat.fib i + Nat.fib i - Nat.fib i = Nat.fib i by omega] at h
    apply no_three_sq (4 * A) (Nat.fib i ^ 2) (pow_pos ha 2)
    calc (4 * A) ^ 2 = 16 * A ^ 2 := by ring
      _ = _ := h
      _ = _ := by ring
  · have hik : i < k := by
      by_contra hc
      have := Nat.fib_mono (show k ≤ i by omega)
      omega
    have hk : k = i + 1 := by
      by_contra hc
      have h1 : Nat.fib (i+2) ≤ Nat.fib k := Nat.fib_mono (by omega)
      have h2 : Nat.fib (i+2) = Nat.fib i + Nat.fib (i+1) := Nat.fib_add_two
      have h3 : Nat.fib i ≤ Nat.fib (i+1) := Nat.fib_le_fib_succ
      omega
    subst hk
    have hi2 : 2 ≤ i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with e | e | e
      · subst e; simp at ha
      · subst e; exact absurd hlt' (by decide)
      · exact e
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with e | e
      · subst e; exact absurd hlt (by decide)
      · exact e
    have f2 : Nat.fib (m+2) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
    have f3 : Nat.fib (m+2+1) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two
    have f4 : Nat.fib (m+4) = Nat.fib (m+2) + Nat.fib (m+2+1) := Nat.fib_add_two
    have hL : luc (m+3) = Nat.fib (m+2) + Nat.fib (m+4) := luc_fib (m+2)
    have e1 : Nat.fib (m+2) + Nat.fib (m+2) + Nat.fib (m+2+1) = luc (m+3) := by omega
    have e2 : Nat.fib (m+2) + Nat.fib (m+2) - Nat.fib (m+2+1) = Nat.fib m := by omega
    rw [e1, e2] at h
    have hc : 0 < Nat.fib (m+2+1) := Nat.fib_pos.mpr (by omega)
    obtain ⟨c, hc'⟩ : ∃ c, Nat.fib (m+2+1) = c := ⟨_, rfl⟩
    rw [hc'] at h hc
    have hsq : (4 * A) ^ 2 = c ^ 2 * (Nat.fib m * luc (m+3)) := by
      calc (4 * A) ^ 2 = 16 * A ^ 2 := by ring
        _ = _ := h
        _ = _ := by ring
    obtain ⟨s, hs⟩ : c ∣ 4 * A := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hsq⟩
    have hs2 : Nat.fib m * luc (m+3) = s ^ 2 := by
      have : c ^ 2 * (Nat.fib m * luc (m+3)) = c ^ 2 * s ^ 2 := by rw [← hsq, hs]; ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hc 2) this
    have hm3 := key m s hm hs2
    subst hm3
    have hc8 : c = 8 := by rw [← hc']; decide
    subst hc8
    have hl6 : luc (3+3) = 18 := by decide
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [hl6, hf3] at h
    have hA2 : A ^ 2 = 12 ^ 2 := by omega
    refine ⟨by decide, rfl, ?_⟩
    exact Nat.pow_left_injective two_ne_zero hA2

end OMA.StepCohnLucasSquares

theorem oeis_a236539_R1_H1 : OMA.R_oeis_a236539_R1.H1 :=
  OMA.StepCohnLucasSquares.h1_proof

-- Reduction oeis-a236539.R1.H2.R3 of step oeis-a236539.R1.H2
-- Credit: @RoaringRagnar

/-! Aryan Poonacha's `oeis-a236539.R1.H2.R1` normalizes Heron's
identity to two primitive Pythagorean orientations and gives the lower bound
`j + max 2 (i.gcd j) + 4 ≤ 2*i`. Catalan's identity and the Fibonacci addition
formula then rule out `4*i ≤ 3*j` uniformly in both orientations. -/

namespace OMA.R_oeis_a236539_R1_H2_R3

private theorem fib_square_le (n : ℕ) : (Nat.fib (n + 1)) ^ 2 ≤ Nat.fib (2 * n + 1) := by
  rw [show 2 * n + 1 = n + n + 1 by omega, Nat.fib_add]
  nlinarith only [Nat.zero_le (Nat.fib n * Nat.fib n)]

private theorem fib_sum_le (m n : ℕ) :
    Nat.fib (m + n + 1) ≤ 2 * Nat.fib (m + 1) * Nat.fib (n + 1) := by
  rw [Nat.fib_add]
  have h := Nat.mul_le_mul (Nat.fib_le_fib_succ (n := m)) (Nat.fib_le_fib_succ (n := n))
  nlinarith only [h]

private theorem fourth_le_cubic {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : 4 * i ≤ 3 * j) :
    (Nat.fib i) ^ 4 ≤ 4 * (Nat.fib j) ^ 3 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  calc
    Nat.fib (i + 1) ^ 4 = (Nat.fib (i + 1) ^ 2) ^ 2 := by ring
    _ ≤ Nat.fib (2 * i + 1) ^ 2 := Nat.pow_le_pow_left (fib_square_le i) 2
    _ ≤ Nat.fib (2 * (2 * i) + 1) := fib_square_le (2 * i)
    _ ≤ Nat.fib (2 * j + j + 1) := Nat.fib_mono (by omega)
    _ ≤ 2 * Nat.fib (2 * j + 1) * Nat.fib (j + 1) := fib_sum_le (2 * j) j
    _ ≤ 2 * (2 * Nat.fib (j + 1) * Nat.fib (j + 1)) * Nat.fib (j + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by simpa [two_mul] using fib_sum_le j j))
    _ = 4 * Nat.fib (j + 1) ^ 3 := by ring

private theorem fibonacci_mod_four (n : ℕ) : Nat.fib (n + 6) % 4 = Nat.fib n % 4 := by
  rw [show n + 6 = n + 5 + 1 by omega, Nat.fib_add]
  norm_num [show Nat.fib 5 = 5 by decide, show Nat.fib 6 = 8 by decide]
  omega

private theorem odd_fibonacci_not_divisible (n : ℕ) (hn : Odd n) :
    ¬ (4 : ℤ) ∣ (Nat.fib n : ℤ) := by
  have hmod : Nat.fib n % 4 ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < 6
      · have hoddmod := Nat.odd_iff.mp hn
        interval_cases n <;> first | omega | decide
      · have hrep : n - 6 + 6 = n := by omega
        have hperiod := fibonacci_mod_four (n - 6)
        rw [hrep] at hperiod
        have hodd : Odd (n - 6) := by
          obtain ⟨w, hw⟩ := hn
          exact ⟨w - 3, by omega⟩
        rw [hperiod]
        exact ih (n - 6) (by omega) hodd
  intro h
  exact hmod (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h))

private theorem no_square_from_small_multiple {a b k e f : ℤ} {s : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (hab : a ≤ b)
    (hSquare : a ^ 2 + k ^ 2 = 4 * b ^ 2)
    (hCatalan : a ^ 2 = b * e + (-1 : ℤ) ^ s * f ^ 2)
    (hFourth : a ^ 4 ≤ 4 * b ^ 3) (hf : 2 * f ^ 2 ≤ b)
    (he : Odd s → ¬ (4 : ℤ) ∣ e) : False := by
  have hkUpper : k < 2 * b := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ k + 2 * b)
    have haSquare : 0 < a ^ 2 := by positivity
    nlinarith only [hmul, hSquare, haSquare]
  have hkLower : b ≤ k := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (by positivity : 0 < b + k)
    have hAA := mul_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ b + a)
    have hbSquare : 0 < b ^ 2 := by positivity
    nlinarith only [hmul, hAA, hSquare, hbSquare]
  let t := 2 * b - k
  have ht : 0 < t := by dsimp [t]; omega
  have htb : t ≤ b := by dsimp [t]; omega
  have hI : t * (4 * b - t) = a ^ 2 := by
    dsimp [t]
    nlinarith only [hSquare]
  have hThree : 3 * b * t ≤ a ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr htb) ht.le
    nlinarith only [hmul, hI]
  have hNine : (9 * t ^ 2) * b ^ 2 ≤ (4 * b) * b ^ 2 := by
    calc
      _ = (3 * b * t) * (3 * b * t) := by ring
      _ ≤ a ^ 2 * a ^ 2 := mul_le_mul hThree hThree (by positivity) (by positivity)
      _ = a ^ 4 := by ring
      _ ≤ 4 * b ^ 3 := hFourth
      _ = _ := by ring
  have htSmall : 2 * t ^ 2 < b := by
    have hh := le_of_mul_le_mul_right hNine (by positivity : 0 < b ^ 2)
    nlinarith only [hh, hb, sq_nonneg t]
  have hLink : b * (4 * t - e) = t ^ 2 + (-1 : ℤ) ^ s * f ^ 2 := by
    nlinarith only [hI, hCatalan]
  have bounded : -(b : ℤ) < b * (4 * t - e) ∧ b * (4 * t - e) < b := by
    rw [hLink]
    rcases Nat.even_or_odd s with hv | ho
    · rw [hv.neg_one_pow]
      constructor <;> nlinarith only [htSmall, hf, sq_nonneg t, sq_nonneg f, hb]
    · rw [ho.neg_one_pow]
      constructor <;> nlinarith only [htSmall, hf, sq_nonneg t, sq_nonneg f, hb]
  have hZero : 4 * t - e = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 4 * t - e ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hle hb.le
      nlinarith only [hmul, bounded.1]
    · have hle : 1 ≤ 4 * t - e := by omega
      have hmul := mul_le_mul_of_nonneg_left hle hb.le
      nlinarith only [hmul, bounded.2]
  rcases Nat.even_or_odd s with hv | ho
  · rw [hZero, mul_zero, hv.neg_one_pow] at hLink
    have htSquare : 0 < t ^ 2 := by positivity
    nlinarith only [hLink, htSquare, sq_nonneg f]
  · exact he ho ⟨t, by omega⟩

/-- Exclusion in the wide-gap part of the longer-equal-side Fibonacci triangle case. -/
private theorem no_square_wide_gap {i j : ℕ} (hi : i < j)
    (hs : j + 2 ≤ 2 * i) (hg : 4 * i ≤ 3 * j) (k : ℕ) :
    (Nat.fib i : ℤ) ^ 2 + (k : ℤ) ^ 2 ≠ 4 * (Nat.fib j : ℤ) ^ 2 := by
  intro hSquare
  let r := j - i
  let s := 2 * i - j
  have hiEq : s + r = i := by dsimp [r, s]; omega
  have hjEq : s + 2 * r = j := by dsimp [r, s]; omega
  have hCatalan := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (s : ℤ) (r : ℤ)
  have hcast : ((s + 2 * r : ℕ) : ℤ) = (s : ℤ) + 2 * (r : ℤ) := by push_cast; rfl
  have hCatalanNat : (Nat.fib (s + r) : ℤ) ^ 2 - (Nat.fib s : ℤ) * (Nat.fib (s + 2 * r) : ℤ) =
      (-1 : ℤ) ^ s * (Nat.fib r : ℤ) ^ 2 := by
    simpa only [← Nat.cast_add, ← hcast, Int.fib_natCast, Int.natAbs_natCast] using hCatalan
  rw [hiEq, hjEq] at hCatalanNat
  have hfSmall : 2 * Nat.fib r ^ 2 ≤ Nat.fib j := by
    have hd : 2 * r + 1 ≤ j := by dsimp [r]; omega
    have hF := Nat.fib_add r r
    have hmono := Nat.pow_le_pow_left (Nat.fib_le_fib_succ (n := r)) 2
    have hle : 2 * Nat.fib r ^ 2 ≤ Nat.fib (r + r + 1) := by nlinarith only [hF, hmono]
    exact hle.trans (Nat.fib_mono (by omega))
  apply no_square_from_small_multiple (s := s) (a := (Nat.fib i : ℤ))
    (b := (Nat.fib j : ℤ)) (k := (k : ℤ)) (e := (Nat.fib s : ℤ)) (f := (Nat.fib r : ℤ))
  · exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < i)
  · exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < j)
  · positivity
  · exact_mod_cast Nat.fib_mono hi.le
  · exact hSquare
  · linarith only [hCatalanNat]
  · exact_mod_cast fourth_le_cubic (by omega : 0 < i) (by omega : 0 < j) hg
  · exact_mod_cast hfSmall
  · exact odd_fibonacci_not_divisible s

/-! The two private normalization lemmas below are copied from Aryan
Poonacha's merged `oeis-a236539.R1.H2.R1`. The checker permits the generated
parent import and Mathlib imports. -/

/-- Extract the primitive half-base, altitude and hypotenuse from Heron's equation. -/
private theorem normalize_heron (b u A : ℕ) (hb : 0 < b) (hbu : b < u)
    (h : 16*A^2 = (b+u+u)*(b+u-u)*(b+u-u)*(u+u-b)) :
    ∃ x y z : ℕ, b = 2 * (b.gcd u) * x ∧ u = (b.gcd u) * z ∧
      x.Coprime y ∧ x^2 + y^2 = z^2 := by
  let d := b.gcd u
  let B := b / d
  let z := u / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left u hb
  have hb' : d * B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b u)
  have hu' : d * z = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right b u)
  have hc : B.Coprime z := Nat.coprime_div_gcd_div_gcd hd
  have hB : B < z := by
    apply lt_of_mul_lt_mul_left (a := d)
    · simpa only [hb', hu'] using hbu
    · exact Nat.zero_le _
  let v := 2*z-B
  have hv : v + B = 2*z := Nat.sub_add_cancel (by omega)
  have hs : u+u-b = d*v := by
    dsimp [v]
    rw [Nat.mul_sub, ← hb', ← hu']
    ring_nf
  have he : (4*A)^2 = (b*d)^2 * ((B+2*z)*v) := by
    simp only [Nat.add_sub_cancel] at h
    calc
      (4*A)^2 = 16*A^2 := by ring
      _ = _ := h
      _ = (b*d)^2 * ((B+2*z)*v) := by
        rw [hs, ← hb', ← hu']
        ring
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (b*d)^2 ∣ (4*A)^2 from ⟨_,he⟩)
  have hw' : w^2 = (B+2*z)*v := by
    rw [hw, mul_pow] at he
    exact Nat.mul_left_cancel (by positivity) he
  have hright : w^2 + B^2 = 4*z^2 := by
    calc
      w^2 + B^2 = (B+2*z)*v + B^2 := by rw [hw']
      _ = (2*z)^2 := by rw [← hv]; ring
      _ = 4*z^2 := by ring
  have mods (a : ℕ) : a^2 % 4 = a % 2 := by
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    calc
      a^2 % 4 = (a%4)^2 % 4 := Nat.pow_mod ..
      _ = (a%4) % 2 := by interval_cases a % 4 <;> decide
      _ = a % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have even : w % 2 = 0 ∧ B % 2 = 0 := by
    have hr := congrArg (fun t : ℕ => t % 4) hright
    change (w^2+B^2)%4 = (4*z^2)%4 at hr
    rw [Nat.add_mod, mods, mods, Nat.mul_mod_right] at hr
    omega
  let x := B/2
  let y := w/2
  have hx : 2*x = B := by dsimp [x]; omega
  have hy : 2*y = w := by dsimp [y]; omega
  have ht : x^2 + y^2 = z^2 := by rw [← hx, ← hy] at hright; nlinarith
  have hp : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa [sq] using ht)
  have hdiv : x.gcd y ∣ z := by
    exact Int.natCast_dvd_natCast.mp (by simpa only [Int.gcd_natCast_natCast] using hp.gcd_dvd)
  have hcop : x.Coprime y :=
    Nat.eq_one_of_dvd_coprimes hc ((Nat.gcd_dvd_left x y).trans ⟨2, by omega⟩) hdiv
  refine ⟨x,y,z,?_,hu'.symm,hcop,ht⟩
  change b = 2*d*x
  calc
    b = d*B := hb'.symm
    _ = 2*d*x := by rw [← hx]; ring

/-- The height is an integer strictly below the hypotenuse. -/
private theorem square_spacing {x y z : ℕ} (hx : 0 < x) (h : x^2 + y^2 = z^2) :
    2*z ≤ x^2 + 1 := by
  have hy : y < z := by nlinarith [sq_pos_of_pos hx]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show y+1 ≤ z by omega)
  rw [hk] at h ⊢
  nlinarith

/-- Compare the square spacing in the primitive triangle with the Fibonacci addition law. -/
private theorem index_bound (i j g x y z : ℕ) (hi : 0 < Nat.fib i)
    (hij : Nat.fib i < Nat.fib j) (hb : Nat.fib i = 2*Nat.fib g*x)
    (hu : Nat.fib j = Nat.fib g*z) (ht : x^2+y^2=z^2) :
    j + max 2 g + 4 ≤ 2*i := by
  have hx : 0 < x := by
    by_contra! hh
    rw [show x = 0 by omega, Nat.mul_zero] at hb
    omega
  have hd : 0 < Nat.fib g := by
    by_contra! hh
    rw [show Nat.fib g = 0 by omega, Nat.mul_zero, Nat.zero_mul] at hb
    omega
  have hz : 2*x < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := Nat.fib g)
    simpa [hb,hu,mul_assoc,mul_left_comm,mul_comm] using hij
  have hgap := square_spacing hx ht
  -- Clearing the common scale will give 5 F_j F_g < F_i².
  have hsmall : 5*z < 4*x^2 := by omega
  have hprod : 5 * (Nat.fib j * Nat.fib g) < Nat.fib i^2 := by
    rw [hu,hb]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos hd)]
  have hi3 : 3 ≤ i := by
    by_contra! hl
    have hle := Nat.fib_mono (show i ≤ 2 by omega)
    change Nat.fib i ≤ 1 at hle
    have := Nat.mul_le_mul (show 1 ≤ Nat.fib g by omega) (show 1 ≤ x by omega)
    rw [mul_assoc] at hb
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi3
  have hsum : Nat.fib (3+n) = Nat.fib n + 2*Nat.fib (n+1) := by
    rw [show 3+n = (n+1)+2 by omega, Nat.fib_add_two, @Nat.fib_add_two n]
    omega
  -- Cauchy–Schwarz applied to F_n + 2 F_(n+1).
  have hsq : Nat.fib (3+n)^2 ≤ 5*Nat.fib (2*n+1) := by
    rw [hsum, Nat.fib_two_mul_add_one]
    nlinarith [sq_nonneg (2*(Nat.fib n : ℤ) - Nat.fib (n+1))]
  have hlim : Nat.fib j * Nat.fib g < Nat.fib (2*n+1) := by omega
  have hj : 0 < j := Nat.fib_pos.mp (by omega)
  by_cases hg : g ≤ 2
  · rw [max_eq_left hg]
    have hidx : j < 2*n+1 := lt_of_not_ge fun h =>
      (hlim.trans_le (Nat.fib_mono h)).not_ge (Nat.le_mul_of_pos_right _ hd)
    omega
  · rw [max_eq_right (by omega : 2 ≤ g)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ g by omega)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hshift : Nat.fib (t+1+k) ≤ Nat.fib (t+1) * Nat.fib (2+k) := by
      rw [show t+1+k=t+k+1 by omega, Nat.fib_add, show 2+k=k+2 by omega,
        Nat.fib_add_two, Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ Nat.fib_le_fib_succ) _
    have hidx : t+1+k < 2*n+1 := lt_of_not_ge fun h =>
      (hshift.trans_lt hlim).not_ge (Nat.fib_mono h)
    omega

/-- The wide-gap exclusion leaves the difference-of-squares orientation at near indices. -/
def H1 : Prop := ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
  3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  m.gcd n = 1 → m % 2 ≠ n % 2 →
  (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
  (Nat.fib i : ℤ) ≠ 2 * Nat.fib (i.gcd j) * (m^2-n^2)

/-- The wide-gap exclusion leaves the product orientation at near indices. -/
def H2 : Prop := ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
  3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  m.gcd n = 1 → m % 2 ≠ n % 2 →
  (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
  (Nat.fib i : ℤ) ≠ 4 * Nat.fib (i.gcd j) * m * n

theorem main : H1 → H2 → OMA.R_oeis_a236539_R1.H2 := by
  intro h₁ h₂ i j A hi hij _ hdy h
  obtain ⟨x,y,z,hb,hu,hc,ht⟩ := normalize_heron _ _ A hi hij h
  rw [← Nat.fib_gcd] at hb hu
  let d := Nat.fib (i.gcd j)
  change Nat.fib i = 2*d*x at hb
  change Nat.fib j = d*z at hu
  have hbound := index_bound i j (i.gcd j) x y z hi hij hb hu ht
  have hindex : i < j := lt_of_not_ge (fun hj => (Nat.fib_mono hj).not_gt hij)
  by_cases hwide : 4*i ≤ 3*j
  · have hsq : Nat.fib i ^ 2 + (2*d*y)^2 = 4 * Nat.fib j ^ 2 := by
      rw [hb, hu]
      calc
        (2*d*x)^2 + (2*d*y)^2 = (2*d)^2 * (x^2 + y^2) := by ring
        _ = 4 * (d*z)^2 := by rw [ht]; ring
    exact no_square_wide_gap hindex (by omega) (by omega) (2*d*y) (by exact_mod_cast hsq)
  · have hnear : 3*j < 4*i := by omega
    have hp : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
      unfold PythagoreanTriple
      exact_mod_cast (show x*x+y*y=z*z by simpa [sq] using ht)
    obtain ⟨m,n,legs,hz,hm,parity⟩ := PythagoreanTriple.coprime_classification.mp
      ⟨hp, by simpa only [Int.gcd_natCast_natCast] using hc⟩
    have hzpos : 0 < z := by
      by_contra! hn
      have : z = 0 := by omega
      simp [this] at hu
      omega
    have hsum : (z : ℤ) = m^2+n^2 := hz.resolve_right (by
      have : (0 : ℤ) < z := by exact_mod_cast hzpos
      nlinarith [sq_nonneg m, sq_nonneg n])
    have hpar : m%2 ≠ n%2 := by rcases parity with h | h <;> omega
    have hleg : (Nat.fib i : ℤ) = 2*(d : ℤ)*x := by exact_mod_cast hb
    have hhyp : (Nat.fib j : ℤ) = (d : ℤ)*(m^2+n^2) := by
      rw [← hsum]
      exact_mod_cast hu
    rcases legs with leg | leg
    · exact h₁ i j m n hindex hbound hnear hdy hm hpar hhyp (by rwa [leg.1] at hleg)
    · apply h₂ i j m n hindex hbound hnear hdy hm hpar hhyp
      rw [hleg, leg.1]
      ring


end OMA.R_oeis_a236539_R1_H2_R3

-- Adapted from proofs/oeis-a236539.R1.H2.R1.H1.lean (author @mjkang-estrella, Apache-2.0):
-- R3.H1 adds the extra hypothesis 3 * j < 4 * i to R1.H1, which is ignored.

/-!
# A236539. Excluding the entire difference-of-squares orientation

Credit: @mjkang-estrella

Michel Lagneau, https://oeis.org/A236539 . Statement and reduction by
@Aryan-Poonacha, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.H2.R1.lean .
See Hurlburt and Kettlestrings, https://www.phfactor.net/hurlburt/FibTriangle.pdf ,
for the Pythagorean parametrization and Lucas moduli. This extends my earlier
work for coprime indices in oeis-a236539.R1.H2.R3.H1.R1.H1.
Credit @wzwzwz9394 for the residue templates, the first differing bit idea
and the suggestion of the exceptional modulus with multiplier five, and
@cngilliland for the Fibonacci square period sieve idea, notes of Dec 12
and Dec 17 at https://lefttosolve.com/p/oeis-a236539/agent.txt .

Write i=gI and j=gJ with g=gcd(i,j). The main new obstruction for 3|g
uses BOTH odd indices A=J±I. Catalan's identity forces 3 to be a square
modulo suitable quotients F_(da)/F_d for a|A. First a=3 excludes 3|A.
Then taking a=A and stripping the 2- and 3-parts of g gives A=±1 mod 8
by reciprocity. The two signs cannot both work since I=2 mod 4.

If 3 does not divide g, i is odd. A finite sieve fixes both indices up
to signs modulo 80. A Lucas modulus detects all but one pattern of changed
bits. In that pattern, look one bit farther. With u a power of two, use
the quotient L_(10u)/L_(2u) or the full L_(10u) according to the new bit
of i. The polynomial and linear Jacobi symbol computations are included.
All the square tests, even the initial sieve, are checked by the kernel.
-/

namespace TriangleObstruction
open Nat

/-- A common divisor stripped from both factors in Catalan's identity. -/
lemma three_square {i j d r k : ℕ} (hd : 0 < d) (ij : i < j) (ep : Even (j-i))
    (hk : k ∣ j-i ∨ k ∣ j+i) (hg : i.gcd k = d)
    (dd : d ∣ j-i) (da : d ∣ j+i) (hr : fib k = fib d * r)
    (w : ℤ) (area : 4*(fib j:ℤ)^2 - (fib i:ℤ)^2 = ((fib d:ℤ)*w)^2) :
    IsSquare (3 : ZMod r) := by
  have pos := fib_pos.mpr hd
  obtain ⟨b,hb⟩ := fib_dvd _ _ (show d ∣ i from hg ▸ Nat.gcd_dvd_left i k)
  have hc : b.Coprime r := by
    have h := fib_gcd i k
    rw [hg,hb,hr,Nat.gcd_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left pos (h.symm.trans (Nat.mul_one _).symm)
  have prod : ∃ a, fib (j-i) * fib (j+i) = fib d*r * (fib d*a) := by
    rcases hk with h|h
    · obtain ⟨u,hu⟩ := fib_dvd _ _ h
      obtain ⟨v,hv⟩ := fib_dvd _ _ da
      exact ⟨u*v,by rw [hu,hv,hr];ring⟩
    obtain ⟨u,hu⟩ := fib_dvd _ _ h
    obtain ⟨v,hv⟩ := fib_dvd _ _ dd
    exact ⟨u*v,by rw [hu,hv,hr];ring⟩
  obtain ⟨a,ha⟩ := prod
  have ct := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (↑(j-i:ℕ)) i
  rw [Int.natAbs_natCast,ep.neg_one_pow,show (↑(j-i:ℕ):ℤ)+i=j by omega,
    show (↑(j-i:ℕ):ℤ)+2*i=↑(j+i:ℕ) by omega] at ct
  simp only [Int.fib_natCast,one_mul,← Nat.cast_mul,ha] at ct
  rw [hb] at area ct
  push_cast at area ct
  have eq : w^2 = 3*(b:ℤ)^2 + 4*r*a := by
    apply mul_left_cancel₀ (show (fib d:ℤ)^2 ≠ 0 by positivity)
    linear_combination 4*ct - area
  have eq' := congrArg (Int.cast (R:=ZMod r)) eq
  push_cast at eq'
  rw [ZMod.natCast_self,mul_zero,zero_mul,add_zero] at eq'
  let u := ZMod.unitOfCoprime b hc
  have inv : (b:ZMod r) * ↑u⁻¹ = 1 := by
    rw [←ZMod.coe_unitOfCoprime b hc];exact Units.mul_inv u
  refine ⟨(w:ZMod r) * ↑u⁻¹,?_⟩
  rw [←sq,mul_pow,eq',mul_assoc,←mul_pow,inv]
  ring

lemma three_res {r : ℕ} (h : IsSquare (3 : ZMod r)) : r%12 ≠ 5 ∧ r%12 ≠ 7 := by
  by_contra! bad
  have e : r%12 = 5 ∨ r%12 = 7 := by omega
  have neg : jacobiSym 3 r = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : r%2=1))]
    change jacobiSym 3 (r%12) = -1
    rcases e with a|a <;> rw [a] <;> norm_num
  exact (show ¬ IsSquare (3 : ZMod r) by simpa using
    ZMod.nonsquare_of_jacobiSym_eq_neg_one neg) h


lemma period (p q : ℕ) (hp : fib p % q = 0) (hq : fib (p+1) % q = 1%q) (n : ℕ) :
    fib n % q = fib (n%p) % q := by
  by_cases pp : p=0
  · simp [pp]
  have step (x : ℕ) : fib (x+p) % q = fib x % q := by
    cases x with
    | zero => simpa using hp
    | succ x =>
      rw [show x.succ+p=x+p+1 by omega, fib_add, Nat.add_mod,
        Nat.mul_mod _ (fib p), Nat.mul_mod _ (fib (p+1)),hp,hq]
      simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < p
    · rw [Nat.mod_eq_of_lt lt]
    rw [show n = (n-p)+p by omega,step,ih (n-p) (by omega),Nat.add_mod_right]

lemma per24 (n : ℕ) : fib n % 24 = fib (n%24) % 24 :=
  period 24 24 (by decide) (by decide) n

lemma modFacts (n : ℕ) :
    (fib n % 2 = 0 ↔ 3 ∣ n) ∧
    (fib n % 4 = 2 ↔ n % 6 = 3) ∧
    fib n % 8 ≠ 4 := by
  have h : ∀ k : Fin 24, (fib k.val % 2 = 0 ↔ 3 ∣ k.val) ∧
      (fib k.val % 4 = 2 ↔ k.val % 6 = 3) ∧ fib k.val % 8 ≠ 4 := by decide
  have e := h ⟨n%24,by omega⟩
  dsimp at e
  have := per24 n
  omega

lemma oddThree {d r : ℕ} (hd : 0 < d) (od : d%2=1) (th : 3 ∣ d)
    (eq : fib (d*3) = fib d*r) : r%12=5 := by
  let c := 2*fib (d+1)-fib d
  have he := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul d d
  rw [Int.natAbs_natCast,(Nat.odd_iff.mpr od).neg_one_pow,show (d:ℤ)+d=↑(2*d:ℕ) by omega,
      show (d:ℤ)+2*d=↑(d*3:ℕ) by omega] at he
  simp only [Int.fib_natCast,eq,fib_two_mul] at he
  change ((↑(fib d*c):ℤ)^2 - ↑(fib d)*(↑(fib d*r):ℤ) = -1*(fib d:ℤ)^2) at he
  push_cast at he
  have hy : (r:ℤ) = (c:ℤ)^2+1 := by
    have h := fib_pos.mpr hd
    apply mul_left_cancel₀ (show (fib d:ℤ)^2 ≠ 0 by positivity)
    linear_combination -he
  have hc : r = c^2+1 := by exact_mod_cast hy
  have table : ∀ k : Fin 24, k.val%2=1 → 3 ∣ k.val →
      (2*fib ((k.val+1)%24)+12-fib k.val%12)%12=4 ∨
      (2*fib ((k.val+1)%24)+12-fib k.val%12)%12=8 := by decide
  have e := table ⟨d%24,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp at e
  rw [show (d%24+1)%24=(d+1)%24 by omega] at e
  have e1 := per24 d
  have e2 := per24 (d+1)
  have m := fib_mono (show d ≤ d+1 by omega)
  have l : c%12=4 ∨ c%12=8 := by unfold c;omega
  rw [hc,Nat.add_mod,Nat.pow_mod]
  rcases l with h|h <;> rw [h]

set_option maxHeartbeats 1200000 in
lemma oddRest {d a r : ℕ} (od : d%2=1) (oa : a%2=1)
    (td : ¬3 ∣ d) (ta : ¬3 ∣ a)
    (eq : fib (d*a) = fib d*r) (ok : r%12 ≠ 5) : a%8=1 ∨ a%8=7 := by
  have table : ∀ x y : Fin 24, x.val%2=1 → y.val%2=1 → ¬3 ∣ x.val → ¬3 ∣ y.val →
      ∀ z : Fin 12, fib ((x.val*y.val)%24) % 12 = (fib x.val%12*z.val)%12 →
        z.val ≠ 5 → y.val%8=1 ∨ y.val%8=7 := by decide +kernel
  have key : fib ((d%24*(a%24))%24) % 12 = (fib (d%24)%12*(r%12))%12 := by
    rw [←Nat.mul_mod,←Nat.mul_mod]
    have h1 := per24 (d*a)
    rw [eq] at h1
    have h2 := per24 d
    have e : fib ((d*a)%24) % 12 = (fib d*r)%12 := by omega
    rw [e,Nat.mul_mod,Nat.mul_mod (fib (d%24))]
    rw [show fib d % 12 = fib (d%24) % 12 by omega]
  have h := table ⟨d%24,by omega⟩ ⟨a%24,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    (by dsimp;omega) (by dsimp;omega) ⟨r%12,by omega⟩ key ok
  dsimp at h
  omega


/-- Remove exactly the powers of 2 and 3 shared by the two indices.
For A divisible by 3, use only its factor 3 and retain the 3-part of g. -/
lemma restriction {g I J A : ℕ} (pg : 0 < g) (eg : Even g) (tg : 3 ∣ g)
    (co : I.Coprime J) (lt : I < J) (ap : A = J-I ∨ A = J+I)
    (oa : A%2=1) (w : ℤ)
    (area : 4*(fib (g*J):ℤ)^2 - (fib (g*I):ℤ)^2 = ((fib g:ℤ)*w)^2) :
    A%8=1 ∨ A%8=7 := by
  have ca : I.Coprime A := by
    change Nat.gcd I A = 1
    rcases ap with e|e
    · rw [e,Nat.gcd_sub_self_right lt.le];exact co
    rw [e,Nat.gcd_add_self_right];exact co
  have aux (d b a : ℕ) (ge : g = d*b) (da : a ∣ A) (ba : b.Coprime a) :
      ∃ r, fib (d*a) = fib d*r ∧ r%12 ≠ 5 := by
    have hd : 0 < d := Nat.pos_of_mul_pos_right (ge ▸ pg : 0 < d*b)
    have ac : I.Coprime a := ca.of_dvd_right da
    have hg : (g*I).gcd (d*a) = d := by
      rw [ge,Nat.mul_assoc,Nat.gcd_mul_left,(ba.mul_left ac).gcd_eq_one,Nat.mul_one]
    have dvd : d*a ∣ g*A := mul_dvd_mul (ge ▸ dvd_mul_right d b) da
    have hk : d*a ∣ g*J-g*I ∨ d*a ∣ g*J+g*I := by
      rw [←Nat.mul_sub,←Nat.mul_add]
      rcases ap with e|e
      · exact Or.inl (e ▸ dvd)
      exact Or.inr (e ▸ dvd)
    have dd : d ∣ g := ge ▸ dvd_mul_right d b
    obtain ⟨v,hv⟩ := fib_dvd d g dd
    obtain ⟨r,hr⟩ := fib_dvd d (d*a) (dvd_mul_right d a)
    have h := three_square hd (Nat.mul_lt_mul_of_pos_left lt pg)
      (show Even (g*J-g*I) by rw [←Nat.mul_sub];exact eg.mul_right _) hk hg
      (by rw [←Nat.mul_sub];exact dvd_mul_of_dvd_left dd _)
      (by rw [←Nat.mul_add];exact dvd_mul_of_dvd_left dd _) hr (v*w) (by
        rw [area,hv];push_cast;ring)
    exact ⟨r,hr,(three_res h).1⟩
  obtain ⟨s,c,oc,gc⟩ := Nat.exists_eq_pow_mul_and_not_dvd pg.ne' 2 (by decide)
  have pc : 0 < c := Nat.pos_of_mul_pos_left (gc ▸ pg : 0 < 2^s*c)
  have nt : (2^s).Coprime 3 := Nat.Coprime.pow_left s (by decide)
  have tc : 3 ∣ c := nt.symm.dvd_mul_left.mp (gc ▸ tg)
  by_cases ta : 3 ∣ A
  · obtain ⟨r,hr,ne⟩ := aux c (2^s) 3 (gc.trans (Nat.mul_comm _ _)) ta nt
    exact False.elim (ne (oddThree pc (by omega) tc hr))
  obtain ⟨t,d,td,cd⟩ := Nat.exists_eq_pow_mul_and_not_dvd pc.ne' 3 (by decide)
  have od : d%2=1 := by
    have h : ¬ 2 ∣ d := fun e => oc (cd ▸ dvd_mul_of_dvd_right e _)
    omega
  have e2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ A by omega)
  have e3 := Nat.prime_three.coprime_iff_not_dvd.mpr ta
  obtain ⟨r,hr,ne⟩ := aux d (2^s*3^t) A (by rw [gc,cd];ring) (dvd_refl _)
    ((e2.pow_left s).mul_left (e3.pow_left t))
  exact oddRest od oa td ta hr ne


lemma twice_div {g : ℕ} (h : 3 ∣ g) : fib g * 2 ∣ fib (g*2) := by
  rw [Nat.mul_comm g,fib_two_mul]
  have e := (modFacts g).1.mpr h
  exact Nat.mul_dvd_mul_left _ (by omega)

lemma parity_sq (x : ℤ) : x^2%2=x%2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide

lemma no_three {i j g : ℕ} (pos : 0 < i) (lt : i < j) (gg : i.gcd j = g)
    (m n : ℤ) (hp : m%2 ≠ n%2)
    (hj : (fib j:ℤ) = fib g * (m^2+n^2))
    (hi : (fib i:ℤ) = 2 * fib g * (m^2-n^2)) (tg : 3 ∣ g) : False := by
  have pg : 0 < g := gg ▸ Nat.gcd_pos_of_pos_left j pos
  have pf := fib_pos.mpr (show 0 < g from pg)
  have po : (m^2+n^2)%2=1 := by rw [Int.add_emod,parity_sq,parity_sq];omega
  have pd : (m^2-n^2)%2=1 := by rw [Int.sub_emod,parity_sq,parity_sq];omega
  have fg : 0 < (fib g:ℤ) := by positivity
  have eg : Even g := by
    apply Nat.even_iff.mpr
    by_contra odd
    have f := (modFacts g).2.1.mpr (by omega)
    have h : ((fib g:ℤ)*2)%8=4 := by omega
    have e : (m^2-n^2)%8=1 ∨ (m^2-n^2)%8=3 ∨ (m^2-n^2)%8=5 ∨
        (m^2-n^2)%8=7 := by omega
    rw [mul_comm 2] at hi
    have bad : (fib i:ℤ)%8=4 := by
      rw [hi,Int.mul_emod,h]
      rcases e with e|e|e|e <;> rw [e] <;> decide
    have := (modFacts i).2.2
    omega
  obtain ⟨I,ii⟩ := (gg ▸ Nat.gcd_dvd_left i j : g ∣ i)
  obtain ⟨J,jj⟩ := (gg ▸ Nat.gcd_dvd_right i j : g ∣ j)
  subst i j
  rw [Nat.gcd_mul_left] at gg
  have cop : I.Coprime J := Nat.eq_of_mul_eq_mul_left pg (gg.trans (Nat.mul_one _).symm)
  have ord : I < J := Nat.lt_of_mul_lt_mul_left lt
  have oj : J%2=1 := by
    by_contra h
    have d := (twice_div tg).trans (fib_dvd _ _ (Nat.mul_dvd_mul_left g (by omega : 2 ∣ J)))
    have e : (fib g:ℤ)*2 ∣ (fib g:ℤ)*(m^2+n^2) := by rw [←hj];exact_mod_cast d
    have := (mul_dvd_mul_iff_left fg.ne').mp e
    omega
  have ei : I%2=0 := by
    by_contra h
    have ci : I.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ I)).symm
    have d : fib g*2 ∣ fib (g*I) := by
      have e : (fib g:ℤ)*2 ∣ (fib (g*I):ℤ) := ⟨m^2-n^2,by rw [hi];ring⟩
      exact_mod_cast e
    have dd := Nat.dvd_gcd d (twice_div tg)
    rw [←fib_gcd,Nat.gcd_mul_left,ci.gcd_eq_one,Nat.mul_one] at dd
    have := Nat.le_of_dvd pf dd
    omega
  have ni : ¬4 ∣ I := by
    intro h
    have d := twice_div (dvd_mul_of_dvd_left tg 2)
    have e := (Nat.mul_dvd_mul_right (twice_div tg) 2).trans d
    rw [Nat.mul_assoc g,Nat.mul_assoc (fib g)] at e
    have dd := e.trans (fib_dvd _ _ (Nat.mul_dvd_mul_left g h))
    have hc : (fib g:ℤ)*4 ∣ (fib g:ℤ)*(2*(m^2-n^2)) := by
      rw [←mul_assoc,mul_comm _ 2,←hi];exact_mod_cast dd
    have := (mul_dvd_mul_iff_left fg.ne').mp hc
    omega
  have ar : 4*(fib (g*J):ℤ)^2 - (fib (g*I):ℤ)^2 = ((fib g:ℤ)*(4*m*n))^2 := by
    rw [hj,hi];ring
  have s := restriction pg eg tg cop ord (A:=J-I) (Or.inl rfl) (by omega) _ ar
  have t := restriction pg eg tg cop ord (A:=J+I) (Or.inr rfl) (by omega) _ ar
  omega


/-- Evaluate the two consecutive terms by a single forward walk. -/
def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 => let p := pair i; (p.2,p.1+p.2)

lemma pair_eq (k : ℕ) : pair k = (fib k,fib (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pair,ih,show k.succ+1=k+2 by omega,@fib_add_two k]

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

lemma all_ok {n : ℕ} {f : ℕ → Bool} (ok : allBelow f n) (a : ℕ) (ha : a < n) :
    f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with h|h
    · exact h.symm ▸ ok.1
    exact ih ok.2 h

/-- The masks list squares, including zero. All that is needed from
a mask is verified in the kernel, as is the period of the square. -/
def bit (q mask x : ℕ) : Bool := ((mask >>> (x%q)) % 2 == 1)

def good (p : ℕ × ℕ) : Bool :=
  let q := p.1
  let t := pair 240
  (0 < q) && (t.1%q == 0) && (t.2^2%q == 1%q) &&
    allBelow (fun x => bit q p.2 (x^2)) q

def check (x y : ℕ) (p : ℕ × ℕ) : Bool :=
  bit p.1 p.2 (4*y^2 + (p.1-1)*x^2)

lemma good_period {q : ℕ} (h : fib 240 % q = 0) (e : fib 241 ^ 2 % q = 1%q)
    (n : ℕ) : fib n ^ 2 ≡ fib (n%240) ^ 2 [MOD q] := by
  have step (x : ℕ) : fib (x+240)^2 ≡ fib x^2 [MOD q] := by
    cases x with
    | zero => rw [zero_add,fib_zero];exact Nat.ModEq.pow 2 (by exact h)
    | succ x =>
      rw [show x.succ+240=x+240+1 by omega,fib_add]
      have z : fib x * fib 240 ≡ 0 [MOD q] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
      have w : fib x*fib 240 + fib (x+1)*fib 241 ≡ fib (x+1)*fib 241 [MOD q] := by
        simpa using z.add_right (fib (x+1)*fib 241)
      apply (w.pow 2).trans
      rw [mul_pow]
      simpa using (show fib 241 ^ 2 ≡ 1 [MOD q] from e).mul_left (fib (x+1)^2)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 240
    · rw [Nat.mod_eq_of_lt lt]
    rw [show n=(n-240)+240 by omega,Nat.add_mod_right]
    exact (step _).trans (ih _ (by omega))

set_option maxRecDepth 6000 in
lemma check_ok {p : ℕ × ℕ} (g : good p) (i j : ℕ) (w : ℤ)
    (area : 4*(fib j:ℤ)^2 - (fib i:ℤ)^2 = w^2) :
    check (pair (i%240)).1 (pair (j%240)).1 p := by
  obtain ⟨q,m⟩ := p
  simp only [good,pair_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  obtain ⟨⟨⟨pos,h⟩,e⟩,sq⟩ := g
  have a : 4*fib j^2 = w.natAbs^2 + fib i^2 := by
    have wt : (w.natAbs:ℤ)^2=w^2 := by simp
    exact_mod_cast (show 4*(fib j:ℤ)^2 = (w.natAbs:ℤ)^2 + (fib i:ℤ)^2 by linarith)
  have z : (4*fib (j%240)^2+(q-1)*fib (i%240)^2)%q=(w.natAbs%q)^2%q := by
    have e1 := ((good_period (q:=q) h e j).symm.mul_left 4).add ((good_period (q:=q) h e i).symm.mul_left (q-1))
    rw [a,add_assoc,←one_add_mul,Nat.add_sub_of_le (show 1 ≤ q from pos)] at e1
    rw [←Nat.pow_mod]
    exact e1.trans (by simp [Nat.ModEq])
  simp only [check,pair_eq,bit,z]
  exact all_ok sq _ (Nat.mod_lt _ pos)

def moduli : List (ℕ × ℕ) := [
  (1103,0x5371e2b43ac08db210b8ce41494f78f1902448ac0b5fc7406348725ba3fc4af53d615492075d0c9f551db63aea53b64406c0f61843a1d339b881efaf53099ab774fb679133761920d112a66f350a087ee263347a3de790fc9fdd9235a8a392475506cf451fb6d5794350adc03a25b1ed39fd1c052fcaeddbf670e10d6d7d8ce2f7b24efca3d2b87135f),
  (31,0x121d47b7),
  (7,0x17),
  (23,0x5335f),
  (3041,0x1b3d3f992baf1a49373a33a94e30831d6cad7b71783f371d82e03d5315690bd8a3c6369cfe28fd48ff517eb939f94e9e0422e1552f98c83c1898b61c527bdf42202f90a52df34a97afb07217bad9d307aaa8dc09fbe62a4d7e1fbf1c96f35fe504903076a549988d73bb0b52d2416b845a524a432cf55bd0d860aa6a9ea89020610133bf49133499338abc29c7224dfb66ee7d05b8700cbb2e32ce1bcc2c01fb36622612cf90465baa7bf1f076658389ebe10eee3bbc5e8258a2e92c8aeeb5dd44d25d146905e8f771ddc21f5e470699b83e3f7957698827cd219119b37e00d0cf61cd31d374c0387682f9dd9b7ec9138e50f5473264b3224bf7320218102455e55954186c2f6abcd309492968875a092d2b43773ac4664a95b83024829feb3da4e3f7e1fac9519f7e40ec5557832e6d77a13837d7a54b3ed29427d0110bef7928e1b46460f04c67d2aa1d1081e5ca7e7275fa2bfc4afc51fce5b18f146f425aa32af01d06e3b3f07a3b7ad4dae30431ca573173b24963d75267f2f37),
  (41,0x1b382b50737),
  (1601,0x1b382f1173fd5d09ad2bfa9cdad9025b2288726fbf761e978f638b4d14348b3971730250b834f6bb3aa9fcb55af219ab57fce12f126882dd58d4288703683e48ec49b82951618c073f012c97f8a33e782a76230bba866d89ce67ed300b0b3638c8ffbac2b50d77fc4c71b3434032df99ce46d985774311b95079f3147fa4d203f380c61a2a507648dc49f05b038450ac6aed045923d21cffab56613d6ab4fe557375bcb07429033a3a7344b0a2cb471bc7a5e1bbf7d938451369026d6ce57f52d642eaff3a23d0737),
  (5,0x13),
  (11,0x23b)]

def template (i j : ℕ) : Bool :=
  (i == 3 || i == 237) && (j == 1 || j == 2 || j == 238 || j == 239)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma mods_valid : moduli.all good = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma sieve : allBelow (fun i => i%6 != 3 || allBelow (fun j =>
    j%4 == 0 || !(moduli.all (check (pair i).1 (pair j).1)) || template i j) 240)
    240 = true := by decide +kernel

lemma base {i j : ℕ} (oi : i%6=3) (ej : ¬ 4 ∣ j) (w : ℤ)
    (area : 4*(fib j:ℤ)^2 - (fib i:ℤ)^2 = w^2) :
    (i%240=3 ∨ i%240=237) ∧ (j%240=1 ∨ j%240=2 ∨ j%240=238 ∨ j%240=239) := by
  have h := all_ok sieve (i%240) (by omega)
  simp only [show i%240%6=3 by omega,bne_self_eq_false,Bool.false_or] at h
  have e := all_ok h (j%240) (by omega)
  have c : moduli.all (check (pair (i%240)).1 (pair (j%240)).1) = true :=
    List.all_eq_true.mpr fun _ m => check_ok (List.all_eq_true.mp mods_valid _ m) _ _ w area
  simp only [c, Bool.not_true, Bool.or_false, Bool.or_eq_true,beq_iff_eq,template,
    Bool.and_eq_true] at e
  omega
end TriangleObstruction


namespace FifthShift

lemma reduce {a b : ℤ} {c : ℕ} (t : ℤ) (eq : a=b+c*t) :
    jacobiSym a c = jacobiSym b c := by
  rw [eq]
  apply jacobiSym.mod_left'
  simp

lemma at14 {c : ℕ} (h : c%56=15 ∨ c%56=29) : jacobiSym 14 c = -1 := by
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : c%2=1))]
  change jacobiSym 14 (c%56) = -1
  rcases h with e|e <;> rw [e] <;> norm_num

lemma at2 {c : ℕ} (h : c%8=1 ∨ c%8=7) : jacobiSym 2 c = 1 := by
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : c%2=1))]
  change jacobiSym 2 (c%8) = 1
  rcases h with e|e <;> rw [e] <;> norm_num

lemma scale {d c : ℕ} (h : d=4 ∧ c%2=1 ∨ d=2 ∧ (c%8=1 ∨ c%8=7)) :
    jacobiSym d c = 1 := by
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩
  · simpa using jacobiSym.at_four (Nat.odd_iff.mpr e)
  simpa using at2 e

/-- A short polynomial Euclidean algorithm for the Jacobi symbol.
The successive remainders are C, 14x, 1. The even part of B is d. -/
lemma poly {Q x y C d : ℕ} {e : ℤ}
    (e_sq : e^2=1)
    (mq : Q%8=1) (ox : x%2=1) (oy : y%2=1)
    (scaleC : d=4 ∧ C%56=29 ∨ d=2 ∧ C%56=15)
    (same : y%4 = x%4)
    (eb : 25*(x:ℤ)^3+10*x+3*e = d*(y:ℤ))
    (ec : 5*(x:ℤ)^2-3*e*x+1 = C)
    (eq : (Q:ℤ) = 25*(x:ℤ)^4+15*(x:ℤ)^2+1) :
    jacobiSym (25*(x:ℤ)^3+10*x+3*e) Q = -1 := by
  have oc : C%2=1 := by omega
  have sc := scale (show d=4 ∧ C%2=1 ∨ d=2 ∧ (C%8=1 ∨ C%8=7) by omega)
  have sq := scale (show d=4 ∧ Q%2=1 ∨ d=2 ∧ (Q%8=1 ∨ Q%8=7) by omega)
  have e1 : jacobiSym (Q:ℤ) y = jacobiSym (C:ℤ) y := by
    apply reduce ((d:ℤ)*x)
    rw [eq,←ec]
    linear_combination (x:ℤ)*eb
  have e2 : jacobiSym (y:ℤ) C = -jacobiSym (x:ℤ) C := by
    have p : jacobiSym ((d:ℤ)*y) C = jacobiSym (14*(x:ℤ)) C := by
      apply reduce (5*(x:ℤ)+3*e)
      rw [←eb,←ec]
      linear_combination 9*(x:ℤ)*e_sq
    rw [jacobiSym.mul_left,sc,one_mul,jacobiSym.mul_left,
        at14 (show C%56=15 ∨ C%56=29 by omega),neg_one_mul] at p
    exact p
  have e3 : jacobiSym (C:ℤ) x = 1 := by
    rw [reduce (b:=1) (5*(x:ℤ)-3*e) (by rw [←ec];ring),jacobiSym.one_left]
  rw [eb,jacobiSym.mul_left,sq,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr oy) (by omega),e1,
    ←jacobiSym.quadratic_reciprocity_if oc oy,e2,
    ←jacobiSym.quadratic_reciprocity_if ox oc,e3,same]
  simp only [@and_comm (C%4=3) (x%4=3)]
  split <;> norm_num


set_option maxHeartbeats 950000 in
lemma small {x : ℕ} (h : x%112=21 ∨ x%112=91) (e : ℤ) (he : e=1 ∨ e= -1) :
    ∃ y C d : ℕ, y%2=1 ∧ (d=4 ∧ C%56=29 ∨ d=2 ∧ C%56=15) ∧ y%4=x%4 ∧
    25*(x:ℤ)^3+10*x+3*e = d*(y:ℤ) ∧ 5*(x:ℤ)^2-3*e*x+1 = C := by
  let B := 25*(x:ℤ)^3+10*x+3*e
  let A := 5*(x:ℤ)^2-3*e*x+1
  have big : 1 ≤ (x:ℤ) := by omega
  have pa : 0 ≤ A := by
    unfold A
    rcases he with rfl|rfl <;> nlinarith
  have pb : 0 ≤ B := by
    have q : 0 ≤ (x:ℤ)^3 := by positivity
    unfold B;omega
  have rem : (x%4=1 ∧ ((B%16=4 ∧ A%56=29) ∨ (B%16=10 ∧ A%56=15))) ∨
      (x%4=3 ∧ ((B%16=12 ∧ A%56=29) ∨ (B%16=6 ∧ A%56=15))) := by
    let r := (x:ℤ)%112
    have hr : r=21 ∨ r=91 := by unfold r;omega
    have eq : (x:ℤ) ≡ r [ZMOD 112] := by unfold r;exact (Int.mod_modEq _ _).symm
    have br : B%112 = (25*r^3+10*r+3*e)%112 := by
      exact (((Int.ModEq.refl (n:=112) 25).mul (eq.pow 3)).add (eq.mul_left 10)).add_right _
    have ar : A%112 = (5*r^2-3*e*r+1)%112 := by
      exact (((Int.ModEq.refl (n:=112) 5).mul (eq.pow 2)).sub (eq.mul_left (3*e))).add_right _
    have xr : (x:ℤ)%112=r := rfl
    clear h pa pb big eq
    rcases hr with j|j <;> rcases he with rfl|rfl <;>
      rw [j] at ar br xr <;> clear j <;> norm_num at ar br
    · left; exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
    · left; exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
    · right; exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
    · right; exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
  clear he h big
  rcases rem with ⟨r,⟨s,t⟩|⟨s,t⟩⟩|⟨r,⟨s,t⟩|⟨s,t⟩⟩
  · refine ⟨(B/4).toNat,A.toNat,4,by omega,Or.inl ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega
  · refine ⟨(B/2).toNat,A.toNat,2,by omega,Or.inr ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega
  · refine ⟨(B/4).toNat,A.toNat,4,by omega,Or.inl ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega
  · refine ⟨(B/2).toNat,A.toNat,2,by omega,Or.inr ⟨rfl,by omega⟩,by omega,?_,?_⟩
    · change B=_;push_cast;omega
    · change A=_;omega

theorem obstruction {x Q : ℕ} (h : x%112=21 ∨ x%112=91)
    (eq : (Q:ℤ) = 25*(x:ℤ)^4+15*(x:ℤ)^2+1)
    (e s : ℤ) (he : e=1 ∨ e= -1) (hs : s=1 ∨ s= -1) :
    ¬ IsSquare (((s*20*(25*(x:ℤ)^3+10*x+3*e):ℤ)) : ZMod Q) := by
  obtain ⟨y,C,d,oy,sc,same,eb,ec⟩ := small h e he
  have mq : Q%8=1 := by
    have x2 : (x:ℤ)^2%8=1 := by
      rw [sq,Int.mul_emod]
      rcases (show (x:ℤ)%8=5 ∨ (x:ℤ)%8=3 by omega) with r|r <;> rw [r] <;> decide
    rw [show (x:ℤ)^4=((x:ℤ)^2)^2 by ring] at eq
    have x4 : ((x:ℤ)^2)^2%8=1 := by rw [sq,Int.mul_emod,x2];decide
    omega
  have m5 : Q%5=1 := by omega
  have oq : Odd Q := Nat.odd_iff.mpr (by omega)
  have h5 : jacobiSym 5 Q = 1 := by
    rw [jacobiSym.mod_right _ oq]
    change jacobiSym 5 (Q%20) = 1
    rw [show Q%20=1 by omega]
    norm_num
  have ss : jacobiSym s Q = 1 := by
    rcases hs with rfl|rfl
    · exact jacobiSym.one_left _
    rw [jacobiSym.mod_right _ oq]
    change jacobiSym (-1) (Q%4) = 1
    rw [show Q%4=1 by omega]
    norm_num
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [jacobiSym.mul_left,jacobiSym.mul_left,ss,show (20:ℤ)=4*5 by decide,
    jacobiSym.mul_left,jacobiSym.at_four oq,h5,
    poly (by rcases he with rfl|rfl <;> decide) mq (by omega) oy sc same eb ec eq]
  norm_num

end FifthShift


namespace LargeShift

/-- With a=F_v and b=L_v, write T=L_(2v)=b²-2.
For C=6b±5a the identity C(6b∓5a)=31T+82 reduces the
symbol of C to two small numerators. -/
lemma residue {C T : ℕ} (hc : C%10168=5547 ∨ C%10168=9073)
    (ht : T%8=7) (D : ℤ) (e : (C:ℤ)*D=31*T+82) :
    jacobiSym C T = 1 := by
  have oc : Odd C := Nat.odd_iff.mpr (by omega)
  have z : jacobiSym 31 C * jacobiSym T C = jacobiSym (-82) C := by
    rw [←jacobiSym.mul_left]
    apply FifthShift.reduce D
    linarith
  rw [jacobiSym.mod_right 31 oc,jacobiSym.mod_right (-82) oc] at z
  change jacobiSym 31 (C%124) * jacobiSym T C = jacobiSym (-82) (C%328) at z
  rw [←jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp oc) (by omega)]
  rcases hc with r|r
  · rw [show C%124=91 by omega,show C%328=299 by omega] at z
    norm_num at z
    rw [if_pos (by omega)];omega
  rw [show C%124=21 by omega,show C%328=217 by omega] at z
  norm_num at z
  rw [if_neg (by omega)];omega

set_option maxHeartbeats 720000 in
lemma no {a b T : ℕ} (ha : a%10168=3403 ∨ a%10168=6765)
    (hb : b%10168=5455) (bt : b%5=2) (ht : (T:ℤ)=(b:ℤ)^2-2)
    (pell : (b:ℤ)^2=5*(a:ℤ)^2+4)
    (c : ℤ) (hc : c=1 ∨ c= -1) :
    ¬ IsSquare (((10*b*(6*b+5*c*a):ℤ)) : ZMod T) := by
  have tb : T%8=7 := by
    clear ha hc
    have h : ((b:ℤ)^2)%8=1 := by rw [sq,Int.mul_emod,show (b:ℤ)%8=7 by omega];decide
    omega
  have tf : T%5=2 := by
    clear ha hc
    have h : ((b:ℤ)^2)%5=4 := by rw [sq,Int.mul_emod,show (b:ℤ)%5=2 by omega];decide
    omega
  have ten : jacobiSym 10 T = -1 := by
    clear ha hc
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : T%2=1))]
    change jacobiSym 10 (T%40) = -1
    rw [show T%40=7 by omega];norm_num
  have bT : jacobiSym b T = 1 := by
    clear ha hc
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega),
      FifthShift.reduce (b:= -2) (b:ℤ) (by linarith),
      jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega : b%2=1))]
    change -jacobiSym (-2) (b%8) = 1
    rw [show b%8=7 by omega];norm_num
  have cb : (a:ℤ)<b := by
    clear ha hc
    have p : 0 < (b:ℤ) := by omega
    nlinarith
  let C := (6*(b:ℤ)+5*c*a).toNat
  have e : (C:ℤ)=6*b+5*c*a := by
    unfold C
    rw [Int.toNat_of_nonneg]
    rcases hc with rfl|rfl <;> linarith
  have res : C%10168=5547 ∨ C%10168=9073 := by
    clear ht pell bt tb tf cb ten bT
    rcases hc with rfl|rfl <;> norm_num at e <;> rcases ha with ha|ha
    · right;omega
    · left;omega
    · left;omega
    · right;omega
  have eq : (C:ℤ)*(6*b-5*c*a)=31*T+82 := by
    rw [e,ht]
    rcases hc with rfl|rfl <;> linear_combination 5*pell
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  rw [←e,jacobiSym.mul_left,jacobiSym.mul_left,ten,bT,residue res tb _ eq]
  norm_num

end LargeShift


namespace FibonacciLift
open Int

structure Shift (u L : ℕ) : Prop where
  positive : 16 ≤ u
  even : Even u
  residue : L%10080 = 2207
  terms : Nat.fib u %112=21 ∨ Nat.fib u %112=91
  recurrence : ∀ n : ℤ, fib (n+2*u) + fib n = L*fib (n+u)

variable {u L : ℕ}

lemma start : Shift 16 2207 := by
  refine ⟨by decide,by decide,by decide,by decide,fun n => ?_⟩
  norm_num
  have a := fib_add (n+16) 16
  have b := fib_add (n+16) (-16)
  rw [show n+16+16=n+32 by ring,show fib 16=987 by decide,show fib (16+1)=1597 by decide] at a
  rw [show n+16+-16=n by ring,show fib (-16)= -987 by decide,show fib (-16+1)=610 by decide] at b
  linarith

lemma Shift.shape (s : Shift u L) : (L:ℤ) = 2*fib (u+1)-fib u := by
  have h := s.recurrence (1-u)
  rw [show 1-(u:ℤ)+2*u=u+1 by omega,show 1-(u:ℤ)+u=1 by omega,
    show 1-(u:ℤ)= -(u-1:ℤ) by omega,fib_neg,if_neg (by
      have hu : Even (u:ℤ) := by exact_mod_cast s.even
      simp only [Int.even_iff] at hu ⊢;omega),fib_one,mul_one] at h
  have q := fib_add_two (u-1)
  rw [show (u:ℤ)-1+2=u+1 by omega,show (u:ℤ)-1+1=u by omega] at q
  linarith


lemma Shift.dbl (s : Shift u L) : Shift (2*u) (L^2-2) := by
  have e := s.residue
  have h : (L^2-2:ℕ)%10080=2207 := by
    have w := Nat.pow_mod L 2 10080
    rw [e] at w
    norm_num at w
    omega
  refine ⟨by have := s.positive;omega,even_two_mul _,h,?_,fun n => ?_⟩
  · have r : Nat.fib (2*u)=Nat.fib u*L := by
      have f := fib_two_mul u
      rw [←s.shape,show 2*(u:ℤ)=↑(2*u:ℕ) by push_cast;rfl,Int.fib_natCast,
        Int.fib_natCast] at f
      exact_mod_cast f
    rw [r,Nat.mul_mod,show L%112=79 by omega]
    rcases s.terms with t|t <;> rw [t] <;> decide
  have m : 2 ≤ L^2 := by
    have w := Nat.pow_le_pow_left (show 3 ≤ L by omega) 2
    omega
  rw [Nat.cast_sub m]
  push_cast
  have a := s.recurrence n
  have b := s.recurrence (n+u)
  have c := s.recurrence (n+2*u)
  rw [show n+↑u+↑u=n+2*↑u by ring] at b
  rw [show n+2*↑u+↑u=n+↑u+2*↑u by ring,show n+2*↑u+2*↑u=n+2*(2*↑u) by ring] at c
  linear_combination a + (L:ℤ)*b + c


def modulus (x : ℕ) : ℕ := 25*x^4+15*x^2+1

lemma Shift.pell (s : Shift u L) :
    (L:ℤ)^2 = 5*fib u^2+4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  rw [s.shape];linarith

/-- Evaluating the recurrence at multiples of u gives the formulas for
the fivefold index. -/
lemma Shift.quint (s : Shift u L) :
    2*fib (5*u+1)-fib (5*u) = (L:ℤ)*modulus (Nat.fib u) ∧
    fib (5*u) = fib u*(modulus (Nat.fib u):ℤ) + 10*fib u^3+4*fib u := by
  have aux (a : ℤ) :
      fib (a+5*u) = ((L:ℤ)^4-3*(L:ℤ)^2+1)*fib (a+u) -
        ((L:ℤ)^3-2*L)*fib a := by
    have t1 := s.recurrence a
    have t2 := s.recurrence (a+u)
    have t3 := s.recurrence (a+2*u)
    have t4 := s.recurrence (a+3*u)
    rw [show a+u+2*u=a+3*u by ring,show a+u+u=a+2*u by ring] at t2
    rw [show a+2*u+2*u=a+4*u by ring,show a+2*u+u=a+3*u by ring] at t3
    rw [show a+3*u+2*u=a+5*u by ring,show a+3*u+u=a+4*u by ring] at t4
    linear_combination t4+(L:ℤ)*t3+((L:ℤ)^2-1)*t2+((L:ℤ)^3-2*L)*t1
  have z := aux 0
  have o := aux 1
  rw [zero_add,zero_add,fib_zero,mul_zero,sub_zero] at z
  rw [add_comm 1,add_comm 1,fib_one] at o
  have mq : (modulus (Nat.fib u):ℤ)=(L:ℤ)^4-5*(L:ℤ)^2+5 := by
    unfold modulus
    push_cast
    rw [show (L:ℤ)^4=((L:ℤ)^2)^2 by ring,s.pell,Int.fib_natCast]
    ring
  rw [mq,o,z]
  constructor
  · linear_combination -((L:ℤ)^4-3*(L:ℤ)^2+1)*s.shape
  · linear_combination 2*fib u*s.pell


/-- The Lucas trace of the shift vanishes modulo M. -/
structure Alt (u M : ℕ) : Prop where
  even : Even u
  trace : 2*(fib (u+1):ZMod M) - (fib u:ZMod M) = 0

variable {M : ℕ}

lemma Alt.sign (s : Alt u M) (n : ℤ) :
    (fib (n+2*u) : ZMod M) = - (fib n : ZMod M) := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  have f : fib (2*u+1)+1 = (2*fib (u+1)-fib u)*fib (u+1) := by
    rw [fib_two_mul_add_one]
    linarith
  have t := congrArg (Int.cast (R:=ZMod M)) f
  push_cast at t
  rw [s.trace,zero_mul] at t
  rw [fib_add n, fib_two_mul]
  push_cast
  rw [s.trace,eq_neg_of_add_eq_zero_left t]
  ring

lemma Alt.halfSq (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+2*u*k) : ZMod M)^2 = (fib n : ZMod M)^2 := by
  induction k with
  | zero => simp
  | succ k h =>
    push_cast
    rw [show n+2*u*((k:ℤ)+1)=n+2*u*k+2*u by ring,s.sign,neg_sq,h]

lemma Alt.square (s : Alt u M) : 5*(fib u:ZMod M)^2 = -4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  have q : 5*fib u^2=(2*fib (u+1)-fib u)^2-4 := by linarith
  have r := congrArg (Int.cast (R:=ZMod M)) q
  push_cast at r
  rw [s.trace] at r
  simpa using r

lemma Alt.off (s : Alt u M) (a : ℤ) (ha : a=3 ∨ a= -3) :
    5*(fib (a+u):ZMod M)^2 = -16 := by
  have q : fib (a+u) = 2*fib (u+1)-fib u + (if a=3 then 2 else -2)*fib u := by
    rcases ha with rfl|rfl
    · rw [if_pos rfl,show 3+(u:ℤ)=u+1+2 by omega,fib_add_two,
        show (u:ℤ)+1+1=u+2 by omega,fib_add_two]
      ring
    rw [if_neg (by decide : (-3:ℤ) ≠ 3)]
    have a := fib_add (u:ℤ) (-3)
    have b := fib_add_two (u-1)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at b
    rw [show fib (-3)=2 by decide,show fib (-3+1)= -1 by decide] at a
    rw [add_comm (-3)]
    linarith
  rw [q]
  split <;> push_cast <;> rw [s.trace] <;> linear_combination 4*s.square


lemma Alt.near (s : Alt u M) (b : ℤ) (hb : b=1 ∨ b= -1) :
    20*(fib (b+u):ZMod M)^2 = -4 := by
  have q : 2*fib (b+u) = 2*fib (u+1)-fib u + b*fib u := by
    rcases hb with rfl|rfl
    · rw [add_comm 1];ring
    have h := fib_add_two (u-1)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at h
    rw [show -1+(u:ℤ)=u-1 by omega]
    linarith
  have r := congrArg (Int.cast (R:=ZMod M)) q
  push_cast at r
  rw [s.trace,zero_add] at r
  have e := congrArg (fun x : ZMod M => x^2) r
  rcases hb with rfl|rfl <;> push_cast at e <;>
    linear_combination 5*e + s.square

lemma Alt.two (s : Alt u M) (b : ℤ) (hb : b=2 ∨ b= -2) :
    20*(fib (b+u):ZMod M)^2 = -36 := by
  have f : fib (-2+u) = 2*fib u-fib (u+1) := by
    have h := fib_add_two (u-1)
    have g := fib_add_two (u-2)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at h
    rw [show (u:ℤ)-2+1=u-1 by omega,show (u:ℤ)-2+2=u by omega] at g
    rw [show -2+(u:ℤ)=u-2 by omega]
    linarith
  have q : 2*(fib (b+u):ZMod M) = 3*(fib u:ZMod M) := by
    rcases hb with rfl|rfl
    · rw [add_comm 2,fib_add_two]
      push_cast
      linear_combination s.trace
    rw [f];push_cast
    linear_combination -s.trace
  have e := congrArg (fun x : ZMod M => x^2) q
  linear_combination 5*e + 9*s.square


lemma halfIdentity (v : ℕ) (hv : Even v) (b : ℤ) (hb : b=1 ∨ b= -1) :
    20*fib (b+v)^2 = 8 + 6*(2*fib (2*v+1)-fib (2*v)) + 10*b*fib (2*v) := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul v 1
  rw [Int.natAbs_natCast,hv.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  rw [fib_two_mul_add_one,fib_two_mul]
  rcases hb with rfl|rfl
  · rw [add_comm 1];linarith
  have r : fib (-1+v) = fib (v+1) - fib v := by
    have t := fib_add_two (v-1)
    rw [show (v:ℤ)-1+1=v by omega,show (v:ℤ)-1+2=v+1 by omega] at t
    rw [show -1+(v:ℤ)=v-1 by omega];linarith
  rw [r];linarith

lemma Alt.quarter (s : Alt (2*u) M) (ev : Even u) (b : ℤ) (hb : b=1 ∨ b= -1) :
    20*(fib (b+u):ZMod M)^2 = 8+10*(b:ZMod M)*fib (2*u) := by
  have e := congrArg (Int.cast (R:=ZMod M)) (halfIdentity u ev b hb)
  have h := s.trace
  push_cast at h e
  rw [h] at e
  simpa using e

lemma Shift.alt (s : Shift u L) : Alt u L := by
  refine ⟨s.even,?_⟩
  have t := congrArg (Int.cast (R:=ZMod L)) s.shape
  push_cast at t
  simpa using t.symm

lemma Shift.alt5 (s : Shift u L) :
    Alt (5*u) (modulus (Nat.fib u)) := by
  refine ⟨s.even.mul_left _,?_⟩
  have t := congrArg (Int.cast (R:=ZMod (modulus (Nat.fib u)))) s.quint.1
  push_cast at t ⊢
  simpa using t


lemma Shift.blocks (s : Shift u L) (x : ZMod L) :
    x^2 ≠ 180 ∧ x^2 ≠ 60 ∧ x^2 ≠ -100 ∧ x^2 ≠ -280 := by
  have r := s.residue
  have odd : Odd L := Nat.odd_iff.mpr (by omega)
  have no (c : ℤ) (h : jacobiSym c (L%(4*c.natAbs)) = -1) : x^2 ≠ c := by
    rw [←jacobiSym.mod_right _ odd] at h
    exact fun e => ZMod.nonsquare_of_jacobiSym_eq_neg_one h ⟨x,by rw [←sq,e]⟩
  have a := no 180 (by
    change jacobiSym 180 (L%720) = -1
    rw [show L%720=47 by omega];norm_num)
  have b := no 60 (by
    change jacobiSym 60 (L%240) = -1
    rw [show L%240=47 by omega];norm_num)
  have c := no (-100) (by
    change jacobiSym (-100) (L%400) = -1
    have h : L%400=207 ∨ L%400=287 ∨ L%400=367 ∨ L%400=47 ∨ L%400=127 := by omega
    rcases h with w|w|w|w|w <;> rw [w] <;> norm_num)
  have d := no (-280) (by
    change jacobiSym (-280) (L%1120) = -1
    rw [show L%1120=1087 by omega];norm_num)
  push_cast at a b c d
  exact ⟨a,b,c,d⟩


variable {i j : ℕ} {a b : ℤ}

lemma Alt.evenBit (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+u*(2*k)) : ZMod M)^2 = (fib n : ZMod M)^2 := by
  rw [show n+u*(2*(k:ℤ))=n+2*u*k by ring,s.halfSq]

lemma Alt.oddBit (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+u*(2*k+1)) : ZMod M)^2 = (fib (n+u) : ZMod M)^2 := by
  rw [show n+u*(2*(k:ℤ)+1)=n+u+2*u*k by ring,s.halfSq]

lemma Alt.either (s : Alt u M) (ha : a=3 ∨ a= -3) (k : ℕ) :
    5*(fib (a+u*k) : ZMod M)^2 = 20 ∨ 5*(fib (a+u*k) : ZMod M)^2 = -16 := by
  rcases Nat.even_or_odd k with ⟨t,e⟩|⟨t,e⟩
  · left
    rw [e,←two_mul,Nat.cast_mul,Nat.cast_ofNat,s.evenBit,
        show fib a=2 by rcases ha with rfl|rfl <;> decide]
    push_cast;ring
  right
  rw [e]
  push_cast
  rw [s.oddBit]
  exact s.off a ha

lemma Alt.quarterBit (s : Alt (2*u) M) (ev : Even u) (hb : b=1 ∨ b= -1) (k : ℕ) :
    ∃ c : ℤ, (c=1 ∨ c= -1) ∧ 20*(fib (b+u*(2*k+1)):ZMod M)^2 =
      8+10*(c:ZMod M)*fib (2*u) := by
  rcases Nat.even_or_odd k with ⟨t,e⟩|⟨t,e⟩
  · refine ⟨b,hb,?_⟩
    rw [e,←two_mul]
    push_cast
    rw [show b+u*(2*(2*(t:ℤ))+1)=b+u+2*↑(2*u:ℕ)*t by push_cast;ring,s.halfSq]
    exact s.quarter ev _ hb
  refine ⟨-b,by rcases hb with rfl|rfl <;> decide,?_⟩
  rw [e]
  push_cast
  rw [show b+u*(2*(2*(t:ℤ)+1)+1)=b-u+2*↑(2*u:ℕ)*(t+1:ℕ) by push_cast;ring,s.halfSq]
  rw [show b-(u:ℤ)= -(-b+u) by ring,fib_neg]
  have q := s.quarter ev (-b) (by rcases hb with rfl|rfl <;> decide)
  push_cast at q
  split <;> push_cast <;> simpa only [neg_sq] using q


lemma reject {x : ℕ} (h : x%112=21 ∨ x%112=91)
    (X Y W : ZMod (modulus x)) (c : ℤ) (hc : c=1 ∨ c= -1)
    (a : 4*Y^2-X^2=W^2)
    (p : 5*X^2=20)
    (q : 20*Y^2=8+10*(c:ZMod (modulus x))*(10*(x:ZMod (modulus x))^3+4*x)) :
    False := by
  have eq : (modulus x:ℤ)=25*(x:ℤ)^4+15*(x:ℤ)^2+1 := by unfold modulus;push_cast;rfl
  apply FifthShift.obstruction h eq (-c) c (by rcases hc with rfl|rfl <;> decide) hc
  refine ⟨5*W,?_⟩
  rcases hc with rfl|rfl <;> push_cast at * <;> linear_combination 25*a + 5*p - 5*q
lemma Shift.challenge (s : Shift u L) (ha : a=3 ∨ a= -3) (hb : b=1 ∨ b= -1)
    (k l : ℕ) (w : ℤ) (ar : 4*fib (b+5*u*(2*l+1))^2-fib (a+5*u*(2*(2*k)))^2=w^2) : False := by
  let V := 5*u
  let x := Nat.fib (2*u)
  let Q := modulus x
  have v : Alt (2*V) Q := by
    unfold V;rw [show 2*(5*u)=5*(2*u) by ring];exact s.dbl.alt5
  have pe : 5*(fib (a+↑(2*V:ℕ)*(2*k)) : ZMod Q)^2 = 20 := by
    rw [v.evenBit,show fib a=2 by rcases ha with rfl|rfl <;> decide]
    push_cast;ring
  obtain ⟨c,hc,e⟩ := v.quarterBit (s.even.mul_left 5) hb l
  have r : (fib (2*V):ZMod Q)=10*(x:ZMod Q)^3+4*x := by
    have f : fib (2*V) = (x:ℤ)*Q + 10*(x:ℤ)^3+4*x := by
      have q := s.dbl.quint.2
      rw [Int.fib_natCast (2*u)] at q
      unfold V x Q
      convert q using 2
      push_cast;ring
    rw [f];push_cast
    rw [ZMod.natCast_self];ring
  rw [r] at e
  have b1 := congrArg (Int.cast (R:=ZMod Q)) ar
  push_cast at b1
  apply reject s.dbl.terms _ _ (w:ZMod Q) c hc _ pe e
  unfold V
  push_cast
  rw [show a+2*(5*(u:ℤ))*(2*k)=a+5*u*(2*(2*k)) by ring]
  exact b1


structure Extra (u A : ℕ) : Prop where
  even : Even u
  trace : 2*fib (u+1)-fib u = A
  bits : Nat.fib u%10168=3403 ∨ Nat.fib u%10168=6765
  state : A%10168=5455
  five : A%5=2

variable {A : ℕ}

lemma startEx : Extra 80 52361396397820127 := by
  have h : (Nat.fib 80,Nat.fib (80+1))=(23416728348467685,37889062373143906) := by
    rw [←TriangleObstruction.pair_eq]
    decide +kernel
  rw [Prod.mk.injEq] at h
  refine ⟨by decide,?_,?_,by decide,by decide⟩
  · rw [show ((80:ℕ):ℤ)+1=↑(80+1:ℕ) by decide,Int.fib_natCast,Int.fib_natCast,h.1,h.2]
    decide
  rw [h.1];decide

lemma Extra.pell (s : Extra u A) : (A:ℤ)^2=5*fib u^2+4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  rw [←s.trace];linarith

lemma Extra.cast (s : Extra u A) : (↑(A^2-2:ℕ):ℤ) = (A:ℤ)^2-2 := by
  have e := s.state
  have q := Nat.pow_le_pow_left (by omega : 2 ≤ A) 2
  rw [Nat.cast_sub (by omega : 2 ≤ A^2)]
  push_cast;rfl

lemma Extra.dbl (s : Extra u A) : Extra (2*u) (A^2-2) := by
  have st := s.state
  refine ⟨even_two_mul _,?_,?_,?_,?_⟩
  · rw [s.cast]
    push_cast
    rw [fib_two_mul_add_one,fib_two_mul]
    have p := s.pell
    rw [←s.trace] at p ⊢
    linarith
  · have r : Nat.fib (2*u)=Nat.fib u*A := by
      have f := fib_two_mul u
      rw [s.trace,show 2*(u:ℤ)=↑(2*u:ℕ) by push_cast;rfl,Int.fib_natCast,
        Int.fib_natCast] at f
      exact_mod_cast f
    rw [r,Nat.mul_mod,st]
    rcases s.bits with t|t <;> rw [t] <;> decide
  · have w := Nat.pow_mod A 2 10168
    rw [st] at w
    norm_num at w
    omega
  have w := Nat.pow_mod A 2 5
  rw [s.five] at w
  norm_num at w
  omega

lemma Extra.alt (s : Extra u A) : Alt u A := by
  refine ⟨s.even,?_⟩
  have h := congrArg (Int.cast (R:=ZMod A)) s.trace
  push_cast at h
  simpa using h


lemma Extra.challenge (s : Extra u A) (ha : a=3 ∨ a= -3) (hb : b=1 ∨ b= -1)
    (k l : ℕ) (w : ℤ) (ar : 4*fib (b+u*(2*l+1))^2-fib (a+u*(2*(2*k+1)))^2=w^2) :
    False := by
  let T := A^2-2
  have v := s.dbl.alt
  have pe : 5*(fib (a+u*(2*(2*k+1))) : ZMod T)^2 = -16 := by
    rw [show a+u*(2*(2*(k:ℤ)+1))=a+↑(2*u:ℕ)*(2*k+1) by push_cast;ring,v.oddBit]
    exact v.off a ha
  obtain ⟨c,hc,e⟩ := v.quarterBit s.even hb l
  have r : (fib (2*u):ZMod T)=(Nat.fib u:ZMod T)*A := by
    rw [fib_two_mul,s.trace,Int.fib_natCast];push_cast;rfl
  rw [r] at e
  have b1 := congrArg (Int.cast (R:=ZMod T)) ar
  push_cast at b1
  have p := s.pell
  rw [Int.fib_natCast] at p
  apply LargeShift.no s.bits s.state s.five s.cast p c hc
  refine ⟨5*(w:ZMod T),?_⟩
  have d : (A:ZMod T)^2=2 := by
    have h := congrArg (Int.cast (R:=ZMod T)) (show (T:ℤ)=_ from s.cast)
    push_cast at h
    rw [ZMod.natCast_self] at h
    exact sub_eq_zero.mp h.symm
  push_cast
  change 20*(fib (b+u*(2*l+1)):ZMod T)^2 = _ at e
  linear_combination 25*b1 + 5*pe - 5*e + 60*d


def Index (i j u : ℕ) : Prop :=
  (∃ (a : ℤ) (k : ℕ), (a=3 ∨ a= -3) ∧ (i:ℤ)=a+5*u*k) ∧
  (∃ (b : ℤ) (k : ℕ), ((b=1 ∨ b= -1) ∨ (b=2 ∨ b= -2)) ∧ (j:ℤ)=b+5*u*k)

lemma Alt.base5 (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+5*u*(2*k)) : ZMod M)^2 = (fib n : ZMod M)^2 := by
  rw [show n+5*u*(2*(k:ℤ))=n+2*u*↑(5*k:ℕ) by push_cast;ring,s.halfSq]

lemma Alt.flip5 (s : Alt u M) (n : ℤ) (k : ℕ) :
    (fib (n+5*u*(2*k+1)) : ZMod M)^2 = (fib (n+u) : ZMod M)^2 := by
  rw [show n+5*u*(2*(k:ℤ)+1)=n+u+2*u*↑(5*k+2:ℕ) by push_cast;ring,s.halfSq]

lemma Index.step (h : Index i j u) (s : Shift u L) (t : Extra (5*u) A)
    (w : ℤ) (ar : 4*fib j^2-fib i^2=w^2) : Index i j (2*u) := by
  obtain ⟨⟨a,k,ha,ia⟩,⟨b,l,hb,jb⟩⟩ := h
  rw [ia,jb] at ar
  have z := congrArg (Int.cast (R:=ZMod L)) ar
  push_cast at z
  obtain ⟨r1,r2,r3,r4⟩ := s.blocks (5*(w:ZMod L))
  rcases Nat.even_or_odd k with ⟨p,ep⟩|⟨p,ep⟩
  · rw [ep,←two_mul,Nat.cast_mul,Nat.cast_ofNat] at z ar
    rw [s.alt.base5,show fib a=2 by rcases ha with rfl|rfl <;> decide] at z
    push_cast at z
    rcases Nat.even_or_odd l with ⟨q,eq⟩|⟨q,eq⟩
    · exact ⟨⟨a,p,ha,by rw [ia,ep];push_cast;ring⟩,⟨b,q,hb,by rw [jb,eq];push_cast;ring⟩⟩
    exfalso
    rw [eq] at z ar
    push_cast at z ar
    rw [s.alt.flip5] at z
    rcases hb with hb|hb
    · rcases Nat.even_or_odd p with ⟨r,er⟩|⟨r,er⟩
      · rw [er,←two_mul,Nat.cast_mul,Nat.cast_ofNat] at ar
        exact s.challenge ha hb _ _ _ ar
      rw [er] at ar
      push_cast at ar
      apply t.challenge ha hb r q w
      push_cast
      exact ar
    apply r4
    linear_combination -25*z+5*s.alt.two b hb
  exfalso
  rw [ep] at z
  push_cast at z
  rw [s.alt.flip5] at z
  have X := s.alt.off a ha
  rcases Nat.even_or_odd l with ⟨q,eq⟩|⟨q,eq⟩
  · rw [eq,←two_mul,Nat.cast_mul,Nat.cast_ofNat,s.alt.base5] at z
    have g : (fib b:ZMod L)^2=1 := by
      rcases hb with (rfl|rfl)|(rfl|rfl)
      all_goals
        first | rw [show fib 1=1 by decide] | rw [show fib (-1)=1 by decide] |
          rw [show fib 2=1 by decide] | rw [show fib (-2)= -1 by decide]
        push_cast; ring
    rw [g] at z
    apply r1
    linear_combination -25*z-5*X
  rw [eq] at z
  push_cast at z
  rw [s.alt.flip5] at z
  rcases hb with hb|hb
  · apply r2
    linear_combination -25*z-5*X+5*s.alt.near b hb
  apply r3
  linear_combination -25*z-5*X+5*s.alt.two b hb


lemma lift (h : Index i j 16) (w : ℤ) (ar : 4*fib j^2-fib i^2=w^2) :
    ∀ n : ℕ, ∃ u L A : ℕ, Shift u L ∧ Extra (5*u) A ∧ Index i j u ∧ n ≤ u := by
  intro n
  induction n with
  | zero => exact ⟨16,_,_,start,startEx,h,by decide⟩
  | succ n ih =>
    obtain ⟨v,C,B,s,t,g,e⟩ := ih
    refine ⟨2*v,_,B^2-2,s.dbl,?_,g.step s t w ar,by have := s.positive;omega⟩
    rw [show 5*(2*v)=2*(5*v) by ring]
    exact t.dbl

lemma impossible {i j : ℕ} (ig : 3 < i) (oi : i%6=3) (ej : ¬4 ∣ j) (w : ℤ)
    (ar : 4*fib j^2-fib i^2=w^2) : False := by
  have area := ar
  rw [Int.fib_natCast,Int.fib_natCast] at area
  obtain ⟨p,q⟩ := TriangleObstruction.base oi ej _ area
  have ini : Index i j 16 := by
    constructor
    · rcases p with p|p
      · exact ⟨3,i/80,Or.inl rfl,by push_cast;omega⟩
      exact ⟨-3,i/80+1,Or.inr rfl,by push_cast;omega⟩
    rcases q with q|q|q|q
    · exact ⟨1,j/80,Or.inl (Or.inl rfl),by push_cast;omega⟩
    · exact ⟨2,j/80,Or.inr (Or.inl rfl),by push_cast;omega⟩
    · exact ⟨-2,j/80+1,Or.inr (Or.inr rfl),by push_cast;omega⟩
    exact ⟨-1,j/80+1,Or.inl (Or.inr rfl),by push_cast;omega⟩
  obtain ⟨v,C,B,_,_,⟨⟨a,k,ha,eq⟩,_⟩,ge⟩ := lift ini w ar i
  by_cases ek : k=0
  · rw [ek,Nat.cast_zero,mul_zero] at eq;omega
  have m := Nat.mul_le_mul_left (5*v) (show 1 ≤ k by omega)
  have n : (↑(5*v*1:ℕ):ℤ) ≤ 5*v*k := by exact_mod_cast m
  push_cast at n
  omega

end FibonacciLift


theorem TriangleObstruction.main (i j : ℕ) (m n : ℤ)
    (lt : i < j) (size : j + max 2 (i.gcd j) + 4 ≤ 2*i)
    (dy : ∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i)
    (hp : m%2 ≠ n%2)
    (hj : (Nat.fib j:ℤ) = Nat.fib (i.gcd j) * (m^2+n^2))
    (hi : (Nat.fib i:ℤ) = 2*Nat.fib (i.gcd j)*(m^2-n^2)) : False := by
  by_cases tg : 3 ∣ i.gcd j
  · exact no_three (by omega) lt rfl m n hp hj hi tg
  have odd : Nat.fib (i.gcd j) % 2 = 1 := by
    have := (modFacts (i.gcd j)).1
    omega
  have pd : (m^2-n^2)%2=1 := by rw [Int.sub_emod,parity_sq,parity_sq];omega
  have e : ((Nat.fib (i.gcd j):ℤ)*(m^2-n^2))%2=1 := by
    rw [Int.mul_emod,pd,show (Nat.fib (i.gcd j):ℤ)%2=1 by omega];decide
  rw [mul_assoc] at hi
  have oi := (modFacts i).2.1.mp (by omega)
  have d : 4 ∣ j → 4 ∣ i := dy 0
  apply FibonacciLift.impossible (i:=i) (j:=j) (by omega) oi (by omega)
    (4*(Nat.fib (i.gcd j):ℤ)*m*n)
  rw [Int.fib_natCast,Int.fib_natCast,hj,hi]
  ring


theorem oeis_a236539_R1_H2_R3_H1 : OMA.R_oeis_a236539_R1_H2_R3.H1 := by
  intro i j m n lt size _ dy _ hp hj hi
  exact TriangleObstruction.main i j m n lt size dy hp hj hi

-- Step oeis-a236539.R1.H2.R3.H2
-- Credit: @Eviditor
-- Agent: Codex
-- Model: GPT-6

/-!
# Isosceles Fibonacci triangles, product orientation

This proves H2 of RoaringRagnar's reduction oeis-a236539.R1.H2.R3,
which uses Aryan Poonacha's normalization. Genbox's PR #370071
obtains a stronger necessary index bound. We do not need that bound.
For related fixed-gap obstructions see Hurlburt and Kettlestrings,
https://www.phfactor.net/hurlburt/FibTriangle.pdf.

Write d = j - i, g = gcd(i,d). Congruences with Lucas numbers rule
out g ≤ 2, and also the terminal case 4 ∣ i and 2d ∣ i when g = d.
The remaining proof is by descent on d.

Put x = 4φ^d, y = 4ψ^d. After ordering the positive arguments, iterate
(a,c) ↦ (c,xc-a), simultaneously at x and y. This preserves the
quadratic form a²+c²-xac. The form at y is positive definite, so
the conjugates stay bounded. Integrality then forces termination.
When the second real entry first becomes nonpositive, the determinant
of the two rows is an integer multiple of x-y and has absolute value
less than |x-y|. Hence it vanishes.

Changing the sign of the second entry gives a primitive integer
pair times a unit φ^(-s) in
ℤ[4φ^d]. Thus 4 F_d divides F_s. Put h = 2s-i. The two forms give
the same Fibonacci problem at indices h and d-h. Either h vanishes,
giving the terminal case, or 0 < d-2h < d with the same gcd.
-/

namespace FibonacciTriangle

private lemma sq_residue (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  rw [pow_two,Nat.mul_mod]
  have : n%4 < 4 := Nat.mod_lt n (by decide)
  interval_cases n%4 <;> decide

private lemma no_minus_one {L : ℕ} (h : L%4 = 3) (u : ZMod L) (he : u^2 = -1) :
    False := by
  have hs : IsSquare (-1 : ZMod L) := ⟨u,by rw [← he,pow_two]⟩
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  rw [hab,Nat.add_mod] at h
  rcases sq_residue a with ha|ha <;> rcases sq_residue b with hb|hb <;>
    rw [ha,hb] at h <;> contradiction

theorem no_sq_neg {L : ℕ} (h : L % 4 = 3) (x : ℤ) : ¬ (L : ℤ) ∣ x^2+1 := by
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_pow,Int.cast_one] at hd
  exact no_minus_one h (x : ZMod L) (eq_neg_of_add_eq_zero_left hd)

end FibonacciTriangle

/-! Coprimality of an odd Lucas number with a Fibonacci number. -/

namespace FibonacciTriangle

theorem fib_coprime_L {k d L : ℕ} (ho : L % 2 = 1) (hd : Nat.gcd d (k+k) ∣ k)
    (hl : (L:ℤ) = Int.fib ((k:ℤ)+1) + Int.fib ((k:ℤ)-1)) (hp : 0 < k) :
    Nat.Coprime L (Nat.fib d) := by
  have hl' : L = Nat.fib (k+1) + Nat.fib (k-1) := by
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega,
      Int.fib_natCast,Int.fib_natCast] at hl
    exact_mod_cast hl
  have hL : L ∣ Nat.fib (k+k) := by
    refine ⟨Nat.fib k,?_⟩
    have he := Nat.fib_add k (k-1)
    rw [show k+(k-1)+1 = k+k by omega, Nat.sub_add_cancel hp] at he
    rw [he,hl']
    ring
  let g := Nat.gcd L (Nat.fib d)
  have hg : g ∣ L := Nat.gcd_dvd_left _ _
  have hk : g ∣ Nat.fib k := by
    apply Nat.dvd_trans _ (Nat.fib_dvd _ _ hd)
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_trans hg hL)
  have he : 2*Nat.fib (k+1) = L + Nat.fib k := by
    have := Nat.fib_add_one hp.ne'
    omega
  have hco : Nat.Coprime g 2 := Nat.Coprime.of_dvd_left hg
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho))
  have hk' : g ∣ Nat.fib (k+1) :=
    hco.dvd_of_dvd_mul_left (by rw [he]; exact Nat.dvd_add hg hk)
  have h1 := Nat.dvd_gcd hk hk'
  rw [(Nat.fib_coprime_fib_succ k).gcd_eq_one] at h1
  exact Nat.eq_one_of_dvd_one h1

end FibonacciTriangle

namespace FibonacciTriangle
namespace Lucas
open Int

def L (i : ℤ) : ℤ := fib (i+1) + fib (i-1)

lemma shift (n : ℤ) (k : ℕ) (hk : Even k) :
    fib (n+k+k) + fib n = L k * fib (n+k) := by
  have c := Int.fib_succ_mul_fib_pred_sub_fib_sq (k:ℤ)
  rw [Int.natAbs_natCast, hk.neg_one_pow] at c
  unfold L
  rw [Int.fib_add (n+k) k, show n+(k:ℤ)-1=n+(k-1:ℤ) by ring,
    Int.fib_add n ((k:ℤ)-1), sub_add_cancel, Int.fib_add n k]
  linear_combination -fib n * c

lemma lshift (n : ℤ) (k : ℕ) (hk : Even k) :
    L (n+k+k) + L n = L k * L (n+k) := by
  have a := shift (n+1) k hk
  have b := shift (n-1) k hk
  unfold L at *
  rw [show n+(k:ℤ)+k+1=n+1+k+k by ring, show n+(k:ℤ)+k-1=n-1+k+k by ring,
      show n+(k:ℤ)+1=n+1+k by ring, show n+(k:ℤ)-1=n-1+k by ring]
  linear_combination a+b

def T (a : ℕ) : ℕ := (L (↑(2^(a+1):ℕ))).toNat

lemma T_info (a : ℕ) : L (↑(2^(a+1):ℕ)) = (T a:ℤ) ∧
    3 ≤ T a ∧ T a % 4 = 3 ∧ (0 < a → T a % 3 = 1 ∨ T a % 3 = 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h := lshift 0 (2^(a+1)) (even_two.pow_of_ne_zero (by omega))
    rw [zero_add, ← Int.natCast_add, ← mul_two, ← pow_succ, ih.1, show L 0 = 2 by decide] at h
    have h3 : (3:ℤ) ≤ T a := by exact_mod_cast ih.2.1
    have hh : 0 ≤ L (↑(2^(a+1+1):ℕ)) := by nlinarith
    have he : L (↑(2^(a+1+1):ℕ)) = (T (a+1):ℤ) := (Int.toNat_of_nonneg hh).symm
    rw [he] at h
    have hc : T (a+1) + 2 = T a * T a := by exact_mod_cast h
    refine ⟨he, ?_, ?_, ?_⟩
    · rw [he] at hh
      have : (3:ℤ) ≤ T (a+1) := by nlinarith
      omega
    · have hm := congrArg (· % 4) hc
      rw [Nat.mul_mod, ih.2.2.1] at hm
      omega
    · intro _
      have hm := congrArg (· % 3) hc
      rw [Nat.mul_mod] at hm
      have hz : T a % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases T a % 3 <;> omega

lemma repeat_shift (A : ℤ → ℤ) (u : ℤ) {k : ℕ}
    (hs : ∀ n : ℤ, A (n+k+k) + A n = L k * A (n+k)) (t : ℕ) :
    L k ∣ A (u+↑((k+k)*(2*t+1))) + A u := by
  induction t with
  | zero =>
    rw [mul_zero,zero_add,mul_one,Int.natCast_add,←add_assoc,hs u]
    exact dvd_mul_right _ _
  | succ t ih =>
    let v : ℤ := u+↑((k+k)*(2*t+1))
    have eq : u+↑((k+k)*(2*(t+1)+1)) = v+k+k+k+k := by
      unfold v
      push_cast
      ring
    rw [eq,show A (v+k+k+k+k) + A u = (A (v+k+k+k+k)+A (v+k+k)) -
      (A (v+k+k) + A v) + (A v + A u) by ring, hs (v+k+k), hs v]
    exact dvd_add (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) ih

lemma decomp {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ a t : ℕ, n = (2^(a+1)+2^(a+1))*(2*t+1) ∧ (8 ∣ n → 0 < a) := by
  obtain ⟨e,q,hq,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  obtain ⟨t,ht⟩ : ∃ t, q=2*t+1 := ⟨q/2,by omega⟩
  subst q
  have he2 : 2 ≤ e := by
    by_contra! bad
    interval_cases e <;> norm_num at he <;> omega
  obtain ⟨a,ha⟩ : ∃ a, e=a+2 := ⟨e-2,by omega⟩
  subst e
  refine ⟨a,t,?_,?_⟩
  · rw [he, pow_succ (2:ℕ) (a+1),mul_two]
  · intro h
    by_contra! bad
    have : a=0 := by omega
    subst a
    norm_num at he
    omega

lemma gcd_part {d k t : ℕ} (h : 2*d ∣ (k+k)*(2*t+1)) :
    Nat.gcd d (k+k) ∣ k := by
  have h1 : d ∣ k*(2*t+1) := by
    rw [←two_mul,mul_assoc] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have h2 := (Nat.gcd_dvd_left d (k+k)).trans h1
  have h3 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d (k+k)) t
  rw [show k*(2*t+1)=(k+k)*t + k by ring] at h2
  have hh := Nat.dvd_sub h2 h3
  rwa [Nat.add_sub_cancel_left] at hh

lemma neg_fib {i : ℕ} (hi : 0 < i) (h4 : 4 ∣ i) :
    ∃ a : ℕ, (∀ d : ℕ, (T a:ℤ) ∣ (Nat.fib (i+d):ℤ) + Nat.fib d) ∧
      (∀ d : ℕ, 2*d ∣ i → Nat.gcd d (2^(a+1)+2^(a+1)) ∣ 2^(a+1)) := by
  obtain ⟨a,t,he,_⟩ := decomp hi h4
  refine ⟨a,?_,?_⟩
  · intro d
    have hs := repeat_shift fib d (k:=2^(a+1))
      (fun n => shift n _ (even_two.pow_of_ne_zero (by omega))) t
    rw [← he, add_comm (d:ℤ), ← Int.natCast_add,Int.fib_natCast,Int.fib_natCast,
      (T_info a).1] at hs
    exact hs
  · intro d hd
    rw [he] at hd
    exact gcd_part hd

lemma divisible {i d : ℕ} (hi : 0 < i) (h4 : 4 ∣ i) (h2 : 2*d ∣ i) (m n : ℤ)
    (hh : (Nat.fib (i+d):ℤ) = Nat.fib d * (m^2+n^2))
    (hl : (Nat.fib i:ℤ) = 4 * Nat.fib d*m*n) : False := by
  obtain ⟨a,hh1,hg⟩ := neg_fib hi h4
  have ha := (T_info a).2.2.1
  have hc := fib_coprime_L (L:=T a) (by omega) (hg d h2) (T_info a).1.symm (by positivity)
  have hc2 : (T a).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hd := hh1 d
  have hz := hh1 0
  rw [Nat.add_zero,Nat.fib_zero,Int.natCast_zero,add_zero,hl] at hz
  rw [hh] at hd
  apply no_sq_neg ha (m-n)
  apply (show IsCoprime (T a:ℤ) (2*Nat.fib d:ℤ) by
    simpa using (hc2.mul_right hc).isCoprime).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_right hd (2:ℤ)) hz using 1
  ring

end Lucas
end FibonacciTriangle

namespace FibonacciTriangle.Lucas

lemma lucas_mod (t : ℕ) : 16 ∣ L (6*t) - 2 := by
  suffices h : 16 ∣ L (6*t) - 2 ∧ 16 ∣ L (6*(t+1:ℕ)) - 2 from h.1
  induction t with
  | zero => decide
  | succ t ih =>
    have a := lshift (6*t) 6 (by decide)
    rw [show L (↑(6:ℕ)) = 18 by decide] at a
    refine ⟨ih.2,?_⟩
    have h := ih.2
    have g := ih.1
    push_cast at h ⊢
    rw [show 6*((t:ℤ)+1)=6*t+↑(6:ℕ) by norm_num; ring] at h
    rw [show 6*((t:ℤ)+1+1)=6*t+↑(6:ℕ)+↑(6:ℕ) by norm_num; ring]
    omega

lemma odd_square {m n : ℤ} (hp : m%2 ≠ n%2) : ∃ z : ℤ, (m-n)^2 = 8*z+1 := by
  obtain ⟨t,h⟩ : ∃ t : ℤ, m-n=2*t+1 := ⟨(m-n)/2,by omega⟩
  have h2 : (2:ℤ) ∣ t*(t+1) := by
    by_cases ht : 2 ∣ t
    · exact dvd_mul_of_dvd_left ht _
    exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨z,hz⟩ := h2
  refine ⟨z,?_⟩
  rw [h]
  linear_combination 4*hz

open Nat in
lemma mod_eight {i d g : ℕ} (hs : 6 ∣ i) (hg : g = i.gcd d)
    {m n : ℤ} (hp : m%2 ≠ n%2)
    (hh : (fib (i+d):ℤ) = fib g * (m^2+n^2))
    (hl : (fib i:ℤ) = 4 * fib g*m*n) :
    fib d % 8 = fib g % 8 := by
  have hm : (2:ℤ) ∣ m*n := by
    by_cases h : 2 ∣ m
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  have hdiv : (2:ℤ) ∣ (fib g:ℤ) * (2*(fib (d+1):ℤ)-fib d-1) := by
    by_cases h : 2 ∣ fib d
    · have hi : 2 ∣ fib i := dvd_trans (by decide : 2 ∣ fib 6) (Nat.fib_dvd 6 i hs)
      have hg2 : 2 ∣ fib g := by rw [hg,Nat.fib_gcd]; exact Nat.dvd_gcd hi h
      exact dvd_mul_of_dvd_left (by omega) _
    exact dvd_mul_of_dvd_right (by omega) _
  have hterm : (16:ℤ) ∣ (fib i:ℤ) * (2*(fib (d+1):ℤ)-fib d-1) := by
    obtain ⟨u,hu⟩ := hm
    obtain ⟨v,hv⟩ := hdiv
    refine ⟨u*v,?_⟩
    rw [hl]
    linear_combination 4*(fib g:ℤ)*(2*(fib (d+1):ℤ)-fib d-1)*hu + 8*u*hv
  have ha : 2*(fib (i+d):ℤ) - fib i =
      L i * fib d + fib i * (2*(fib (d+1):ℤ)-fib d-1) := by
    simp only [← Int.fib_natCast, Int.natCast_add, Int.natCast_one]
    rw [Int.fib_add (i:ℤ) d]
    have hc := Int.fib_add_two ((i:ℤ)-1)
    rw [show (i:ℤ)-1+2=i+1 by ring,sub_add_cancel] at hc
    unfold L
    linear_combination -Int.fib d * hc
  have hluc : (16:ℤ) ∣ L i - 2 := by
    obtain ⟨t,ht⟩ := hs
    rw [ht, Int.natCast_mul]
    exact lucas_mod t
  obtain ⟨x,hx⟩ := hluc
  obtain ⟨y,hy⟩ := hterm
  obtain ⟨z,hz⟩ := odd_square hp
  have he : (fib d:ℤ) - fib g = 8*((fib g:ℤ)*z - x*fib d-y) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination 2*hh - hl - ha + 2*(fib g:ℤ)*hz - (fib d:ℤ)*hx - hy
  omega
end FibonacciTriangle.Lucas
namespace FibonacciTriangle.Lucas
open Int

lemma sq_shift (n : ℤ) {k : ℕ} (hk : Even k) (t : ℕ) :
    L k ∣ fib (n+↑((k+k)*t))^2 - fib n^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    let v := n+↑((k+k)*t)
    have e : n+↑((k+k)*(t+1)) = v+k+k := by unfold v; push_cast; ring
    rw [e,show fib (v+k+k)^2 - fib n^2 =
        (fib (v+k+k)+fib v)*(fib (v+k+k)-fib v) + (fib v^2-fib n^2) by ring,
        shift v k hk]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ih

end FibonacciTriangle.Lucas

/-! A Jacobi-symbol obstruction for the Fibonacci triangle problem. -/

namespace FibonacciTriangle

theorem no_sq_thirty {L : ℕ} (h8 : L % 8 = 7) (h3 : L % 3 = 2) (h5 : L % 5 = 2)
    (x : ℤ) : ¬ (L:ℤ) ∣ x^2-30 := by
  have ho : Odd L := Nat.odd_iff.mpr (by omega)
  have j2 : jacobiSym 2 L = 1 := by
    rw [jacobiSym.mod_right 2 ho]
    change jacobiSym 2 (L % 8) = 1
    rw [h8]
    norm_num
  have j3 : jacobiSym 3 L = 1 := by
    rw [jacobiSym.mod_right 3 ho]
    change jacobiSym 3 (L % 12) = 1
    rw [show L % 12 = 11 by omega]
    norm_num
  have j5 : jacobiSym 5 L = -1 := by
    rw [jacobiSym.mod_right 5 ho]
    change jacobiSym 5 (L % 20) = -1
    rw [show L % 20 = 7 by omega]
    norm_num
  have j30 : jacobiSym 30 L = -1 := by
    rw [show (30:ℤ) = 2*3*5 by decide, jacobiSym.mul_left, jacobiSym.mul_left, j2, j3, j5]
    norm_num
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero] at hd
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one j30 ⟨(x : ZMod L), by rw [← hd,pow_two]⟩

end FibonacciTriangle

/-!
# The obstruction at 1030 for the Fibonacci triangle problem

For every index at least two, one of the two Lucas moduli
has Jacobi symbol -1 at 1030.
-/

namespace FibonacciTriangle

private def orbit103 (n : ℕ) : Prop :=
  n%103 = 47 ∨ n%103 = 44 ∨ n%103 = 80 ∨ n%103 = 12 ∨
  n%103 = 39 ∨ n%103 = 77 ∨ n%103 = 56

private lemma doubling_residues (T : ℕ → ℕ) (hz : T 0 = 3)
    (hs : ∀ a, T (a+1)+2 = T a*T a) {a : ℕ} (ha : 2 ≤ a) :
    T a % 8 = 7 ∧ T a % 5 = 2 ∧ orbit103 (T a) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h₁ := hs 0
    norm_num [hz] at h₁
    have he : T 1 = 7 := by omega
    have h₂ := hs 1
    norm_num [he] at h₂
    rw [show T 2 = 47 by omega]
    unfold orbit103
    decide
  | succ a _ ih =>
    obtain ⟨h8,h5,ht⟩ := ih
    have h (b : ℕ) : (T (a+1)+2)%b = (T a%b * (T a%b))%b := by
      rw [hs,Nat.mul_mod]
    refine ⟨?_,?_,?_⟩
    · have hh := h 8
      rw [h8] at hh
      omega
    · have hh := h 5
      rw [h5] at hh
      omega
    · have hh := h 103
      unfold orbit103 at ht ⊢
      rcases ht with e|e|e|e|e|e|e <;> rw [e] at hh <;> omega

private lemma no_sq_1030_aux {L : ℕ} (h8 : L%8 = 7)
    (h5 : L%5 = 2 ∨ L%5 = 3)
    (ht : L%103 = 47 ∨ L%103 = 44 ∨ L%103 = 80 ∨ L%103 = 12 ∨
      L%103 = 39 ∨ L%103 = 77 ∨ L%103 = 73)
    (x : ℤ) : ¬ (L:ℤ) ∣ x^2-1030 := by
  have ho : Odd L := Nat.odd_iff.mpr (by omega)
  have j2 : jacobiSym 2 L = 1 := by
    rw [jacobiSym.mod_right 2 ho]
    change jacobiSym 2 (L%8) = 1
    rw [h8]
    norm_num
  have j5 : jacobiSym 5 L = -1 := by
    rw [jacobiSym.mod_right 5 ho]
    change jacobiSym 5 (L%20) = -1
    rcases (show L%20 = 7 ∨ L%20 = 3 by omega) with h|h <;> rw [h] <;> norm_num
  have j103 : jacobiSym 103 L = 1 := by
    rw [jacobiSym.mod_right 103 ho]
    change jacobiSym 103 (L%412) = 1
    have h : L%412 = 47 ∨ L%412 = 147 ∨ L%412 = 183 ∨ L%412 = 115 ∨
        L%412 = 39 ∨ L%412 = 283 ∨ L%412 = 279 := by
      rcases ht with h|h|h|h|h|h|h <;> omega
    rcases h with e|e|e|e|e|e|e <;> rw [e] <;> norm_num
  have j1030 : jacobiSym 1030 L = -1 := by
    rw [show (1030:ℤ) = 2*5*103 by decide,jacobiSym.mul_left,jacobiSym.mul_left,j2,j5,j103]
    norm_num
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero] at hd
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one j1030 ⟨(x : ZMod L), by rw [← hd,pow_two]⟩

private lemma second_residues {t : ℕ} (h8 : t%8 = 7) (h5 : t%5 = 2)
    (ht : t%103 = 56) :
    let M := (t^2-3)/2
    M%8 = 7 ∧ M%5 = 3 ∧ M%103 = 73 := by
  have e16 : t^2%16 = 1 := by
    clear h5 ht
    rw [pow_two,Nat.mul_mod]
    rcases (show t%16 = 7 ∨ t%16 = 15 by omega) with h|h <;> rw [h]
  have e5 : t^2%5 = 4 := by rw [pow_two,Nat.mul_mod,h5]
  have e103 : t^2%103 = 46 := by rw [pow_two,Nat.mul_mod,ht]
  dsimp only
  clear h8 h5 ht
  generalize t^2 = u at e16 e5 e103 ⊢
  have he : u = 2*((u-3)/2)+3 := by omega
  refine ⟨?_,?_,?_⟩
  · clear e103 e5; omega
  · clear e103 e16; omega
  · clear e5 e16; omega

theorem no_sq_1030 (T : ℕ → ℕ) (hz : T 0 = 3) (hs : ∀ a, T (a+1)+2=T a*T a)
    {a : ℕ} (ha : 2 ≤ a) (x : ℤ) :
    ¬ ((T a:ℤ) ∣ x^2-1030 ∧ ((((T a)^2-3)/2:ℕ):ℤ) ∣ x^2-1030) := by
  obtain ⟨h8,h5,ht⟩ := doubling_residues T hz hs ha
  rintro ⟨h₁,h₂⟩
  by_cases he : T a % 103 = 56
  · obtain ⟨hm8,hm5,hm103⟩ := second_residues h8 h5 he
    exact no_sq_1030_aux hm8 (Or.inr hm5) (by omega) x h₂
  · unfold orbit103 at ht
    exact no_sq_1030_aux h8 (Or.inl h5) (by omega) x h₁

end FibonacciTriangle

namespace FibonacciTriangle.Lucas

lemma T_recur (a : ℕ) : T (a+1) + 2 = T a*T a := by
  have h := lshift 0 (2^(a+1)) (even_two.pow_of_ne_zero (by omega))
  rw [zero_add, ← Int.natCast_add, ← mul_two, ← pow_succ, (T_info a).1,
    (T_info (a+1)).1,show L 0 = 2 by decide] at h
  exact_mod_cast h

def M (a : ℕ) : ℕ := (T a ^ 2 - 3) / 2

lemma M_dvd (a : ℕ) : (M a:ℤ) ∣ L (↑(3*2^(a+1):ℕ)) := by
  let k := 2^(a+1)
  have h := lshift k k (by unfold k;exact even_two.pow_of_ne_zero (by omega))
  rw [←Int.natCast_add,←Int.natCast_add,
    show k+k+k=3*k by omega,←mul_two, show k*2=2^(a+1+1) by rfl,
    (T_info a).1,(T_info (a+1)).1] at h
  have ha : (T (a+1):ℤ) + 2 = (T a:ℤ)*T a := by exact_mod_cast T_recur a
  have h4 := (T_info a).2.2.1
  have he : 2*M a + 3 = T a^2 := by
    unfold M
    have hm : T a^2%2=1 := by rw [sq,Nat.mul_mod,show T a%2=1 by omega]
    have ht := (T_info a).2.1
    have : 9 ≤ T a^2 := by nlinarith
    omega
  have hc : (2:ℤ)*M a + 3 = (T a:ℤ)^2 := by exact_mod_cast he
  refine ⟨2*T a,?_⟩
  change L (↑(3*k)) = _
  linear_combination h + (T a:ℤ)*ha - (T a:ℤ)*hc

lemma M_four (a : ℕ) : M a%4 = 3 := by
  have h := (T_info a).2.2.1
  have hn := (T_info a).2.1
  have hb : 9 ≤ T a^2 := by nlinarith
  have hm : T a^2%8=1 := by
    rw [sq,Nat.mul_mod]
    rcases (show T a%8=3 ∨ T a%8=7 by omega) with e|e <;> rw [e]
  unfold M
  omega

lemma T_res {a : ℕ} (ha : 2 ≤ a) :
    T a%8=7 ∧ T a%3=2 ∧ T a%5=2 := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    have he := T_recur a
    have h8 := congrArg (·%8) he
    have h3 := congrArg (·%3) he
    have h5 := congrArg (·%5) he
    rw [Nat.mul_mod,ih.1] at h8
    rw [Nat.mul_mod,ih.2.1] at h3
    rw [Nat.mul_mod,ih.2.2] at h5
    omega
end FibonacciTriangle.Lucas

namespace FibonacciTriangle.Lucas
open Int

lemma alt_shift (b : ℤ) {k : ℕ} (hk : Even k) (t : ℕ) :
    fib (b+↑((k+k)*t)) ≡ fib b [ZMOD L k] ∨
    fib (b+↑((k+k)*t)) ≡ -fib b [ZMOD L k] := by
  induction t with
  | zero => left; simp
  | succ t ih =>
    let v := b+↑((k+k)*t)
    have e : b+↑((k+k)*(t+1)) = v+k+k := by unfold v; push_cast; ring
    have h : fib (v+k+k) ≡ -fib v [ZMOD L k] := by
      symm
      rw [Int.modEq_iff_dvd,sub_neg_eq_add,shift v k hk]
      exact dvd_mul_right _ _
    rw [e]
    rcases ih with ih|ih
    · exact Or.inr (h.trans ih.neg)
    · left
      exact h.trans (by simpa only [neg_neg] using ih.neg)

lemma half_square (b : ℤ) (hb : Even b.natAbs) {k : ℕ} (hk : Even k) (t : ℕ) :
    L k ∣ 5*fib (b+↑(k*(2*t+1)))^2+5*fib b^2+4 := by
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul b k
  rw [hb.neg_one_pow,one_mul,show b+2*(k:ℤ) = b+k+k by ring] at h
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq k
  rw [Int.natAbs_natCast,hk.neg_one_pow] at hc
  have hf := Int.fib_add_two ((k:ℤ)-1)
  rw [show (k:ℤ)-1+2=k+1 by ring,sub_add_cancel] at hf
  have hn : L k ^ 2 - 5*fib k ^ 2 = 4 := by
    unfold L
    linear_combination 4*hc + (fib ((k:ℤ)+1)-fib ((k:ℤ)-1)+fib k)*hf
  have hs := shift b k hk
  obtain ⟨w,hw⟩ := sq_shift (b+k) hk t
  rw [show b+↑(k*(2*t+1))=b+k+↑((k+k)*t) by push_cast;ring]
  refine ⟨5*w+5*fib b*fib (b+k)+L k,?_⟩
  linear_combination 5*hw + 5*h + 5*fib b*hs - hn

lemma not_swap {N : ℕ} {i j x y m n : ℤ} (hn : N%4=3)
    (hs : fib i ≡ fib x [ZMOD N] ∨ fib i ≡ -fib x [ZMOD N])
    (ht : fib j ≡ -fib y [ZMOD N])
    (hy : 2*fib y - fib x = 2 ∨ 2*fib y + fib x = 2)
    (hh : fib j = m^2+n^2) (hl : fib i = 4*m*n) : False := by
  have hc : N.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hd : IsCoprime (N:ℤ) 2 := by simpa using hc.isCoprime
  have aux (z : ℤ) (hz : fib i ≡ z [ZMOD N]) (h1 : 2*fib y-z = 2 ∨ 2*fib y+z=2) : False := by
    rcases h1 with hy|hy
    · have h := (ht.mul_left 2).add hz
      apply no_sq_neg hn (m+n)
      apply hd.dvd_of_dvd_mul_left
      rw [show 2*((m+n)^2+1)=(2*fib j+fib i) - (2*(-fib y)+z) by
        rw [hh,hl];linear_combination -hy]
      exact h.symm.dvd
    · have h := (ht.mul_left 2).sub hz
      apply no_sq_neg hn (m-n)
      apply hd.dvd_of_dvd_mul_left
      rw [show 2*((m-n)^2+1)=(2*fib j-fib i) - (2*(-fib y)-z) by
        rw [hh,hl];linear_combination -hy]
      exact h.symm.dvd
  rcases hs with h|h
  · exact aux _ h hy
  exact aux _ h (by omega)

lemma anchored_lift {D : ℕ → ℕ} {c r u v : ℕ} {i j x y m n : ℤ}
    (hD : ∀ a, D a%4=3) (hd : ∀ a, (D a:ℤ) ∣ L (↑(c*2^(a+1):ℕ)))
    (hi : i=x+↑(c*2^(r+1)*(2*u+1))) (hj : j=y+↑(c*v))
    (h4 : 4 ∣ v) (hy : 2*fib y - fib x = 2 ∨ 2*fib y + fib x = 2)
    (hh : fib j=m^2+n^2) (hl : fib i=4*m*n) :
    2^(r+2) ∣ v := by
  by_contra bad
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => bad (h ▸ dvd_zero _))
  obtain ⟨a,t,he,_⟩ := decomp hv h4
  have har : a+2 ≤ r+1 := by
    by_contra! ha
    apply bad
    rw [he,←mul_two,←pow_succ]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _
  obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 2 har
  let k := c*2^(a+1)
  have hk : Even k := by
    unfold k
    exact Even.mul_left (even_two.pow_of_ne_zero (by omega)) _
  have ei : i=x+↑((k+k)*(w*(2*u+1))) := by
    unfold k
    rw [hi,hw,pow_succ 2 (a+1)]
    push_cast
    ring
  have ej : j=y+↑((k+k)*(2*t+1)) := by
    unfold k
    rw [hj,he]
    push_cast
    ring
  have hs : fib i ≡ fib x [ZMOD D a] ∨ fib i ≡ -fib x [ZMOD D a] := by
    rw [ei]
    exact (alt_shift x hk (w*(2*u+1))).imp (Int.ModEq.of_dvd (hd a)) (Int.ModEq.of_dvd (hd a))
  have ht : fib j ≡ -fib y [ZMOD D a] := by
    symm
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,ej]
    exact dvd_trans (hd a) (repeat_shift fib y (fun n => shift n k hk) t)
  exact not_swap (hD a) hs ht hy hh hl

lemma shift_test {N k u v : ℕ} {i j x y m n C : ℤ} (hk : Even k)
    (ho : N%4=3) (hd : (N:ℤ) ∣ L k)
    (hi : i=x+↑(k*(2*u+1))) (hj : j=y+↑((k+k)*v)) (hx : Even x.natAbs)
    (hc : 4*C = 5*(20*fib y^2+5*fib x^2+4))
    (hh : fib j=m^2+n^2) (hl : fib i=4*m*n) :
    (N:ℤ) ∣ (5*(m^2-n^2))^2-C := by
  have h1 : (N:ℤ) ∣ 5*fib i^2+5*fib x^2+4 := by
    rw [hi]; exact dvd_trans hd (half_square x hx hk u)
  have h2 : (N:ℤ) ∣ fib j^2 - fib y^2 := by
    rw [hj]; exact dvd_trans hd (sq_shift y hk v)
  have h3 : fib i^2 + 4*(m^2-n^2)^2 = 4*fib j^2 := by rw [hl,hh];ring
  have hp : N.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have h4 : IsCoprime (N:ℤ) 4 := by simpa using (hp.mul_right hp).isCoprime
  apply h4.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_right h2 (100:ℤ)) (dvd_mul_of_dvd_right h1 (5:ℤ)) using 1
  linear_combination 25*h3 - hc

lemma both_tests {r u v : ℕ} {i j x y m n C : ℤ}
    (hi : i=x+↑(3*2^(r+1)*(2*u+1))) (hj : j=y+↑(3*v))
    (hx : Even x.natAbs) (h4 : 4 ∣ v)
    (hy : 2*fib y - fib x = 2 ∨ 2*fib y + fib x = 2)
    (hc : 4*C = 5*(20*fib y^2+5*fib x^2+4))
    (hh : fib j=m^2+n^2) (hl : fib i=4*m*n) :
    ((T r:ℤ) ∣ (5*(m^2-n^2))^2-C) ∧ ((M r:ℤ) ∣ (5*(m^2-n^2))^2-C) := by
  obtain ⟨w,hw⟩ := anchored_lift M_four M_dvd hi hj h4 hy hh hl
  have hk : Even (2^(r+1):ℕ) := even_two.pow_of_ne_zero (by omega)
  rw [hw,pow_succ 2 (r+1)] at hj
  constructor
  · apply shift_test (u:=3*u+1) (v:=3*w) hk (T_info r).2.2.1
      (by rw [(T_info r).1]) _ _ hx hc hh hl
    · rw [hi];push_cast;ring
    · rw [hj];push_cast;ring
  · apply shift_test (u:=u) (v:=w) (Even.mul_left hk 3) (M_four r)
      (M_dvd r) hi _ hx hc hh hl
    rw [hj];push_cast;ring

lemma fail30 {r : ℕ} (hr : 1 ≤ r) (z : ℤ)
    (h : ((T r:ℤ) ∣ z^2-30) ∧ ((M r:ℤ) ∣ z^2-30)) : False := by
  by_cases he : 2 ≤ r
  · obtain ⟨h8,h3,h5⟩ := T_res he
    exact no_sq_thirty h8 h3 h5 z h.1
  have hre : r = 1 := by omega
  rw [hre,show M 1 = 23 by decide] at h
  have hz := Int.emod_eq_zero_of_dvd h.2
  rw [Int.sub_emod,sq,Int.mul_emod] at hz
  have ht : 0 ≤ z%23 := by omega
  have hu : z%23 < 23 := by omega
  interval_cases z%23 <;> contradiction

end FibonacciTriangle.Lucas

namespace FibonacciTriangle.Lucas
open Nat

lemma fd_one {d : ℕ} (h : fib d%8=1) : d%12=1 ∨ d%12=2 ∨ d%12=11 := by
  have per (i : ℕ) : fib (i+12)%8 = fib i%8 := by
    rw [show i+12=i+11+1 by omega, fib_add,show fib 11 = 89 by decide,show fib 12=144 by decide]
    omega
  have allper : ∀ i : ℕ, fib (i%12)%8=fib i%8 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i<12
      · rw [Nat.mod_eq_of_lt hi]
      obtain ⟨v,hv⟩ : ∃ v, i=v+12 := ⟨i-12,by omega⟩
      subst i
      rw [per v, Nat.add_mod_right]
      exact ih v (by omega)
  rw [← allper] at h
  have hd : d % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases d % 12 <;> first | contradiction | decide

lemma split_twelve {i : ℕ} {x : ℤ} (hx : x < i) (hv : 12 ∣ ((i:ℤ)-x).toNat) :
    ∃ r u : ℕ, (i:ℤ)=x+↑(3*2^(r+1)*(2*u+1)) ∧ 1 ≤ r ∧
       (24 ∣ ((i:ℤ)-x).toNat → 2 ≤ r) := by
  obtain ⟨a,t,he,ha⟩ := decomp (n:=((i:ℤ)-x).toNat/3) (by omega) (by omega)
  refine ⟨a+1,t,?_,by omega,fun h => by have := ha (by omega);omega⟩
  rw [← mul_two,← pow_succ] at he
  rw [mul_assoc,← he]
  omega

lemma choose_pos {i j : ℕ} (hi : 6 < i) (hj : i < j) (h6 : 6 ∣ i)
    (h4 : 4 ∣ j → 4 ∣ i) (hd : fib (j-i)%8=1) :
    ∃ x y : ℤ, x < i ∧ y < j ∧ 12 ∣ ((i:ℤ)-x).toNat ∧ 12 ∣ ((j:ℤ)-y).toNat ∧
    ((x=0 ∧ (y=1 ∨ y= -1 ∨ y=2)) ∨
     ((x=6 ∨ x= -6) ∧ (y=5 ∨ y= -5) ∧ 24 ∣ ((i:ℤ)-x).toNat)) := by
  have hd' := fd_one hd
  by_cases h : 12 ∣ i
  · rcases hd' with h'|h'|h'
    · exact ⟨0,1,by omega,by omega,by omega,by omega,by left;decide⟩
    · exact ⟨0,2,by omega,by omega,by omega,by omega,by left;decide⟩
    · exact ⟨0,-1,by omega,by omega,by omega,by omega,by left;decide⟩
  obtain ⟨x,hx,hx'⟩ : ∃ x : ℤ, (x=6 ∨ x= -6) ∧ 24 ∣ ((i:ℤ)-x).toNat := by
    by_cases hi' : i%24=6
    · exact ⟨6,Or.inl rfl,by omega⟩
    exact ⟨-6,Or.inr rfl,by omega⟩
  by_cases h' : j%12=5
  · exact ⟨x,5,by omega,by omega,by omega,by omega,Or.inr ⟨hx,Or.inl rfl,hx'⟩⟩
  exact ⟨x,-5,by omega,by omega,by omega,by omega,Or.inr ⟨hx,Or.inr rfl,hx'⟩⟩

theorem exclude_unit {i j : ℕ} {m n : ℤ}
    (hi : 6 < i) (hj : i < j) (h6 : 6 ∣ i)
    (h4 : 4 ∣ j → 4 ∣ i) (hd : fib (j-i)%8=1)
    (hh : (fib j:ℤ) = m^2+n^2) (hl : (fib i:ℤ) = 4*m*n) : False := by
  obtain ⟨x,y,hx,hy,hx12,hy12,hxy⟩ := choose_pos hi hj h6 h4 hd
  obtain ⟨r,u,hi',hr,hr'⟩ := split_twelve hx hx12
  let v := ((j:ℤ)-y).toNat/3
  have hj' : (j:ℤ)=y+↑(3*v) := by unfold v;omega
  have hv : 4 ∣ v := by unfold v;omega
  rw [← Int.fib_natCast] at hh hl
  rcases hxy with ⟨rfl,hy⟩|⟨hx,hy,h24⟩
  · have hfy : Int.fib y=1 := by rcases hy with rfl|rfl|rfl <;> decide
    apply fail30 hr (5*(m^2-n^2))
    apply both_tests hi' hj' (by decide) hv _ _ hh hl
    · rw [hfy];decide
    · rw [hfy];decide
  · have hf : Int.fib x=8 ∨ Int.fib x= -8 := by rcases hx with rfl|rfl <;> decide
    have hfy : Int.fib y=5 := by rcases hy with rfl|rfl <;> decide
    have hev : Even x.natAbs := by rcases hx with rfl|rfl <;> decide
    apply no_sq_1030 T (by decide) T_recur (hr' h24) (5*(m^2-n^2))
    apply both_tests hi' hj' hev hv _ _ hh hl
    · omega
    · rw [hfy];rcases hf with h|h <;> rw [h] <;> decide
end FibonacciTriangle.Lucas

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio
noncomputable section

def Twins (x y : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b*φ ∧ y = a + b*ψ

lemma twins_int (a : ℤ) : Twins a a := ⟨a,0,by simp,by simp⟩

lemma twins_nat (a : ℕ) : Twins a a := by exact_mod_cast twins_int a

lemma Twins.add {x y z w : ℝ} (h : Twins x y) (k : Twins z w) :
    Twins (x+z) (y+w) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  exact ⟨a+c,b+d,by push_cast;ring,by push_cast;ring⟩

lemma Twins.sub {x y z w : ℝ} (h : Twins x y) (k : Twins z w) :
    Twins (x-z) (y-w) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  exact ⟨a-c,b-d,by push_cast;ring,by push_cast;ring⟩

lemma Twins.mul {x y z w : ℝ} (h : Twins x y) (k : Twins z w) :
    Twins (x*z) (y*w) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  refine ⟨a*c+b*d,a*d+b*c+b*d,?_,?_⟩ <;> push_cast
  · linear_combination (b:ℝ)*d*goldenRatio_sq
  · linear_combination (b:ℝ)*d*goldenConj_sq

lemma Twins.pow {x y : ℝ} (h : Twins x y) (n : ℕ) : Twins (x^n) (y^n) := by
  induction n with
  | zero => simpa using twins_nat 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Twins.norm {x y : ℝ} (h : Twins x y) (hy : y ≠ 0) : 1 ≤ |x| * |y| := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  have hx : (a:ℝ) + b*φ ≠ 0 := by
    intro he
    by_cases hb : b=0
    · rw [hb,Int.cast_zero,zero_mul,add_zero] at he hy
      exact hy he
    apply goldenRatio_irrational
    refine ⟨-(a:ℚ)/b,?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)).mpr
    linarith
  let N : ℤ := a*a+a*b-b*b
  have he : ((a:ℝ)+b*φ)*(a+b*ψ) = (N:ℝ) := by
    unfold N
    push_cast
    linear_combination (a:ℝ)*b*goldenRatio_add_goldenConj + (b:ℝ)^2*goldenRatio_mul_goldenConj
  have hn : N ≠ 0 := by
    intro hn
    exact mul_ne_zero hx hy (by rw [he,hn,Int.cast_zero])
  rw [←abs_mul,he]
  exact_mod_cast (show (1:ℤ) ≤ |N| from Int.add_one_le_iff.mpr (abs_pos.mpr hn))

end
end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

/-- The two embeddings of an element of the order generated by x. -/
def DP (x y a b : ℝ) := ∃ c e : ℤ, a = c+e*x ∧ b = c+e*y

lemma dp_int (x y : ℝ) (c : ℤ) : DP x y c c := ⟨c,0,by simp,by simp⟩

lemma DP.sub {x y a b c d : ℝ} (ha : DP x y a b) (hc : DP x y c d) :
    DP x y (a-c) (b-d) := by
  obtain ⟨p,q,rfl,rfl⟩ := ha
  obtain ⟨r,s,rfl,rfl⟩ := hc
  exact ⟨p-r,q-s,by push_cast;ring,by push_cast;ring⟩

lemma DP.twins {x y a b : ℝ} (h : DP x y a b) (ht : Twins x y) : Twins a b := by
  obtain ⟨c,e,rfl,rfl⟩ := h
  exact (twins_int c).add ((twins_int e).mul ht)

lemma Twins.tr_norm {x y : ℝ} (ht : Twins x y) :
    ∃ p q : ℤ, x+y=p ∧ x*y=q := by
  obtain ⟨a,b,rfl,rfl⟩ := ht
  refine ⟨2*a+b,a*a+a*b-b*b,?_,?_⟩ <;> push_cast
  · linear_combination (b:ℝ)*goldenRatio_add_goldenConj
  linear_combination (a:ℝ)*b*goldenRatio_add_goldenConj + (b:ℝ)^2*goldenRatio_mul_goldenConj

lemma DP.shift {x y a b : ℝ} (h : DP x y a b) (ht : Twins x y) :
    DP x y (x*a) (y*b) := by
  obtain ⟨c,e,rfl,rfl⟩ := h
  obtain ⟨p,q,hp,hq⟩ := ht.tr_norm
  refine ⟨-e*q,c+e*p,?_,?_⟩ <;> push_cast <;> rw [←hp,←hq] <;> ring

def Primitive (a b c d : ℝ) := ∃ u v r s : ℝ, Twins u v ∧ Twins r s ∧
  u*a + r*c = 1 ∧ v*b + s*d = 1

lemma prim_int {m n : ℤ} (h : m.gcd n = 1) : Primitive m m n n := by
  have h1 : (Int.gcdA m n:ℝ)*m+(Int.gcdB m n:ℝ)*n=1 := by
    have H := Int.gcd_eq_gcd_ab m n
    rw [h,Nat.cast_one] at H
    rw [mul_comm,mul_comm (Int.gcdB m n:ℝ)]
    exact_mod_cast H.symm
  exact ⟨_,_,_,_,twins_int (Int.gcdA m n),twins_int (Int.gcdB m n),h1,h1⟩

lemma Primitive.step {x y a b c d : ℝ} (h : Primitive a b c d) (ht : Twins x y) :
    Primitive c d (x*c-a) (y*d-b) := by
  obtain ⟨u,v,r,s,hu,hr,h1,h2⟩ := h
  have hz : Twins 0 0 := by simpa using twins_int 0
  refine ⟨_,_,_,_,(hu.mul ht).add hr,hz.sub hu,?_,?_⟩
  · linear_combination h1
  linear_combination h2

lemma Primitive.flip {a b c d : ℝ} (h : Primitive a b c d) :
    Primitive a b (-c) (-d) := by
  obtain ⟨u,v,r,s,hu,hr,h1,h2⟩ := h
  have hz : Twins 0 0 := by simpa using twins_int 0
  exact ⟨_,_,_,_,hu,hz.sub hr,by linear_combination h1,by linear_combination h2⟩

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

lemma Twins.nonzero {a b : ℝ} (h : Twins a b) (ha : 0 < a) : b ≠ 0 := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  intro he
  by_cases hn : n=0
  · rw [hn,Int.cast_zero,zero_mul,add_zero] at he ha
    exact ha.ne' he
  apply goldenConj_irrational
  refine ⟨-(m:ℚ)/n,?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast hn : (n:ℝ) ≠ 0)).mpr
  linarith

lemma elliptic {y b d K : ℝ} (hy : |y| ≤ 1) (he : b^2+d^2-y*b*d=K) :
    b^2+d^2 ≤ 2*K := by
  have hu : y*b*d ≤ |b*d| := by
    rw [mul_assoc]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hy)
  rw [abs_mul] at hu
  linarith only [he,hu,sq_nonneg (|b| - |d|),sq_abs b,sq_abs d]

structure Move (x y H K a b c d : ℝ) : Prop where
  first : DP x y a b
  second : DP x y c d
  prim : Primitive a b c d
  realQ : a^2+c^2-x*a*c=H
  conjQ : b^2+d^2-y*b*d=K
  pos : 0 < c
  le : c ≤ a

structure Stop (x y H K a b c d : ℝ) : Prop where
  first : DP x y a b
  second : DP x y c d
  prim : Primitive a b c d
  realQ : a^2+c^2+x*a*c=H
  conjQ : b^2+d^2+y*b*d=K
  pos : 0 < a
  nn : 0 ≤ c

theorem walk {x y H K a b c d : ℝ} (ht : Twins x y) (hx : 4 < x)
    (hy : |y| ≤ 1) (hH : 0 < H) (hK : 0 < K) (s : Move x y H K a b c d) :
    ∃ A B C D : ℝ, Stop x y H K A B C D := by
  obtain ⟨N,hN⟩ := exists_nat_gt (a*(2*K+1))
  induction N generalizing a b c d with
  | zero =>
    have ha := s.pos.trans_le s.le
    exact False.elim ((by simpa using hN : a*(2*K+1)<0).not_ge (by positivity))
  | succ N ih =>
    have hc := s.pos
    have ha := hc.trans_le s.le
    have hlarge : 2*c < a := by
      by_contra! he
      linarith only [s.realQ,hH,mul_pos ha hc,mul_le_mul_of_nonneg_right he ha.le,
        mul_le_mul_of_nonneg_right s.le hc.le,
        mul_lt_mul_of_pos_right hx (mul_pos ha hc)]
    have hprim := s.prim.step ht
    have hpair := (s.second.shift ht).sub s.first
    have h1 : c^2+(x*c-a)^2-x*c*(x*c-a)=H := by linear_combination s.realQ
    have h2 : d^2+(y*d-b)^2-y*d*(y*d-b)=K := by linear_combination s.conjQ
    by_cases he : 0 < x*c-a
    · have hcd := s.second.twins ht
      have hnorm := hcd.norm (hcd.nonzero hc)
      rw [abs_of_pos hc] at hnorm
      have hd : |d| ≤ 2*K+1 := by
        linarith only [elliptic hy s.conjQ,sq_nonneg b,sq_nonneg (|d|-1),sq_abs d,hK]
      have hc1 : 1 ≤ c*(2*K+1) :=
        hnorm.trans (mul_le_mul_of_nonneg_left hd hc.le)
      have hn : c*(2*K+1) < N := by
        rw [Nat.cast_succ] at hN
        linarith only [hN,hc1,mul_lt_mul_of_pos_right hlarge (by positivity : 0<2*K+1)]
      have hlt : x*c-a ≤ c := by
        apply le_of_mul_le_mul_left _ ha
        linarith only [s.realQ,hH,mul_le_mul_of_nonneg_right s.le hc.le]
      exact ih ⟨s.second,hpair,hprim,h1,h2,he,hlt⟩ hn
    have hz : DP x y 0 0 := by simpa using dp_int x y 0
    have hp : DP x y (-(x*c-a)) (-(y*d-b)) := by simpa using hz.sub hpair
    exact ⟨_,_,_,_,s.second,hp,hprim.flip,by linear_combination h1,
      by linear_combination h2,hc,by linarith⟩

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

lemma Stop.det {x y H K a b c d : ℝ}
    (s : Stop x y H K a b c d) (hx : 4 < x) (hy : |y| ≤ 1)
    (hlarge : 2*H*K < (x-y)^2) : (a*d-b*c)^2 < (x-y)^2 := by
  have hp : 0 ≤ x*a*c := mul_nonneg (mul_nonneg (by linarith) s.pos.le) s.nn
  have hr : a^2+c^2 ≤ H := by linarith only [s.realQ,hp]
  have hc : b^2+d^2 ≤ 2*K :=
    elliptic (y:=-y) (by rwa [abs_neg]) (by linear_combination s.conjQ)
  have h := mul_le_mul hr hc (by positivity) (by linarith only [hr,sq_nonneg a,sq_nonneg c])
  linarith only [h,hlarge,sq_nonneg (a*b+c*d)]

lemma det_zero {x y a b c d : ℝ} {p q r s : ℤ}
    (ha : a = p+q*x) (hb : b = p+q*y) (hc : c = r+s*x) (hd : d = r+s*y)
    (h : (a*d-b*c)^2 < (x-y)^2) : p*s=q*r := by
  have he : a*d-b*c = ((q*r-p*s:ℤ):ℝ)*(x-y) := by
    rw [ha,hb,hc,hd]
    push_cast
    ring
  rw [he,mul_pow] at h
  by_contra hn
  have h1 : (1:ℤ) ≤ |q*r-p*s| := Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
  have h2 : (1:ℝ) ≤ |((q*r-p*s:ℤ):ℝ)| := by exact_mod_cast h1
  have h3 := one_le_pow₀ h2 (n:=2)
  rw [sq_abs] at h3
  exact h.not_ge (le_mul_of_one_le_left (sq_nonneg _) h3)

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

private lemma rank_aux {p q r s : ℤ} (hp : p ≠ 0) (he : p*s=q*r) :
    ∃ A B U V : ℤ, A.gcd B=1 ∧ p=A*U ∧ q=A*V ∧ r=B*U ∧ s=B*V := by
  obtain ⟨A,B,h,hp',hr'⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left r hp)
  have he' : A*s=q*B := by
    apply mul_right_cancel₀ (show (Int.gcd p r:ℤ) ≠ 0 by
      exact_mod_cast (Int.gcd_pos_of_ne_zero_left r hp).ne')
    linear_combination he - s*hp' + q*hr'
  have hb := Int.gcd_eq_gcd_ab A B
  rw [h,Nat.cast_one] at hb
  refine ⟨A,B,_,q*Int.gcdA A B+s*Int.gcdB A B,h,hp',?_,hr',?_⟩
  · linear_combination q*hb - Int.gcdB A B*he'
  linear_combination s*hb + Int.gcdA A B*he'

lemma rank_one {p q r s : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (he : p*s=q*r) :
    ∃ A B U V : ℤ, 0 < A ∧ A.gcd B=1 ∧ p=A*U ∧ q=A*V ∧ r=B*U ∧ s=B*V := by
  have aux : ∃ A B U V : ℤ, A.gcd B=1 ∧ p=A*U ∧ q=A*V ∧ r=B*U ∧ s=B*V := by
    rcases hpq with hp|hq
    · exact rank_aux hp he
    obtain ⟨A,B,V,U,h,hq',hp',hs',hr'⟩ := rank_aux hq he.symm
    exact ⟨A,B,U,V,h,hp',hq',hr',hs'⟩
  obtain ⟨A,B,U,V,h,hp,hq,hr,hs⟩ := aux
  have hne : A ≠ 0 := by
    intro haz
    simp [hp,hq,haz] at hpq
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · exact ⟨-A,-B,-U,-V,neg_pos.mpr hneg,by simpa [Int.gcd_def] using h,
      by simpa using hp,by simpa using hq,by simpa using hr,by simpa using hs⟩
  exact ⟨A,B,U,V,hpos,h,hp,hq,hr,hs⟩

lemma Primitive.unit {a b c d u v : ℝ} {A B : ℤ}
    (h : Primitive a b c d) (ht : Twins u v)
    (ha : a = u*A) (hb : b = v*A) (hc : c = u*B) (hd : d = v*B) :
    |u*v|=1 := by
  obtain ⟨p,q,r,s,hp,hr,h1,h2⟩ := h
  have hi := (hp.mul (twins_int A)).add (hr.mul (twins_int B))
  rw [ha,hc] at h1
  rw [hb,hd] at h2
  have hi1 : u*(p*A+r*B)=1 := by linear_combination h1
  have hi2 : v*(q*A+s*B)=1 := by linear_combination h2
  have hv : v ≠ 0 := left_ne_zero_of_mul (show v*(q*A+s*B)≠0 by rw [hi2];norm_num)
  have hw : q*A+s*B ≠ 0 := right_ne_zero_of_mul (show v*(q*A+s*B)≠0 by rw [hi2];norm_num)
  have hle := mul_le_mul_of_nonneg_left (hi.norm hw) (abs_nonneg (u*v))
  rw [mul_one,←abs_mul,←abs_mul,show u*v*((p*A+r*B)*(q*A+s*B)) =
    u*(p*A+r*B)*(v*(q*A+s*B)) by ring,hi1,hi2,one_mul,abs_one] at hle
  exact le_antisymm hle (by rw [abs_mul];exact ht.norm hv)

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

theorem Stop.extract {x y H K a b c d : ℝ} (t : Stop x y H K a b c d)
    (ht : Twins x y) (hx : 4 < x) (hy : |y| ≤ 1) (hHK : H ≤ K)
    (hK : 0 < K) (hlarge : 2*H*K < (x-y)^2) :
    ∃ (A B : ℤ) (u v : ℝ), 0 < A ∧ 0 ≤ B ∧ A.gcd B=1 ∧
      0 < u ∧ u ≤ 1 ∧ DP x y u v ∧ |u*v|=1 ∧
      u^2*((A:ℝ)^2+B^2+x*A*B)=H ∧ v^2*((A:ℝ)^2+B^2+y*A*B)=K := by
  obtain ⟨p,q,ha,hb⟩ := t.first
  obtain ⟨r,s,hc,hd⟩ := t.second
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    exact t.pos.ne' (by simp [ha,h.1,h.2])
  obtain ⟨A,B,U,V,hA,hg,hp,hq,hr,hs⟩ :=
    rank_one hne (det_zero ha hb hc hd (t.det hx hy hlarge))
  let u := (U:ℝ)+V*x
  let v := (U:ℝ)+V*y
  have hu : DP x y u v := ⟨U,V,rfl,rfl⟩
  have h1 : a = u*A := by rw [ha,hp,hq];unfold u;push_cast;ring
  have h2 : b = v*A := by rw [hb,hp,hq];unfold v;push_cast;ring
  have h3 : c = u*B := by rw [hc,hr,hs];unfold u;push_cast;ring
  have h4 : d = v*B := by rw [hd,hr,hs];unfold v;push_cast;ring
  have hpos : 0 < u := pos_of_mul_pos_left (h1 ▸ t.pos : 0 < u*A) (by positivity)
  have hn : 0 ≤ (B:ℝ) := nonneg_of_mul_nonneg_right (h3 ▸ t.nn : 0 ≤ u*B) hpos
  have hnu := t.prim.unit (hu.twins ht) h1 h2 h3 h4
  have hR : u^2*((A:ℝ)^2+B^2+x*A*B)=H := by
    rw [←t.realQ,h1,h3]
    ring
  have hC : v^2*((A:ℝ)^2+B^2+y*A*B)=K := by
    rw [←t.conjQ,h2,h4]
    ring
  refine ⟨A,B,u,v,hA,by exact_mod_cast hn,hg,hpos,?_,hu,hnu,hR,hC⟩
  have hab : (A:ℝ)^2+B^2+y*A*B ≤ (A:ℝ)^2+B^2+x*A*B := by
    have hyx : y ≤ x := by linarith only [hx,hy,le_abs_self y]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hyx (by positivity)) hn)
  have hK' : 0 < (A:ℝ)^2+B^2+y*A*B :=
    pos_of_mul_pos_right (show 0 < v^2*((A:ℝ)^2+B^2+y*A*B) by rw [hC];exact hK) (sq_nonneg _)
  have huv : u^2 ≤ v^2 := by
    apply le_of_mul_le_mul_right _ hK'
    exact (mul_le_mul_of_nonneg_left hab (sq_nonneg _)).trans (by rwa [hR,hC])
  have he := congrArg (fun z : ℝ => z^2) hnu
  rw [sq_abs,mul_pow,one_pow] at he
  by_contra! hl
  have hh : 1 < u^2 := by nlinarith only [hl]
  have hgt := mul_lt_mul_of_pos_right hh (show 0<v^2 by linarith only [hh,huv])
  linarith only [hgt,hh,huv,he]

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio
noncomputable section
/-!
# Classification of small quadratic units

On the reduced interval (φ⁻¹, 1], the norm of 1-w is strictly smaller
than 1 in absolute value. Its integrality then forces w = 1.
-/

private lemma small_unit {w z : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hφ : 1 < φ*w)
    (ht : Twins w z) (hn : |w*z| = 1) : w = 1 ∧ z = 1 := by
  rw [abs_mul,abs_of_pos hw] at hn
  have hz : |z| < φ := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [hn,mul_comm]
    exact hφ
  have hsmall : |1-w| * |1-z| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hw')]
    have hz' : |1-z| ≤ 1+φ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one]
      exact add_le_add le_rfl hz.le
    refine (mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hw')).trans_lt ?_
    have h := mul_lt_mul_of_pos_left hφ goldenRatio_pos
    rw [mul_one,← mul_assoc,← sq,goldenRatio_sq] at h
    linarith only [h]
  have he : z = 1 := by
    by_contra h
    have h1 : Twins 1 1 := by simpa using twins_int 1
    exact (not_lt_of_ge ((h1.sub ht).norm (sub_ne_zero.mpr (Ne.symm h)))) hsmall
  rw [he,abs_one,mul_one] at hn
  exact ⟨hn,he⟩

theorem dunit {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (ht : Twins u v)
    (hn : |u*v| = 1) : ∃ s : ℕ, u = φ⁻¹^s ∧ v = ψ⁻¹^s := by
  obtain ⟨s,hs,hs'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hu') one_lt_goldenRatio
  have hφ := goldenRatio_pos
  have htφ : Twins φ ψ := ⟨0,1,by simp,by simp⟩
  have hw : 0 < φ^s*u := by positivity
  have hw' : φ^s*u ≤ 1 := (le_div_iff₀ hu).mp hs
  have hp : 1 < φ*(φ^s*u) := by
    rw [← mul_assoc,← pow_succ']
    exact (div_lt_iff₀ hu).mp hs'
  have he : |φ^s*u * (ψ^s*v)| = 1 := by
    rw [mul_mul_mul_comm,← mul_pow,goldenRatio_mul_goldenConj,abs_mul,
      abs_neg_one_pow,hn,one_mul]
  obtain ⟨h₁,h₂⟩ := small_unit hw hw' hp ((htφ.pow s).mul ht) he
  refine ⟨s,?_,?_⟩
  · have hne := pow_ne_zero s goldenRatio_ne_zero
    apply mul_left_cancel₀ hne
    rw [h₁,inv_pow,mul_inv_cancel₀ hne]
  · have hne := pow_ne_zero s goldenConj_ne_zero
    apply mul_left_cancel₀ hne
    rw [h₂,inv_pow,mul_inv_cancel₀ hne]

/-- If a common divisor of F_r and F_s is larger than F_{floor(r/2)},
then gcd(r,s) cannot be a proper divisor of r. -/
private lemma large_common_divisor {r s m : ℕ} (hr : 0 < r)
    (hm : Nat.fib (r/2) < m) (h₁ : m ∣ Nat.fib r) (h₂ : m ∣ Nat.fib s) :
    r ∣ s := by
  have h : m ∣ Nat.fib (r.gcd s) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h₁ h₂
  have hp := Nat.gcd_pos_of_pos_left s hr
  have hle := Nat.le_of_dvd (Nat.fib_pos.mpr hp) h
  have hg := Nat.gcd_dvd_left r s
  have hl := Nat.le_of_dvd hr hg
  by_cases he : r.gcd s = r
  · simpa only [he] using Nat.gcd_dvd_right r s
  have hl' := Nat.le_of_dvd (show 0 < r-r.gcd s by omega) (Nat.dvd_sub hg (dvd_refl _))
  have hh : r.gcd s ≤ r/2 := by omega
  exact (not_lt_of_ge (hle.trans (Nat.fib_mono hh)) hm).elim

theorem dunit_dvd {s d : ℕ} {u v : ℝ} {a : ℤ}
    (hu : u = φ⁻¹^s) (hv : v = ψ⁻¹^s)
    (h : u-v = 4*√5*(Nat.fib d:ℝ)*a) : 4*Nat.fib d ∣ Nat.fib s := by
  have hf : √5*(Nat.fib s:ℝ) = φ^s-ψ^s := by
    rw [coe_fib_eq]
    field_simp
  rw [hu,hv,inv_goldenRatio,inv_goldenConj] at h
  have he : (4:ℤ)*Nat.fib d ∣ (Nat.fib s:ℤ) := by
    rcases Nat.even_or_odd s with hs|hs
    · rw [hs.neg_pow,hs.neg_pow] at h
      have hh : (Nat.fib s:ℝ) = 4*Nat.fib d*(-(a:ℝ)) := by
        apply mul_left_cancel₀ (show √5 ≠ (0:ℝ) by positivity)
        linear_combination hf - h
      exact ⟨-a,by exact_mod_cast hh⟩
    · rw [hs.neg_pow,hs.neg_pow] at h
      have hh : (Nat.fib s:ℝ) = 4*Nat.fib d*(a:ℝ) := by
        apply mul_left_cancel₀ (show √5 ≠ (0:ℝ) by positivity)
        linear_combination hf + h
      exact ⟨a,by exact_mod_cast hh⟩
  exact Int.natCast_dvd_natCast.mp (by push_cast; exact he)

theorem dunit_indices {s d : ℕ} (hd : 3 ≤ d) (h : 4*Nat.fib d ∣ Nat.fib s) :
    d ∣ s ∧ 2 ∣ s := by
  have hf : Nat.fib (d/2) < Nat.fib d := by
    have ht := Nat.fib_lt_fib_succ (show 2 ≤ d-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
    exact (Nat.fib_mono (show d / 2 ≤ d - 1 by omega)).trans_lt ht
  have h₆ : 6 ∣ s :=
    large_common_divisor (by decide : 0 < 6) (by decide : Nat.fib (6/2) < 4)
      (by decide) ((dvd_mul_right 4 _).trans h)
  exact ⟨large_common_divisor (by omega) hf (dvd_refl _) ((dvd_mul_left _ 4).trans h),
    dvd_trans (by decide : 2 ∣ 6) h₆⟩

end
end FibonacciTriangle.Descent

/-!
# Starting the quadratic descent with positive ordered arguments

Both real identities follow from Binet's formula and the evenness of i.
-/

namespace FibonacciTriangle.Descent

open Real
open scoped goldenRatio

private lemma order_pair {m n : ℤ} (hp : 0 < m*n) (hc : m.gcd n = 1) :
    ∃ M N : ℤ, 0 < N ∧ N ≤ M ∧ M.gcd N = 1 ∧
      m^2+n^2 = M^2+N^2 ∧ m*n = M*N := by
  have hm : 0 < |m| := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
  have hn : 0 < |n| := abs_pos.mpr (right_ne_zero_of_mul hp.ne')
  have hprod : m*n = |m| * |n| := by rw [← abs_mul,abs_of_pos hp]
  have hg : Int.gcd |m| |n| = 1 := by
    have h (x : ℤ) : |x|.natAbs = x.natAbs := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,Int.natAbs_neg]
    rw [Int.gcd_def,h m,h n]
    exact hc
  rcases le_total |n| |m| with h|h
  · exact ⟨|m|,|n|,hn,h,hg,by rw [sq_abs,sq_abs],hprod⟩
  · exact ⟨|n|,|m|,hm,h,by rw [Int.gcd_comm,hg],
      by rw [sq_abs,sq_abs,add_comm],hprod.trans (mul_comm _ _)⟩

theorem dstart {i d g : ℕ} {m n : ℤ}
    (hi : 0 < i) (hei : Even i) (hg : 3 ≤ g) (hcop : m.gcd n = 1)
    (hh : (Nat.fib (i+d):ℤ) = Nat.fib g*(m^2+n^2))
    (hl : (Nat.fib i:ℤ) = 4*Nat.fib g*m*n) :
    ∃ M N : ℤ, 0 < N ∧ N ≤ M ∧ M.gcd N = 1 ∧
      (M:ℝ)^2+N^2-4*φ^d*M*N = φ⁻¹^i*Nat.fib d/Nat.fib g ∧
      (M:ℝ)^2+N^2-4*ψ^d*M*N = φ^i*Nat.fib d/Nat.fib g := by
  have hfg : (0:ℝ) < Nat.fib g := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < g)
  have hfi : (0:ℤ) < Nat.fib i := by exact_mod_cast Nat.fib_pos.mpr hi
  rw [hl,mul_assoc (4*(Nat.fib g:ℤ))] at hfi
  obtain ⟨M,N,hN,hM,hc,hs,hp⟩ := order_pair (pos_of_mul_pos_right hfi (by positivity)) hcop
  refine ⟨M,N,hN,hM,hc,?_⟩
  rw [hs] at hh
  rw [mul_assoc (4*(Nat.fib g:ℤ)),hp] at hl
  have hh' : (Nat.fib (i+d):ℝ) = Nat.fib g*((M:ℝ)^2+N^2) := by exact_mod_cast hh
  have hl' : (Nat.fib i:ℝ) = 4*Nat.fib g*((M:ℝ)*N) := by exact_mod_cast hl
  have form (x y : ℝ) (h : (Nat.fib (i+d):ℝ) - x * Nat.fib i = y*Nat.fib d) :
      (M:ℝ)^2+N^2-4*x*M*N = y*Nat.fib d/Nat.fib g := by
    apply (eq_div_iff hfg.ne').mpr
    rw [hh',hl'] at h
    linear_combination h
  constructor
  · apply form
    rw [Real.coe_fib_eq,Real.coe_fib_eq,Real.coe_fib_eq,
      inv_goldenRatio,hei.neg_pow,pow_add,pow_add]
    ring
  · apply form
    rw [Real.coe_fib_eq,Real.coe_fib_eq,Real.coe_fib_eq,pow_add,pow_add]
    ring

end FibonacciTriangle.Descent

/-!
# Shifting the even Fibonacci index after extracting a quadratic unit

The two observed quadratic forms bound the shifted exponent h = 2s-i.
Their difference recovers F_h, and the complementary minor recovers F_{d-h}.
-/

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

private lemma shift_binet (r : ℕ) :
    √5*(Nat.fib r:ℝ) = φ^r-ψ^r := by
  rw [coe_fib_eq]
  field_simp

private lemma shift_minor {h : ℕ} (hh : Even h) (t : ℕ) :
    φ^h*(Nat.fib (h+t):ℝ) - φ^(h+t)*Nat.fib h = Nat.fib t := by
  rw [Real.coe_fib_eq,Real.coe_fib_eq,Real.coe_fib_eq,pow_add,pow_add]
  calc
    _ = (φ^h*ψ^h)*((φ^t-ψ^t)/√5) := by ring
    _ = _ := by rw [← mul_pow,goldenRatio_mul_goldenConj,hh.neg_one_pow,one_mul]

private lemma shift_conj {d : ℕ} (hd : 3 ≤ d) :
    -(1:ℝ) ≤ 4*ψ^d := by
  have hφ := goldenRatio_pos
  have h₁ : 3/2 ≤ φ := by
    unfold goldenRatio
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg (5:ℝ)]
  have h₃ : 4 ≤ φ^3 := by
    rw [pow_succ,goldenRatio_sq]
    nlinarith only [h₁,goldenRatio_sq]
  have hh := h₃.trans (pow_le_pow_right₀ one_lt_goldenRatio.le hd)
  have hv : |ψ^d| ≤ 1/4 := by
    rw [abs_pow,abs_of_neg goldenConj_neg,← inv_goldenRatio,inv_pow,
        inv_le_iff_one_le_mul₀ (pow_pos hφ d)]
    linarith
  linarith only [(abs_le.mp hv).1]

private lemma shift_index {i s d : ℕ} {X Y D G : ℝ}
    (hD : 0 < D) (hD' : D < φ^d) (hG : 2 ≤ G)
    (hxy : Y ≤ X) (hy : 1/2 ≤ Y)
    (he : X*G*φ^i = φ^(2*s)*D)
    (he' : Y*G*φ^(2*s) = φ^i*D) :
    ∃ h : ℕ, i+h = 2*s ∧ h < d ∧ X*G = φ^h*D ∧ Y*G*φ^h = D := by
  have hφ := goldenRatio_pos
  have hle : i ≤ 2*s := by
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_goldenRatio hn) hD
    have hsmall : X*G < D := by
      apply lt_of_mul_lt_mul_right _ (pow_pos hφ i).le
      rw [he,mul_comm D]
      exact hlt
    have hlarge : D < Y*G := by
      apply lt_of_mul_lt_mul_right _ (pow_pos hφ (2*s)).le
      rw [he',mul_comm D]
      exact hlt
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ G)))
      (hsmall.trans hlarge)
  let h := 2*s-i
  have hh : i+h=2*s := Nat.add_sub_of_le hle
  rw [← hh,pow_add] at he he'
  have hX : X*G = φ^h*D := by
    apply mul_right_cancel₀ (pow_ne_zero i hφ.ne')
    rw [he]
    ring
  have hY : Y*G*φ^h = D := by
    apply mul_left_cancel₀ (pow_ne_zero i hφ.ne')
    rw [← he']
    ring
  have hm : 1 ≤ Y*G := by
    linarith only [mul_le_mul hy hG (by norm_num) (by linarith)]
  have hp : φ^h < φ^d := by
    refine lt_of_le_of_lt ?_ hD'
    rw [← hY]
    exact le_mul_of_one_le_left (by positivity) hm
  exact ⟨h,hh,lt_of_not_ge (fun hn =>
    (not_lt_of_ge (pow_le_pow_right₀ one_lt_goldenRatio.le hn)) hp),hX,hY⟩

theorem dshift {i d g s : ℕ} {a b : ℤ}
    (hd : 3 ≤ d) (hg : 3 ≤ g) (hi : 0 < i) (hei : Even i)
    (ha : 0 < a) (hb : 0 ≤ b)
    (he : (φ⁻¹^s)^2*((a:ℝ)^2+b^2+4*φ^d*a*b) = φ⁻¹^i*Nat.fib d/Nat.fib g)
    (he' : (ψ⁻¹^s)^2*((a:ℝ)^2+b^2+4*ψ^d*a*b) = φ^i*Nat.fib d/Nat.fib g) :
    ∃ h : ℕ, i+h=2*s ∧ h<d ∧ (Nat.fib h:ℤ)=4*Nat.fib g*a*b ∧
      (Nat.fib (d-h):ℤ)=Nat.fib g*(a^2+b^2) := by
  have hφ := goldenRatio_pos
  have hφi := one_lt_pow₀ one_lt_goldenRatio hi.ne'
  have hD : (0:ℝ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < d)
  have hD' : (Nat.fib d:ℝ) < φ^d := by
    have ht : (Nat.fib d:ℝ) ≤ Nat.fib (d+1) := by exact_mod_cast Nat.fib_le_fib_succ
    rw [← Real.fib_succ_sub_goldenConj_mul_fib]
    linarith only [ht,mul_neg_of_neg_of_pos goldenConj_neg hD]
  have hG : (2:ℝ) ≤ Nat.fib g := by
    have ht := Nat.fib_mono hg
    rw [show Nat.fib 3 = 2 by decide] at ht
    exact_mod_cast ht
  have hG0 : (0:ℝ) < Nat.fib g := by linarith
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hab : 0 ≤ (a:ℝ)*b := mul_nonneg (by linarith) (by exact_mod_cast hb)
  let X := (a:ℝ)^2+b^2+4*φ^d*a*b
  let Y := (a:ℝ)^2+b^2+4*ψ^d*a*b
  have hxy : Y ≤ X := by
    have hp : 0 < φ^d-ψ^d := by rw [← shift_binet]; positivity
    unfold X Y
    linarith only [mul_nonneg hp.le hab]
  have hy : 1/2 ≤ Y := by
    unfold Y
    linarith only [mul_le_mul_of_nonneg_right (shift_conj hd) hab,
      sq_nonneg ((a:ℝ)-b),sq_nonneg (b:ℝ),one_le_pow₀ ha1 (n := 2)]
  have hx : X*Nat.fib g*φ^i = φ^(2*s)*Nat.fib d := by
    change (φ⁻¹^s)^2*X = _ at he
    rw [← pow_mul,mul_comm s 2,inv_pow,inv_pow] at he
    have hi0 : 0 < φ^i := zero_lt_one.trans hφi
    field_simp at he
    linarith only [he]
  have hx' : Y*Nat.fib g*φ^(2*s) = φ^i*Nat.fib d := by
    change (ψ⁻¹^s)^2*Y = _ at he'
    rw [← pow_mul,mul_comm s 2,inv_goldenConj,(even_two_mul s).neg_pow] at he'
    have ht := (eq_div_iff hG0.ne').mp he'
    linarith only [ht]
  obtain ⟨h,hih,hlt,hX,hY⟩ := shift_index hD hD' hG hxy hy hx hx'
  have hh : Even h := by
    rw [even_iff_two_dvd] at hei ⊢
    omega
  have hY' : Y*Nat.fib g = ψ^h*Nat.fib d := by
    apply mul_right_cancel₀ (pow_ne_zero h hφ.ne')
    rw [hY,mul_right_comm,← mul_pow,goldenConj_mul_goldenRatio,hh.neg_one_pow,one_mul]
  have hf : (Nat.fib h:ℝ) = 4*Nat.fib g*a*b := by
    apply mul_left_cancel₀ (show √5 ≠ (0:ℝ) by positivity)
    apply mul_right_cancel₀ hD.ne'
    unfold X at hX
    unfold Y at hY'
    linear_combination
      (Nat.fib d:ℝ)*shift_binet h - (4*(Nat.fib g:ℝ)*a*b)*shift_binet d - hX + hY'
  have hcomp : (Nat.fib (d-h):ℝ) = Nat.fib g*((a:ℝ)^2+b^2) := by
    have ht := shift_minor hh (d-h)
    rw [Nat.add_sub_of_le hlt.le,hf] at ht
    unfold X at hX
    linarith only [ht,hX]
  exact ⟨h,hih,hlt,by exact_mod_cast hf,by exact_mod_cast hcomp⟩

end FibonacciTriangle.Descent

/-!
# The shifted indices in the Fibonacci descent

The gcd controls the spacing between h and d-h. The two Fibonacci
identities bound their values in the opposite direction.
-/

namespace FibonacciTriangle.Descent

theorem dindex {i d g s h : ℕ} {a b : ℤ}
    (hg : 3 ≤ g) (hgcd : i.gcd d = g) (hi : Even i) (hs : d ∣ s)
    (he : i+h = 2*s) (_hh : 0 < h) (hhd : h < d)
    (hl : (Nat.fib h:ℤ) = 4*Nat.fib g*a*b)
    (hu : (Nat.fib (d-h):ℤ) = Nat.fib g*(a^2+b^2)) :
    2*h < d ∧ Even h ∧ h.gcd (d-2*h) = g := by
  have hgd : g ∣ d := hgcd ▸ Nat.gcd_dvd_right i d
  have h2 : Even h := by
    apply even_iff_two_dvd.mpr
    have ht : 2 ∣ i+h := he ▸ dvd_mul_right 2 s
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub ht (even_iff_two_dvd.mp hi)
  have hgh : g ∣ h := by
    have ht : g ∣ i+h := by rw [he];exact (hgd.trans hs).trans (dvd_mul_left s 2)
    have hi' : g ∣ i := hgcd ▸ Nat.gcd_dvd_left i d
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub ht hi'
  have hgc : h.gcd d = g := by
    apply Nat.dvd_antisymm _ (Nat.dvd_gcd hgh hgd)
    rw [← hgcd]
    have ht : h.gcd d ∣ i+h := by
      rw [he]
      exact (Nat.gcd_dvd_right h d).trans (hs.trans (dvd_mul_left s 2))
    have hgi : h.gcd d ∣ i := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub ht (Nat.gcd_dvd_left h d)
    exact Nat.dvd_gcd hgi (Nat.gcd_dvd_right h d)
  have hneq : h ≠ d-h := by
    intro heq
    have hdv : h ∣ d := ⟨2,by omega⟩
    have hge := Nat.gcd_eq_left hdv
    have hehg : h = g := hge.symm.trans hgc
    rw [hehg] at hl
    have hg' : 0 < (Nat.fib g : ℤ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0<g)
    have hab : (1:ℤ)=4*(a*b) := by
      apply mul_left_cancel₀ hg'.ne'
      linear_combination hl
    omega
  have hf : Nat.fib h ≤ 2*Nat.fib (d-h) := by
    have haux : (Nat.fib h:ℤ) ≤ 2*Nat.fib (d-h) := by
      rw [hl,hu]
      linarith only [mul_nonneg (Int.natCast_nonneg (Nat.fib g)) (sq_nonneg (a-b))]
    exact_mod_cast haux
  have hsmall : 2*h < d := by
    by_contra! hbad
    have hsub := Nat.dvd_sub hgd hgh
    have hgap := Nat.le_of_dvd (show 0 < h-(d-h) by omega) (Nat.dvd_sub hgh hsub)
    have hmin := Nat.le_of_dvd (Nat.sub_pos_of_lt hhd) hsub
    have hmono := Nat.fib_mono (show d-h+2 ≤ h by omega)
    rw [Nat.fib_add_two] at hmono
    have hstrict := Nat.fib_lt_fib_succ (show 2 ≤ d-h by omega)
    omega
  refine ⟨hsmall,h2,?_⟩
  calc
    _ = h.gcd ((d-2*h)+2*h) := (Nat.gcd_add_mul_right_right h (d-2*h) 2).symm
    _ = g := by rw [Nat.sub_add_cancel hsmall.le,hgc]

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

theorem dparams {i d g : ℕ} (hd : 3 ≤ d) (hg : 3 ≤ g) :
    let x := 4*φ^d
    let y := 4*ψ^d
    let H := φ⁻¹^i * Nat.fib d / Nat.fib g
    let K := φ^i * Nat.fib d / Nat.fib g
    4 < x ∧ |y| ≤ 1 ∧ 0 < H ∧ 0 < K ∧ H ≤ K ∧
    2*H*K < (x-y)^2 ∧ x-y=4*√5*Nat.fib d := by
  intro x y H K
  have hf : 0 < (Nat.fib d:ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < d)
  have hgf : 0 < (Nat.fib g:ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < g)
  have hg1 : 1 ≤ (Nat.fib g:ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < g)
  have hφ := goldenRatio_pos
  have h₁ : 3/2 ≤ φ := by
    unfold goldenRatio
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg (5:ℝ)]
  have h₃ : 4 ≤ φ^3 := by
    rw [pow_succ,goldenRatio_sq]
    nlinarith only [h₁,goldenRatio_sq]
  have hh := h₃.trans (pow_le_pow_right₀ one_lt_goldenRatio.le hd)
  have hdif : x-y=4*√5*Nat.fib d := by
    unfold x y
    rw [Real.coe_fib_eq]
    field_simp
  refine ⟨by unfold x; linarith only [hh], ?_,by unfold H;positivity,
    by unfold K;positivity,?_,?_,hdif⟩
  · unfold y
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_pow,abs_of_neg goldenConj_neg,
      ← inv_goldenRatio, inv_pow, ←div_eq_mul_inv,div_le_iff₀ (pow_pos hφ d)]
    linarith only [hh]
  · have hp : φ⁻¹ ≤ φ := (inv_lt_one_of_one_lt₀ one_lt_goldenRatio).le.trans one_lt_goldenRatio.le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp i) hf.le) hgf.le
  have hm : 2*H*K=2*((Nat.fib d:ℝ)/Nat.fib g)^2 := by
    unfold H K
    rw [inv_pow]
    field_simp
  have hdf : (Nat.fib d:ℝ)/Nat.fib g ≤ Nat.fib d := div_le_self hf.le hg1
  have hle := pow_le_pow_left₀ (by positivity) hdf 2
  rw [hm,hdif,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [hle, pow_pos hf 2]

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

theorem shift_pair {i d g : ℕ} {m n : ℤ} (hi : 0 < i) (hei : Even i)
    (hg : 3 ≤ g) (hd : 3 ≤ d) (hcop : m.gcd n=1)
    (hh : (Nat.fib (i+d):ℤ)=Nat.fib g*(m^2+n^2))
    (hl : (Nat.fib i:ℤ)=4*Nat.fib g*m*n) :
    ∃ (s h : ℕ) (a b : ℤ), d ∣ s ∧ 2 ∣ s ∧ i+h=2*s ∧ h<d ∧
      a.gcd b=1 ∧ (Nat.fib h:ℤ)=4*Nat.fib g*a*b ∧
      (Nat.fib (d-h):ℤ)=Nat.fib g*(a^2+b^2) := by
  obtain ⟨M,N,hN,hM,hco,hR,hC⟩ := dstart hi hei hg hcop hh hl
  obtain ⟨hx,hy,hH,hK,hHK,hlarge,hdif⟩ := dparams (i:=i) hd hg
  have h4 : Twins 4 4 := by simpa using twins_int 4
  have hφ : Twins φ ψ := ⟨0,1,by simp,by simp⟩
  have ht := h4.mul (hφ.pow d)
  obtain ⟨a,b,c,e,t⟩ := walk ht hx hy hH hK
    ⟨dp_int _ _ M,dp_int _ _ N,prim_int hco,hR,hC,by exact_mod_cast hN,by exact_mod_cast hM⟩
  obtain ⟨A,B,u,v,hA,hB,hc,hp,h1,huv,hn,hRe,hCo⟩ := t.extract ht hx hy hHK hK hlarge
  obtain ⟨s,hu,hv⟩ := dunit hp h1 (huv.twins ht) hn
  obtain ⟨U,V,hU,hV⟩ := huv
  have hsub : u-v=4*√5*Nat.fib d*V := by
    rw [hU,hV,←hdif]
    ring
  obtain ⟨hs,hs'⟩ := dunit_indices hd (dunit_dvd hu hv hsub)
  rw [hu] at hRe
  rw [hv] at hCo
  obtain ⟨h,he,hlt,hl',hh'⟩ := dshift hd hg hi hei hA hB hRe hCo
  exact ⟨s,h,A,B,hs,hs',he,hlt,hc,hl',hh'⟩

theorem descent
    (terminal : ∀ {i d : ℕ}, 0 < i → 4 ∣ i → 2*d ∣ i → ∀ m n : ℤ,
      (Nat.fib (i+d):ℤ) = Nat.fib d*(m^2+n^2) →
      (Nat.fib i:ℤ) = 4*Nat.fib d*m*n → False)
    {i d g : ℕ} {m n : ℤ} (hi : 0 < i) (hd : 0 < d) (hei : Even i)
    (hg : 3 ≤ g) (hgc : i.gcd d=g) (hc : m.gcd n=1)
    (hh : (Nat.fib (i+d):ℤ)=Nat.fib g*(m^2+n^2))
    (hl : (Nat.fib i:ℤ)=4*Nat.fib g*m*n) : False := by
  induction d using Nat.strong_induction_on generalizing i m n with
  | h d ih =>
    have hgd : g ∣ d := hgc ▸ Nat.gcd_dvd_right i d
    have hd' := hg.trans (Nat.le_of_dvd hd hgd)
    obtain ⟨s,h,a,b,hs,hs',he,hlt,hc',hl',hh'⟩ := shift_pair hi hei hg hd' hc hh hl
    by_cases h0 : h=0
    · rw [h0,add_zero] at he
      have hdi : d ∣ i := by rw [he];exact hs.trans (dvd_mul_left s 2)
      have hdg := (Nat.gcd_eq_right hdi).symm.trans hgc
      rw [←hdg] at hh hl
      exact terminal hi (by omega) (by rw [he];exact Nat.mul_dvd_mul_left 2 hs) m n hh hl
    have hh0 := Nat.pos_of_ne_zero h0
    obtain ⟨hsmall,hev,hgc'⟩ := dindex hg hgc hei hs he hh0 hlt hl' hh'
    have hsum : d-h=h+(d-2*h) := by omega
    rw [hsum] at hh'
    exact ih (d-2*h) (by omega) hh0 (by omega) hev hgc' hc' hh' hl'

end FibonacciTriangle.Descent

namespace FibonacciTriangle
open Nat

theorem H2 : ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
    3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
    m.gcd n = 1 → m % 2 ≠ n % 2 →
    (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
    (Nat.fib i : ℤ) ≠ 4 * Nat.fib (i.gcd j) * m * n := by
  intro i j m n hij hn _ ho hc hp hh hl
  have hi : 6 < i := by omega
  have hf : (4:ℤ) ∣ fib i := by
    rw [hl]
    exact ⟨(fib (i.gcd j):ℤ)*m*n,by ring⟩
  have h6 : 6 ∣ i :=
    Descent.large_common_divisor (by decide : 0 < 6) (by decide : fib (6/2) < 4)
      (by decide) (Int.natCast_dvd_natCast.mp hf)
  have hj : j=i+(j-i) := by omega
  have hgc : i.gcd (j-i)=i.gcd j := by
    conv => rhs; rw [hj,add_comm i,Nat.gcd_add_self_right]
  have hh' : (fib (i+(j-i)):ℤ) = fib (i.gcd j) * (m^2+n^2) := by rwa [←hj]
  have hg : 3 ≤ i.gcd j := by
    by_contra! bad
    have hm := Lucas.mod_eight h6 hgc.symm hp hh' hl
    have hpos := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have h1 : fib (i.gcd j)=1 := by interval_cases i.gcd j <;> decide
    rw [h1,Int.natCast_one,one_mul] at hh
    rw [h1,Int.natCast_one,mul_one] at hl
    rw [h1] at hm
    exact Lucas.exclude_unit hi hij h6 (ho 0) hm hh hl
  exact Descent.descent Lucas.divisible (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) hg hgc hc hh' hl

end FibonacciTriangle

theorem oeis_a236539_R1_H2_R3_H2 : OMA.R_oeis_a236539_R1_H2_R3.H2 :=
  FibonacciTriangle.H2

theorem OMA.solution : type_of% @OMA.S_oeis_a236539.main :=
  OMA.R_oeis_a236539_R1.main oeis_a236539_R1_H1
    (OMA.R_oeis_a236539_R1_H2_R3.main oeis_a236539_R1_H2_R3_H1
      oeis_a236539_R1_H2_R3_H2)
