import OMAStatements.S_oeis_a175403
import Mathlib

/-!
# A175403 via the exact four-iterate bound on zero-free powers

Source: https://oeis.org/A175403
Credit: @retiredrats
Statement by @max-otc. The fold identity is from the approach of
@perturbedmuffin. The fold and power lemmas are reused from R2.

R1 asks for a zero in all sufficiently large powers. R2 allows an
unspecified eventual bound on consecutive products. Here the aim is
the sharper four-iterate bound. H1 covers all small exponents including
non-smooth ones, even when an intermediate power cannot be expanded.
H2 handles base-specific infinite families, including odd multiples of
5^16 for bases 2 and 8. H3 is open and only concerns realizable exponents
and five bases. Even an exceptional zero-free power need only terminate
within three more steps. The converse theorem shows H3 is necessary
for the four-iterate bound, not just a sufficient conjecture.
-/

namespace OMA.R_oeis_a175403_R3
open OMA.S_oeis_a175403

def H1 : Prop :=
  ∀ b e : ℕ, b ≤ 9 → e ≤ 86 → step^[3] (b^e) < 10

def H2 : Prop :=
  ∀ b e : ℕ, 2 ≤ b → 86 < e → (((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) → step (b^e) = 1

def H3 : Prop :=
  ∀ (b : ℕ) (L : List ℕ), (b=2 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=7) →
    (∀ d ∈ L, d ≤ 9) →
    let e := L.prod
    86 < e → ¬ (((b = 2 ∨ b = 8) ∧ (1250 ∣ e ∨ 5^16 ∣ e)) ∨
    (b = 3 ∧ 20 ∣ e) ∨ ((b = 4 ∨ b = 6) ∧ 625 ∣ e) ∨
    ((b = 5 ∨ b = 7) ∧ 4 ∣ e) ∨ (b = 9 ∧ 10 ∣ e)) →
    (∀ j : ℕ, 10^(j+1) ≤ b^e → (b^e / 10^j)%10 ≠ 0) →
    step^[3] (b^e) < 10

lemma fold (L : List ℕ) (d : ℕ) :
    L.foldl (fun x y => x^y) d = d^L.prod := by
  induction L generalizing d with
  | nil => simp
  | cons a as ih => simp [List.foldl,ih,pow_mul]

lemma power (n : ℕ) :
    ∃ b : ℕ, b ≤ 9 ∧ step n = b^((Nat.digits 10 n).reverse.tail.prod) := by
  unfold step
  cases h : (Nat.digits 10 n).reverse with
  | nil => exact ⟨0,by decide,by simp [foldPow]⟩
  | cons b L =>
    have hb : b ∈ Nat.digits 10 n := List.mem_reverse.mp (by rw [h];simp)
    exact ⟨b,Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hb),fold L b⟩

theorem zero_digit (n j : ℕ) (large : 10^(j+1) ≤ n)
    (zero : (n / 10^j) % 10 = 0) :
    (Nat.digits 10 n).reverse.tail.prod = 0 := by
  induction j generalizing n with
  | zero =>
    change 10 ≤ n at large
    rw [Nat.pow_zero,Nat.div_one] at zero
    have hn : (Nat.digits 10 (n/10)).reverse ≠ [] := by
      simp only [ne_eq,List.reverse_eq_nil_iff,Nat.digits_eq_nil_iff_eq_zero]
      omega
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0),
      List.reverse_cons,List.tail_append_of_ne_nil hn,List.prod_append,List.prod_singleton,zero,mul_zero]
  | succ j ih =>
    have h : 10^(j+1) ≤ n/10 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
      rwa [Nat.pow_succ _ (j+1)] at large
    have hn : (Nat.digits 10 (n/10)).reverse ≠ [] := by
      simp only [ne_eq,List.reverse_eq_nil_iff,Nat.digits_eq_nil_iff_eq_zero]
      have : 0 < (10:ℕ)^(j+1) := by positivity
      omega
    have np : 0 < (10:ℕ)^(j+1+1) := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : n ≠ 0),
      List.reverse_cons,List.tail_append_of_ne_nil hn,List.prod_append,ih _ h,zero_mul]
    rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ']


theorem canonical (b : ℕ) (L : List ℕ) (lo : 2 ≤ b) (hi : b ≤ 9)
    (hL : ∀ d ∈ L, d ≤ 9) :
    ∃ (c : ℕ) (K : List ℕ), (c=2 ∨ c=3 ∨ c=5 ∨ c=6 ∨ c=7) ∧
      (∀ d ∈ K, d ≤ 9) ∧ b^L.prod = c^K.prod := by
  by_cases h : b=4
  · refine ⟨2,2::L,by omega,?_,?_⟩
    · simpa using (show 2 ≤ 9 ∧ ∀ d ∈ L, d ≤ 9 from ⟨by decide,hL⟩)
    · rw [h,List.prod_cons,pow_mul (2:ℕ) 2]; rfl
  by_cases r : b=8
  · refine ⟨2,3::L,by omega,?_,?_⟩
    · simpa using (show 3 ≤ 9 ∧ ∀ d ∈ L, d ≤ 9 from ⟨by decide,hL⟩)
    · rw [r,List.prod_cons,pow_mul (2:ℕ) 3]; rfl
  by_cases s : b=9
  · refine ⟨3,2::L,by omega,?_,?_⟩
    · simpa using (show 2 ≤ 9 ∧ ∀ d ∈ L, d ≤ 9 from ⟨by decide,hL⟩)
    · rw [s,List.prod_cons,pow_mul (3:ℕ) 2]; rfl
  exact ⟨b,L,by omega,hL,rfl⟩

theorem one (n : ℕ) (h : step n = 1) : step^[3] n < 10 := by
  change step (step (step n)) < 10
  rw [h]
  decide +kernel

theorem digit_finishes (n j : ℕ) (large : 10^(j+1) ≤ n)
    (zero : (n / 10^j) % 10 = 0) : step n = 1 := by
  obtain ⟨_,_,h⟩ := power n
  rw [h,zero_digit n j large zero,pow_zero]

theorem four (h1 : H1) (h2 : H2) (h3 : H3) (m : ℕ) : step^[4] m < 10 := by
  obtain ⟨b,hb,eq⟩ := power m
  rw [show 4 = 3+1 by rfl,Function.iterate_succ_apply,eq]
  let L := (Nat.digits 10 m).reverse.tail
  change step^[3] (b^L.prod) < 10
  by_cases small : b ≤ 1
  · have h := Nat.pow_le_pow_left small L.prod
    rw [one_pow] at h
    rcases (show b^L.prod = 0 ∨ b^L.prod = 1 by omega) with r|r <;> rw [r] <;> decide +kernel
  have hL : ∀ d ∈ L, d ≤ 9 := by
    intro d hd
    have hd' : d ∈ Nat.digits 10 m := List.mem_reverse.mp (List.mem_of_mem_tail hd)
    exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd')
  obtain ⟨c,K,base,hK,powEq⟩ := canonical b L (by omega) hb hL
  rw [powEq]
  by_cases short : K.prod ≤ 86
  · exact h1 _ _ (by omega) short
  have high := Nat.lt_of_not_le short
  by_cases known : (((c = 2 ∨ c = 8) ∧ (1250 ∣ K.prod ∨ 5^16 ∣ K.prod)) ∨
    (c = 3 ∧ 20 ∣ K.prod) ∨ ((c = 4 ∨ c = 6) ∧ 625 ∣ K.prod) ∨
    ((c = 5 ∨ c = 7) ∧ 4 ∣ K.prod) ∨ (c = 9 ∧ 10 ∣ K.prod))
  · exact one _ (h2 _ _ (by omega) high known)
  by_cases hole : ∃ j : ℕ, 10^(j+1) ≤ c^K.prod ∧ (c^K.prod/10^j)%10 = 0
  · obtain ⟨j,hj,hz⟩ := hole
    exact one _ (digit_finishes _ j hj hz)
  exact h3 c K base hK high known (fun j hj hz => hole ⟨j,hj,hz⟩)

theorem converse (all : ∀ m : ℕ, step^[4] m < 10) : H3 := by
  intro b L base hL e _ _ _
  have hd := Nat.digits_ofDigits 10 (by decide) (b::L).reverse (by
    intro x hx
    rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl|h
    · omega
    · exact Nat.lt_succ_of_le (hL _ h)) (by
    intro h
    rw [List.getLast_reverse]
    change b ≠ 0
    omega)
  have state : step (Nat.ofDigits 10 (b::L).reverse) = b^e := by
    unfold step
    rw [hd,List.reverse_reverse,foldPow]
    exact fold L b
  have hn := all (Nat.ofDigits 10 (b::L).reverse)
  rwa [show 4 = 3+1 by rfl,Function.iterate_succ_apply,state] at hn

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a175403.main := by
  intro h1 h2 h3
  apply (Set.finite_Iic (4:ℕ)).subset
  rintro n ⟨m,hn⟩
  change n ≤ 4
  exact le_of_not_gt fun h => Nat.not_le_of_lt (four h1 h2 h3 m) (hn.2 4 h)

end OMA.R_oeis_a175403_R3
