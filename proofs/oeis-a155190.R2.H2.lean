import OMAReductions.R_oeis_a155190_R2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
# Two prime representations for each remaining nontriangle below 2^21

Credit: @retiredrats
Source: https://oeis.org/A155190

A sieve of all primes below 2^20 uses a geometric progression to
mark multiples of d from 2d onwards. It suffices to include the
divisors up to 7 and all later d coprime to 210.

In the second pass, each new triangular shift is intersected with
the union of earlier shifts before that union is updated. The two
triangle indices thereby obtained are strictly ordered. The second
mask also marks all the triangular numbers themselves.
-/
namespace A155
def ones (n : ℕ) := (1 <<< n)-1
def multiples (d t : ℕ) := ones (d*t) / ones d
def block (d N : ℕ) := multiples d (N/d+1) <<< (2*d)
def sieve (N : ℕ) : ℕ → ℕ :=
  Nat.rec 3 (fun i tail =>
    let d:=i+2
    if decide (d ≤ 7 ∨ d.Coprime 210) then tail ||| block d N else tail)
def combine (P : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0,0) (fun i tail =>
    let t:=i*(i+1)/2
    let new := P <<< t
    (tail.1 ||| new, tail.2 ||| ((tail.1 &&& new) ||| (1 <<< t))))


def allBits : ℕ := ones 1048576
def primes : ℕ := allBits ^^^ (sieve 1048575 1022 &&& allBits)

theorem step_ones (d t : ℕ) :
    ones (d*(t+1)) = ones d + 2^d*ones (d*t) := by
  unfold ones
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm (2^(d*t)),Nat.mul_sub,Nat.mul_one]
  have u : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have v := Nat.mul_le_mul_left (2^d) (Nat.one_le_pow (d*t) 2 (by decide))
  omega

theorem geom_dvd (d t : ℕ) : ones d ∣ ones (d*t) := by
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    rw [step_ones]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

theorem geom (d t : ℕ) (hd : 0 < d) :
    multiples d (t+1) = 1+2^d*multiples d t := by
  unfold multiples
  have pd : 0 < ones d := by
    unfold ones
    rw [Nat.shiftLeft_eq,one_mul]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide))
  apply Nat.div_eq_of_eq_mul_right pd
  rw [step_ones,mul_add,mul_one,mul_left_comm, Nat.mul_div_cancel' (geom_dvd d t)]

theorem geom_bits (d t : ℕ) (hd : 0 < d) :
    ∀ i < t, (multiples d t).testBit (d*i) = true := by
  induction t with
  | zero => intro i hi;omega
  | succ t ih =>
    intro i hi
    rw [geom d t hd]
    have gt : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
    cases i with
    | zero =>
      rw [mul_zero,Nat.testBit_zero, decide_eq_true_iff]
      have dv : 2 ∣ 2^d*multiples d t :=
        dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) hd.ne') _
      omega
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (d*i), ← Nat.testBit_shiftRight,
        Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt gt,zero_add]
      exact ih i (by omega)

theorem block_hits (d N n : ℕ) (hp : d.Prime) (dvd : d ∣ n)
    (low : 2 ≤ n/d) (up : n ≤ N) : (block d N).testBit n = true := by
  have e : n = d*(n/d) := (Nat.mul_div_cancel' dvd).symm
  have small : 2*d ≤ n := by
    have u := Nat.mul_le_mul_left d low
    rw [mul_comm d 2, ← e] at u
    exact u
  have within : n/d ≤ N/d := Nat.div_le_div_right up
  unfold block
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff]
  refine ⟨small,?_⟩
  rw [show n-2*d=d*(n/d-2) by rw [Nat.mul_sub,←e, mul_comm d 2]]
  exact geom_bits _ _ hp.pos _ (by omega)

theorem on_wheel {d : ℕ} (p : d.Prime) : d ≤ 7 ∨ d.Coprime 210 := by
  by_cases l : d ≤ 7
  · exact Or.inl l
  apply Or.inr
  rw [p.coprime_iff_not_dvd,show 210=2*3*5*7 by decide,p.dvd_mul,p.dvd_mul,p.dvd_mul]
  rintro (((h|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem included (N k n : ℕ) (d : ℕ) (pr : d.Prime) (small : d ≤ k+1)
    (b : (block d N).testBit n = true) : (sieve N k).testBit n = true := by
  induction k with
  | zero => have := pr.two_le;omega
  | succ k ih =>
    change (if decide (k+2 ≤ 7 ∨ (k+2).Coprime 210) then
      sieve N k ||| block (k+2) N else sieve N k).testBit n = true
    by_cases e : d=k+2
    · subst d
      rw [if_pos (decide_eq_true (on_wheel pr)),Nat.testBit_lor,Bool.or_eq_true]
      exact Or.inr b
    · specialize ih (by omega)
      split
      · rw [Nat.testBit_lor,Bool.or_eq_true]
        exact Or.inl ih
      · exact ih

theorem first_two (N k n : ℕ) (h : n < 2) : (sieve N k).testBit n = true := by
  induction k with
  | zero =>
    change (3:ℕ).testBit n = true
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> decide
  | succ k ih =>
    change (if decide (k+2 ≤ 7 ∨ (k+2).Coprime 210) then
      sieve N k ||| block (k+2) N else sieve N k).testBit n = true
    split
    · rw [Nat.testBit_lor,Bool.or_eq_true];exact Or.inl ih
    · exact ih

theorem ones_bit (k n : ℕ) : (ones k).testBit n = true ↔ n < k := by
  unfold ones
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]

theorem prime_bit (n : ℕ) (bit : primes.testBit n = true) :
    n.Prime ∧ n < 1048576 := by
  unfold primes at bit
  rw [Nat.testBit_xor,Nat.testBit_land] at bit
  have mask : allBits.testBit n = true := by
    cases e : allBits.testBit n <;> simp [e] at bit ⊢
  have no : (sieve 1048575 1022).testBit n ≠ true := fun e => by
    rw [mask,e] at bit
    contradiction
  have up := (ones_bit 1048576 n).mp mask
  refine ⟨?_,up⟩
  have lo : 2 ≤ n := by
    by_contra! lt
    exact no (first_two _ _ _ lt)
  by_contra neg
  have pos : 0 < n := by omega
  have p := Nat.minFac_prime (show n ≠ 1 by omega)
  have b := Nat.minFac_sq_le_self pos neg
  have s : n.minFac ≤ 1022+1 := by nlinarith
  exact no (included _ _ _ _ p s (block_hits _ _ _ p (Nat.minFac_dvd n)
    (p.two_le.trans (Nat.minFac_le_div pos neg)) (by omega)))

def tri (i : ℕ) := i*(i+1)/2

theorem unit_bit (k n : ℕ) : ((1:ℕ) <<< k).testBit n = true ↔ k=n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_iff]

theorem seen (i n : ℕ) (h : (combine primes i).1.testBit n = true) :
    ∃ j < i, tri j ≤ n ∧ (n-tri j).Prime ∧ n-tri j < 1048576 := by
  induction i with
  | zero =>
    change (0:ℕ).testBit n = true at h
    simp at h
  | succ i ih =>
    change ((combine primes i).1 ||| (primes <<< tri i)).testBit n = true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at h
    rcases h with old|⟨le,b⟩
    · obtain ⟨j,u,q⟩ := ih old
      exact ⟨j,by omega,q⟩
    · exact ⟨i,by omega,le,prime_bit _ b⟩

theorem duplicate (i n : ℕ) (h : (combine primes i).2.testBit n = true) :
    (∃ j, n = tri j) ∨ ∃ j k : ℕ, tri j ≠ tri k ∧ tri j ≤ n ∧ tri k ≤ n ∧
      (n-tri j).Prime ∧ (n-tri k).Prime ∧ n-tri j < 1048576 ∧ n-tri k < 1048576 := by
  induction i with
  | zero =>
    change (0:ℕ).testBit n = true at h
    simp at h
  | succ i ih =>
    change ((combine primes i).2 ||| (((combine primes i).1 &&& (primes <<< tri i)) |||
      (1 <<< tri i))).testBit n = true at h
    rw [Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_lor,Bool.or_eq_true,Nat.testBit_land,
      Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,unit_bit] at h
    rcases h with old|⟨other,le,bit⟩|e
    · exact ih old
    · obtain ⟨j,lt,lj,pj,uj⟩ := seen i n other
      obtain ⟨pi,ui⟩ := prime_bit _ bit
      have neq : tri j ≠ tri i := by
        have gap : j*(j+1)+2 ≤ i*(i+1) := by
          have z := Nat.mul_le_mul (show j+1 ≤ i by omega) (show j+2 ≤ i+1 by omega)
          nlinarith
        unfold tri
        omega
      exact Or.inr ⟨j,i,neq,lj,le,pj,pi,uj,ui⟩
    · exact Or.inl ⟨i,e.symm⟩

def listed (items : List ℕ) : ℕ :=
  items.foldr (fun n acc => acc ||| (1 <<< n)) 0

theorem listed_bit (items : List ℕ) (n : ℕ) :
    (listed items).testBit n = true → n ∈ items := by
  induction items with
  | nil => simp [listed]
  | cons x xs ih =>
    change (listed xs ||| (1 <<< x)).testBit n = true → _
    rw [Nat.testBit_lor,Bool.or_eq_true,unit_bit,List.mem_cons]
    rintro (h|h)
    · exact Or.inr (ih h)
    · exact Or.inl h.symm


def exceptional := listed ([216, 2, 4, 7, 9, 16, 25, 27, 42, 54, 61, 63, 70, 75, 87, 90, 121, 126, 129, 135, 186, 211, 246, 315, 333, 345, 396, 405, 540, 556, 690, 717, 801, 924, 960, 1080, 1863, 2376, 2826, 3900, 6210, 8316] : List ℕ)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 60000 in
theorem sweep : ((combine primes 2048).2 ||| exceptional) &&& ones 2097152 = ones 2097152 :=
  by decide +kernel

end A155

open A155

theorem OMA.solution : OMA.R_oeis_a155190_R2.H2 := by
  intro n hi outside
  have v : (((combine primes 2048).2 ||| exceptional) &&& ones 2097152).testBit n = true :=
    (congrArg (fun z => Nat.testBit z n) sweep).trans ((ones_bit _ _).mpr hi)
  rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_lor,Bool.or_eq_true] at v
  have h := v.1.resolve_right (fun e => outside (listed_bit _ _ e))
  rcases duplicate 2048 n h with ⟨i,e⟩|⟨j,k,ne,le,le',p,r,u,v⟩
  · exact Or.inl ⟨i,e⟩
  · exact Or.inr ⟨tri j,tri k,ne,⟨j,rfl⟩,⟨k,rfl⟩,le,le',p,r,u,v⟩
