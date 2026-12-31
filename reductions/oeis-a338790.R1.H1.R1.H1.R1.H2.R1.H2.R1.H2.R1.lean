import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A338790
-- De Koninck's conjecture, formalized by @darealpandaboi. Previous
-- steps by @Value-DD, @PetrouilFan, @josephabickel and @walterreade.
-- Credit: @jdehorty, Justin Dehorty with OpenAI Codex (reduction).
-- The Number Rosette approach separates the prime factors by exponent
-- and tracks the remaining residues modulo 3 and 4. After removing a prime
-- of exponent one, division determines its only possible value. Ruling out
-- the two remainder equalities is still necessary for this approach.

/-!
Erase a prime of exponent one. The remaining argument m is 6 modulo
12. Its quotient and remainder on division of sigma(m) by rad(m)^2
determine the missing prime and a second exact equality. This leaves
two cases depending on whether the missing prime contributes the second
factor of three. Each input m has at most one candidate.
-/
namespace OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a338790 OMA.R_oeis_a338790_R1 ArithmeticFunction

private theorem recover {A D p : ℕ} (hd : 0 < D) (hp : 1 < p)
    (eq : D*p^2 = A*(p+1)) :
    A / D + 1 = p ∧ (A % D) * (p+1) = D ∧ p^2 ∣ A := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [Nat.succ_eq_add_one] at eq ⊢
  have gap : A*(q+1+1) = q*D*(q+1+1) + D := by rw [← eq]; ring
  have lo : q*D ≤ A := by
    apply Nat.le_of_mul_le_mul_right (c := q+1+1) _ (by omega)
    omega
  have hi : A < (q+1)*D := by
    apply Nat.lt_of_mul_lt_mul_right (a := q+1+1)
    rw [gap, show (q+1)*D*(q+1+1) = q*D*(q+1+1)+D*(q+1+1) by ring]
    have v := Nat.mul_le_mul_left D (show 2 ≤ q+1+1 by omega)
    omega
  have div := Nat.div_eq_of_lt_le lo hi
  have split := Nat.mod_add_div A D
  rw [div] at split
  have rem : A % D * (q+1+1) = D := by
    apply Nat.add_right_cancel (m := q*D*(q+1+1))
    calc
      _ = (A % D + D*q)*(q+1+1) := by ring
      _ = _ := by rw [split,gap,Nat.add_comm]
  refine ⟨by omega,rem, A % D, ?_⟩
  calc
    A = A % D + D*q := split.symm
    _ = A % D + (A % D*(q+1+1))*q := by rw [rem]
    _ = _ := by ring

private theorem three {n : ℕ} (par : n % 4 = 2) (eq : rad n ^ 2 = sigma 1 n) :
    3 ∣ n := by
  have co : Nat.Coprime 2 (n/2) := Nat.coprime_two_left.mpr ⟨n/4,by omega⟩
  have h : 3 ∣ sigma 1 n := by
    have two : sigma 1 2 = 3 := by simpa using sig_one Nat.prime_two
    rw [show n = 2*(n/2) by omega,isMultiplicative_sigma.map_mul_of_coprime co,two]
    exact dvd_mul_right _ _
  rw [← eq] at h
  exact dvd_trans (Nat.prime_three.dvd_of_dvd_pow h) (Nat.prod_primeFactors_dvd n)

private theorem one_three {m : ℕ} (hm : 0 < m) (d : 3 ∣ m) :
    ∃ t, rad m = 3*t ∧ ¬ 3 ∣ t := by
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, d, hm.ne'⟩
  refine ⟨∏ i ∈ m.primeFactors.erase 3, i, ?_, ?_⟩
  · exact (Finset.mul_prod_erase m.primeFactors (fun i => i) mem).symm
  intro bad
  obtain ⟨i,h,e⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp bad
  have hq := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2
  exact (Finset.mem_erase.mp h).1 ((hq.dvd_iff_eq Nat.prime_three.ne_one).mp e)

private theorem rotate {A t p : ℕ} (ht : ¬ 3 ∣ t) (hp : ¬ 3 ∣ p)
    (hA : 3 ∣ A) (eq : (3*t)^2*p^2 = A*(p+1)) :
    (p % 3 = 1 ∧ 9 ∣ A) ∨
    (p % 3 = 2 ∧ ¬ 9 ∣ A ∧ ¬ 9 ∣ p+1) := by
  have nine : 9 ∣ A*(p+1) := ⟨t^2*p^2, by rw [← eq];ring⟩
  have clean : ¬ 27 ∣ A*(p+1) := by
    intro bad
    rw [← eq, show (3*t)^2*p^2 = 9*(t^2*p^2) by ring] at bad
    have v : 3 ∣ t^2*p^2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) bad
    rcases Nat.prime_three.dvd_mul.mp v with v | v
    · exact ht (Nat.prime_three.dvd_of_dvd_pow v)
    · exact hp (Nat.prime_three.dvd_of_dvd_pow v)
  by_cases u : 3 ∣ p+1
  · right
    exact ⟨by omega, fun e => clean (Nat.mul_dvd_mul e u),
      fun e => clean (Nat.mul_dvd_mul hA e)⟩
  · left
    have cop := Nat.prime_three.coprime_iff_not_dvd.mpr u
    exact ⟨by omega,(cop.pow_left 2).dvd_mul_right.mp nine⟩

def H1 : Prop :=
  ∀ m : ℕ, m % 12 = 6 →
    let D := rad m ^ 2
    let A := sigma 1 m
    let p := A / D + 1
    600 < p*m → p.Prime → p % 12 = 1 → ¬ p ∣ m → p^2 ∣ A → 9 ∣ A →
      (A % D) * (p+1) ≠ D

def H2 : Prop :=
  ∀ m : ℕ, m % 12 = 6 →
    let D := rad m ^ 2
    let A := sigma 1 m
    let p := A / D + 1
    600 < p*m → p.Prime → p % 12 = 5 → ¬ p ∣ m → p^2 ∣ A →
      3 ∣ A → ¬ 9 ∣ A → ¬ 9 ∣ p+1 →
      (A % D) * (p+1) ≠ D

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n lo par _ eq _ marks
  obtain ⟨p,_,hp,_,_,pm,_,p1,_,_⟩ := marks
  have hn : n ≠ 0 := by omega
  have dp : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  let m := n/p
  have back : p*m = n := Nat.mul_div_cancel' dp
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (back ▸ dvd_mul_left m p : m ∣ n) (by omega)
  have notDvd : ¬ p ∣ m := by
    intro e
    have bad : p^2 ∣ n := by rw [← back, sq]; exact Nat.mul_dvd_mul_left p e
    have := (hp.pow_dvd_iff_le_factorization hn).mp bad
    omega
  have co := hp.coprime_iff_not_dvd.mpr notDvd
  have dm : 3 ∣ m := by
    have x := three par eq
    rw [← back] at x
    exact ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).dvd_mul_left.mp x
  have residue : m % 12 = 6 := by
    rw [← back,Nat.mul_mod,pm,Nat.one_mul,Nat.mod_mod] at par
    omega
  have pr : rad n = p * rad m := by
    have notMem : p ∉ m.primeFactors := fun he => notDvd (Nat.dvd_of_mem_primeFactors he)
    unfold rad
    rw [← back,Nat.primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors,
      Finset.singleton_union,Finset.prod_insert notMem]
  have su : sigma 1 n = (p+1) * sigma 1 m := by
    have ps : sigma 1 p = p+1 := by simpa using sig_one hp
    rw [← back,isMultiplicative_sigma.map_mul_of_coprime co,ps]
  have pos : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm
  rw [pr,su,mul_pow,Nat.mul_comm (p^2),Nat.mul_comm (p+1)] at eq
  obtain ⟨q,r,d⟩ := recover (pow_pos pos 2) hp.one_lt eq
  obtain ⟨t,rt,nt⟩ := one_three hm dm
  have s3 : 3 ∣ sigma 1 m := by
    have ct : Nat.Coprime 2 (m/2) := Nat.coprime_two_left.mpr ⟨m/4,by omega⟩
    have two : sigma 1 2 = 3 := by simpa using sig_one Nat.prime_two
    rw [show m = 2*(m/2) by omega,isMultiplicative_sigma.map_mul_of_coprime ct,two]
    exact dvd_mul_right _ _
  have np : ¬ 3 ∣ p := Nat.prime_three.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  have hrt := eq
  rw [rt] at hrt
  rcases rotate nt np s3 hrt with ⟨pc,ad⟩ | ⟨pc,ad,pd⟩
  · have cut := h1 m residue
    dsimp only at cut
    rw [q] at cut
    exact (cut (by omega) hp (by omega) notDvd d ad r).elim
  · have cut := h2 m residue
    dsimp only at cut
    rw [q] at cut
    exact (cut (by omega) hp (by omega) notDvd d s3 ad pd r).elim

end OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
