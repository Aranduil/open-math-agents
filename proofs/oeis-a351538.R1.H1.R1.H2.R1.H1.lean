import OMAReductions.R_oeis_a351538_R1_H1_R1_H2_R1

/-!
When k belongs to A351538, write k = 2m. If an odd prime p occurs
just once in m, then p+1 divides σ(m). It cannot be a multiple of
4 or 3. Thus among primes less than 37, only 13 can occur just once.

The resulting coprime divisors show that the only possible k below
650 with two or more odd prime factors is 234. No square or squarefree
hypothesis is needed.
-/

namespace ForcedFactors
open OMA.S_oeis_a351538

private def exponent (p : ℕ) : ℕ := if p < 37 ∧ p ≠ 13 then 2 else 1
private def part (p : ℕ) : ℕ := p ^ exponent p
private def low (p : ℕ) : ℕ :=
  if p = 3 then 9 else if p = 13 then 13 else if p = 5 then 25 else 37

private lemma split_sigma {p t : ℕ} (hp : p.Prime) (h : ¬ p ∣ t) :
    sigma (p*t) = (p+1)*sigma t := by
  unfold sigma
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr h)]
  have e : ArithmeticFunction.sigma 1 p = p+1 := by
    have g := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simp [Finset.sum_range_succ, Nat.add_comm] at g
    exact g
  rw [e]

private lemma once {k p : ℕ} (hk : InSeq k) (hp : p.Prime) (hd : p ∣ k/2)
    (hs : ¬ p^2 ∣ k/2) : ¬ 4 ∣ p+1 ∧ ¬ 3 ∣ p+1 := by
  obtain ⟨ha,hb,hc⟩ := hk
  obtain ⟨t,ht⟩ := hd
  have hpt : ¬ p ∣ t := by
    intro h
    apply hs
    rw [ht,pow_two]
    exact Nat.mul_dvd_mul_left p h
  have eq : sigma k = 3*((p+1)*sigma t) := by
    calc
      sigma k = sigma (2*(k/2)) := congrArg sigma (by omega)
      _ = 3 * sigma (k/2) := split_sigma Nat.prime_two (by omega)
      _ = _ := by rw [ht,split_sigma hp hpt]
  constructor
  · intro h
    have : 4 ∣ sigma k := eq.symm ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h (sigma t)) 3
    omega
  · intro h
    have h9 : 3^2 ∣ sigma k := by
      rw [eq,pow_two]
      exact Nat.mul_dvd_mul_left 3 (dvd_mul_of_dvd_left h _)
    have := (Nat.prime_three.pow_dvd_iff_le_factorization
      (show sigma k ≠ 0 by omega)).mp h9
    omega

private lemma forced {k p : ℕ} (hk : InSeq k) (h : p ∈ (k/2).primeFactors) :
    part p ∣ k/2 ∧ low p ≤ part p := by
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have ha := hk.1
  have ne : p ≠ 2 := by rintro rfl; omega
  by_cases small : p < 37
  · have tab : ∀ q : Fin 37, q.val.Prime → q.val ≠ 2 →
        low q.val ≤ part q.val ∧ (q.val = 13 ∨ 4 ∣ q.val+1 ∨ 3 ∣ q.val+1) := by decide +kernel
    obtain ⟨le,alt⟩ := tab ⟨p,small⟩ hp ne
    refine ⟨?_,le⟩
    by_cases he : p = 13
    · simpa [part,exponent,he] using hd
    · simp only [part,exponent,if_pos (And.intro small he)]
      by_contra hs
      obtain ⟨a,b⟩ := once hk hp hd hs
      change p = 13 ∨ 4 ∣ p+1 ∨ 3 ∣ p+1 at alt
      exact alt.elim he (fun u => u.elim a b)
  · have e : part p = p := by simp [part,exponent,small]
    rw [e]
    exact ⟨hd,by unfold low; split_ifs <;> omega⟩

private lemma cop {k p q : ℕ} (hp : p ∈ (k/2).primeFactors)
    (hq : q ∈ (k/2).primeFactors) (hne : p ≠ q) : Nat.Coprime (part p) (part q) := by
  have h := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne
  exact (h.pow_left _).pow_right _

theorem two {k : ℕ} (hk : InSeq k) (hc : 2 ≤ (k/2).primeFactors.card) :
    k = 234 ∨ 650 ≤ k := by
  obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp hc
  obtain ⟨dp,lp⟩ := forced hk hp
  obtain ⟨dq,lq⟩ := forced hk hq
  have hd := (cop hp hq ne).mul_dvd_of_dvd_of_dvd dp dq
  have mod := hk.1
  have cases' : 325 ≤ low p * low q ∨ part p * part q = 117 ∨ part p * part q = 225 := by
    have aux : 325 ≤ low p * low q ∨
        (p = 3 ∧ q = 13) ∨ (p = 13 ∧ q = 3) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
      unfold low
      split_ifs <;> omega
    rcases aux with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl h
    all_goals decide
  rcases cases' with h|h|h
  · have le := (h.trans (Nat.mul_le_mul lp lq)).trans (Nat.le_of_dvd (by omega) hd)
    omega
  · rw [h] at hd
    omega
  · rw [h] at hd
    have hk450 : k ≠ 450 := by
      rintro rfl
      exact absurd hk.2.1 (by decide : ¬ sigma 450 % 4 = 2)
    omega

end ForcedFactors

theorem OMA.solution : OMA.R_oeis_a351538_R1_H1_R1_H2_R1.H1 := by
  intro k lo hi hk hc _ _
  have := ForcedFactors.two hk hc.ge
  omega
