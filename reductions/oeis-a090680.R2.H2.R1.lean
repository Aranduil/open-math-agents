import OMAReductions.R_oeis_a090680_R2

-- Reduction oeis-a090680.R2.H2.R1 of step oeis-a090680.R2.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a090680_R2_H2_R1

open OMA.S_oeis_a090680

private theorem closest {n : ℕ} (hn : 1 ≤ n) :
    ∃ m b : ℕ, n=b*m ∧ b=A033677 n ∧ 1 ≤ m ∧ m ≤ b := by
  have hmem : A033677 n ∣ n ∧ n ≤ A033677 n*A033677 n := by
    apply Nat.sInf_mem (s:={d : ℕ | d ∣ n ∧ n ≤ d*d})
    exact ⟨n,dvd_rfl,by nlinarith [Nat.mul_le_mul_left n hn]⟩
  obtain ⟨m,hm⟩ := hmem.1
  have hb : 0 < A033677 n := Nat.pos_of_dvd_of_pos hmem.1 hn
  refine ⟨m,A033677 n,hm,rfl,?_,?_⟩
  · by_contra! hz
    have : m=0 := by omega
    rw [this,Nat.mul_zero] at hm
    omega
  · exact Nat.le_of_mul_le_mul_left (hm ▸ hmem.2) hb

private theorem fits {b m : ℕ} (hm : m ≤ b) : A033677 (b*m) ≤ b :=
  Nat.sInf_le (s:={d : ℕ | d ∣ b*m ∧ b*m ≤ d*d}) ⟨dvd_mul_right _ _,Nat.mul_le_mul_left b hm⟩

private theorem strict_rect {b m p : ℕ} (hm : 2 ≤ m) (hb : m ≤ b) (hp : p.Prime)
    (lo : b*m ≤ p) (hi : p ≤ b*(m+1)) : b*m < p ∧ p < b*m+b := by
  have left := Nat.not_prime_mul (a:=b) (b:=m) (by omega) (by omega)
  have right := Nat.not_prime_mul (a:=b) (b:=m+1) (by omega) (by omega)
  rw [Nat.mul_add,Nat.mul_one] at hi right
  exact ⟨lt_of_le_of_ne lo (fun e => left (e ▸ hp)),lt_of_le_of_ne hi (fun e => right (e ▸ hp))⟩

private theorem strict_shift {b p : ℕ} (hb : 3 ≤ b) (hp : p.Prime)
    (lo : (b+1)*(b-1) ≤ p) (hi : p ≤ (b+1)*b) : b*b < p ∧ p < b*b+b := by
  have left := Nat.not_prime_mul (a:=b+1) (b:=b-1) (by omega) (by omega)
  have mid := Nat.not_prime_mul (a:=b) (b:=b) (by omega) (by omega)
  have right := Nat.not_prime_mul (a:=b+1) (b:=b) (by omega) (by omega)
  have eq : (b+1)*(b-1)+1=b*b := by nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega)]
  have hlt := lt_of_le_of_ne lo (fun e => left (e ▸ hp))
  have he : b*b≠p := fun e => mid (e ▸ hp)
  have hh := lt_of_le_of_ne hi (fun e => right (e ▸ hp))
  exact ⟨by omega,by simpa [Nat.add_mul] using hh⟩

private theorem first_block {b : ℕ} (hb : 2 ≤ b) : ∃ p : ℕ, p.Prime ∧ b < p ∧ p < b+b := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
  have hn := Nat.not_prime_mul (a:=2) (b:=b) (by decide) (by omega)
  have hh := lt_of_le_of_ne hu (fun e => hn (e ▸ hp))
  exact ⟨p,hp,hl,by omega⟩

/-- The full A090680 conjecture is equivalent to the closed block formulation of the
    Schinzel–Sierpiński conjecture (1958), OEIS A110835. At a square use width b+1. -/
theorem full_iff_blocks :
    (∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n+A033677 n) ↔
    ∀ b m : ℕ, 1 ≤ m → m < b → ∃ p : ℕ, p.Prime ∧ b*m ≤ p ∧ p ≤ b*(m+1) := by
  constructor
  · intro H b m hm hb
    obtain ⟨p,hp,hl,hu⟩ := H (b*m) (by nlinarith [Nat.mul_le_mul_left b hm])
    have hf := fits hb.le
    exact ⟨p,hp,hl.le,by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  · intro H n hn
    by_cases small : n ≤ 1000
    · exact OMA.R_oeis_a090680_R2.finite n hn small
    obtain ⟨m,b,hnm,hb,hm,hle⟩ := closest (show 1 ≤ n by omega)
    rw [←hb,hnm]
    by_cases one : m=1
    · subst m
      simp only [Nat.mul_one] at *
      exact first_block (by omega)
    by_cases eq : m=b
    · subst m
      have hb3 : 3 ≤ b := by
        by_contra! h
        have hb2 : b ≤ 2 := by omega
        have := Nat.mul_le_mul hb2 hb2
        omega
      obtain ⟨p,hp,hl,hu⟩ := H (b+1) (b-1) (by omega) (by omega)
      exact ⟨p,hp,strict_shift hb3 hp hl (by simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using hu)⟩
    · obtain ⟨p,hp,hl,hu⟩ := H b m hm (by omega)
      exact ⟨p,hp,strict_rect (by omega) hle hp hl hu⟩

/-- Odd widths with a strictly smaller odd multiplier. -/
def H1 : Prop := ∀ b m : ℕ, Odd b → Odd m → 3 ≤ m → m < b →
    ∃ p : ℕ, p.Prime ∧ b*m ≤ p ∧ p ≤ b*(m+1)

/-- Even widths d=b+1 in the single row m=d-2. -/
def H2 : Prop := ∀ b : ℕ, Odd b → 3 ≤ b →
    ∃ p : ℕ, p.Prime ∧ (b+1)*(b-1) ≤ p ∧ p ≤ (b+1)*b

/-- Both smaller closed-block assertions follow from the odd parent. -/
theorem reverse (H : OMA.R_oeis_a090680_R2.H2) : H1 ∧ H2 := by
  have odd_case (n : ℕ) (hn : 2 ≤ n) (ho : Odd n) :
      ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n+A033677 n := by
    by_cases small : n ≤ 1000
    · exact OMA.R_oeis_a090680_R2.finite n hn small
    · exact H n (by omega) (Nat.not_even_iff_odd.mpr ho)
  constructor
  · intro b m ob om hm hl
    obtain ⟨p,hp,lo,hi⟩ := odd_case (b*m) (by nlinarith) (ob.mul om)
    have hf := fits hl.le
    exact ⟨p,hp,lo.le,by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  · intro b ob hb
    obtain ⟨p,hp,lo,hi⟩ := odd_case (b*b) (by nlinarith) (ob.mul ob)
    have hf := fits (b:=b) le_rfl
    have eq : (b+1)*(b-1)+1=b*b := by nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega)]
    exact ⟨p,hp,by omega,by rw [Nat.add_mul,Nat.one_mul]; omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a090680_R2.H2 := by
  intro rect square n hn hodd
  obtain ⟨m,b,hnm,hb,hm,hle⟩ := closest (show 1 ≤ n by omega)
  have odd : Odd (b*m) := hnm ▸ (Nat.not_even_iff_odd.mp hodd)
  obtain ⟨ob,om⟩ := Nat.odd_mul.mp odd
  rw [←hb,hnm]
  by_cases one : m=1
  · subst m
    simp only [Nat.mul_one] at *
    exact first_block (by omega)
  by_cases eq : m=b
  · subst m
    have hb3 : 3 ≤ b := by obtain ⟨j,hj⟩ := ob; omega
    obtain ⟨p,hp,hl,hu⟩ := square b ob hb3
    exact ⟨p,hp,strict_shift hb3 hp hl hu⟩
  · have hm3 : 3 ≤ m := by obtain ⟨j,hj⟩ := om; omega
    obtain ⟨p,hp,hl,hu⟩ := rect b m ob om hm3 (by omega)
    exact ⟨p,hp,strict_rect (by omega) hle hp hl hu⟩

end OMA.R_oeis_a090680_R2_H2_R1
