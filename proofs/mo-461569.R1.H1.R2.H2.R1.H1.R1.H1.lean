import OMAReductions.R_mo_461569_R1_H1_R2_H2_R1_H1_R1

/-
# The short interval for the split cofactor

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
Write v+4^r as 5^d*z. Its quotient is 5 mod 8 and is a unit at 5.
Use 25^93 > 4^93*10^74 and 4^101 < 5^87 to record rational bounds.
-/

namespace ShortCofactor

lemma narrow {r d : ℕ} (lb : 25^r < 4^r*10^d)
    (ub : 5^d < 4^r) : 74*r < 93*d ∧ 101*d < 87*r := by
  constructor
  · by_contra! h
    have c := Nat.pow_le_pow_left (show 4^93*10^74 ≤ (25:ℕ)^93 by decide) r
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at c
    have a := Nat.pow_lt_pow_left lb (by decide : 93 ≠ 0)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm r 93,mul_comm d 93] at a
    have x := Nat.mul_le_mul_left (4^(93*r)) (Nat.pow_le_pow_right (by decide : 0 < 10) h)
    exact (Nat.not_lt_of_le (x.trans c)) a
  · by_contra! h
    have c := Nat.pow_le_pow_left (show 4^101 ≤ (5:ℕ)^87 by decide) r
    rw [← pow_mul, ← pow_mul] at c
    have a := Nat.pow_lt_pow_left ub (by decide : 101 ≠ 0)
    rw [← pow_mul,← pow_mul,mul_comm r 101,mul_comm d 101] at a
    exact (Nat.not_lt_of_le (c.trans (Nat.pow_le_pow_right (by decide : 0 < 5) h))) a

lemma small {A B X v : ℕ} (b : 25 ≤ B) (l : 41 ≤ v) (h : 2 ≤ X)
    (order : 10*X ≤ A*B) (eq : B*v^2 = A*X + (v+A)) :
    v < A ∧ B < A*X := by
  have low : v < A := by
    by_contra! h
    have p : 10*(A*X) ≤ B*v^2 := by
      calc
        _ = A*(10*X) := by ring
        _ ≤ A*(A*B) := Nat.mul_le_mul_left _ order
        _ = B*A^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    have u : 25*v ≤ B*v^2 := Nat.mul_le_mul b (by nlinarith)
    omega
  have hu := Nat.mul_le_mul_left A h
  have hv : B*4 ≤ B*v^2 := Nat.mul_le_mul_left B (by nlinarith)
  exact ⟨low,by omega⟩

end ShortCofactor
open ShortCofactor

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro r d v hr hd odd order low rem key
  have x : 2 ≤ 10^d := (show 2 ≤ 10^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) hd)
  have h : 10*10^d ≤ 4^r*25^r := by
    rw [← pow_succ', ← mul_pow,show (4:ℕ)*25=10^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) order
  obtain ⟨bound,lb⟩ := small (Nat.pow_le_pow_right (by decide : 0 < 25)
    (show 1 ≤ r by omega)) low x h key
  have b : 25^r = 5^d*5^(2*r-d) := by
    rw [← pow_add, Nat.add_sub_cancel' order.le, pow_mul,show (5:ℕ)^2=25 by decide]
  have dv : 5^d ∣ v+4^r := by
    have g : 5^d ∣ 4^r*10^d := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide) _) _
    apply (Nat.dvd_add_right g).mp
    rw [← key,b]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨z,hz⟩ := dv
  have sq : 5^(2*r-d)*v^2 = 4^r*2^d+z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5^d)
    rw [← mul_assoc,← b,key,hz,show (10:ℕ) = 2*5 by decide,mul_pow]
    ring
  have ze : z%8=5 := by
    have p := (show 5^2 ≡ 1 [MOD 8] by decide).pow (d/2)
    rw [← pow_mul,one_pow] at p
    have t := p.mul_right 5
    rw [← pow_succ,show 2*(d/2)+1=d by omega,one_mul] at t
    have y : 8 ∣ 4^r := (show 8 ∣ (4:ℕ)^2 by decide).trans (pow_dvd_pow _ hr)
    change 5^d%8=5 at t
    have g : 5^d*z%8 = 1 := by rw [← hz];omega
    rw [Nat.mul_mod,t] at g
    omega
  have zn : z ≠ 5 := by
    intro eq
    have l : 5 ∣ 4^r*2^d+z := by
      rw [← sq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : 2*r-d ≠ 0)) _
    have a : 5 ∣ 4^r*2^d := (Nat.dvd_add_left (by rw [eq] : 5 ∣ z)).mp l
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp a with p|p
    · exact (by decide : ¬5 ∣ 4) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow p)
    · exact (by decide : ¬5 ∣ 2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow p)
  have zl : 13 ≤ z := by omega
  have ub : 5^d < 4^r := by
    have u := Nat.mul_le_mul_left (5^d) zl
    omega
  exact ⟨(narrow lb ub).1,(narrow lb ub).2,bound,z,zl,ze,hz.symm,sq⟩
