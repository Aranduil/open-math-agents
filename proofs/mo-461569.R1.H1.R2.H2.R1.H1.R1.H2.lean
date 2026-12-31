import OMAReductions.R_mo_461569_R1_H1_R2_H2_R1_H1_R1

/-
# Forcing the second gap using the cofactor congruence

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569

Put A=4^r, B=25^r and X=10^e. The identities are
  B*w=v+A and v^2=A^2*X+w.
They imply w=1 mod 80 and w≠1. Moreover w and A^2 agree modulo
every common divisor of B and X. For e<2r we have w<A^2, so that
5^e<A^2. For e≥2r we have w≥B+A^2 and therefore B^4<A^2*X.
-/
namespace LongCofactor

lemma comparePowers {P Q C D r e : ℕ} (hc : 0 < C)
    (k : P^C*10^D ≤ Q^C) (h : Q^r < P^r*10^e) :
    D*r < C*e := by
  by_contra! opp
  have c := Nat.pow_le_pow_left k r
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at c
  have a := Nat.pow_lt_pow_left h (Nat.ne_of_gt hc)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm r C,mul_comm e C] at a
  have v := Nat.mul_le_mul_left (P^(C*r)) (Nat.pow_le_pow_right (by decide : 0 < 10) opp)
  exact (Nat.not_lt_of_le (v.trans c)) a

lemma common {A B X v w L : ℕ} (a : B*w = v+A) (b : v^2 = A^2*X+w)
    (l : L ∣ B) (m : L ∣ X) : w ≡ A^2 [MOD L] := by
  have h : v^2+2*A*(B*w)=(B*w)^2 + A^2 := by rw [a];ring
  rw [b] at h
  have u := congrArg (fun n => n%L) h
  have s : L ∣ B*w := dvd_mul_of_dvd_left l _
  have g : L ∣ A^2*X := dvd_mul_of_dvd_right m _
  have j : L ∣ 2*A*(B*w) := dvd_mul_of_dvd_right s _
  have t : L ∣ (B*w)^2 := dvd_pow s (by decide)
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd g, Nat.mod_eq_zero_of_dvd j,
    Nat.mod_eq_zero_of_dvd t, Nat.zero_add, Nat.add_zero, Nat.mod_mod] at u
  exact u

lemma cofactor {r e v w : ℕ} (hr : 1 < r) (he : 0 < e)
    (rem : v%16=9) (nd : ¬3 ∣ v)
    (a : 25^r*w = v+4^r) (b : v^2 = (4^r)^2*10^e+w) :
    81 ≤ w ∧ w%80=1 := by
  have f : w ≡ (4^r)^2 [MOD 5] :=
    common a b (dvd_pow (by decide) (by omega)) (dvd_pow (by decide) he.ne')
  have m : w%5=1 := by
    have u := (show 4^2 ≡ 1 [MOD 5] by decide).pow r
    rw [← pow_mul,mul_comm 2 r,pow_mul,one_pow] at u
    exact f.trans u
  have n : w%16=1 := by
    have u : 16 ∣ 4^r := pow_dvd_pow 4 (show 2 ≤ r from hr)
    have d : 16 ∣ (4^r)^2*10^e := dvd_mul_of_dvd_left (dvd_pow u (by decide)) _
    have t : v^2%16=1 := by rw [Nat.pow_mod,rem]
    omega
  have ne : w ≠ 1 := by
    intro eq
    rw [eq,mul_one] at a
    have u := (show 25 ≡ 1 [MOD 3] by decide).pow r
    have t := (show 4 ≡ 1 [MOD 3] by decide).pow r
    rw [one_pow] at u t
    change 25^r%3=1 at u
    change 4^r%3=1 at t
    omega
  exact ⟨by omega,by omega⟩

lemma bounds {A B v w X : ℕ} (ha : 4 ≤ A) (hb : A^2 < B) (hw : 81 ≤ w)
    (a : B*w = v+A) (b : v^2 = A^2*X+w) :
    B+w ≤ v ∧ B^2 < A^2*X := by
  have big : A ≤ B := by nlinarith
  have vlow : B+w ≤ v := by
    have t := Nat.mul_le_mul_left B (show 4 ≤ w by omega)
    have s := Nat.mul_le_mul_right w (show 4 ≤ B by omega)
    omega
  exact ⟨vlow,by nlinarith⟩

lemma below {A B v w X : ℕ} (ha : 4 ≤ A) (hb : A^2 < B)
    (a : B*w = v+A) (b : v^2 = A^2*X+w) (vl : B+w ≤ v)
    (hw : 81 ≤ w) (l : X ≤ A*B) : w < A^2 := by
  by_contra! opp
  have hs : A+1 ≤ B := by nlinarith
  have wa : A ≤ w := by nlinarith
  have h : A*w ≤ v := by nlinarith [Nat.mul_le_mul_right w hs]
  have ub : A^2*X ≤ A*w*B := by
    calc
      _ ≤ w*(A*B) := Nat.mul_le_mul opp l
      _ = _ := by ring
  have t := Nat.mul_le_mul h (show B+1 ≤ v by omega)
  nlinarith only [b,t,ub,show w < A*w from by nlinarith]

lemma above {A B v w X : ℕ} (ha : 4 ≤ A) (hb : A^2 < B) (odd : w%80=1)
    (a : B*w = v+A) (b : v^2 = A^2*X+w) (vl : B+w ≤ v)
    (h : w ≡ A^2 [MOD B]) (even : 2 ∣ A) : B+A^2 ≤ w ∧ B^4 < A^2*X := by
  change w%B=A^2%B at h
  rw [Nat.mod_eq_of_lt hb] at h
  have le : A^2 ≤ w := h ▸ Nat.mod_le w B
  have z : B ∣ w-A^2 := by
    apply Nat.modEq_iff_dvd' le |>.mp
    exact (show w ≡ A^2 [MOD B] from by unfold Nat.ModEq;rw [h,Nat.mod_eq_of_lt hb]).symm
  have d : 2 ∣ A^2 := dvd_pow even (by decide)
  have wbig : B+A^2 ≤ w := by
    have r := Nat.le_of_dvd (show 0 < w-A^2 by omega) z
    omega
  have l : B^2 < v := by
    have m := Nat.mul_le_mul_left B (show B+1 ≤ w by nlinarith)
    nlinarith only [a,m,show A < B by nlinarith]
  have u : (B^2+1)*v ≤ v^2 := by rw [sq v];exact Nat.mul_le_mul_right _ l
  have o : B^2*B^2 ≤ B^2*v := Nat.mul_le_mul_left _ l.le
  exact ⟨wbig,by nlinarith only [u,o,b,vl,show 0 < B by omega]⟩

end LongCofactor

open LongCofactor

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro r e v w hr he rem nd a b
  obtain ⟨hw,res⟩ := cofactor hr he rem nd a b
  have large : 4 ≤ 4^r :=
    Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ r by omega)
  have hb : (4^r)^2 < 25^r := by
    rw [← pow_mul,mul_comm r 2,pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 4^2 < 25) (by omega)
  obtain ⟨vl,lb⟩ := bounds large hb hw a b
  refine ⟨hw,res,?_⟩
  rcases lt_or_ge e (2*r) with low|high
  · have f : 10^e ≤ 4^r*25^r := by
      rw [← mul_pow, show (4:ℕ)*25=10^2 by decide,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) low.le
    have small := below large hb a b vl hw f
    have c := common a b (L:=5^e) (by
      rw [show (25:ℕ) = 5^2 by decide, ← pow_mul]
      exact pow_dvd_pow 5 low.le) (pow_dvd_pow_of_dvd (by decide) _)
    have dvd := (Nat.modEq_iff_dvd' small.le).mp c
    have cmp : 101*e < 174*r := by
      have t := Nat.le_of_dvd (Nat.sub_pos_of_lt small) dvd
      have h : 5^e < (4^r)^2 := by omega
      have u := Nat.pow_lt_pow_left h (by decide : 101 ≠ 0)
      rw [← pow_mul,← pow_mul,← pow_mul,mul_comm e 101] at u
      have z := Nat.pow_le_pow_left (show 4^(2*101) ≤ (5:ℕ)^174 by decide) r
      rw [← pow_mul, ← pow_mul,show 2*101*r = r*(2*101) by ring] at z
      by_contra! opp
      exact (Nat.not_lt_of_le (z.trans (Nat.pow_le_pow_right (by decide : 0 < 5) opp))) u
    have c' : (25^2)^r < (4^2)^r*10^e := by
      rw [← pow_mul,← pow_mul,mul_comm 2 r,pow_mul,pow_mul]
      exact lb
    exact Or.inl ⟨comparePowers (by decide : 0 < 93) (by decide) c',cmp,small,dvd⟩
  · have d : 25^r ∣ 10^e := by
      rw [show (25:ℕ) = 5^2 by decide,← pow_mul]
      exact (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans (pow_dvd_pow _ high)
    have even : 2 ∣ 4^r := dvd_pow (by decide) (by omega)
    obtain ⟨wl,up⟩ := above large hb res a b vl (common a b (dvd_refl _) d) even
    have c' : (25^4)^r < (4^2)^r*10^e := by
      rw [← pow_mul,← pow_mul,mul_comm 4 r,mul_comm 2 r,pow_mul,pow_mul]
      exact up
    have cmp : 136*r < 31*e := comparePowers (by decide : 0 < 31) (by decide) c'
    have p : (25^r)^2 ∣ 10^e := by
      rw [show (25:ℕ) = 5^2 by decide, ← pow_mul,← pow_mul]
      exact (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans (pow_dvd_pow _ (by omega))
    have sq : (25^r)^2 ∣ v^2-w := by
      rw [b,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_right p _
    exact Or.inr ⟨cmp,wl,sq⟩
