import OMAReductions.R_mo_461569_R1_H1_R2_H2_R1
import Mathlib

/-
# Three disjoint exponent ranges on the split side of MO 461569

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
This continues @PythonProgrammer77's 840-step reduction in PR #403629.
The cofactor lemma is adapted from my earlier reduction at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-461569.R1.H1.R2.H2.R2.lean .

Write A=4^r, B=25^r and d=840t-r. Eliminating the cofactor u gives
  B v^2 = A 10^d + v + A.
Extract 5^d from v+A when d < 2r. Otherwise extract B, giving
  B w = v + A,   v^2 = A^2 10^(d-2r) + w.
The latter equation forces w close to A^2 in the 5-adic sense.
Two size comparisons now leave only the following windows:
  74/93 < d/r < 87/101,
  334/93 < d/r < 376/101,
  198/31 < d/r.
All endpoints are proved by integer power comparisons.
-/
namespace OMA.R_mo_461569_R1_H1_R2_H2_R1_H1_R1

/-- Short window, including the small cofactor on the other side. -/
def H1 : Prop :=
  ∀ r d v : ℕ, 1 < r → 0 < d → d%2=1 → d < 2*r → 41 ≤ v → v%16=9 →
    25^r*v^2 = 4^r*10^d + (v+4^r) →
    74*r < 93*d ∧ 101*d < 87*r ∧ v < 4^r ∧
    ∃ z : ℕ, 13 ≤ z ∧ z%8=5 ∧ 5^d*z = v+4^r ∧
      5^(2*r-d)*v^2 = 4^r*2^d+z

/-- Gap in the long window, with e = d-2r. -/
def H2 : Prop :=
  ∀ r e v w : ℕ, 1 < r → 0 < e → v%16=9 → ¬ 3 ∣ v →
    25^r*w = v+4^r → v^2 = (4^r)^2*10^e+w →
    81 ≤ w ∧ w%80=1 ∧
    ((148*r < 93*e ∧ 101*e < 174*r ∧ w < (4^r)^2 ∧ 5^e ∣ (4^r)^2-w) ∨
     (136*r < 31*e ∧ 25^r+(4^r)^2 ≤ w ∧ (25^r)^2 ∣ v^2-w))

/-- The short-window Diophantine problem. -/
def H3 : Prop :=
  ∀ r d v z : ℕ, 1 < r → r%2=1 → (d+r)%840=0 →
    74*r < 93*d → 101*d < 87*r → 41 ≤ v → v < 4^r → v%16=9 → ¬ 3 ∣ v →
    13 ≤ z → z%8=5 → 5^d*z = v+4^r → 5^(2*r-d)*v^2 ≠ 4^r*2^d+z

/-- The second and third windows, with explicit congruences on w. -/
def H4 : Prop :=
  ∀ r e v w : ℕ, 1 < r → r%2=1 → (e+3*r)%840=0 →
    41 ≤ v → v%16=9 → ¬ 3 ∣ v → 81 ≤ w → w%80=1 →
    ((148*r < 93*e ∧ 101*e < 174*r ∧ w < (4^r)^2 ∧ 5^e ∣ (4^r)^2-w) ∨
     (136*r < 31*e ∧ 25^r+(4^r)^2 ≤ w ∧ (25^r)^2 ∣ v^2-w)) →
    25^r*w = v+4^r → v^2 ≠ (4^r)^2*10^e+w

theorem cofactor {r x y d : ℕ} (hr : 1 < r) (par : r%2 = 1) (hd : 0 < d)
    (lin : 25^r*y = 4^r*x + 1) (prod : x*y = 10^d+1) :
    41 ≤ y ∧ y%16 = 9 ∧ ¬ 3 ∣ y := by
  have a : 25^r % 16 = 9 := by
    have z : (25^2)^(r/2) ≡ 1^(r/2) [MOD 16] :=
      (show 25^2 ≡ 1 [MOD 16] by decide).pow _
    rw [one_pow, ← pow_mul] at z
    have w := z.mul_right 25
    rw [one_mul, ← pow_succ,show 2*(r/2)+1 = r by omega] at w
    exact w
  have b : 16 ∣ 4^r*x :=
    dvd_mul_of_dvd_left (pow_dvd_pow 4 (show 2 ≤ r by omega)) _
  have e : (25^r*y)%16 = 1 := by rw [lin]; omega
  rw [Nat.mul_mod, a] at e
  have u : y%16 = 9 := by omega
  have v : y ∣ 10^d+1 := prod ▸ dvd_mul_left _ _
  have h3 : ¬ 3 ∣ y := by
    intro z
    have t := z.trans v
    have g := (show 10 ≡ 1 [MOD 3] by decide).pow d
    rw [one_pow] at g
    change 10^d % 3 = 1 at g
    omega
  have h5 : ¬ 5 ∣ y := by
    intro z
    have t := z.trans v
    have g : 5 ∣ 10^d := dvd_pow (by decide) hd.ne'
    omega
  have n9 : y ≠ 9 := fun e => h3 (by rw [e]; decide)
  have n25 : y ≠ 25 := fun e => h5 (by rw [e]; decide)
  exact ⟨by omega,u,h3⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_461569_R1_H1_R2_H2_R1.H1 := by
  intro short gap noShort noLong r t u v hr odd _ rt prod lin
  let d := 840*t-r
  have par : r%2=1 := Nat.odd_iff.mp odd
  have hd : 0 < d := by unfold d;omega
  have rem : (d+r)%840 = 0 := by unfold d;omega
  have pd : d%2=1 := by omega
  rw [pow_mul,pow_mul] at lin
  change 4^r*u+1 = 25^r*v at lin
  change u*v = 10^d+1 at prod
  obtain ⟨vl,vres,no3⟩ := cofactor hr par hd lin.symm prod
  have key : 25^r*v^2 = 4^r*10^d + (v+4^r) := by
    calc
      _ = (25^r*v)*v := by ring
      _ = 4^r*(u*v)+v := by rw [← lin];ring
      _ = _ := by rw [prod];ring
  rcases lt_or_ge d (2*r) with low|high
  · obtain ⟨a,b,c,z,hz,zres,h1,h2⟩ := short r d v hr hd pd low vl vres key
    exact noShort r d v z hr par rem a b vl c vres no3 hz zres h1 h2
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le high
  have ep : 0 < e := by omega
  rw [he,pow_add,pow_mul,show (10:ℕ)^2 = 4*25 by decide,mul_pow] at key
  have eq : 25^r*v^2 = 25^r*((4^r)^2*10^e)+(v+4^r) := by rw [key];ring
  have dv : 25^r ∣ v+4^r := by
    apply (Nat.dvd_add_right (dvd_mul_right (25^r) ((4^r)^2*10^e))).mp
    rw [← eq]
    exact dvd_mul_right _ _
  obtain ⟨w,hw⟩ := dv
  have square : v^2 = (4^r)^2*10^e+w := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 25^r)
    rw [eq,hw,mul_add]
  obtain ⟨wl,wres,windows⟩ := gap r e v w hr ep vres no3 hw.symm square
  exact noLong r e v w hr par (by omega) vl vres no3 wl wres windows hw.symm square

end OMA.R_mo_461569_R1_H1_R2_H2_R1_H1_R1
