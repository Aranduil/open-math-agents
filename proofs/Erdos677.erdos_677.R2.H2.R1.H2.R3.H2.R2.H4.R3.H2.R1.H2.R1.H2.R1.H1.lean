import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic.LinearCombination

-- Credit: @KoukiHama
/- Integral lifting at a simple ordinate. The derivative can be a unit
even when the local parameter has highly nontrivial multiplicity.
Only divisibility is needed. No uniformizer or completeness assumption. -/

namespace SevenContact

def G (s t : ℤ) := t*(t^2-s^2)*(t^2-4*s^2)*(t^2-9*s^2)
def E (s t : ℤ) := 7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6

theorem first (s t d : ℤ) : ∃ A : ℤ,
    G s (t+d)=G s t + d*(E s t+d*A) := by
  refine ⟨21*t^5+35*t^4*d+35*t^3*d^2+21*t^2*d^3+7*t*d^4+d^5
    -14*s^2*(10*t^3+10*t^2*d+5*t*d^2+d^3)+49*s^4*(3*t+d),?_⟩
  unfold G E
  ring

theorem primitive {p : ℕ} {x : ℤ} (h : ¬(p:ℤ)∣x) : ¬p∣x.natAbs := by
  intro hz
  apply h
  apply Int.natAbs_dvd_natAbs.mp
  simpa using hz

theorem removeUnit {p : ℕ} (pp : p.Prime) (j : ℕ) {s x : ℤ} (u : ¬(p:ℤ)∣s)
    (dx : (p:ℤ)^j ∣ s*x) : (p:ℤ)^j ∣ x := by
  have h : p^j ∣ s.natAbs*x.natAbs := by
    have q := Int.natAbs_dvd_natAbs.mpr dx
    rwa [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at q
  have e := ((pp.coprime_iff_not_dvd.mpr (primitive u)).pow_left j).dvd_of_dvd_mul_left h
  apply Int.natAbs_dvd_natAbs.mp
  rwa [Int.natAbs_pow,Int.natAbs_natCast]

theorem simple {p r : ℕ} (pp : p.Prime) {s Z C : ℤ}
    (b : (p:ℤ) ∣ Z-C) (e : ¬(p:ℤ)∣E s C)
    (f : (p:ℤ)^(r*4) ∣ G s C-G s Z) : (p:ℤ)^(r*4) ∣ Z-C := by
  obtain ⟨A,h⟩ := first s C (Z-C)
  rw [show C+(Z-C)=Z by ring] at h
  have ez : ¬(p:ℤ)∣E s C+(Z-C)*A :=
    fun d => e ((dvd_add_left (dvd_mul_of_dvd_left b A)).mp d)
  apply removeUnit pp _ ez
  rw [show (E s C+(Z-C)*A)*(Z-C)= -(G s C-G s Z) by rw [h];ring]
  exact dvd_neg.mpr f

theorem lead {p r i a u : ℕ} {s x A b U : ℤ}
    (pp : p.Prime) (pr : 0<r) (nu : ¬p∣u) (v : ¬(p:ℤ)∣s)
    (k : i<4) (un : ¬(p:ℤ)∣U)
    (deep : (p:ℤ)^(r*4) ∣ x)
    (line : s*(a:ℤ)=((p:ℤ)^r*u)^i*A+x*b) (hA : A ≡ s*U [ZMOD (p:ℤ)]) :
    ∃ w : ℕ, a=p^(r*i)*w ∧ ¬p∣w ∧ (w:ℤ)%p=((u:ℤ)^i*U)%p := by
  have le : r*i+1 ≤ r*4 := Nat.mul_lt_mul_of_pos_left k pr
  obtain ⟨z,hz⟩ := (pow_dvd_pow (p:ℤ) le).trans deep
  rw [hz,pow_succ,mul_pow,←pow_mul] at line
  have dv : (p:ℤ)^(r*i)∣(a:ℤ) := by
    apply removeUnit pp _ v
    rw [line]
    exact ⟨(u:ℤ)^i*A+p*z*b,by ring⟩
  have dna : p^(r*i)∣a := by exact_mod_cast dv
  obtain ⟨w,hw⟩ := dna
  rw [hw,Nat.cast_mul,Nat.cast_pow] at line
  have pn : (p:ℤ)^(r*i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast pp.ne_zero)
  have eq : s*(w:ℤ)=(u:ℤ)^i*A+p*z*b := by
    apply mul_left_cancel₀ pn
    linear_combination line
  have d : (p:ℤ) ∣ (u:ℤ)^i*U-w := by
    have l : (p:ℤ)^1∣(u:ℤ)^i*U-w := by
      apply removeUnit pp _ v
      rw [pow_one]
      obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hA
      refine ⟨(u:ℤ)^i*q-z*b,?_⟩
      linear_combination (u:ℤ)^i*hq - eq
    simpa using l
  refine ⟨w,hw,?_,Int.modEq_iff_dvd.mpr d⟩
  intro pw
  have zt : (p:ℤ) ∣ (u:ℤ)^i*U := (dvd_sub_left (by exact_mod_cast pw : (p:ℤ)∣w)).mp d
  have zn := Int.natAbs_dvd_natAbs.mpr zt
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at zn
  exact (primitive un) (((pp.coprime_iff_not_dvd.mpr nu).pow_right i).dvd_of_dvd_mul_left zn)

theorem lift : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p R pp s Z C T te L I U data
  obtain ⟨pos,d,g,b,e,f,lines⟩ := data
  obtain ⟨r,u,nu,er⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p pp.ne_one
  have pr : 0<r := by
    by_contra bad
    rw [show r=0 by omega,pow_zero,one_mul] at er
    exact nu (er ▸ d)
  have q : (p:ℤ)^(r*4) ∣ (R:ℤ)^4 := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by rw [er,Nat.cast_mul,Nat.cast_pow];exact dvd_mul_right _ _) _
  rw [←te] at f
  have deep := simple (r:=r) (s:=s) pp b e (q.trans f)
  refine ⟨r,u,pr,?_,?_⟩
  · change Nat.gcd (u:ℤ).natAbs (p:ℤ).natAbs=1
    rw [Int.natAbs_natCast,Int.natAbs_natCast]
    exact (pp.coprime_iff_not_dvd.mpr nu).symm.gcd_eq_one
  intro i hi
  obtain ⟨k,t,A,B,h,w⟩ := lines i hi
  rw [er,Nat.cast_mul,Nat.cast_pow] at h
  exact lead pp pr nu g k t deep h w

end SevenContact

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1.H1 := SevenContact.lift
