import OMAReductions.R_oeis_a292083_R1_H1_R1

-- Credit: @retiredrats
-- The exact sieve and a limitation of searches with a fixed denominator set.
namespace Sieve292

theorem exactTest (k q : ℕ) (hk : Odd k) (l : 1 < k) (hq : q.Prime) (u : q < 2*k) :
    (∃ p : ℕ, p.Prime ∧ k*q=2*p+1) ↔ q ≠ 2 ∧ ((k*q-1)/2).Coprime k.factorial := by
  constructor
  · rintro ⟨p,hp,e⟩
    have ne : q ≠ 2 := fun h => by rw [h] at e;omega
    have gt : 3 ≤ q := by have := hq.two_le;omega
    have lp : k < p := by nlinarith
    rw [e,show (2*p+1-1)/2=p by omega]
    exact ⟨ne,hp.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr lp) (hp.dvd_factorial.mp h))⟩
  · rintro ⟨ne,co⟩
    let p := (k*q-1)/2
    have odd := Nat.odd_iff.mp (hk.mul (hq.odd_of_ne_two ne))
    have e : k*q=2*p+1 := by unfold p;omega
    have lo : 3 ≤ q := by have := hq.two_le;omega
    have low : k < p := by nlinarith
    have hi : p < k*k := by nlinarith
    refine ⟨p,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,e⟩
    intro d h hd dv
    have lt : d ≤ k := by
      have he := Nat.le_sqrt.mp hd
      by_contra hn
      nlinarith
    exact Nat.not_coprime_of_dvd_of_dvd h dv (Nat.dvd_factorial (by omega) lt) co

/-- Setting k = -1 modulo (B+1)! eliminates every denominator through B. -/
theorem forbidden {k B : ℕ} (l : B < k) (hl : 2 < k) (hm : (B+1).factorial ∣ k+1)
    (r p : ℕ) (hr : r.Prime) (hu : r ≤ B) (hp : p.Prime) (e : k*r=2*p+1) : False := by
  have hr2 : r ≠ 2 := by intro h;rw [h] at e;omega
  have hr3 : 3 ≤ r := by have := hr.two_le;omega
  have gt : k < p := by nlinarith
  have hd : r+1 ∣ k+1 := dvd_trans (Nat.dvd_factorial (by omega) (by omega)) hm
  have h : r+1 ∣ 2*p := by
    have dv := dvd_mul_of_dvd_left hd r
    rw [add_mul,one_mul,e,show 2*p+1+r=2*p+(r+1) by omega] at dv
    exact (Nat.dvd_add_left (dvd_refl _)).mp dv
  have odd := (hr.mod_two_eq_one_iff_ne_two).mpr hr2
  let d := (r+1)/2
  have he : r+1 = 2*d := by unfold d;omega
  rw [he] at h
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h
  exact (by omega : d ≠ 1) ((Nat.prime_def_lt.mp hp).2 d (by omega) div)

/-- Even among representable indices the least possible denominator is unbounded.
Fix B first. A single q works for arbitrarily large k with no witness at r ≤ B. -/
theorem escaping (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∀ T : ℕ, ∃ k p : ℕ,
      T < k ∧ Odd k ∧ q < 2*k ∧ p.Prime ∧ k*q=2*p+1 ∧
      ∀ r t : ℕ, r.Prime → r ≤ B → t.Prime → k*r ≠ 2*t+1 := by
  let M := (B+1).factorial
  have hm : 0 < M := Nat.factorial_pos _
  obtain ⟨q,hqB,hq,hq1⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2)
    (show 2*M ≠ 0 by positivity) (Nat.coprime_one_left _)
  refine ⟨q,hq,by omega,?_⟩
  intro T
  let a := (q+1)/2
  obtain ⟨s,es⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hq1.symm
  rw [mul_assoc] at es
  have ea : a=1+M*s := by unfold a;omega
  have e2 : 2*a=q+1 := by omega
  have ca : a.Coprime M := by
    have he : 1 ≡ a [MOD M] := (Nat.modEq_iff_dvd' (by omega)).mpr ⟨s,by omega⟩
    exact he.gcd_eq.symm.trans (Nat.coprime_one_left M).gcd_eq_one
  have cq : a.Coprime q := by
    exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have le : a ≤ M*q := by nlinarith
  have cop : (M*q-a).Coprime (M*q) := by
    apply Nat.coprime_of_dvd
    intro r hr hd hv
    have div : r ∣ a := (Nat.dvd_sub_iff_right le hv).mp hd
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt div hv (ca.mul_right cq)
  obtain ⟨p,hpB,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (M*q+(T+q+3)*q) (mul_ne_zero hm.ne' hq.ne_zero) cop
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : M*q-a ≤ p)).mp hmod.symm
  have ep : p+a=M*q*(j+1) := by rw [mul_add,mul_one];omega
  let k := 2*(M*(j+1))-1
  have ek : k+1=2*(M*(j+1)) := by
    have := mul_pos hm (by omega : 0 < j+1)
    unfold k;omega
  have e : k*q=2*p+1 := by
    have e' := congrArg (fun n : ℕ => n*q) ek
    linear_combination e' - 2*ep + e2
  have hk : T+q+3 < k := Nat.lt_of_mul_lt_mul_right (by omega : (T+q+3)*q < k*q)
  have dvd : M ∣ k+1 := by rw [ek];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact ⟨k,p,by omega,Nat.odd_iff.mpr (by omega),by omega,hp,e,
    fun r t hr hu ht he => forbidden (by omega : B < k) (by omega) dvd r t hr hu ht he⟩

end Sieve292

theorem OMA.solution : OMA.R_oeis_a292083_R1_H1_R1.H2 := Sieve292.exactTest
