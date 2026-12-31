import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1

/-!
# Periodic prime sieves for a decimal suffix

A fixed finite sieve has a finite phase test. A surviving phase lifts to arbitrarily
large prefix lengths, including phases calculated using negative exponents after
clearing the denominator. The cofactor theorem also gives arbitrarily large lengths
where the suffix prime occurs exactly once, with all cofactor primes above any
prescribed bound.
-/
-- Credit: @rongou
-- uses note #695120

namespace ThreesDigits
open OeisA242775

abbrev places (p : ℕ) := max 1 (Nat.digits 10 p).length
def threes (k : ℕ) := (10^k-1)/3

theorem triple (k : ℕ) : 3*threes k+1=10^k := by
  have h : 10^k ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 3] by decide).pow k
  change 10^k%3=1%3 at h
  have pos : 0<10^k := by positivity
  unfold threes
  omega

theorem three_dvd (k : ℕ) : 3∣threes k := by
  have h : 10^k ≡ 1 [MOD 9] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  change 10^k%9=1%9 at h
  have t := triple k
  omega

theorem clear_concat (p k : ℕ) : 3*concatThrees k p + 10^places p = 10^(places p+k)+3*p := by
  change 3*(threes k*10^places p + p)+_ = _
  rw [pow_add,←triple k]
  ring

theorem small_free {p q : ℕ} (hp : p.Prime) (lo : 7≤p) (hq : q.Prime) (small : q≤5)
    (k : ℕ) : ¬q∣concatThrees k p := by
  have term : q ∣ threes k*10^places p := by
    by_cases three : q=3
    · subst q; exact dvd_mul_of_dvd_left (three_dvd k) _
    have div : q∣10 := by interval_cases q <;> norm_num at *
    have d : places p ≠ 0 := by unfold places; omega
    exact dvd_mul_of_dvd_right (div.trans (dvd_pow_self 10 d)) _
  intro h
  change q∣threes k*10^places p+p at h
  have qp := (Nat.dvd_add_right term).mp h
  rcases hp.eq_one_or_self_of_dvd q qp with r | r <;> have z := hq.one_lt <;> omega

theorem large_coprime {q : ℕ} (hq : q.Prime) (lo : 7≤q) : Nat.Coprime 10 q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  rcases hq.dvd_mul.mp (show q∣2*5 from h) with h | h
  · have := Nat.le_of_dvd (by decide : 0<2) h; omega
  · have := Nat.le_of_dvd (by decide : 0<5) h; omega

theorem divisor_iff {q : ℕ} (hq : q.Prime) (lo : 7≤q) (p k : ℕ) :
    q∣concatThrees k p ↔ 10^(places p+k)+3*p ≡ 10^places p [MOD q] := by
  rw [←clear_concat]
  constructor
  · intro h
    have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h 3)
    simpa only [zero_add] using z.add_right (10^places p)
  · intro h
    have div := h.symm.dvd'
    rw [Nat.add_sub_cancel] at div
    exact (hq.dvd_mul.mp div).resolve_left (fun e => by have := Nat.le_of_dvd (by decide : 0<3) e; omega)

theorem period {B q : ℕ} (hq : q.Prime) (lo : 7≤q) (hi : q≤B) :
    10^B.factorial ≡ 1 [MOD q] := by
  have base := Nat.ModEq.pow_totient (large_coprime hq lo)
  rw [Nat.totient_prime hq] at base
  have div : q-1 ∣ B.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨c,hc⟩ := div
  rw [hc,pow_mul]
  simpa only [one_pow] using base.pow c

theorem lift_anchor {p B j : ℕ} (hp : p.Prime) (lo : 7≤p)
    (anchor : ∀ q, q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^places p [MOD q])) :
    ∀ T, ∃ k, T<k ∧ ∀ q, q.Prime → q≤B → ¬q∣concatThrees k p := by
  intro T
  let s := places p+T+1
  let e := j+B.factorial*s
  have big : places p+T<e := by
    have h := Nat.mul_le_mul_right s (Nat.factorial_pos B)
    dsimp [e,s] at *
    simp only [one_mul] at h
    omega
  refine ⟨e-places p,by omega,?_⟩
  intro q hq qB
  by_cases small : q≤5
  · exact small_free hp lo hq small _
  have qlo : 7≤q := by
    by_contra bad
    have h : q=6 := by omega
    subst q
    norm_num at hq
  have pp := (period hq qlo qB).pow s
  have eq : 10^e ≡ 10^j [MOD q] := by
    dsimp [e]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using pp.mul_left (10^j)
  have fix : places p+(e-places p)=e := by omega
  intro d
  have h := (divisor_iff hq qlo p _).mp d
  rw [fix] at h
  exact anchor q hq qlo qB ((eq.add_right _).symm.trans h)

end ThreesDigits

namespace ThreesDigits
open OeisA242775 Finset

theorem phase_reduce {q B : ℕ} (hq : q.Prime) (lo : 7≤q) (hi : q≤B) (e : ℕ) :
    10^e ≡ 10^(e%B.factorial) [MOD q] := by
  have h := (period hq lo hi).pow (e/B.factorial)
  calc
    10^e = 10^(e%B.factorial+B.factorial*(e/B.factorial)) := congrArg (10^·) (Nat.mod_add_div _ _).symm
    _ ≡ 10^(e%B.factorial) [MOD q] := by
      rw [pow_add,pow_mul]
      simpa only [one_pow,mul_one] using h.mul_left (10^(e%B.factorial))

theorem bounded_iff {p B : ℕ} (hp : p.Prime) (lo : 7≤p) :
    (∃ k,0<k ∧ ∀ q,q.Prime → q≤B → q<concatThrees k p → ¬q∣concatThrees k p) ↔
    (∃ k,0<k ∧ concatThrees k p≤B ∧ (concatThrees k p).Prime) ∨
      ∃ j<B.factorial,∀ q,q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^places p [MOD q]) := by
  constructor
  · rintro ⟨k,hk,free⟩
    by_cases hit : concatThrees k p≤B ∧ (concatThrees k p).Prime
    · exact Or.inl ⟨k,hk,hit⟩
    · right
      refine ⟨(places p+k)%B.factorial,Nat.mod_lt _ (Nat.factorial_pos B),?_⟩
      intro q hq large qB bad
      have d := (divisor_iff hq large p k).mpr (((phase_reduce hq large qB _).add_right _).trans bad)
      have pos : 0<concatThrees k p := hp.pos.trans_le (Nat.le_add_left _ _)
      have le := Nat.le_of_dvd pos d
      by_cases proper : q<concatThrees k p
      · exact free q hq qB proper d
      · have eq : q=concatThrees k p := by omega
        exact hit (eq ▸ And.intro qB hq)
  · rintro (⟨k,hk,_,prime⟩ | ⟨j,_,anchor⟩)
    · refine ⟨k,hk,?_⟩
      intro q hq _ less div
      rcases prime.eq_one_or_self_of_dvd _ div with e | e <;> have z := hq.one_lt <;> omega
    · obtain ⟨k,hk,h⟩ := lift_anchor hp lo anchor 0
      exact ⟨k,hk,fun q hq qB _ => h q hq qB⟩

/-- On an unbounded progression the prime suffix occurs exactly once and its cofactor avoids
every prescribed small prime. The construction works for arbitrary moduli coprime to ten. -/
theorem cofactor_period {p m : ℕ} (hp : p.Prime) (lo : 7≤p) (hm : 0 < m)
    (cop : Nat.Coprime 10 m) : ∀ T, ∃ k>T,∃ c>1,concatThrees k p=p*c ∧ c ≡ 1 [MOD m] := by
  intro T
  let periodMod := 3*(p*m)
  have cm : Nat.Coprime 10 periodMod :=
    (show Nat.Coprime 10 3 by decide).mul_right ((large_coprime hp lo).mul_right cop)
  have mp : 0<periodMod := by dsimp [periodMod]; positivity
  let k := periodMod.totient*(T+1)
  have big : T<k := by
    have z : 1*(T+1) ≤ periodMod.totient*(T+1) := Nat.mul_le_mul_right _ (Nat.totient_pos.mpr mp)
    simp only [one_mul] at z
    dsimp [k]
    omega
  have phase : 10^k ≡ 1 [MOD periodMod] := by
    dsimp [k]
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cm).pow (T+1)
  obtain ⟨u,hu⟩ := phase.symm.dvd'
  have r : threes k = (p*m)*u := by
    unfold threes
    rw [hu]
    change 3*(p*m)*u/3=_
    rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  have growth : 1<10^k := Nat.one_lt_pow (by omega) (by decide)
  have up : 0<u := by
    by_contra! z
    have eq : u=0 := by omega
    rw [eq,mul_zero] at hu
    omega
  let c := m*(u*10^places p)+1
  refine ⟨k,big,c,?_,?_,?_⟩
  · dsimp [c]; have : 0 < m*(u*10^places p) := by positivity
    omega
  · change threes k*10^places p+p=p*c
    rw [r]
    dsimp [c]
    ring
  · exact Nat.ModEq.modulus_mul_add

theorem escape_cofactors {p : ℕ} (hp : p.Prime) (lo : 7≤p) (B T : ℕ) :
    ∃ k>T,∃ c>1,concatThrees k p=p*c ∧ ¬p∣c ∧ ∀ q,q.Prime → q≤B → ¬q∣c := by
  classical
  let S := (range (B+1)).filter fun q => q.Prime ∧ 7≤q
  have co : Nat.Coprime 10 (∏ q ∈ S,q) := Nat.Coprime.prod_right fun q h =>
    large_coprime (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  have po : 0<∏ q∈S,q := prod_pos fun q h => (mem_filter.mp h).2.1.pos
  obtain ⟨k,big,c,gt,eq,unit⟩ := cofactor_period hp lo (Nat.mul_pos hp.pos po)
    ((large_coprime hp lo).mul_right co) T
  refine ⟨k,big,c,gt,eq,?_,?_⟩
  · exact fun d => hp.not_dvd_one ((unit.dvd_iff (dvd_mul_right p _)).mp d)
  · intro q hq qB d
    by_cases small : q≤5
    · apply small_free hp lo hq small k
      rw [eq]
      exact dvd_mul_of_dvd_right d _
    · have large : 7≤q := by
        by_contra bad
        have h : q=6 := by omega
        subst q
        norm_num at hq
      have mem : q∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),hq,large⟩
      have dv : q ∣ ∏ t∈S,t := dvd_prod_of_mem _ mem
      exact hq.not_dvd_one ((unit.dvd_iff (dvd_mul_of_dvd_right dv p)).mp d)

/-- A negative exponent can be tested by clearing its power-of-ten denominator. -/
theorem lift_negative {p B r : ℕ} (hp : p.Prime) (lo : 7≤p)
    (anchor : ∀q, q.Prime → 7≤q → q≤B → ¬(1+3*p*10^r ≡ 10^(places p+r) [MOD q])) :
    ∀T, ∃k>T, ∀q,q.Prime → q≤B → ¬q∣concatThrees k p := by
  let j := B.factorial*(r+1)-r
  have le : r≤B.factorial*(r+1) := by
    have b : 1*(r+1)≤B.factorial*(r+1) := Nat.mul_le_mul_right _ (Nat.factorial_pos _)
    rw [one_mul] at b
    omega
  apply lift_anchor (j:=j) hp lo
  intro q hq h7 hB bad
  apply anchor q hq h7 hB
  have power : 10^(j+r) ≡ 1 [MOD q] := by
    rw [show j+r=B.factorial*(r+1) from Nat.sub_add_cancel le,pow_mul]
    simpa only [one_pow] using (period hq h7 hB).pow (r+1)
  have mul := bad.mul_right (10^r)
  rw [Nat.add_mul,←pow_add,←pow_add] at mul
  exact (power.add_right _).symm.trans mul

end ThreesDigits

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1.H3 :=
  fun p B hp hlo => ⟨ThreesDigits.bounded_iff hp hlo,
    fun _ h => ThreesDigits.lift_anchor hp hlo h⟩
