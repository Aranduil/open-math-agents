import OMAReductions.R_oeis_a275687_c2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A275687
-- Parent R1 by @kkvirani identifies the boundary candidate T−9.
/-!
# A congruence sieve for quadruples across a power of ten

Every crossing would put four primes symmetrically at offsets ±3, ±9.
The first sieve prime, 23, rules out every odd n via the term T+3.
Two successive period reductions let us check an entire progression
without evaluating the decimal boundary T = 10^(10^n−1).
-/

namespace OMA.R_oeis_a275687_c2_R1_H1_R1

open OMA.S_oeis_a275687_c2

lemma repeatPower {a k r p : ℕ} (hp : 10^(k+r) ≡ 10^r [MOD p])
    (ha : a % k = r) : 10^a ≡ 10^r [MOD p] := by
  have aux (j : ℕ) : 10^(k*j+r) ≡ 10^r [MOD p] := by
    induction j with
    | zero => simp only [Nat.mul_zero, zero_add]; exact Nat.ModEq.refl _
    | succ j ih =>
      rw [Nat.mul_succ, Nat.add_assoc, pow_add]
      exact ((hp.mul_left (10^(k*j))).trans (by rw [← pow_add]; exact ih))
  have eq : a = k*(a/k)+r := by rw [← ha]; exact (Nat.div_add_mod a k).symm
  exact eq.symm ▸ aux (a/k)

lemma tower {n k r d e p b : ℕ} (hn : n%k = r)
    (h1 : 10^(k+r) ≡ 10^r [MOD d])
    (h2 : 10^r ≡ e+1 [MOD d]) (he : e < d)
    (h3 : 10^(d+e) ≡ 10^e [MOD p])
    (h4 : 10^e % p = b) : 10^(10^n-1) % p = b := by
  have m := (repeatPower h1 hn).trans h2
  have z := m.sub_right (a:=1) (Nat.one_le_pow _ _ (by decide)) (by omega)
  rw [Nat.add_sub_cancel] at z
  have eq : (10^n-1)%d=e := Eq.trans z (Nat.mod_eq_of_lt he)
  exact Eq.trans (repeatPower h3 eq) h4

lemma avoid {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (lt : q < p) : p%q ≠ 0 := by
  intro h
  have := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)
  omega

lemma large {n : ℕ} (hn : 0 < n) : 1000000000 ≤ 10^(10^n-1) := by
  have h : 10^1 ≤ (10:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  exact Nat.pow_le_pow_right (n:=10) (i:=9) (by decide) (by omega)

lemma crossing {t q : ℕ} (ht : 1000000000 ≤ t) (h10 : t%10=0)
    (hq : IsQuadrupleStart q) (hl : q < t) (hu : t ≤ q+18) : t = q+9 := by
  have h0 : q.Prime := by simpa using hq 0 (by decide)
  have h1 : (q+6).Prime := by simpa using hq 1 (by decide)
  have h2 : (q+12).Prime := by simpa using hq 2 (by decide)
  have h3 : (q+18).Prime := by simpa using hq 3 (by decide)
  have := avoid h0 (by decide : 1<2) (by omega)
  have d0 := avoid h0 (by decide : 1<5) (by omega)
  have d1 := avoid h1 (by decide : 1<5) (by omega)
  have d2 := avoid h2 (by decide : 1<5) (by omega)
  have d3 := avoid h3 (by decide : 1<5) (by omega)
  rw [Nat.add_mod] at d1 d2 d3
  rw [← Nat.mod_mod_of_dvd q (by decide : 2 ∣ 10)] at this
  rw [← Nat.mod_mod_of_dvd q (by decide : 5 ∣ 10)] at d0 d1 d2 d3
  have z : q%10=1 := by
    have := Nat.mod_lt q (by decide : 0<10)
    interval_cases q%10 <;> omega
  omega


lemma sieve {n q : ℕ} (hn : 0 < n) (ht : 10^(10^n-1) = q+9)
    (hq : IsQuadrupleStart q) :
    n%2 ≠ 1 ∧ n%5 ≠ 4 ∧ n%7 ≠ 6 ∧ n%16 ≠ 10
    ∧ n%30 ≠ 16 ∧ n%41 ≠ 12 ∧ n%60 ≠ 2 ∧ n%60 ≠ 8
    ∧ n%28 ≠ 22 ∧ n%22 ≠ 14 ∧ n%44 ≠ 12 := by
  have a : q.Prime := by simpa using hq 0 (by decide)
  have b : (q+6).Prime := by simpa using hq 1 (by decide)
  have c : (q+12).Prime := by simpa using hq 2 (by decide)
  have d : (q+18).Prime := by simpa using hq 3 (by decide)
  have big := large hn
  rw [ht] at big
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_ ⟩
  · intro h
    have m := tower (p:=23) (d:=22) (e:=9) (b:=20) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid c (by decide : 1<23) (by omega)
    omega
  · intro h
    have m := tower (p:=2711) (d:=1355) (e:=514) (b:=9) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid a (by decide : 1<2711) (by omega)
    omega
  · intro h
    have m := tower (p:=479) (d:=239) (e:=23) (b:=9) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid a (by decide : 1<479) (by omega)
    omega
  · intro h
    have m := tower (p:=307) (d:=153) (e:=18) (b:=9) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid a (by decide : 1<307) (by omega)
    omega
  · intro h
    have m := tower (p:=683) (d:=341) (e:=319) (b:=9) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid a (by decide : 1<683) (by omega)
    omega
  · intro h
    have m := tower (p:=997) (d:=166) (e:=89) (b:=988) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid d (by decide : 1<997) (by omega)
    omega
  · intro h
    have m := tower (p:=367) (d:=366) (e:=99) (b:=3) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid b (by decide : 1<367) (by omega)
    omega
  · intro h
    have m := tower (p:=367) (d:=366) (e:=15) (b:=358) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid d (by decide : 1<367) (by omega)
    omega
  · intro h
    have m := tower (p:=59) (d:=58) (e:=3) (b:=56) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid c (by decide : 1<59) (by omega)
    omega
  · intro h
    have m := tower (p:=1289) (d:=92) (e:=11) (b:=9) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid a (by decide : 1<1289) (by omega)
    omega
  · intro h
    have m := tower (p:=179) (d:=178) (e:=15) (b:=170) h
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    rw [ht] at m
    apply avoid d (by decide : 1<179) (by omega)
    omega

lemma survivors {n q : ℕ} (hn : 0 < n) (ht : 10^(10^n-1) = q+9)
    (hq : IsQuadrupleStart q) : 18 ≤ n := by
  obtain ⟨x1,x2,x3,x4,x5,x6,x7,x8,-,-,-⟩ := sieve hn ht hq
  by_contra! h
  clear ht hq q
  interval_cases n <;> omega

/-- A crossing is a genuine obstruction. At the first member T+3 in the
window, no new start is possible. The only candidate T+1 is divisible by 11. -/
lemma obstruction (h : OMA.R_oeis_a275687_c2_R1.H1) {n q : ℕ} (hn : 0 < n)
    (ht : 10^(10^n-1) = q+9) (hq : IsQuadrupleStart q) : False := by
  have big := large hn
  have dn : 10^1 ≤ (10:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  have hd : 10^n = 10^n-1+1 := by omega
  have bound : 10^(10^n) = 10^(10^n-1)*10 := by
    exact (congrArg (fun j : ℕ => 10^j) hd).trans (pow_succ _ _)
  have even : 10^n%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow (by decide : 2∣10) hn.ne')
  have l : 10^(10^n-1)%11=10 :=
    Eq.trans (repeatPower (k:=2) (r:=1) (p:=11) (by decide +kernel)
      (show (10^n-1)%2=1 by omega)) (by decide)
  obtain ⟨u,hu,-,hle,hstart⟩ := h n hn (q+12) (by omega) (by omega)
    ⟨q,2,by decide,hq, rfl⟩
  have h10 : 10 ∣ 10^(10^n-1) := dvd_pow_self _ (by omega)
  have hu0 : u.Prime := by simpa using hstart 0 (by decide)
  have hh := avoid hu0 (by decide : 1<2) (by omega)
  have h' := avoid hu0 (by decide : 1<11) (by omega)
  have u3 : u=10^(10^n-1)+1 ∨ u=10^(10^n-1)+3 := by omega
  rcases u3 with rfl|rfl
  · omega
  · have u2 : (10^(10^n-1)+3+12).Prime := by simpa using hstart 2 (by decide)
    have e := avoid u2 (by decide : 1<5) (by omega)
    omega


lemma sufficient (h : ∀ n q : ℕ, 0 < n → 10^(10^n-1) = q+9 → ¬ IsQuadrupleStart q) :
    OMA.R_oeis_a275687_c2_R1.H1 := by
  rintro n hn p lo hi ⟨q,i,hi',hq,e⟩
  have l := large hn
  have d : 10^1 ≤ (10:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  have h10 : 10 ∣ 10^(10^n-1) := dvd_pow_self _ (by omega)
  by_cases b : q < 10^(10^n-1)
  · exact (h n q hn (crossing l (Nat.mod_eq_zero_of_dvd h10) hq b (by omega)) hq).elim
  · exact ⟨q,by omega,by omega,by omega,hq⟩

theorem criterion : OMA.R_oeis_a275687_c2_R1.H1 ↔
    ∀ n q : ℕ, 0 < n → 10^(10^n-1) = q+9 → ¬ IsQuadrupleStart q :=
  ⟨fun h _ _ hn ht hq => obstruction h hn ht hq, sufficient⟩

/-- Surviving indices where the boundary is a 27th power. -/
def H1 : Prop :=
  ∀ n : ℕ, 18 ≤ n → (n%2 = 0 ∧ n%5 ≠ 4 ∧ n%7 ≠ 6 ∧ n%16 ≠ 10
    ∧ n%30 ≠ 16 ∧ n%41 ≠ 12 ∧ n%60 ≠ 2 ∧ n%60 ≠ 8
    ∧ n%28 ≠ 22 ∧ n%22 ≠ 14 ∧ n%44 ≠ 12) →
    27 ∣ 10^n-1 →
    let x := 10^((10^n-1)/27)
    (x^27 - 3).Prime → (x^27 + 3).Prime → (x^27 - 9).Prime → ¬ (x^27 + 9).Prime

/-- Surviving indices where the boundary is a ninth power with exponent not divisible by 27. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 ≤ n → (n%2 = 0 ∧ n%5 ≠ 4 ∧ n%7 ≠ 6 ∧ n%16 ≠ 10
    ∧ n%30 ≠ 16 ∧ n%41 ≠ 12 ∧ n%60 ≠ 2 ∧ n%60 ≠ 8
    ∧ n%28 ≠ 22 ∧ n%22 ≠ 14 ∧ n%44 ≠ 12) →
    ¬ 27 ∣ 10^n-1 →
    let x := 10^((10^n-1)/9)
    (x^9 - 3).Prime → (x^9 + 3).Prime → (x^9 - 9).Prime → ¬ (x^9 + 9).Prime

theorem main : H1 → H2 → OMA.R_oeis_a275687_c2_R1.H1 := by
  intro h1 h2
  apply sufficient
  intro n q hn ht hq
  have a : q.Prime := by simpa using hq 0 (by decide)
  have b : (q+6).Prime := by simpa using hq 1 (by decide)
  have c : (q+12).Prime := by simpa using hq 2 (by decide)
  have d : (q+18).Prime := by simpa using hq 3 (by decide)
  have h18 := survivors hn ht hq
  obtain ⟨ev,rest⟩ := sieve hn ht hq
  have he : n%2=0 := (Nat.mod_two_eq_zero_or_one n).resolve_right ev
  have h9 : 9 ∣ 10^n-1 := by
    have m := (show 10 ≡ 1 [MOD 9] by decide).pow n
    rw [one_pow] at m
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp m.symm
  by_cases h : 27 ∣ 10^n-1
  · have v := h1 n h18 ⟨he,rest⟩ h
    dsimp only at v
    rw [← pow_mul,Nat.div_mul_cancel h,ht] at v
    exact v (by simpa [show q+9-3=q+6 by clear rest; omega] using b)
      (by simpa [Nat.add_assoc] using c) (by simpa using a) (by simpa [Nat.add_assoc] using d)
  · have v := h2 n h18 ⟨he,rest⟩ h
    dsimp only at v
    rw [← pow_mul,Nat.div_mul_cancel h9,ht] at v
    exact v (by simpa [show q+9-3=q+6 by clear rest; omega] using b)
      (by simpa [Nat.add_assoc] using c) (by simpa using a) (by simpa [Nat.add_assoc] using d)

end OMA.R_oeis_a275687_c2_R1_H1_R1
