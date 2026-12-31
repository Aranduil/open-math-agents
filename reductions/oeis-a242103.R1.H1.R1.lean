import OMAReductions.R_oeis_a242103_R1
-- Reduction of oeis-a242103.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A242103

/-!
# The factor 5 and two successive Lucas approximations

Write the two remaining indices as j and j + 2d. For j ≥ 3 and d ≤ 3j,
a square of the form 5 F(j) F(j+2d) + 1 can only be L(j+d)².
The first comparison suffices up to d = j + 1. Above it the correction
to the root is itself within rounding distance of a signed half Lucas
number. Exact equality would place another Lucas number strictly between
two consecutive even-index Lucas numbers.

The first comparison builds on the square gap idea attributed to
@vovakirdan in the A242103 notes. The second comparison treats the
range j + 2 ≤ d ≤ 3j.
The theorem for this range is unconditional, including for odd roots.
The three residual cases for even terms remain open.
-/

namespace OMA.R_oeis_a242103_R1_H1_R1

open OMA.S_oeis_a242103

lemma recL (n : ℕ) : (lucas (n+2) : ℤ) = lucas (n+1) + (lucas n : ℤ) := by
  rw [lucas, Nat.cast_add]

lemma recF (n : ℕ) : (Nat.fib (n+2) : ℤ) = Nat.fib n + (Nat.fib (n+1) : ℤ) := by
  rw [Nat.fib_add_two, Nat.cast_add]

lemma LF (n : ℕ) : (lucas n : ℤ) = 2 * Nat.fib (n+1) - (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih ih' =>
    rw [recL, ih, ih', recF (n+1), recF n]
    ring

lemma pair (a b : ℕ) :
    (lucas (a+b+2) : ℤ) + lucas (a+b) =
    5 * ((Nat.fib (a+1) : ℤ) * Nat.fib (b+1) + (Nat.fib a : ℤ) * Nat.fib b) := by
  rw [recL, LF (a+b+1), LF (a+b), recF]
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.fib_add a b)
  push_cast at e
  rw [e]
  ring

lemma fibPair (a r : ℕ) :
    5 * (Nat.fib a : ℤ) * Nat.fib (a+r) =
    lucas (2*a+r) - (-1 : ℤ)^a * lucas r := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+r = a+r+1 by omega, show 2*(a+1)+r = a+(a+r)+2 by omega,
      pow_succ]
    rw [show 2*a+r = a+(a+r) by omega] at ih
    linarith only [ih, pair a (a+r)]

lemma lucasPair (a r : ℕ) :
    (lucas a : ℤ) * lucas (a+r) =
    lucas (2*a+r) + (-1 : ℤ)^a * lucas r := by
  induction a with
  | zero => simp [lucas, two_mul]
  | succ a ih =>
    rw [show a+1+r = a+r+1 by omega, show 2*(a+1)+r = a+(a+r)+2 by omega,
      pow_succ]
    rw [show 2*a+r = a+(a+r) by omega] at ih
    have s : (lucas (a+1) : ℤ)*lucas (a+r+1) + (lucas a : ℤ)*lucas (a+r) =
        (lucas (a+(a+r)+2) : ℤ) + lucas (a+(a+r)) := by
      rw [pair, LF (a+1), LF (a+r+1), LF a, LF (a+r), recF a, recF (a+r)]
      ring
    linarith only [ih, s]

lemma doubleL (a : ℕ) :
    (lucas a : ℤ)^2 = lucas (2*a) + 2 * (-1 : ℤ)^a := by
  simpa only [Nat.add_zero, show lucas 0 = 2 by rfl, Nat.cast_ofNat, sq,
    mul_comm ((-1 : ℤ)^a)] using lucasPair a 0

lemma sign (a : ℕ) : (-1 : ℤ)^a = 1 ∨ (-1 : ℤ)^a = -1 := by
  induction a with
  | zero => exact Or.inl (pow_zero _)
  | succ a ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]

lemma posL (n : ℕ) : 0 < (lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h k => rw [recL]; omega

lemma incL {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : (lucas a : ℤ) ≤ lucas b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    obtain _|b := b
    · omega
    rw [recL]
    have := posL b
    omega

lemma upL {a b : ℕ} (hb : 2 ≤ b) (h : a ≤ b) : (lucas a : ℤ) ≤ lucas b := by
  by_cases ha : 1 ≤ a
  · exact incL ha h
  rw [show a=0 by omega]
  exact le_trans (show (lucas 0 : ℤ) ≤ lucas 2 by decide) (incL (by decide) hb)

lemma growL {a : ℕ} (ha : 2 ≤ a) :
    2 * (lucas a : ℤ) ≤ lucas (a+2) ∧ (lucas (a+2) : ℤ) ≤ 3 * lucas a ∧
    5 * (lucas a : ℤ) ≤ lucas (a+4) := by
  obtain _|a := a
  · omega
  have h := incL (a:=a) (b:=a+1) (by omega) (by omega)
  have r := recL a
  have q := recL (a+1)
  have p := recL (a+2)
  have t := recL (a+3)
  have := posL a
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

lemma squareGap {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y)
    (lo : -(2*y-1) < x^2-y^2) (hi : x^2-y^2 < 2*y-1) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have h1 : x ≤ y-1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ y-1+x by omega)]
  · exact h
  · have h1 : y+1 ≤ x := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ x+(y+1) by omega)]

lemma nearBound {j d n : ℕ} (hj : 3 ≤ j) (hn : n = j+d) (hd : d ≤ j+1) :
    (lucas (2*d) : ℤ) + 4 < 2 * lucas n := by
  by_cases h : n ≥ 6
  · obtain ⟨r, hr⟩ : ∃ r, n = r+2 := ⟨n-2, by omega⟩
    have s := upL (a:=2*d) (b:=r+3) (by omega) (by omega)
    have t := incL (a:=4) (b:=r) (by decide) (by omega)
    rw [hr]
    have e : (lucas 4 : ℤ) = 7 := by decide
    have := recL (r+1)
    have := recL r
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  by_cases hh : n ≥ 4
  · have := upL (a:=2*d) (b:=n) (by omega) (by omega)
    have := incL (a:=4) (b:=n) (by decide) hh
    have : (lucas 4 : ℤ) = 7 := by decide
    omega
  rw [show n=3 by omega, show d=0 by omega]
  decide

lemma farBound {j a n : ℕ} (hj : 3 ≤ j) (ha : 2 ≤ a) (hu : a ≤ 2*j)
    (hn : n = 2*j+a) :
    (lucas a : ℤ)^2 ≤ lucas n + (2:ℤ) ∧
    2 * (lucas (2*j) : ℤ) ≤ lucas n ∧
    4 * (lucas a : ℤ) ≤ lucas n ∧ 47 ≤ (lucas n : ℤ) := by
  have s := upL (a:=2*a) (b:=n) (by omega) (by omega)
  have t := upL (a:=2*j+2) (b:=n) (by omega) (by omega)
  have u := upL (a:=a+4) (b:=n) (by omega) (by omega)
  have v := upL (a:=8) (b:=n) (by omega) (by omega)
  have l : (lucas 8 : ℤ) = 47 := by decide
  have l1 := (growL (a:=2*j) (by omega)).1
  have l2 := (growL ha).2.2
  rw [doubleL]
  rcases sign a with h|h <;> omega

/-- The second approximation can never be exact. -/
lemma noExact {j a n : ℕ} (hj : 3 ≤ j)
    (he : (lucas a : ℤ)^2 = 4 - 8 * (-1 : ℤ)^n +
      4 * (-1 : ℤ)^j * (-1 : ℤ)^a * lucas (2*j)) : False := by
  have s := upL (a:=6) (b:=2*j) (by omega) (by omega)
  have e : (lucas 6 : ℤ) = 18 := by decide
  have bound : 4 * (lucas (2*j) : ℤ) - 14 ≤ lucas (2*a) ∧
      (lucas (2*a) : ℤ) ≤ 4 * (lucas (2*j) : ℤ) + 14 := by
    rw [doubleL] at he
    rcases sign a with h|h <;> rcases sign j with r|r <;>
      rcases sign n with t|t <;> rw [h,r,t] at he <;> omega
  have g := growL (a:=2*j) (by omega)
  by_cases u : 2*a ≤ 2*j+2
  · have := upL (by omega) u
    omega
  have := upL (a:=2*j+4) (b:=2*a) (by omega) (by omega)
  omega

lemma farImpossible {j a n m : ℕ} (hj : 3 ≤ j) (ha : 2 ≤ a) (hu : a ≤ 2*j)
    (hn : n = 2*j+a)
    (he : (m : ℤ)^2 - (lucas n : ℤ)^2 =
      1 - 2 * (-1 : ℤ)^n - (-1 : ℤ)^j * lucas (2*a+2*j)) : False := by
  have p := lucasPair a (2*j)
  rw [show a+2*j=n by omega] at p
  have e : (2*(m : ℤ))^2 - (2*(lucas n : ℤ) - (-1 : ℤ)^j * lucas a)^2 =
      4 - 8 * (-1 : ℤ)^n + 4 * (-1 : ℤ)^j * (-1 : ℤ)^a * lucas (2*j) -
      (lucas a : ℤ)^2 := by
    rcases sign j with h|h <;> rw [h] at he ⊢ <;> linarith only [he,p]
  obtain ⟨u,v,w,l⟩ := farBound hj ha hu hn
  have sq := sq_nonneg (lucas a : ℤ)
  have adj : 2*(m : ℤ) = 2*(lucas n : ℤ) - (-1 : ℤ)^j * lucas a := by
    apply squareGap (by positivity)
    · rcases sign j with h|h <;> rw [h] <;> omega
    all_goals
      rw [e]
      rcases sign a with h|h <;> rcases sign j with r|r <;>
        rcases sign n with t|t <;> rw [h,r,t] <;> omega
  rw [← adj] at e
  apply noExact (a:=a) (n:=n) hj
  linarith only [e]

/-- Classification up to index ratio seven, with no parity constraint on m. -/
theorem classify {m j d : ℕ} (hj : 3 ≤ j) (hd : d ≤ 3*j)
    (he : m^2 = 5 * Nat.fib j * Nat.fib (j+2*d) + 1) :
    m = lucas (j+d) ∧ d = 1 ∧ (-1 : ℤ)^j = 1 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at h
  rw [fibPair, show 2*j+2*d = 2*(j+d) by omega] at h
  have z : (m : ℤ)^2 - (lucas (j+d) : ℤ)^2 =
      1 - 2 * (-1 : ℤ)^(j+d) - (-1 : ℤ)^j * lucas (2*d) := by
    linarith only [h, doubleL (j+d)]
  by_cases hsmall : d ≤ j+1
  · have b := nearBound hj (n:=j+d) rfl hsmall
    have hs : (m : ℤ) = lucas (j+d) := by
      apply squareGap (by positivity) (posL _)
      all_goals
        rw [z]
        rcases sign j with r|r <;> rcases sign (j+d) with t|t <;> rw [r,t] <;> omega
    refine ⟨by exact_mod_cast hs, ?_⟩
    rw [hs, sub_self] at z
    by_cases hg : d ≥ 2
    · have l := upL (a:=4) (b:=2*d) (by omega) (by omega)
      have e : (lucas 4 : ℤ) = 7 := by decide
      rcases sign j with r|r <;> rcases sign (j+d) with t|t <;> rw [r,t] at z <;> omega
    interval_cases d
    · have l : (lucas (2*0) : ℤ) = 2 := by decide
      rw [l, Nat.add_zero] at z
      rcases sign j with r|r <;> rw [r] at z <;> omega
    · have l : (lucas (2*1) : ℤ) = 3 := by decide
      rw [l, pow_succ] at z
      omega
  rw [show 2*d = 2*(d-j)+2*j by omega] at z
  exact (farImpossible (a:=d-j) hj (by omega) (by omega) (by omega) z).elim

theorem family (j : ℕ) (he : (-1 : ℤ)^j = 1) :
    lucas (j+1)^2 = 5 * Nat.fib j * Nat.fib (j+2) + 1 := by
  have h := fibPair j 2
  rw [he, show 2*j+2 = 2*(j+1) by omega, show (lucas 2 : ℤ) = 3 by decide] at h
  have t := doubleL (j+1)
  rw [pow_succ (-1 : ℤ) j, he] at t
  have : (lucas (j+1) : ℤ)^2 = 5 * (Nat.fib j : ℤ) * Nat.fib (j+2) + 1 := by
    linarith
  exact_mod_cast this

/-- A period of F modulo four. -/
lemma periodic (a : ℕ) : Nat.fib (a+6) % 4 = Nat.fib a % 4 := by
  have e : Nat.fib (a+6) = 5 * Nat.fib a + 8 * Nat.fib (a+1) := by
    have e1 := @Nat.fib_add_two a
    have e2 := @Nat.fib_add_two (a+1)
    have e3 := @Nat.fib_add_two (a+2)
    have e4 := @Nat.fib_add_two (a+3)
    have e5 := @Nat.fib_add_two (a+4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  omega

lemma residues (a : ℕ) :
    (Nat.fib a % 4 = 0 ∨ Nat.fib a % 4 = 2) ∧ a % 3 = 0 ∨
    Nat.fib a % 4 = 1 ∧ (a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 5) ∨
    Nat.fib a % 4 = 3 ∧ a % 6 = 4 := by
  have e : Nat.fib a % 4 = Nat.fib (a % 6) % 4 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases h : a < 6
      · rw [Nat.mod_eq_of_lt h]
      obtain ⟨r, rfl⟩ : ∃ r, a = r+6 := ⟨a-6, by omega⟩
      rw [periodic, ih r (by omega), show (r+6)%6=r%6 by omega]
  have h : a%6 < 6 := by omega
  rw [e]
  generalize hv : a % 6 = v at *
  interval_cases v <;> norm_num [Nat.fib] <;> omega

lemma modFour {x y z m : ℕ} (hm : m%2 = 0) (he : m^2=x*y*z+1) :
    x % 4 * (y % 4) * (z % 4) % 4 = 3 := by
  obtain ⟨a, ha⟩ : ∃ a, m = 2*a := ⟨m/2,by omega⟩
  have h : m^2=4*a^2 := by rw [ha]; ring
  have e : x*y*z % 4 = 3 := by omega
  simpa only [Nat.mul_mod, Nat.mod_mod] using e

/-- Triples missing the value 5. Indices divisible by 3 are excluded. -/
def H1 : Prop :=
  ∀ m i j k : ℕ, m%2 = 0 → m ≠ 14 →
    1 < Nat.fib i → Nat.fib i < Nat.fib j → Nat.fib j < Nat.fib k →
    Nat.fib i ≠ 5 → Nat.fib j ≠ 5 → Nat.fib k ≠ 5 →
    i%3 ≠ 0 → j%3 ≠ 0 → k%3 ≠ 0 →
    m^2 = Nat.fib i * Nat.fib j * Nat.fib k + 1 → ∃ n, m = lucas n

/-- A factor 5 and mixed parity. -/
def H2 : Prop :=
  ∀ m j k : ℕ, m%2 = 0 → m ≠ 14 → 3 ≤ j → j < k →
    Nat.fib j ≠ 5 → Nat.fib k ≠ 5 →
    ((j%6 = 4 ∧ (k%6 = 1 ∨ k%6 = 5)) ∨ ((j%6 = 1 ∨ j%6 = 5) ∧ k%6 = 4)) →
    m^2 = 5 * Nat.fib j * Nat.fib k + 1 → ∃ n, m = lucas n

/-- A factor 5 and two even indices with ratio greater than seven. -/
def H3 : Prop :=
  ∀ m j k : ℕ, m%2 = 0 → m ≠ 14 → 3 ≤ j → 7*j < k →
    ((j%6 = 4 ∧ k%6 = 2) ∨ (j%6 = 2 ∧ k%6 = 4)) →
    m^2 = 5 * Nat.fib j * Nat.fib k + 1 → ∃ n, m = lucas n

lemma restrictTwo {m j k : ℕ} (hm : m%2 = 0)
    (he : m^2 = 5 * Nat.fib j * Nat.fib k + 1) :
    (j%6 = 4 ∧ (k%6 = 1 ∨ k%6 = 2 ∨ k%6 = 5)) ∨
    ((j%6 = 1 ∨ j%6 = 2 ∨ j%6 = 5) ∧ k%6 = 4) := by
  have r := modFour hm he
  rcases residues j with ⟨h|h,_⟩|⟨h,s⟩|⟨h,s⟩ <;>
    rcases residues k with ⟨g|g,_⟩|⟨g,t⟩|⟨g,t⟩ <;>
    rw [h,g] at r <;> first | (exfalso; exact absurd r (by decide)) | omega

lemma overTwo {m j k : ℕ} (h2 : H2) (h3 : H3) (hm : m%2 = 0) (hx : m ≠ 14)
    (hj : 1 < Nat.fib j) (ho : Nat.fib j < Nat.fib k)
    (nj : Nat.fib j ≠ 5) (nk : Nat.fib k ≠ 5)
    (he : m^2 = 5 * Nat.fib j * Nat.fib k + 1) : ∃ n, m = lucas n := by
  have j3 : 3 ≤ j := by
    by_contra! h
    interval_cases j <;> revert hj <;> decide
  have jk : j < k := by
    by_contra! h
    exact ho.not_ge (Nat.fib_mono h)
  have t := restrictTwo hm he
  by_cases hp : j%2 = k%2
  · by_cases hb : k ≤ 7*j
    · obtain ⟨d, rfl⟩ : ∃ d, k = j+2*d := ⟨(k-j)/2, by omega⟩
      exact ⟨j+d, (classify j3 (by omega) he).1⟩
    exact h3 m j k hm hx j3 (by omega) (by omega) he
  exact h2 m j k hm hx j3 jk nj nk (by omega) he

lemma notThird {a : ℕ} (h : Odd (Nat.fib a)) : a%3 ≠ 0 := by
  rw [Nat.odd_iff] at h
  rcases residues a with s|s|s <;> omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a242103_R1.H1 := by
  intro h1 h2 h3 m hm ht hex
  obtain ⟨hpos,i,j,k,hi,hij,hjk,he⟩ := ht
  have hx : m ≠ 14 := by
    rintro rfl
    exact hex (by decide)
  have hh : m^2 = Nat.fib i * Nat.fib j * Nat.fib k + 1 := by
    have : 1 ≤ m^2 := Nat.one_le_pow _ _ hpos
    omega
  by_cases a : Nat.fib i = 5
  · rw [a] at hh
    exact overTwo h2 h3 hm hx (by omega) hjk (by omega) (by omega) hh
  by_cases b : Nat.fib j = 5
  · rw [b, mul_comm (Nat.fib i)] at hh
    exact overTwo h2 h3 hm hx hi (by omega) a (by omega) hh
  by_cases c : Nat.fib k = 5
  · rw [c, mul_comm _ 5, ← mul_assoc] at hh
    exact overTwo h2 h3 hm hx hi hij a b hh
  have ht : Odd (Nat.fib i * Nat.fib j * Nat.fib k) := by
    rw [Nat.odd_iff]
    have e : m^2 % 2 = 0 := by rw [Nat.pow_mod, hm]
    omega
  rw [Nat.odd_mul, Nat.odd_mul] at ht
  exact h1 m i j k hm hx hi hij hjk a b c
    (notThird ht.1.1) (notThird ht.1.2) (notThird ht.2) hh

end OMA.R_oeis_a242103_R1_H1_R1
