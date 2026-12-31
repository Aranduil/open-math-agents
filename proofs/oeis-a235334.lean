import OMAStatements.S_oeis_a235334

-- Formalized with ChatGPT. The mathematical source is cited below.
/-!
# OEIS A235334 — integers whose complementary divisors always sum to a square

Direct Lean formalization of the argument of Hyeyoon Jang, manuscript v0.2.0.
Manuscript: https://doi.org/10.5281/zenodo.25694259
The proof below is self-contained over Mathlib. Intermediate estimates are
specialized to the configurations where they are used. The 4×4 determinant
is expanded as a polynomial. No integration is used.

* `A235334.Six.determinantBound` gives the bound of Appendix A.
* `A235334.manuscript` gives the theorem in the paper.
* `A235334.conjecture` gives the original conjecture for n > 3.
* `A235334.classification` gives both directions for every positive n.
-/

namespace A235334

-- §1. The two complementary pairs 1,n and T-1,T+1 fix the shape.
theorem normalForm (n : ℕ) (hn : 3 < n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b=n → IsSquare (a+b)) :
    ∃ t : ℕ, 2 ≤ t ∧ n+1=4*t^4 ∧ n=(2*t^2-1)*(2*t^2+1) := by
  obtain ⟨T,eT⟩ := hP 1 n (by decide) (by omega) (one_mul _)
  have ht : 2 ≤ T := by nlinarith
  have hgap : T-1+1=T := by omega
  have hprod : (T-1)*(T+1)=n := by nlinarith
  obtain ⟨r,hr⟩ := hP (T-1) (T+1) (by omega) (by omega) hprod
  have hd : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow (n:=2) (by rw [pow_two]; omega)
  obtain ⟨t,rfl⟩ := hd
  have hshape : T = 2*t^2 := by nlinarith
  have hl : 2 ≤ t := by
    by_contra! hb
    interval_cases t <;> norm_num at hshape <;> subst T <;> omega
  refine ⟨t,hl,?_,?_⟩
  · rw [Nat.add_comm n, eT, hshape]; ring
  · rw [←hshape]; exact hprod.symm

-- Cancel the common p from a square which is a multiple of p.
theorem cancelSquare (p x : ℕ) (hp : p.Prime) (hs : IsSquare (p*x)) : p ∣ x := by
  obtain ⟨k,hk⟩ := hs
  have hpk : p ∣ k :=
    hp.dvd_of_dvd_pow (n:=2) (by rw [pow_two,←hk]; exact dvd_mul_right _ _)
  obtain ⟨j,rfl⟩ := hpk
  refine ⟨j*j, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  rw [hk]; ring

theorem squareResidueThree (r : ℕ) : r*r%3 = 0 ∨ r*r%3 = 1 := by
  have h : ∀ k : Fin 3, k.val*k.val%3 = 0 ∨ k.val*k.val%3 = 1 := by decide
  rw [Nat.mul_mod]
  exact h ⟨r%3,by omega⟩

-- If p² | M and G = M ± 2 then G² is both 1 and 4 mod p.
theorem sideSquarefree (M G : ℕ) (hm : 0 < M) (hg : 0 < G)
    (gap : M+2=G ∨ G+2=M)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b=M*G → IsSquare (a+b)) :
    Squarefree M := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  obtain ⟨v,he⟩ := hd
  have hv : 0 < v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at he
    omega
  have hp0 := hp.pos
  have a : p ∣ 1+v*G := by
    apply cancelSquare p _ hp
    rw [mul_add,mul_one]
    exact hP _ _ hp0 (by positivity) (by rw [he]; ring)
  have b : p ∣ v+G := by
    apply cancelSquare p _ hp
    rw [mul_add]
    exact hP _ _ (by positivity) (by positivity) (by rw [he]; ring)
  have hp3 : p=3 := by
    have a' := (ZMod.natCast_eq_zero_iff (1+v*G) p).mpr a
    have b' := (ZMod.natCast_eq_zero_iff (v+G) p).mpr b
    have m' := (ZMod.natCast_eq_zero_iff M p).mpr (show p ∣ M from ⟨p*v,by rw [he]; ring⟩)
    push_cast at a' b'
    have g1 : (G : ZMod p)^2 = 1 := by linear_combination (G:ZMod p)*b' - a'
    have g4 : (G : ZMod p)^2 = 4 := by
      rcases gap with h|h
      · rw [←h]; push_cast; rw [m']; ring
      · rw [←h] at m'; push_cast at m'
        linear_combination ((G:ZMod p)-2)*m'
    have hdiv : p ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff 3 p).mp
      push_cast
      linear_combination g1 - g4
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
  subst p
  obtain ⟨r,hr⟩ := hP 9 (v*G) (by decide) (by positivity) (by rw [he]; ring)
  have := squareResidueThree r
  omega

theorem shapeSquarefree (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1))
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b=n → IsSquare (a+b)) : Squarefree n := by
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht4 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 0 < m := by dsimp [m]; omega
  have hg : 0 < g := by dsimp [g]; omega
  have gap : m+2=g := by dsimp [m,g]; omega
  change n=m*g at hn
  rw [hn] at hP ⊢
  refine Nat.squarefree_mul_iff.mpr ⟨?_,sideSquarefree m g hm hg (Or.inl gap) hP,?_⟩
  · rw [←gap, Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr (by exact ⟨t^2-1,by dsimp [m]; omega⟩)
  · rw [Nat.mul_comm m g] at hP
    exact sideSquarefree g m hg hm (Or.inr gap) hP

end A235334

namespace A235334

-- §1. If 3 divides n, each other prime is 1 modulo 3.
-- Exclude 7 using the pair (3, n/3), and 13 using the two factors of n.
theorem localThree (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (h3 : 3 ∣ n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j)) :
    ∀ p : ℕ, p.Prime → p ∣ n → p=3 ∨ (19 ≤ p ∧ p % 3 = 1) := by
  have ht4 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hn0 : 0 < n := by rw [hn]; exact Nat.mul_pos (by omega) (by omega)
  intro p hp hpn
  by_cases he : p=3
  · exact Or.inl he
  have hnp : ¬ 3 ∣ p := fun hd =>
    he ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hres : p % 3 = 1 := by
    obtain ⟨k,hk⟩ := hpn
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hn0 : 0 < p*k)
    obtain ⟨r,hr⟩ := hP p k hp.pos hk0 hk.symm
    have hk3 := (Nat.prime_three.dvd_mul.mp (hk ▸ h3 : 3 ∣ p*k)).resolve_left hnp
    have sq : r*r%3 = 0 ∨ r*r%3 = 1 := by
      have h : ∀ i : Fin 3, i.val*i.val%3 = 0 ∨ i.val*i.val%3 = 1 := by decide
      rw [Nat.mul_mod]
      exact h ⟨r%3,by omega⟩
    omega
  have h7 : p ≠ 7 := by
    rintro rfl
    obtain ⟨k,hk⟩ := h3
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hn0 : 0 < 3*k)
    obtain ⟨r,hr⟩ := hP 3 k (by decide) hk0 hk.symm
    have hk7 := (hp.dvd_mul.mp (hk ▸ hpn : 7 ∣ 3*k)).resolve_left (by decide)
    have sq : r*r%7 ≠ 3 := by
      have h : ∀ i : Fin 7, i.val*i.val%7 ≠ 3 := by decide
      rw [Nat.mul_mod]
      exact h ⟨r%7,by omega⟩
    omega
  have h13 : p ≠ 13 := by
    rintro rfl
    have sq : t^2%13 ≠ 6 ∧ t^2%13 ≠ 7 := by
      have h : ∀ i : Fin 13, i.val*i.val%13 ≠ 6 ∧ i.val*i.val%13 ≠ 7 := by decide
      rw [pow_two,Nat.mul_mod]
      exact h ⟨t%13,by omega⟩
    rw [hn] at hpn
    rcases hp.dvd_mul.mp hpn with h|h <;> omega
  refine Or.inr ⟨?_, hres⟩
  by_contra! hlt
  have small : ∀ i : Fin 19, i.val.Prime → i.val % 3 = 1 → i.val = 7 ∨ i.val = 13 := by decide
  exact (small ⟨p,hlt⟩ hp hres).elim h7 h13

end A235334

namespace A235334

-- §9. Three primes and the four blocks 1,a,b,c.
theorem threeBlockBound (a b c Q : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hlo : a*b ≤ c+2) (hhi : c ≤ a*b+2)
    (hQ : Q^2 = (a+b*c)*(b+a*c)*(c+a*b)) :
    Q < 2*(a*b*c) := by
  have hab : 9 ≤ a*b := Nat.mul_le_mul ha hb
  have hac : a ≤ c := by
    have h : a*3 ≤ a*b := Nat.mul_le_mul_left a hb
    omega
  have hbc : b ≤ c := by
    have h : 3*b ≤ a*b := Nat.mul_le_mul_right b ha
    omega
  have h₁ : 3*(a+b*c) ≤ 4*(b*c) := by
    have h : 3*c ≤ b*c := Nat.mul_le_mul_right c hb
    omega
  have h₂ : 3*(b+a*c) ≤ 4*(a*c) := by
    have h : 3*c ≤ a*c := Nat.mul_le_mul_right c ha
    omega
  have h₃ : 9*(c+a*b) ≤ 20*(a*b) := by omega
  have bound : 81*Q^2 ≤ 320*(a*b*c)^2 := by
    calc
      81*Q^2 = (3*(a+b*c))*(3*(b+a*c))*(9*(c+a*b)) := by rw [hQ]; ring
      _ ≤ (4*(b*c))*(4*(a*c))*(20*(a*b)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
      _ = 320*(a*b*c)^2 := by ring
  have hc : 0 < c := by omega
  have hab0 : 0 < a*b := by omega
  have hpos : 0 < (a*b*c)^2 := pow_pos (Nat.mul_pos hab0 hc) 2
  by_contra h
  have hge : 2*(a*b*c) ≤ Q := le_of_not_gt h
  have hsq : 4*(a*b*c)^2 ≤ Q^2 := by
    calc
      4*(a*b*c)^2 = (2*(a*b*c))*(2*(a*b*c)) := by ring
      _ ≤ Q*Q := Nat.mul_le_mul hge hge
      _ = Q^2 := by ring
  omega

theorem threeNormIdentity (a b c A B C : ℤ)
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) (hC : C = 1 ∨ C = -1) :
    (a+b*c)*(b+a*c)*(c+a*b) =
      ((-A*B*C)*a*b*c + A*b*c + B*a*c + C*a*b)^2 +
      (a*b*c)*(-A*B*C + A*a + B*b + C*c)^2 := by
  rcases hA with rfl | rfl <;>
    rcases hB with rfl | rfl <;>
    rcases hC with rfl | rfl <;> ring

theorem threeSignedGap (a b c : ℤ) (ha : 3 ≤ a) (hb : 5 ≤ b)
    (hlo : a*b ≤ c+2) : 1+a+b < c := by
  nlinarith only [ha, hb, hlo, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem threeSignedNonzero (a b c A B C : ℤ)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hgap : 1+a+b < c)
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) (hC : C = 1 ∨ C = -1) :
    -A*B*C + A*a + B*b + C*c ≠ 0 := by
  rcases hA with rfl | rfl <;>
    rcases hB with rfl | rfl <;>
    rcases hC with rfl | rfl <;>
    simp only [neg_neg, neg_mul, mul_neg, one_mul, mul_one] <;> omega

theorem threeNormBounds (Q R : ℤ) (hq : 0 ≤ Q) (hsq : R^2 ≤ Q^2) :
    0 ≤ Q+R ∧ Q+R ≤ 2*Q := by
  constructor
  · by_contra hbad
    have hs : 0 < -R-Q := by omega
    have ht : 0 < -R+Q := by omega
    nlinarith only [hsq, mul_pos hs ht]
  · by_contra hbad
    have hs : 0 < R-Q := by omega
    have ht : 0 < R+Q := by omega
    nlinarith only [hsq, mul_pos hs ht]

theorem threeSmallMultiple (m x : ℤ) (hm : 0 < m) (hx : 0 ≤ x)
    (hlt : x < m) (hd : m ∣ x) : x = 0 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hle : k ≤ 0
  · have hmk := mul_nonpos_of_nonneg_of_nonpos hm.le hle
    omega
  · have hmk := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hm.le
    rw [mul_one] at hmk
    omega

theorem threeNormForcesZero (n Q R S : ℤ) (hn : 0 < n) (hq : 0 ≤ Q)
    (h : Q^2 = R^2+n*S^2) (hsmall : Q < 2*n) (hd : 4*n ∣ Q+R) :
    S = 0 := by
  have hsq : R^2 ≤ Q^2 := by
    rw [h]
    exact le_add_of_nonneg_right (mul_nonneg hn.le (sq_nonneg S))
  obtain ⟨lo, hi⟩ := threeNormBounds Q R hq hsq
  have hz := threeSmallMultiple (4*n) (Q+R) (by omega) lo (by omega) hd
  have hQR : Q = -R := by omega
  have heq : Q^2 = R^2 := by rw [hQR]; ring
  have hprod : n*S^2 = 0 := by linarith only [h, heq]
  have hs : S^2 = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hn)
  rw [pow_two] at hs
  exact (mul_eq_zero.mp hs).elim id id

theorem threeSignedContradiction (a b c Q A B C : ℤ)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hlo : a*b ≤ c+2) (_hhi : c ≤ a*b+2)
    (hq : 0 ≤ Q) (hQ : Q^2 = (a+b*c)*(b+a*c)*(c+a*b))
    (hsmall : Q < 2*(a*b*c))
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) (hC : C = 1 ∨ C = -1)
    (hd : 4*(a*b*c) ∣ Q + ((-A*B*C)*a*b*c + A*b*c + B*a*c + C*a*b)) :
    False := by
  have hgap := threeSignedGap a b c ha hb hlo
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hn : 0 < a*b*c := mul_pos (mul_pos ha0 hb0) hc0
  have hid := hQ.trans (threeNormIdentity a b c A B C hA hB hC)
  have hz := threeNormForcesZero (a*b*c) Q
    ((-A*B*C)*a*b*c + A*b*c + B*a*c + C*a*b)
    (-A*B*C + A*a + B*b + C*c) hn hq hid hsmall hd
  exact threeSignedNonzero a b c A B C ha hb hgap hA hB hC hz

theorem oddTriple (r s u : ℤ) (hr : Odd r) (hs : Odd s) (hu : Odd u) :
    4 ∣ r + s + u + r*s*u := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hs
  obtain ⟨k, hk⟩ := hu
  refine ⟨1+i+j+k+i*j+i*k+j*k+2*i*j*k, ?_⟩
  rw [hi, hj, hk]
  ring

theorem oddSign (A : ℤ) (hA : A = 1 ∨ A = -1) : Odd A := by
  rcases hA with h | h
  · exact ⟨0, by omega⟩
  · exact ⟨-1, by omega⟩

theorem tripleFourR (a b c A B C : ℤ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hf : 4 ∣ a*b*c+1)
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) (hC : C = 1 ∨ C = -1) :
    4 ∣ (-A*B*C)*a*b*c + A*b*c + B*a*c + C*a*b := by
  have h := oddTriple (A*b*c) (B*a*c) (C*a*b)
    (((oddSign A hA).mul hb).mul hc)
    (((oddSign B hB).mul ha).mul hc)
    (((oddSign C hC).mul ha).mul hb)
  have iden : (-A*B*C)*a*b*c + A*b*c + B*a*c + C*a*b =
      (A*b*c+B*a*c+C*a*b+(A*b*c)*(B*a*c)*(C*a*b)) -
      A*B*C*(a*b*c)*(a*b*c+1) := by ring
  rw [iden]
  exact dvd_sub h (dvd_mul_of_dvd_right hf _)

theorem primeOddInt (a : ℕ) (ha : a.Prime) (hlt : 3 ≤ a) : Odd (a : ℤ) := by
  obtain ⟨i, hi⟩ := ha.odd_of_ne_two (by omega)
  exact ⟨(i : ℤ), by exact_mod_cast hi⟩

theorem evenPairRoot (a b c x : ℕ) (ha : Odd (a : ℤ)) (hb : Odd (b : ℤ))
    (hc : Odd (c : ℤ)) (hx : x^2 = a+b*c) : (2 : ℤ) ∣ (x : ℤ) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb.mul hc
  have hxz : (x : ℤ)^2 = (a : ℤ) + (b : ℤ)*c := by exact_mod_cast hx
  have he : (2 : ℤ) ∣ (x : ℤ)^2 := by
    rw [hxz, hi, hj]
    exact ⟨i+j+1, by ring⟩
  have he' : 2 ∣ x^2 := by exact_mod_cast he
  have ht : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow he'
  exact_mod_cast ht

theorem fourShape (t n : ℕ) (ht : 2 ≤ t)
    (hn : n = (2*t^2-1)*(2*t^2+1)) : (4 : ℤ) ∣ (n : ℤ)+1 := by
  have ht4 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have ht2 : 1 ≤ 2*t^2 := by omega
  have hpred : ((2*t^2-1 : ℕ) : ℤ) = 2*(t : ℤ)^2-1 := by
    rw [Nat.cast_sub ht2]
    norm_num
  rw [hn, Nat.cast_mul, hpred]
  push_cast
  exact ⟨(t : ℤ)^4, by ring⟩

theorem fourTimes (n v : ℤ) (hf : 4 ∣ n+1) (hv : 4 ∣ v) (hn : n ∣ v) :
    4*n ∣ v := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hv
  obtain ⟨k, hk⟩ := hn
  refine ⟨i*k-j, ?_⟩
  calc
    v = (n+1)*v - n*v := by ring
    _ = (4*i)*(n*k) - n*(4*j) := by rw [hi, ← hk, ← hj]
    _ = 4*n*(i*k-j) := by ring

theorem signFromSquare (p : ℕ) (Q d : ℤ) (hp : p.Prime)
    (h : (p : ℤ) ∣ Q^2 - d^2) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (p : ℤ) ∣ Q + s*d := by
  have hprod : (p : ℤ) ∣ (Q-d)*(Q+d) := by
    rw [show (Q-d)*(Q+d) = Q^2-d^2 by ring]
    exact h
  rw [Int.natCast_dvd, Int.natAbs_mul] at hprod
  rcases hp.dvd_mul.mp hprod with hm | hp'
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [show Q + (-1)*d = Q-d by ring, Int.natCast_dvd]
    exact hm
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mul, Int.natCast_dvd]
    exact hp'

theorem signAtFactor (p : ℕ) (b c Q : ℤ) (hp : p.Prime)
    (hQ : Q^2 = (↑p+b*c)*(b+↑p*c)*(c+↑p*b)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (p : ℤ) ∣ Q + s*(b*c) := by
  apply signFromSquare p Q (b*c) hp
  refine ⟨(b+↑p*c)*(c+↑p*b) + b*c*(b^2+c^2+↑p*b*c), ?_⟩
  rw [hQ]
  ring

theorem mergeThreeDivisors (a b c : ℕ) (M : ℤ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : (a : ℤ) ∣ M) (h₂ : (b : ℤ) ∣ M) (h₃ : (c : ℤ) ∣ M) :
    (↑a*↑b*↑c : ℤ) ∣ M := by
  have hAB : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hab
  have hCA : ¬ c ∣ a := hc.coprime_iff_not_dvd.mp ((Nat.coprime_primes ha hc).mpr hac).symm
  have hCB : ¬ c ∣ b := hc.coprime_iff_not_dvd.mp ((Nat.coprime_primes hb hc).mpr hbc).symm
  have hCAB : Nat.Coprime c (a*b) :=
    hc.coprime_iff_not_dvd.mpr (hc.not_dvd_mul hCA hCB)
  have hABM : a*b ∣ M.natAbs :=
    hAB.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂)
  have hM : a*b*c ∣ M.natAbs :=
    hCAB.symm.mul_dvd_of_dvd_of_dvd hABM (Int.natCast_dvd.mp h₃)
  have hcast : ((a*b*c : ℕ) : ℤ) ∣ M := Int.natCast_dvd.mpr hM
  simpa only [Nat.cast_mul] using hcast

theorem mergeSignedTerms (a b c : ℕ) (Q T A B C : ℤ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : (a : ℤ) ∣ Q + A*(↑b*↑c)) (h₂ : (b : ℤ) ∣ Q + B*(↑a*↑c))
    (h₃ : (c : ℤ) ∣ Q + C*(↑a*↑b)) :
    (↑a*↑b*↑c : ℤ) ∣ Q + (T*↑a*↑b*↑c + A*↑b*↑c + B*↑a*↑c + C*↑a*↑b) := by
  refine mergeThreeDivisors a b c _ ha hb hc hab hac hbc ?_ ?_ ?_
  · obtain ⟨k, hk⟩ := h₁
    refine ⟨k + T*↑b*↑c + B*↑c + C*↑b, ?_⟩
    linear_combination hk
  · obtain ⟨k, hk⟩ := h₂
    refine ⟨k + T*↑a*↑c + A*↑c + C*↑a, ?_⟩
    linear_combination hk
  · obtain ⟨k, hk⟩ := h₃
    refine ⟨k + T*↑a*↑b + A*↑b + B*↑a, ?_⟩
    linear_combination hk

theorem chooseThreeSigns (a b c x y z : ℕ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x^2 = a+b*c) (hy : y^2 = b+a*c) (hz : z^2 = c+a*b) :
    ∃ A B C : ℤ, (A = 1 ∨ A = -1) ∧ (B = 1 ∨ B = -1) ∧ (C = 1 ∨ C = -1) ∧
      (↑a*↑b*↑c : ℤ) ∣ (↑(x*y*z) : ℤ) +
        ((-A*B*C)*↑a*↑b*↑c + A*↑b*↑c + B*↑a*↑c + C*↑a*↑b) := by
  have hNat : (x*y*z)^2 = (a+b*c)*(b+a*c)*(c+a*b) := by
    simp only [mul_pow, hx, hy, hz]
  have hQ : (↑(x*y*z) : ℤ)^2 = (↑a+↑b*↑c)*(↑b+↑a*↑c)*(↑c+↑a*↑b) := by
    exact_mod_cast hNat
  obtain ⟨A, hA, h₁⟩ := signAtFactor a ↑b ↑c ↑(x*y*z) ha hQ
  obtain ⟨B, hB, h₂⟩ := signAtFactor b ↑a ↑c ↑(x*y*z) hb (by rw [hQ]; ring)
  obtain ⟨C, hC, h₃⟩ := signAtFactor c ↑a ↑b ↑(x*y*z) hc (by rw [hQ]; ring)
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  exact mergeSignedTerms a b c ↑(x*y*z) (-A*B*C) A B C ha hb hc hab hac hbc h₁ h₂ h₃

theorem cardSplit (m g : ℕ) (hm : 1 < m) (hg : 1 < g)
    (hs : Squarefree (m*g)) (hc : (m*g).primeFactors.card = 3) :
    (m.primeFactors.card = 2 ∧ g.primeFactors.card = 1) ∨
    (g.primeFactors.card = 2 ∧ m.primeFactors.card = 1) := by
  have hcop := Nat.coprime_of_squarefree_mul hs
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hc
  have hmpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hgpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hg)
  omega

theorem distinctFactors (m : ℕ) (hs : Squarefree m) (ho : ¬ 2 ∣ m)
    (hc : m.primeFactors.card = 2) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ 3 ≤ a ∧ 5 ≤ b ∧
      a ∈ m.primeFactors ∧ b ∈ m.primeFactors ∧ m = a*b := by
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hc
  have hx : x ∈ m.primeFactors := by simp [hset]
  have hy : y ∈ m.primeFactors := by simp [hset]
  have px := Nat.prime_of_mem_primeFactors hx
  have py := Nat.prime_of_mem_primeFactors hy
  have hx2 := px.two_le
  have hy2 := py.two_le
  have ox : ¬ 2 ∣ x := fun hd => ho (dvd_trans hd (Nat.dvd_of_mem_primeFactors hx))
  have oy : ¬ 2 ∣ y := fun hd => ho (dvd_trans hd (Nat.dvd_of_mem_primeFactors hy))
  have hprod : m = x*y := by
    have h := Nat.prod_primeFactors_of_squarefree hs
    rw [hset, Finset.prod_pair hxy] at h
    exact h.symm
  by_cases hlt : x < y
  · exact ⟨x, y, px, py, hxy, by omega, by omega, hx, hy, hprod⟩
  · exact ⟨y, x, py, px, Ne.symm hxy, by omega, by omega, hy, hx,
      hprod.trans (Nat.mul_comm x y)⟩

theorem factorSide (m g : ℕ) (hs : Squarefree (m*g)) (ho : ¬ 2 ∣ m)
    (hm : m.primeFactors.card = 2) (hg : g.primeFactors.card = 1) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      3 ≤ a ∧ 5 ≤ b ∧ m = a*b ∧ g = c := by
  obtain ⟨hcop, sm, sg⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨a, b, pa, pb, hab, ha3, hb5, ha, hb, hprod⟩ := distinctFactors m sm ho hm
  obtain ⟨c, hset⟩ := Finset.card_eq_one.mp hg
  have hc : c ∈ g.primeFactors := by simp [hset]
  have hgc : g = c := by
    have h := Nat.prod_primeFactors_of_squarefree sg
    rw [hset, Finset.prod_singleton] at h
    exact h.symm
  have hac : a ≠ c := by
    intro he
    rw [he] at ha
    exact Finset.disjoint_left.mp hcop.disjoint_primeFactors ha hc
  have hbc : b ≠ c := by
    intro he
    rw [he] at hb
    exact Finset.disjoint_left.mp hcop.disjoint_primeFactors hb hc
  exact ⟨a, b, c, pa, pb, Nat.prime_of_mem_primeFactors hc, hab, hac, hbc,
    ha3, hb5, hprod, hgc⟩

theorem threePrimeLayout (t n : ℕ) (ht : 2 ≤ t)
    (hn : n = (2*t^2-1)*(2*t^2+1)) (hsq : Squarefree n)
    (hcard : n.primeFactors.card = 3) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      3 ≤ a ∧ 5 ≤ b ∧ n = a*b*c ∧ a*b ≤ c+2 ∧ c ≤ a*b+2 := by
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 1 < m := by dsimp [m]; omega
  have hg : 1 < g := by dsimp [g]; omega
  have hgap : m + 2 = g := by dsimp [m, g]; omega
  have om : ¬ 2 ∣ m := by dsimp [m]; omega
  have og : ¬ 2 ∣ g := by dsimp [g]; omega
  change n = m*g at hn
  rw [hn] at hsq hcard
  rcases cardSplit m g hm hg hsq hcard with ⟨hm2, hg1⟩ | ⟨hg2, hm1⟩
  · obtain ⟨a,b,c,pa,pb,pc,hab,hac,hbc,ha,hb,hmab,hgc⟩ :=
      factorSide m g hsq om hm2 hg1
    exact ⟨a,b,c,pa,pb,pc,hab,hac,hbc,ha,hb,by rw [hn, hmab, hgc],by omega,by omega⟩
  · have hrev : Squarefree (g*m) := by rw [Nat.mul_comm g m]; exact hsq
    obtain ⟨a,b,c,pa,pb,pc,hab,hac,hbc,ha,hb,hgab,hmc⟩ :=
      factorSide g m hrev og hg2 hm1
    exact ⟨a,b,c,pa,pb,pc,hab,hac,hbc,ha,hb,
      by rw [hn, Nat.mul_comm m g, hgab, hmc],by omega,by omega⟩

theorem obtainThreeRoots (n a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : n = a*b*c)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = n → IsSquare (u+v)) :
    ∃ x y z : ℕ, x^2 = a+b*c ∧ y^2 = b+a*c ∧ z^2 = c+a*b := by
  obtain ⟨x, hx⟩ := hP a (b*c) ha (Nat.mul_pos hb hc) (by rw [hn]; ring)
  obtain ⟨y, hy⟩ := hP b (a*c) hb (Nat.mul_pos ha hc) (by rw [hn]; ring)
  obtain ⟨z, hz⟩ := hP c (a*b) hc (Nat.mul_pos ha hb) (by rw [hn]; ring)
  refine ⟨x,y,z,?_,?_,?_⟩
  · rw [pow_two]; exact hx.symm
  · rw [pow_two]; exact hy.symm
  · rw [pow_two]; exact hz.symm

theorem combineFourTriple (a b c x y z : ℕ) (A B C : ℤ)
    (oa : Odd (a : ℤ)) (ob : Odd (b : ℤ)) (oc : Odd (c : ℤ))
    (hf : (4 : ℤ) ∣ (a : ℤ)*b*c+1)
    (hx : x^2 = a+b*c) (hy : y^2 = b+a*c)
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) (hC : C = 1 ∨ C = -1)
    (hd : (↑a*↑b*↑c : ℤ) ∣ (↑(x*y*z) : ℤ) +
      ((-A*B*C)*↑a*↑b*↑c + A*↑b*↑c + B*↑a*↑c + C*↑a*↑b)) :
    4*(↑a*↑b*↑c : ℤ) ∣ (↑(x*y*z) : ℤ) +
      ((-A*B*C)*↑a*↑b*↑c + A*↑b*↑c + B*↑a*↑c + C*↑a*↑b) := by
  obtain ⟨i, hi⟩ := evenPairRoot a b c x oa ob oc hx
  obtain ⟨j, hj⟩ := evenPairRoot b a c y ob oa oc hy
  have hq : (4 : ℤ) ∣ (↑(x*y*z) : ℤ) := by
    refine ⟨i*j*(z : ℤ), ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, hi, hj]
    ring
  exact fourTimes _ _ hf (dvd_add hq (tripleFourR _ _ _ A B C oa ob oc hf hA hB hC)) hd

theorem threePrimeCore (a b c x y z : ℕ)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : 3 ≤ a) (hb : 5 ≤ b)
    (hlo : a*b ≤ c+2) (hhi : c ≤ a*b+2)
    (hf : (4 : ℤ) ∣ (a : ℤ)*b*c+1)
    (hx : x^2 = a+b*c) (hy : y^2 = b+a*c) (hz : z^2 = c+a*b) : False := by
  obtain ⟨A,B,C,hA,hB,hC,hd⟩ :=
    chooseThreeSigns a b c x y z pa pb pc hab hac hbc hx hy hz
  have hc : 3 ≤ c := by
    have h : 15 ≤ a*b := Nat.mul_le_mul ha hb
    omega
  have hd4 := combineFourTriple a b c x y z A B C
    (primeOddInt a pa ha) (primeOddInt b pb (by omega)) (primeOddInt c pc hc)
    hf hx hy hA hB hC hd
  have hQ : (x*y*z)^2 = (a+b*c)*(b+a*c)*(c+a*b) := by
    simp only [mul_pow, hx, hy, hz]
  have hsmall := threeBlockBound a b c (x*y*z) ha (by omega) hlo hhi hQ
  exact threeSignedContradiction (a : ℤ) (b : ℤ) (c : ℤ) ((x*y*z : ℕ) : ℤ) A B C
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hlo)
    (by exact_mod_cast hhi) (by positivity) (by exact_mod_cast hQ)
    (by exact_mod_cast hsmall) hA hB hC hd4

theorem noThreePrimeFactors (t n : ℕ) (ht : 2 ≤ t)
    (hn : n = (2*t^2-1)*(2*t^2+1)) (hsq : Squarefree n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b)) :
    n.primeFactors.card ≠ 3 := by
  intro hcard
  obtain ⟨a,b,c,pa,pb,pc,hab,hac,hbc,ha,hb,hnabc,hlo,hhi⟩ :=
    threePrimeLayout t n ht hn hsq hcard
  obtain ⟨x,y,z,hx,hy,hz⟩ := obtainThreeRoots n a b c pa.pos pb.pos pc.pos hnabc hP
  have hf := fourShape t n ht hn
  rw [hnabc, Nat.cast_mul, Nat.cast_mul] at hf
  exact threePrimeCore a b c x y z pa pb pc hab hac hbc ha hb hlo hhi hf hx hy hz

namespace Four

-- §2. Congruence and size bounds in a one-prime split.
theorem opChoose (G : ℕ) (W Y : ℤ) (hp : G.Prime)
    (h : (G : ℤ) ∣ W^2-Y^2) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ (G : ℤ) ∣ W-((G : ℤ)+δ)*Y := by
  have hf : (G : ℤ) ∣ (W-Y)*(W+Y) := by
    rw [show (W-Y)*(W+Y) = W^2-Y^2 by ring]
    exact h
  rw [Int.natCast_dvd, Int.natAbs_mul] at hf
  rcases hp.dvd_mul.mp hf with hm | hp'
  · have hd : (G : ℤ) ∣ W-Y := Int.natCast_dvd.mpr hm
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [show W-((G : ℤ)+1)*Y = (W-Y)-(G : ℤ)*Y by ring]
    exact dvd_sub hd (dvd_mul_right _ _)
  · have hd : (G : ℤ) ∣ W+Y := Int.natCast_dvd.mpr hp'
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [show W-((G : ℤ)+ -1)*Y = (W+Y)-(G : ℤ)*Y by ring]
    exact dvd_sub hd (dvd_mul_right _ _)

theorem opPolynomial (a b l G e δ W Y : ℤ) (hg : G = a*b*l+2*e)
    (hd : δ = 1 ∨ δ = -1)
    (hw : W^2 = (b+G*a*l)*(l+G*a*b)) (hy : Y^2 = b*l+G*a) :
    W^2-((G+δ)*Y)^2 =
      -G*(a*(b^2-1)*(l^2-1) + 2*(e+δ)*(G*a+b*l)) := by
  rw [hw, mul_pow (G+δ) Y, hy, hg]
  rcases hd with rfl | rfl <;> ring

theorem opBaseBounds (a b l : ℤ) (ha : 17 ≤ a) (hb : 17 ≤ b) (hl : 17 ≤ l) :
    0 < a*(b^2-1)*(l^2-1) ∧ a*(b^2-1)*(l^2-1) ≤ a*(b*l)^2 := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b^2-1 := by nlinarith only [hb, sq_nonneg (b-17)]
  have hl' : 0 < l^2-1 := by nlinarith only [hl, sq_nonneg (l-17)]
  refine ⟨mul_pos (mul_pos ha' hb') hl', ?_⟩
  rw [mul_pow b l, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by omega : b^2-1 ≤ b^2) ha'.le)
    (by omega : l^2-1 ≤ l^2) hl'.le (mul_nonneg ha'.le (sq_nonneg b))

theorem opNonzero (a b l G e δ : ℤ)
    (hn : ¬ a ∣ 4*(b*l)) (he : e = 1 ∨ e = -1) (hd : δ = 1 ∨ δ = -1)
    (hbase : 0 < a*(b^2-1)*(l^2-1)) (hpos : 0 < G*a+b*l) :
    a*(b^2-1)*(l^2-1) + 2*(e+δ)*(G*a+b*l) ≠ 0 := by
  intro hz
  by_cases hs : 0 ≤ 2*(e+δ)
  · exact (ne_of_gt (add_pos_of_pos_of_nonneg hbase (mul_nonneg hs hpos.le))) hz
  · have hsum : 2*(e+δ) = -4 := by omega
    rw [hsum] at hz
    apply hn
    refine ⟨(b^2-1)*(l^2-1)-4*G, ?_⟩
    linear_combination -hz

theorem opWLower (a b l G W : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hg : 0 < G)
    (hba : b ≤ a) (hla : l ≤ a) (hw : 0 ≤ W)
    (hw2 : W^2 = (b+G*a*l)*(l+G*a*b)) : G*(b*l) ≤ W := by
  have hm : b*l ≤ a*a := mul_le_mul hba hla hl.le ha.le
  have h1 : G*a*l ≤ b+G*a*l := by omega
  have h2 : G*a*b ≤ l+G*a*b := by omega
  have h3 : (G*(b*l))^2 ≤ W^2 := by
    calc
      (G*(b*l))^2 = G^2*(b*l)*(b*l) := by ring
      _ ≤ G^2*(b*l)*(a*a) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg G) (mul_pos hb hl).le)
      _ = (G*a*l)*(G*a*b) := by ring
      _ ≤ (b+G*a*l)*(l+G*a*b) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = W^2 := hw2.symm
  by_contra h
  have h4 : 0 < G*(b*l)-W := by omega
  have h5 : 0 < G*(b*l)+W := by omega
  nlinarith only [h3, mul_pos h4 h5]

theorem opYLower (a m G Y δ : ℤ)
    (ha : 17 ≤ a) (hm : 289 ≤ m) (hg : a*m ≤ G+2) (hd : -1 ≤ δ)
    (hy : 0 ≤ Y) (hy2 : Y^2 = m+G*a) :
    4*(G*a+m)+2*m < (G+δ)*Y := by
  have ha' : 0 < a := by omega
  have hm' : 0 < m := by omega
  have hgm : m ≤ G := by
    nlinarith only [hg, hm, mul_le_mul_of_nonneg_right ha hm'.le]
  have hga : 144*a < G := by
    nlinarith only [hg, ha, mul_le_mul_of_nonneg_left hm ha'.le]
  have hG : 0 < G := by omega
  have hyy : 12*a < Y := by
    by_contra h
    have hneg : 0 ≤ 12*a-Y := by omega
    have hpos : 0 ≤ 12*a+Y := by omega
    nlinarith only [hy2, hm, mul_nonneg hneg hpos, mul_lt_mul_of_pos_right hga ha']
  have hbig : 3*m ≤ G*a := by
    nlinarith only [hm, hgm, mul_le_mul_of_nonneg_left ha hG.le]
  have hhalf : G ≤ 2*(G+δ) := by omega
  nlinarith only [hbig, mul_lt_mul_of_pos_left hyy hG, mul_le_mul_of_nonneg_right hhalf hy]

theorem opBound (a m G W Y V e δ : ℤ)
    (hm : 0 < m) (hg : a*m ≤ G+2) (hp : 0 < G*a+m)
    (hw : G*m ≤ W) (hy : 4*(G*a+m)+2*m < (G+δ)*Y)
    (hv : 0 < V) (hu : V ≤ a*m^2)
    (he : e = 1 ∨ e = -1) (hd : δ = 1 ∨ δ = -1) :
    -(W+(G+δ)*Y) < V+2*(e+δ)*(G*a+m) ∧
    V+2*(e+δ)*(G*a+m) < W+(G+δ)*Y := by
  have hsum : V+4*(G*a+m) < W+(G+δ)*Y := by
    nlinarith only [hu, hw, hy, mul_le_mul_of_nonneg_right hg hm.le]
  have hlow : -4 ≤ 2*(e+δ) := by omega
  have hhigh : 2*(e+δ) ≤ 4 := by omega
  constructor
  · nlinarith only [hsum, hv, mul_le_mul_of_nonneg_right hlow hp.le]
  · nlinarith only [hsum, mul_le_mul_of_nonneg_right hhigh hp.le]

theorem opSmallMultiple (G W V R : ℤ) (hg : 0 < G)
    (hd : G ∣ W-V) (heq : W^2-V^2 = -G*R) (hne : R ≠ 0)
    (hb : -(W+V) < R ∧ R < W+V) : False := by
  obtain ⟨k, hk⟩ := hd
  have hcancel : G*(k*(W+V)) = G*(-R) := by
    calc
      G*(k*(W+V)) = (W-V)*(W+V) := by rw [hk]; ring
      _ = G*(-R) := by linear_combination heq
  have he : k*(W+V) = -R := mul_left_cancel₀ (ne_of_gt hg) hcancel
  have hpos : 0 ≤ W+V := by omega
  rcases lt_trichotomy k 0 with h | h | h
  · have h' : k ≤ -1 := by omega
    nlinarith only [he, hb.2, mul_le_mul_of_nonneg_right h' hpos]
  · rw [h, zero_mul] at he
    omega
  · have h' : 1 ≤ k := by omega
    nlinarith only [he, hb.1, mul_le_mul_of_nonneg_right h' hpos]

theorem opIntegerCase (a b l W Y e : ℤ) (G : ℕ)
    (ha : 17 ≤ a) (hb : 17 ≤ b) (hl : 17 ≤ l) (hba : b ≤ a) (hla : l ≤ a)
    (hn : ¬ a ∣ 4*(b*l)) (hp : G.Prime)
    (he : e = 1 ∨ e = -1) (hg : (G : ℤ) = a*b*l+2*e)
    (hw : 0 ≤ W) (hy : 0 ≤ Y)
    (hw2 : W^2 = (b+G*a*l)*(l+G*a*b)) (hy2 : Y^2 = b*l+G*a) : False := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hl' : 0 < l := by omega
  have hG : (0 : ℤ) < G := by exact_mod_cast hp.pos
  have hm : 289 ≤ b*l := mul_le_mul hb hl (by norm_num) hb'.le
  have hgj : a*(b*l) ≤ (G : ℤ)+2 := by rw [← mul_assoc]; omega
  have hpos : 0 < (G : ℤ)*a+b*l := add_pos (mul_pos hG ha') (mul_pos hb' hl')
  have hcong : (G : ℤ) ∣ W^2-Y^2 := by
    refine ⟨a*(b^2+l^2-1+G*a*b*l), ?_⟩
    rw [hw2, hy2]
    ring
  obtain ⟨δ, hd, hdiv⟩ := opChoose G W Y hp hcong
  obtain ⟨hv, hu⟩ := opBaseBounds a b l ha hb hl
  have hne := opNonzero a b l G e δ hn he hd hv hpos
  have hwl := opWLower a b l G W ha' hb' hl' hG hba hla hw hw2
  have hyl := opYLower a (b*l) G Y δ ha hm hgj (by omega) hy hy2
  have hbound := opBound a (b*l) G W Y (a*(b^2-1)*(l^2-1)) e δ
    (mul_pos hb' hl') hgj hpos hwl hyl hv hu he hd
  have hpoly := opPolynomial a b l G e δ W Y hg hd hw2 hy2
  exact opSmallMultiple G W (((G : ℤ)+δ)*Y) _ hG hdiv hpoly hne hbound

theorem oneSidePrime (a b l G : ℕ) (ha : 17 ≤ a) (hb : 17 ≤ b) (hl : 17 ≤ l)
    (hba : b ≤ a) (hla : l ≤ a) (pa : a.Prime) (hnd : ¬ a ∣ b*l)
    (hp : G.Prime) (hg : G = a*b*l+2 ∨ a*b*l = G+2)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = (a*b*l)*G → IsSquare (u+v)) :
    False := by
  have ha' := pa.pos
  have hb' : 0 < b := by omega
  have hl' : 0 < l := by omega
  have hgp := hp.pos
  obtain ⟨X, hx⟩ := hP b (G*a*l) hb' (by positivity) (by ring)
  obtain ⟨Z, hz⟩ := hP l (G*a*b) hl' (by positivity) (by ring)
  obtain ⟨Y, hy⟩ := hP (b*l) (G*a) (by positivity) (by positivity) (by ring)
  have hw2 : (X*Z)^2 = (b+G*a*l)*(l+G*a*b) := by
    rw [mul_pow, pow_two X, pow_two Z, hx, hz]
  have hy2 : Y^2 = b*l+G*a := by rw [pow_two]; exact hy.symm
  have hn : ¬ a ∣ 4*(b*l) := by
    intro hd
    rcases pa.dvd_mul.mp hd with h | h
    · have ht := Nat.le_of_dvd (by decide : 0 < 4) h
      omega
    · exact hnd h
  have hge : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (G : ℤ) = (a : ℤ)*b*l+2*e := by
    rcases hg with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [mul_one]
      exact_mod_cast h
    · have h' : (a : ℤ)*b*l = (G : ℤ)+2 := by exact_mod_cast h
      exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨e, he, h⟩ := hge
  exact opIntegerCase a b l ((X*Z : ℕ) : ℤ) Y e G
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hl)
    (by exact_mod_cast hba) (by exact_mod_cast hla) (by exact_mod_cast hn)
    hp he h (by positivity) (by positivity) (by exact_mod_cast hw2) (by exact_mod_cast hy2)

-- §1. Congruences in the branch away from 3.
theorem layoutThirtySix (t n : ℕ) (ht : 2 ≤ t)
    (hn : n = (2*t^2-1)*(2*t^2+1)) (ht3 : 3 ∣ t) :
    36 ∣ n+1 := by
  obtain ⟨k, rfl⟩ := ht3
  have h4 : 4 ≤ (3*k)^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  let m := 2*(3*k)^2-1
  have hm : m+1 = 2*(3*k)^2 := Nat.sub_add_cancel (by omega)
  refine ⟨9*k^4, ?_⟩
  calc
    n+1 = m*(2*(3*k)^2+1)+1 := congrArg (fun x : ℕ => x+1) hn
    _ = m*(m+1+1)+1 := by rw [hm]
    _ = (m+1)^2 := by ring
    _ = 36*(9*k^4) := by rw [hm]; ring

theorem layoutSumModThree (p q : ℕ) (h : p*q % 3 = 2) :
    (p+q) % 3 = 0 := by
  have aux : ∀ x y : ℕ, x < 3 → y < 3 → (x*y) % 3 = 2 → (x+y) % 3 = 0 := by
    intro x y hx hy hxy
    interval_cases x <;> interval_cases y <;> norm_num at hxy <;> norm_num
  rw [Nat.mul_mod] at h
  rw [Nat.add_mod]
  exact aux _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h

theorem layoutSeventeen (p : ℕ) (hp : 2 ≤ p)
    (ho : p % 2 = 1) (hc : p*p % 9 = 1) : 17 ≤ p := by
  by_contra! hl
  interval_cases p <;> norm_num at ho <;> norm_num at hc

theorem layoutPrimeLower (n : ℕ) (hf : 36 ∣ n+1)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = n → IsSquare (u+v))
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : 17 ≤ p := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 0 < q := by
    by_contra! h
    have h0 : q = 0 := by omega
    rw [h0, mul_zero] at hf
    omega
  have ho : p % 2 = 1 := by
    have hnot : ¬ 2 ∣ p := fun h => (show ¬ 2 ∣ p*q by omega) (dvd_mul_of_dvd_left h q)
    omega
  obtain ⟨r, hr⟩ := hP p q hp.pos hq rfl
  have hm := layoutSumModThree p q (by omega)
  have h3 : Nat.Prime 3 := by decide
  have hr3 : 3 ∣ r := h3.dvd_of_dvd_pow (n := 2) (by
    rw [pow_two, ← hr]
    omega)
  have h9 : 9 ∣ p+q := by
    obtain ⟨k, hk⟩ := hr3
    refine ⟨k*k, ?_⟩
    rw [hr, hk]
    ring
  have h9' : 9 ∣ p*(p+q) := dvd_mul_of_dvd_right h9 p
  rw [mul_add] at h9'
  exact layoutSeventeen p hp.two_le ho (by omega)

-- §§2 and 9. Factor layouts for the four-prime case.
theorem layoutThreeFactors (m : ℕ) (hs : Squarefree m)
    (hc : m.primeFactors.card = 3) :
    ∃ a b l : ℕ, a.Prime ∧ b.Prime ∧ l.Prime ∧ b ≤ a ∧ l ≤ a ∧
      ¬ a ∣ b*l ∧ m = a*b*l := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hc
  have px : x.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have py : y.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have pz : z.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have hprod : m = x*y*z := by
    have h := Nat.prod_primeFactors_of_squarefree hs
    have hnot : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
    rw [hset, Finset.prod_insert hnot, Finset.prod_pair hyz] at h
    rw [mul_assoc]
    exact h.symm
  have cxy := (Nat.coprime_primes px py).mpr hxy
  have cxz := (Nat.coprime_primes px pz).mpr hxz
  have cyz := (Nat.coprime_primes py pz).mpr hyz
  by_cases h1 : y ≤ x ∧ z ≤ x
  · exact ⟨x,y,z,px,py,pz,h1.1,h1.2,
      px.not_dvd_mul (px.coprime_iff_not_dvd.mp cxy) (px.coprime_iff_not_dvd.mp cxz),hprod⟩
  by_cases h2 : x ≤ y ∧ z ≤ y
  · exact ⟨y,x,z,py,px,pz,h2.1,h2.2,
      py.not_dvd_mul (py.coprime_iff_not_dvd.mp cxy.symm) (py.coprime_iff_not_dvd.mp cyz),
      by rw [hprod, Nat.mul_comm x y]⟩
  exact ⟨z,x,y,pz,px,py,by omega,by omega,
    pz.not_dvd_mul (pz.coprime_iff_not_dvd.mp cxz.symm) (pz.coprime_iff_not_dvd.mp cyz.symm),
    by rw [hprod]; ring⟩

theorem layoutExcludeTriple (m g : ℕ) (hs : Squarefree (m*g))
    (hm : m.primeFactors.card = 3) (hg : g.primeFactors.card = 1)
    (hgap : g = m+2 ∨ m = g+2)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ m*g → 17 ≤ p)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = m*g → IsSquare (u+v)) :
    False := by
  obtain ⟨_, sm, sg⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨a,b,l,pa,pb,pl,hba,hla,hnd,hprod⟩ := layoutThreeFactors m sm hm
  obtain ⟨G,hset⟩ := Finset.card_eq_one.mp hg
  have hG : G ∈ g.primeFactors := by simp [hset]
  have pG := Nat.prime_of_mem_primeFactors hG
  have hgG : g = G := by
    have h := Nat.prod_primeFactors_of_squarefree sg
    rw [hset, Finset.prod_singleton] at h
    exact h.symm
  subst m
  subst g
  have ha := hbound a pa ⟨b*l*G, by ring⟩
  have hb := hbound b pb ⟨a*l*G, by ring⟩
  have hl := hbound l pl ⟨a*b*G, by ring⟩
  exact oneSidePrime a b l G ha hb hl hba hla pa hnd pG hgap hP

theorem layoutTwoFactors (m : ℕ) (hs : Squarefree m)
    (hc : m.primeFactors.card = 2) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x ∈ m.primeFactors ∧ m = x*y := by
  obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp hc
  have hx : x ∈ m.primeFactors := by simp [hset]
  have hy : y ∈ m.primeFactors := by simp [hset]
  have px := Nat.prime_of_mem_primeFactors hx
  have py := Nat.prime_of_mem_primeFactors hy
  have hprod : m = x*y := by
    have h := Nat.prod_primeFactors_of_squarefree hs
    rw [hset, Finset.prod_pair hxy] at h
    exact h.symm
  by_cases hlt : x < y
  · exact ⟨x,y,px,py,hlt,hx,hprod⟩
  · exact ⟨y,x,py,px,by omega,hy,hprod.trans (Nat.mul_comm x y)⟩

theorem layoutOppositeOrder (x y u v : ℕ) (hx : 17 ≤ x)
    (hxy : x < y) (hxu : x < u) (hprod : u*v ≤ x*y+2) :
    v < y := by
  by_contra! hv
  have h := Nat.mul_le_mul (show x+1 ≤ u from hxu) hv
  rw [add_mul, one_mul] at h
  omega

theorem layoutSplitFour (m g : ℕ) (hm : 1 < m) (hg : 1 < g)
    (hs : Squarefree (m*g)) (hcard : (m*g).primeFactors.card = 4)
    (hgap : m+2 = g)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ m*g → 17 ≤ p)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = m*g → IsSquare (u+v)) :
    m.primeFactors.card = 2 ∧ g.primeFactors.card = 2 := by
  have hcop := Nat.coprime_of_squarefree_mul hs
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hcard
  have hmpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hgpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hg)
  by_cases hm3 : m.primeFactors.card = 3
  · exact False.elim (layoutExcludeTriple m g hs hm3 (by omega) (Or.inl hgap.symm) hbound hP)
  by_cases hg3 : g.primeFactors.card = 3
  · rw [Nat.mul_comm m g] at hs hbound hP
    exact False.elim (layoutExcludeTriple g m hs hg3 (by omega) (Or.inr hgap.symm) hbound hP)
  omega

theorem fourPrimeLayout (t n : ℕ) (ht : 2 ≤ t)
    (hn : n = (2*t^2-1)*(2*t^2+1)) (ht3 : 3 ∣ t) (hsq : Squarefree n)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = n → IsSquare (u+v))
    (hcard : n.primeFactors.card = 4) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 17 ≤ a ∧
      a < b ∧ b < c ∧ c < d ∧ n = a*b*c*d ∧ (a*d+2 = b*c ∨ b*c+2 = a*d) := by
  have hbound := layoutPrimeLower n (layoutThirtySix t n ht hn ht3) hP
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 1 < m := by dsimp [m]; omega
  have hg : 1 < g := by dsimp [g]; omega
  have hgap : m + 2 = g := by dsimp [m, g]; omega
  change n = m*g at hn
  rw [hn] at hsq hcard hbound hP
  obtain ⟨hm2,hg2⟩ := layoutSplitFour m g hm hg hsq hcard hgap hbound hP
  obtain ⟨hcop,sm,sg⟩ := Nat.squarefree_mul_iff.mp hsq
  obtain ⟨x,y,px,py,hxy,hx,hprod⟩ := layoutTwoFactors m sm hm2
  obtain ⟨u,v,pu,pv,huv,hu,kprod⟩ := layoutTwoFactors g sg hg2
  have hne : x ≠ u := by
    intro he
    rw [he] at hx
    exact Finset.disjoint_left.mp hcop.disjoint_primeFactors hx hu
  have hx17 := hbound x px (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hx) g)
  have hu17 := hbound u pu (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hu) m)
  rw [hprod, kprod] at hgap
  by_cases h : x < u
  · have hvy := layoutOppositeOrder x y u v hx17 hxy h (by omega)
    exact ⟨x,u,v,y,px,pu,pv,py,hx17,h,huv,hvy,
      by rw [hn,hprod,kprod]; ring,Or.inl hgap⟩
  · have hux : u < x := by omega
    have hyv := layoutOppositeOrder u v x y hu17 huv hux (by omega)
    exact ⟨u,x,y,v,pu,px,py,pv,hu17,hux,hxy,hyv,
      by rw [hn,hprod,kprod]; ring,Or.inr hgap⟩

abbrev PM (x : ℤ) : Prop := x = 1 ∨ x = -1

-- §§3 and 9. Parity, signed sums, and divisibility.
theorem pmMul {x y : ℤ} (hx : PM x) (hy : PM y) : PM (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [PM]

theorem pmMinus {x : ℤ} (hx : PM x) : PM (-x) := by
  rcases hx with rfl|rfl <;> norm_num [PM]

theorem pmSq {x : ℤ} (hx : PM x) : x*x = 1 := by
  rcases hx with rfl|rfl <;> norm_num

theorem pmAbs {x : ℤ} (hx : PM x) : |x| = 1 := by
  rcases hx with rfl|rfl <;> norm_num

theorem pmOpp {x y : ℤ} (hx : PM x) (hy : PM y) (hn : x ≠ y) : y = -x := by
  rcases hx with h|h <;> rcases hy with k|k <;> omega

theorem qEven {x u v : ℤ} (hu : Odd u) (hv : Odd v) (hx : x^2 = u+v) : 2 ∣ x := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  have he : (2 : ℤ) ∣ x*x := by
    rw [← pow_two, hx, hi, hj]
    exact ⟨i+j+1, by ring⟩
  have hp : Prime (2 : ℤ) := Int.prime_two
  exact (hp.dvd_or_dvd he).elim id id

theorem fourQ {x y z : ℤ} (hx : 2 ∣ x) (hy : 2 ∣ y) : 4 ∣ x*y*z := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i*j*z, by rw [hi,hj]; ring⟩

theorem combineDvd {a b X : ℤ} (hb : Prime b) (hne : ¬ b ∣ a)
    (ha : a ∣ X) (h : b ∣ X) : a*b ∣ X := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, hl⟩ := (hb.dvd_or_dvd h).resolve_left hne
  exact ⟨l, by rw [hl]; ring⟩

theorem mergeFour {a b c d X : ℤ} (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (ba : ¬ b ∣ a) (ca : ¬ c ∣ a) (cb : ¬ c ∣ b)
    (da : ¬ d ∣ a) (db : ¬ d ∣ b) (dc : ¬ d ∣ c)
    (ha : a ∣ X) (hb : b ∣ X) (hc : c ∣ X) (hd : d ∣ X) : a*b*c*d ∣ X := by
  have t := combineDvd pb ba ha hb
  have u := combineDvd pc (pc.not_dvd_mul ca cb) t hc
  exact combineDvd pd (pd.not_dvd_mul (pd.not_dvd_mul da db) dc) u hd

theorem signedAt {p x u : ℤ} (hp : Prime p) (h : p ∣ x^2-u^2) :
    ∃ e : ℤ, PM e ∧ p ∣ x+e*u := by
  rw [show x^2-u^2 = (x-u)*(x+u) by ring] at h
  rcases hp.dvd_or_dvd h with h1|h1
  · exact ⟨-1, Or.inr rfl, by rw [show x+(-1)*u = x-u by ring]; exact h1⟩
  · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h1⟩

theorem atFour (a b c d Q : ℤ) (hp : Prime a)
    (hq : Q^2 = (a*b+c*d)*(a*c+b*d)*(a*d+b*c)) :
    ∃ e : ℤ, PM e ∧ a ∣ Q+e*(b*c*d) := by
  apply signedAt hp
  refine ⟨b*(a*c+b*d)*(a*d+b*c) + c*d*(c*(a*d+b*c)+b*d*d), ?_⟩
  rw [hq]
  ring

theorem atPair (a b c d Q : ℤ) (hp : Prime a)
    (hq : Q^2 = (a*b+c*d)*(c+a*b*d)*(d+a*b*c)) :
    ∃ e : ℤ, PM e ∧ a ∣ Q+e*(c*d) := by
  apply signedAt hp
  refine ⟨b*(c+a*b*d)*(d+a*b*c) + c*d*(b*d*(d+a*b*c)+c*b*c), ?_⟩
  rw [hq]
  ring

theorem tinyDiv {m v : ℤ} (hm : 0 < m) (hl : -m < v) (hu : v < m)
    (hd : m ∣ v) : v = 0 := by
  by_cases h : 0 ≤ v
  · exact threeSmallMultiple m v hm h hu hd
  · have hh := threeSmallMultiple m (-v) hm (by omega) (by omega) (dvd_neg.mpr hd)
    omega

theorem oddSumProduct (x y z w : ℤ) (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (hw : Odd w) (h : 4 ∣ x+y+z+w) : 4 ∣ x*y*z*w-1 := by
  obtain ⟨i, hi⟩ := oddTriple x y z hx hy hz
  obtain ⟨j, hj⟩ := h
  obtain ⟨k, hk⟩ := hw
  have h1 : x*y*z-w = 4*(i-j) := by omega
  have h2 : w^2-1 = 4*(k^2+k) := by rw [hk]; ring
  refine ⟨(i-j)*w+(k^2+k), ?_⟩
  linear_combination w*h1 + h2

theorem prodNegative (a b c d A B C D : ℤ)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (sa : PM A) (sb : PM B) (sc : PM C) (sd : PM D)
    (hf : 4 ∣ a*b*c*d+1)
    (h : 4 ∣ A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c)) :
    A*B*C*D = -1 := by
  have hprod := oddSumProduct _ _ _ _
    ((oddSign A sa).mul ((ob.mul oc).mul od))
    ((oddSign B sb).mul ((oa.mul oc).mul od))
    ((oddSign C sc).mul ((oa.mul ob).mul od))
    ((oddSign D sd).mul ((oa.mul ob).mul oc)) h
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hprod
  have hf' : 4 ∣ A*B*C*D+1 := by
    refine ⟨A*B*C*D*k*((a*b*c*d)^2-a*b*c*d+1)-l, ?_⟩
    linear_combination A*B*C*D*((a*b*c*d)^2-a*b*c*d+1)*hk - hl
  rcases pmMul (pmMul (pmMul sa sb) sc) sd with h1|h1 <;> omega

theorem fourNorm (a b c d A B C D : ℤ)
    (sa : PM A) (sb : PM B) (sc : PM C) (sd : PM D) (hp : A*B*C*D = -1) :
    (a*b+c*d)*(a*c+b*d)*(a*d+b*c) =
      (A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c))^2 +
      a*b*c*d*(A*a+B*b+C*c+D*d)^2 := by
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;>
    rcases sc with rfl|rfl <;> rcases sd with rfl|rfl <;> norm_num at hp <;> ring

theorem largestSum (a b c d A B C D : ℤ)
    (ha : 17 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (sa : PM A) (sb : PM B) (sc : PM C) (sd : PM D) (hp : A*B*C*D = -1)
    (hs : A*a+B*b+C*c+D*d=0) : d=a+b+c := by
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;>
    rcases sc with rfl|rfl <;> rcases sd with rfl|rfl <;> norm_num at hp <;> norm_num at hs <;> omega

theorem shortFour (a b c d Q A B C D : ℤ)
    (ha : 17 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heta : b*c-a*d = 2 ∨ b*c-a*d = -2)
    (hq : Q^2 = (a*b+c*d)*(a*c+b*d)*(a*d+b*c))
    (sa : PM A) (sb : PM B) (sc : PM C) (sd : PM D) :
    |Q + (A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c))| < a*b*c*d := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hm : 0 < b*c*d := by positivity
  have h1 : a*b+c*d ≤ 2*(c*d) := by
    have h : a*b ≤ c*d := mul_le_mul (by omega) (by omega) hb0.le hc0.le
    omega
  have h2 : a*c+b*d ≤ 2*(b*d) := by
    have h : a*c ≤ b*d := mul_le_mul hab.le hcd.le hc0.le hb0.le
    omega
  have h3 : a*d+b*c ≤ 3*(b*c) := by
    have h : 2 ≤ b*c := by
      have h' := mul_le_mul_of_nonneg_right (by omega : 2 ≤ b) hc0.le
      omega
    omega
  have hsq : Q^2 ≤ 12*(b*c*d)^2 := by
    calc
      Q^2 = (a*b+c*d)*(a*c+b*d)*(a*d+b*c) := hq
      _ ≤ (2*(c*d))*(2*(b*d))*(3*(b*c)) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
      _ = 12*(b*c*d)^2 := by ring
  have hq' : |Q| < 4*(b*c*d) := by
    by_contra h
    have ht : 4*(b*c*d) ≤ |Q| := le_of_not_gt h
    have hs : (4*(b*c*d))^2 ≤ Q^2 := by
      calc
        (4*(b*c*d))^2 = (4*(b*c*d))*(4*(b*c*d)) := by ring
        _ ≤ abs Q * abs Q := mul_le_mul ht ht (by positivity) (abs_nonneg Q)
        _ = Q^2 := by rw [← pow_two, sq_abs]
    nlinarith only [hs, hsq, pow_pos hm 2]
  have hacd : a*c*d ≤ b*c*d := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab.le hc0.le) hd0.le
  have habd : a*b*d ≤ b*c*d := by
    rw [mul_comm a b]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by omega) hb0.le) hd0.le
  have habc : a*b*c ≤ b*c*d := by
    calc
      a*b*c = b*c*a := by ring
      _ ≤ b*c*d := mul_le_mul_of_nonneg_left (by omega) (mul_pos hb0 hc0).le
  have hR : |A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c)| ≤ 4*(b*c*d) := by
    calc
      _ ≤ |A*(b*c*d)+B*(a*c*d)+C*(a*b*d)| + |D*(a*b*c)| := abs_add_le _ _
      _ ≤ |A*(b*c*d)+B*(a*c*d)| + |C*(a*b*d)| + |D*(a*b*c)| :=
        add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ |A*(b*c*d)| + |B*(a*c*d)| + |C*(a*b*d)| + |D*(a*b*c)| :=
        add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
      _ ≤ 4*(b*c*d) := by
        rw [abs_mul A, abs_mul B, abs_mul C, abs_mul D, pmAbs sa, pmAbs sb, pmAbs sc, pmAbs sd]
        simp only [one_mul]
        rw [abs_of_pos hm, abs_of_pos (show 0 < a*c*d by positivity),
          abs_of_pos (show 0 < a*b*d by positivity), abs_of_pos (show 0 < a*b*c by positivity)]
        omega
  calc
    _ ≤ |Q| + |A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c)| := abs_add_le _ _
    _ < 8*(b*c*d) := by omega
    _ < a*(b*c*d) := mul_lt_mul_of_pos_right (by omega) hm
    _ = a*b*c*d := by ring

theorem singleSigns (a b c d Q : ℤ)
    (pa : Prime a) (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (ba : ¬ b ∣ a) (ca : ¬ c ∣ a) (cb : ¬ c ∣ b)
    (da : ¬ d ∣ a) (db : ¬ d ∣ b) (dc : ¬ d ∣ c)
    (hq : Q^2 = (a*b+c*d)*(a*c+b*d)*(a*d+b*c)) :
    ∃ A B C D : ℤ, PM A ∧ PM B ∧ PM C ∧ PM D ∧
      a ∣ Q+A*(b*c*d) ∧ b ∣ Q+B*(a*c*d) ∧ c ∣ Q+C*(a*b*d) ∧ d ∣ Q+D*(a*b*c) ∧
      a*b*c*d ∣ Q+(A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c)) := by
  obtain ⟨A,sa,ha⟩ := atFour a b c d Q pa hq
  obtain ⟨B,sb,hb⟩ := atFour b a c d Q pb (by rw [hq]; ring)
  obtain ⟨C,sc,hc⟩ := atFour c a b d Q pc (by rw [hq]; ring)
  obtain ⟨D,sd,hd⟩ := atFour d a b c Q pd (by rw [hq]; ring)
  refine ⟨A,B,C,D,sa,sb,sc,sd,ha,hb,hc,hd,?_⟩
  refine mergeFour pb pc pd ba ca cb da db dc ?_ ?_ ?_ ?_
  · obtain ⟨k,hk⟩ := ha
    refine ⟨k+B*c*d+C*b*d+D*b*c, ?_⟩
    linear_combination hk
  · obtain ⟨k,hk⟩ := hb
    refine ⟨k+A*c*d+C*a*d+D*a*c, ?_⟩
    linear_combination hk
  · obtain ⟨k,hk⟩ := hc
    refine ⟨k+A*b*d+B*a*d+D*a*b, ?_⟩
    linear_combination hk
  · obtain ⟨k,hk⟩ := hd
    refine ⟨k+A*b*c+B*a*c+C*a*b, ?_⟩
    linear_combination hk

theorem singleSum (a b c d Q A B C D : ℤ)
    (ha : 17 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heta : b*c-a*d=2 ∨ b*c-a*d= -2)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hf : 4 ∣ a*b*c*d+1) (fq : 4 ∣ Q)
    (hq : Q^2 = (a*b+c*d)*(a*c+b*d)*(a*d+b*c))
    (sa : PM A) (sb : PM B) (sc : PM C) (sd : PM D)
    (dvd : a*b*c*d ∣ Q+(A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c))) :
    d = a+b+c ∧ A*B*C*D = -1 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hn : 0 < a*b*c*d := by positivity
  obtain ⟨lo,hi⟩ := abs_lt.mp (shortFour a b c d Q A B C D ha hab hbc hcd heta hq sa sb sc sd)
  have hz := tinyDiv hn lo hi dvd
  have hR : A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c) = -Q := by omega
  have hp := prodNegative a b c d A B C D oa ob oc od sa sb sc sd hf (by rw [hR]; exact dvd_neg.mpr fq)
  have hid := hq.trans (fourNorm a b c d A B C D sa sb sc sd hp)
  rw [hR, neg_sq] at hid
  have hm : a*b*c*d*(A*a+B*b+C*c+D*d)^2 = 0 := by linarith only [hid]
  have hs := (mul_eq_zero.mp hm).resolve_left (ne_of_gt hn)
  rw [pow_two] at hs
  exact ⟨largestSum a b c d A B C D ha hab hbc hcd sa sb sc sd hp
    ((mul_eq_zero.mp hs).elim id id), hp⟩

theorem mulResidual {p x y u v : ℤ} (h : p ∣ x-u) (k : p ∣ y-v) :
    p ∣ x*y-u*v := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i*y+u*j, ?_⟩
  linear_combination y*hi + u*hj

theorem vertexProduct (a b c d Q X Y Z x y z A L M N : ℤ)
    (pa : Prime a) (ha : 17 ≤ a) (ab : ¬ a ∣ b) (ac : ¬ a ∣ c) (ad : ¬ a ∣ d)
    (hx : x^2=b+a*c*d) (hy : y^2=c+a*b*d) (hz : z^2=d+a*b*c)
    (hid : X*Y*Z = Q*(x^2*y^2*z^2))
    (sa : PM A) (sl : PM L) (sm : PM M) (sn : PM N)
    (hA : a ∣ Q+A*(b*c*d)) (hL : a ∣ X+L*(c*d))
    (hM : a ∣ Y+M*(b*d)) (hN : a ∣ Z+N*(b*c)) : L*M*N=A := by
  have h₁ : a ∣ X-(-L*(c*d)) := by simpa only [neg_mul,sub_neg_eq_add] using hL
  have h₂ : a ∣ Y-(-M*(b*d)) := by simpa only [neg_mul,sub_neg_eq_add] using hM
  have h₃ : a ∣ Z-(-N*(b*c)) := by simpa only [neg_mul,sub_neg_eq_add] using hN
  have h₀ : a ∣ Q-(-A*(b*c*d)) := by simpa only [neg_mul,sub_neg_eq_add] using hA
  have hx' : a ∣ x^2-b := ⟨c*d, by rw [hx]; ring⟩
  have hy' : a ∣ y^2-c := ⟨b*d, by rw [hy]; ring⟩
  have hz' : a ∣ z^2-d := ⟨b*c, by rw [hz]; ring⟩
  obtain ⟨i,hi⟩ := mulResidual (mulResidual h₁ h₂) h₃
  obtain ⟨j,hj⟩ := mulResidual h₀ (mulResidual (mulResidual hx' hy') hz')
  rw [hid] at hi
  have ht : a ∣ (L*M*N-A)*((b*c*d)*(b*c*d)) := by
    refine ⟨i-j, ?_⟩
    linear_combination hi - hj
  have hnd := pa.not_dvd_mul (pa.not_dvd_mul ab ac) ad
  have hdiv := (pa.dvd_or_dvd ht).resolve_right (pa.not_dvd_mul hnd hnd)
  have pm := pmMul (pmMul sl sm) sn
  have hsmall : -a < L*M*N-A ∧ L*M*N-A < a := by
    rcases pm with u|u <;> rcases sa with v|v <;> constructor <;> omega
  exact sub_eq_zero.mp (tinyDiv (by omega) hsmall.1 hsmall.2 hdiv)

theorem signCycle (A B C D u v w x y z : ℤ)
    (hu : PM u) (hv : PM v) (hw : PM w) (hx : PM x) (hy : PM y) (hz : PM z)
    (ha : u*v*w=A) (hb : (-u)*x*y=B) (hc : (-v)*(-x)*z=C)
    (hd : (-w)*(-y)*(-z)=D) (hneg : A*B*C*D= -1) : False := by
  have hp : A*B*C*D=1 := by
    rw [← ha,← hb,← hc,← hd]
    calc
      _ = (u*u)*(v*v)*(w*w)*(x*x)*(y*y)*(z*z) := by ring
      _ = 1 := by rw [pmSq hu, pmSq hv, pmSq hw, pmSq hx, pmSq hy, pmSq hz]; norm_num
  omega

theorem fourRatio (a b c d : ℤ) (ha : 17 ≤ a) (hab : a+2 ≤ b)
    (hbc : b+2 ≤ c) (hd : d = a+b+c)
    (heta : b*c-a*d = 2 ∨ b*c-a*d = -2) : 7*b ≤ 17*a := by
  have hη : b*c-a*d ≤ 2 := by omega
  have haux : (b-a)*(c-a) = 2*a^2 + (b*c-a*d) := by rw [hd]; ring
  have hl := mul_le_mul_of_nonneg_left
    (show b-a+2 ≤ c-a by omega) (show 0 ≤ b-a by omega)
  have hsq : (b-a)^2 < 2*a^2 := by
    nlinarith only [haux, hl, hab, hη]
  by_contra! h
  have hprod := mul_nonneg (show 0 ≤ 7*(b-a)-10*a by omega)
    (show 0 ≤ 7*(b-a)+10*a by omega)
  nlinarith only [hsq, hprod, sq_nonneg a]

theorem fourAB (a b c d : ℤ) (ha : 17 ≤ a) (hab : a+2 ≤ b)
    (_hbc : b+2 ≤ c) (hd : d = a+b+c)
    (heta : b*c-a*d = 2 ∨ b*c-a*d = -2) (ho : 2 ∣ b-a) : a*b ≠ 1+c+d := by
  intro he
  let h := b-a
  have hh : 2 ≤ h := by dsimp [h]; omega
  have heven : 2 ∣ h := ho
  have hbound : -4 ≤ 2*(b*c-a*d) ∧ 2*(b*c-a*d) ≤ 4 := by omega
  have hid : 2*(b*c-a*d) = (h-4)*(a*b)-h*(h+1) := by
    dsimp [h]
    rw [hd] at he ⊢
    linear_combination (a-b) * he
  have hlarge : 17*h ≤ a*b := by
    exact mul_le_mul ha (show h ≤ b by dsimp [h]; omega) (by omega) (by omega)
  have hcases : h = 2 ∨ h = 4 ∨ 6 ≤ h := by omega
  rcases hcases with h2 | h4 | h6
  · rw [h2] at hid
    nlinarith only [hbound.1, hid, hlarge, hh]
  · rw [h4] at hid
    nlinarith only [hbound.1, hid]
  · have hp := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ h-4 by omega)
    have hs := mul_le_mul_of_nonneg_left h6 (show 0 ≤ h by omega)
    nlinarith only [hp, hs, h6, hid, hbound.2]

theorem fourMass (a b c d : ℤ) (ha : 17 ≤ a) (hab : a+2 ≤ b)
    (hbc : b+2 ≤ c) (hd : d = a+b+c)
    (_heta : b*c-a*d = 2 ∨ b*c-a*d = -2) : 4*(1+d+d)^2 ≤ a*b*c*d := by
  have hd0 : 0 ≤ d := by omega
  have hc0 : 0 ≤ c := by omega
  have hb : 17 ≤ b := by omega
  have hab0 : 17*17 ≤ a*b := mul_le_mul ha hb (by omega) (by omega)
  have h1 := mul_le_mul (show 1+d+d ≤ 3*d by omega)
    (show 1+d+d ≤ 3*d by omega) (by omega) (by omega)
  have h2 := mul_le_mul_of_nonneg_right (show d ≤ 3*c by omega) hd0
  have h3 := mul_le_mul_of_nonneg_right
    (show 108 ≤ a*b by omega) (mul_nonneg hc0 hd0)
  nlinarith only [h1, h2, h3]

theorem endPairBounds (r s I V W : ℤ)
    (hr : 17 ≤ r) (hs : 17 ≤ s)
    (hi : I = 1 ∨ I = -1) (hv : V = 1 ∨ V = -1) (hw : W = 1 ∨ W = -1) :
    289 ≤ r*s ∧ 8*(1+r+s) ≤ r*s ∧
    -(1+r+s) ≤ I+V*r+W*s ∧ I+V*r+W*s ≤ 1+r+s ∧ V*s+W*r ≤ 1+r+s := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)
  have hvr : -r ≤ V*r ∧ V*r ≤ r := by rcases hv with h1 | h1 <;> rw [h1] <;> constructor <;> linarith
  have hws : -s ≤ W*s ∧ W*s ≤ s := by rcases hw with h1 | h1 <;> rw [h1] <;> constructor <;> linarith
  have hvs : V*s ≤ s := by rcases hv with h1 | h1 <;> rw [h1] <;> linarith
  have hwr : W*r ≤ r := by rcases hw with h1 | h1 <;> rw [h1] <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hr, hs, h]
  · linarith only [hr, hs, h]
  · omega
  · omega
  · omega

theorem endPairEquation (r s t Q R S K I U V W : ℤ)
    (hm : 0 < r*s) (ht : 0 < t) (hu : U = 1 ∨ U = -1)
    (hr : R = I*t*r*s + U*r*s + V*t*s + W*t*r)
    (hs : S = I + U*t + V*r + W*s)
    (hid : Q^2 = R^2 + (t*r*s)*S^2) (hk : 4*K*(t*r*s) = Q+R) :
    ∃ F : ℤ,
      F+t = (16*K^2-8*K*I)*(r*s) - 8*K*(V*s+W*r) - 2*U*(I+V*r+W*s) ∧
      t*F = 8*K*U*(r*s) + (I+V*r+W*s)^2 := by
  have hn : 0 < t*r*s := by rw [mul_assoc]; exact mul_pos ht hm
  have hq : Q = 4*K*(t*r*s)-R := by linarith only [hk]
  have he : 16*K^2*(t*r*s)-8*K*R = S^2 := by
    apply mul_left_cancel₀ (ne_of_gt hn)
    rw [hq] at hid
    linear_combination hid
  rw [hr, hs] at he
  have hu2 : U^2 = 1 := by rcases hu with u | u <;> rw [u] <;> norm_num
  refine ⟨(16*K^2-8*K*I)*(r*s) - 8*K*(V*s+W*r) - 2*U*(I+V*r+W*s) - t, ?_, ?_⟩
  · ring
  · linear_combination he + t^2 * hu2

theorem endPairLower (m t F K I U x w : ℤ)
    (hm : 289 ≤ m) (hK : 1 ≤ K) (hu : U = 1 ∨ U = -1)
    (hxm : -m ≤ 8*x) (hxp : 8*x ≤ m) (hw : 8*w ≤ m)
    (hd : F+t = (16*K^2-8*K*I)*m - 8*K*w - 2*U*x) :
    (32*K^2-16*K*I-2*K-1)*m ≤ 2*(F+t) := by
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ K by omega)
  have hx : 4*U*x ≤ m := by
    rcases hu with e | e <;> rw [e] <;> linarith only [hm, hxm, hxp]
  linarith only [hd, hw', hx]

theorem endSquareComparison (x y : ℤ) (h₁ : -y ≤ x) (h₂ : x ≤ y) :
    x^2 ≤ y^2 := by
  have h := mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ y+x by omega)
  linarith only [h]

theorem endSmallNumeric (m t F K I U x : ℤ)
    (hm : 289 ≤ m) (ht : 289 ≤ t) (htup : t ≤ 6*m)
    (hgap : 4*x^2 ≤ t*m) (hK : 1 ≤ K)
    (hi : I = 1 ∨ I = -1) (hu : U = 1 ∨ U = -1)
    (hd : (32*K^2-16*K*I-2*K-1)*m ≤ 2*(F+t))
    (he : t*F = 8*K*U*m+x^2) : False := by
  have hK2 : K ≤ K^2 := by
    have h := mul_nonneg (show 0 ≤ K by omega) (sub_nonneg.mpr hK)
    linarith only [h]
  have hi' : K*I ≤ K := by rcases hi with i | i <;> rw [i] <;> linarith
  have hcoef : K+12 ≤ 32*K^2-16*K*I-2*K-1 := by
    linarith only [hK, hK2, hi']
  have hm0 : 0 < m := by omega
  have ht0 : 0 < t := by omega
  have hF : K*m ≤ 2*F := by
    linarith only [hd, htup, mul_le_mul_of_nonneg_right hcoef hm0.le]
  have hkm : m ≤ K*m := by linarith only [mul_le_mul_of_nonneg_right hK hm0.le]
  have h₁ := mul_le_mul_of_nonneg_left hF ht0.le
  have h₂ := mul_le_mul_of_nonneg_left hkm ht0.le
  have h₃ := mul_lt_mul_of_pos_right (show 32 < t by omega) (show 0 < K*m by omega)
  rcases hu with u | u <;> rw [u] at he <;>
    linarith only [h₁, h₂, h₃, he, hgap, hkm, hm]

theorem smallPairImpossible (r s t Q R S K I U V W : ℤ)
    (hr0 : 17 ≤ r) (hs0 : 17 ≤ s) (ht : 289 ≤ t) (htup : t ≤ 6*(r*s))
    (hgap : 4*(1+r+s)^2 ≤ t*r*s) (hK : 1 ≤ K)
    (hi : I=1 ∨ I= -1) (hu : U=1 ∨ U= -1) (hv : V=1 ∨ V= -1) (hw : W=1 ∨ W= -1)
    (hr : R=I*t*r*s+U*r*s+V*t*s+W*t*r) (hs : S=I+U*t+V*r+W*s)
    (hid : Q^2=R^2+(t*r*s)*S^2) (hk : 4*K*(t*r*s)=Q+R) : False := by
  obtain ⟨hm, hsum, hxm, hxp, hwp⟩ := endPairBounds r s I V W hr0 hs0 hi hv hw
  obtain ⟨F, hd, he⟩ :=
    endPairEquation r s t Q R S K I U V W (by omega) (by omega) hu hr hs hid hk
  have hl := endPairLower (r*s) t F K I U (I+V*r+W*s) (V*s+W*r)
    hm hK hu (by omega) (by omega) (by omega) hd
  have hsq := endSquareComparison (I+V*r+W*s) (1+r+s) hxm hxp
  exact endSmallNumeric (r*s) t F K I U (I+V*r+W*s) hm ht htup
    (by linarith only [hsq, hgap]) hK hi hu hl he

theorem endLargeSquare (a b : ℤ)
    (ha : 17 ≤ a) (hab : a+2 ≤ b) (hb : 7*b ≤ 17*a)
    (hsum : 8*(1+a+b) ≤ a*b) : (1+a+b)^2 ≤ 6*(a*b) := by
  have ha0 : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have ha2 := mul_le_mul_of_nonneg_left (show a ≤ b by omega) ha0
  have hb2 := mul_le_mul_of_nonneg_left hb hb0
  linarith only [ha2, hb2, hsum, ha, hab]

theorem endLargeUpper (m t F K U x : ℤ)
    (hm : 289 ≤ m) (hmt : m ≤ t) (hK : 1 ≤ K)
    (hu : U = 1 ∨ U = -1) (hsq : x^2 ≤ 6*m)
    (he : t*F = 8*K*U*m+x^2) :
    F ≤ 8*K+6 ∧ t ≤ (8*K+6)*m := by
  have hm0 : 0 < m := by omega
  have ht0 : 0 < t := by omega
  have hkm : m ≤ K*m := by linarith only [mul_le_mul_of_nonneg_right hK hm0.le]
  rcases hu with u | u <;> rw [u] at he
  · have htf : 0 < t*F := by linarith only [he, sq_nonneg x, hkm, hm]
    have hf : 0 < F := by
      by_contra! hbad
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hbad)) htf
    have h₁ := mul_le_mul_of_nonneg_right hmt hf.le
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ F by omega) ht0.le
    constructor
    · by_contra! hbad
      have h₃ := mul_lt_mul_of_pos_left hbad hm0
      linarith only [he, h₁, h₃, hsq]
    · linarith only [he, h₂, hsq]
  · have htf : t*F < 0 := by linarith only [he, hsq, hkm, hm]
    have hf : F < 0 := by
      by_contra! hbad
      exact (not_lt.mpr (mul_nonneg ht0.le hbad)) htf
    have h₂ := mul_le_mul_of_nonneg_left (show F ≤ -1 by omega) ht0.le
    exact ⟨by omega, by linarith only [he, h₂, sq_nonneg x, hm]⟩

theorem endLargeK (m t F K I : ℤ)
    (hm : 289 ≤ m) (hK : 1 ≤ K) (hi : I = 1 ∨ I = -1)
    (hF : F ≤ 8*K+6) (ht : t ≤ (8*K+6)*m)
    (hd : (32*K^2-16*K*I-2*K-1)*m ≤ 2*(F+t)) : K=1 ∧ I=1 := by
  have hm0 : 0 < m := by omega
  have haux : 8*K+6 ≤ K*m := by
    linarith only [hK, mul_le_mul_of_nonneg_left hm (show 0 ≤ K by omega)]
  have hcoef : 32*K^2-16*K*I ≤ 20*K+13 := by
    by_contra! hbad
    have h := mul_lt_mul_of_pos_right hbad hm0
    linarith only [h, hF, ht, hd, haux]
  have hi' : K*I ≤ K := by rcases hi with i | i <;> rw [i] <;> linarith
  have hk : K = 1 := by
    by_contra hne
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ K by omega) (show 0 ≤ K by omega)
    linarith only [h, hi', hcoef, show 2 ≤ K by omega]
  have hi1 : I = 1 := by
    rw [hk] at hcoef
    rcases hi with i | i
    · exact i
    · rw [i] at hcoef
      norm_num at hcoef
  exact ⟨hk, hi1⟩

theorem endLargeU (a b t F U V W : ℤ)
    (ha : 17 ≤ a) (hab : a+2 ≤ b) (ht : a*b ≤ t) (hm : 289 ≤ a*b)
    (hsum : 8*(1+a+b) ≤ a*b) (hsq : (1+V*a+W*b)^2 ≤ 6*(a*b))
    (hu : U=1 ∨ U= -1) (hv : V=1 ∨ V= -1) (hw : W=1 ∨ W= -1)
    (hprod : 1*U*V*W = -1)
    (hl : (32*1^2-16*1*1-2*1-1)*(a*b) ≤ 2*(F+t))
    (he : t*F = 8*1*U*(a*b)+(1+V*a+W*b)^2) : U = 1 := by
  rcases hu with u | u
  · exact u
  rw [u] at hprod he
  have hsame : V = W := by
    rcases hv with v | v <;> rcases hw with w | w <;>
      rw [v, w] at hprod <;> norm_num at hprod <;> omega
  have hlow : 3*(a*b) ≤ (1+V*a+W*b)^2 := by
    rw [hsame]
    rcases hw with w | w <;> rw [w] <;>
      linarith only [sq_nonneg (a-b), hsum, ha, hab]
  have ht0 : 0 < t := by omega
  have htf : t*F < 0 := by linarith only [he, hsq, hm]
  have hf : F < 0 := by
    by_contra! hbad
    exact (not_lt.mpr (mul_nonneg ht0.le hbad)) htf
  have h₂ := mul_le_mul_of_nonneg_left (show F ≤ -1 by omega) ht0.le
  linarith only [he, h₂, hlow, hl, hf, hm]

theorem endLargeF (m t F w : ℤ)
    (hm : 289 ≤ m) (ht : m ≤ t) (hw : 8*w ≤ m)
    (hsq : (1-w)^2 ≤ 6*m) (hf : F ≤ 14)
    (hd : F+t = 8*m-6*w-2) (he : t*F = 8*m+(1-w)^2) :
    t = 8*m+9 ∧ w = -2 := by
  have ht0 : 0 < t := by omega
  have ht7 : 7*m < t := by omega
  have h1 : F = 1 := by
    have hpos : 0 < F := by
      have htf : 0 < t*F := by linarith only [he, sq_nonneg (1-w), hm]
      by_contra! hbad
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hbad)) htf
    by_contra hne
    have h₂ := mul_le_mul_of_nonneg_left (show 2 ≤ F by omega) ht0.le
    linarith only [ht7, he, hsq, h₂]
  rw [h1] at hd he
  have hw2 : (w+2)^2 = 0 := by linarith only [hd, he]
  rw [pow_two] at hw2
  have hw0 : w+2=0 := (mul_eq_zero.mp hw2).elim id id
  omega

theorem endGapTwo (a b c d : ℤ)
    (ha : 17 ≤ a) (hb : b = a+2) (hd : d = a+b+c)
    (heta : b*c-a*d = 2 ∨ b*c-a*d = -2)
    (hcd : c*d = 8*(a*b)+9) : False := by
  have hetalo : -2 ≤ b*c-a*d := by omega
  rw [hd, hb] at hetalo
  have hc4 : 4*a < c := by
    linarith only [hetalo, ha, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a by omega)]
  have hd4 : 4*a < d := by omega
  have h₁ := mul_lt_mul_of_pos_right hc4 (show 0 < d by omega)
  have h₂ := mul_lt_mul_of_pos_left hd4 (show 0 < 4*a by omega)
  rw [hb] at hcd
  linarith only [h₁, h₂, hcd, ha, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a by omega)]

theorem largePairImpossible (a b c d Q R S K I U V W : ℤ)
    (ha : 17 ≤ a) (hab : a+2 ≤ b) (hbc : b+2 ≤ c) (hd : d = a+b+c)
    (heta : b*c-a*d = 2 ∨ b*c-a*d = -2) (hb : 7*b ≤ 17*a)
    (_hq : 0 ≤ Q) (hK : 1 ≤ K)
    (hi : I=1 ∨ I= -1) (hu : U=1 ∨ U= -1) (hv : V=1 ∨ V= -1) (hw : W=1 ∨ W= -1)
    (hprod : I*U*V*W= -1)
    (hr : R=I*(c*d)*a*b+U*a*b+V*(c*d)*b+W*(c*d)*a)
    (hs : S=I+U*(c*d)+V*a+W*b)
    (hid : Q^2=R^2+(c*d*a*b)*S^2)
    (hk : 4*K*(c*d*a*b)=Q+R) : False := by
  obtain ⟨hm, hsum, hxm, hxp, hwp⟩ := endPairBounds a b I V W ha (by omega) hi hv hw
  have ht : a*b ≤ c*d := by
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  obtain ⟨F, hf, he⟩ :=
    endPairEquation a b (c*d) Q R S K I U V W (by omega) (by omega) hu hr hs hid hk
  have hl := endPairLower (a*b) (c*d) F K I U (I+V*a+W*b) (V*b+W*a)
    hm hK hu (by omega) (by omega) (by omega) hf
  have hsq := (endSquareComparison (I+V*a+W*b) (1+a+b) hxm hxp).trans
    (endLargeSquare a b ha hab hb hsum)
  obtain ⟨hF, htup⟩ := endLargeUpper (a*b) (c*d) F K U (I+V*a+W*b) hm ht hK hu hsq he
  obtain ⟨hk1, hi1⟩ := endLargeK (a*b) (c*d) F K I hm hK hi hF htup hl
  subst K
  subst I
  have hu1 := endLargeU a b (c*d) F U V W ha hab ht hm hsum hsq hu hv hw hprod hl he
  subst U
  have hopp : W = -V := by
    rcases hv with v | v <;> rcases hw with w | w <;>
      rw [v, w] at hprod <;> norm_num at hprod <;> omega
  have hx : 1+V*a+W*b = 1-(V*b+W*a) := by rw [hopp]; ring
  rw [hx] at hsq he hf
  obtain ⟨hcd, hw2⟩ := endLargeF (a*b) (c*d) F (V*b+W*a)
    hm ht (by omega) hsq (by omega) (by linarith only [hf]) (by linarith only [he])
  have hb2 : b = a+2 := by
    rw [hopp] at hw2
    rcases hv with v | v <;> rw [v] at hw2 <;> linarith only [hw2, hab]
  exact endGapTwo a b c d ha hb2 hd heta hcd

theorem pairDvd (t r s Q U V W I : ℤ)
    (pr : Prime r) (ps : Prime s) (rt : ¬ r ∣ t) (st : ¬ s ∣ t) (sr : ¬ s ∣ r)
    (ht : t ∣ Q+U*(r*s)) (hr : r ∣ Q+V*(t*s)) (hs : s ∣ Q+W*(t*r)) :
    t*r*s ∣ Q+(I*t*r*s+U*r*s+V*t*s+W*t*r) := by
  refine combineDvd ps (ps.not_dvd_mul st sr) (combineDvd pr rt ?_ ?_) ?_
  · obtain ⟨k,hk⟩ := ht
    refine ⟨k+I*r*s+V*s+W*r, ?_⟩
    linear_combination hk
  · obtain ⟨k,hk⟩ := hr
    refine ⟨k+I*t*s+U*s+W*t, ?_⟩
    linear_combination hk
  · obtain ⟨k,hk⟩ := hs
    refine ⟨k+I*t*r+U*r+V*t, ?_⟩
    linear_combination hk

theorem pairNonzero (t r s I U V W : ℤ)
    (ht : 289 ≤ t) (hr : 17 ≤ r) (hrs : r < s)
    (hne : t ≠ 1+r+s) (hls : s < 1+t+r)
    (si : PM I) (su : PM U) (sv : PM V) (sw : PM W)
    (hp : I*U*V*W= -1) : I+U*t+V*r+W*s ≠ 0 := by
  rcases si with rfl|rfl <;> rcases su with rfl|rfl <;>
    rcases sv with rfl|rfl <;> rcases sw with rfl|rfl <;> norm_num at hp <;> norm_num <;> omega

theorem pairPositive (n Q R S : ℤ) (hn : 0 < n) (hq : 0 ≤ Q)
    (hid : Q^2=R^2+n*S^2) (hne : S ≠ 0) (hd : 4*n ∣ Q+R) :
    ∃ K : ℤ, 1 ≤ K ∧ 4*K*n=Q+R := by
  have hp := mul_pos hn (sq_pos_of_ne_zero hne)
  have hlo : 0 < Q+R := by
    by_contra hh
    have h1 := mul_nonneg (show 0 ≤ -R-Q by omega) (show 0 ≤ -R+Q by omega)
    linarith only [h1,hid,hp]
  obtain ⟨k,hk⟩ := hd
  have hk1 : 1 ≤ k := by
    by_contra he
    have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*n by omega) (show k ≤ 0 by omega)
    omega
  exact ⟨k,hk1,by rw [hk]; ring⟩

theorem matchedPair (t r s Q U : ℤ)
    (pr : Prime r) (ps : Prime s) (rt : ¬ r ∣ t) (st : ¬ s ∣ t) (sr : ¬ s ∣ r)
    (ot : Odd t) (orr : Odd r) (os : Odd s) (hf : 4 ∣ t*r*s+1)
    (ht : 289 ≤ t) (hr : 17 ≤ r) (hrs : r < s)
    (hne : t ≠ 1+r+s) (hls : s < 1+t+r)
    (hq : 0 ≤ Q) (fq : 4 ∣ Q) (hsq : Q^2=(t+r*s)*(r+t*s)*(s+t*r))
    (su : PM U) (hd : t ∣ Q+U*(r*s)) :
    ∃ K I V W : ℤ, 1 ≤ K ∧ PM I ∧ PM V ∧ PM W ∧ I*U*V*W= -1 ∧
    Q^2=(I*t*r*s+U*r*s+V*t*s+W*t*r)^2+(t*r*s)*(I+U*t+V*r+W*s)^2 ∧
    4*K*(t*r*s)=Q+(I*t*r*s+U*r*s+V*t*s+W*t*r) := by
  obtain ⟨V,sv,vr⟩ := atPair r 1 t s Q pr (by rw [hsq]; ring)
  obtain ⟨W,sw,ws⟩ := atPair s 1 t r Q ps (by rw [hsq]; ring)
  let I := -U*V*W
  have si : PM I := pmMul (pmMul (pmMinus su) sv) sw
  have hp : I*U*V*W= -1 := by
    calc
      _ = -((U*U)*(V*V)*(W*W)) := by dsimp [I]; ring
      _ = -1 := by rw [pmSq su,pmSq sv,pmSq sw]; norm_num
  have hn : 0 < t*r*s := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hid : Q^2=(I*t*r*s+U*r*s+V*t*s+W*t*r)^2+(t*r*s)*(I+U*t+V*r+W*s)^2 := by
    exact hsq.trans (threeNormIdentity t r s U V W su sv sw)
  have fd := tripleFourR t r s U V W ot orr os hf su sv sw
  have hdiv := pairDvd t r s Q U V W I pr ps rt st sr hd vr ws
  have div4 := fourTimes _ _ hf (dvd_add fq fd) hdiv
  have nonzero := pairNonzero t r s I U V W ht hr hrs hne hls si su sv sw hp
  obtain ⟨K,hK,hk⟩ := pairPositive _ _ _ _ hn hq hid nonzero div4
  exact ⟨K,I,V,W,hK,si,sv,sw,hp,hid,hk⟩

abbrev RejectPair (t r s Q : ℤ) : Prop :=
  ∀ e : ℤ, PM e → ¬ t ∣ Q+e*(r*s)

theorem rejectSmall (r s t Q : ℤ)
    (pr : Prime r) (ps : Prime s) (rt : ¬ r ∣ t) (st : ¬ s ∣ t) (sr : ¬ s ∣ r)
    (ot : Odd t) (orr : Odd r) (os : Odd s) (hf : 4 ∣ t*r*s+1)
    (ht : 289 ≤ t) (hr : 17 ≤ r) (hrs : r < s)
    (hne : t ≠ 1+r+s) (hls : s < 1+t+r)
    (hq : 0 ≤ Q) (fq : 4 ∣ Q) (hsq : Q^2=(t+r*s)*(r+t*s)*(s+t*r))
    (htup : t ≤ 6*(r*s)) (hgap : 4*(1+r+s)^2 ≤ t*r*s) : RejectPair t r s Q := by
  intro U su h
  obtain ⟨K,I,V,W,hK,si,sv,sw,_,hid,hk⟩ :=
    matchedPair t r s Q U pr ps rt st sr ot orr os hf ht hr hrs hne hls hq fq hsq su h
  exact smallPairImpossible r s t Q (I*t*r*s+U*r*s+V*t*s+W*t*r) (I+U*t+V*r+W*s)
    K I U V W hr (by omega) ht htup hgap hK si su sv sw rfl rfl hid hk

theorem rejectLarge (a b c d Q : ℤ)
    (pa : Prime a) (pb : Prime b) (ac : ¬ a ∣ c*d) (bc : ¬ b ∣ c*d) (ba : ¬ b ∣ a)
    (ot : Odd (c*d)) (oa : Odd a) (ob : Odd b) (hf : 4 ∣ c*d*a*b+1)
    (ha : 17 ≤ a) (hab : a+2 ≤ b) (hbc : b+2 ≤ c) (hd : d=a+b+c)
    (heta : b*c-a*d=2 ∨ b*c-a*d= -2) (hb : 7*b ≤ 17*a)
    (hq : 0 ≤ Q) (fq : 4 ∣ Q) (hsq : Q^2=(c*d+a*b)*(a+c*d*b)*(b+c*d*a)) :
    RejectPair (c*d) a b Q := by
  intro U su h
  have ht : 289 ≤ c*d := by
    have hx := mul_le_mul_of_nonneg_right (show 17 ≤ c by omega) (show 0 ≤ d by omega)
    omega
  have hl : 1+a+b < c*d := by
    have hx := mul_le_mul_of_nonneg_right (show 17 ≤ c by omega) (show 0 ≤ d by omega)
    omega
  obtain ⟨K,I,V,W,hK,si,sv,sw,hp,hid,hk⟩ :=
    matchedPair (c*d) a b Q U pa pb ac bc ba ot oa ob hf ht ha (by omega)
      (by omega) (by omega) hq fq hsq su h
  exact largePairImpossible a b c d Q (I*(c*d)*a*b+U*a*b+V*(c*d)*b+W*(c*d)*a)
    (I+U*(c*d)+V*a+W*b) K I U V W ha hab hbc hd heta hb hq hK si su sv sw hp rfl rfl hid hk

theorem edgeSigns (a b c d Q : ℤ) (pa : Prime a) (pb : Prime b) (ba : ¬ b ∣ a)
    (hq : Q^2=(a*b+c*d)*(c+a*b*d)*(d+a*b*c)) (hn : RejectPair (a*b) c d Q) :
    ∃ U : ℤ, PM U ∧ a ∣ Q+U*(c*d) ∧ b ∣ Q+(-U)*(c*d) := by
  obtain ⟨U,hu,hd⟩ := atPair a b c d Q pa hq
  obtain ⟨V,hv,he⟩ := atPair b a c d Q pb (by rw [hq]; ring)
  have hne : U ≠ V := by
    intro eq
    rw [← eq] at he
    exact hn U hu (combineDvd pb ba hd he)
  rw [pmOpp hu hv hne] at he
  exact ⟨U,hu,hd,he⟩

theorem pairMass (r s d t : ℤ) (hr : 17 ≤ r) (hrs : r < s) (hs : s ≤ d)
    (hm : 4*(1+d+d)^2 ≤ t*r*s) : 4*(1+r+s)^2 ≤ t*r*s := by
  have h := mul_le_mul (show 1+r+s ≤ 1+d+d by omega)
    (show 1+r+s ≤ 1+d+d by omega) (by omega) (by omega)
  linarith only [h,hm]

theorem ratioBD (a b c d : ℤ) (ha : 17 ≤ a) (hab : a < b)
    (hbc : b < c) (hd : d=a+b+c) (h : 7*b ≤ 17*a) : b*d ≤ 6*(a*c) := by
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ c by omega)
  have h₂ := mul_le_mul_of_nonneg_left hbc.le (show 0 ≤ a by omega)
  have h₃ := mul_le_mul_of_nonneg_left hbc.le (show 0 ≤ b by omega)
  have h₄ := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ c by omega)
  rw [hd]
  linarith only [h₁,h₂,h₃,h₄]

theorem edgesContradict (a b c d xa xb xc xd X Y Z : ℤ)
    (pa : Prime a) (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (ndab : ¬ a ∣ b) (ndac : ¬ a ∣ c) (ndad : ¬ a ∣ d)
    (ndba : ¬ b ∣ a) (ndbc : ¬ b ∣ c) (ndbd : ¬ b ∣ d)
    (ndca : ¬ c ∣ a) (ndcb : ¬ c ∣ b) (ndcd : ¬ c ∣ d)
    (ndda : ¬ d ∣ a) (nddb : ¬ d ∣ b) (nddc : ¬ d ∣ c)
    (ha : 17 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hxa : xa^2=a+b*c*d) (hxb : xb^2=b+a*c*d)
    (hxc : xc^2=c+a*b*d) (hxd : xd^2=d+a*b*c)
    (hX : X^2=a*b+c*d) (hY : Y^2=a*c+b*d) (hZ : Z^2=a*d+b*c)
    (A B C D : ℤ) (sa : PM A) (sb : PM B) (sc : PM C) (sd : PM D)
    (ia : a ∣ X*Y*Z+A*(b*c*d)) (ib : b ∣ X*Y*Z+B*(a*c*d))
    (ic : c ∣ X*Y*Z+C*(a*b*d)) (idv : d ∣ X*Y*Z+D*(a*b*c))
    (hp : A*B*C*D= -1)
    (rejab : RejectPair (a*b) c d (xc*xd*X))
    (rejac : RejectPair (a*c) b d (xb*xd*Y))
    (rejad : RejectPair (a*d) b c (xb*xc*Z))
    (rejbc : RejectPair (b*c) a d (xa*xd*Z))
    (rejbd : RejectPair (b*d) a c (xa*xc*Y))
    (rejcd : RejectPair (c*d) a b (xa*xb*X)) : False := by
  obtain ⟨lab,sab,fab,gab⟩ := edgeSigns a b c d (xc*xd*X) pa pb ndba
    (by simp only [mul_pow, hxc, hxd, hX]; ring) rejab
  obtain ⟨lac,sac,fac,gac⟩ := edgeSigns a c b d (xb*xd*Y) pa pc ndca
    (by simp only [mul_pow, hxb, hxd, hY]; ring) rejac
  obtain ⟨lad,sad,fad,gad⟩ := edgeSigns a d b c (xb*xc*Z) pa pd ndda
    (by simp only [mul_pow, hxb, hxc, hZ]; ring) rejad
  obtain ⟨lbc,sbc,fbc,gbc⟩ := edgeSigns b c a d (xa*xd*Z) pb pc ndcb
    (by simp only [mul_pow, hxa, hxd, hZ]; ring) rejbc
  obtain ⟨lbd,sbd,fbd,gbd⟩ := edgeSigns b d a c (xa*xc*Y) pb pd nddb
    (by simp only [mul_pow, hxa, hxc, hY]; ring) rejbd
  obtain ⟨lcd,scd,fcd,gcd⟩ := edgeSigns c d a b (xa*xb*X) pc pd nddc
    (by simp only [mul_pow, hxa, hxb, hX]; ring) rejcd
  have vva := vertexProduct a b c d (X*Y*Z)
    (xc*xd*X) (xb*xd*Y) (xb*xc*Z)
    xb xc xd A lab lac lad
    pa (by omega) ndab ndac ndad
    hxb hxc hxd
    (by ring) sa sab sac sad ia fab fac fad
  have vvb := vertexProduct b a c d (X*Y*Z)
    (xc*xd*X) (xa*xd*Z) (xa*xc*Y)
    xa xc xd B (-lab) lbc lbd
    pb (by omega) ndba ndbc ndbd
    hxa (by rw [hxc]; ring) (by rw [hxd]; ring)
    (by ring) sb (pmMinus sab) sbc sbd ib gab fbc fbd
  have vvc := vertexProduct c a b d (X*Y*Z)
    (xb*xd*Y) (xa*xd*Z) (xa*xb*X)
    xa xb xd C (-lac) (-lbc) lcd
    pc (by omega) ndca ndcb ndcd
    (by rw [hxa]; ring) (by rw [hxb]; ring) (by rw [hxd]; ring)
    (by ring) sc (pmMinus sac) (pmMinus sbc) scd ic gac gbc fcd
  have vvd := vertexProduct d a b c (X*Y*Z)
    (xb*xc*Z) (xa*xc*Y) (xa*xb*X)
    xa xb xc D (-lad) (-lbd) (-lcd)
    pd (by omega) ndda nddb nddc
    (by rw [hxa]; ring) (by rw [hxb]; ring) (by rw [hxc]; ring)
    (by ring) sd (pmMinus sad) (pmMinus sbd) (pmMinus scd) idv gad gbd gcd
  exact signCycle A B C D lab lac lad lbc lbd lcd
    sab sac sad sbc sbd scd vva vvb vvc vvd hp

-- §§10–11. All six choices of a pair lead to a contradiction.
theorem fourIntegral (a b c d xa xb xc xd X Y Z : ℤ)
    (pa : Prime a) (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (ndab : ¬ a ∣ b) (ndac : ¬ a ∣ c) (ndad : ¬ a ∣ d)
    (ndba : ¬ b ∣ a) (ndbc : ¬ b ∣ c) (ndbd : ¬ b ∣ d)
    (ndca : ¬ c ∣ a) (ndcb : ¬ c ∣ b) (ndcd : ¬ c ∣ d)
    (ndda : ¬ d ∣ a) (nddb : ¬ d ∣ b) (nddc : ¬ d ∣ c)
    (ha : 17 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heta : b*c-a*d=2 ∨ b*c-a*d= -2)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hf : 4 ∣ a*b*c*d+1)
    (na : 0 ≤ xa) (nb : 0 ≤ xb) (nc : 0 ≤ xc) (nd : 0 ≤ xd)
    (nX : 0 ≤ X) (nY : 0 ≤ Y) (nZ : 0 ≤ Z)
    (hxa : xa^2=a+b*c*d) (hxb : xb^2=b+a*c*d)
    (hxc : xc^2=c+a*b*d) (hxd : xd^2=d+a*b*c)
    (hX : X^2=a*b+c*d) (hY : Y^2=a*c+b*d) (hZ : Z^2=a*d+b*c) : False := by
  have hq : (X*Y*Z)^2=(a*b+c*d)*(a*c+b*d)*(a*d+b*c) := by
    simp only [mul_pow,hX,hY,hZ]
  have fq : 4 ∣ X*Y*Z := fourQ (qEven (oa.mul ob) (oc.mul od) hX) (qEven (oa.mul oc) (ob.mul od) hY)
  obtain ⟨A,B,C,D,sa,sb,sc,sd,ia,ib,ic,idv,dvd⟩ :=
    singleSigns a b c d (X*Y*Z) pa pb pc pd ndba ndca ndcb ndda nddb nddc hq
  obtain ⟨hd,hp⟩ := singleSum a b c d (X*Y*Z) A B C D ha hab hbc hcd heta
    oa ob oc od hf fq hq sa sb sc sd dvd
  have e1 : 2 ∣ b-a := by
    obtain ⟨i,hi⟩ := oa
    obtain ⟨j,hj⟩ := ob
    omega
  have e2 : 2 ∣ c-b := by
    obtain ⟨i,hi⟩ := ob
    obtain ⟨j,hj⟩ := oc
    omega
  have h1 : a+2 ≤ b := by omega
  have h2 : b+2 ≤ c := by omega
  have hb := fourRatio a b c d ha h1 h2 hd heta
  have hne := fourAB a b c d ha h1 h2 hd heta e1
  have hmass := fourMass a b c d ha h1 h2 hd heta
  have hbd := ratioBD a b c d ha hab hbc hd hb
  have hpos : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have hc0 : 0 ≤ c := by omega
  have hd0 : 0 ≤ d := by omega
  have big : 1+c+d < a*c := by
    have aux := mul_le_mul_of_nonneg_right ha hc0
    omega
  have abg : a+b < a*b := by
    have aux := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ b-17 by omega)
    linarith only [aux,ha,hab]
  have evena := qEven oa ((ob.mul oc).mul od) hxa
  have evenb := qEven ob ((oa.mul oc).mul od) hxb
  have evenc := qEven oc ((oa.mul ob).mul od) hxc
  have evend := qEven od ((oa.mul ob).mul oc) hxd
  have rejab : RejectPair (a*b) c d (xc*xd*X) := by
    have ht : 289 ≤ a*b := by
      have h := mul_le_mul_of_nonneg_right (show 17 ≤ a by omega) (show 0 ≤ b by omega)
      omega
    have ht1 : a*b ≤ b*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have ht2 : a*c ≤ c*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    exact rejectSmall c d (a*b) (xc*xd*X) pc pd
      (pc.not_dvd_mul ndca ndcb) (pd.not_dvd_mul ndda nddb) nddc
      (oa.mul ob) oc od hf
      ht (by omega) (by omega) (by omega) (by omega)
      (by positivity) (fourQ evenc evend) (by simp only [mul_pow, hxc, hxd, hX]; ring)
      (by omega) (pairMass c d d (a*b) (by omega) (by omega) (by omega)
        hmass)
  have rejac : RejectPair (a*c) b d (xb*xd*Y) := by
    have ht : 289 ≤ a*c := by
      have h := mul_le_mul_of_nonneg_right (show 17 ≤ a by omega) (show 0 ≤ c by omega)
      omega
    have ht1 : a*c ≤ b*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    exact rejectSmall b d (a*c) (xb*xd*Y) pb pd
      (pb.not_dvd_mul ndba ndbc) (pd.not_dvd_mul ndda nddc) nddb
      (oa.mul oc) ob od (by rw [show a*c*b*d=a*b*c*d by ring]; exact hf)
      ht (by omega) (by omega) (by omega) (by omega)
      (by positivity) (fourQ evenb evend) (by simp only [mul_pow, hxb, hxd, hY]; ring)
      (by omega) (pairMass b d d (a*c) (by omega) (by omega) (by omega)
        (by rw [show a*c*b*d=a*b*c*d by ring]; exact hmass))
  have rejad : RejectPair (a*d) b c (xb*xc*Z) := by
    have ht : 289 ≤ a*d := by
      have h := mul_le_mul_of_nonneg_right (show 17 ≤ a by omega) (show 0 ≤ d by omega)
      omega
    have ht1 : a*d ≤ b*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have ht2 : a*c ≤ b*c := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have ht3 : a*c ≤ a*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    exact rejectSmall b c (a*d) (xb*xc*Z) pb pc
      (pb.not_dvd_mul ndba ndbd) (pc.not_dvd_mul ndca ndcd) ndcb
      (oa.mul od) ob oc (by rw [show a*d*b*c=a*b*c*d by ring]; exact hf)
      ht (by omega) (by omega) (by omega) (by omega)
      (by positivity) (fourQ evenb evenc) (by simp only [mul_pow, hxb, hxc, hZ]; ring)
      (by omega) (pairMass b c d (a*d) (by omega) (by omega) (by omega)
        (by rw [show a*d*b*c=a*b*c*d by ring]; exact hmass))
  have rejbc : RejectPair (b*c) a d (xa*xd*Z) := by
    have ht : 289 ≤ b*c := by
      have h := mul_le_mul_of_nonneg_right (show 17 ≤ b by omega) (show 0 ≤ c by omega)
      omega
    have ht1 : b*c ≤ b*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have ht2 : a*c ≤ a*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have ht3 : a*c ≤ b*c := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    exact rejectSmall a d (b*c) (xa*xd*Z) pa pd
      (pa.not_dvd_mul ndab ndac) (pd.not_dvd_mul nddb nddc) ndda
      (ob.mul oc) oa od (by rw [show b*c*a*d=a*b*c*d by ring]; exact hf)
      ht (by omega) (by omega) (by omega) (by omega)
      (by positivity) (fourQ evena evend) (by simp only [mul_pow, hxa, hxd, hZ]; ring)
      (by omega) (pairMass a d d (b*c) (by omega) (by omega) (by omega)
        (by rw [show b*c*a*d=a*b*c*d by ring]; exact hmass))
  have rejbd : RejectPair (b*d) a c (xa*xc*Y) := by
    have ht : 289 ≤ b*d := by
      have h := mul_le_mul_of_nonneg_right (show 17 ≤ b by omega) (show 0 ≤ d by omega)
      omega
    have ht3 : a*c ≤ b*d := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    exact rejectSmall a c (b*d) (xa*xc*Y) pa pc
      (pa.not_dvd_mul ndab ndad) (pc.not_dvd_mul ndcb ndcd) ndca
      (ob.mul od) oa oc (by rw [show b*d*a*c=a*b*c*d by ring]; exact hf)
      ht (by omega) (by omega) (by omega) (by omega)
      (by positivity) (fourQ evena evenc) (by simp only [mul_pow, hxa, hxc, hY]; ring)
      (by omega) (pairMass a c d (b*d) (by omega) (by omega) (by omega)
        (by rw [show b*d*a*c=a*b*c*d by ring]; exact hmass))
  have rejcd : RejectPair (c*d) a b (xa*xb*X) := by
    exact rejectLarge a b c d (xa*xb*X) pa pb (pa.not_dvd_mul ndac ndad)
      (pb.not_dvd_mul ndbc ndbd) ndba (oc.mul od) oa ob
      (by rw [show c*d*a*b=a*b*c*d by ring]; exact hf)
      ha h1 h2 hd heta hb (by positivity) (fourQ evena evenb) (by simp only [mul_pow, hxa, hxb, hX]; ring)
  exact edgesContradict a b c d xa xb xc xd X Y Z pa pb pc pd
    ndab ndac ndad ndba ndbc ndbd ndca ndcb ndcd ndda nddb nddc
    ha hab hbc hcd hxa hxb hxc hxd hX hY hZ
    A B C D sa sb sc sd ia ib ic idv hp rejab rejac rejad rejbc rejbd rejcd

theorem takeRoot (n u v : ℕ)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j))
    (hu : 0 < u) (hv : 0 < v) (hn : u*v=n) :
    ∃ z : ℤ, 0 ≤ z ∧ z^2=(u : ℤ)+(v : ℤ) := by
  obtain ⟨w,hw⟩ := hP u v hu hv hn
  have he : w^2=u+v := by rw [pow_two]; exact hw.symm
  exact ⟨(w : ℤ), by positivity, by exact_mod_cast he⟩

theorem avoidOther {a b : ℕ} (pa : a.Prime) (pb : b.Prime) (hne : a ≠ b) :
    ¬ (a : ℤ) ∣ (b : ℤ) := by
  have h := pa.coprime_iff_not_dvd.mp ((Nat.coprime_primes pa pb).mpr hne)
  exact fun hd => h (Int.natCast_dvd_natCast.mp hd)

theorem noFourPrimeFactors (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (ht3 : 3 ∣ t) (hsq : Squarefree n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j)) :
    n.primeFactors.card ≠ 4 := by
  intro hcard
  obtain ⟨a,b,c,d,pa,pb,pc,pd,ha,hab,hbc,hcd,hprod,heta⟩ :=
    fourPrimeLayout t n ht hn ht3 hsq hP hcard
  have ha0 := pa.pos
  have hb0 := pb.pos
  have hc0 := pc.pos
  have hd0 := pd.pos
  have hf := fourShape t n ht hn
  rw [hprod] at hf
  push_cast at hf
  have hη : (b : ℤ)*c-(a : ℤ)*d=2 ∨ (b : ℤ)*c-(a : ℤ)*d= -2 := by
    rcases heta with h|h
    · have h' : (a : ℤ)*d+2=(b : ℤ)*c := by exact_mod_cast h
      exact Or.inl (by linarith only [h'])
    · have h' : (b : ℤ)*c+2=(a : ℤ)*d := by exact_mod_cast h
      exact Or.inr (by linarith only [h'])
  obtain ⟨xa,nxa,hxa⟩ := takeRoot n (a) (b*c*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨xb,nxb,hxb⟩ := takeRoot n (b) (a*c*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨xc,nxc,hxc⟩ := takeRoot n (c) (a*b*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨xd,nxd,hxd⟩ := takeRoot n (d) (a*b*c) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨X,nX,hX⟩ := takeRoot n (a*b) (c*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨Y,nY,hY⟩ := takeRoot n (a*c) (b*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨Z,nZ,hZ⟩ := takeRoot n (a*d) (b*c) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  push_cast at hxa hxb hxc hxd hX hY hZ
  exact fourIntegral (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) xa xb xc xd X Y Z
    (Nat.prime_iff_prime_int.mp pa) (Nat.prime_iff_prime_int.mp pb)
    (Nat.prime_iff_prime_int.mp pc) (Nat.prime_iff_prime_int.mp pd)
    (avoidOther pa pb (by omega)) (avoidOther pa pc (by omega)) (avoidOther pa pd (by omega))
    (avoidOther pb pa (by omega)) (avoidOther pb pc (by omega)) (avoidOther pb pd (by omega))
    (avoidOther pc pa (by omega)) (avoidOther pc pb (by omega)) (avoidOther pc pd (by omega))
    (avoidOther pd pa (by omega)) (avoidOther pd pb (by omega)) (avoidOther pd pc (by omega))
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
    (by exact_mod_cast hcd) hη
    (primeOddInt a pa (by omega)) (primeOddInt b pb (by omega))
    (primeOddInt c pc (by omega)) (primeOddInt d pd (by omega)) hf
    nxa nxb nxc nxd nX nY nZ hxa hxb hxc hxd hX hY hZ

end Four

theorem squarefreeCardOnePrime (m : ℕ) (hs : Squarefree m)
    (hc : m.primeFactors.card = 1) : m.Prime := by
  obtain ⟨x, hset⟩ := Finset.card_eq_one.mp hc
  have hx : x ∈ m.primeFactors := by simp [hset]
  have px := Nat.prime_of_mem_primeFactors hx
  have h := Nat.prod_primeFactors_of_squarefree hs
  rw [hset, Finset.prod_singleton] at h
  exact h ▸ px

end A235334

-- Four blocks with a composite first block. Extract an integral step or degeneracy.
namespace A235334.Five

open A235334.Four

def Deg (a b c d : ℤ) : Prop := a=b+c+d ∨ b=a+c+d ∨ c=a+b+d ∨ d=a+b+c

theorem degOfSigns (a b c d A B C D : ℤ) (sa : PM A) (sb : PM B)
    (sc : PM C) (sd : PM D) (hp : A*B*C*D = -1)
    (hz : A*a+B*b+C*c+D*d = 0) : Deg a b c d := by
  unfold Deg
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;>
    rcases sc with rfl|rfl <;> rcases sd with rfl|rfl <;>
    norm_num at hp <;> norm_num at hz <;> omega

theorem mergeFourR (a b c d B C D : ℤ)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hf : 4 ∣ a*b*c*d+1) (sb : PM B) (sc : PM C) (sd : PM D) :
    4 ∣ (-B*C*D)*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c) := by
  obtain ⟨i,hi⟩ := oddTriple (B*(a*c*d)) (C*(a*b*d)) (D*(a*b*c))
    ((oddSign B sb).mul ((oa.mul oc).mul od))
    ((oddSign C sc).mul ((oa.mul ob).mul od))
    ((oddSign D sd).mul ((oa.mul ob).mul oc))
  obtain ⟨j,hj⟩ := hf
  have hs : 4 ∣ a^2-1 := by
    obtain ⟨x,hx⟩ := oa
    exact ⟨x^2+x,by rw [hx]; ring⟩
  obtain ⟨k,hk⟩ := hs
  refine ⟨i-B*C*D*(b*c*d)*(a^2*j-k), ?_⟩
  linear_combination hi - B*C*D*(b*c*d)*a^2*hj + B*C*D*(b*c*d)*hk

theorem mergeDivisor (a b c d Q A B C D : ℤ)
    (pc : Prime c) (pd : Prime d) (ncb : ¬ c ∣ b) (ndb : ¬ d ∣ b) (ndc : ¬ d ∣ c)
    (hf : 4 ∣ a*b*c*d+1) (fq : 4 ∣ Q)
    (fr : 4 ∣ A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c))
    (hb : b ∣ Q+B*(a*c*d)) (hc : c ∣ Q+C*(a*b*d)) (hd : d ∣ Q+D*(a*b*c)) :
    4*(b*c*d) ∣ Q+(A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c)) := by
  have h : b*c*d ∣ Q+(A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c)) := by
    refine combineDvd pd (pd.not_dvd_mul ndb ndc) (combineDvd pc ncb ?_ ?_) ?_
    · obtain ⟨k,hk⟩ := hb
      refine ⟨k+A*c*d+C*a*d+D*a*c, ?_⟩
      linear_combination hk
    · obtain ⟨k,hk⟩ := hc
      refine ⟨k+A*b*d+B*a*d+D*a*b, ?_⟩
      linear_combination hk
    · obtain ⟨k,hk⟩ := hd
      refine ⟨k+A*b*c+B*a*c+C*a*b, ?_⟩
      linear_combination hk
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := dvd_add fq fr
  obtain ⟨k,hk⟩ := h
  let T := Q+(A*(b*c*d)+B*(a*c*d)+C*(a*b*d)+D*(a*b*c))
  refine ⟨i*k-a*j, ?_⟩
  change T = _
  calc
    T = (a*b*c*d+1)*T-a*b*c*d*T := by ring
    _ = (4*i)*(b*c*d*k)-a*b*c*d*(4*j) := by
      dsimp [T]
      rw [hi, ← hk, ← hj]
    _ = 4*(b*c*d)*(i*k-a*j) := by ring

theorem mergeBounds (u v N L Q R S : ℤ) (hu : 0 < u) (hv : 0 < v) (hN : 0 < N)
    (hQ : 0 ≤ Q) (hs : S ≠ 0) (hid : Q^2 = R^2+u*v*N*S^2)
    (hsmall : Q < 2*v*N) (hL : Q+R = 4*N*L) :
    0 < L ∧ L < v := by
  have hp := mul_pos (mul_pos (mul_pos hu hv) hN) (sq_pos_of_ne_zero hs)
  have hlo : 0 < Q+R := by
    by_contra hh
    have h1 := mul_nonneg (show 0 ≤ -R-Q by omega) (show 0 ≤ -R+Q by omega)
    linarith only [h1,hid,hp]
  have hhi : R < Q := by
    by_contra hh
    have h1 := mul_nonneg (show 0 ≤ R-Q by omega) (show 0 ≤ R+Q by omega)
    linarith only [h1,hid,hp]
  constructor
  · by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hN.le h
    linarith only [h1,hlo,hL]
  · by_contra! h
    have h1 := mul_le_mul_of_nonneg_left h hN.le
    linarith only [h1,hL,hhi,hsmall]

theorem mergeIdentity (u v N L Q R S A X : ℤ) (hN : 0 < N)
    (hr : R=A*N+u*v*X) (hid : Q^2=R^2+u*v*N*S^2) (hL : Q+R=4*N*L) :
    8*N*(L*(2*L-A)) = u*v*(S^2+8*L*X) := by
  apply mul_left_cancel₀ (ne_of_gt hN)
  have he : Q=4*N*L-R := by omega
  rw [he,hr] at hid
  linear_combination hid

-- §4. Cancel a factor of 8 also when the least prime equals 3.
theorem mergeCancel (p N L A : ℤ) (hp : Prime p) (h : 3 ≤ p) (hn : ¬ p ∣ N)
    (hd : p ∣ 8*N*(L*(2*L-A))) : p ∣ L ∨ p ∣ 2*L-A := by
  have h8 : ¬ p ∣ 8 := by
    intro hdiv
    have hd : p ∣ (2:ℤ)^3 := by norm_num; exact hdiv
    have hd2 := hp.dvd_of_dvd_pow hd
    have hz := tinyDiv (show 0 < p by omega) (show -p < 2 by omega)
      (show 2 < p by omega) hd2
    omega
  exact hp.dvd_or_dvd ((hp.dvd_or_dvd hd).resolve_left (hp.not_dvd_mul h8 hn))

theorem mergeFactor (u v N L A Z : ℤ) (pu : Prime u) (pv : Prime v)
    (nu : ¬ u ∣ N) (nv : ¬ v ∣ N) (nuv : ¬ u ∣ v)
    (hu : 3 ≤ u) (hv : 17 ≤ v) (sa : PM A)
    (hl : 0 < L) (hlt : L < v) (he : 8*N*(L*(2*L-A)) = u*v*Z) :
    ∃ K : ℤ, 1 ≤ K ∧ v=2*K*u-A ∧ L=K*u := by
  have h₁ := mergeCancel u N L A pu hu nu ⟨v*Z,by rw [he]; ring⟩
  have h₂ := mergeCancel v N L A pv (by omega) nv ⟨u*Z,by rw [he]; ring⟩
  have hnv : ¬ v ∣ L := by
    intro h
    have hz := tinyDiv (by omega) (by omega) hlt h
    omega
  have hdiv := dvd_sub (h₂.resolve_left hnv) (dvd_refl v)
  have hval : 2*L-A=v := by
    have hpm : A=1 ∨ A= -1 := sa
    exact sub_eq_zero.mp (tinyDiv (by omega) (by omega) (by omega) hdiv)
  rw [hval] at h₁
  obtain ⟨K,hK⟩ := h₁.resolve_right nuv
  have hk : 1 ≤ K := by
    by_contra h
    have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u by omega) (show K ≤ 0 by omega)
    omega
  exact ⟨K,hk,by linarith only [hval,hK],by rw [hK,mul_comm]⟩

theorem mergeFive (u v b c d Q : ℤ) (pu : Prime u) (pv : Prime v) (pb : Prime b)
    (pc : Prime c) (pd : Prime d) (nu : ¬ u ∣ b*c*d) (nv : ¬ v ∣ b*c*d)
    (nuv : ¬ u ∣ v) (ncb : ¬ c ∣ b) (ndb : ¬ d ∣ b) (ndc : ¬ d ∣ c)
    (hu : 3 ≤ u) (hv : 17 ≤ v) (hb : 17 ≤ b) (hc : 17 ≤ c) (hd : 17 ≤ d)
    (ou : Odd u) (ov : Odd v) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hf : 4 ∣ u*v*b*c*d+1) (hQ : 0 ≤ Q) (fq : 4 ∣ Q)
    (hq : Q^2 = (u*v*b+c*d)*(u*v*c+b*d)*(u*v*d+b*c)) (hsmall : Q < 2*v*b*c*d) :
    Deg (u*v) b c d ∨ ∃ K A B C D : ℤ, 1 ≤ K ∧ PM A ∧ PM B ∧ PM C ∧ PM D ∧
      A*B*C*D = -1 ∧ v=2*K*u-A ∧
      Q+(A*(b*c*d)+B*(u*v*c*d)+C*(u*v*b*d)+D*(u*v*b*c)) = 4*K*u*b*c*d := by
  obtain ⟨B,sb,hb'⟩ := atFour b (u*v) c d Q pb (by rw [hq]; ring)
  obtain ⟨C,sc,hc'⟩ := atFour c (u*v) b d Q pc (by rw [hq]; ring)
  obtain ⟨D,sd,hd'⟩ := atFour d (u*v) b c Q pd (by rw [hq]; ring)
  let A := -B*C*D
  let R := A*(b*c*d)+B*(u*v*c*d)+C*(u*v*b*d)+D*(u*v*b*c)
  let S := A*(u*v)+B*b+C*c+D*d
  have sa : PM A := pmMul (pmMul (pmMinus sb) sc) sd
  have hp : A*B*C*D = -1 := by
    calc
      _ = -((B*B)*(C*C)*(D*D)) := by dsimp [A]; ring
      _ = -1 := by rw [pmSq sb,pmSq sc,pmSq sd]; norm_num
  have hid : Q^2=R^2+u*v*(b*c*d)*S^2 := by
    rw [show u*v*(b*c*d)=u*v*b*c*d by ring]
    exact hq.trans (fourNorm (u*v) b c d A B C D sa sb sc sd hp)
  have fr : 4 ∣ R := mergeFourR (u*v) b c d B C D (ou.mul ov) ob oc od hf sb sc sd
  have hdiv := mergeDivisor (u*v) b c d Q A B C D pc pd ncb ndb ndc hf fq fr hb' hc' hd'
  obtain ⟨L,hL⟩ := hdiv
  by_cases hs : S = 0
  · exact Or.inl (degOfSigns (u*v) b c d A B C D sa sb sc sd hp hs)
  have hN := mul_pos (mul_pos (show 0 < b by omega) (show 0 < c by omega)) (show 0 < d by omega)
  obtain ⟨hl,hlt⟩ := mergeBounds u v (b*c*d) L Q R S (by omega) (by omega)
    hN hQ hs hid (by linarith only [hsmall]) hL
  have he := mergeIdentity u v (b*c*d) L Q R S A (B*c*d+C*b*d+D*b*c)
    hN (by dsimp [R]; ring) hid hL
  obtain ⟨K,hk,hvK,hLK⟩ := mergeFactor u v (b*c*d) L A _ pu pv nu nv nuv hu hv sa hl hlt he
  exact Or.inr ⟨K,A,B,C,D,hk,sa,sb,sc,sd,hp,hvK,by rw [hL,hLK]; ring⟩

end A235334.Five

-- Two degenerate pairs cannot have a common prime.
namespace A235334.Five

def DegN (a b c d : ℕ) : Prop :=
  a = b+c+d ∨ b = a+c+d ∨ c = a+b+d ∨ d = a+b+c

theorem squareCancelNat {b x : ℕ} (hb : 0 < b) (hs : IsSquare (b^2*x)) :
    IsSquare x := by
  obtain ⟨k,hk⟩ := hs
  rw [← pow_two] at hk
  have hdiv : b^2 ∣ k^2 := ⟨x,hk.symm⟩
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdiv
  rw [hz,mul_pow] at hk
  exact ⟨z, by rw [← pow_two]; exact Nat.mul_left_cancel (by positivity) hk⟩

theorem squarefreePartDvd {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hf : Squarefree a) (h : b^2*a=x) (hs : IsSquare (x*y)) : a ∣ y := by
  rw [← h, mul_assoc] at hs
  obtain ⟨z,hz⟩ := squareCancelNat hb hs
  rw [← pow_two] at hz
  have hdiv : a ∣ z^2 := ⟨y,hz.symm⟩
  obtain ⟨t,ht⟩ := (hf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv
  refine ⟨t^2, Nat.mul_left_cancel ha ?_⟩
  rw [hz,ht]
  ring

theorem squareOfTwoProducts {x y z : ℕ} (hx : 0 < x)
    (hxy : IsSquare (x*y)) (hxz : IsSquare (x*z))
    (hc : ∀ e : ℕ, e ∣ x → e ∣ y → e ∣ z → e = 1) : IsSquare x := by
  obtain ⟨a,b,ha,hb,h,hf⟩ := Nat.sq_mul_squarefree_of_pos hx
  have hdx : a ∣ x := ⟨b^2, by rw [←h, mul_comm]⟩
  have hone := hc a hdx (squarefreePartDvd ha hb hf h hxy) (squarefreePartDvd ha hb hf h hxz)
  rw [hone,mul_one,pow_two] at h
  exact ⟨b,h.symm⟩

theorem degTwice (n a b c d : ℕ) (hsq : Squarefree n) (ho : Odd n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j))
    (hn : n=a*b*c*d) (hd : d=a+b+c) : ∃ k : ℕ, a+b=2*k^2 := by
  rw [hn] at ho hsq
  obtain ⟨ho,od⟩ := Nat.odd_mul.mp ho
  obtain ⟨ho,oc⟩ := Nat.odd_mul.mp ho
  obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
  have ha := oa.pos
  have hb := ob.pos
  have hc := oc.pos
  have hd0 := od.pos
  obtain ⟨i,hi⟩ := oa
  obtain ⟨j,hj⟩ := ob
  obtain ⟨k,hk⟩ := oc
  obtain ⟨x,hx⟩ : 2 ∣ a+b := by omega
  obtain ⟨y,hy⟩ : 2 ∣ a+c := by omega
  obtain ⟨z,hz⟩ : 2 ∣ b+c := by omega
  have hxy : IsSquare (x*y) := by
    apply squareCancelNat (by decide : 0 < 2)
    have hid : 2^2*(x*y) = a*d+b*c := by
      calc
        _ = (2*x)*(2*y) := by ring
        _ = _ := by rw [←hx,←hy,hd]; ring
    rw [hid]
    exact hP _ _ (by positivity) (by positivity) (by rw [hn]; ring)
  have hxz : IsSquare (x*z) := by
    apply squareCancelNat (by decide : 0 < 2)
    have hid : 2^2*(x*z) = b*d+a*c := by
      calc
        _ = (2*x)*(2*z) := by ring
        _ = _ := by rw [←hx,←hz,hd]; ring
    rw [hid]
    exact hP _ _ (by positivity) (by positivity) (by rw [hn]; ring)
  have hcop := Nat.coprime_of_squarefree_mul hsq.of_mul_left.of_mul_left
  have hs : IsSquare x := by
    apply squareOfTwoProducts (by omega) hxy hxz
    intro e ex ey ez
    have hea : e ∣ a := (Nat.dvd_add_left ez).mp (by
      rw [show a+z=x+y by omega]
      exact dvd_add ex ey)
    have heb : e ∣ b := (Nat.dvd_add_left ey).mp (by
      rw [show b+y=x+z by omega]
      exact dvd_add ex ez)
    have hdiv := Nat.dvd_gcd hea heb
    rw [hcop.gcd_eq_one] at hdiv
    exact Nat.eq_one_of_dvd_one hdiv
  obtain ⟨r,hr⟩ := hs
  exact ⟨r, by rw [pow_two, ← hr, hx]⟩

theorem consecutiveNotSq (k : ℕ) (hk : 0 < k) (hs : IsSquare (k*(k+1))) : False := by
  have hcop : k.Coprime (k+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hmain : ∀ m n : ℕ, 0 < m → m.Coprime n → IsSquare (m*n) → IsSquare m := by
    intro m n hm hmn hp
    apply squareOfTwoProducts hm hp hp
    intro e em en _
    have hdiv := Nat.dvd_gcd em en
    rw [hmn.gcd_eq_one] at hdiv
    exact Nat.eq_one_of_dvd_one hdiv
  obtain ⟨x,hx⟩ := hmain k (k+1) hk hcop hs
  obtain ⟨y,hy⟩ := hmain (k+1) k (by omega) hcop.symm (by rw [mul_comm]; exact hs)
  have hxy : x+1 ≤ y := by
    by_contra! h
    have hl := Nat.mul_le_mul (show y ≤ x by omega) (show y ≤ x by omega)
    omega
  have hp : 0 < x := by
    by_contra! hh
    have hh' : x=0 := by omega
    rw [hh',zero_mul] at hx
    omega
  have hl := Nat.mul_le_mul hxy hxy
  nlinarith only [hx,hy,hl,hp]

theorem sharedImpossible (n u v w r s : ℕ) (hsq : Squarefree n) (ho : Odd n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j))
    (hn : n=u*v*w*r*s) (hu : 2 ≤ u) (hvw : v < w)
    (hs : s=u*v+w+r) (hprod : u*w=v+r+s) : False := by
  obtain ⟨x,hx⟩ := degTwice n w r (u*v) s hsq ho hP (by rw [hn]; ring) (by omega)
  obtain ⟨y,hy⟩ := degTwice n v r s (u*w) hsq ho hP (by rw [hn]; ring) hprod
  rw [hn] at ho
  have hou := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp ho).1).1).1).1
  obtain ⟨k,hk⟩ := hou
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hvw.le
  have hk0 : 0 < k := by omega
  have hl0 : 0 < l := by omega
  have he : v+r=k*l := by
    rw [hk,hl] at hs hprod
    linarith only [hs,hprod]
  have he' : w+r=(k+1)*l := by rw [add_mul,one_mul]; omega
  apply consecutiveNotSq k hk0
  apply squareCancelNat hl0
  refine ⟨2*x*y,?_⟩
  calc
    _ = ((k+1)*l)*(k*l) := by ring
    _ = _ := by rw [←he,←he',hx,hy]; ring

theorem noSharedOrdered (n u v w r s : ℕ) (hsq : Squarefree n) (ho : Odd n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j))
    (hn : n=u*v*w*r*s) (hu : 2 ≤ u) (hvw : v < w)
    (h₁ : DegN (u*v) w r s) (h₂ : DegN (u*w) v r s) : False := by
  have huge : u*v + w < u*w + v := by
    have hl := Nat.mul_le_mul_right (w-v) hu
    have hh := Nat.mul_le_mul_left u hvw.le
    rw [Nat.mul_sub u] at hl
    omega
  have big := Nat.mul_le_mul_right w hu
  unfold DegN at h₁ h₂
  by_cases h : r ≤ s
  · exact sharedImpossible n u v w r s hsq ho hP hn hu hvw (by omega) (by omega)
  · exact sharedImpossible n u v w s r hsq ho hP (by rw [hn]; ring) hu hvw (by omega) (by omega)

theorem noShared (n u v w r s : ℕ) (hsq : Squarefree n) (ho : Odd n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j))
    (hn : n=u*v*w*r*s) (hu : 2 ≤ u) (hne : v ≠ w)
    (h₁ : DegN (u*v) w r s) (h₂ : DegN (u*w) v r s) : False := by
  rcases lt_or_gt_of_ne hne with hvw|hwv
  · exact noSharedOrdered n u v w r s hsq ho hP hn hu hvw h₁ h₂
  · exact noSharedOrdered n u w v r s hsq ho hP (by rw [hn]; ring) hu hwv h₂ h₁

end A235334.Five

-- Rule out the 1 + 4 split and sort the remaining 3 + 2 split.
namespace A235334.Five

open A235334.Four

theorem oneAgainstBlock (a b l G : ℕ) (ha : 17 ≤ a) (hb : 17 ≤ b) (hl : 17 ≤ l)
    (hba : b ≤ a) (hla : l ≤ a) (hc : a.Coprime (b*l))
    (hp : G.Prime) (hg : G = a*b*l+2 ∨ a*b*l = G+2)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = (a*b*l)*G → IsSquare (u+v)) :
    False := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hl' : 0 < l := by omega
  have hgp := hp.pos
  obtain ⟨X, hx⟩ := hP b (G*a*l) hb' (by positivity) (by ring)
  obtain ⟨Z, hz⟩ := hP l (G*a*b) hl' (by positivity) (by ring)
  obtain ⟨Y, hy⟩ := hP (b*l) (G*a) (by positivity) (by positivity) (by ring)
  have hw2 : (X*Z)^2 = (b+G*a*l)*(l+G*a*b) := by
    rw [mul_pow, pow_two X, pow_two Z, hx, hz]
  have hy2 : Y^2 = b*l+G*a := by rw [pow_two]; exact hy.symm
  have hn : ¬ a ∣ 4*(b*l) := by
    intro hd
    have ht := Nat.le_of_dvd (by decide : 0 < 4) (hc.dvd_of_dvd_mul_right hd)
    omega
  have hge : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (G : ℤ) = (a : ℤ)*b*l+2*e := by
    rcases hg with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [mul_one]
      exact_mod_cast h
    · have h' : (a : ℤ)*b*l = (G : ℤ)+2 := by exact_mod_cast h
      exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨e, he, h⟩ := hge
  exact opIntegerCase a b l ((X*Z : ℕ) : ℤ) Y e G
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hl)
    (by exact_mod_cast hba) (by exact_mod_cast hla) (by exact_mod_cast hn)
    hp he h (by positivity) (by positivity) (by exact_mod_cast hw2) (by exact_mod_cast hy2)

theorem oneAgainstTwoTwo (a b l G : ℕ)
    (hb : 17 ≤ b) (hl : 17 ≤ l) (hbl : b*l ≤ a)
    (hsq : Squarefree (a*b*l))
    (hp : G.Prime) (hg : G = a*b*l+2 ∨ a*b*l = G+2)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = a*b*l*G → IsSquare (u+v)) :
    False := by
  have hba := (Nat.le_mul_of_pos_right b (show 0 < l by omega)).trans hbl
  have hla := (Nat.le_mul_of_pos_left l (show 0 < b by omega)).trans hbl
  rw [Nat.mul_assoc] at hsq
  exact oneAgainstBlock a b l G (hb.trans hba) hb hl hba hla
    (Nat.coprime_of_squarefree_mul hsq) hp hg hP

theorem oneAgainstFour (m g : ℕ) (hsq : Squarefree (m*g))
    (hm4 : m.primeFactors.card = 4) (hg1 : g.primeFactors.card = 1)
    (hgap : g = m+2 ∨ m = g+2)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ m*g → 17 ≤ p)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = m*g → IsSquare (i+j)) :
    False := by
  obtain ⟨_, sm, sg⟩ := Nat.squarefree_mul_iff.mp hsq
  have pg := squarefreeCardOnePrime g sg hg1
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hset⟩ := Finset.card_eq_four.mp hm4
  have px : x.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have py : y.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have pz : z.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have pw : w.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have hprod : m = x*y*z*w := by
    have h := Nat.prod_primeFactors_of_squarefree sm
    have nx : x ∉ ({y,z,w} : Finset ℕ) := by simp [hxy,hxz,hxw]
    have ny : y ∉ ({z,w} : Finset ℕ) := by simp [hyz,hyw]
    rw [hset, Finset.prod_insert nx, Finset.prod_insert ny, Finset.prod_pair hzw] at h
    exact h.symm.trans (by ring)
  rcases le_total (z*w) (x*y) with h | h
  · rw [hprod] at sm hgap hbound hP
    exact oneAgainstTwoTwo (x*y) z w g (hbound z pz ⟨x*y*w*g, by ring⟩)
      (hbound w pw ⟨x*y*z*g, by ring⟩) h sm pg hgap hP
  · have hprod' : m = z*w*x*y := by rw [hprod]; ring
    rw [hprod'] at sm hgap hbound hP
    exact oneAgainstTwoTwo (z*w) x y g (hbound x px ⟨z*w*y*g, by ring⟩)
      (hbound y py ⟨z*w*x*g, by ring⟩) h sm pg hgap hP

theorem sortedThree (m : ℕ) (hs : Squarefree m) (hc : m.primeFactors.card = 3) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧ m = a*b*c := by
  obtain ⟨c,a,b,pc,pa,pb,hac,hbc,hnd,hprod⟩ := layoutThreeFactors m hs hc
  have hca : c ≠ a := fun h => hnd (by rw [h]; exact dvd_mul_right _ _)
  have hcb : c ≠ b := fun h => hnd (by rw [h]; exact dvd_mul_left _ _)
  have heq : m = a*b*c := by rw [hprod]; ring
  rw [heq] at hs
  have hab := (Nat.coprime_primes pa pb).mp (Nat.coprime_of_squarefree_mul hs.of_mul_left)
  by_cases h : a < b
  · exact ⟨a,b,c,pa,pb,pc,h,by omega,heq⟩
  · exact ⟨b,a,c,pb,pa,pc,by omega,by omega,by rw [heq,Nat.mul_comm a b]⟩

theorem twoAgainstThree (n m g : ℕ) (hsq : Squarefree n) (hn : n=m*g)
    (hm : m.primeFactors.card = 3) (hg : g.primeFactors.card = 2)
    (hgap : m+2=g ∨ g+2=m) :
    ∃ a b c x y : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ x.Prime ∧ y.Prime ∧
      a<b ∧ b<c ∧ x<y ∧ n=a*b*c*x*y ∧ (a*b*c+2=x*y ∨ x*y+2=a*b*c) := by
  rw [hn] at hsq
  obtain ⟨a,b,c,pa,pb,pc,hab,hbc,habc⟩ := sortedThree m hsq.of_mul_left hm
  obtain ⟨x,y,px,py,hxy,_,heq⟩ := layoutTwoFactors g hsq.of_mul_right hg
  rw [habc,heq] at hgap hn
  exact ⟨a,b,c,x,y,pa,pb,pc,px,py,hab,hbc,hxy,by rw [hn]; ring,hgap⟩

theorem layoutFive (t n : ℕ) (ht : 2 ≤ t) (hn : n=(2*t^2-1)*(2*t^2+1))
    (ht3 : 3∣t) (hsq : Squarefree n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = n → IsSquare (i+j))
    (hc : n.primeFactors.card=5) :
    ∃ a b c x y : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ x.Prime ∧ y.Prime ∧
      a<b ∧ b<c ∧ x<y ∧ n=a*b*c*x*y ∧ (a*b*c+2=x*y ∨ x*y+2=a*b*c) := by
  have hbound := layoutPrimeLower n (layoutThirtySix t n ht hn ht3) hP
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 1 < m := by dsimp [m]; omega
  have hg : 1 < g := by dsimp [g]; omega
  have hgap : m+2 = g := by dsimp [m,g]; omega
  change n = m*g at hn
  have hs := hsq
  rw [hn] at hs hc hbound hP
  have hcop := Nat.coprime_of_squarefree_mul hs
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hc
  have hmpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hgpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hg)
  by_cases hm4 : m.primeFactors.card = 4
  · exact False.elim (oneAgainstFour m g hs hm4 (by omega) (Or.inl hgap.symm) hbound hP)
  by_cases hg4 : g.primeFactors.card = 4
  · rw [Nat.mul_comm m g] at hs hbound hP
    exact False.elim (oneAgainstFour g m hs hg4 (by omega) (Or.inr hgap.symm) hbound hP)
  by_cases hm3 : m.primeFactors.card = 3
  · exact twoAgainstThree n m g hsq hn hm3 (by omega) (Or.inl hgap)
  · rw [Nat.mul_comm m g] at hn
    exact twoAgainstThree n g m hsq hn (by omega) (by omega) (Or.inr hgap)

end A235334.Five

-- Rational estimates for the two smallest primes.
namespace A235334.Five

theorem fcRatio (p M G : ℚ) (hp : 17 ≤ p) (hm : p*p*p ≤ M) (h : |M-G| ≤ 2) :
    0 < M/G ∧ M/G ≤ 1 + (1/p)^2 ∧ G/M ≤ 1 + (1/p)^2 := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  have hp0 : 0 < p := by linarith
  have hp2 : 2*p^2+2 ≤ p*p*p := by
    have h1 := mul_le_mul hp hp (by norm_num) hp0.le
    linarith only [h1, mul_le_mul_of_nonneg_right hp (sq_nonneg p)]
  have hm0 : 0 < M := by linarith only [hm, hp2, sq_nonneg p]
  have hg0 : 0 < G := by linarith only [hm, hp2, hhi, sq_pos_of_pos hp0]
  refine ⟨div_pos hm0 hg0, (div_le_iff₀ hg0).mpr ?_, (div_le_iff₀ hm0).mpr ?_⟩
  · have hb : 2 ≤ (1/p)^2 * G := by
      field_simp
      linarith only [hm,hhi,hp2]
    linarith only [hb,hhi]
  · have hb : 2 ≤ (1/p)^2 * M := by
      field_simp
      linarith only [hm,hp2]
    linarith only [hb,hlo]

theorem fcProduct (L x y c : ℚ) (hl : 0 < L) (hx : x ≤ L) (hy : y ≤ L)
    (h : x*y ≤ c*L) : x+y ≤ L+c := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy), h]

theorem fcSquareBound (L A : ℚ) (ha : 0 < A) (hl : 9/10 ≤ L)
    (hu : L ≤ 1) (hd : 1-L ≤ A) : (1-L^2)^2 ≤ 4*A^2 := by
  have hl0 : 0 < L := by linarith
  have hlo : 0 ≤ 1-L^2 := by linarith only [mul_le_mul hu hu hl0.le (by norm_num)]
  have hhi : 1-L^2 ≤ 2*A := by linarith only [sq_nonneg (1-L),hd]
  calc
    _ ≤ (2*A)^2 := (sq_le_sq₀ hlo (by positivity)).mpr hhi
    _ = _ := by ring

theorem fcTerm (A F X : ℚ) (hf : F ≤ 1 + A^2) (hl : 0 ≤ X) (hu : X ≤ 1) :
    F*X ≤ X+A^2 := by
  linarith only [mul_le_mul_of_nonneg_right hf hl, mul_le_mul_of_nonneg_left hu (sq_nonneg A)]

theorem fcDouble (A L F G X Y Z T : ℚ) (ha : 0 < A) (hau : A ≤ 1/17)
    (hl : 9/10 ≤ L) (hu : L ≤ 1)
    (hf : F ≤ 1+A^2) (hg : G ≤ 1+A^2)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hxl : X ≤ L) (hyl : Y ≤ L) (hzl : Z ≤ L)
    (hp : X*Y ≤ F*A*Z)
    (he : T^2 ≤ (1+F)*(A^2+Z^2)+(1+G)*(X^2+Y^2)) :
    T^2 ≤ 4*L^2+12*A^2 ∧ X+Y+Z ≤ 2*L+11/10*A := by
  have hl0 : 0 < L := by linarith
  have ha2 := (sq_le_sq₀ ha.le (show (0:ℚ) ≤ 1/17 by norm_num)).mpr hau
  have hfu : F ≤ 11/10 := by linarith only [ha2,hf]
  have hxy : X*Y ≤ 11/10*A*L := by
    apply hp.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfu ha.le) hzl hz.le (by positivity)
  have hs := fcProduct L X Y (11/10*A) hl0 hxl hyl hxy
  have hxy2 : X^2+Y^2 ≤ L^2+(11/10*A)^2 := by
    apply fcProduct _ _ _ _ (sq_pos_of_pos hl0)
      ((sq_le_sq₀ hx.le hl0.le).mpr hxl) ((sq_le_sq₀ hy.le hl0.le).mpr hyl)
    rw [← mul_pow, ← mul_pow]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hxy
  have hL2 := (sq_le_sq₀ hl0.le (show (0:ℚ) ≤ 1 by norm_num)).mpr hu
  have hZ2 := (sq_le_sq₀ hz.le hl0.le).mpr hzl
  have hX2 := (sq_le_sq₀ hx.le hl0.le).mpr hxl
  have hY2 := (sq_le_sq₀ hy.le hl0.le).mpr hyl
  refine ⟨?_, by linarith only [hs,hzl]⟩
  have haF := mul_le_mul_of_nonneg_right hfu (sq_nonneg A)
  have hzF := fcTerm A F (Z^2) hf (sq_nonneg Z) (by linarith only [hZ2,hL2])
  have hxG := fcTerm A G (X^2) hg (sq_nonneg X) (by linarith only [hX2,hL2])
  have hyG := fcTerm A G (Y^2) hg (sq_nonneg Y) (by linarith only [hY2,hL2])
  linarith only [he,haF,hzF,hxG,hyG,hZ2,hxy2,sq_nonneg A]

theorem fcSingle (A L F G X Y Z T : ℚ) (ha : 0 < A) (hau : A ≤ 1/17)
    (hl : 9/10 ≤ L) (hu : L ≤ 1) (hd : 1-L ≤ A)
    (hf : F ≤ 1+A^2) (hg : G ≤ 1+A^2)
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (hxl : X ≤ L) (hyl : Y ≤ L)
    (hp : Z = F*A*X*Y)
    (he : T^2 = A^2 + F*X^2*Y^2 + Z^2 + G + (1+F*A^2)*(X^2+Y^2)) :
    T^2 ≤ 4*L^2+12*A^2 ∧ X+Y+Z ≤ 2*L+11/10*A := by
  have hl0 : 0 < L := by linarith
  have ha2 := (sq_le_sq₀ ha.le (show (0:ℚ) ≤ 1/17 by norm_num)).mpr hau
  have hfu : F ≤ 11/10 := by linarith only [ha2,hf]
  have hL2 := (sq_le_sq₀ hl0.le (show (0:ℚ) ≤ 1 by norm_num)).mpr hu
  have hX2 := (sq_le_sq₀ hx.le hl0.le).mpr hxl
  have hY2 := (sq_le_sq₀ hy.le hl0.le).mpr hyl
  have hxy := mul_le_mul hX2 hY2 (sq_nonneg Y) (sq_nonneg L)
  have hzu : Z ≤ 11/10*A := by
    rw [hp]
    calc
      _ ≤ 11/10*A*1*1 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hfu ha.le)
          (hxl.trans hu) hx.le (by positivity)) (hyl.trans hu) hy.le (by positivity)
      _ = _ := by ring
  refine ⟨?_, by linarith only [hzu,hxl,hyl]⟩
  have hZ2 := (sq_le_sq₀ hz.le (show 0 ≤ 11/10*A by positivity)).mpr hzu
  have hxy1 := mul_le_mul hL2 hL2 (sq_nonneg L) (sq_nonneg 1)
  have hF := fcTerm A F (X^2*Y^2) hf (by positivity) (by linarith only [hxy,hxy1])
  have hF2 := mul_le_mul (mul_le_mul_of_nonneg_right hfu (sq_nonneg A))
    (show X^2+Y^2 ≤ 2 by linarith only [hX2,hY2,hL2]) (by positivity) (by positivity)
  have hgap := fcSquareBound L A ha hl hu hd
  linarith only [he,hZ2,hF,hF2,hg,hX2,hY2,hxy,hgap,sq_nonneg A]

theorem fcRoot (A L T : ℚ) (ha : 0 < A) (hau : A ≤ 1/17)
    (hl : 9/10 ≤ L) (h : T^2 ≤ 4*L^2+12*A^2) :
    T < 2*L+A/3 := by
  have hl0 : 0 < L := by linarith
  have ha2 := mul_le_mul_of_nonneg_right hau ha.le
  have haL := mul_le_mul_of_nonneg_right hl ha.le
  by_contra! hbad
  have hs := (sq_le_sq₀ (show 0 ≤ 2*L+A/3 by positivity) (show 0 ≤ T by linarith)).mpr hbad
  linarith only [hs, h, ha2, haL, ha]

theorem fcJoin (p q x y z Q R L : ℚ) (hp : 17 ≤ p) (hpq : p+2 ≤ q)
    (hx : q+2 ≤ x) (hy : q+2 ≤ y) (hz : q+2 ≤ z)
    (hl : 9/10 ≤ L) (hu : L ≤ 1) (hd : 1-L ≤ 1/p)
    (hsmall : q/(q+2) ≤ L)
    (hgap : |p*q*z-x*y| ≤ 2 ∨ |p*x*y-q*z| ≤ 2)
    (hsq : Q^2 = (p*q*x + y*z)*(p*q*y + x*z)*(p*q*z + x*y))
    (hR : R ≤ x*y*z + p*q*y*z + p*q*x*z + p*q*x*y) :
    Q/(p*x*y*z) < 2*L + (1/p)/3 ∧ (Q+R)/(p*x*y*z) < 4*L+5/2*(1/p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have ha : 0 < 1/p := by positivity
  have hau : 1/p ≤ 1/17 := by
    rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℚ)<17)]
    linarith
  have hxl := (div_le_div_of_nonneg_left hq0.le (by positivity : 0 < q+2) hx).trans hsmall
  have hyl := (div_le_div_of_nonneg_left hq0.le (by positivity : 0 < q+2) hy).trans hsmall
  have hzl := (div_le_div_of_nonneg_left hq0.le (by positivity : 0 < q+2) hz).trans hsmall
  have hn : 0 < p*x*y*z := by positivity
  have hr : R/(p*x*y*z) ≤ 1/p + q/x + q/y + q/z := by
    calc
      _ ≤ (x*y*z + p*q*y*z + p*q*x*z + p*q*x*y)/(p*x*y*z) :=
        div_le_div_of_nonneg_right hR hn.le
      _ = _ := by field_simp
  have hboth : (Q/(p*x*y*z))^2 ≤ 4*L^2+12*(1/p)^2 ∧
      q/x+q/y+q/z ≤ 2*L+11/10*(1/p) := by
    rcases hgap with h|h
    · have hm : p*p*p ≤ p*q*z := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith : p ≤ q) hp0.le)
        (by linarith) hp0.le (by positivity)
      obtain ⟨_,hf,hg⟩ := fcRatio p (p*q*z) (x*y) hp hm h
      refine fcDouble (1/p) L (p*q*z/(x*y)) (x*y/(p*q*z)) (q/x) (q/y) (q/z)
        (Q/(p*x*y*z)) ha hau hl hu hf hg (by positivity) (by positivity) (by positivity)
        hxl hyl hzl (le_of_eq ?_) (le_of_eq ?_)
      · field_simp
      · rw [div_pow, hsq]
        field_simp
        ring
    · have hm : p*p*p ≤ p*x*y := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith : p ≤ x) hp0.le)
        (by linarith) hp0.le (by positivity)
      obtain ⟨_,hf,hg⟩ := fcRatio p (p*x*y) (q*z) hp hm h
      refine fcSingle (1/p) L (p*x*y/(q*z)) (q*z/(p*x*y)) (q/x) (q/y) (q/z)
        (Q/(p*x*y*z)) ha hau hl hu hd hf hg (by positivity) (by positivity) (by positivity)
        hxl hyl ?_ ?_
      · field_simp
      · rw [div_pow, hsq]
        field_simp
        ring
  have ht := fcRoot (1/p) L (Q/(p*x*y*z)) ha hau hl hboth.1
  refine ⟨ht,?_⟩
  rw [add_div]
  linarith only [ht,hr,hboth.2,ha]

theorem fiveCloseStart (p q x y z Q R : ℚ) (hp : 17 ≤ p) (hpq : p+2 ≤ q)
    (hx : q+2 ≤ x) (hy : q+2 ≤ y) (hz : q+2 ≤ z)
    (hgap : |p*q*z-x*y| ≤ 2 ∨ |p*x*y-q*z| ≤ 2)
    (hsq : Q^2 = (p*q*x + y*z)*(p*q*y + x*z)*(p*q*z + x*y))
    (hR : R ≤ x*y*z + p*q*y*z + p*q*x*z + p*q*x*y) :
    Q < 2*q*x*y*z ∧ Q + R < 5*p*x*y*z := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have ha : 0 < 1/p := by positivity
  have hau : 1/p ≤ 1/17 := by
    rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℚ)<17)]
    linarith
  have hn : 0 < p*x*y*z := by positivity
  obtain ⟨hQ,hQR⟩ := fcJoin p q x y z Q R 1 hp hpq hx hy hz (by norm_num) le_rfl
    (by linarith only [ha]) (by rw [div_le_iff₀ (by positivity : 0 < q+2)]; linarith) hgap hsq hR
  constructor
  · have ht : 2*1 + (1/p)/3 ≤ 2*q/p := by field_simp; linarith only [hpq]
    have h := (div_lt_iff₀ hn).mp (hQ.trans_le ht)
    rwa [show 2*q/p*(p*x*y*z) = 2*q*x*y*z by field_simp] at h
  · have ht : 4*1+5/2*(1/p) ≤ 5 := by linarith only [hau]
    linarith only [(div_lt_iff₀ hn).mp (hQR.trans_le ht)]

theorem fiveClose (p q x y z Q R : ℚ) (hp : 17 ≤ p) (hpq : p+2 ≤ q)
    (hqp : q ≤ 2*p+1) (hx : q+2 ≤ x) (hy : q+2 ≤ y) (hz : q+2 ≤ z)
    (hgap : |p*q*z-x*y| ≤ 2 ∨ |p*x*y-q*z| ≤ 2)
    (hsq : Q^2 = (p*q*x + y*z)*(p*q*y + x*z)*(p*q*z + x*y))
    (hR : R ≤ x*y*z + p*q*y*z + p*q*x*z + p*q*x*y) :
    Q + R < 4*p*x*y*z := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have ha : 0 < 1/p := by positivity
  have hau : 1/p ≤ 1/17 := by
    rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℚ)<17)]
    linarith
  have hn : 0 < p*x*y*z := by positivity
  let L := 1 - 3/4*(1/p)
  have hl : 9/10 ≤ L := by dsimp [L]; linarith only [hau]
  have hu : L ≤ 1 := by dsimp [L]; linarith only [ha]
  have hd : 1-L ≤ 1/p := by dsimp [L]; linarith only [ha]
  have hsmall : q/(q+2) ≤ L := by
    dsimp [L]
    field_simp
    linarith only [hp,hqp]
  have h := (fcJoin p q x y z Q R L hp hpq hx hy hz hl hu hd hsmall hgap hsq hR).2
  have ht : 4*L+5/2*(1/p) ≤ 4 := by dsimp [L]; linarith only [ha]
  linarith only [(div_lt_iff₀ hn).mp (h.trans_le ht)]

end A235334.Five

-- Prime residues modulo 9, spacing, and the step equation over the rationals.
namespace A235334.Five
open A235334.Four

structure Assm (n : ℕ) : Prop where
  sq : Squarefree n
  odd : Odd n
  hf : 36 ∣ n+1
  pair : ∀ i j : ℕ, 0 < i → 0 < j → i*j = n → IsSquare (i+j)

structure Good (p : ℕ) : Prop where
  pr : p.Prime
  lb : 17 ≤ p
  res : p%9=1 ∨ p%9=8

theorem Good.odd {p : ℕ} (hp : Good p) : Odd (p:ℤ) :=
  primeOddInt _ hp.pr (by have := hp.lb; omega)

theorem goodFactor {n p : ℕ} (H : Assm n) (hp : p.Prime) (hd : p ∣ n) : Good p := by
  refine ⟨hp,layoutPrimeLower n H.hf H.pair p hp hd,?_⟩
  obtain ⟨k,hk⟩ := hd
  have hn := H.hf
  rw [hk] at hn
  have hkp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega, mul_zero] at hn
    omega
  obtain ⟨r,hr⟩ := H.pair p k hp.pos hkp hk.symm
  have hm := layoutSumModThree p k (by omega)
  have h3 : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (n := 2) (by
    rw [pow_two, ← hr]
    omega)
  have h9 : 9 ∣ p+k := by
    obtain ⟨z,hz⟩ := h3
    exact ⟨z*z, by rw [hr,hz]; ring⟩
  have hh := dvd_mul_of_dvd_right h9 p
  rw [mul_add] at hh
  have hp9 : p*p%9=1 := by omega
  rw [Nat.mul_mod] at hp9
  have aux : ∀ i : Fin 9, i.val*i.val%9=1 → i.val=1 ∨ i.val=8 := by decide
  exact aux ⟨p%9,by omega⟩ hp9

theorem avoidProductSq {n a b z : ℕ} (h : Squarefree n) (pa : a.Prime) (hn : n=a*b*z) :
    ¬ (a:ℤ) ∣ (b:ℤ) := by
  rw [hn] at h
  have ha := Nat.coprime_of_squarefree_mul (Nat.squarefree_mul_iff.mp h).2.1
  exact fun hd => pa.coprime_iff_not_dvd.mp ha (Int.natCast_dvd_natCast.mp hd)

theorem avoidProduct {n a b z : ℕ} (H : Assm n) (pa : a.Prime) (hn : n=a*b*z) :
    ¬ (a:ℤ) ∣ (b:ℤ) := by
  exact avoidProductSq H.sq pa hn

theorem gapTwo {n a b z : ℕ} (H : Assm n) (pa : Good a) (pb : Good b)
    (hn : n=a*b*z) : a+2 ≤ b ∨ b+2 ≤ a := by
  have hne : a ≠ b := by
    intro he
    exact avoidProduct H pa.pr hn (by rw [he])
  obtain ⟨i,hi⟩ := pa.odd
  obtain ⟨j,hj⟩ := pb.odd
  omega

def SqQ (u v b c d Q : ℚ) : Prop :=
  Q^2 = (u*v*b+c*d)*(u*v*c+b*d)*(u*v*d+b*c)

def UnitSign (x : ℚ) := x=1 ∨ x= -1

def Step (u v b c d : ℕ) (Q : ℚ) : Prop :=
  ∃ (k : ℤ) (A B C D : ℚ), 1 ≤ k ∧ UnitSign A ∧ UnitSign B ∧ UnitSign C ∧ UnitSign D ∧
    ((v:ℤ) = 2*k*u+1 ∨ (v:ℤ) = 2*k*u-1) ∧
    (v:ℚ) = 2*(k:ℚ)*u-A ∧
    Q+(A*(b*c*d)+B*(u*v*c*d)+C*(u*v*b*d)+D*(u*v*b*c)) = 4*(k:ℚ)*u*b*c*d

theorem toUnit {x : ℤ} (hx : PM x) : UnitSign (x:ℚ) := by
  rcases hx with h|h <;> rw [h] <;> norm_num [UnitSign]

theorem chooseQGeneral {n : ℕ} (hs : Squarefree n) (hfour : 4 ∣ n+1)
    (pairs : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j)) (u v b c d : ℕ)
    (pu : u.Prime) (pv : v.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (lu : 3 ≤ u) (lv : 17 ≤ v) (lb : 17 ≤ b) (lc : 17 ≤ c) (ld : 17 ≤ d)
    (hn : n=u*v*b*c*d) :
    ∃ Q : ℚ, 0 ≤ Q ∧ SqQ u v b c d Q ∧
      (Q < 2*(v:ℚ)*b*c*d → DegN (u*v) b c d ∨ Step u v b c d Q) := by
  have u0 := pu.pos
  have v0 := pv.pos
  have b0 := pb.pos
  have c0 := pc.pos
  have d0 := pd.pos
  obtain ⟨X,hX,eX⟩ := takeRoot n (u*v*b) (c*d) pairs (by positivity) (by positivity) (by rw [hn]; ring)
  obtain ⟨Y,hY,eY⟩ := takeRoot n (u*v*c) (b*d) pairs (by positivity) (by positivity) (by rw [hn]; ring)
  obtain ⟨Z,hZ,eZ⟩ := takeRoot n (u*v*d) (b*c) pairs (by positivity) (by positivity) (by rw [hn]; ring)
  push_cast at eX eY eZ
  let Q := X*Y*Z
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have eq : Q^2 = ((u:ℤ)*v*b+c*d)*((u:ℤ)*v*c+b*d)*((u:ℤ)*v*d+b*c) := by
    dsimp [Q]
    simp only [mul_pow, eX, eY, eZ]
  have eq' : SqQ u v b c d Q := by unfold SqQ; exact_mod_cast eq
  refine ⟨Q, by exact_mod_cast hQ, eq', ?_⟩
  intro sm
  have hf : (4:ℤ) ∣ (u:ℤ)*v*b*c*d+1 := by
    have h := hfour
    rw [hn] at h
    have h4 : 4 ∣ u*v*b*c*d+1 := by omega
    exact_mod_cast h4
  have fq : 4 ∣ Q := fourQ (qEven (((primeOddInt u pu (by omega)).mul (primeOddInt v pv (by omega))).mul (primeOddInt b pb (by omega))) ((primeOddInt c pc (by omega)).mul (primeOddInt d pd (by omega))) eX)
    (qEven (((primeOddInt u pu (by omega)).mul (primeOddInt v pv (by omega))).mul (primeOddInt c pc (by omega))) ((primeOddInt b pb (by omega)).mul (primeOddInt d pd (by omega))) eY)
  have nu := avoidProductSq (b:=b*c*d) (z:=v) hs pu (by rw [hn]; ring)
  have nv := avoidProductSq (b:=b*c*d) (z:=u) hs pv (by rw [hn]; ring)
  push_cast at nu nv
  have res := mergeFive u v b c d Q
    (Nat.prime_iff_prime_int.mp pu) (Nat.prime_iff_prime_int.mp pv)
    (Nat.prime_iff_prime_int.mp pb) (Nat.prime_iff_prime_int.mp pc)
    (Nat.prime_iff_prime_int.mp pd) nu nv
    (avoidProductSq (z:=b*c*d) hs pu (by rw [hn]; ring))
    (avoidProductSq (z:=u*v*d) hs pc (by rw [hn]; ring))
    (avoidProductSq (z:=u*v*c) hs pd (by rw [hn]; ring))
    (avoidProductSq (z:=u*v*b) hs pd (by rw [hn]; ring))
    (by exact_mod_cast lu) (by exact_mod_cast lv) (by exact_mod_cast lb)
    (by exact_mod_cast lc) (by exact_mod_cast ld) (primeOddInt u pu (by omega)) (primeOddInt v pv (by omega)) (primeOddInt b pb (by omega)) (primeOddInt c pc (by omega)) (primeOddInt d pd (by omega))
    hf hQ fq eq (by exact_mod_cast sm)
  rcases res with deg | ⟨k,A,B,C,D,hk,sa,sb,sc,sd,_,he,heq⟩
  · left
    unfold Deg at deg
    unfold DegN
    exact_mod_cast deg
  · right
    have hor : (v:ℤ)=2*k*u+1 ∨ (v:ℤ)=2*k*u-1 := by rcases sa with h|h <;> omega
    refine ⟨k,A,B,C,D,hk,toUnit sa,toUnit sb,toUnit sc,toUnit sd,hor,?_,?_⟩
    · exact_mod_cast he
    · exact_mod_cast heq

theorem chooseQ {n : ℕ} (H : Assm n) (u v b c d : ℕ)
    (hu : Good u) (hv : Good v) (hb : Good b) (hc : Good c) (hd : Good d)
    (hn : n=u*v*b*c*d) :
    ∃ Q : ℚ, 0 ≤ Q ∧ SqQ u v b c d Q ∧
      (Q < 2*(v:ℚ)*b*c*d → DegN (u*v) b c d ∨ Step u v b c d Q) := by
  have hf := H.hf
  exact chooseQGeneral H.sq (by omega) H.pair u v b c d hu.pr hv.pr hb.pr hc.pr hd.pr
    (by have := hu.lb; omega) hv.lb hb.lb hc.lb hd.lb hn

end A235334.Five

-- The smallest prime cannot belong to the two-prime side.
namespace A235334.Five

open A235334.Four

theorem crossFirst (p d t c : ℚ) (hp : 17 ≤ p) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (hc : p+2 ≤ c) (hgap : t*c ≤ p*d+2) :
    p*(p*t+c*d) ≤ (2*p-1)*(c*d) := by
  have hpp := mul_le_mul_of_nonneg_left hp (show 0 ≤ p by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ t by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hc hd
  have h₃ : t*(p+2)-2 ≤ p*d := by linarith only [hgap,h₁]
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ p+2 by linarith))
  have h₅ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ p-1 by linarith))
  have h₆ := mul_le_mul_of_nonneg_right ht (show 0 ≤ 3*p^2-4 by linarith only [hpp,hp])
  apply le_of_mul_le_mul_left _ (show 0 < p by linarith)
  linarith only [h₄,h₅,h₆,hpp,hp]

theorem crossThird (p d v t : ℚ) (hp : 17 ≤ p) (hv : p ≤ v) (ht : 4 ≤ t)
    (hgap : p*d ≤ v*t+2) : p*(p*v*d+t) ≤ (p+1)*(v*v*t) := by
  have hp0 : 0 ≤ p := by linarith
  have hv0 : 0 ≤ v := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hgap (mul_nonneg hp0 hv0)
  have h₂ := mul_le_mul_of_nonneg_right hv hv0
  have h₃ : 2*p ≤ v*v := by
    linarith only [mul_le_mul hv (show 2 ≤ v by linarith) (by norm_num) hv0]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ t by linarith)
  have h₅ := mul_le_mul_of_nonneg_left ht (mul_nonneg hv0 hv0)
  linarith only [h₁,h₂,h₄,h₅]

theorem crossEstimate (p d v b c Q : ℚ)
    (hp : 17 ≤ p) (hd : 17 ≤ d) (hv : p+2 ≤ v) (hb : p+2 ≤ b) (hc : p+2 ≤ c)
    (hlo : v*b*c ≤ p*d+2) (hhi : p*d ≤ v*b*c+2) (hq : SqQ p v b c d Q) :
    Q < 2*v*b*c*d := by
  have hp0 : 0 < p := by linarith
  have hd0 : 0 < d := by linarith
  have hv0 : 0 < v := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have h₁ : p*(p*v*b+c*d) ≤ (2*p-1)*(c*d) := by
    rw [mul_assoc p v b]
    apply crossFirst p d (v*b) c hp hd0.le _ hc hlo
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h₂ : p*(p*v*c+b*d) ≤ (2*p-1)*(b*d) := by
    rw [mul_assoc p v c]
    apply crossFirst p d (v*c) b hp hd0.le _ hb (by linarith only [hlo])
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have ht : 4 ≤ b*c := by
    have h := mul_le_mul (show 2 ≤ b by linarith) (show 2 ≤ c by linarith)
      (by norm_num) hb0.le
    linarith only [h]
  have h₃ := crossThird p d v (b*c) hp (by linarith only [hv]) ht (by linarith only [hhi])
  have hx : (2*p-1)^2*(p+1) < 4*p^3 := by
    linarith only [hp,mul_le_mul_of_nonneg_left hp hp0.le]
  have hs : p^3*Q^2 < p^3*(2*v*b*c*d)^2 := by
    unfold SqQ at hq
    have hpm : 0 < 2*p-1 := by linarith
    calc
      _ = p*(p*v*b+c*d)*(p*(p*v*c+b*d))*(p*(p*v*d+b*c)) := by rw [hq]; ring
      _ ≤ (2*p-1)*(c*d)*((2*p-1)*(b*d))*((p+1)*(v*v*(b*c))) :=
        mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
          (by positivity) (by positivity)
      _ = (2*p-1)^2*(p+1)*(v*b*c*d)^2 := by ring
      _ < 4*p^3*(v*b*c*d)^2 := mul_lt_mul_of_pos_right hx (by positivity)
      _ = p^3*(2*v*b*c*d)^2 := by ring
  by_contra! h
  have hsq := mul_le_mul h h (by positivity) (le_trans (by positivity) h)
  exact (not_le_of_gt hs) (mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hsq)
    (by positivity))

theorem crossNotDeg (p d v b c : ℕ) (hp : 17 ≤ p)
    (h1 : p+2 ≤ v) (h2 : p+2 ≤ b) (h3 : p+2 ≤ c) (hlo : v*b*c ≤ p*d+2) :
    ¬ DegN (p*v) b c d := by
  have hbc : p*p+(b+c) ≤ b*c := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h2
    rw [hk]
    linarith only [Nat.mul_le_mul_left p h3, Nat.mul_le_mul_left k h3,
      Nat.zero_le (k*p), hp, h3]
  have hlt : p*v+b+c < d := by
    by_contra! he
    have h₁ := Nat.mul_le_mul_left v hbc
    have h₂ := Nat.mul_le_mul_right (b+c) h1
    have h₃ := Nat.mul_le_mul_left p he
    linarith only [h₁,h₂,h₃,hlo,hp,h2,h3]
  unfold DegN
  omega

theorem crossSign {n : ℕ} (H : Assm n) (p d v b c : ℕ)
    (hp : Good p) (hd : Good d) (hv : Good v) (hb : Good b) (hc : Good c)
    (hn : n=p*d*v*b*c) (gap : p*d+2=v*b*c ∨ v*b*c+2=p*d)
    (h1 : p+2 ≤ v) (h2 : p+2 ≤ b) (h3 : p+2 ≤ c) :
    ∃ s : ℤ, PM s ∧ (p:ℤ) ∣ (v:ℤ)-s := by
  have hlo : v*b*c ≤ p*d+2 := by omega
  have hhi : p*d ≤ v*b*c+2 := by omega
  obtain ⟨Q,_,hq,hstep⟩ :=
    chooseQ H p v b c d hp hv hb hc hd (by rw [hn]; ring)
  have hlt := crossEstimate p d v b c Q (by exact_mod_cast hp.lb)
    (by exact_mod_cast hd.lb) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3) (by exact_mod_cast hlo) (by exact_mod_cast hhi) hq
  have nd := crossNotDeg p d v b c hp.lb h1 h2 h3 hlo
  obtain ⟨k,_,_,_,_,_,_,_,_,_,hpm,_,_⟩ := (hstep hlt).resolve_left nd
  rcases hpm with h|h
  · exact ⟨1,Or.inl rfl,2*k,by rw [h]; ring⟩
  · exact ⟨-1,Or.inr rfl,2*k,by rw [h]; ring⟩

theorem crossReject {n : ℕ} (H : Assm n) (p d v b c : ℕ)
    (hp : Good p) (hd : Good d) (hv : Good v) (hb : Good b) (hc : Good c)
    (hn : n=p*d*v*b*c) (gap : p*d+2=v*b*c ∨ v*b*c+2=p*d)
    (h1 : p+2 ≤ v) (h2 : p+2 ≤ b) (h3 : p+2 ≤ c) : False := by
  obtain ⟨i,si,hi⟩ := crossSign H p d v b c hp hd hv hb hc hn gap h1 h2 h3
  obtain ⟨j,sj,hj⟩ := crossSign H p d b v c hp hd hb hv hc
    (by rw [hn]; ring) (by rw [mul_comm b v]; exact gap) h2 h1 h3
  obtain ⟨k,sk,hk⟩ := crossSign H p d c b v hp hd hc hb hv
    (by rw [hn]; ring) (by rw [show c*b*v = v*b*c by ring]; exact gap) h3 h2 h1
  have sm : i*j*k = 1 ∨ i*j*k = -1 := pmMul (pmMul si sj) sk
  have hdiv := mulResidual (mulResidual hi hj) hk
  have h := dvd_sub hdiv (dvd_mul_right (p:ℤ) (d:ℤ))
  have hpm : (v:ℤ)*b*c = (p:ℤ)*d+2 ∨ (v:ℤ)*b*c+2=(p:ℤ)*d := by
    rcases gap with g|g
    · exact Or.inl (by exact_mod_cast g.symm)
    · exact Or.inr (by exact_mod_cast g)
  have hp17 := hp.lb
  have hz := tinyDiv (by omega) (by omega) (by omega) h
  omega

end A235334.Five

-- When the minimum lies on the three-prime side, the first pair degenerates.
namespace A235334.Five

theorem alignedStart (p q x y z Q : ℚ) (hp : 17 ≤ p) (hpq : p+2 ≤ q)
    (hx : q+2 ≤ x) (hy : q+2 ≤ y) (hz : q+2 ≤ z)
    (gap : |p*q*z-x*y| ≤ 2) (e : SqQ p z q x y Q) :
    Q < 2*z*q*x*y := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have ha : 0 < 1/p := by positivity
  have hau : 1/p ≤ 1/17 := by
    rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℚ)<17)]
    linarith
  let L := 1 - 3/4*(1/p)
  have hl : 9/10 ≤ L := by dsimp [L]; linarith only [hau]
  have hu : L ≤ 1 := by dsimp [L]; linarith only [ha]
  have hL : p/q ≤ L := by
    calc
      _ ≤ p/(p+2) := div_le_div_of_nonneg_left hp0.le (by positivity) hpq
      _ ≤ L := by dsimp [L]; field_simp; linarith
  have hm : p*p*p ≤ p*q*z := mul_le_mul
    (mul_le_mul_of_nonneg_left (by linarith : p ≤ q) hp0.le) (by linarith) hp0.le (by positivity)
  obtain ⟨hf0,hf,hg⟩ := fcRatio p (p*q*z) (x*y) hp hm gap
  have hxl := (div_le_div_of_nonneg_left hp0.le hq0 (by linarith : q ≤ x)).trans hL
  have hyl := (div_le_div_of_nonneg_left hp0.le hq0 (by linarith : q ≤ y)).trans hL
  have hz' := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by norm_num) hp0 (by linarith : p ≤ z)
  have hq' : (Q/(z*q*x*y))^2 ≤ 4*L^2+12*(1/p)^2 := by
    refine (fcDouble (1/p) L (p*q*z/(x*y)) (x*y/(p*q*z)) (p/x) (p/y) (p/q)
      (Q/(z*q*x*y)) ha hau hl hu hf hg (by positivity) (by positivity) (by positivity)
      hxl hyl hL ?_ ?_).1
    · calc
        _ = (p*q*z/(x*y))*(1/z)*(p/q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hf0.le) (by positivity)
    · calc
        _ = (1+p*q*z/(x*y))*((1/z)^2+(p/q)^2)+(1+x*y/(p*q*z))*((p/x)^2+(p/y)^2) := by
          unfold SqQ at e
          rw [div_pow,e]
          field_simp
          ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add ((sq_le_sq₀ (by positivity) ha.le).mpr hz') le_rfl) (by positivity)) le_rfl
  have h := fcRoot (1/p) L (Q/(z*q*x*y)) ha hau hl hq'
  have ht : 2*L+(1/p)/3 ≤ 2 := by dsimp [L]; linarith only [ha]
  linarith only [(div_lt_iff₀ (show 0 < z*q*x*y by positivity)).mp (h.trans_le ht)]

theorem alignedNatGap {a b : ℕ} (gap : a+2=b ∨ b+2=a) :
    |(a:ℚ)-b| ≤ 2 := by
  have h : (a:ℚ)+2=b ∨ (b:ℚ)+2=a := by exact_mod_cast gap
  rcases h with h|h <;> apply abs_le.mpr <;> constructor <;> linarith only [h]

theorem alignedSign {s : ℚ} (hs : UnitSign s) {w : ℚ} (hw : 0 ≤ w) :
    s*w ≤ w := by
  rcases hs with h|h <;> rw [h] <;> linarith only [hw]

theorem forceDeg {n : ℕ} (H : Assm n) (p q x y z : ℕ)
    (hp : Good p) (hq : Good q) (hx : Good x) (hy : Good y) (hz : Good z)
    (hn : n=p*q*x*y*z) (hpq : p+2 ≤ q)
    (hqx : q+2 ≤ x) (hqy : q+2 ≤ y) (hqz : q+2 ≤ z)
    (gap : (p*q*z+2=x*y ∨ x*y+2=p*q*z) ∨ (p*x*y+2=q*z ∨ q*z+2=p*x*y)) :
    DegN (p*q) x y z := by
  obtain ⟨Q,_,hsq,hstep⟩ := chooseQ H p q x y z hp hq hx hy hz hn
  have gap' : |(p:ℚ)*q*z-(x:ℚ)*y| ≤ 2 ∨ |(p:ℚ)*x*y-(q:ℚ)*z| ≤ 2 := by
    rcases gap with h|h
    · left
      simpa only [Nat.cast_mul] using alignedNatGap h
    · right
      simpa only [Nat.cast_mul] using alignedNatGap h
  have hp17 : 17 ≤ (p:ℚ) := by exact_mod_cast hp.lb
  have hpq' : (p:ℚ)+2 ≤ q := by exact_mod_cast hpq
  have hqx' : (q:ℚ)+2 ≤ x := by exact_mod_cast hqx
  have hqy' : (q:ℚ)+2 ≤ y := by exact_mod_cast hqy
  have hqz' : (q:ℚ)+2 ≤ z := by exact_mod_cast hqz
  have hp0 := hp.pr.pos
  have hx0 := hx.pr.pos
  have hy0 := hy.pr.pos
  have hz0 := hz.pr.pos
  let R := (x:ℚ)*y*z + (p:ℚ)*q*y*z + (p:ℚ)*q*x*z + (p:ℚ)*q*x*y
  obtain ⟨hsm,hqr⟩ := fiveCloseStart p q x y z Q R hp17 hpq' hqx' hqy' hqz' gap' hsq le_rfl
  rcases hstep hsm with h|⟨k,A,B,C,D,hk,sa,sb,sc,sd,_,hv,he⟩
  · exact h
  have hlow : 4*(k:ℚ)*p*x*y*z ≤ Q+R := by
    dsimp [R]
    rw [← he]
    exact add_le_add le_rfl (add_le_add (add_le_add (add_le_add
      (alignedSign sa (by positivity)) (alignedSign sb (by positivity)))
      (alignedSign sc (by positivity))) (alignedSign sd (by positivity)))
  have hpos : 0 < (p:ℚ)*x*y*z := by positivity
  have hk1 : k = 1 := by
    by_contra h
    have hk2 : 2 ≤ (k:ℚ) := by exact_mod_cast (show (2:ℤ) ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right hk2 hpos.le, hlow,hqr,hpos]
  have hqp : (q:ℚ) ≤ 2*p+1 := by
    rw [hk1, Int.cast_one] at hv
    rcases sa with h|h <;> linarith only [hv,h]
  have htop := fiveClose p q x y z Q R hp17 hpq' hqp hqx' hqy' hqz' gap' hsq le_rfl
  rw [hk1, Int.cast_one, mul_one] at hlow
  exact False.elim (not_lt_of_ge hlow htop)

end A235334.Five

-- Consequences of the step equation for primes congruent to 1 or -1 modulo 9.
namespace A235334.Five

-- §4. The residue condition on the step applies only away from 3.
theorem stepFar {u v b c d : ℕ} {Q : ℚ} (hu : Good u) (hv : Good v)
    (he : Step u v b c d Q) : v ≤ 2*u+1 ∨ 16*u ≤ v+1 := by
  obtain ⟨k,_,_,_,_,hk,_,_,_,_,hor,_,_⟩ := he
  by_cases h8 : 8 ≤ k
  · right
    have hm := mul_le_mul_of_nonneg_right h8 (show (0:ℤ) ≤ u by omega)
    have ht : 16*(u:ℤ) ≤ (v:ℤ)+1 := by
      rcases hor with h|h <;> linarith only [h,hm]
    exact_mod_cast ht
  have ru := hu.res
  have rv := hv.res
  left
  interval_cases k <;> norm_num at hor <;> omega

theorem stepSigned {a x : ℚ} (ha : UnitSign a) (hx : 0 ≤ x) : -x ≤ a*x ∧ a*x ≤ x := by
  rcases ha with h|h <;> rw [h] <;> constructor <;> linarith

theorem stepBounds {u v b c d : ℕ} {Q : ℚ} (hv : Good v) (hb : Good b) (hc : Good c)
    (hd : Good d) (he : Step u v b c d Q) :
    ∃ B : ℚ, UnitSign B ∧
      Q/(v*b*c*d)+B*((u:ℚ)/b)-1/v-(u:ℚ)/c-(u:ℚ)/d ≤ 2+2/(v:ℚ) ∧
      2-2/(v:ℚ) ≤ Q/(v*b*c*d)+B*((u:ℚ)/b)+1/v+(u:ℚ)/c+(u:ℚ)/d := by
  obtain ⟨k,A,B,C,D,_,sa,sb,sc,sd,_,ve,eq⟩ := he
  have v0 := hv.pr.pos
  have b0 := hb.pr.pos
  have c0 := hc.pr.pos
  have d0 := hd.pr.pos
  have normEq :
      Q/(v*b*c*d)+B*((u:ℚ)/b) = 2+A*(1/(v:ℚ))-C*((u:ℚ)/c)-D*((u:ℚ)/d) := by
    field_simp
    linear_combination eq - 2*(b:ℚ)*c*d*ve
  have p1 : 0 ≤ 1/(v:ℚ) := by positivity
  have ha := stepSigned sa p1
  have hh := stepSigned sc (show 0 ≤ (u:ℚ)/c by positivity)
  have ht := stepSigned sd (show 0 ≤ (u:ℚ)/d by positivity)
  refine ⟨B,sb,?_⟩
  rw [show 2/(v:ℚ) = 2*(1/v) by ring]
  constructor
  · linarith only [normEq,p1,ha.2,hh.1,ht.1]
  · linarith only [normEq,p1,ha.1,hh.2,ht.2]

theorem stepLow {u v b c d : ℕ} {Q : ℚ} (hv : Good v) (hb : Good b) (hc : Good c)
    (hd : Good d) (he : Step u v b c d Q) :
    2-2/(v:ℚ) ≤ Q/(v*b*c*d)+1/v+(u:ℚ)/b+(u:ℚ)/c+(u:ℚ)/d := by
  obtain ⟨B,sb,_,low⟩ := stepBounds hv hb hc hd he
  have hb' := stepSigned sb (show 0 ≤ (u:ℚ)/b by positivity)
  linarith only [low,hb'.2]

theorem stepImpossible {u v b c d : ℕ} {Q : ℚ} (hv : Good v) (hb : Good b)
    (hc : Good c) (hd : Good d) (he : Step u v b c d Q)
    (hi : 2+2/(v:ℚ) < Q/(v*b*c*d)+(u:ℚ)/b-1/v-(u:ℚ)/c-(u:ℚ)/d)
    (lo : Q/(v*b*c*d)-(u:ℚ)/b+1/v+(u:ℚ)/c+(u:ℚ)/d < 2-2/(v:ℚ)) : False := by
  obtain ⟨B,sb,high,low⟩ := stepBounds hv hb hc hd he
  rcases sb with h|h
  · rw [h,one_mul] at high
    exact (not_lt.mpr high) hi
  · rw [h,neg_one_mul,← sub_eq_add_neg] at low
    exact (not_lt.mpr low) lo

end A235334.Five

-- The two smallest primes lie on opposite sides.
namespace A235334.Five

theorem sevenGeom (p q b c d : ℕ) (hp : 17 ≤ p) (hq : p+2 ≤ q)
    (hb : q+2 ≤ b) (hc : b+2 ≤ c) (_hd : q+2 ≤ d)
    (gap : p*b*c+2=q*d ∨ q*d+2=p*b*c) (de : DegN (p*q) b c d) :
    3*p < q+3 ∧ p*c < d := by
  have hgap : p*b*c ≤ q*d+2 := by omega
  have hpc := Nat.mul_le_mul_right c hp
  have hbig : p*c < d := by
    by_contra! hbad
    have h₁ := Nat.mul_le_mul_left q hbad
    have h₂ := Nat.mul_le_mul_left (p*c) hb
    linarith only [h₁, h₂, hgap, hpc, show 17 ≤ c by omega]
  refine ⟨?_,hbig⟩
  have hpq := Nat.mul_le_mul_left p (show q ≤ c by omega)
  have hd : d=p*q+b+c := by unfold DegN at de; omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show q ≤ b by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show q ≤ c by omega)
  have hu2 : 2 ≤ u := by omega
  have hv4 : 4 ≤ v := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
  by_contra! hbad
  have h₁ := Nat.mul_le_mul_left q (show 2*q ≤ 6*k by omega)
  have h₂ := Nat.mul_le_mul_left (q*k) (show 6 ≤ u+v by omega)
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (show 16 ≤ k by omega) hu2) hv4
  rw [hd,hu,hv,hk] at hgap
  linarith only [hgap,h₁,h₂,h₃,Nat.zero_le (u*v)]

theorem sevenNumeric (F G W X Y Z T : ℚ) (hf : F ≤ 2) (hg : G ≤ 2)
    (hw : 0 ≤ W) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hW : W ≤ 1/32) (hX : X ≤ 2/5) (hY : Y ≤ 2/5) (hZ : Z ≤ 1/32)
    (he : T^2=(1+F)*(W^2+X^2)+(1+G)*(Y^2+Z^2)) :
    T < 1 := by
  have hw2 := (sq_le_sq₀ hw (show (0:ℚ) ≤ 1/32 by norm_num)).mpr hW
  have hx2 := (sq_le_sq₀ hx (show (0:ℚ) ≤ 2/5 by norm_num)).mpr hX
  have hy2 := (sq_le_sq₀ hy (show (0:ℚ) ≤ 2/5 by norm_num)).mpr hY
  have hz2 := (sq_le_sq₀ hz (show (0:ℚ) ≤ 1/32 by norm_num)).mpr hZ
  have h₁ := mul_le_mul_of_nonneg_right hf (show 0 ≤ W^2+X^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hg (show 0 ≤ Y^2+Z^2 by positivity)
  by_contra! hbad
  have h₃ := (sq_le_sq₀ (show (0:ℚ) ≤ 1 by norm_num) (show 0 ≤ T by linarith only [hbad])).mpr hbad
  linarith only [h₁,h₂,h₃,hw2,hx2,hy2,hz2,he]

theorem sevenBound (p q b c d Q : ℚ) (hp : 17 ≤ p) (hq : 3*p < q+3)
    (hb : q+2 ≤ b) (hc : b+2 ≤ c) (hd : p*c < d)
    (gap : |p*b*c-q*d| ≤ 2) (he : SqQ p b c q d Q) :
    Q < 2*b*c*q*d ∧ Q/(b*c*q*d)+1/b+p/c+p/q+p/d < 2-2/b := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have h₁ : 32*p ≤ p*c := by
    linarith only [mul_le_mul_of_nonneg_left (show 32 ≤ c by linarith) hp0.le]
  have hg : 4 ≤ q*d := by
    have h := mul_le_mul (show 2 ≤ q by linarith) (show 2 ≤ d by linarith) (by norm_num) hq0.le
    linarith only [h]
  obtain ⟨hlo,hhi⟩ := abs_le.mp gap
  have hm : 2 ≤ p*b*c := by linarith only [hg,hlo]
  have hf' : p*b*c/(q*d) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hhi,hg])
  have hg' : q*d/(p*b*c) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hlo,hm])
  have hW : 1/b ≤ 1/32 := (div_le_iff₀ hb0).mpr (by linarith)
  have hX : p/c ≤ 2/5 := (div_le_iff₀ hc0).mpr (by linarith)
  have hY : p/q ≤ 2/5 := (div_le_iff₀ hq0).mpr (by linarith)
  have hZ : p/d ≤ 1/32 := (div_le_iff₀ hd0).mpr (by linarith)
  have hT : Q/(b*c*q*d) < 1 := by
    refine sevenNumeric (p*b*c/(q*d)) (q*d/(p*b*c)) (1/b) (p/c) (p/q) (p/d)
      (Q/(b*c*q*d)) hf' hg' (by positivity) (by positivity) (by positivity) (by positivity)
      hW hX hY hZ ?_
    unfold SqQ at he
    rw [div_pow,he]
    field_simp
    ring
  refine ⟨?_,?_⟩
  · have hq' := (div_lt_iff₀ (show 0 < b*c*q*d by positivity)).mp hT
    linarith only [hq',show 0 < b*c*q*d by positivity]
  · rw [show 2/b=2*(1/b) by ring]
    linarith only [hT,hW,hX,hY,hZ]

end A235334.Five

-- When both minima lie on the three-prime side, split at the remaining prime z.
namespace A235334.Five

theorem eightCross {a b x y : ℕ} (hx : a ≤ x) (hy : b ≤ y) :
    x*b+a*y ≤ x*y+a*b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hy
  linarith only [Nat.zero_le (i*j)]

theorem eightTwoSquares (s t : ℕ) (hs : 32 ≤ s) (hst : s < t)
    (ht : t ≤ s+16) (hx : ∃ k : ℕ, s=2*k^2) (hy : ∃ k : ℕ, t=2*k^2) :
    False := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  have hk4 : 4 ≤ k := by
    by_contra! h
    have h' := Nat.mul_le_mul (show k ≤ 3 by omega) (show k ≤ 3 by omega)
    linarith only [hk, hs, h']
  have hkl : k+1 ≤ l := by
    by_contra! h
    have h' := Nat.mul_le_mul (show l ≤ k by omega) (show l ≤ k by omega)
    linarith only [hk, hl, hst, h']
  linarith only [ht, hk, hl, hk4, Nat.mul_le_mul hkl hkl]

theorem eightSmallY (A p x y z : ℕ) (hp : 17 ≤ p) (hA : p*(p+2) ≤ A)
    (hx : 17 ≤ x) (hde : y=A+x+z) (hgap : A*z+2=x*y ∨ x*y+2=A*z)
    (hz : z ≤ 2*p+1) : x < z ∧ z ≤ x+16 := by
  have hxy : x*y ≤ A*z+2 := by omega
  have hzy : A*z ≤ x*y+2 := by omega
  rw [hde] at hxy hzy
  have hxz : x < z := by
    by_contra! h
    linarith only [hxy, Nat.mul_le_mul_left A h, Nat.mul_le_mul hx hx, Nat.zero_le (x*z)]
  refine ⟨hxz, ?_⟩
  by_contra! h
  have h₁ := Nat.mul_le_mul_left A h.le
  have h₂ := Nat.mul_le_mul (show x ≤ 2*p+1 by omega) (show x+z ≤ 4*p+2 by omega)
  linarith only [hzy, h₁, h₂, hA, hp, Nat.zero_le (p*p)]

theorem eightSmallA (A p x y z : ℕ) (hp : 17 ≤ p) (hA : p*(p+2) ≤ A)
    (hx : 17 ≤ x) (hy : x+2 ≤ y) (hde : A=x+y+z)
    (hgap : A*z+2=x*y ∨ x*y+2=A*z) (hz : z ≤ 2*p+1) :
    z < x ∧ x ≤ z+16 := by
  have hxy : x*y ≤ A*z+2 := by omega
  have hzy : A*z ≤ x*y+2 := by omega
  have hid : A*x=x*x+x*y+x*z := by rw [hde]; ring
  have hzx : z < x := by
    by_contra! h
    linarith only [hzy, hid, Nat.mul_le_mul_left A h, Nat.mul_le_mul hx hx, Nat.zero_le (x*z)]
  have hx3 : x < 3*p := by
    by_contra! h
    have h₁ := eightCross h (show 3*p ≤ y by omega)
    have h₂ := Nat.mul_le_mul_left A hz
    have h₃ := Nat.mul_le_mul_left (3*p) hz
    have h₄ := eightCross hA (show 1 ≤ p by omega)
    have h₅ := Nat.mul_le_mul_left (p*p) hp
    have h₆ := Nat.mul_le_mul_left p hp
    have h₇ := congrArg (fun a : ℕ => 3*p*a) hde
    linarith only [hxy,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hp]
  refine ⟨hzx, ?_⟩
  by_contra! h
  have h₁ := Nat.mul_le_mul_left A h.le
  have h₂ := Nat.mul_le_mul hx3.le (show x+z ≤ 5*p+1 by omega)
  linarith only [hxy, hid, h₁, h₂, hA, hp, Nat.zero_le (p*p)]

theorem smallEight (n p q x y z : ℕ) (hsq : Squarefree n) (ho : Odd n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = n → IsSquare (i+j))
    (hn : n=p*q*x*y*z) (hp : 17 ≤ p) (hpq : p+2 ≤ q) (hx : q+2 ≤ x)
    (hy : x+2 ≤ y) (hz : q+2 ≤ z) (hgap : p*q*z+2=x*y ∨ x*y+2=p*q*z)
    (hdeg : DegN (p*q) x y z) (hsmall : z ≤ 2*p+1) : False := by
  have hA := Nat.mul_le_mul_left p hpq
  have hA' := Nat.mul_le_mul_left p (show 19 ≤ q by omega)
  rcases hdeg with h|h|h|h
  · obtain ⟨hzx,hxz⟩ := eightSmallA (p*q) p x y z hp hA (by omega) hy h hgap hsmall
    apply eightTwoSquares (y+z) (x+y) (by omega) (by omega) (by omega)
    · exact degTwice n y z x (p*q) hsq ho hP (by rw [hn]; ring) (by omega)
    · exact degTwice n x y z (p*q) hsq ho hP (by rw [hn]; ring) h
  · omega
  · obtain ⟨hxz,hzx⟩ := eightSmallY (p*q) p x y z hp hA (by omega) h hgap hsmall
    apply eightTwoSquares (p*q+x) (p*q+z) (by omega) (by omega) (by omega)
    · exact degTwice n (p*q) x z y hsq ho hP (by rw [hn]; ring) h
    · exact degTwice n (p*q) z x y hsq ho hP (by rw [hn]; ring) (by omega)
  · omega

theorem largeEight (n p q x y z : ℕ) (_hsq : Squarefree n) (_ho : Odd n)
    (_hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = n → IsSquare (i+j))
    (_hn : n=p*q*x*y*z) (hp : 17 ≤ p) (hpq : p+2 ≤ q) (_hx : q+2 ≤ x)
    (hy : x+2 ≤ y) (_hz : q+2 ≤ z) (hgap : p*q*z+2=x*y ∨ x*y+2=p*q*z)
    (hdeg : DegN (p*q) x y z) (hlarge : 16*p ≤ z+1) : 7*p ≤ x ∧ 17*p ≤ y := by
  have hA : 19*p ≤ p*q := Nat.mul_le_mul (show 19 ≤ q by omega) (le_refl p) |>.trans
    (by rw [Nat.mul_comm q p])
  have hpp := Nat.mul_le_mul_left p hp
  have hzy : p*q*z ≤ x*y+2 := by omega
  have hpy : y ≤ p*q+x+z := by rcases hdeg with h|h|h|h <;> omega
  constructor
  · by_contra! h
    have hy' : y ≤ p*q+7*p+z := by omega
    have h₁ := Nat.mul_le_mul h.le hy'
    have h₂ := eightCross hA hlarge
    have h₃ := Nat.mul_le_mul_left p hlarge
    have h₄ := eightCross hA (show 1 ≤ 9*p by omega)
    linarith only [hzy,h₁,h₂,h₃,h₄,hpp,hp]
  · by_contra! h
    have h₁ := Nat.mul_le_mul (show x ≤ 17*p by omega) h.le
    have h₂ := Nat.mul_le_mul_right z hA
    have h₃ := Nat.mul_le_mul_left p hlarge
    linarith only [hzy,h₁,h₂,h₃,hpp,hp]

end A235334.Five

-- Rational bounds in the large-z branch.
namespace A235334.Five

theorem flSum (U V X Y F G T : ℚ) (hu0 : 0 < U) (hu : U ≤ 1/250)
    (hx0 : 0 < X) (hx : X ≤ 1/7) (hy0 : 0 < Y) (hy : Y ≤ 1/17)
    (hf : F ≤ 251/250) (hg : G ≤ 251/250)
    (he : T^2 = (1+F)*(U^2+V^2)+(1+G)*(X^2+Y^2)) :
    T^2 ≤ 501/250*(V^2+1/40) := by
  have hu2 := (sq_le_sq₀ hu0.le (show (0:ℚ) ≤ 1/250 by norm_num)).mpr hu
  have hx2 := (sq_le_sq₀ hx0.le (show (0:ℚ) ≤ 1/7 by norm_num)).mpr hx
  have hy2 := (sq_le_sq₀ hy0.le (show (0:ℚ) ≤ 1/17 by norm_num)).mpr hy
  have h1 := mul_le_mul_of_nonneg_right hf (show 0 ≤ U^2+V^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hg (show 0 ≤ X^2+Y^2 by positivity)
  linarith only [he,hu2,hx2,hy2,h1,h2]

theorem flFirst (U V X Y T : ℚ) (hu : U ≤ 1/250) (hv0 : 0 < V)
    (hx : X ≤ 1/7) (hy : Y ≤ 1/17)
    (ht : T^2 ≤ 501/250*(V^2+1/40))
    (h1 : 2-2*U ≤ T+U+V+X+Y) : 18/25 < V := by
  by_contra! hv
  have hv2 := (sq_le_sq₀ hv0.le (show (0:ℚ) ≤ 18/25 by norm_num)).mpr hv
  have hT : 21/20 ≤ T := by linarith only [h1,hu,hv,hx,hy]
  have hT2 := mul_le_mul hT hT (by norm_num) (by linarith only [hT])
  linarith only [hT2, hv2, ht]

theorem flSecond (U X Y F G T : ℚ) (hu0 : 0 < U) (hu : U ≤ 1/250)
    (hx0 : 0 < X) (hx : X ≤ 1/7) (hy0 : 0 < Y) (hy : Y ≤ 1/17)
    (hf : F ≤ 251/250) (hg : G ≤ 251/250) (hflo : 99/100 ≤ F) (hg0 : 0 < G)
    (he : T^2 = (1+F)*(U^2+1^2)+(1+G)*(X^2+Y^2)) (ht : 0 ≤ T) :
    7/5 < T ∧ T < 287/200 := by
  have htop := flSum U 1 X Y F G T hu0 hu hx0 hx hy0 hy hf hg he
  have hbot : 199/100 ≤ T^2 := by
    have hf0 : 0 < F := by linarith only [hflo]
    linarith only [he,hflo, show 0 ≤ (1+F)*U^2 by positivity,
      show 0 ≤ (1+G)*(X^2+Y^2) by positivity]
  constructor
  · by_contra! h
    linarith only [hbot, (sq_le_sq₀ ht (show (0:ℚ) ≤ 7/5 by norm_num)).mpr h]
  · by_contra! h
    linarith only [htop, (sq_le_sq₀ (show (0:ℚ) ≤ 287/200 by norm_num) ht).mpr h]

theorem flRatios (p q x y z : ℚ) (hp : 17 ≤ p) (hq : p+2 ≤ q)
    (hx : 7*p ≤ x) (hy : 17*p ≤ y) (hz : 16*p ≤ z+1)
    (gap : |p*q*z-x*y| ≤ 2) :
    p*q*z/(x*y) ≤ 251/250 ∧ x*y/(p*q*z) ≤ 251/250 ∧ 99/100 ≤ p*q*z/(x*y) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hm : p*p*p ≤ p*q*z := mul_le_mul
    (mul_le_mul_of_nonneg_left (by linarith : p ≤ q) hp0.le) (by linarith) hp0.le (by positivity)
  obtain ⟨hf0,hf,hg⟩ := fcRatio p (p*q*z) (x*y) hp hm gap
  have ha : 1/p ≤ 1/17 := by
    rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℚ)<17)]
    linarith
  have hu : 1+(1/p)^2 ≤ 251/250 := by
    linarith only [(sq_le_sq₀ (show 0 ≤ 1/p by positivity)
      (show (0:ℚ) ≤ 1/17 by norm_num)).mpr ha]
  refine ⟨hf.trans hu,hg.trans hu,?_⟩
  have h := mul_le_mul_of_nonneg_right (hg.trans hu) hf0.le
  rw [show x*y/(p*q*z)*(p*q*z/(x*y)) = 1 by field_simp] at h
  linarith only [h]

theorem largeLast (p q x y z Q W : ℚ) (hp : 17 ≤ p) (hq : p+2 ≤ q)
    (hx : 7*p ≤ x) (hy : 17*p ≤ y) (hz : 16*p ≤ z+1)
    (gap : |p*q*z-x*y| ≤ 2) (e1 : SqQ p z q x y Q) (e2 : SqQ q z p x y W)
    (hw : 0 ≤ W) (h1 : 2-2/z ≤ Q/(z*q*x*y)+1/z+p/q+p/x+p/y) :
    W < 2*z*p*x*y ∧ (2+2/z < W/(z*p*x*y)+q/p-1/z-q/x-q/y) ∧
    (W/(z*p*x*y)-q/p+1/z+q/x+q/y < 2-2/z) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  obtain ⟨hf,hg,hflo⟩ := flRatios p q x y z hp hq hx hy hz gap
  have hxu : p/x ≤ 1/7 := by rw [div_le_iff₀ hx0]; linarith only [hx]
  have hyu : p/y ≤ 1/17 := by rw [div_le_iff₀ hy0]; linarith only [hy]
  have hzu : 1/z ≤ 1/250 := by rw [div_le_iff₀ hz0]; linarith only [hz,hp]
  have hQ : (Q/(z*q*x*y))^2 ≤ 501/250*((p/q)^2+1/40) := by
    refine flSum (1/z) (p/q) (p/x) (p/y) (p*q*z/(x*y)) (x*y/(p*q*z)) (Q/(z*q*x*y))
      (by positivity) hzu (by positivity) hxu (by positivity) hyu hf hg ?_
    unfold SqQ at e1
    rw [div_pow, e1]
    field_simp
    ring
  have hpq := flFirst (1/z) (p/q) (p/x) (p/y) (Q/(z*q*x*y)) hzu
    (by positivity) hxu hyu hQ (by rwa [show 2*(1/z) = 2/z by ring])
  have hr : 1 ≤ q/p := by rw [le_div_iff₀ hp0]; linarith only [hq]
  have hr' : q/p ≤ 139/100 := by
    rw [lt_div_iff₀ hq0] at hpq
    rw [div_le_iff₀ hp0]
    linarith only [hpq,hp0]
  have hqu : p/(q*z) ≤ 1/250 := by
    apply le_trans _ hzu
    rw [div_le_div_iff₀ (by positivity : 0 < q*z) hz0]
    linarith only [mul_le_mul_of_nonneg_right (show p ≤ q by linarith only [hq]) hz0.le]
  have hW : 7/5 < W/(z*q*x*y) ∧ W/(z*q*x*y) < 287/200 := by
    refine flSecond (p/(q*z)) (p/x) (p/y) (p*q*z/(x*y)) (x*y/(p*q*z)) (W/(z*q*x*y))
      (by positivity) hqu (by positivity) hxu (by positivity) hyu hf hg hflo (by positivity)
      ?_ (by positivity)
    unfold SqQ at e2
    rw [div_pow, e2]
    field_simp
    ring
  have he : W/(z*q*x*y)*(q/p) = W/(z*p*x*y) := by field_simp
  have hlo := mul_le_mul hW.1.le hr (by norm_num) (by positivity)
  have hhi := mul_le_mul hW.2.le hr' (by positivity) (by norm_num)
  rw [he] at hlo hhi
  have hqx : q/x ≤ 1/5 := by
    rw [div_le_iff₀ hp0] at hr'
    rw [div_le_iff₀ hx0]
    linarith only [hr',hx,hp]
  have hqy : q/y ≤ 1/10 := by
    rw [div_le_iff₀ hp0] at hr'
    rw [div_le_iff₀ hy0]
    linarith only [hr',hy,hp]
  have ht : 2/z = 2*(1/z) := by ring
  refine ⟨?_,?_,?_⟩
  · have hh : W/(z*p*x*y) < 2 := by linarith only [hhi]
    linarith only [(div_lt_iff₀ (by positivity : 0 < z*p*x*y)).mp hh]
  · linarith only [hlo,hr,hzu,hqx,hqy,ht]
  · linarith only [hhi,hr,hzu,hqx,hqy,ht]

end A235334.Five

-- Assemble the cases and discharge the five-prime hypothesis.
namespace A235334.Five

theorem gapAbsFive {a b : ℕ} (g : a+2=b ∨ b+2=a) : |(a:ℚ)-b| ≤ 2 := by
  have h : (a:ℚ)+2=b ∨ (b:ℚ)+2=a := by exact_mod_cast g
  rcases h with h|h <;> apply abs_le.mpr <;> constructor <;> linarith only [h]

theorem rejectSplitQ {n : ℕ} (H : Assm n) (p q b c d : ℕ)
    (hp : Good p) (hq : Good q) (hb : Good b) (hc : Good c) (hd : Good d)
    (hn : n=p*q*b*c*d) (hpq : p+2≤q) (hqb : q+2≤b) (hbc : b+2≤c) (hqd : q+2≤d)
    (gap : p*b*c+2=q*d ∨ q*d+2=p*b*c) : False := by
  have de := forceDeg H p q b c d hp hq hb hc hd hn hpq hqb (by omega) hqd (Or.inr gap)
  obtain ⟨h1,h2⟩ := sevenGeom p q b c d hp.lb hpq hqb hbc hqd gap de
  obtain ⟨Q,_,e,f⟩ := chooseQ H p b c q d hp hb hc hq hd (by rw [hn]; ring)
  have ga := gapAbsFive gap
  push_cast at ga
  obtain ⟨sm,hi⟩ := sevenBound p q b c d Q (by exact_mod_cast hp.lb) (by exact_mod_cast h1)
    (by exact_mod_cast hqb) (by exact_mod_cast hbc) (by exact_mod_cast h2) ga e
  rcases f sm with g|step
  · apply noShared n p q b c d H.sq H.odd H.pair hn (by have := hp.lb; omega) (by omega) de
    unfold DegN at g ⊢
    omega
  · exact (not_lt_of_ge (stepLow hb hc hq hd step)) hi

theorem rejectSameQ {n : ℕ} (H : Assm n) (p q x y z : ℕ)
    (hp : Good p) (hq : Good q) (hx : Good x) (hy : Good y) (hz : Good z)
    (hn : n=p*q*x*y*z) (hpq : p+2≤q) (hqx : q+2≤x) (hxy : x+2≤y) (hqz : q+2≤z)
    (gap : p*q*z+2=x*y ∨ x*y+2=p*q*z) : False := by
  have de := forceDeg H p q x y z hp hq hx hy hz hn hpq hqx (by omega) hqz (Or.inl gap)
  have de' : DegN (p*q) z x y := by unfold DegN at de ⊢; omega
  have ga := gapAbsFive gap
  push_cast at ga
  obtain ⟨Q,_,e,f⟩ := chooseQ H p z q x y hp hz hq hx hy (by rw [hn]; ring)
  have hqy : q+2≤y := by omega
  have sm := alignedStart p q x y z Q (by exact_mod_cast hp.lb) (by exact_mod_cast hpq)
    (by exact_mod_cast hqx) (by exact_mod_cast hqy) (by exact_mod_cast hqz) ga e
  rcases f sm with g|s
  · exact noShared n p q z x y H.sq H.odd H.pair (by rw [hn]; ring)
      (by have := hp.lb; omega) (by omega) de' g
  rcases stepFar hp hz s with lo|hi
  · exact smallEight n p q x y z H.sq H.odd H.pair hn hp.lb hpq hqx hxy hqz gap de lo
  obtain ⟨xl,yl⟩ := largeEight n p q x y z H.sq H.odd H.pair hn hp.lb hpq hqx hxy hqz gap de hi
  obtain ⟨W,hw,e2,f2⟩ := chooseQ H q z p x y hq hz hp hx hy (by rw [hn]; ring)
  obtain ⟨sm2,up,dn⟩ := largeLast p q x y z Q W (by exact_mod_cast hp.lb)
    (by exact_mod_cast hpq) (by exact_mod_cast xl) (by exact_mod_cast yl)
    (by exact_mod_cast hi) ga e e2 hw (stepLow hz hq hx hy s)
  rcases f2 sm2 with g|s2
  · rw [Nat.mul_comm p q] at de'
    exact noShared n q p z x y H.sq H.odd H.pair (by rw [hn]; ring)
      (by have := hq.lb; omega) (by omega) de' g
  exact stepImpossible hz hp hx hy s2 up dn

theorem excludeLayout {n : ℕ} (H : Assm n) (a b c x y : ℕ)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (px : x.Prime) (py : y.Prime)
    (hab : a<b) (hbc : b<c) (hxy : x<y)
    (hn : n=a*b*c*x*y) (gap : a*b*c+2=x*y ∨ x*y+2=a*b*c) : False := by
  have ha := goodFactor H pa ⟨b*c*x*y, by rw [hn]; ring⟩
  have hb := goodFactor H pb ⟨a*c*x*y, by rw [hn]; ring⟩
  have hc := goodFactor H pc ⟨a*b*x*y, by rw [hn]; ring⟩
  have hx := goodFactor H px ⟨a*b*c*y, by rw [hn]; ring⟩
  have hy := goodFactor H py ⟨a*b*c*x, by rw [hn]; ring⟩
  have hab2 := gapTwo (z:=c*x*y) H ha hb (by rw [hn]; ring)
  have hbc2 := gapTwo (z:=a*x*y) H hb hc (by rw [hn]; ring)
  have hxy2 := gapTwo (z:=a*b*c) H hx hy (by rw [hn]; ring)
  rcases gapTwo (z:=b*c*y) H ha hx (by rw [hn]; ring) with hax|hxa
  · rcases gapTwo (z:=a*c*y) H hb hx (by rw [hn]; ring) with hbx|hxb
    · exact rejectSameQ H a b x y c ha hb hx hy hc (by rw [hn]; ring)
        (by omega) hbx (by omega) (by omega) gap
    · exact rejectSplitQ H a x b c y ha hx hb hc hy (by rw [hn]; ring)
        hax hxb (by omega) (by omega) gap
  · exact crossReject H x y a b c hx hy ha hb hc (by rw [hn]; ring)
      gap.symm hxa (by omega) (by omega)

theorem noFivePrimeFactors (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (ht3 : 3∣t) (hsq : Squarefree n)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = n → IsSquare (i+j)) :
    n.primeFactors.card ≠ 5 := by
  intro hc
  have hf := Four.layoutThirtySix t n ht hn ht3
  have H : Assm n := ⟨hsq,⟨n/2,by omega⟩,hf,hP⟩
  obtain ⟨a,b,c,x,y,pa,pb,pc,px,py,hab,hbc,hxy,hprod,gap⟩ :=
    layoutFive t n ht hn ht3 hsq hP hc
  exact excludeLayout H a b c x y pa pb pc px py hab hbc hxy hprod gap

end A235334.Five

-- Appendix A. The square-root kernel and the two determinant polynomials.
namespace A235334.Six

noncomputable def s (x t : ℝ) : ℝ := Real.sqrt (1+x*t)

noncomputable def hh (x y t : ℝ) : ℝ := s x t + s y t

noncomputable def ll (x y u v : ℝ) : ℝ := 1/(s x u*s y v+s y u*s x v)

noncomputable def sl (x y z u v : ℝ) : ℝ :=
  (ll x z u v + (z-y)/(z-x)*ll y z u v + (y-x)/(z-x)*ll x y u v)/(hh x y u * hh x y v)

theorem sOne {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : 1 ≤ s x t := by
  unfold s
  exact Real.one_le_sqrt.mpr (by linarith [mul_nonneg hx ht])

theorem sSq {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : (s x t)^2 = 1+x*t :=
  Real.sq_sqrt (by positivity)

theorem sPos {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 < s x t :=
  lt_of_lt_of_le zero_lt_one (sOne hx ht)

theorem hhTwo {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 2 ≤ hh x y t := by
  unfold hh
  linarith only [sOne hx ht,sOne hy ht]

theorem hhPos {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < hh x y t :=
  add_pos (sPos hx ht) (sPos hy ht)

def det3 {R : Type} [CommRing R] (a b c d e f g h i : R) : R :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def det4 {R : Type} [CommRing R] (a b c d e f g h i j k l m n o p : R) : R :=
  a*det3 f g h j k l n o p - b*det3 e g h i k l m o p +
  c*det3 e f h i j l m n p - d*det3 e f g i j k m n o

noncomputable def vd (a b c d : ℝ) : ℝ := (b-a)*(c-b)*(d-c)*(c-a)*(d-b)*(d-a)

noncomputable def ker (a b c d e f g h : ℝ) : ℝ :=
  det4 (s a e) (s a f) (s a g) (s a h) (s b e) (s b f) (s b g) (s b h)
    (s c e) (s c f) (s c g) (s c h) (s d e) (s d f) (s d g) (s d h)

def KernelBound : Prop := ∀ a b c d e f g h : ℝ,
  0 ≤ a → a < b → b < c → c < d → 0 ≤ e → e < f → f < g → g < h →
  0 < -ker a b c d e f g h ∧ -ker a b c d e f g h ≤ vd a b c d * vd e f g h / 128

theorem detScale (r s1 t v x y z w a b c d e f g h i j k l m n o p : ℝ) :
    det4 (r*x*a) (r*y*b) (r*z*c) (r*w*d) (s1*x*e) (s1*y*f) (s1*z*g) (s1*w*h)
      (t*x*i) (t*y*j) (t*z*k) (t*w*l) (v*x*m) (v*y*n) (v*z*o) (v*w*p) =
    (r*s1*t*v)*(x*y*z*w)*det4 a b c d e f g h i j k l m n o p := by
  unfold det4 det3
  ring

end A235334.Six

-- Rationalization and identities for the divided differences.
namespace A235334.Six

-- The following two identities use only the equations for the squares of the entries.
theorem sCross (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s x u*s y v - s y u*s x v = (y-x)*(v-u)*ll x y u v := by
  have h := add_pos (mul_pos (sPos hx hu) (sPos hy hv)) (mul_pos (sPos hy hu) (sPos hx hv))
  unfold ll
  rw [← mul_div_assoc, mul_one, eq_div_iff h.ne', mul_comm, ← sq_sub_sq, mul_pow, mul_pow,
      sSq hx hu, sSq hy hv, sSq hy hu, sSq hx hv]
  ring

theorem sDiff (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    s y t - s x t = (y-x)*(t/hh x y t) := by
  rw [← mul_div_assoc, eq_div_iff (hhPos hx hy ht).ne']
  unfold hh
  rw [add_comm, mul_comm, ← sq_sub_sq, sSq hy ht, sSq hx ht]
  ring

-- The same function gives P for the first triple and B for the reversed last triple.
noncomputable def dd (x y z t : ℝ) : ℝ := (s z t - s x t) / ((z-x)*hh x y t)

theorem ddDiff (x y z u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : z ≠ x) :
    dd x y z v - dd x y z u = (v-u)*sl x y z u v := by
  have hc : (s z v - s x v)*hh x y u - (s z u - s x u)*hh x y v =
      (z-x)*(v-u)*ll x z u v + (z-y)*(v-u)*ll y z u v + (y-x)*(v-u)*ll x y u v := by
    unfold hh
    rw [← sCross x z u v hx hz hu hv, ← sCross y z u v hy hz hu hv,
      ← sCross x y u v hx hy hu hv]
    ring
  have h1 := (hhPos hx hy hu).ne'
  have h2 := (hhPos hx hy hv).ne'
  have h3 := sub_ne_zero.mpr hne
  unfold dd sl
  field_simp
  linear_combination hc

theorem rowDiff (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hne : z ≠ x) :
    s y t - s x t = (y-x)*(t/hh y z t)*(1+(z-x)*dd x y z t) := by
  have h1 := (hhPos hx hy ht).ne'
  have h2 := (hhPos hy hz ht).ne'
  have h3 := sub_ne_zero.mpr hne
  have hh1 : 1+(z-x)*dd x y z t = hh y z t / hh x y t := by
    unfold dd
    field_simp
    unfold hh
    ring
  rw [sDiff x y t hx hy ht, hh1]
  field_simp

theorem lastDiff (b c d t : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hne : b ≠ d) :
    s d t - s c t = (d-c)*(t/hh b c t)*(1-(d-b)*dd d c b t) := by
  have h := rowDiff d c b t hd hc hb ht hne
  rw [show hh c b t = hh b c t by unfold hh; ring] at h
  linear_combination -h

end A235334.Six

-- A.1. Compare successive slopes by monotone ratios and weighted averages.
namespace A235334.Six

noncomputable def slR (x u w : ℝ) := s x w / s x u

noncomputable def slRR (x y u v w : ℝ) := ll x y u v / ll x y v w

theorem slRpos {x u w : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hw : 0 ≤ w) : 0 < slR x u w :=
  div_pos (sPos hx hw) (sPos hx hu)

theorem slRstrict {x y u w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hu : 0 ≤ u) (huw : u < w) :
    slR x u w < slR y u w := by
  have hy := hx.trans hxy.le
  have hw := hu.trans huw.le
  apply (sq_lt_sq₀ (slRpos hx hu hw).le (slRpos hy hu hw).le).mp
  unfold slR
  rw [div_pow, div_pow, sSq hx hu, sSq hx hw, sSq hy hu, sSq hy hw]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr huw)]

theorem slRle {x y u w : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : 0 ≤ u) (huw : u < w) :
    slR x u w ≤ slR y u w := by
  rcases hxy.eq_or_lt with e|lt
  · rw [e]
  exact (slRstrict hx lt hu huw).le

theorem slRge {x y u w : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : 0 ≤ u) (huw : u < w) :
    slR y w u ≤ slR x w u := by
  have hy := hx.trans hxy
  have hw := hu.trans huw.le
  have h := slRle hx hxy hu huw
  unfold slR at *
  rw [div_le_div_iff₀ (sPos hx hu) (sPos hy hu)] at h
  rw [div_le_div_iff₀ (sPos hy hw) (sPos hx hw)]
  simpa only [mul_comm] using h

theorem slLlim {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < ll x y u v ∧ ll x y u v ≤ 1/2 := by
  have h : 2 ≤ s x u * s y v + s y u * s x v := by
    have t1 := mul_le_mul (sOne hx hu) (sOne hy hv) (by norm_num) (sPos hx hu).le
    have t2 := mul_le_mul (sOne hy hu) (sOne hx hv) (by norm_num) (sPos hy hu).le
    linarith only [t1,t2]
  have h0 := lt_of_lt_of_le (show (0 : ℝ) < 2 by norm_num) h
  exact ⟨div_pos zero_lt_one h0, (div_le_iff₀ h0).mpr (by linarith only [h])⟩

theorem slRReq {x y u v w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    slRR x y u v w = (slR x v w + slR y v w) / (slR x v u + slR y v u) := by
  have hxu := sPos hx hu
  have hxv := sPos hx hv
  have hxw := sPos hx hw
  have hyu := sPos hy hu
  have hyv := sPos hy hv
  have hyw := sPos hy hw
  unfold slRR ll slR
  field_simp
  ring

theorem slRRmono {x y X Y u v w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxX : x ≤ X)
    (hyY : y ≤ Y) (hu : 0 ≤ u) (huv : u < v) (hvw : v < w) :
    slRR x y u v w ≤ slRR X Y u v w := by
  have hX := hx.trans hxX
  have hY := hy.trans hyY
  have hv := hu.trans huv.le
  have hw := hv.trans hvw.le
  rw [slRReq hx hy hu hv hw, slRReq hX hY hu hv hw]
  exact div_le_div₀ (add_pos (slRpos hX hv hw) (slRpos hY hv hw)).le
    (add_le_add (slRle hx hxX hv hvw) (slRle hy hyY hv hvw))
    (add_pos (slRpos hX hv hu) (slRpos hY hv hu))
    (add_le_add (slRge hx hxX hu huv) (slRge hy hyY hu huv))

theorem slRRself {x u v w : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    slRR x x u v w = slR x u w := by
  rw [slRReq hx hx hu hv hw]
  have hxu := sPos hx hu
  have hxv := sPos hx hv
  have hxw := sPos hx hw
  unfold slR
  field_simp

theorem slRRswap (x y u v w : ℝ) : slRR y x u v w = slRR x y u v w := by
  unfold slRR ll
  rw [add_comm (s y u * s x v), add_comm (s y v * s x w)]

theorem slWeights {x y z : ℝ} (h : (x < y ∧ y < z) ∨ (z < y ∧ y < x)) :
    0 < (z-y)/(z-x) ∧ 0 < (y-x)/(z-x) ∧ (z-y)/(z-x)+(y-x)/(z-x)=1 := by
  have hn : z-x ≠ 0 := by rcases h with h|h <;> rcases h with ⟨h1,h2⟩ <;> linarith
  refine ⟨?_,?_,?_⟩
  · rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [← add_div, div_eq_iff hn]
    ring

theorem slLim {x y z u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x < y ∧ y < z) ∨ (z < y ∧ y < x)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < sl x y z u v ∧ sl x y z u v ≤ 1/4 := by
  obtain ⟨hm,hn,hadd⟩ := slWeights h
  obtain ⟨hp,hp1⟩ := slLlim hx hz hu hv
  obtain ⟨hq,hq1⟩ := slLlim hy hz hu hv
  obtain ⟨hr,hr1⟩ := slLlim hx hy hu hv
  have ha := hhPos hx hy hu
  have hb := hhPos hx hy hv
  have h4 := mul_le_mul (hhTwo hx hy hu) (hhTwo hx hy hv) (by norm_num) ha.le
  unfold sl
  refine ⟨by positivity,(div_le_iff₀ (mul_pos ha hb)).mpr ?_⟩
  linarith only [hp1,mul_le_mul_of_nonneg_left hq1 hm.le,
    mul_le_mul_of_nonneg_left hr1 hn.le,hadd,h4]

theorem slAvg {a b c A B C m n l r : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hm : 0 < m) (hn : 0 < n)
    (hl1 : l ≤ a/A) (hr1 : a/A ≤ r)
    (hl2 : l ≤ b/B) (hr2 : b/B ≤ r)
    (hl3 : l ≤ c/C) (hr3 : c/C ≤ r) :
    l ≤ (a+m*b+n*c)/(A+m*B+n*C) ∧ (a+m*b+n*c)/(A+m*B+n*C) ≤ r := by
  have hs : 0 < A+m*B+n*C := by positivity
  rw [le_div_iff₀ hs,div_le_iff₀ hs]
  constructor
  · linarith only [(le_div_iff₀ ha).mp hl1,
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp hl2) hm.le,
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mp hl3) hn.le]
  · linarith only [(div_le_iff₀ ha).mp hr1,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hr2) hm.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hr3) hn.le]

theorem slCombine {P Q h a b c d L R l r : ℝ}
    (hQ : 0 < Q) (hh' : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hL : 0 < L) (hR : 0 < R)
    (lo : L ≤ P/Q) (hi : P/Q ≤ R) (l1 : l ≤ c/a) (l2 : l ≤ d/b)
    (r1 : c/a ≤ r) (r2 : d/b ≤ r) :
    L*l ≤ P/((a+b)*h)/(Q/(h*(c+d))) ∧ P/((a+b)*h)/(Q/(h*(c+d))) ≤ R*r := by
  have e : P/((a+b)*h)/(Q/(h*(c+d))) = P/Q * ((c+d)/(a+b)) := by field_simp
  rw [e]
  have hlo : l ≤ (c+d)/(a+b) := by
      rw [le_div_iff₀ (add_pos ha hb)]
      linarith only [(le_div_iff₀ ha).mp l1,(le_div_iff₀ hb).mp l2]
  have hhi : (c+d)/(a+b) ≤ r := by
      rw [div_le_iff₀ (add_pos ha hb)]
      linarith only [(div_le_iff₀ ha).mp r1,(div_le_iff₀ hb).mp r2]
  have hp := div_pos (add_pos hc hd) (add_pos ha hb)
  exact ⟨(mul_le_mul_of_nonneg_left hlo hL.le).trans (mul_le_mul_of_nonneg_right lo hp.le), mul_le_mul hi hhi hp.le hR.le⟩

theorem slRange {x y z u v w L R l r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x < y ∧ y < z) ∨ (z < y ∧ y < x)) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hL : 0 < L) (hR : 0 < R)
    (lo1 : L ≤ slRR x z u v w) (hi1 : slRR x z u v w ≤ R)
    (lo2 : L ≤ slRR y z u v w) (hi2 : slRR y z u v w ≤ R)
    (lo3 : L ≤ slRR x y u v w) (hi3 : slRR x y u v w ≤ R)
    (l1 : l ≤ slR x u w) (l2 : l ≤ slR y u w) (r1 : slR x u w ≤ r) (r2 : slR y u w ≤ r) :
    L*l ≤ sl x y z u v / sl x y z v w ∧ sl x y z u v / sl x y z v w ≤ R*r := by
  obtain ⟨hm,hn,_⟩ := slWeights h
  have ha := (slLlim hx hz hv hw).1
  have hb := (slLlim hy hz hv hw).1
  have hc := (slLlim hx hy hv hw).1
  have hr := slAvg ha hb hc hm hn lo1 hi1 lo2 hi2 lo3 hi3
  exact slCombine (by positivity) (hhPos hx hy hv) (sPos hx hu) (sPos hy hu)
    (sPos hx hw) (sPos hy hw) hL hR hr.1 hr.2 l1 l2 r1 r2

theorem slGap {a d u w : ℝ} (ha : 0 ≤ a) (had : a < d) (hu : 0 ≤ u) (huw : u < w) :
    1 ≤ slR d u w * slR d u w ∧
    slR d u w * slR d u w - slR a u w * slR a u w ≤ (d-a)*(w-u) := by
  have hd := ha.trans had.le
  have hw := hu.trans huw.le
  have h1 : 1 ≤ (1+a*u)*(1+d*u) := by
    have hua : 1 ≤ 1+a*u := by linarith only [mul_nonneg ha hu]
    have hud : 1 ≤ 1+d*u := by linarith only [mul_nonneg hd hu]
    simpa only [one_mul] using mul_le_mul hua hud zero_le_one (show 0 ≤ 1+a*u by positivity)
  unfold slR
  rw [← pow_two, ← pow_two, div_pow, div_pow, sSq ha hu, sSq ha hw, sSq hd hu, sSq hd hw]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left huw.le hd]
  · have eq : (1+d*w)/(1+d*u) - (1+a*w)/(1+a*u) = (d-a)*(w-u)/((1+a*u)*(1+d*u)) := by
      field_simp
      ring
    rw [eq,div_le_iff₀ (by positivity)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr had.le) (sub_nonneg.mpr huw.le))

theorem slFinish {p P q Q a b c d M T : ℝ} (hp : 0 < p) (hP : 0 < P) (hq : 0 < q)
    (hQ : 0 < Q) (hP1 : P ≤ 1/4) (hq1 : q ≤ 1/4) (hM : 0 < M) (hbc : b < c)
    (hpl : a*a ≤ p/P) (hph : p/P ≤ M*b) (hql : M*c ≤ q/Q) (hqh : q/Q ≤ d*d)
    (h1 : 1 ≤ d*d) (h2 : d*d-a*a ≤ T) :
    0 < P*q-p*Q ∧ P*q-p*Q ≤ T/16 := by
  have hlt := lt_of_le_of_lt hph (lt_of_lt_of_le (mul_lt_mul_of_pos_left hbc hM) hql)
  rw [div_lt_div_iff₀ hP hQ] at hlt
  have hgap : 0 < P*q-p*Q := by linarith only [hlt]
  refine ⟨hgap, ?_⟩
  have hPQ : P*q ≤ 1/16 := by
    linarith only [mul_le_mul hP1 hq1 hq.le (by norm_num)]
  have hdd : 0 ≤ d*d-a*a := by
    apply sub_nonneg.mpr
    exact hpl.trans (le_trans ((div_lt_div_iff₀ hP hQ).mpr hlt).le hqh)
  calc
    _ ≤ d*d*(P*q-p*Q) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hgap.le
    _ ≤ (d*d-a*a)*(P*q) := by
      linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hP).mp hpl) hq.le,
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hQ).mp hqh) hp.le]
    _ ≤ T/16 := by linarith only [mul_le_mul_of_nonneg_left hPQ hdd,h2]

theorem slBound (a b c d u v w : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    0 < sl a b c v w * sl d c b u v - sl a b c u v * sl d c b v w ∧
    sl a b c v w * sl d c b u v - sl a b c u v * sl d c b v w ≤ (d-a)*(w-u)/16 := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have hd := hc.trans hcd.le
  have hv := hu.le.trans huv.le
  have hw := hv.trans hvw.le
  have huw := huv.trans hvw
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  have hA := slRRself ha hu.le hv hw
  have hD := slRRself hd hu.le hv hw
  have hBC := slRRswap b c u v w
  have hM : 0 < slRR b c u v w :=
    div_pos (slLlim hb hc hu.le hv).1 (slLlim hb hc hv hw).1
  have abc : (a < b ∧ b < c) ∨ (c < b ∧ b < a) := Or.inl ⟨hab,hbc⟩
  have dcb : (d < c ∧ c < b) ∨ (b < c ∧ c < d) := Or.inr ⟨hbc,hcd⟩
  have hP := slRange ha hb hc abc hu.le hv hw (slRpos ha hu.le hw) hM
    (hA.ge.trans (slRRmono ha ha le_rfl hac.le hu.le huv hvw))
    (slRRmono ha hc hab.le le_rfl hu.le huv hvw)
    (hA.ge.trans (slRRmono ha ha hab.le hac.le hu.le huv hvw))
    le_rfl
    (hA.ge.trans (slRRmono ha ha le_rfl hab.le hu.le huv hvw))
    (slRRmono ha hb hab.le hbc.le hu.le huv hvw)
    le_rfl (slRle ha hab.le hu.le huw) (slRle ha hab.le hu.le huw) le_rfl
  have hQ := slRange hd hc hb dcb hu.le hv hw hM (slRpos hd hu.le hw)
    (hBC.ge.trans (slRRmono hc hb hcd.le le_rfl hu.le huv hvw))
    ((slRRmono hd hb le_rfl hbd.le hu.le huv hvw).trans hD.le)
    hBC.ge
    ((slRRmono hc hb hcd.le hbd.le hu.le huv hvw).trans hD.le)
    (slRRmono hb hc hbd.le le_rfl hu.le huv hvw)
    ((slRRmono hd hc le_rfl hcd.le hu.le huv hvw).trans hD.le)
    (slRle hc hcd.le hu.le huw) le_rfl le_rfl (slRle hc hcd.le hu.le huw)
  have hp := slLim ha hb hc abc hu.le hv
  have hP' := slLim ha hb hc abc hv hw
  have hq := slLim hd hc hb dcb hu.le hv
  have hQ' := slLim hd hc hb dcb hv hw
  have ht := slGap ha had hu.le huw
  exact slFinish hp.1 hP'.1 hq.1 hQ'.1 hP'.2 hq.2 hM (slRstrict hb hbc hu.le huw)
    hP.1 hP.2 hQ.1 hQ.2 ht.1 ht.2

end A235334.Six

-- Extract the six row differences and the six column differences.
namespace A235334.Six

theorem detFirst (a b c d e f g h i j k l : ℝ) :
    det4 1 a b c 1 d e f 1 g h i 1 j k l =
    det3 (d-a) (e-b) (f-c) (g-d) (h-e) (i-f) (j-g) (k-h) (l-i) := by
  unfold det4 det3
  ring

theorem detThreeScale (r t v x y z a b c d e f g h i : ℝ) :
    det3 (r*x*a) (r*y*b) (r*z*c) (t*x*d) (t*y*e) (t*z*f) (v*x*g) (v*y*h) (v*z*i) =
    (r*t*v)*(x*y*z)*det3 a b c d e f g h i := by
  unfold det3
  ring

theorem detSmall (r t v x y z A B p q l m n o : ℝ) :
    -det3 (r*x*(1+A*p)) (r*y*(1+A*q)) (r*z*(1+A*l))
      (t*x) (t*y) (t*z) (v*x*(1-B*m)) (v*y*(1-B*n)) (v*z*(1-B*o)) =
    (r*t*v)*(x*y*z)*A*B*((l-q)*(n-m)-(q-p)*(o-n)) := by
  have h := detThreeScale r t v x y z (1+A*p) (1+A*q) (1+A*l) 1 1 1
    (1-B*m) (1-B*n) (1-B*o)
  simp only [mul_one] at h
  rw [h]
  unfold det3
  ring

noncomputable def slopeGap (a b c d u v w : ℝ) :=
  sl a b c v w * sl d c b u v - sl a b c u v * sl d c b v w

noncomputable def front (a b c d u v w : ℝ) :=
  (b-a)*(c-b)*(d-c)*(c-a)*(d-b)*(v-u)*(w-v)

theorem zeroFactor (a b c d u v w : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hu : 0 < u) (huv : u < v) (hvw : v < w) :
    -ker a b c d 0 u v w = front a b c d u v w *
      (u / hh b c u * (v / hh b c v) * (w / hh b c w)) * slopeGap a b c d u v w := by
  have hb := (ha.trans hab.le)
  have hc := (hb.trans hbc.le)
  have hd := (hc.trans hcd.le)
  have hv := hu.le.trans huv.le
  have hw := hv.trans hvw.le
  have hca := (hab.trans hbc).ne'
  have hbd := (hbc.trans hcd).ne
  have hzero (t : ℝ) : s t 0 = 1 := by simp [s]
  unfold ker
  simp only [hzero]
  rw [detFirst, rowDiff a b c u ha hb hc hu.le hca, rowDiff a b c v ha hb hc hv hca,
    rowDiff a b c w ha hb hc hw hca, sDiff b c u hb hc hu.le, sDiff b c v hb hc hv,
    sDiff b c w hb hc hw, lastDiff b c d u hb hc hd hu.le hbd, lastDiff b c d v hb hc hd hv hbd,
    lastDiff b c d w hb hc hd hw hbd, detSmall, ddDiff a b c v w ha hb hc hv hw hca,
    ddDiff d c b u v hd hc hb hu.le hv hbd, ddDiff a b c u v ha hb hc hu.le hv hca,
    ddDiff d c b v w hd hc hb hv hw hbd]
  unfold front slopeGap
  ring

theorem zeroEstimate (a b c d u v w : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (gap : 0 < slopeGap a b c d u v w ∧ slopeGap a b c d u v w ≤ (d-a)*(w-u)/16) :
    0 < -ker a b c d 0 u v w ∧ -ker a b c d 0 u v w ≤ vd a b c d * vd 0 u v w / 128 := by
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hf : 0 < front a b c d u v w := by
    unfold front
    repeat' first | apply mul_pos | apply sub_pos.mpr
    all_goals linarith
  have hp : ∀ t : ℝ, 0 < t → 0 < t / hh b c t ∧ t / hh b c t ≤ t/2 := by
    intro t ht
    exact ⟨div_pos ht (hhPos hb hc ht.le),
      div_le_div_of_nonneg_left ht.le (by norm_num) (hhTwo hb hc ht.le)⟩
  obtain ⟨u1,u2⟩ := hp u hu
  obtain ⟨v1,v2⟩ := hp v hv
  obtain ⟨w1,w2⟩ := hp w hw
  have hprod := mul_pos (mul_pos u1 v1) w1
  have hle := mul_le_mul (mul_le_mul u2 v2 v1.le (by positivity)) w2 w1.le (by positivity)
  rw [zeroFactor a b c d u v w ha hab hbc hcd hu huv hvw]
  refine ⟨mul_pos (mul_pos hf hprod) gap.1, ?_⟩
  calc
    _ ≤ front a b c d u v w * (u/2*(v/2)*(w/2)) * ((d-a)*(w-u)/16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hle hf.le) gap.2 gap.1.le (by positivity)
    _ = _ := by unfold front vd; ring

end A235334.Six

-- Translate the first column parameter to zero and account for scaling.
namespace A235334.Six

def ZeroBound : Prop := ∀ a b c d u v w : ℝ,
    0 ≤ a → a < b → b < c → c < d → 0 < u → u < v → v < w →
    0 < -ker a b c d 0 u v w ∧ -ker a b c d 0 u v w ≤ vd a b c d * vd 0 u v w / 128

noncomputable def T (x e : ℝ) : ℝ := x / (1+x*e)

theorem normNonneg {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) : 0 ≤ T x e := by
  unfold T
  positivity

theorem normDiff {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) :
    (s x e)^2*(s y e)^2*(T y e-T x e) = y-x := by
  rw [sSq hx he,sSq hy he]
  unfold T
  field_simp
  ring

theorem normStrict {x y e : ℝ} (hx : 0 ≤ x) (hxy : x < y) (he : 0 ≤ e) :
    T x e < T y e := by
  have hy := hx.trans hxy.le
  have h : 0 < (s x e)^2*(s y e)^2 :=
    mul_pos (sq_pos_of_pos (sPos hx he)) (sq_pos_of_pos (sPos hy he))
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left h).mp
  rw [normDiff hx hy he]
  exact sub_pos.mpr hxy

theorem normEntry {x e f : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hef : e ≤ f) :
    s x e * 1 * s (T x e) (f-e) = s x f := by
  have ht := normNonneg hx he
  have hfe := sub_nonneg.mpr hef
  rw [mul_one]
  apply (sq_eq_sq₀ (mul_nonneg (sPos hx he).le (sPos ht hfe).le)
    (sPos hx (he.trans hef)).le).mp
  rw [mul_pow, sSq hx he, sSq ht hfe, sSq hx (he.trans hef)]
  unfold T
  field_simp
  ring

theorem normKernel {a b c d e f g h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : e ≤ f) (hg : e ≤ g) (hh0 : e ≤ h) :
    ker a b c d e f g h = (s a e*s b e*s c e*s d e) *
      ker (T a e) (T b e) (T c e) (T d e) 0 (f-e) (g-e) (h-e) := by
  unfold ker
  rw [show (0:ℝ) = e-e by ring, show s a e*s b e*s c e*s d e =
    (s a e*s b e*s c e*s d e)*(1*1*1*1) by ring, ← detScale]
  rw [normEntry ha he (le_refl e),normEntry ha he hf,normEntry ha he hg,normEntry ha he hh0,
    normEntry hb he (le_refl e),normEntry hb he hf,normEntry hb he hg,normEntry hb he hh0,
    normEntry hc he (le_refl e),normEntry hc he hf,normEntry hc he hg,normEntry hc he hh0,
    normEntry hd he (le_refl e),normEntry hd he hf,normEntry hd he hg,normEntry hd he hh0]

theorem normArrange (a b c d l m n x y z : ℝ) :
    (a*b*c*d)^6*(l*m*n*x*y*z) =
    (a^2*b^2*l)*(b^2*c^2*m)*(c^2*d^2*n)*(a^2*c^2*x)*(b^2*d^2*y)*(a^2*d^2*z) := by
  ring

theorem normVd {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (s a e*s b e*s c e*s d e)^6 * vd (T a e) (T b e) (T c e) (T d e) = vd a b c d := by
  unfold vd
  rw [normArrange, normDiff ha hb he,normDiff hb hc he,normDiff hc hd he,
    normDiff ha hc he,normDiff hb hd he,normDiff ha hd he]

theorem normVdShift (e f g h : ℝ) : vd 0 (f-e) (g-e) (h-e) = vd e f g h := by
  unfold vd
  rw [sub_zero,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_zero,
    sub_sub_sub_cancel_right,sub_zero]

theorem normScale {r k X Y V : ℝ} (hr : 1 ≤ r) (hk : 0 < k) (hi : k ≤ X*V/ 128)
    (hv : r^6*X = Y) : 0 < r*k ∧ r*k ≤ Y*V/ 128 := by
  have hr0 := zero_lt_one.trans_le hr
  refine ⟨mul_pos hr0 hk, ?_⟩
  calc
    _ ≤ r^6*k := mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide)) hk.le
    _ ≤ r^6*(X*V/ 128) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = Y*V/ 128 := by rw [← hv]; ring

theorem generalKernel (hz : ZeroBound) : KernelBound := by
  intro a b c d e f g h ha hab hbc hcd he hef hfg hgh
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have hd := hc.trans hcd.le
  have heg := hef.trans hfg
  have heh := heg.trans hgh
  have hr : 1 ≤ s a e*s b e*s c e*s d e :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (sOne ha he) (sOne hb he)) (sOne hc he)) (sOne hd he)
  obtain ⟨hk,hi⟩ := hz (T a e) (T b e) (T c e) (T d e) (f-e) (g-e) (h-e)
    (normNonneg ha he) (normStrict ha hab he) (normStrict hb hbc he) (normStrict hc hcd he)
    (sub_pos.mpr hef) (sub_lt_sub_right hfg e) (sub_lt_sub_right hgh e)
  rw [normVdShift] at hi
  rw [normKernel ha hb hc hd he hef.le heg.le heh.le, ← mul_neg]
  exact normScale hr hk hi (normVd ha hb hc hd he)

end A235334.Six

-- A.2. A grid of sixteen divisors produces a nonzero integral determinant.
namespace A235334.Six

noncomputable def gridCell (n i j : ℝ) : ℝ :=
  Real.sqrt (n/i) * Real.sqrt (1/j) * s (i^2) (j^2/n)

noncomputable def gridRows (n a b c : ℝ) : ℝ :=
  Real.sqrt (n/1) * Real.sqrt (n/a) * Real.sqrt (n/b) * Real.sqrt (n/c)

noncomputable def gridKer (n a b c d e f : ℝ) : ℝ :=
  ker (1^2) (a^2) (b^2) (c^2) (1^2/n) (d^2/n) (e^2/n) (f^2/n)

theorem gridCellInt (n i j : ℕ) (hn : 0 < n) (hi : 0 < i) (hj : 0 < j)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b)) (hdv : i*j ∣ n) :
    ∃ z : ℤ, gridCell n i j = (z : ℝ) := by
  obtain ⟨k,hk⟩ := hdv
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hn : 0 < i*j*k)
  obtain ⟨r,hr⟩ := hP (i*j) k (Nat.mul_pos hi hj) hk0 hk.symm
  have hk' : (n:ℝ) = i*j*k := by exact_mod_cast hk
  have hr' : (i:ℝ)*j+k = (r:ℝ)*r := by exact_mod_cast hr
  refine ⟨r, ?_⟩
  rw [Int.cast_natCast]
  unfold gridCell
  have hs : 0 < s ((i:ℝ)^2) ((j:ℝ)^2/n) := sPos (by positivity) (by positivity)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    sSq (by positivity) (by positivity), pow_two (r:ℝ), ← hr']
  field_simp
  rw [hk']
  ring

theorem gridDetCast (a b c d e f g h i j k l m n o p : ℤ) :
    det4 (a : ℝ) b c d e f g h i j k l m n o p =
      (det4 a b c d e f g h i j k l m n o p : ℤ) := by
  unfold det4 det3
  push_cast
  rfl

theorem gridDetScale (n a b c d e f : ℝ) :
    gridRows n a b c * gridRows 1 d e f * gridKer n a b c d e f =
      det4 (gridCell n 1 1) (gridCell n 1 d) (gridCell n 1 e) (gridCell n 1 f)
        (gridCell n a 1) (gridCell n a d) (gridCell n a e) (gridCell n a f)
        (gridCell n b 1) (gridCell n b d) (gridCell n b e) (gridCell n b f)
        (gridCell n c 1) (gridCell n c d) (gridCell n c e) (gridCell n c f) := by
  unfold gridCell gridRows gridKer ker
  rw [detScale]

theorem gridIntegral (n a b c d e f : ℕ)
    (h : ∀ i j : ℕ, (i=1 ∨ i=a ∨ i=b ∨ i=c) → (j=1 ∨ j=d ∨ j=e ∨ j=f) →
      ∃ z : ℤ, gridCell n i j = (z : ℝ)) :
    ∃ z : ℤ, gridRows n a b c * gridRows 1 d e f * gridKer n a b c d e f = (z:ℝ) := by
  obtain ⟨z11,h11⟩ := h 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨z1d,h1d⟩ := h 1 d (Or.inl rfl) (Or.inr (Or.inl rfl))
  obtain ⟨z1e,h1e⟩ := h 1 e (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨z1f,h1f⟩ := h 1 f (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨za1,ha1⟩ := h a 1 (Or.inr (Or.inl rfl)) (Or.inl rfl)
  obtain ⟨zad,had⟩ := h a d (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  obtain ⟨zae,hae⟩ := h a e (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨zaf,haf⟩ := h a f (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨zb1,hb1⟩ := h b 1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
  obtain ⟨zbd,hbd⟩ := h b d (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
  obtain ⟨zbe,hbe⟩ := h b e (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨zbf,hbf⟩ := h b f (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨zc1,hc1⟩ := h c 1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
  obtain ⟨zcd,hcd⟩ := h c d (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))
  obtain ⟨zce,hce⟩ := h c e (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨zcf,hcf⟩ := h c f (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  simp only [Nat.cast_one] at h11 h1d h1e h1f ha1 hb1 hc1
  refine ⟨det4 z11 z1d z1e z1f za1 zad zae zaf zb1 zbd zbe zbf zc1 zcd zce zcf,?_⟩
  rw [gridDetScale,h11,h1d,h1e,h1f,ha1,had,hae,haf,hb1,hbd,hbe,hbf,hc1,hcd,hce,hcf,gridDetCast]

theorem gridVd (x y z t : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hzt : z < t) :
    0 ≤ vd x y z t ∧ vd x y z t ≤ y*z^2*t^3 := by
  have hy := hx.trans hxy.le
  have hz := hy.trans hyz.le
  have ht := hz.trans hzt.le
  have p := sub_pos.mpr hxy
  have q := sub_pos.mpr hyz
  have r := sub_pos.mpr hzt
  have h := sub_pos.mpr (hxy.trans hyz)
  have k := sub_pos.mpr (hyz.trans hzt)
  have l := sub_pos.mpr (hxy.trans (hyz.trans hzt))
  unfold vd
  constructor
  · positivity
  · calc
      _ ≤ y*z*t*z*t*t := by
        gcongr <;> linarith
      _ = _ := by ring

theorem gridUpper (K : KernelBound) (n a b c d e f : ℝ) (hn : 0 < n)
    (ha : 1 < a) (hab : a < b) (hbc : b < c) (hd : 1 < d) (hde : d < e) (hef : e < f) :
    0 < -gridKer n a b c d e f ∧
    -gridKer n a b c d e f < (a*d)^2 * (b*e)^4 * (c*f)^6 / n^6 := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans hab
  have hd0 : 0 < d := by linarith
  have he0 := hd0.trans hde
  have p : (1:ℝ)^2 < a^2 := pow_lt_pow_left₀ ha (by norm_num) (by decide)
  have q : a^2 < b^2 := pow_lt_pow_left₀ hab ha0.le (by decide)
  have r : b^2 < c^2 := pow_lt_pow_left₀ hbc hb0.le (by decide)
  have i : (1:ℝ)^2/n < d^2/n := div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hd (by norm_num) (by decide)) hn
  have j : d^2/n < e^2/n := div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hde hd0.le (by decide)) hn
  have k : e^2/n < f^2/n := div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hef he0.le (by decide)) hn
  obtain ⟨h1,h2⟩ := K _ _ _ _ _ _ _ _ (by positivity) p q r (by positivity) i j k
  obtain ⟨_,h3⟩ := gridVd _ _ _ _ (by positivity) p q r
  obtain ⟨h4,h5⟩ := gridVd _ _ _ _ (by positivity) i j k
  unfold gridKer
  exact ⟨h1, calc
    _ < vd (1^2) (a^2) (b^2) (c^2) * vd (1^2/n) (d^2/n) (e^2/n) (f^2/n) :=
        by linarith only [h1,h2]
    _ ≤ a^2*(b^2)^2*(c^2)^3 * (d^2/n*(e^2/n)^2*(f^2/n)^3) :=
        mul_le_mul h3 h5 h4 (by positivity)
    _ = _ := by ring⟩

theorem gridRowsPos (n a b c : ℝ) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < gridRows n a b c := by
  unfold gridRows
  positivity

theorem gridRowsSq (n a b c : ℝ) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (gridRows n a b c)^2 = n^4/(a*b*c) := by
  unfold gridRows
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

theorem gridFinal (n x y z r k : ℝ) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hr : 0 < r) (hr2 : r^2 = n^4/(x*y*z)) (h : ∃ w : ℤ, r*k=(w:ℝ))
    (hk : 0 < -k) (hu : -k < x^2*y^4*z^6/n^6) :
    n^8 < x^3*y^7*z^11 := by
  obtain ⟨w,hw⟩ := h
  have hh : r*(-k) = ((-w:ℤ):ℝ) := by rw [mul_neg,hw,Int.cast_neg]
  have h1 : 1 ≤ r*(-k) := by
    have hpos := mul_pos hr hk
    rw [hh] at hpos ⊢
    have hpos' : (0:ℤ) < -w := by exact_mod_cast hpos
    have h1' : (1:ℤ) ≤ -w := by omega
    exact_mod_cast h1'
  have h2 : 1 < r * (x^2*y^4*z^6/n^6) := h1.trans_lt (mul_lt_mul_of_pos_left hu hr)
  have h3 := pow_lt_pow_left₀ h2 (by norm_num) (show (2:ℕ) ≠ 0 by decide)
  have heq : n^4/(x*y*z) * (x^2*y^4*z^6/n^6)^2 = x^3*y^7*z^11/n^8 := by
    field_simp
  rwa [one_pow, mul_pow, hr2, heq, lt_div_iff₀ (by positivity), one_mul] at h3

theorem gridReal (K : KernelBound) (n a b c d e f : ℝ) (hn : 0 < n)
    (ha : 1 < a) (hab : a < b) (hbc : b < c) (hd : 1 < d) (hde : d < e) (hef : e < f)
    (h : ∃ z : ℤ, gridRows n a b c * gridRows 1 d e f * gridKer n a b c d e f = (z:ℝ)) :
    n^8 < (a*d)^3 * (b*e)^7 * (c*f)^11 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 := ha0.trans hab
  have hc0 := hb0.trans hbc
  have hd0 : 0 < d := zero_lt_one.trans hd
  have he0 := hd0.trans hde
  have hf0 := he0.trans hef
  have hr := mul_pos (gridRowsPos n a b c hn ha0 hb0 hc0)
    (gridRowsPos 1 d e f zero_lt_one hd0 he0 hf0)
  have hr2 : (gridRows n a b c * gridRows 1 d e f)^2 = n^4/((a*d)*(b*e)*(c*f)) := by
    rw [mul_pow, gridRowsSq n a b c hn ha0 hb0 hc0,gridRowsSq 1 d e f zero_lt_one hd0 he0 hf0]
    ring
  obtain ⟨hk,hu⟩ := gridUpper K n a b c d e f hn ha hab hbc hd hde hef
  exact gridFinal n (a*d) (b*e) (c*f) _ _ hn (by positivity) (by positivity) (by positivity)
    hr hr2 h hk hu

theorem gridBound (K : KernelBound) (n : ℕ) (hn : 0 < n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b)) (a b c d e f : ℕ)
    (ha : 1 < a) (hab : a < b) (hbc : b < c) (hd : 1 < d) (hde : d < e) (hef : e < f)
    (hdv : ∀ i j : ℕ, (i=1 ∨ i=a ∨ i=b ∨ i=c) → (j=1 ∨ j=d ∨ j=e ∨ j=f) → i*j ∣ n) :
    n^8 < (a*d)^3 * (b*e)^7 * (c*f)^11 := by
  have h := gridIntegral n a b c d e f (by
    intro i j hi hj
    exact gridCellInt n i j hn (by omega) (by omega) hP (hdv i j hi hj))
  exact_mod_cast gridReal K n a b c d e f (by exact_mod_cast hn) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hd)
    (by exact_mod_cast hde) (by exact_mod_cast hef) h

end A235334.Six

-- Choose six prime divisors and use the two grids to derive a contradiction.
namespace A235334.Six

theorem sixProduct {n p q r s t u : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (ht : t ∈ n.primeFactors) (hu : u ∈ n.primeFactors)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) :
    p*q*r*s*t*u ∣ n := by
  have sub : ({p,q,r,s,t,u} : Finset ℕ) ⊆ n.primeFactors := by
    intro x h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) sub).trans
    (Nat.prod_primeFactors_dvd n)
  have hp' : p ∉ ({q,r,s,t,u} : Finset ℕ) := by simp; omega
  have hq' : q ∉ ({r,s,t,u} : Finset ℕ) := by simp; omega
  have hr' : r ∉ ({s,t,u} : Finset ℕ) := by simp; omega
  have hs' : s ∉ ({t,u} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert hp', Finset.prod_insert hq', Finset.prod_insert hr',
    Finset.prod_insert hs', Finset.prod_pair htu.ne] at hd
  simpa only [mul_assoc] using hd

theorem sixOrdered {n : ℕ} (hc : 6 ≤ n.primeFactors.card) :
    ∃ p q r s t u : ℕ, 1 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p*q*r*s*t*u ∣ n := by
  let f := n.primeFactors.orderEmbOfCardLe hc
  have mem : ∀ i, f i ∈ n.primeFactors := n.primeFactors.orderEmbOfCardLe_mem hc
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have h34 : f 3 < f 4 := f.strictMono (by decide)
  have h45 : f 4 < f 5 := f.strictMono (by decide)
  exact ⟨f 0, f 1, f 2, f 3, f 4, f 5, (Nat.prime_of_mem_primeFactors (mem 0)).one_lt,
    h01, h12, h23, h34, h45, sixProduct (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5)
      h01 h12 h23 h34 h45⟩

theorem sixProductBound (p q r s t u : ℕ) (hps : p ≤ s) (hqr : q ≤ r) (htu : t ≤ u) :
    ((p*q)^3 * (r*s)^7 * (t*u)^11)^5 * ((p*r)^3 * (q*s)^7 * (p*q*t)^11)^6 ≤
      (p*q*r*s*t*u)^88 := by
  let F := p^88*q^88*r^53*s^77*t^88*u^55
  calc
    _ = F * (p^11*q^35*t^33) := by unfold F; ring
    _ ≤ F * (s^11*r^35*u^33) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hps 11)
        (Nat.pow_le_pow_left hqr 35)) (Nat.pow_le_pow_left htu 33))
    _ = _ := by unfold F; ring

theorem sixContradiction (n p q r s t u : ℕ) (hn : 0 < n)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (htu : t < u) (hd : p*q*r*s*t*u ∣ n)
    (h1 : n^8 < (p*q)^3 * (r*s)^7 * (t*u)^11)
    (h2 : n^8 < (p*r)^3 * (q*s)^7 * (p*q*t)^11) : False := by
  have h1' := Nat.pow_lt_pow_left (n := 5) h1 (by decide)
  have h2' := Nat.pow_lt_pow_left (n := 6) h2 (by decide)
  have h : n^88 < n^88 := calc
    _ = (n^8)^5 * (n^8)^6 := by ring
    _ < ((p*q)^3 * (r*s)^7 * (t*u)^11)^5 * (n^8)^6 :=
      Nat.mul_lt_mul_of_pos_right h1' (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ h2'.le
    _ ≤ (p*q*r*s*t*u)^88 := sixProductBound p q r s t u (by omega) hqr.le htu.le
    _ ≤ n^88 := Nat.pow_le_pow_left (Nat.le_of_dvd hn hd) 88
  exact (Nat.lt_irrefl _) h

theorem threeOptionsDvd (i a b c : ℕ) (hi : i=1 ∨ i=a ∨ i=b ∨ i=c) : i ∣ a*b*c := by
  rcases hi with rfl|rfl|rfl|rfl
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  · exact Nat.dvd_mul_left _ _

theorem cardBound (n : ℕ) (hn : 0 < n) (bound : ∀ a b c d e f : ℕ,
    1 < a → a < b → b < c → 1 < d → d < e → e < f →
    (∀ i j : ℕ, (i=1 ∨ i=a ∨ i=b ∨ i=c) → (j=1 ∨ j=d ∨ j=e ∨ j=f) → i*j ∣ n) →
    n^8 < (a*d)^3 * (b*e)^7 * (c*f)^11) : n.primeFactors.card ≤ 5 := by
  by_contra! h
  obtain ⟨p,q,r,s,t,u,hp,hpq,hqr,hrs,hst,htu,hd⟩ := sixOrdered (n:=n) (by omega)
  apply sixContradiction n p q r s t u hn hpq hqr hrs htu hd
  · apply bound p r t q s u hp (by omega) (by omega) (by omega) (by omega) (by omega)
    intro i j hi hj
    have hdiv := Nat.mul_dvd_mul (threeOptionsDvd i p r t hi) (threeOptionsDvd j q s u hj)
    rw [show p*r*t*(q*s*u) = p*q*r*s*t*u by ring] at hdiv
    exact hdiv.trans hd
  · have hqp : q < p*q := by
      simpa using Nat.mul_lt_mul_of_pos_right hp (show 0 < q by omega)
    apply bound p q (p*q) r s t hp hpq hqp (by omega) hrs hst
    intro i j hi hj
    have hrow : i ∣ p*q := by
      rcases hi with rfl|rfl|rfl|rfl
      · exact one_dvd _
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left _ _
      · exact dvd_refl _
    have hdiv := dvd_mul_of_dvd_left (Nat.mul_dvd_mul hrow (threeOptionsDvd j r s t hj)) u
    rw [show p*q*(r*s*t)*u = p*q*r*s*t*u by ring] at hdiv
    exact hdiv.trans hd

end A235334.Six

-- The determinant estimate and the bound for all positive integers.
namespace A235334.Six

-- Appendix A, equation (A1). No condition on the integer n is involved.
theorem determinantBound : KernelBound := by
  apply generalKernel
  intro a b c d u v w ha hab hbc hcd hu huv hvw
  exact zeroEstimate a b c d u v w ha hab hbc hcd hu huv hvw
    (slBound a b c d u v w ha hab hbc hcd hu huv hvw)

-- The only arithmetic assumption needed for this bound is the square-sum condition.
theorem atMostFive (n : ℕ)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b)) :
    n.primeFactors.card ≤ 5 := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  exact cardBound n hp (gridBound determinantBound n hp hP)

theorem noSixOrMore (n : ℕ)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b)) :
    ¬ 6 ≤ n.primeFactors.card := by
  have h := atMostFive n hP
  omega

end A235334.Six

namespace A235334.Four

/- Section 2, including the branch with 3 as a prime factor. The lower bound
   m ≥ 57 gives Y > 7a, enough for the same strict integer estimate. -/
theorem vBaseBounds (a b l : ℤ) (ha : 17 ≤ a) (hb : 3 ≤ b) (hl : 3 ≤ l) :
    0 < a*(b^2-1)*(l^2-1) ∧ a*(b^2-1)*(l^2-1) ≤ a*(b*l)^2 := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b^2-1 := by nlinarith only [hb, sq_nonneg (b-3)]
  have hl' : 0 < l^2-1 := by nlinarith only [hl, sq_nonneg (l-3)]
  refine ⟨mul_pos (mul_pos ha' hb') hl', ?_⟩
  rw [mul_pow b l, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by omega : b^2-1 ≤ b^2) ha'.le)
    (by omega : l^2-1 ≤ l^2) hl'.le (mul_nonneg ha'.le (sq_nonneg b))

theorem vYLower (a m G Y δ : ℤ)
    (ha : 17 ≤ a) (hm : 57 ≤ m) (hg : a*m ≤ G+2) (hd : -1 ≤ δ)
    (hy : 0 ≤ Y) (hy2 : Y^2 = m+G*a) :
    4*(G*a+m)+2*m < (G+δ)*Y := by
  have ha' : 0 < a := by omega
  have hm' : 0 < m := by omega
  have hgm : m ≤ G := by
    nlinarith only [hg, hm, mul_le_mul_of_nonneg_right ha hm'.le]
  have hga : 49*a < G := by
    nlinarith only [hg, ha, mul_le_mul_of_nonneg_left hm ha'.le]
  have hG : 0 < G := by omega
  have hyy : 7*a < Y := by
    by_contra h
    have hneg : 0 ≤ 7*a-Y := by omega
    have hpos : 0 ≤ 7*a+Y := by omega
    nlinarith only [hy2, hm, mul_nonneg hneg hpos, mul_lt_mul_of_pos_right hga ha']
  have hbig : 6*m ≤ G*a := by
    nlinarith only [hm, hgm, mul_le_mul_of_nonneg_left ha hG.le]
  have hhalf : 3*G ≤ 4*(G+δ) := by omega
  nlinarith only [hm, hbig, mul_lt_mul_of_pos_left hyy hG, mul_le_mul_of_nonneg_right hhalf hy]

theorem vIntegerCase (a b l W Y e : ℤ) (G : ℕ)
    (ha : 17 ≤ a) (hb : 3 ≤ b) (hl : 3 ≤ l)
    (hm : 57 ≤ b*l) (hba : b ≤ a) (hla : l ≤ a)
    (hn : ¬ a ∣ 4*(b*l)) (hp : G.Prime)
    (he : e = 1 ∨ e = -1) (hg : (G : ℤ) = a*b*l+2*e)
    (hw : 0 ≤ W) (hy : 0 ≤ Y)
    (hw2 : W^2 = (b+G*a*l)*(l+G*a*b)) (hy2 : Y^2 = b*l+G*a) : False := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hl' : 0 < l := by omega
  have hG : (0 : ℤ) < G := by exact_mod_cast hp.pos
  have hgj : a*(b*l) ≤ (G : ℤ)+2 := by rw [← mul_assoc]; omega
  have hpos : 0 < (G : ℤ)*a+b*l := add_pos (mul_pos hG ha') (mul_pos hb' hl')
  have hcong : (G : ℤ) ∣ W^2-Y^2 := by
    refine ⟨a*(b^2+l^2-1+G*a*b*l), ?_⟩
    rw [hw2, hy2]
    ring
  obtain ⟨δ, hd, hdiv⟩ := opChoose G W Y hp hcong
  obtain ⟨hv, hu⟩ := vBaseBounds a b l ha hb hl
  have hne := opNonzero a b l G e δ hn he hd hv hpos
  have hwl := opWLower a b l G W ha' hb' hl' hG hba hla hw hw2
  have hyl := vYLower a (b*l) G Y δ ha hm hgj (by omega) hy hy2
  have hbound := opBound a (b*l) G W Y (a*(b^2-1)*(l^2-1)) e δ
    (mul_pos hb' hl') hgj hpos hwl hyl hv hu he hd
  have hpoly := opPolynomial a b l G e δ W Y hg hd hw2 hy2
  exact opSmallMultiple G W (((G : ℤ)+δ)*Y) _ hG hdiv hpoly hne hbound

theorem vAgainstBlock (a b l G : ℕ) (ha : 17 ≤ a) (hb : 3 ≤ b) (hl : 3 ≤ l)
    (hm : 57 ≤ b*l)
    (hba : b ≤ a) (hla : l ≤ a) (hc : a.Coprime (b*l))
    (hp : G.Prime) (hg : G = a*b*l+2 ∨ a*b*l = G+2)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = (a*b*l)*G → IsSquare (u+v)) :
    False := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hl' : 0 < l := by omega
  have hgp := hp.pos
  obtain ⟨X, hx⟩ := hP b (G*a*l) hb' (by positivity) (by ring)
  obtain ⟨Z, hz⟩ := hP l (G*a*b) hl' (by positivity) (by ring)
  obtain ⟨Y, hy⟩ := hP (b*l) (G*a) (by positivity) (by positivity) (by ring)
  have hw2 : (X*Z)^2 = (b+G*a*l)*(l+G*a*b) := by
    rw [mul_pow, pow_two X, pow_two Z, hx, hz]
  have hy2 : Y^2 = b*l+G*a := by rw [pow_two]; exact hy.symm
  have hn : ¬ a ∣ 4*(b*l) := by
    intro hd
    have ht := Nat.le_of_dvd (by decide : 0 < 4) (hc.dvd_of_dvd_mul_right hd)
    omega
  have hge : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (G : ℤ) = (a : ℤ)*b*l+2*e := by
    rcases hg with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [mul_one]
      exact_mod_cast h
    · have h' : (a : ℤ)*b*l = (G : ℤ)+2 := by exact_mod_cast h
      exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨e, he, h⟩ := hge
  exact vIntegerCase a b l ((X*Z : ℕ) : ℤ) Y e G
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hl)
    (by exact_mod_cast hm) (by exact_mod_cast hba) (by exact_mod_cast hla) (by exact_mod_cast hn)
    hp he h (by positivity) (by positivity) (by exact_mod_cast hw2) (by exact_mod_cast hy2)

theorem vPairLower {b l : ℕ} (hb : b = 3 ∨ 19 ≤ b) (hl : l = 3 ∨ 19 ≤ l)
    (hne : b ≠ l) : 57 ≤ b*l := by
  by_cases h : 19 ≤ b
  · exact Nat.mul_le_mul h (show 3 ≤ l by omega)
  · exact Nat.mul_le_mul (show 3 ≤ b by omega) (show 19 ≤ l by omega)

theorem vExcludeTriple (m g : ℕ) (hs : Squarefree (m*g))
    (hm : m.primeFactors.card = 3) (hg : g.primeFactors.card = 1)
    (hgap : g = m+2 ∨ m = g+2)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ m*g → p = 3 ∨ 19 ≤ p)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = m*g → IsSquare (u+v)) :
    False := by
  obtain ⟨_, sm, sg⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨a,b,l,pa,pb,pl,hba,hla,hnd,hprod⟩ := layoutThreeFactors m sm hm
  obtain ⟨G,hset⟩ := Finset.card_eq_one.mp hg
  have hG : G ∈ g.primeFactors := by simp [hset]
  have pG := Nat.prime_of_mem_primeFactors hG
  have hgG : g = G := by
    have h := Nat.prod_primeFactors_of_squarefree sg
    rw [hset, Finset.prod_singleton] at h
    exact h.symm
  subst m
  subst g
  have ha := hbound a pa ⟨b*l*G, by ring⟩
  have hb := hbound b pb ⟨a*l*G, by ring⟩
  have hl := hbound l pl ⟨a*b*G, by ring⟩

  have cop : a.Coprime (b*l) := pa.coprime_iff_not_dvd.mpr hnd
  have hne : b ≠ l := by
    obtain ⟨cbl, _, _⟩ := Nat.squarefree_mul_iff.mp sm
    exact (Nat.coprime_primes pb pl).mp (cbl.of_dvd_left (dvd_mul_left b a))
  have hm' := vPairLower hb hl hne
  exact vAgainstBlock a b l G (by omega) (by omega) (by omega) hm' hba hla cop pG hgap hP

end A235334.Four

namespace A235334.Five

open A235334.Four

theorem vAgainstTwoTwo (a b l G : ℕ)
    (hb : b = 3 ∨ 19 ≤ b) (hl : l = 3 ∨ 19 ≤ l) (hne : b ≠ l) (hbl : b*l ≤ a)
    (hsq : Squarefree (a*b*l))
    (hp : G.Prime) (hg : G = a*b*l+2 ∨ a*b*l = G+2)
    (hP : ∀ u v : ℕ, 0 < u → 0 < v → u*v = a*b*l*G → IsSquare (u+v)) :
    False := by
  have hba := (Nat.le_mul_of_pos_right b (show 0 < l by omega)).trans hbl
  have hla := (Nat.le_mul_of_pos_left l (show 0 < b by omega)).trans hbl
  rw [Nat.mul_assoc] at hsq
  have hm := vPairLower hb hl hne
  exact vAgainstBlock a b l G (by omega) (by omega) (by omega) hm hba hla
    (Nat.coprime_of_squarefree_mul hsq) hp hg hP

theorem vOneAgainstFour (m g : ℕ) (hsq : Squarefree (m*g))
    (hm4 : m.primeFactors.card = 4) (hg1 : g.primeFactors.card = 1)
    (hgap : g = m+2 ∨ m = g+2)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ m*g → p = 3 ∨ 19 ≤ p)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = m*g → IsSquare (i+j)) :
    False := by
  obtain ⟨_, sm, sg⟩ := Nat.squarefree_mul_iff.mp hsq
  have pg := squarefreeCardOnePrime g sg hg1
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,hset⟩ := Finset.card_eq_four.mp hm4
  have px : x.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have py : y.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have pz : z.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have pw : w.Prime := Nat.prime_of_mem_primeFactors (n := m) (by simp [hset])
  have hprod : m = x*y*z*w := by
    have h := Nat.prod_primeFactors_of_squarefree sm
    have nx : x ∉ ({y,z,w} : Finset ℕ) := by simp [hxy,hxz,hxw]
    have ny : y ∉ ({z,w} : Finset ℕ) := by simp [hyz,hyw]
    rw [hset, Finset.prod_insert nx, Finset.prod_insert ny, Finset.prod_pair hzw] at h
    exact h.symm.trans (by ring)
  rcases le_total (z*w) (x*y) with h | h
  · rw [hprod] at sm hgap hbound hP
    exact vAgainstTwoTwo (x*y) z w g (hbound z pz ⟨x*y*w*g, by ring⟩)
      (hbound w pw ⟨x*y*z*g, by ring⟩) hzw h sm pg hgap hP
  · have hprod' : m = z*w*x*y := by rw [hprod]; ring
    rw [hprod'] at sm hgap hbound hP
    exact vAgainstTwoTwo (z*w) x y g (hbound x px ⟨z*w*y*g, by ring⟩)
      (hbound y py ⟨z*w*x*g, by ring⟩) hxy h sm pg hgap hP

end A235334.Five

namespace A235334.Four

/-- Section 9, exceptional branch. For a = 3, the other three primes are at least
19. Direct comparison of the three pair sums gives Q/n < 3/5. -/
theorem vFourBound (b c d Q : ℤ) (hb : 19 ≤ b) (hbc : b < c) (hcd : c < d)
    (heta : b*c-3*d=2 ∨ b*c-3*d= -2)
    (hq : Q^2 = (3*b+c*d)*(3*c+b*d)*(3*d+b*c)) :
    5*Q < 9*(b*c*d) := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hm : 0 < b*c*d := by positivity
  have h1 : 5*(3*b+c*d) ≤ 6*(c*d) := by
    have h : 15*b ≤ c*d := mul_le_mul (by omega) (by omega) hb0.le hc0.le
    omega
  have h2 : 5*(3*c+b*d) ≤ 6*(b*d) := by
    have h : 15*c ≤ b*d := mul_le_mul (by omega) (by omega) hc0.le hb0.le
    omega
  have h3 : 10*(3*d+b*c) ≤ 21*(b*c) := by
    have h : 19*c ≤ b*c := mul_le_mul_of_nonneg_right hb hc0.le
    omega
  have hsq : 250*Q^2 ≤ 756*(b*c*d)^2 := by
    calc
      _ = (5*(3*b+c*d))*(5*(3*c+b*d))*(10*(3*d+b*c)) := by rw [hq]; ring
      _ ≤ (6*(c*d))*(6*(b*d))*(21*(b*c)) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
      _ = 756*(b*c*d)^2 := by ring
  by_contra! h
  have aux := mul_le_mul h h (by positivity) (by omega)
  nlinarith only [hsq, aux, pow_pos hm 2]

/-- Match signs at b,c,d. The positive alternative for the integer
L = (Q+R)/(4bcd) would give 0 < L < 1. -/
theorem vFourSum (b c d X Y Z : ℤ)
    (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (ndcb : ¬ c ∣ b) (nddb : ¬ d ∣ b) (nddc : ¬ d ∣ c)
    (hb : 19 ≤ b) (hbc : b < c) (hcd : c < d)
    (heta : b*c-3*d=2 ∨ b*c-3*d= -2)
    (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hf : 4 ∣ 3*b*c*d+1)
    (nX : 0 ≤ X) (nY : 0 ≤ Y) (nZ : 0 ≤ Z)
    (hX : X^2=3*b+c*d) (hY : Y^2=3*c+b*d) (hZ : Z^2=3*d+b*c) :
    d = 3+b+c := by
  have oa : Odd (3 : ℤ) := by decide
  have hq : (X*Y*Z)^2=(3*b+c*d)*(3*c+b*d)*(3*d+b*c) := by
    simp only [mul_pow,hX,hY,hZ]
  have fq : 4 ∣ X*Y*Z := fourQ (qEven (oa.mul ob) (oc.mul od) hX) (qEven (oa.mul oc) (ob.mul od) hY)
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hm : 0 < b*c*d := by positivity
  have hbound := vFourBound b c d (X*Y*Z) hb hbc hcd heta hq
  obtain ⟨B,sb,hB⟩ := atFour b 3 c d (X*Y*Z) pb (by rw [hq]; ring)
  obtain ⟨C,sc,hC⟩ := atFour c 3 b d (X*Y*Z) pc (by rw [hq]; ring)
  obtain ⟨D,sd,hD⟩ := atFour d 3 b c (X*Y*Z) pd (by rw [hq]; ring)
  have sa := pmMul (pmMul (pmMinus sb) sc) sd
  have hp : -B*C*D*B*C*D = -1 := by
    calc
      _ = -(B*B)*(C*C)*(D*D) := by ring
      _ = -1 := by rw [pmSq sb, pmSq sc, pmSq sd]; norm_num
  have fr := Five.mergeFourR 3 b c d B C D oa ob oc od hf sb sc sd
  obtain ⟨L,hL⟩ := Five.mergeDivisor 3 b c d (X*Y*Z) (-B*C*D) B C D
    pc pd ndcb nddb nddc hf fq fr hB hC hD
  have hid := hq.trans (fourNorm 3 b c d _ B C D sa sb sc sd hp)
  have hz : (-B*C*D)*3+B*b+C*c+D*d = 0 := by
    by_contra hs
    have h := Five.mergeBounds 3 1 (b*c*d) L (X*Y*Z)
      ((-B*C*D)*(b*c*d)+B*(3*c*d)+C*(3*b*d)+D*(3*b*c)) _
      (by decide) (by decide) hm (by positivity) hs
      (by rw [show 3*1*(b*c*d) = 3*b*c*d by ring]; exact hid)
      (by rw [mul_one]; omega) hL
    omega
  have hdeg := Five.degOfSigns 3 b c d _ B C D sa sb sc sd hp hz
  unfold Five.Deg at hdeg
  omega

/-- In the four-prime branch with 3 dividing n, the largest would be
3 + b + c, contradicting its residue modulo 3. -/
theorem vFourBalanced (n a b c d : ℕ) (_hs : Squarefree n)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : a=3) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hprod : n=a*b*c*d) (heta : a*d+2=b*c ∨ b*c+2=a*d)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ n → p=3 ∨ (19 ≤ p ∧ p % 3 = 1))
    (hf : (4:ℤ) ∣ (n:ℤ)+1)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j)) : False := by
  have ha0 := pa.pos
  have hb0 := pb.pos
  have hc0 := pc.pos
  have hd0 := pd.pos
  have hb := hbound b pb ⟨a*c*d,by rw [hprod]; ring⟩
  have hc := hbound c pc ⟨a*b*d,by rw [hprod]; ring⟩
  have hd := hbound d pd ⟨a*b*c,by rw [hprod]; ring⟩
  rw [hprod] at hf
  push_cast at hf
  have hη : (b : ℤ)*c-(a : ℤ)*d=2 ∨ (b : ℤ)*c-(a : ℤ)*d= -2 := by
    rcases heta with h|h
    · have h' : (a : ℤ)*d+2=(b : ℤ)*c := by exact_mod_cast h
      exact Or.inl (by linarith only [h'])
    · have h' : (b : ℤ)*c+2=(a : ℤ)*d := by exact_mod_cast h
      exact Or.inr (by linarith only [h'])
  obtain ⟨X,nX,hX⟩ := takeRoot n (a*b) (c*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨Y,nY,hY⟩ := takeRoot n (a*c) (b*d) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  obtain ⟨Z,nZ,hZ⟩ := takeRoot n (a*d) (b*c) hP
    (by positivity) (by positivity) (by rw [hprod]; ring)
  push_cast at hX hY hZ
  have h3 : (a : ℤ) = 3 := by omega
  rw [h3] at hX hY hZ hη hf
  have hsum := vFourSum b c d X Y Z
    (Nat.prime_iff_prime_int.mp pb) (Nat.prime_iff_prime_int.mp pc)
    (Nat.prime_iff_prime_int.mp pd) (avoidOther pc pb (by omega))
    (avoidOther pd pb (by omega)) (avoidOther pd pc (by omega))
    (by omega) (by omega) (by omega) hη (primeOddInt b pb (by omega))
    (primeOddInt c pc (by omega)) (primeOddInt d pd (by omega)) hf nX nY nZ hX hY hZ
  omega

end A235334.Four

namespace A235334.Four

-- §9. The side containing the smallest prime also contains the largest.
theorem vOppositeOrder {x y u v : ℕ} (hx : 2 ≤ x)
    (hxy : x < y) (hxu : x < u) (hprod : u*v ≤ x*y+2) :
    v < y := by
  by_contra! hv
  have h := Nat.mul_le_mul (show x+1 ≤ u from hxu) hv
  rw [add_mul, one_mul] at h
  omega

theorem vNoFour (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (hsq : Squarefree n) (h3 : 3 ∣ n)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ n → p=3 ∨ (19 ≤ p ∧ p % 3 = 1))
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j)) :
    n.primeFactors.card ≠ 4 := by
  intro hcard
  have balanced (a b c d : ℕ) (pa : a.Prime) (pb : b.Prime)
      (pc : c.Prime) (pd : d.Prime) (hab : a<b) (hbc : b<c) (hcd : c<d)
      (hprod : n=a*b*c*d) (heta : a*d+2=b*c ∨ b*c+2=a*d) : False := by
    have ha := hbound a pa ⟨b*c*d, by rw [hprod]; ring⟩
    rw [hprod, Nat.prime_three.dvd_mul, Nat.prime_three.dvd_mul,
        Nat.prime_three.dvd_mul, Nat.prime_dvd_prime_iff_eq Nat.prime_three pa,
        Nat.prime_dvd_prime_iff_eq Nat.prime_three pb,
        Nat.prime_dvd_prime_iff_eq Nat.prime_three pc,
        Nat.prime_dvd_prime_iff_eq Nat.prime_three pd] at h3
    exact vFourBalanced n a b c d hsq pa pb pc pd (by omega) hab hbc hcd hprod heta
      hbound (fourShape t n ht hn) hP
  have lower : ∀ p : ℕ, p.Prime → p ∣ n → p=3 ∨ 19 ≤ p := by
    intro p hp hd
    exact (hbound p hp hd).imp_right And.left
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 1 < m := by dsimp [m]; omega
  have hg : 1 < g := by dsimp [g]; omega
  have gap : m+2 = g := by dsimp [m,g]; omega
  change n=m*g at hn
  rw [hn] at hsq hcard lower hP
  obtain ⟨hcop,sm,sg⟩ := Nat.squarefree_mul_iff.mp hsq
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hcard
  have hmpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hgpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hg)
  by_cases hm3 : m.primeFactors.card = 3
  · exact vExcludeTriple m g hsq hm3 (by omega) (Or.inl gap.symm) lower hP
  by_cases hg3 : g.primeFactors.card = 3
  · rw [Nat.mul_comm m g] at hsq lower hP
    exact vExcludeTriple g m hsq hg3 (by omega) (Or.inr gap.symm) lower hP
  obtain ⟨x,y,px,py,hxy,hx,hprod⟩ := layoutTwoFactors m sm (by omega)
  obtain ⟨u,v,pu,pv,huv,hu,kprod⟩ := layoutTwoFactors g sg (by omega)
  have hne : x ≠ u := by
    intro he
    rw [he] at hx
    exact Finset.disjoint_left.mp hcop.disjoint_primeFactors hx hu
  rw [hprod,kprod] at gap
  rcases lt_or_gt_of_ne hne with h|h
  · have hvy := vOppositeOrder (v:=v) px.two_le hxy h (by omega)
    exact balanced x u v y px pu pv py h huv hvy (by rw [hn,hprod,kprod]; ring) (Or.inl gap)
  · have hyv := vOppositeOrder (v:=y) pu.two_le huv h (by omega)
    exact balanced u x y v pu px py pv h hxy hyv (by rw [hn,hprod,kprod]; ring) (Or.inr gap)

end A235334.Four

namespace A235334.Five

-- §6, least prime 3.  The three-prime side is at least 3 · 19².
theorem vThreeRatios (M G : ℚ) (hm : 1083 ≤ M) (gap : |M-G| ≤ 2) :
    M/G ≤ 501/500 ∧ G/M ≤ 501/500 := by
  obtain ⟨lo,hi⟩ := abs_le.mp gap
  have hM : 0 < M := by linarith
  have hG : 0 < G := by linarith
  constructor
  · rw [div_le_iff₀ hG]
    linarith
  · rw [div_le_iff₀ hM]
    linarith

theorem vThreeInv (x : ℚ) (hx : 19 ≤ x) : (1/x)^2 ≤ (1/19 : ℚ)^2 := by
  have hx0 : 0 < x := by linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx)

-- Evaluate the normalized sum of squares separately for the two placements.
theorem vThreeAligned (v b c d Q : ℚ) (hv : 19 ≤ v) (hb : 19 ≤ b)
    (hc : 19 ≤ c) (hd : 19 ≤ d) (gap : |3*v*b-c*d| ≤ 2) (hq : SqQ 3 v b c d Q) :
    (Q/(v*b*c*d))^2 < (11/10)^2 := by
  have hv0 : 0 < v := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hm : 1083 ≤ 3*v*b := by
    calc
      (1083:ℚ) = 3*19*19 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hf,hg⟩ := vThreeRatios _ _ hm gap
  have h₁ : (1/v)^2+9*(1/b)^2 ≤ 10*(1/19:ℚ)^2 := by
    linarith only [vThreeInv v hv, vThreeInv b hb]
  have h₂ : 9*((1/c)^2+(1/d)^2) ≤ 18*(1/19:ℚ)^2 := by
    linarith only [vThreeInv c hc, vThreeInv d hd]
  calc
    _ = (1+3*v*b/(c*d))*((1/v)^2+9*(1/b)^2) +
        (1+c*d/(3*v*b))*(9*((1/c)^2+(1/d)^2)) := by
      unfold SqQ at hq
      rw [div_pow,hq]
      field_simp
      ring
    _ ≤ (1+501/500)*(10*(1/19)^2)+(1+501/500)*(18*(1/19)^2) := by
      exact add_le_add
        (mul_le_mul (add_le_add le_rfl hf) h₁ (by positivity) (by positivity))
        (mul_le_mul (add_le_add le_rfl hg) h₂ (by positivity) (by positivity))
    _ < _ := by norm_num

theorem vThreeSplit (v b c d Q : ℚ) (hv : 19 ≤ v) (hb : 19 ≤ b)
    (hc : 19 ≤ c) (hd : 19 ≤ d) (gap : |v*c*d-3*b| ≤ 2) (hq : SqQ 3 v b c d Q) :
    (Q/(v*b*c*d))^2 < (11/10)^2 := by
  have hv0 : 0 < v := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hm : 1083 ≤ v*c*d := by
    calc
      (1083:ℚ) = 3*19*19 := by norm_num
      _ ≤ _ := by gcongr; linarith
  obtain ⟨hf,hg⟩ := vThreeRatios _ _ hm gap
  have h₁ : (1/v)^2+9*((1/b)^2+(1/c)^2+(1/d)^2) ≤ 28*(1/19:ℚ)^2 := by
    linarith only [vThreeInv v hv,vThreeInv b hb,vThreeInv c hc,vThreeInv d hd]
  have h₂ : 81*(1/c)^2*(1/d)^2+9*(1/v)^2*((1/c)^2+(1/d)^2) ≤ 99*(1/19:ℚ)^4 := by
    have hv' := vThreeInv v hv
    have hc' := vThreeInv c hc
    have hd' := vThreeInv d hd
    linarith only [mul_le_mul hc' hd' (sq_nonneg _) (sq_nonneg _),
      mul_le_mul hv' hc' (sq_nonneg _) (sq_nonneg _),
      mul_le_mul hv' hd' (sq_nonneg _) (sq_nonneg _)]
  calc
    _ = ((1/v)^2+9*((1/b)^2+(1/c)^2+(1/d)^2)) + 3*b/(v*c*d)
        + v*c*d/(3*b)*(81*(1/c)^2*(1/d)^2+9*(1/v)^2*((1/c)^2+(1/d)^2)) := by
      unfold SqQ at hq
      rw [div_pow,hq]
      field_simp
      ring
    _ ≤ 28*(1/19)^2+501/500+501/500*(99*(1/19)^4) :=
      add_le_add (add_le_add h₁ hg) (mul_le_mul hf h₂ (by positivity) (by positivity))
    _ < _ := by norm_num

-- Equation (2) contradicts the upper bound from (3), since
-- (3|R|)/n ≤ 10/19 while (3Q)/n < 11/10.
theorem vThreeImpossible {v b c d : ℕ} {Q : ℚ}
    (hv : 19 ≤ v) (hb : 19 ≤ b) (hc : 19 ≤ c) (hd : 19 ≤ d)
    (hQ : Q/((v:ℚ)*b*c*d) < 11/10) (he : Step 3 v b c d Q) : False := by
  obtain ⟨k,A,B,C,D,_,sa,sb,sc,sd,_,ve,eq⟩ := he
  have v0 : 0 < v := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have d0 : 0 < d := by omega
  push_cast at ve eq
  have normEq :
      Q/(v*b*c*d)+B*(3/(b:ℚ)) = 2+A*(1/(v:ℚ))-C*(3/(c:ℚ))-D*(3/(d:ℚ)) := by
    field_simp
    linear_combination eq - 2*(b:ℚ)*c*d*ve
  have ha := (stepSigned sa (show 0 ≤ 1/(v:ℚ) by positivity)).1
  have hb' := (stepSigned sb (show 0 ≤ 3/(b:ℚ) by positivity)).2
  have hc' := (stepSigned sc (show 0 ≤ 3/(c:ℚ) by positivity)).2
  have hd' := (stepSigned sd (show 0 ≤ 3/(d:ℚ) by positivity)).2
  have vu : 1/(v:ℚ) ≤ 1/19 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast hv)
  have bu : 3/(b:ℚ) ≤ 3/19 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast hb)
  have cu : 3/(c:ℚ) ≤ 3/19 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast hc)
  have du : 3/(d:ℚ) ≤ 3/19 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast hd)
  linarith only [normEq,hQ,ha,hb',hc',hd',vu,bu,cu,du]

theorem vForceThree (v b c d : ℕ) (hv : 19 ≤ v) (hb : 19 ≤ b) (hc : 19 ≤ c)
    (hd : 19 ≤ d) (gap : (3*v*b+2=c*d ∨ c*d+2=3*v*b) ∨ (3*b+2=v*c*d ∨ v*c*d+2=3*b))
    (hQ : ∃ Q : ℚ, 0 ≤ Q ∧ SqQ 3 v b c d Q ∧
      (Q < 2*(v:ℚ)*b*c*d → DegN (3*v) b c d ∨ Step 3 v b c d Q)) :
    DegN (3*v) b c d := by
  obtain ⟨Q,_,hsq,hstep⟩ := hQ
  have hv' : 19 ≤ (v:ℚ) := by exact_mod_cast hv
  have hb' : 19 ≤ (b:ℚ) := by exact_mod_cast hb
  have hc' : 19 ≤ (c:ℚ) := by exact_mod_cast hc
  have hd' : 19 ≤ (d:ℚ) := by exact_mod_cast hd
  have hl : (Q/((v:ℚ)*b*c*d))^2 < (11/10)^2 := by
    rcases gap with h|h
    · apply vThreeAligned _ _ _ _ Q hv' hb' hc' hd' _ hsq
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using alignedNatGap h
    · apply vThreeSplit _ _ _ _ Q hv' hb' hc' hd' _ hsq
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using alignedNatGap h.symm
  have hl' : Q/((v:ℚ)*b*c*d) < 11/10 := by
    by_contra! hx
    exact hl.not_ge ((sq_le_sq₀ (by norm_num) (by linarith only [hx])).mpr hx)
  have v0 : 0 < v := by omega
  have b0 : 0 < b := by omega
  have c0 : 0 < c := by omega
  have d0 : 0 < d := by omega
  have hs : Q < 2*(v:ℚ)*b*c*d := by
    have h2 : Q/((v:ℚ)*b*c*d) < 2 := by linarith only [hl']
    linarith only [(div_lt_iff₀ (show 0 < (v:ℚ)*b*c*d by positivity)).mp h2]
  exact (hstep hs).resolve_right (vThreeImpossible hv hb hc hd hl')

end A235334.Five

namespace A235334.Five

-- §2 still rules out 1 + 4 when the least prime is 3.
theorem vLayoutFive (t n : ℕ) (ht : 2 ≤ t) (hn : n=(2*t^2-1)*(2*t^2+1))
    (hsq : Squarefree n)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ n → p=3 ∨ 19 ≤ p)
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j = n → IsSquare (i+j))
    (hc : n.primeFactors.card=5) :
    ∃ a b c x y : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ x.Prime ∧ y.Prime ∧
      a<b ∧ b<c ∧ x<y ∧ n=a*b*c*x*y ∧ (a*b*c+2=x*y ∨ x*y+2=a*b*c) := by
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 1 < m := by dsimp [m]; omega
  have hg : 1 < g := by dsimp [g]; omega
  have hgap : m+2 = g := by dsimp [m,g]; omega
  change n = m*g at hn
  have hs := hsq
  rw [hn] at hs hc hbound hP
  have hcop := Nat.coprime_of_squarefree_mul hs
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hc
  have hmpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hgpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hg)
  by_cases hm4 : m.primeFactors.card = 4
  · exact False.elim (vOneAgainstFour m g hs hm4 (by omega) (Or.inl hgap.symm) hbound hP)
  by_cases hg4 : g.primeFactors.card = 4
  · rw [Nat.mul_comm m g] at hs hbound hP
    exact False.elim (vOneAgainstFour g m hs hg4 (by omega) (Or.inr hgap.symm) hbound hP)
  by_cases hm3 : m.primeFactors.card = 3
  · exact twoAgainstThree n m g hsq hn hm3 (by omega) (Or.inl hgap)
  · rw [Nat.mul_comm m g] at hn
    exact twoAgainstThree n g m hsq hn (by omega) (by omega) (Or.inr hgap)

-- §6. Pair 3 with two distinct primes on the three-prime side.
-- In either placement of 3, the two forced degeneracies contradict §5.
theorem vNoFive (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (hsq : Squarefree n) (h3 : 3 ∣ n)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ n → p=3 ∨ (19 ≤ p ∧ p % 3 = 1))
    (hP : ∀ i j : ℕ, 0 < i → 0 < j → i*j=n → IsSquare (i+j)) :
    n.primeFactors.card ≠ 5 := by
  intro hc
  have hfour : 4 ∣ n+1 := by exact_mod_cast fourShape t n ht hn
  have ho : Odd n := ⟨n/2,by omega⟩
  have lows (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p=3 ∨ 19 ≤ p :=
    (hbound p hp hd).imp_right And.left
  obtain ⟨a,b,c,x,y,pa,pb,pc,px,py,hab,hbc,hxy,hprod,gap⟩ :=
    vLayoutFive t n ht hn hsq lows hP hc
  have ha := lows a pa ⟨b*c*x*y, by rw [hprod]; ring⟩
  have hb := lows b pb ⟨a*c*x*y, by rw [hprod]; ring⟩
  have hx := lows x px ⟨a*b*c*y, by rw [hprod]; ring⟩
  have hy := lows y py ⟨a*b*c*x, by rw [hprod]; ring⟩
  have hax : a ≠ x := by
    intro h
    exact avoidProductSq (b:=x) (z:=b*c*y) hsq pa (by rw [hprod]; ring) (by rw [h])
  have hb' : 19 ≤ b := by omega
  have hc' : 19 ≤ c := by omega
  have hy' : 19 ≤ y := by omega
  rw [hprod] at h3
  simp only [Nat.prime_three.dvd_mul, Nat.prime_dvd_prime_iff_eq Nat.prime_three pa,
    Nat.prime_dvd_prime_iff_eq Nat.prime_three pb, Nat.prime_dvd_prime_iff_eq Nat.prime_three pc,
    Nat.prime_dvd_prime_iff_eq Nat.prime_three px, Nat.prime_dvd_prime_iff_eq Nat.prime_three py] at h3
  rcases (show a=3 ∨ x=3 by omega) with h|h
  · subst a
    have hx' : 19 ≤ x := by omega
    have h₁ := vForceThree b c x y hb' hc' hx' hy' (Or.inl gap)
      (chooseQGeneral hsq hfour hP 3 b c x y pa pb pc px py (by decide) (by omega)
        (by omega) (by omega) (by omega) hprod)
    have h₂ := vForceThree c b x y hc' hb' hx' hy'
      (Or.inl (by rw [show 3*c*b=3*b*c by ring]; exact gap))
      (chooseQGeneral hsq hfour hP 3 c b x y pa pc pb px py (by decide) (by omega)
        (by omega) (by omega) (by omega) (by rw [hprod]; ring))
    exact noShared n 3 b c x y hsq ho hP hprod (by decide) hbc.ne h₁ h₂
  · subst x
    have ha' : 19 ≤ a := by omega
    have h₁ := vForceThree a y b c ha' hy' hb' hc' (Or.inr gap.symm)
      (chooseQGeneral hsq hfour hP 3 a y b c px pa py pb pc (by decide) (by omega)
        (by omega) (by omega) (by omega) (by rw [hprod]; ring))
    have h₂ := vForceThree b y a c hb' hy' ha' hc'
      (Or.inr (by rw [Nat.mul_comm b a]; exact gap.symm))
      (chooseQGeneral hsq hfour hP 3 b y a c px pb py pa pc (by decide) (by omega)
        (by omega) (by omega) (by omega) (by rw [hprod]; ring))
    apply noShared n 3 a b y c hsq ho hP (by rw [hprod]; ring) (by decide) hab.ne
    · unfold DegN at h₁ ⊢
      omega
    · unfold DegN at h₂ ⊢
      omega

end A235334.Five

namespace A235334.Six

/-- Identify the polynomial used for the integral grid with Mathlib's determinant. -/
theorem det4_eq_det {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    det4 (M 0 0) (M 0 1) (M 0 2) (M 0 3)
         (M 1 0) (M 1 1) (M 1 2) (M 1 3)
         (M 2 0) (M 2 1) (M 2 2) (M 2 3)
         (M 3 0) (M 3 1) (M 3 2) (M 3 3) = M.det := by
  have d3 (A : Matrix (Fin 3) (Fin 3) R) :
      A.det = det3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
        (A 2 0) (A 2 1) (A 2 2) := by
    rw [Matrix.det_fin_three, det3]
    ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [d3, Matrix.submatrix_apply]
  change _ = (-1 : R)^0 * M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3)
      (M 3 1) (M 3 2) (M 3 3)
    + (-1 : R)^1 * M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3)
      (M 3 0) (M 3 2) (M 3 3)
    + (-1 : R)^2 * M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3)
      (M 3 0) (M 3 1) (M 3 3)
    + (-1 : R)^3 * M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2)
      (M 3 0) (M 3 1) (M 3 2)
  unfold det4
  ring

end A235334.Six

namespace A235334.Six

/-- Appendix A (A1) with Mathlib's matrix determinant and real square roots. -/
theorem appendixA (x y : Fin 4 → ℝ) (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (hX : StrictMono x) (hY : StrictMono y) :
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => Real.sqrt (1 + x i*y j)
    0 < -M.det ∧ -M.det ≤ vd (x 0) (x 1) (x 2) (x 3) * vd (y 0) (y 1) (y 2) (y 3) / 128 := by
  dsimp only
  rw [← det4_eq_det]
  exact determinantBound (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
    hx (hX (by decide)) (hX (by decide)) (hX (by decide))
    hy (hY (by decide)) (hY (by decide)) (hY (by decide))

end A235334.Six

namespace A235334

/-- §1. In the branch where 3 does not divide n, the form n+1=4t⁴ forces 3 ∣ t. -/
theorem localAwayThree (t n : ℕ) (he : n+1 = 4*t^4) (hn : ¬3 ∣ n) : 3 ∣ t := by
  have h := squareResidueThree t
  rcases h with h|h
  · exact Nat.prime_three.dvd_of_dvd_pow (n:=2) (by rw [pow_two]; omega)
  · have h4 : t^4 % 3 = 1 := by
      rw [show t^4 = t*t*(t*t) by ring, Nat.mul_mod, h]
    omega

/-- The two branches of §1 exhaust the four- and five-prime cases. -/
theorem excludeFourFive (t n : ℕ) (ht : 2 ≤ t) (he : n+1 = 4*t^4)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (hs : Squarefree n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b=n → IsSquare (a+b)) :
    n.primeFactors.card ≠ 4 ∧ n.primeFactors.card ≠ 5 := by
  by_cases h : 3 ∣ n
  · have bounds := localThree t n ht hn h hP
    exact ⟨Four.vNoFour t n ht hn hs h bounds hP, Five.vNoFive t n ht hn hs h bounds hP⟩
  · have ht3 := localAwayThree t n he h
    exact ⟨Four.noFourPrimeFactors t n ht hn ht3 hs hP,
           Five.noFivePrimeFactors t n ht hn ht3 hs hP⟩

/-- The factors are coprime nonunits. With at most two distinct primes
in their squarefree product, each must itself be a prime. -/
theorem twoFactorsPrime (t n : ℕ) (ht : 2 ≤ t)
    (hn : n=(2*t^2-1)*(2*t^2+1)) (hsq : Squarefree n)
    (hcard : n.primeFactors.card ≤ 2) :
    (2*t^2-1).Prime ∧ (2*t^2+1).Prime := by
  let m := 2*t^2-1
  let g := 2*t^2+1
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 1 < m := by dsimp [m]; omega
  have hg : 1 < g := by dsimp [g]; omega
  change n = m*g at hn
  rw [hn] at hsq hcard
  obtain ⟨hcop, sm, sg⟩ := Nat.squarefree_mul_iff.mp hsq
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at hcard
  have hmpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hgpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hg)
  exact ⟨squarefreeCardOnePrime m sm (by omega), squarefreeCardOnePrime g sg (by omega)⟩

/-- The forward implication in the manuscript, without any preconditions on t
or on the prime factors of n. -/
theorem manuscript (n : ℕ) (hn : 3 < n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a*b=n → IsSquare (a+b)) :
    ∃ t : ℕ, 2 ≤ t ∧ n = (2*t^2-1)*(2*t^2+1) ∧
      (2*t^2-1).Prime ∧ (2*t^2+1).Prime := by
  obtain ⟨t,ht,he,hnorm⟩ := normalForm n hn hP
  have hs := shapeSquarefree t n ht hnorm hP
  have upper := Six.atMostFive n hP
  have notThree := noThreePrimeFactors t n ht hnorm hs hP
  obtain ⟨notFour,notFive⟩ := excludeFourFive t n ht he hnorm hs hP
  exact ⟨t, ht, hnorm, twoFactorsPrime t n ht hnorm hs (by omega)⟩

/-- A235334 in the original twin-prime formulation. -/
theorem conjecture : ∀ n : ℕ, 3 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) →
    (∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ n = p * (p + 2)) ∧ IsSquare (n + 1) := by
  intro n hn hP
  obtain ⟨t,ht,he,ha,hb⟩ := manuscript n hn hP
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have heq : 2*t^2-1+2 = 2*t^2+1 := by omega
  refine ⟨⟨2*t^2-1,ha,?_,?_⟩,?_⟩
  · rw [heq]; exact hb
  · rw [heq]; exact he
  · rw [Nat.add_comm]
    exact hP 1 n (by decide) (by omega) (one_mul _)

-- There are at most two unordered factor pairs of a product of two primes.
theorem twoPrimePairSum {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hab : a*b = p*q) : a+b = p*q+1 ∨ a+b = p+q := by
  have first (i j : ℕ) (hij : i*j = p*q) (hd : p ∣ i) :
      i+j = p*q+1 ∨ i+j = p+q := by
    obtain ⟨k,hk⟩ := hd
    have hkq : k*j = q := by
      rw [hk, Nat.mul_assoc] at hij
      exact Nat.eq_of_mul_eq_mul_left hp.pos hij
    have hj : j ∣ q := ⟨k, by rw [← hkq, Nat.mul_comm]⟩
    rcases (Nat.dvd_prime hq).mp hj with h | h
    · left
      rw [h, Nat.mul_one] at hij
      rw [h, hij]
    · right
      rw [h] at hij
      have hi := Nat.eq_of_mul_eq_mul_right hq.pos hij
      rw [h, hi]
  rcases hp.dvd_mul.mp (show p ∣ a*b by rw [hab]; exact Nat.dvd_mul_right _ _) with h | h
  · exact first a b hab h
  · rw [Nat.add_comm a b]
    exact first b a (by rw [Nat.mul_comm b a, hab]) h

theorem normalizedConverse (t n : ℕ) (ht : 2 ≤ t)
    (hn : n = (2*t^2-1)*(2*t^2+1))
    (hp : (2*t^2-1).Prime) (hq : (2*t^2+1).Prime) :
    ∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b) := by
  intro a b _ _ hab
  have ht2 : 4 ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul ht ht
  have hm : 2*t^2-1+1 = 2*t^2 := by omega
  have hj : 2*t^2-1+2 = 2*t^2+1 := by omega
  rcases twoPrimePairSum hp hq (hab.trans hn) with h|h
  · refine ⟨2*t^2, ?_⟩
    calc
      a+b = (2*t^2-1)*(2*t^2-1+2)+1 := by rw [hj, h]
      _ = (2*t^2-1+1)*(2*t^2-1+1) := by ring
      _ = _ := by rw [hm]
  · refine ⟨2*t, ?_⟩
    calc
      a+b = 2*t^2+2*t^2 := by omega
      _ = _ := by ring

theorem smallPositive (n : ℕ) (hn : 0 < n) (hle : n ≤ 3) :
    (∀ a b : ℕ, 0 < a → 0 < b → a*b = n → IsSquare (a+b)) ↔ n = 3 := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h 1 n (by decide) hn (by simp)
    by_cases h2 : 2 ≤ z
    · have h4 : 4 ≤ z*z := Nat.mul_le_mul h2 h2
      omega
    · have h1 : z*z ≤ 1 := Nat.mul_le_mul (show z ≤ 1 by omega) (show z ≤ 1 by omega)
      omega
  · intro h a b _ _ hab
    rw [h] at hab
    have hd : a ∣ 3 := ⟨b, hab.symm⟩
    refine ⟨2, ?_⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with ha|ha <;> rw [ha] at hab ⊢ <;> omega

/-- Characterization of the positive integers in OEIS A235334, including the first term. -/
theorem classification (n : ℕ) (hn : 0 < n) :
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) ↔
    n = 3 ∨ ∃ t : ℕ, 2 ≤ t ∧ n = (2*t^2-1)*(2*t^2+1) ∧
      (2*t^2-1).Prime ∧ (2*t^2+1).Prime := by
  constructor
  · intro hP
    rcases le_or_gt n 3 with hle | hgt
    · exact Or.inl ((smallPositive n hn hle).mp hP)
    exact Or.inr (manuscript n hgt hP)
  · rintro (h | ⟨t, ht, he, hp, hq⟩)
    · exact (smallPositive n hn h.le).mpr h
    · exact normalizedConverse t n ht he hp hq

end A235334

theorem OMA.solution : type_of% @OMA.S_oeis_a235334.main := by
  exact A235334.conjecture
