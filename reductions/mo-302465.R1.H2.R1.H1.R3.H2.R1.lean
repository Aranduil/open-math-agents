import OMAReductions.R_mo_302465_R1_H2_R1_H1_R3
import Mathlib

-- Reduction mo-302465.R1.H2.R1.H1.R3.H2.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/302465

namespace OMA.R_mo_302465_R1_H2_R1_H1_R3_H2_R1

-- The three-square argument in the class 1 mod 8 adapts @northwind-forge's
-- Dirichlet proof in #210530, with its predicates P and Q inlined.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4a7817b9b4bc51bf4c2b442848254f27b5e8746/proofs/oeis-a003679.R2.H1.lean#L36-L252 (via LTS Wiki)
namespace ThreeSquares
theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem one (m : ℕ) (h : m%8 = 1) : ∃ x y z : ℤ, x^2+y^2+z^2 = m :=
  caseO m 3 (3*m/2) (by omega) (by omega) (by omega) (by omega)
end ThreeSquares

-- The prime selection, the parity table and the parity change are adapted
-- from @KishanBagaria's proof of the sibling step. We reprove existence
-- of the integral neighbor using Mathlib quaternions and scalar divisibility.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-302465.R1.H2.R1.H1.R3.H1.lean
private theorem jacobi_nat_congr {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym a m = jacobiSym b m := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

/-- A reduced class of primes three modulo four and quadratic nonresidues for m. -/
theorem nonresidue_class (m : ℕ) (hm : Squarefree m) (hm1 : m≠1) (h4 : m%4=1) :
    ∃ a : ℕ, a.Coprime (4*m) ∧ a%4=3 ∧ jacobiSym a m= -1 := by
  obtain ⟨r,hr,⟨j,eq⟩⟩ := Nat.exists_prime_and_dvd hm1
  have h0 : 0 < m := by omega
  have j0 : j≠0 := by rintro rfl; simp_all
  have rj : r.Coprime j := Nat.coprime_of_squarefree_mul (eq ▸ hm)
  have ro : r≠2 := by rintro rfl; omega
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod r) (by simpa only [ZMod.ringChar_zmod_n] using ro)
  have zz : z ≠ 0 := by rintro rfl; exact hz ⟨0,by simp⟩
  obtain ⟨u,ur,uj⟩ := Nat.chineseRemainder rj z.val 1
  have ucr : u.Coprime r := by
    rw [Nat.Coprime,ur.gcd_eq]
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    exact zz (by rw [← ZMod.natCast_zmod_val z, (ZMod.natCast_eq_zero_iff _ _).mpr h])
  have ucj : u.Coprime j := by change u.gcd j=1; rw [uj.gcd_eq]; simp
  have um : u.Coprime m := eq ▸ Nat.coprime_mul_iff_right.mpr ⟨ucr,ucj⟩
  have jZ : jacobiSym u m = -1 := by
    rw [eq,jacobiSym.mul_right' _ hr.ne_zero j0,jacobi_nat_congr ur,jacobi_nat_congr uj]
    simp only [Nat.cast_one,jacobiSym.one_left,mul_one]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using hz
  have m4 : m.Coprime 4 := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  obtain ⟨a,am,a4⟩ := Nat.chineseRemainder m4 u 3
  refine ⟨a,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,a4, (jacobi_nat_congr am).trans jZ⟩
  · change a.gcd 4=1; rw [a4.gcd_eq]; decide
  · change a.gcd m=1; rw [am.gcd_eq]; exact um

theorem auxiliary_of_AP
    (AP : ∀ (B : ℕ) {q a : ℕ}, q≠0 → a.Coprime q → ∃ p>B, p.Prime ∧ p≡a [MOD q])
    (N : ℕ) (hN : N%8=1) (ns : ¬IsSquare N) :
    ∃ (p : ℕ) (t : ℤ), p.Prime ∧ 2<p ∧ p%4=3 ∧
      (p:ℤ) ∣ t^2+N ∧ ¬(p:ℤ)∣t := by
  obtain ⟨m,s,hs,hm⟩ := Nat.sq_mul_squarefree N
  have m1 : m≠1 := by rintro rfl; apply ns; exact ⟨s,by simpa [pow_two] using hs.symm⟩
  have m4 : m%4=1 := by
    have n4 : N%4=1 := by omega
    rw [← hs,Nat.mul_mod,Nat.pow_mod s] at n4
    have hrs : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
    rcases hrs with h|h|h|h <;> rw [h] at n4 <;> norm_num at n4 <;> omega
  obtain ⟨a,c,h4,J⟩ := nonresidue_class m hm m1 m4
  obtain ⟨p,hpN,hp,pa⟩ := AP N (Nat.mul_ne_zero (by decide) (by omega : m≠0)) c
  have p3 : p%4=3 := ((pa.of_dvd (dvd_mul_right 4 m)) : p≡a [MOD 4]).trans (show a≡3 [MOD 4] from h4)
  have Jpm : jacobiSym p m= -1 := (jacobi_nat_congr (pa.of_dvd (dvd_mul_left m 4))).trans J
  let : Fact p.Prime := ⟨hp⟩
  have Jneg : jacobiSym (-(m:ℤ)) p=1 := by
    rw [← neg_one_mul, jacobiSym.mul_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four p3,jacobiSym.quadratic_reciprocity_one_mod_four m4 (Nat.odd_iff.mpr (by omega)),Jpm]
    decide
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one Jneg
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
  have hroot : (p:ℤ) ∣ b^2+m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hr ⊢
    linear_combination -hr
  have e : ((s:ℤ)*b)^2+N = (s:ℤ)^2*(b^2+m) := by rw [← hs]; push_cast; ring
  have root : (p:ℤ)∣((s:ℤ)*b)^2+N := e ▸ dvd_mul_of_dvd_right hroot _
  refine ⟨p,(s:ℤ)*b,hp,by omega,p3,root,?_⟩
  intro bad
  have h := dvd_sub root (dvd_pow bad (by decide : 2≠0))
  have div : p ∣ N := by exact_mod_cast (show (p:ℤ) ∣ (N:ℤ) by simpa using h)
  exact hpN.not_ge (Nat.le_of_dvd (by omega) div)

theorem auxiliary (N : ℕ) (hN : N%8=1) (ns : ¬IsSquare N) :
    ∃ (p : ℕ) (t : ℤ), p.Prime ∧ 2<p ∧ p%4=3 ∧
      (p:ℤ) ∣ t^2+N ∧ ¬(p:ℤ)∣t :=
  auxiliary_of_AP Nat.forall_exists_prime_gt_and_modEq N hN ns

open Quaternion

lemma short_int (m x : ℤ) (hm : 0 < m) (ho : ¬2 ∣ m) :
    ∃ y : ℤ, 4*(x-m*y)^2 < m^2 := by
  let y := (x+m/2)/m
  have h := Int.emod_add_mul_ediv (x+m/2) m
  have l := Int.emod_nonneg (x+m/2) hm.ne'
  have u := Int.emod_lt_of_pos (x+m/2) hm
  have h' : -m < 2*(x-m*y) ∧ 2*(x-m*y) < m := by unfold y; omega
  refine ⟨y,?_⟩
  nlinarith [mul_pos (sub_pos.mpr h'.2) (sub_pos.mpr h'.1)]

lemma short (m : ℤ) (hm : 0 < m) (ho : ¬2 ∣ m) (q : ℍ[ℤ]) :
    ∃ t : ℍ[ℤ], normSq (q-m • t) < m^2 := by
  obtain ⟨a,ha⟩ := short_int m q.re hm ho
  obtain ⟨b,hb⟩ := short_int m q.imI hm ho
  obtain ⟨c,hc⟩ := short_int m q.imJ hm ho
  obtain ⟨d,hd⟩ := short_int m q.imK hm ho
  refine ⟨⟨a,b,c,d⟩,?_⟩
  rw [normSq_def']
  change (q.re-m*a)^2 + (q.imI-m*b)^2 + (q.imJ-m*c)^2 + (q.imK-m*d)^2 < m^2
  linarith

lemma norm_sub (m : ℤ) (q t : ℍ[ℤ]) (he : m ∣ normSq q) : m ∣ normSq (q-m • t) := by
  obtain ⟨k,e⟩ := he
  rw [normSq_def'] at e ⊢
  refine ⟨k + m*normSq t - 2*(q.re*t.re+q.imI*t.imI+q.imJ*t.imJ+q.imK*t.imK),?_⟩
  rw [normSq_def']
  change (q.re-m*t.re)^2 + (q.imI-m*t.imI)^2 + (q.imJ-m*t.imJ)^2 +
    (q.imK-m*t.imK)^2 = _
  linear_combination e

lemma parity_int (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide

lemma even_step (q : ℍ[ℤ]) (hn : 2 ∣ normSq q) :
    ∃ f u : ℍ[ℤ], normSq f = 2 ∧ q*f=(2:ℤ) • u := by
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  rw [normSq_def'] at hn
  change 2 ∣ a^2+b^2+c^2+d^2 at hn
  have := parity_int a
  have := parity_int b
  have := parity_int c
  have := parity_int d
  by_cases hab : 2 ∣ a-b
  · let e : ℍ[ℤ] := ⟨1,1,0,0⟩
    let u : ℍ[ℤ] := ⟨(a-b)/2,(a+b)/2,(c+d)/2,(d-c)/2⟩
    refine ⟨e,u,by unfold e; decide +kernel,?_⟩
    apply Quaternion.ext
    all_goals simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul]
    all_goals simp [e,u]; omega
  by_cases hac : 2 ∣ a-c
  · let e : ℍ[ℤ] := ⟨1,0,1,0⟩
    let u : ℍ[ℤ] := ⟨(a-c)/2,(b-d)/2,(a+c)/2,(d+b)/2⟩
    refine ⟨e,u,by unfold e; decide +kernel,?_⟩
    apply Quaternion.ext
    all_goals simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul]
    all_goals simp [e,u]; omega
  · let e : ℍ[ℤ] := ⟨1,0,0,1⟩
    let u : ℍ[ℤ] := ⟨(a-d)/2,(b+c)/2,(c-b)/2,(d+a)/2⟩
    refine ⟨e,u,by unfold e; decide +kernel,?_⟩
    apply Quaternion.ext
    all_goals simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul]
    all_goals simp [e,u]; omega

lemma strip {p m : ℤ} (hc : IsCoprime m p) {w q f u v : ℍ[ℤ]}
    (hk : w*q=p • v) (he : q*f=m • u) : ∃ r : ℍ[ℤ], w*u=p • r := by
  obtain ⟨a,b,hab⟩ := hc
  have hw : m • (w*u) = p • (v*f) := by
    rw [← mul_smul_comm,← he,← mul_assoc,hk,smul_mul_assoc]
  refine ⟨a • (v*f) + b • (w*u),?_⟩
  calc
    w*u = (a*m+b*p) • (w*u) := by rw [hab,one_smul]
    _ = _ := by rw [add_smul,mul_smul,mul_smul,hw,smul_add,smul_comm a p,smul_comm b p]

lemma descend (p : ℕ) (hp : p.Prime) (ho : 2 < p) (w : ℍ[ℤ])
    (m : ℕ) (hm : 0 < m) (lt : m < p) (q v : ℍ[ℤ])
    (hk : w*q = (p:ℤ) • v) (he : normSq q = (m:ℤ)*p) :
    ∃ e r : ℍ[ℤ], normSq e = p ∧ w*e = (p:ℤ) • r := by
  induction m using Nat.strong_induction_on generalizing q v with
  | h m ih =>
    by_cases one : m = 1
    · exact ⟨q,v,by simpa [one] using he,hk⟩
    have pos : 0 < (m:ℤ) := by omega
    by_cases even : 2 ∣ (m:ℤ)
    · obtain ⟨f,u,hn,eq⟩ := even_step q (he.symm ▸ dvd_mul_of_dvd_left even (p:ℤ))
      have cop : IsCoprime (2:ℤ) (p:ℤ) := by
        have h : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => (hp.eq_one_or_self_of_dvd _ h).elim (by decide) (by omega))
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr h
      obtain ⟨s,hs⟩ := strip cop hk eq
      refine ih (m/2) (by omega) (by omega) (by omega) u s hs ?_
      have h := congrArg normSq eq
      rw [map_mul,hn,he,normSq_smul] at h
      have t : (m:ℤ) = 2*(↑(m/2:ℕ):ℤ) := by omega
      rw [t] at h
      linarith
    obtain ⟨t,ht⟩ := short m pos even q
    have dvd := norm_sub m q t (show (m:ℤ) ∣ normSq q by rw [he]; exact dvd_mul_right _ _)
    obtain ⟨j,ej⟩ := dvd
    have nz : q-(m:ℤ) • t ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,normSq_smul] at he
      have d : (m:ℤ) ∣ (p:ℤ) := ⟨normSq t,mul_left_cancel₀ pos.ne' (by linear_combination -he)⟩
      exact (hp.eq_one_or_self_of_dvd m (by exact_mod_cast d)).elim one lt.ne
    have hj : 0 < j := by
      have posq := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr nz).symm
      rw [ej] at posq
      exact (mul_pos_iff_of_pos_left pos).mp posq
    have jlt : j < (m:ℤ) := by
      rw [ej,sq] at ht
      exact lt_of_mul_lt_mul_left ht pos.le
    let u := (↑(p:ℤ) : ℍ[ℤ]) - q * star t
    have eq : q*star (q-(m:ℤ) • t) = (m:ℤ) • u := by
      unfold u
      rw [star_sub,Quaternion.star_smul,mul_sub,self_mul_star,he,
        Quaternion.coe_mul,coe_mul_eq_smul,mul_smul_comm,smul_sub]; rfl
    have cop := Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr (show ¬p ∣ m from fun h => lt.not_ge (Nat.le_of_dvd hm h))).symm
    obtain ⟨s,hs⟩ := strip cop hk eq
    refine ih j.toNat (by omega) (by omega) (by omega) u s hs ?_
    have h := congrArg normSq eq
    rw [map_mul,he,normSq_star,ej,normSq_smul] at h
    rw [Int.toNat_of_nonneg hj.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
    linear_combination -h

lemma lift_norm {p : ℕ} (hp : p.Prime) (ho : 2 < p) (w : ℍ[ℤ])
    (hn : (p:ℤ) ∣ normSq w) (prim : ¬(p:ℤ) ∣ w.re) :
    ∃ e r : ℍ[ℤ], normSq e = p ∧ w*e = (p:ℤ) • r := by
  have hpos : (0:ℤ) < p := by omega
  have odd : ¬2 ∣ (p:ℤ) := by
    have := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  obtain ⟨t,ht⟩ := short p hpos odd (star w)
  obtain ⟨j,ej⟩ := norm_sub p (star w) t (by rw [normSq_star]; exact hn)
  have nz : star w - (p:ℤ) • t ≠ 0 := by
    intro h
    have eq := congrArg (fun z : ℍ[ℤ] => z.re) (sub_eq_zero.mp h)
    exact prim ⟨t.re,by simpa [Quaternion.re_smul,smul_eq_mul] using eq⟩
  have hj : 0 < j := by
    have h := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr nz).symm
    rw [ej] at h
    exact (mul_pos_iff_of_pos_left hpos).mp h
  have lt : j < p := by
    rw [ej,sq] at ht
    exact lt_of_mul_lt_mul_left ht hpos.le
  obtain ⟨k,hk⟩ := hn
  apply descend p hp ho w j.toNat (by omega) (by omega) (star w - (p:ℤ) • t)
    ((↑k : ℍ[ℤ]) - w*t)
  · rw [mul_sub,self_mul_star,hk,Quaternion.coe_mul,coe_mul_eq_smul,mul_smul_comm,smul_sub]; rfl
  · rw [ej,Int.toNat_of_nonneg hj.le,mul_comm]
theorem integral_neighbor (p : ℕ) (hp : p.Prime) (ho : 2<p) (t x y z : ℤ)
    (hn : (p:ℤ)∣t^2+x^2+y^2+z^2) (prim : ¬(p:ℤ)∣t) :
    ∃ a b c d X Y Z : ℤ, a^2+b^2+c^2+d^2=(p:ℤ) ∧
      (p:ℤ)*X=(a^2+b^2-c^2-d^2)*x+2*(b*c+a*d)*y+2*(b*d-a*c)*z ∧
      (p:ℤ)*Y=2*(b*c-a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d+a*b)*z ∧
      (p:ℤ)*Z=2*(b*d+a*c)*x+2*(c*d-a*b)*y+(a^2-b^2-c^2+d^2)*z ∧
      X^2+Y^2+Z^2=x^2+y^2+z^2 := by
  let w : ℍ[ℤ] := ⟨t,x,y,z⟩
  have hw : normSq w = t^2+x^2+y^2+z^2 := normSq_def' _
  obtain ⟨e,r,he,eq⟩ := lift_norm hp ho w (by rw [hw]; exact hn) prim
  let s := star e * r
  have see : star e * (w * e) = (p:ℤ) • s := by rw [eq,mul_smul_comm]
  have E := congrArg (fun z : ℍ[ℤ] => z.re) see
  have X := congrArg (fun z : ℍ[ℤ] => z.imI) see
  have Y := congrArg (fun z : ℍ[ℤ] => z.imJ) see
  have Z := congrArg (fun z : ℍ[ℤ] => z.imK) see
  have size := congrArg normSq see
  rw [map_mul,map_mul,normSq_star,he,normSq_smul] at size
  have hs : normSq s = normSq w := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : (p:ℤ) ≠ 0))
    linear_combination -size
  rw [normSq_def'] at he
  simp only [re_mul,imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul] at E X Y Z
  dsimp [w] at E X Y Z
  have re : s.re = t := by
    apply mul_left_cancel₀ (by omega : (p:ℤ) ≠ 0)
    linear_combination -E + t*he
  refine ⟨e.re,e.imI,e.imJ,e.imK,s.imI,s.imJ,s.imK,he,?_,?_,?_,?_⟩
  · linear_combination -X
  · linear_combination -Y
  · linear_combination -Z
  · rw [normSq_def',hw,re] at hs
    linarith

private theorem table :
    ∀ a b c d : ZMod 4, a^2+b^2+c^2+d^2=3 →
    ∀ x y : ZMod 4, (x=1 ∨ x=3) → (y=0 ∨ y=2) →
    let X := (a^2+b^2-c^2-d^2)*x+2*(b*c+a*d)*y+2*(b*d-a*c)*y
    let Y := 2*(b*c-a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d+a*b)*y
    let Z := 2*(b*d+a*c)*x+2*(c*d-a*b)*y+(a^2-b^2-c^2+d^2)*y
    (X=1 ∨ X=3) ∧ Y=3*(2-y) ∧ Z=3*(2-y) := by
  decide +kernel

/-- One integral p-neighbor reverses the parity type of the two even coordinates. -/
theorem parity_switch (p : ℕ) (hp : p.Prime) (ho : 2<p) (pp : (p:ZMod 4)=3)
    (t x y z : ℤ) (hn : (p:ℤ)∣t^2+x^2+y^2+z^2) (prim : ¬(p:ℤ)∣t)
    (sx : (x:ZMod 4)=1 ∨ (x:ZMod 4)=3) (sy : (y:ZMod 4)=0 ∨ (y:ZMod 4)=2)
    (sz : (z:ZMod 4)=(y:ZMod 4)) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=x^2+y^2+z^2 ∧
      ((X:ZMod 4)=1 ∨ (X:ZMod 4)=3) ∧
      (Y:ZMod 4)=2-(y:ZMod 4) ∧ (Z:ZMod 4)=2-(y:ZMod 4) := by
  obtain ⟨a,b,c,d,X,Y,Z,norm,ex,ey,ez,eq⟩ := integral_neighbor p hp ho t x y z hn prim
  have H := congrArg (fun z : ℤ => (z:ZMod 4)) norm
  have E := congrArg (fun z : ℤ => (z:ZMod 4)) ex
  have F := congrArg (fun z : ℤ => (z:ZMod 4)) ey
  have G := congrArg (fun z : ℤ => (z:ZMod 4)) ez
  push_cast at H E F G
  rw [pp] at H E F G
  rw [sz] at E F G
  obtain ⟨xx,yy,zz⟩ := table a b c d H x y sx sy
  rw [← E] at xx; rw [← F] at yy; rw [← G] at zz
  have odd (v : ZMod 4) (h : 3*v=1 ∨ 3*v=3) : v=1 ∨ v=3 := by revert v; decide
  have cancel (v w : ZMod 4) (h : 3*v=3*w) : v=w := by revert v w; decide
  exact ⟨_,_,_,eq,odd _ xx,cancel _ _ yy,cancel _ _ zz⟩


private theorem T8 : ∀ x y z : Fin 8,
    ((x.val^2+y.val^2+z.val^2)%8=1) →
      (x.val%2=1 ∧ y.val%2=0 ∧ z.val%4=y.val%4) ∨ (y.val%2=1 ∧ x.val%2=0 ∧ z.val%4=x.val%4) ∨ (z.val%2=1 ∧ y.val%2=0 ∧ x.val%4=y.val%4) := by decide +kernel

private theorem ordered (N : ℕ) (hN : N%8=1) (x y z : ℕ) (hn : x^2+y^2+z^2=N) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=N ∧
      ((X:ZMod 4)=1 ∨ (X:ZMod 4)=3) ∧
      ((Y:ZMod 4)=0 ∨ (Y:ZMod 4)=2) ∧ (Z:ZMod 4)=(Y:ZMod 4) := by
  have eq8 : ((x%8)^2+(y%8)^2+(z%8)^2)%8=1 := by
    rw [←hn] at hN; simpa [Nat.add_mod,Nat.pow_mod] using hN
  have cases := T8 ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩ ⟨z%8,Nat.mod_lt _ (by decide)⟩ eq8
  have produce (X Y Z : ℕ) (norm : X^2+Y^2+Z^2=N) (typ : (X%8)%2=1 ∧ (Y%8)%2=0 ∧ (Z%8)%4=(Y%8)%4) :
      ∃ X Y Z : ℤ, X^2+Y^2+Z^2=N ∧
        ((X:ZMod 4)=1 ∨ (X:ZMod 4)=3) ∧
        ((Y:ZMod 4)=0 ∨ (Y:ZMod 4)=2) ∧ (Z:ZMod 4)=(Y:ZMod 4) := by
    obtain ⟨tx,ty,tz⟩ := typ
    refine ⟨X,Y,Z,by exact_mod_cast norm,?_,?_,?_⟩ <;> push_cast
    · have h : X ≡ 1 [MOD 4] ∨ X ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      rcases h with h|h
      · left; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
      · right; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
    · have h : Y ≡ 0 [MOD 4] ∨ Y ≡ 2 [MOD 4] := by unfold Nat.ModEq; omega
      rcases h with h|h
      · left; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
      · right; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
    · apply (ZMod.natCast_eq_natCast_iff ..).mpr
      unfold Nat.ModEq; omega
  rcases cases with H|H|H
  · exact produce _ _ _ hn H
  · exact produce _ _ _ (by linarith only [hn]) H
  · exact produce _ _ _ (by linarith only [hn]) H

theorem two_kinds (n : ℕ) (hn : n%8 = 1) (ns : ¬IsSquare n) :
    (∃ x y z : ℤ, x^2+y^2+z^2=n ∧ x%2=1 ∧ y%4=0 ∧ z%4=0) ∧
    (∃ x y z : ℤ, x^2+y^2+z^2=n ∧ x%2=1 ∧ y%4=2 ∧ z%4=2) := by
  obtain ⟨p,t,hp,ho,p3,hd,ne⟩ := auxiliary n hn ns
  obtain ⟨x,y,z,h⟩ := ThreeSquares.one n hn
  have hx : x.natAbs^2+y.natAbs^2+z.natAbs^2 = n := by
    zify
    simpa using h
  obtain ⟨X,Y,Z,E,xx,yy,zz⟩ := ordered n hn _ _ _ hx
  have pp : (p:ZMod 4)=3 := (ZMod.natCast_eq_natCast_iff ..).mpr (show p≡3 [MOD 4] from p3)
  have D : (p:ℤ)∣t^2+X^2+Y^2+Z^2 := by rw [show t^2+X^2+Y^2+Z^2=t^2+(X^2+Y^2+Z^2) by ring,E]; exact hd
  obtain ⟨U,V,W,G,uu,vv,ww⟩ := parity_switch p hp ho pp t X Y Z D ne xx yy zz
  rw [E] at G
  have odd : ∀ a : ℤ, ((a:ZMod 4)=1 ∨ (a:ZMod 4)=3) → a%2=1 := by
    rintro a (e|e)
    · have := (ZMod.intCast_eq_intCast_iff' a 1 4).mp (by push_cast; exact e); omega
    · have := (ZMod.intCast_eq_intCast_iff' a 3 4).mp (by push_cast; exact e); omega
  have h₁ := (ZMod.intCast_eq_intCast_iff' Z Y 4).mp zz
  have h₂ := (ZMod.intCast_eq_intCast_iff' W V 4).mp (ww.trans vv.symm)
  have h₃ := (ZMod.intCast_eq_intCast_iff' V (2-Y) 4).mp (by push_cast; exact vv)
  rcases yy with e|e
  · have := (ZMod.intCast_eq_intCast_iff' Y 0 4).mp (by push_cast; exact e)
    exact ⟨⟨X,Y,Z,E,odd X xx,by omega,by omega⟩,⟨U,V,W,G,odd U uu,by omega,by omega⟩⟩
  · have := (ZMod.intCast_eq_intCast_iff' Y 2 4).mp (by push_cast; exact e)
    exact ⟨⟨U,V,W,G,odd U uu,by omega,by omega⟩,⟨X,Y,Z,E,odd X xx,by omega,by omega⟩⟩

/-- Removing common factors of five in the binary summand,
without changing the residues modulo four. -/
lemma primitive_pair (m : ℕ) (y z : ℤ) (hm : m>0) (hn : y^2+z^2=m)
    (hy : y%4=0) (hz : z%4=0) :
    ∃ u v : ℤ, u^2+v^2=m ∧ u%4=0 ∧ v%4=0 ∧ ¬(5∣u ∧ 5∣v) := by
  induction m using Nat.strong_induction_on generalizing y z with
  | h m ih =>
    by_cases hp : 5∣y ∧ 5∣z
    · obtain ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩ := hp
      have he : 25*(s^2+t^2)=(m:ℤ) := by linarith
      obtain ⟨u,v,h,hu,hv,uv⟩ := ih (s^2+t^2).toNat (by omega) s t
        (by omega) (by omega) (by omega) (by omega)
      have h' : 25*(u^2+v^2)=(m:ℤ) := by omega
      by_cases d : 5∣3*u+4*v ∧ 5∣3*v-4*u
      · refine ⟨3*u-4*v,3*v+4*u,?_,by omega,by omega,?_⟩
        · linarith
        · rintro ⟨a,b⟩
          exact uv ⟨by omega,by omega⟩
      · exact ⟨3*u+4*v,3*v-4*u,by linarith,by omega,by omega,d⟩
    · exact ⟨y,z,hn,hy,hz,hp⟩

lemma matching {n x y z : ℤ} (h : x^2+y^2+z^2=n) (hy : y%4=0)
    (eq : y%8=z%8) : ∃ w u v : ℤ, n=w^2+32*u^2+32*v^2 := by
  have a : y+z=8*((y+z)/8) := by omega
  have b : y-z=8*((y-z)/8) := by omega
  refine ⟨x,(y+z)/8,(y-z)/8,?_⟩
  nlinarith only [h,congrArg (fun t : ℤ => t^2) a,congrArg (fun t : ℤ => t^2) b]

/-- The denominator-five rotation flips exactly one of the two bits. -/
lemma at_five {n x y z : ℤ} (h : x^2+y^2+z^2=n) (hx : x%2=1)
    (hy : y%4=0) (hz : z%4=0) (d : 5∣3*x+4*y) :
    ∃ w u v : ℤ, n=w^2+32*u^2+32*v^2 := by
  by_cases eq : y%8=z%8
  · exact matching h hy eq
  obtain ⟨u,e⟩ := d
  obtain ⟨v,f⟩ : 5∣3*y-4*x := by omega
  apply matching (x:=u) (y:=v) (z:=z) _ (by omega) (by omega)
  nlinarith only [h,congrArg (fun t : ℤ => t^2) e,congrArg (fun t : ℤ => t^2) f]

lemma signs_five {n x y z : ℤ} (h : x^2+y^2+z^2=n) (hx : x%2=1)
    (hy : y%4=0) (hz : z%4=0)
    (d : 3*(x : ZMod 5)+4*y=0 ∨ 3*(x : ZMod 5)-4*y=0) :
    ∃ w u v : ℤ, n=w^2+32*u^2+32*v^2 := by
  rcases d with d|d
  · apply at_five h hx hy hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast; exact d
  · apply at_five (y:=-y) (by rw [neg_sq]; exact h) hx (by omega) hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast; rw [mul_neg,← sub_eq_add_neg]; exact d

lemma using_five {n x y z : ℤ} (h : x^2+y^2+z^2=n) (hx : x%2=1)
    (hy : y%4=0) (hz : z%4=0)
    (ok : ((n%5=1 ∨ n%5=4) ∧ ¬(5∣y ∧ 5∣z)) ∨ (n%5=0 ∧ ¬5∣x)) :
    ∃ w u v : ℤ, n=w^2+32*u^2+32*v^2 := by
  have tab : ∀ a b c : ZMod 5,
      (((a^2+b^2+c^2=1 ∨ a^2+b^2+c^2=4) ∧ ¬(b=0 ∧ c=0)) ∨
        (a^2+b^2+c^2=0 ∧ a≠0)) →
      (3*a+4*b=0 ∨ 3*a-4*b=0) ∨ (3*a+4*c=0 ∨ 3*a-4*c=0) := by decide +kernel
  have conv (t : ℤ) (dv : 5∣n-t) :
      (x:ZMod 5)^2 + (y:ZMod 5)^2 + (z:ZMod 5)^2 = (t:ZMod 5) := by
    rw [← h] at dv
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr dv
    push_cast at eq
    exact sub_eq_zero.mp eq
  have H := tab x y z
  refine Or.elim (H ?_) ?_ ?_
  · simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,ne_eq]
    norm_num
    rcases ok with ⟨h1|h4,ne⟩ | ⟨h0,ne⟩
    · exact Or.inl ⟨Or.inl (by simpa using conv 1 (by omega)),fun a b => ne ⟨a,b⟩⟩
    · exact Or.inl ⟨Or.inr (by simpa using conv 4 (by omega)),fun a b => ne ⟨a,b⟩⟩
    · exact Or.inr ⟨by simpa using conv 0 (by omega),ne⟩
  · exact signs_five h hx hy hz
  · exact signs_five (y:=z) (z:=y) (by linarith) hx hz hy

theorem unit_square_five {n : ℕ} (hm : n%5=1 ∨ n%5=4)
    (a : ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ x%2=1 ∧ y%4=0 ∧ z%4=0) :
    ∃ w u v : ℤ, (n:ℤ)=w^2+32*u^2+32*v^2 := by
  obtain ⟨x,y,z,h,hx,hy,hz⟩ := a
  by_cases e : y^2+z^2=0
  · exact ⟨x,0,0,by linarith⟩
  have pos : 0 < y^2+z^2 := lt_of_le_of_ne (add_nonneg (sq_nonneg y) (sq_nonneg z)) (Ne.symm e)
  obtain ⟨u,v,k,hu,hv,prim⟩ := primitive_pair (y^2+z^2).toNat y z
    (by omega) (by omega) hy hz
  have hh : x^2+u^2+v^2=(n:ℤ) := by omega
  exact using_five hh hx hu hv (.inl ⟨by omega,prim⟩)

/-- Both choices of the sign of a three-divisible coordinate are available. -/
lemma reflect_type {n x y z : ℤ} (h : x^2+y^2+z^2=n) (hx : x%2=1)
    (hy : y%4=2) (hz : z%4=2) (d : 3∣x+y+z) :
    let k := (x+y+z)/3
    (x-2*k)^2+(y-2*k)^2+(z-2*k)^2=n ∧ (x-2*k)%2=1 ∧
      (y-2*k)%4=0 ∧ (z-2*k)%4=0 := by
  dsimp only
  have e : x+y+z=3*((x+y+z)/3) := by omega
  refine ⟨?_,by omega,by omega,by omega⟩
  linear_combination h - 4*((x+y+z)/3)*e

lemma free_even {n x y z : ℤ} (h : x^2+y^2+z^2=n) (hx : x%2=1)
    (hy : y%4=2) (hz : z%4=2) (d : 3∣x+y) (dz : 3∣z) :
    ∃ w u v : ℤ, n=w^2+32*u^2+32*v^2 := by
  by_cases eq : y%8=z%8
  · obtain ⟨f,_,a,_⟩ := reflect_type h hx hy hz (by omega)
    exact matching f a (by clear * - hy hz eq; omega)
  · obtain ⟨f,_,a,_⟩ := reflect_type (n:=n) (x:=x) (y:=y) (z:=-z) (by simpa only [neg_sq] using h)
      hx hy (by omega) (by omega)
    exact matching f a (by clear * - hy hz eq; omega)

set_option maxHeartbeats 800000 in
lemma free_odd {n : ℕ} {x y z : ℤ} (h : x^2+y^2+z^2=n) (hx : x%2=1)
    (hy : y%4=2) (hz : z%4=2) (dx : 3∣x) (d : 3∣y+z)
    (hs : Squarefree n) (hn : n%5=0) :
    ∃ w u v : ℤ, (n:ℤ)=w^2+32*u^2+32*v^2 := by
  obtain ⟨f,a,b,c⟩ := reflect_type h hx hy hz (by omega)
  obtain ⟨g,u,v,w⟩ := reflect_type (n:=n) (x:=-x) (y:=y) (z:=z) (by simpa only [neg_sq] using h)
    (by omega) hy hz (by omega)
  by_cases p : 5 ∣ x-2*((x+y+z)/3)
  · by_cases q : 5 ∣ -x-2*((-x+y+z)/3)
    · have dv : 5∣x := by clear * - dx d p q; omega
      have ds : 5∣y+z := by clear * - dx d p q; omega
      have dy : 5∣y := by
        have tab : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → a=0 → b+c=0 → b=0 := by
          decide +kernel
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        apply tab x y z
        · have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+y^2+z^2) 5).mpr (by omega)
          push_cast at eq
          exact eq
        · exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mpr dv
        · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (y+z) 5).mpr ds
      have dz : 5∣z := by omega
      obtain ⟨i,rfl⟩ := dv
      obtain ⟨j,rfl⟩ := dy
      obtain ⟨k,rfl⟩ := dz
      have dv' : (5:ℤ)*5∣(n:ℤ) := ⟨i^2+j^2+k^2,by linarith⟩
      exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by exact_mod_cast dv'))
    · exact using_five g u v w (.inr ⟨by omega,q⟩)
  · exact using_five f a b c (.inr ⟨by omega,p⟩)

theorem ramified_five {n : ℕ} (hs : Squarefree n) (hn : n%5=0) (hm : n%3=2)
    (b : ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ x%2=1 ∧ y%4=2 ∧ z%4=2) :
    ∃ w u v : ℤ, (n:ℤ)=w^2+32*u^2+32*v^2 := by
  obtain ⟨x,y,z,h,hx,hy,hz⟩ := b
  have tab : ∀ a b c : ZMod 3, a^2+b^2+c^2=2 →
      (c=0 ∧ (a+b=0 ∨ a-b=0)) ∨ (b=0 ∧ (a+c=0 ∨ a-c=0)) ∨
      (a=0 ∧ (b+c=0 ∨ b-c=0)) := by decide +kernel
  have v : (x:ZMod 3)^2+(y:ZMod 3)^2+(z:ZMod 3)^2=2 := by
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+y^2+z^2-2) 3).mpr (by omega)
    push_cast at eq
    exact sub_eq_zero.mp eq
  have H := tab x y z v
  simp only [← Int.cast_add, ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at H
  norm_num at H
  have gy : x^2+(-y)^2+z^2=n := by simpa only [neg_sq] using h
  have gz : x^2+(-z)^2+y^2=n := by rw [neg_sq]; linarith
  rcases H with ⟨dz,d|d⟩|⟨dy,d|d⟩|⟨dx,d|d⟩
  · exact free_even h hx hy hz d dz
  · exact free_even gy hx (by omega) hz (by omega) dz
  · exact free_even (y:=z) (z:=y) (by linarith) hx hz hy d dy
  · exact free_even gz hx (by omega) hy (by omega) dy
  · exact free_odd h hx hy hz dx d hs hn
  · exact free_odd gy hx (by omega) hz dx (by omega) hs hn

/-- The remaining multiple-of-five case asks only for avoidance of a plane
in the ordinary three-square problem. -/
def H1 : Prop := ∀ b : ℕ, Squarefree (128*b+97) → (128*b+97)%5=0 →
    (128*b+97)%3≠2 → ∃ x y z : ℤ,
    x^2+y^2+z^2=((128*b+97:ℕ):ℤ) ∧ x%2=1 ∧ y%4=0 ∧ z%4=0 ∧ ¬5∣x

/-- In the two nonresidue classes a one-variable sieve remains. -/
def H2 : Prop := ∀ b : ℕ, b≠0 → b≠40 → Squarefree (128*b+97) →
    ((128*b+97)%5=2 ∨ (128*b+97)%5=3) →
    ∃ j : ℤ, let m := 4*(b:ℤ)+3-j-8*j^2
             0 ≤ m ∧ ∀ p ∈ m.toNat.primeFactors, p%4=3 → Even (padicValNat p m.toNat)

lemma sieve_iff (b : ℕ) :
    (∃ w u v : ℤ, ((128*b+97:ℕ):ℤ)=w^2+32*u^2+32*v^2) ↔
    ∃ j : ℤ, let m := 4*(b:ℤ)+3-j-8*j^2
             0 ≤ m ∧ ∀ p ∈ m.toNat.primeFactors, p%4=3 → Even (padicValNat p m.toNat) := by
  constructor
  · rintro ⟨w,u,v,h⟩
    push_cast at h
    have t : ∀ a : ZMod 32, a^2=1 → a=1 ∨ a=17 ∨ a=15 ∨ a=31 := by decide +kernel
    have e : (w:ZMod 32)^2=1 := by
      have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd (w^2-1) 32).mpr (by omega)
      push_cast at eq
      exact sub_eq_zero.mp eq
    have d : 16∣w-1 ∨ 16∣-w-1 := by
      rcases t w e with k|k|k|k
      · have := (ZMod.intCast_eq_intCast_iff' w 1 32).mp (by push_cast; exact k)
        omega
      · have := (ZMod.intCast_eq_intCast_iff' w 17 32).mp (by push_cast; exact k)
        omega
      · have := (ZMod.intCast_eq_intCast_iff' w 15 32).mp (by push_cast; exact k)
        omega
      · have := (ZMod.intCast_eq_intCast_iff' w 31 32).mp (by push_cast; exact k)
        omega
    obtain ⟨j,hj⟩ : ∃ j : ℤ, w^2=(16*j+1)^2 := by
      rcases d with ⟨j,a⟩|⟨j,a⟩
      · exact ⟨j,by rw [show w=16*j+1 by omega]⟩
      · exact ⟨j,by rw [show w=-(16*j+1) by omega,neg_sq]⟩
    have E : 4*(b:ℤ)+3-j-8*j^2=u^2+v^2 := by linarith
    refine ⟨j,?_⟩
    dsimp only
    rw [E]
    have pos := add_nonneg (sq_nonneg u) (sq_nonneg v)
    refine ⟨pos,Nat.eq_sq_add_sq_iff.mp ⟨u.natAbs,v.natAbs,?_⟩⟩
    zify
    simp [Int.toNat_of_nonneg pos]
  · rintro ⟨j,hj⟩
    dsimp only at hj
    obtain ⟨u,v,e⟩ := Nat.eq_sq_add_sq_iff.mpr hj.2
    zify at e
    rw [Int.toNat_of_nonneg hj.1] at e
    refine ⟨16*j+1,u,v,?_⟩
    push_cast
    linarith

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 b hb he hs
  by_cases sq : IsSquare (128*b+97)
  · obtain ⟨t,e⟩ := sq
    exact ⟨t,0,0,by rw [e]; push_cast; ring⟩
  obtain ⟨A,B⟩ := two_kinds (128*b+97) (by omega) sq
  by_cases q : (128*b+97)%5=1 ∨ (128*b+97)%5=4
  · exact unit_square_five q A
  by_cases z : (128*b+97)%5=0
  · by_cases r : (128*b+97)%3=2
    · exact ramified_five hs z r B
    obtain ⟨x,y,v,h,hx,hy,hv,d⟩ := h1 b hs z r
    exact using_five h hx hy hv (.inr ⟨by omega,d⟩)
  exact (sieve_iff b).mpr (h2 b hb he hs (by omega))

end OMA.R_mo_302465_R1_H2_R1_H1_R3_H2_R1
