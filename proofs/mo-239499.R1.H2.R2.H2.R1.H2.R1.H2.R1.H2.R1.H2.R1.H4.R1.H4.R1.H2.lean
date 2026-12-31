import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1

private def branch (m : ℕ) (plus : Bool) : ℕ :=
  if plus then 2 ^ m + 2 ^ ((m + 1) / 2) + 1 else 2 ^ m - 2 ^ ((m + 1) / 2) + 1

private def Covers (group : List (ℕ × Bool)) : Prop := ∀ (m p q n : ℕ) (plus : Bool),
  (m, plus) ∈ group → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 → p * q ∣ branch m plus → p * q ≠ 4 + n ^ 2

def H1 : Prop := Covers [(601, false), (613, false)]
def H2 : Prop := Covers [(597, false), (597, true), (601, true)]
def H3 : Prop := Covers [(607, true), (619, false), (631, false)]
def H4 : Prop := Covers [(607, false), (613, true), (619, true), (631, true)]

private def badPrimes : List ℕ := [5, 11, 17, 29, 47, 89, 197, 593, 599, 617]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_591 : ∀ k : Fin 41,
    let m := k.val + 591
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [597, 601, 607, 613, 619, 631] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 590 < m)
    (hhi : m ≤ 631) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [597, 601, 607, 613, 619, 631] := by
  have hmEq : m - 591 + 591 = m := by omega
  have hmem := valid_block_591 ⟨m - 591, by omega⟩
  change (m - 591 + 591) % 2 = 1 → ¬ 9 ∣ m - 591 + 591 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 591 + 591) →
    m - 591 + 591 ∈ [597, 601, 607, 613, 619, 631] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact h2 597 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h2 597 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h1 601 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h2 601 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 607 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 607 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h1 613 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 613 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h3 619 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 619 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h3 631 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 631 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1

section

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace ECPP

/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1

def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'

open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end ECPP

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_757 : Nat.Prime 757 := by
  norm_num

private theorem prime_1907 : Nat.Prime 1907 := by
  norm_num

private theorem prime_2287 : Nat.Prime 2287 := by
  norm_num

private theorem prime_3533 : Nat.Prime 3533 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_7213 : Nat.Prime 7213 := by
  norm_num

private theorem prime_13627 : Nat.Prime 13627 := by
  apply pocklington_prime 14 13627 2 18 [(757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_757
  · decide +kernel
  · decide +kernel

private theorem prime_13723 : Nat.Prime 13723 := by
  apply pocklington_prime 14 13723 2 6 [(2287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2287
  · decide +kernel
  · decide +kernel

private theorem prime_66973 : Nat.Prime 66973 := by
  apply pocklington_prime 17 66973 2 12 [(5581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5581
  · decide +kernel
  · decide +kernel

private theorem prime_86287 : Nat.Prime 86287 := by
  apply pocklington_prime 17 86287 2 6 [(197, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_155453 : Nat.Prime 155453 := by
  apply pocklington_prime 18 155453 2 44 [(3533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3533
  · decide +kernel
  · decide +kernel

private theorem prime_267893 : Nat.Prime 267893 := by
  apply pocklington_prime 19 267893 2 4 [(66973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_66973
  · decide +kernel
  · decide +kernel

private theorem prime_1701653 : Nat.Prime 1701653 := by
  apply pocklington_prime 21 1701653 2 124 [(13723, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13723
  · decide +kernel
  · decide +kernel

private theorem prime_1776421 : Nat.Prime 1776421 := by
  apply pocklington_prime 21 1776421 2 180 [(139, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_13394651 : Nat.Prime 13394651 := by
  apply pocklington_prime 24 13394651 2 50 [(267893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_267893
  · decide +kernel
  · decide +kernel

private theorem prime_21064723 : Nat.Prime 21064723 := by
  apply pocklington_prime 25 21064723 2 42 [(1907, 1), (263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1907
    · exact prime_263
  · decide +kernel
  · decide +kernel

private theorem prime_26789303 : Nat.Prime 26789303 := by
  apply pocklington_prime 25 26789303 2 2 [(13394651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13394651
  · decide +kernel
  · decide +kernel

private theorem prime_31975579 : Nat.Prime 31975579 := by
  apply pocklington_prime 25 31975579 2 18 [(1776421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1776421
  · decide +kernel
  · decide +kernel

private theorem prime_321471637 : Nat.Prime 321471637 := by
  apply pocklington_prime 29 321471637 2 12 [(26789303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26789303
  · decide +kernel
  · decide +kernel

private theorem prime_17062425631 : Nat.Prime 17062425631 := by
  apply pocklington_prime 34 17062425631 2 810 [(21064723, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21064723
  · decide +kernel
  · decide +kernel

private theorem prime_80481438067 : Nat.Prime 80481438067 := by
  apply pocklington_prime 37 80481438067 2 6 [(155453, 1), (86287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_155453
    · exact prime_86287
  · decide +kernel
  · decide +kernel

private theorem prime_24203632222821298133 : Nat.Prime 24203632222821298133 := by
  apply pocklington_prime 65 24203632222821298133 2 5525068 [(321471637, 1), (13627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_321471637
    · exact prime_13627
  · decide +kernel
  · decide +kernel

private theorem prime_997088960470190546479366721 : Nat.Prime 997088960470190546479366721 := by
  apply pocklington_prime 90 997088960470190546479366721 2 41195840 [(24203632222821298133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24203632222821298133
  · decide +kernel
  · decide +kernel

private theorem prime_2673695194184892295909420759 : Nat.Prime 2673695194184892295909420759 := by
  apply pocklington_prime 92 2673695194184892295909420759 2 4900638942 [(17062425631, 1), (31975579, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17062425631
    · exact prime_31975579
  · decide +kernel
  · decide +kernel

private theorem prime_2783424098364629950297622161 : Nat.Prime 2783424098364629950297622161 := by
  apply pocklington_prime 92 2783424098364629950297622161 2 20324162160 [(80481438067, 1), (1701653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_80481438067
    · exact prime_1701653
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10901033623501432835926148323491405449 : Nat.Prime 10901033623501432835926148323491405449 :=
  ECPP.compact_sound 10901033623501432835926148323491405449 2449436236569921506549394521701663476 8841234075169986696426446053067191719 85671174830062048754281217889582471 997088960470190546479366721 prime_997088960470190546479366721 (by decide +kernel)

private theorem prime_846724678283231725568735674114139600222231 : Nat.Prime 846724678283231725568735674114139600222231 := by
  apply pocklington_prime 140 846724678283231725568735674114139600222231 2 316687062954970 [(2673695194184892295909420759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2673695194184892295909420759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1049134299209783739393125345696125438684291 : Nat.Prime 1049134299209783739393125345696125438684291 :=
  ECPP.compact_sound 1049134299209783739393125345696125438684291 0 1038307936423802669081578121719770383245389 786692763218961145912697758948847902968397 2783424098364629950297622161 prime_2783424098364629950297622161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2482946578645904486924520421264369845498408053 : Nat.Prime 2482946578645904486924520421264369845498408053 :=
  ECPP.compact_sound 2482946578645904486924520421264369845498408053 2352859840512 152938705136685493211252864518325716688512344 277927484276880902783873530446664510499656585 10901033623501432835926148323491405449 prime_10901033623501432835926148323491405449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_984026490369472990831004323496163062339612668014301 : Nat.Prime 984026490369472990831004323496163062339612668014301 :=
  ECPP.compact_sound 984026490369472990831004323496163062339612668014301 337980322523548182022768971012398696139034531285844 907652408142651324307935725532117373985768741615770 616777146018986303790041490953567898133777510598790 2482946578645904486924520421264369845498408053 prime_2482946578645904486924520421264369845498408053 (by decide +kernel)

private theorem prime_43784043261296502469175067805349893083225468627290743 : Nat.Prime 43784043261296502469175067805349893083225468627290743 := by
  apply pocklington_prime 175 43784043261296502469175067805349893083225468627290743 2 51709893882 [(846724678283231725568735674114139600222231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_846724678283231725568735674114139600222231
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_220688964065880117877271107861759879687268017459499119 : Nat.Prime 220688964065880117877271107861759879687268017459499119 :=
  ECPP.compact_sound 220688964065880117877271107861759879687268017459499119 0 176891228809233768810823927461557075364623731173588124 50060504984110476880189038643994592510247544133190287 1049134299209783739393125345696125438684291 prime_1049134299209783739393125345696125438684291 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_456588291531435467745586007360527496670478646337025681 : Nat.Prime 456588291531435467745586007360527496670478646337025681 :=
  ECPP.compact_sound 456588291531435467745586007360527496670478646337025681 1 127823055978707717280513571038403190882725733102487340 304732897447034135958415887537641787397672974091660414 984026490369472990831004323496163062339612668014301 prime_984026490369472990831004323496163062339612668014301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_312306391407501859937980829034905089843452250528164556813 : Nat.Prime 312306391407501859937980829034905089843452250528164556813 :=
  ECPP.compact_sound 312306391407501859937980829034905089843452250528164556813 0 75230939210767473395892654486016386002116752442251339507 236017438342122516172479745649340303880031845978546792650 456588291531435467745586007360527496670478646337025681 prime_456588291531435467745586007360527496670478646337025681 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1088658659736986621488578375106513073243667700413117549859 : Nat.Prime 1088658659736986621488578375106513073243667700413117549859 :=
  ECPP.compact_sound 1088658659736986621488578375106513073243667700413117549859 0 148685162616444243673196990159983577029511205443530213324 93012490109017299173014329479165876424154111078798384610 220688964065880117877271107861759879687268017459499119 prime_220688964065880117877271107861759879687268017459499119 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4278007514931497366755688350172403406828699178557725334333 : Nat.Prime 4278007514931497366755688350172403406828699178557725334333 :=
  ECPP.compact_sound 4278007514931497366755688350172403406828699178557725334333 0 1568681915445256200726503100734992406898660610937937145387 732585894389314732834849800442539551775030012496466454097 43784043261296502469175067805349893083225468627290743 prime_43784043261296502469175067805349893083225468627290743 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9625516908595869075200298787888325236866659874396492917910241 : Nat.Prime 9625516908595869075200298787888325236866659874396492917910241 :=
  ECPP.compact_sound 9625516908595869075200298787888325236866659874396492917910241 7718135437277506508786524436159070607481850137165148323473562 2859291769084248447445711754410307413701011814790202352346065 7711175003510298126399999462109646550565017832024965907267334 4278007514931497366755688350172403406828699178557725334333 prime_4278007514931497366755688350172403406828699178557725334333 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_322224456084932511188053893199164772207086649337676601206164779 : Nat.Prime 322224456084932511188053893199164772207086649337676601206164779 :=
  ECPP.compact_sound 322224456084932511188053893199164772207086649337676601206164779 0 89232688662594997433778902911030790635805252246792813054122506 227292060931720034323315184201732279416228122965384951156032099 1088658659736986621488578375106513073243667700413117549859 prime_1088658659736986621488578375106513073243667700413117549859 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_107634331342157106525618329492849713020909205173002853712912340572733 : Nat.Prime 107634331342157106525618329492849713020909205173002853712912340572733 :=
  ECPP.compact_sound 107634331342157106525618329492849713020909205173002853712912340572733 107634331342157106525618329492849713020909205173002853712912340572732 70846925276878643957036150277562507912071274853982472292906698223876 81568388294298429620254458693643156071327057863106927042370718243163 312306391407501859937980829034905089843452250528164556813 prime_312306391407501859937980829034905089843452250528164556813 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2569918056012015222977079810084151579002051545261989421857329663052348427 : Nat.Prime 2569918056012015222977079810084151579002051545261989421857329663052348427 :=
  ECPP.compact_sound 2569918056012015222977079810084151579002051545261989421857329663052348427 1856346177087578533245031540116633413353287289054349381791477028218802061 956869884539713306415552434726715150568385850474019036626762559258605592 549737229967826969638662095657440194542030750230991587532870025424467865 9625516908595869075200298787888325236866659874396492917910241 prime_9625516908595869075200298787888325236866659874396492917910241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19063409619928021172710438120808151195513393897180776864163991347191637257161 : Nat.Prime 19063409619928021172710438120808151195513393897180776864163991347191637257161 :=
  ECPP.compact_sound 19063409619928021172710438120808151195513393897180776864163991347191637257161 10989603838653065245654512986578000680680922886573167721572013319774926247400 16846999795342310176156951845571768403800012259772905541638663670575312520331 6884875105911514576994091929521814159679162217449155758427139612917907695692 107634331342157106525618329492849713020909205173002853712912340572733 prime_107634331342157106525618329492849713020909205173002853712912340572733 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23520366482233853853643321383299238336864325951130953393809683397518044471541 : Nat.Prime 23520366482233853853643321383299238336864325951130953393809683397518044471541 :=
  ECPP.compact_sound 23520366482233853853643321383299238336864325951130953393809683397518044471541 23520366482233853853643321383299238336864325951130953393807335119562485047541 22242730256069386036370931407359396059283350278300076118778905911449911191371 865772277527885402430148387715554088190458562327628852917017047339947022584 322224456084932511188053893199164772207086649337676601206164779 prime_322224456084932511188053893199164772207086649337676601206164779 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_343386967064837913805555914748857092931091818185141942345345111551068975845534524111 : Nat.Prime 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 :=
  ECPP.compact_sound 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 0 53648891355330193182544104261419702873964587722108437960537469076156768463868190482 269769022642988636902408267107753835756361709009365295458738232202070392466332188482 19063409619928021172710438120808151195513393897180776864163991347191637257161 prime_19063409619928021172710438120808151195513393897180776864163991347191637257161 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 : Nat.Prime 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 :=
  ECPP.compact_sound 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 2887086309150280441409245582789487805996344363042246703044134456636528969088841796188 3159522756330138184760253251942215580765326415108599138730283516151556150083320669848 2833776058959274326888513956731873572224069347692385950611035462155436865396301037296 2569918056012015222977079810084151579002051545261989421857329663052348427 prime_2569918056012015222977079810084151579002051545261989421857329663052348427 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 : Nat.Prime 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 :=
  ECPP.compact_sound 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 232579491403001046388153786983333822740696783696737646389007601232315304990929150816700 296632484845344342997142288448869453226667356241014492580050198849859658834469350961785 114713359124710359374368724530557685393464943209645864350577256315315104785433790359416 23520366482233853853643321383299238336864325951130953393809683397518044471541 prime_23520366482233853853643321383299238336864325951130953393809683397518044471541 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 : Nat.Prime 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 :=
  ECPP.compact_sound 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 3571063752373727959434120513220011301363863161567383982128636656862221714627065489892396353 986984700608416291267872164681430528104912505362473102307480611677099581853248209091701256 3038417159265115641433396876517653796187390834202207417385225076848010745026534248869527715 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 prime_343386967064837913805555914748857092931091818185141942345345111551068975845534524111 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 : Nat.Prime 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 :=
  ECPP.compact_sound 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828086423558755 14355194261175399242413636810263380064496130571945298143560214712080326978779359305419196614271598 23192374495213133752620999597253164842836686384429612278124917054765347227426956121973251434680373 3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 prime_3808951739397631055429331053710711391502571153969981038636177531005091973579027709801 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 : Nat.Prime 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 :=
  ECPP.compact_sound 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285360150404209 759931989833169980760110867568879572901123970962246490644356359097937124836041479099036108648143476045222682169357 4006789522171892265975046940888375625416829853976099663328144880454455585345960960863324881001331451449310019661783 23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 prime_23363033782527191878228669097121591670514149234753790985579360909806874919955854173828089814653539 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 : Nat.Prime 148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 :=
  ECPP.compact_sound 148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 125887076817369123625371063629574948370897116733485015293339699473325476608658238391419035291598956227480047228074499631444 4830319310418228977462079525520099743889038573083822939855534702492669504320665503210625964739657588006640154623900199122 26290306856132814894329815093585712212793836863041453753127412055603765267461837369287040303238462185845304361059454290523 5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 prime_5019926654112000310839810309885123770882901826277817222342288336176110160239579069348313639953458064285363541498993 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 : Nat.Prime 31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 :=
  ECPP.compact_sound 31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 23699490658784113616082464183290483742170035684698610561909715522896344444007519195569121882774951826577432321781755303755334997 1916224412313463024369169384722012016654271297463201464450770663466055653964192648473618211817828387306844891071285078175925052 16271854370664592279573571865140259400854858765582919172107502882907838431283942259565306868614429778457932803822451337900588776 148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 prime_148515503927674426924256090941151504475582201813383520419537713504125407843619860523590504196375168738867745042373710128863 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 : Nat.Prime 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 :=
  ECPP.compact_sound 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512424250244 91389060119973471647139864851260235989606065390267446293369213759527973120918412183622122588795532976275929291401013917891982102644568 151122182635929028031786615037239043145343040160355917151516245826853707293145755778473484927030175303145956640533834062384780406799256 31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 prime_31919397650647570857841891833345104796405553560337826359128304002600259571882351353642498684585887983218049363214645310921776407 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 : Nat.Prime 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 :=
  ECPP.compact_sound 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112040819621084920427483 458776506967392550819610180950050488944955396250667380068805042993834661109777166421303283400844860118027286829529933844929119477681180 77969019247441531433445611481907336416945145661412323557973731164174660661111077813861897319377913716985601585976325778346249667728947 171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 prime_171052732392464664879805482778145748713038535352280136324627231806331453151378213764632056178155556746157875033472515586047512475918119 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 : Nat.Prime 18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 :=
  ECPP.compact_sound 18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 14879980888002797553310923904941851170476445782607821215410124437126057820617458619492985578366645101113505892924986615920298658915845646854767 6832945113695124371649348384318472612952712938228663895792050040675513591861299819177565138376128415328636442153758963138091194062655322846828 10911018610700972853695033191553835039946931536698446770357844842419936226589715483760366489460425331430543198084547220878129921078222010913145 684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 prime_684210929569858659519221931112582994852154141409120545298508927225307351047646592024455813704461946640871265112112043167899040479851483 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 : Nat.Prime 20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 :=
  ECPP.compact_sound 20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 0 8772597075507972246041355892138215270305654270665029044056324578781253284864327957128647501128120282581699033325912240195404098473347702760949623682165 17443383289652410541487564757476367139484038973922461358317710416334556782814016246628882130389462583392457743841296618308618886378489004745636357991985 18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 prime_18945067165672887393604250666597270438485666666378957322091152193298775296308092891698700987036188961030528130005888060521661688315565591445869 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 : Nat.Prime 21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 :=
  ECPP.compact_sound 21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 14405445798586667935279317349720505092806485372744993669613432943274655314163509138571371038531071720929324453773254228860193736489139487440491663857237554418 4270944283200845897826801693154279309244904707461599894902738705738021024213432363024374641088238767288588554047188622382091148026248800052310979661425219141 10079601267458876818707331207163365022455887333105663861704491716720547733799255629307947746337562853201198646715750260258185891349885643962851483968162576011 20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 prime_20577978178243706520105963188355294380238981944864492445258826098478776720699539063492926012292717830043627511134469513844345793380897969435278308167183 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 : Nat.Prime 9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 :=
  ECPP.compact_sound 9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 3891380063439128547104701377430766573843747196786178632503913136099233979445375790042569847968488191923881128728887594067395735730622910195287742067470717931134 2551642932076711675323734611544844329676260108977220614991415673520560985663007391410556236093696996068577688742045302536716403529429225789437823660030630599404 6296258235623915726699485441382768038169486298820173663643994831731156449615554865025230825046137336012851857691765446204146489113469921443247699208761001315967 21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 prime_21518556404814869857726966553768638175770945331600358665946716521788044647049264463004789866111001830035180638738258714728659699654273910411207780855746498449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 : Nat.Prime 35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 :=
  ECPP.compact_sound 35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 17797186859032427691487014104425422840587563493068672901933340564770714221694393401798915127593326857240932489175781120817596707771192420091208830089126081457077954094906626 9865789827296523869798663803008504970257081665179518350737276830265245629357418834069873706637852283690307048156502381565505246334905385876930093322556280966670062959415204 17652347808053460286756351661505787605189814069180873256123134985951350674200197165405035868422418781483914790536761469316516643509225773407807468431797032510608637912874419 9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 prime_9274497810475208908680322584674283053757277437919754585023034820890647242878232960832009820319123627374269176785564773339110381401604486690866422658105324175449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 : Nat.Prime 318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 :=
  ECPP.compact_sound 318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 70583559356104302912323449423442773596210429191985168653790722511137404650826588035021848567395898497543339093046769262000853659346577587073106496455551121150494807479151327 28914496360769806032966154674501502727571046593628345125353157785651030406003403635817812724702142881690203309333325506300362614328687889195067697949755554458139120364853370 264831684114825151933030912753897504965481303025170237163812892337974774335031316620822860461512600450829889122157908581544406438781314773111601699582884747977765258998758329 35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 prime_35336882709913946833071570030380616742344248515959389397590379718134606400761953447452200909456298438522378630117355164503649588771501446528385584848537822321399551419391139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 : Nat.Prime 57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 :=
  ECPP.compact_sound 57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 47827496389960732391080174170246382268175195187390198525731335673736228166879451668633070049579371710571404055041470964696288748605389459057508306440093556457447303664977150205808 34155638119745158225532156491011918020312059402571979164694793223089706287144415408671283153599023131942149611597896840335563410897129464270607391549949012161749169229095218589405 45042187697593790879119687958611759224362416912474178494472759582043507875390118790636272603869377856664503308704920496100691040525698761482630894205138454686103672933248413951526 318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 prime_318031944389225521497644130273425550681098236643634504578313417463211457606857581027069939454727963604995494739621110847079609732373993512010093686828057560151330178887435087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 : Nat.Prime 6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 :=
  ECPP.compact_sound 6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 2247433370283956838471028023934955666578370194719340603095418575319271960506424328241006274512401425977398243258149332664922273047436777118112356451742974018072183979213226227832037818 6532024742994028731974199960544985097346687540895984634971998036242159008752763921898059560159532857652995697128876148462689279092953051319355555495981152677220580970637590657310420397 3547016630113151515349605252142315488303127294185520678089866538478909328567530216020590733835411061280102660025875972220526805077762720513861369285867616333820469297264515907698706795 57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 prime_57012950606767680787839667945856451619499118686631070366745089721794991582266144835560773770843471520077157185260766116220219283411303075898433671150333912142263259380461463788533 (by decide +kernel)

private theorem case_601_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 601 ∣ p - 1 → 4 * 601 ∣ q - 1 →
      p * q ∣ 2 ^ 601 - 2 ^ ((601 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(7213, 1), (322191336498946329196503049475322564558677154558189688098324958943433876457693205092709, 1), (3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_7213
    · exact prime_322191336498946329196503049475322564558677154558189688098324958943433876457693205092709
    · exact prime_3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_613_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 613 ∣ p - 1 → 4 * 613 ∣ q - 1 →
      p * q ∣ 2 ^ 613 - 2 ^ ((613 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_601_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_613_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1.window

end

section

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

open OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_199 : Nat.Prime 199 := by
  norm_num

private theorem prime_211 : Nat.Prime 211 := by
  norm_num

private theorem prime_239 : Nat.Prime 239 := by
  norm_num

private theorem prime_277 : Nat.Prime 277 := by
  norm_num

private theorem prime_487 : Nat.Prime 487 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_797 : Nat.Prime 797 := by
  norm_num

private theorem prime_1583 : Nat.Prime 1583 := by
  norm_num

private theorem prime_1979 : Nat.Prime 1979 := by
  norm_num

private theorem prime_2389 : Nat.Prime 2389 := by
  norm_num

private theorem prime_2677 : Nat.Prime 2677 := by
  norm_num

private theorem prime_3307 : Nat.Prime 3307 := by
  norm_num

private theorem prime_7817 : Nat.Prime 7817 := by
  norm_num

private theorem prime_8429 : Nat.Prime 8429 := by
  norm_num

private theorem prime_8609 : Nat.Prime 8609 := by
  norm_num

private theorem prime_8707 : Nat.Prime 8707 := by
  norm_num

private theorem prime_11941 : Nat.Prime 11941 := by
  apply pocklington_prime 14 11941 2 60 [(199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_18461 : Nat.Prime 18461 := by
  apply pocklington_prime 15 18461 2 20 [(71, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_36923 : Nat.Prime 36923 := by
  apply pocklington_prime 16 36923 2 2 [(18461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_18461
  · decide +kernel
  · decide +kernel

private theorem prime_67943 : Nat.Prime 67943 := by
  apply pocklington_prime 17 67943 2 14 [(211, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_211
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_79333 : Nat.Prime 79333 := by
  apply pocklington_prime 17 79333 2 132 [(601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_87071 : Nat.Prime 87071 := by
  apply pocklington_prime 17 87071 2 10 [(8707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8707
  · decide +kernel
  · decide +kernel

private theorem prime_121789 : Nat.Prime 121789 := by
  apply pocklington_prime 17 121789 3 36 [(199, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_199
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_174143 : Nat.Prime 174143 := by
  apply pocklington_prime 18 174143 2 2 [(87071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_87071
  · decide +kernel
  · decide +kernel

private theorem prime_443077 : Nat.Prime 443077 := by
  apply pocklington_prime 19 443077 2 12 [(36923, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36923
  · decide +kernel
  · decide +kernel

private theorem prime_530713 : Nat.Prime 530713 := by
  apply pocklington_prime 20 530713 2 728 [(3, 6)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_534301 : Nat.Prime 534301 := by
  apply pocklington_prime 20 534301 2 156 [(137, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_137
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_685141 : Nat.Prime 685141 := by
  apply pocklington_prime 20 685141 3 60 [(601, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_601
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_1162957 : Nat.Prime 1162957 := by
  apply pocklington_prime 21 1162957 3 12 [(487, 1), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_487
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_1360159 : Nat.Prime 1360159 := by
  apply pocklington_prime 21 1360159 2 174 [(7817, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7817
  · decide +kernel
  · decide +kernel

private theorem prime_2008309 : Nat.Prime 2008309 := by
  apply pocklington_prime 21 2008309 3 12 [(29, 2), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_2507473 : Nat.Prime 2507473 := by
  apply pocklington_prime 22 2507473 5 99 [(1583, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1583
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_13189243 : Nat.Prime 13189243 := by
  apply pocklington_prime 24 13189243 2 222 [(491, 1), (11, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_491
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_13860373 : Nat.Prime 13860373 := by
  apply pocklington_prime 24 13860373 2 204 [(67943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_67943
  · decide +kernel
  · decide +kernel

private theorem prime_36973561 : Nat.Prime 36973561 := by
  apply pocklington_prime 26 36973561 2 1560 [(173, 1), (137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_173
    · exact prime_137
  · decide +kernel
  · decide +kernel

private theorem prime_53430101 : Nat.Prime 53430101 := by
  apply pocklington_prime 26 53430101 2 100 [(534301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_534301
  · decide +kernel
  · decide +kernel

private theorem prime_120424453 : Nat.Prime 120424453 := by
  apply pocklington_prime 27 120424453 3 2388 [(239, 1), (211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_239
    · exact prime_211
  · decide +kernel
  · decide +kernel

private theorem prime_743638477 : Nat.Prime 743638477 := by
  apply pocklington_prime 30 743638477 2 84 [(3307, 1), (2677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3307
    · exact prime_2677
  · decide +kernel
  · decide +kernel

private theorem prime_1068602021 : Nat.Prime 1068602021 := by
  apply pocklington_prime 30 1068602021 2 20 [(53430101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_53430101
  · decide +kernel
  · decide +kernel

private theorem prime_2857835593 : Nat.Prime 2857835593 := by
  apply pocklington_prime 32 2857835593 2 1224 [(8429, 1), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8429
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_35252080313 : Nat.Prime 35252080313 := by
  apply pocklington_prime 36 35252080313 2 66424 [(530713, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_530713
  · decide +kernel
  · decide +kernel

private theorem prime_70504160627 : Nat.Prime 70504160627 := by
  apply pocklington_prime 37 70504160627 2 2 [(35252080313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_35252080313
  · decide +kernel
  · decide +kernel

private theorem prime_88958387767 : Nat.Prime 88958387767 := by
  apply pocklington_prime 37 88958387767 2 2406 [(36973561, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_36973561
  · decide +kernel
  · decide +kernel

private theorem prime_131460437279 : Nat.Prime 131460437279 := by
  apply pocklington_prime 37 131460437279 2 46 [(2857835593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2857835593
  · decide +kernel
  · decide +kernel

private theorem prime_244109159209 : Nat.Prime 244109159209 := by
  apply pocklington_prime 38 244109159209 3 14328 [(8609, 1), (1979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8609
    · exact prime_1979
  · decide +kernel
  · decide +kernel

private theorem prime_76554648784441 : Nat.Prime 76554648784441 := by
  apply pocklington_prime 47 76554648784441 3 71640 [(1068602021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1068602021
  · decide +kernel
  · decide +kernel

private theorem prime_108291399918473 : Nat.Prime 108291399918473 := by
  apply pocklington_prime 47 108291399918473 2 248 [(2507473, 1), (174143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2507473
    · exact prime_174143
  · decide +kernel
  · decide +kernel

private theorem prime_212254713212063 : Nat.Prime 212254713212063 := by
  apply pocklington_prime 48 212254713212063 2 2386 [(88958387767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_88958387767
  · decide +kernel
  · decide +kernel

private theorem prime_2751263194499009 : Nat.Prime 2751263194499009 := by
  apply pocklington_prime 52 2751263194499009 2 448 [(13860373, 1), (443077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13860373
    · exact prime_443077
  · decide +kernel
  · decide +kernel

private theorem prime_1621122256779540811 : Nat.Prime 1621122256779540811 := by
  apply pocklington_prime 61 1621122256779540811 2 14970 [(108291399918473, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_108291399918473
  · decide +kernel
  · decide +kernel

private theorem prime_29983100788336019381 : Nat.Prime 29983100788336019381 := by
  apply pocklington_prime 65 29983100788336019381 2 141260 [(212254713212063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_212254713212063
  · decide +kernel
  · decide +kernel

private theorem prime_17301770188172462876071 : Nat.Prime 17301770188172462876071 := by
  apply pocklington_prime 74 17301770188172462876071 2 330 [(70504160627, 1), (743638477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_70504160627
    · exact prime_743638477
  · decide +kernel
  · decide +kernel

private theorem prime_197505820870756983635259679 : Nat.Prime 197505820870756983635259679 := by
  apply pocklington_prime 88 197505820870756983635259679 2 6587238 [(29983100788336019381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29983100788336019381
  · decide +kernel
  · decide +kernel

private theorem prime_66202865490371479012841910787 : Nat.Prime 66202865490371479012841910787 := by
  apply pocklington_prime 96 66202865490371479012841910787 2 370247415426 [(131460437279, 1), (1360159, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131460437279
    · exact prime_1360159
  · decide +kernel
  · decide +kernel

private theorem prime_3387313230643507469385836187821 : Nat.Prime 3387313230643507469385836187821 := by
  apply pocklington_prime 102 3387313230643507469385836187821 2 195778420 [(17301770188172462876071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17301770188172462876071
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7574157073652391099109894699693 : Nat.Prime 7574157073652391099109894699693 :=
  ECPP.compact_sound 7574157073652391099109894699693 0 7117887855869276105449277684071 2084796366977390841854437967737 1621122256779540811 prime_1621122256779540811 (by decide +kernel)

private theorem prime_138835332973557172613129200435519 : Nat.Prime 138835332973557172613129200435519 := by
  apply pocklington_prime 107 138835332973557172613129200435519 2 3826026714 [(2751263194499009, 1), (13189243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2751263194499009
    · exact prime_13189243
  · decide +kernel
  · decide +kernel

private theorem prime_428994568377607184003215581899761 : Nat.Prime 428994568377607184003215581899761 := by
  apply pocklington_prime 109 428994568377607184003215581899761 2 6480 [(66202865490371479012841910787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_66202865490371479012841910787
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_89230870222542294213582707177731081 : Nat.Prime 89230870222542294213582707177731081 :=
  ECPP.compact_sound 89230870222542294213582707177731081 0 59859884807500957857931162786223260 73016484143301591688202283054585590 428994568377607184003215581899761 prime_428994568377607184003215581899761 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_438264192173626167837426325072905937 : Nat.Prime 438264192173626167837426325072905937 :=
  ECPP.compact_sound 438264192173626167837426325072905937 0 166746131048639558599139026466788368 84570713980542226471130054507089101 197505820870756983635259679 prime_197505820870756983635259679 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_84037051575981126024664575450886587249871 : Nat.Prime 84037051575981126024664575450886587249871 :=
  ECPP.compact_sound 84037051575981126024664575450886587249871 0 42786368939653594914179851866218116494330 22775858007398550560990612538692063429716 7574157073652391099109894699693 prime_7574157073652391099109894699693 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_629484364693761349956774007412927491707629747 : Nat.Prime 629484364693761349956774007412927491707629747 :=
  ECPP.compact_sound 629484364693761349956774007412927491707629747 629484364693761349956774007412927491557101747 571509171720116611600464650591066362334997427 564180976057945010289348752457018980997610995 438264192173626167837426325072905937 prime_438264192173626167837426325072905937 (by decide +kernel)

private theorem prime_2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 := by
  apply pocklington_prime 151 2099073106303095025303885460879717918033130293 3 619686743851652 [(3387313230643507469385836187821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3387313230643507469385836187821
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8140753223216867659135459608105119471007967513 : Nat.Prime 8140753223216867659135459608105119471007967513 :=
  ECPP.compact_sound 8140753223216867659135459608105119471007967513 0 7160727130054807762789650841652900848873816093 5851973670912591860963289575190117036745017239 84037051575981126024664575450886587249871 prime_84037051575981126024664575450886587249871 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31262110024411166354436204246501691656746002051 : Nat.Prime 31262110024411166354436204246501691656746002051 :=
  ECPP.compact_sound 31262110024411166354436204246501691656746002051 0 18554062489867112546652944974622769333332294328 17643356056277128633867489019686096781519206420 138835332973557172613129200435519 prime_138835332973557172613129200435519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_214795232709842761707378825460047854022075011369 : Nat.Prime 214795232709842761707378825460047854022075011369 :=
  ECPP.compact_sound 214795232709842761707378825460047854022075011369 1 103157109937436375218950835224211610031045676702 174158085818282348477223712479784624102974780862 89230870222542294213582707177731081 prime_89230870222542294213582707177731081 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_578048575312161961837237293386505243994668822670631203 : Nat.Prime 578048575312161961837237293386505243994668822670631203 :=
  ECPP.compact_sound 578048575312161961837237293386505243994668822670631203 344361960541807543347405796495063685409434530623727858 215844987930393167861110106685037243886100735396471384 450137661805194410856627050560386070074476378587385398 31262110024411166354436204246501691656746002051 prime_31262110024411166354436204246501691656746002051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1860337644185759381977897277106694038603328432189264979 : Nat.Prime 1860337644185759381977897277106694038603328432189264979 :=
  ECPP.compact_sound 1860337644185759381977897277106694038603328432189264979 1860337644185759381977897277106694038603328432038736979 13695571328880131364135858535817693506180531706843613 1475955879848603236544425443768406930228706775894623027 214795232709842761707378825460047854022075011369 prime_214795232709842761707378825460047854022075011369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 :=
  ECPP.compact_sound 1008116715344410461444141839610180239223178503751442552629 0 288762842392807854699805054015266229935891159268962153168 759872782535143380881559791205475124837900963229657111812 578048575312161961837237293386505243994668822670631203 prime_578048575312161961837237293386505243994668822670631203 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_485656024715845972740385907367713366418869551007427164734897 : Nat.Prime 485656024715845972740385907367713366418869551007427164734897 :=
  ECPP.compact_sound 485656024715845972740385907367713366418869551007427164734897 408989484345964935061020974016327236393642855832727931534501 442282385537494886867369600645613626970587140985206493335887 67788899240035870955533015332477317537103313176641649984036 1860337644185759381977897277106694038603328432189264979 prime_1860337644185759381977897277106694038603328432189264979 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1751899085983011753730252036012675549249688942897133455434177 : Nat.Prime 1751899085983011753730252036012675549249688942897133455434177 :=
  ECPP.compact_sound 1751899085983011753730252036012675549249688942897133455434177 1546068530388267036380978845360916134487332392697024122955350 742726184743542549567056158975490664609721890261258178276653 1661617696466193194332622418624315120888504607586740588504900 629484364693761349956774007412927491707629747 prime_629484364693761349956774007412927491707629747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_163856294918044728853836783742188206115829137510546429945621604603 : Nat.Prime 163856294918044728853836783742188206115829137510546429945621604603 :=
  ECPP.compact_sound 163856294918044728853836783742188206115829137510546429945621604603 163856294918044728853836783742188206115829137508198151990062180603 117863263592440581570498420677037310252315507102653522424270688700 97957466388266627605821959976283443115922026619001427698707289615 8140753223216867659135459608105119471007967513 prime_8140753223216867659135459608105119471007967513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_491568884754134186561510351226566019506586505010755003223040169141 : Nat.Prime 491568884754134186561510351226566019506586505010755003223040169141 :=
  ECPP.compact_sound 491568884754134186561510351226566019506586505010755003223040169141 0 190444380463940621278568954486397674342519144095866215881332432258 461252515045370765208456029183213706096531915256332125231433038613 163856294918044728853836783742188206115829137510546429945621604603 prime_163856294918044728853836783742188206115829137510546429945621604603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_382967990530443566467607378931242711756131459714077721093775889006338347 : Nat.Prime 382967990530443566467607378931242711756131459714077721093775889006338347 :=
  ECPP.compact_sound 382967990530443566467607378931242711756131459714077721093775889006338347 0 74921538770254035823206140572122647631871678713577480213651650119103093 64894036735523267129245814623143442831491303794916013874698468529181618 1751899085983011753730252036012675549249688942897133455434177 prime_1751899085983011753730252036012675549249688942897133455434177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5445074157447400521494114285779863278103174995678924493650090688782101651 : Nat.Prime 5445074157447400521494114285779863278103174995678924493650090688782101651 :=
  ECPP.compact_sound 5445074157447400521494114285779863278103174995678924493650090688782101651 0 148885642699874256993628503433809461364772034119044329355459501826197143 4160441963196561270886288646678661033108732812664278439443239557107812135 485656024715845972740385907367713366418869551007427164734897 prime_485656024715845972740385907367713366418869551007427164734897 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1587019352758158139441764978291069797502529075160137833261014269888103848171 : Nat.Prime 1587019352758158139441764978291069797502529075160137833261014269888103848171 :=
  ECPP.compact_sound 1587019352758158139441764978291069797502529075160137833261014269888103848171 1587019352758158139441764978291069797502529075160137833261014269888052180296 272150163633096890115808205715673084165499941186500189787603027961993132886 787532588330519541843508856585789272721576555234188740212553627737795017002 382967990530443566467607378931242711756131459714077721093775889006338347 prime_382967990530443566467607378931242711756131459714077721093775889006338347 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6860162211303557528476174274049963537172357980679119969279329252715309561523 : Nat.Prime 6860162211303557528476174274049963537172357980679119969279329252715309561523 :=
  ECPP.compact_sound 6860162211303557528476174274049963537172357980679119969279329252715309561523 299719568048302662084538302891219485360483504921855451932281454870494182747 3612199439340927117202015213307561528301522803140965873565757061090689120113 2838638974861325907106317115423683743209046205495158321871439820824276916262 491568884754134186561510351226566019506586505010755003223040169141 prime_491568884754134186561510351226566019506586505010755003223040169141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_89182108746946247870190265562649525983506799086175048133840501622893960005123 : Nat.Prime 89182108746946247870190265562649525983506799086175048133840501622893960005123 :=
  ECPP.compact_sound 89182108746946247870190265562649525983506799086175048133840501622893960005123 83266625965356618124272262893303170504635983861321452874243533112853328513826 27013147966702346860600576675283776054835799316086202474657212834230717140678 75950900958812543790581383883237864220215490681103730476593397027479204106678 6860162211303557528476174274049963537172357980679119969279329252715309561523 prime_6860162211303557528476174274049963537172357980679119969279329252715309561523 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_199894117394051520544570429545264560802568954296516175407410271399239785449691 : Nat.Prime 199894117394051520544570429545264560802568954296516175407410271399239785449691 :=
  ECPP.compact_sound 199894117394051520544570429545264560802568954296516175407410271399239785449691 8433302265042324368682139889926461406500019856511237180728196640161553348598 136343405286371253585245141241134753924759276883483436922739303505677652288566 157641727355983472440495049803576479665362332993831090245060476759221651386190 5445074157447400521494114285779863278103174995678924493650090688782101651 prime_5445074157447400521494114285779863278103174995678924493650090688782101651 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_93940436547813654747976394359983294523551349513381206416663218216281193335300577 : Nat.Prime 93940436547813654747976394359983294523551349513381206416663218216281193335300577 :=
  ECPP.compact_sound 93940436547813654747976394359983294523551349513381206416663218216281193335300577 0 29727607518453811451587702385275581692178923706739159386833884203657547278272856 65972873659565513984833184451739841282917117537745998065676790858826813214402675 1587019352758158139441764978291069797502529075160137833261014269888103848171 prime_1587019352758158139441764978291069797502529075160137833261014269888103848171 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43588362558185535803061046983032248658927588068216072854743858852481172137544456051 : Nat.Prime 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 :=
  ECPP.compact_sound 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 43588362558185535803061046983032248658927588068216072854743858852481172137492788176 37988454259541727385080542028101875183802555029455083973058637194545531791837307568 1465250427383197968866106563572184476478372326421646733436036177221163013936277097 93940436547813654747976394359983294523551349513381206416663218216281193335300577 prime_93940436547813654747976394359983294523551349513381206416663218216281193335300577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60570516193923733394771919567799250362468754686910132063656919221349712663458406709 : Nat.Prime 60570516193923733394771919567799250362468754686910132063656919221349712663458406709 :=
  ECPP.compact_sound 60570516193923733394771919567799250362468754686910132063656919221349712663458406709 0 22887667713433045640024944913836312043604702560047828832783192233082286229276183457 45829742539105564769038543280230337800129793250020749966386411994190025429154779180 199894117394051520544570429545264560802568954296516175407410271399239785449691 prime_199894117394051520544570429545264560802568954296516175407410271399239785449691 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 : Nat.Prime 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 :=
  ECPP.compact_sound 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 1564147079285424413626181761513034013630344880682307220894860009751400359826924250148060 3610447398139480674779215140334849984898860250736039672997585012748293980777168344395666 2317984717447251816344525780729171515864889428848616533734421259644244799063960658091069 89182108746946247870190265562649525983506799086175048133840501622893960005123 prime_89182108746946247870190265562649525983506799086175048133840501622893960005123 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 : Nat.Prime 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 :=
  ECPP.compact_sound 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 0 38146562610928714341138605242943058166359625286715270739986017885148499582698073268508395770 121153732939882993815595604265584150142850971774789659873230522124622706675796072595491525302 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 prime_43588362558185535803061046983032248658927588068216072854743858852481172137544456051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 : Nat.Prime 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 :=
  ECPP.compact_sound 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 32895865116322661218529399712398866245109412714366193742414708589997477459505501683083170053424 154325411699069037159263921293542095368112694937603794015532815704103338490639162996845383463667 20602846725121643305470286211887584005373702781561663777781513226931758305225581697894124259802 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 prime_4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 : Nat.Prime 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 :=
  ECPP.compact_sound 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 0 22341520678670970608160232657091267410308830982200216147613134264729033776682616938191821008312838 12406199213514788022776500146676251372074765974666090099776918124705656814084478731242589565205711 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 prime_436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 : Nat.Prime 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 :=
  ECPP.compact_sound 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 33976648978998058208659274447752355642555632659435214715263165634940218632898445813746484696240722 15794252640841417165169151709063328773173713657130064424451403416413758795073832440016441651163233 16235395411419835640824942610074082187616053080523533595620737612732796977909638951064799779240979 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 prime_130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 : Nat.Prime 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 :=
  ECPP.compact_sound 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 1677323843175571561882441268866145348463148032024293764786532022772911266097758035083609651853056398847 351920886912166806021083735329674173018370547804201202694444923929884294099508879338470721295226629046 2104647163164772255932147857866683374639526753566165998129737152391849465440088088679771518744188836690 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 prime_37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 : Nat.Prime 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 :=
  ECPP.compact_sound 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 0 110661611869939028587810273053899392284071389461409250296495214589962686499465423111690258603950227938479257 179786244947991099571711334311157014122790056267178109258114903801098810205867063155937729074545842741923800 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 prime_26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 : Nat.Prime 2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 :=
  ECPP.compact_sound 2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 0 1489508819689364188140421683380385572107858764795941550380357613250938690091455310241071588789831288257198388312 928931073745211175440747154743247158532310243262505189603804358341890600373670865436301321736915945472439070515 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 prime_2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 : Nat.Prime 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 :=
  ECPP.compact_sound 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 0 2087566815380067746897650766189240779682022601086475026194048424076843337869875153832693824640950914741679960941335 1941824710447921040137797214437886154322295063634030856649272630490758828903809399828322715365036531636389094309541 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 prime_179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 : Nat.Prime 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 :=
  ECPP.compact_sound 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 0 69396486822964680424854653388304123530883463076601333548355412854328394028658290572091652853036176916110670615225417 7716745416020416979134685100201006990501280278487637918407927932054324828840379550816311937698068851157208075289454 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 prime_2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 : Nat.Prime 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 :=
  ECPP.compact_sound 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 3391094784 10766177788745475108731353619845059239770034203721027473889543096863607620597242557675265032296230164610104325019370378 11546512022900927612628798961586205129560434308753250351545073455050299459221696588694758889476043899470564840394194176 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 prime_133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 : Nat.Prime 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 :=
  ECPP.compact_sound 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 30874563241169154012880352441502156938614113869727841981678071602133450220432884832658299046008958250899135229280075590609397152 65852170436258692676725277819903118276183971421960661454399117907726313858437699376575603584382048908911867933601882844375875044 68718875084871329156222148354273895792752525184809005811951123321900066765258588401963284193456727701452633440452397984384478789 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 prime_12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 : Nat.Prime 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 :=
  ECPP.compact_sound 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 633202598860594185493330004625686097447945581652432833938723430554920418510984033999282017454254924080164823563935944624960354089647159067 1205322753264764698556002908082409461234162822276161419550832197425322802682787904733113663502590637576312940488913285489522474813249589601 33013897752963753446759515312032496811800712032450980873663516396198584385267665049724482163274759201294057068666728766028835769268404486 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 prime_73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 : Nat.Prime 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 :=
  ECPP.compact_sound 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 11328789988106438726003415761169711125983590800461180865636167741146686078774420411897825701201901941977967816913270003893188731512667930413077 528249405779876794331393591944511497005086699746117857562024143482323767909554139896737270328947753333069745889979437648517489120036842255203115 31072464104008890320611713145676931684674014973111819551652770706671880677933120860580377157733900339895403450654949994295734865520415608500015 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 prime_1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 : Nat.Prime 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 :=
  ECPP.compact_sound 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261824173681005 30044418310937506982233388785771408257741509192587914857555157701186608793831262208096852094983001197232730008249240523004392134519024299209793238 82137447798693424613860493951443960368776185413954493862306156756427548361315184930366911464780495251848899549397653410911685484156693494413998532 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 prime_734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 : Nat.Prime 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 :=
  ECPP.compact_sound 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 59336894444437581513814108056253111710131792410807972772201043660664372948022093793481872275977621094452323089191518221308525353117913543574633535096 16919180208499220654786753588551481807050978894814830414176086766299571785216879502514367965141522738783055700456387167162031061420886189303693374609 68676535605385679681665277051278466658178432041401850496575868429901485622534729634517565489141249083700034790254752104466688533060962413023630022839 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 prime_99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 : Nat.Prime 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 :=
  ECPP.compact_sound 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328007637410836264904767 3072809004210282775309615367158222458136113149832782912758239407905093259850016481329272458468709038307499364808230092137934474463827693670509838602065291 2220184789107213473993970290562124336102049857128642037834706912307319491740043059607833389296601945854449395915928953596397440434697454778537728309993299 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 prime_100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 : Nat.Prime 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 :=
  ECPP.compact_sound 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 19439255059926511818034763544070154743715307403768012174599176343367734757188404136108618222748011498099744875866562980039247189853029175645024146186883388629519845143 24995953986689363997784892730413329896518265714347047073264986958431280332033104764453790510764770841234106457041154907891900781063634697375693533774685249776273900638 4664429155070216591779863290239691431488650677023731466829558827619444071253249446965148283738418989159416874748223846763646303188612451090239532147778563061254155659 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 prime_13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 : Nat.Prime 30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 :=
  ECPP.compact_sound 30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 0 4018426885594940039921144420063552797224222368660320903123105932695160287836216206148607449337641043862151818385450124616240125092645174409872381281470191218842542694329 26749808812730014598017487154241005929726265043197878683948523583341870858025332002930698493635290066937336360891360687945019479033069621012287736618508879599744353892336 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 prime_30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 (by decide +kernel)

private theorem case_597_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 597 ∣ p - 1 → 4 * 597 ∣ q - 1 →
      p * q ∣ 2 ^ 597 - 2 ^ ((597 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2389, 1), (121789, 1), (76554648784441, 1), (2099073106303095025303885460879717918033130293, 1), (2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2389
    · exact prime_121789
    · exact prime_76554648784441
    · exact prime_2099073106303095025303885460879717918033130293
    · exact prime_2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_597_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 597 ∣ p - 1 → 4 * 597 ∣ q - 1 →
      p * q ∣ 2 ^ 597 + 2 ^ ((597 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (797, 1), (11941, 1), (1162957, 1), (2008309, 1), (120424453, 1), (244109159209, 1), (1008116715344410461444141839610180239223178503751442552629, 1), (60570516193923733394771919567799250362468754686910132063656919221349712663458406709, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_797
    · exact prime_11941
    · exact prime_1162957
    · exact prime_2008309
    · exact prime_120424453
    · exact prime_244109159209
    · exact prime_1008116715344410461444141839610180239223178503751442552629
    · exact prime_60570516193923733394771919567799250362468754686910132063656919221349712663458406709
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_601_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 601 ∣ p - 1 → 4 * 601 ∣ q - 1 →
      p * q ∣ 2 ^ 601 + 2 ^ ((601 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (79333, 1), (685141, 1), (30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_79333
    · exact prime_685141
    · exact prime_30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_597_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_597_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_601_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2.window

end

section

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

open OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_293 : Nat.Prime 293 := by
  norm_num

private theorem prime_311 : Nat.Prime 311 := by
  norm_num

private theorem prime_353 : Nat.Prime 353 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_647 : Nat.Prime 647 := by
  norm_num

private theorem prime_677 : Nat.Prime 677 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_829 : Nat.Prime 829 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_1069 : Nat.Prime 1069 := by
  norm_num

private theorem prime_2099 : Nat.Prime 2099 := by
  norm_num

private theorem prime_2389 : Nat.Prime 2389 := by
  norm_num

private theorem prime_4283 : Nat.Prime 4283 := by
  norm_num

private theorem prime_8893 : Nat.Prime 8893 := by
  norm_num

private theorem prime_23293 : Nat.Prime 23293 := by
  apply pocklington_prime 15 23293 2 36 [(647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_647
  · decide +kernel
  · decide +kernel

private theorem prime_29789 : Nat.Prime 29789 := by
  apply pocklington_prime 15 29789 2 44 [(677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_677
  · decide +kernel
  · decide +kernel

private theorem prime_65633 : Nat.Prime 65633 := by
  apply pocklington_prime 17 65633 2 224 [(293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_293
  · decide +kernel
  · decide +kernel

private theorem prime_131267 : Nat.Prime 131267 := by
  apply pocklington_prime 18 131267 2 2 [(65633, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_65633
  · decide +kernel
  · decide +kernel

private theorem prime_282913 : Nat.Prime 282913 := by
  apply pocklington_prime 19 282913 5 21 [(421, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_421
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_320953 : Nat.Prime 320953 := by
  apply pocklington_prime 19 320953 2 24 [(311, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_311
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_355721 : Nat.Prime 355721 := by
  apply pocklington_prime 19 355721 2 40 [(8893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8893
  · decide +kernel
  · decide +kernel

private theorem prime_541531 : Nat.Prime 541531 := by
  apply pocklington_prime 20 541531 5 90 [(547, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_547
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_1074533 : Nat.Prime 1074533 := by
  apply pocklington_prime 21 1074533 2 4 [(761, 1), (353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_761
    · exact prime_353
  · decide +kernel
  · decide +kernel

private theorem prime_1131653 : Nat.Prime 1131653 := by
  apply pocklington_prime 21 1131653 2 4 [(282913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_282913
  · decide +kernel
  · decide +kernel

private theorem prime_1925719 : Nat.Prime 1925719 := by
  apply pocklington_prime 21 1925719 2 6 [(320953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_320953
  · decide +kernel
  · decide +kernel

private theorem prime_2084441 : Nat.Prime 2084441 := by
  apply pocklington_prime 21 2084441 2 1240 [(41, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_3773467 : Nat.Prime 3773467 := by
  apply pocklington_prime 22 3773467 2 162 [(23293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23293
  · decide +kernel
  · decide +kernel

private theorem prime_33593251 : Nat.Prime 33593251 := by
  apply pocklington_prime 26 33593251 2 282 [(953, 1), (5, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_953
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_114519953 : Nat.Prime 114519953 := by
  apply pocklington_prime 27 114519953 3 496 [(619, 1), (373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_619
    · exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_4169564989 : Nat.Prime 4169564989 := by
  apply pocklington_prime 32 4169564989 2 31764 [(131267, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_131267
  · decide +kernel
  · decide +kernel

private theorem prime_7889023609 : Nat.Prime 7889023609 := by
  apply pocklington_prime 33 7889023609 3 14568 [(541531, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_541531
  · decide +kernel
  · decide +kernel

private theorem prime_21163748131 : Nat.Prime 21163748131 := by
  apply pocklington_prime 35 21163748131 2 630 [(33593251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_33593251
  · decide +kernel
  · decide +kernel

private theorem prime_32508921383 : Nat.Prime 32508921383 := by
  apply pocklington_prime 35 32508921383 2 30254 [(1074533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1074533
  · decide +kernel
  · decide +kernel

private theorem prime_139579003943 : Nat.Prime 139579003943 := by
  apply pocklington_prime 38 139579003943 2 15526 [(4283, 1), (2099, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4283
    · exact prime_2099
  · decide +kernel
  · decide +kernel

private theorem prime_311716922453 : Nat.Prime 311716922453 := by
  apply pocklington_prime 39 311716922453 2 6812 [(829, 1), (17, 2), (191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_829
    · exact prime_17
    · exact prime_191
  · decide +kernel
  · decide +kernel

private theorem prime_695864724733 : Nat.Prime 695864724733 := by
  apply pocklington_prime 40 695864724733 3 21852 [(29789, 1), (1069, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29789
    · exact prime_1069
  · decide +kernel
  · decide +kernel

private theorem prime_10523982032237 : Nat.Prime 10523982032237 := by
  apply pocklington_prime 44 10523982032237 3 2524 [(4169564989, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4169564989
  · decide +kernel
  · decide +kernel

private theorem prime_72666370977731 : Nat.Prime 72666370977731 := by
  apply pocklington_prime 47 72666370977731 2 10 [(3773467, 1), (1925719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3773467
    · exact prime_1925719
  · decide +kernel
  · decide +kernel

private theorem prime_76772918696776177 : Nat.Prime 76772918696776177 := by
  apply pocklington_prime 57 76772918696776177 2 550032 [(139579003943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_139579003943
  · decide +kernel
  · decide +kernel

private theorem prime_1219416313117078333 : Nat.Prime 1219416313117078333 := by
  apply pocklington_prime 61 1219416313117078333 3 2910636 [(2389, 1), (619, 1), (577, 1), (491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2389
    · exact prime_619
    · exact prime_577
    · exact prime_491
  · decide +kernel
  · decide +kernel

private theorem prime_1250101443789705833 : Nat.Prime 1250101443789705833 := by
  apply pocklington_prime 61 1250101443789705833 2 38454104 [(32508921383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_32508921383
  · decide +kernel
  · decide +kernel

private theorem prime_37362901291486596065839 : Nat.Prime 37362901291486596065839 := by
  apply pocklington_prime 75 37362901291486596065839 2 50389666158 [(2084441, 1), (355721, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2084441
    · exact prime_355721
  · decide +kernel
  · decide +kernel

private theorem prime_2241774077489195763950341 : Nat.Prime 2241774077489195763950341 := by
  apply pocklington_prime 81 2241774077489195763950341 2 60 [(37362901291486596065839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37362901291486596065839
  · decide +kernel
  · decide +kernel

private theorem prime_106080710201335593382781928761 : Nat.Prime 106080710201335593382781928761 := by
  apply pocklington_prime 97 106080710201335593382781928761 2 4429253685320 [(21163748131, 1), (1131653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_21163748131
    · exact prime_1131653
  · decide +kernel
  · decide +kernel

private theorem prime_848645681610684747062255430089 : Nat.Prime 848645681610684747062255430089 := by
  apply pocklington_prime 100 848645681610684747062255430089 2 8 [(106080710201335593382781928761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_106080710201335593382781928761
  · decide +kernel
  · decide +kernel

private theorem prime_25939904011852133132156668469027 : Nat.Prime 25939904011852133132156668469027 := by
  apply pocklington_prime 105 25939904011852133132156668469027 2 1145182 [(72666370977731, 1), (311716922453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_72666370977731
    · exact prime_311716922453
  · decide +kernel
  · decide +kernel

private theorem prime_26926847352003355728575297642999 : Nat.Prime 26926847352003355728575297642999 := by
  apply pocklington_prime 105 26926847352003355728575297642999 2 350733667666774 [(76772918696776177, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_76772918696776177
  · decide +kernel
  · decide +kernel

private theorem prime_1104442164969691538788531729361026807 : Nat.Prime 1104442164969691538788531729361026807 := by
  apply pocklington_prime 120 1104442164969691538788531729361026807 2 883482032963304582 [(1250101443789705833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1250101443789705833
  · decide +kernel
  · decide +kernel

private theorem prime_3405211164959231204021229407362434637 : Nat.Prime 3405211164959231204021229407362434637 := by
  apply pocklington_prime 122 3405211164959231204021229407362434637 2 4012524 [(848645681610684747062255430089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_848645681610684747062255430089
  · decide +kernel
  · decide +kernel

private theorem prime_11531042119251496372074776920809740053 : Nat.Prime 11531042119251496372074776920809740053 := by
  apply pocklington_prime 124 11531042119251496372074776920809740053 2 5143712845572 [(2241774077489195763950341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2241774077489195763950341
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19238754050636341976195864004284955112493 : Nat.Prime 19238754050636341976195864004284955112493 :=
  ECPP.compact_sound 19238754050636341976195864004284955112493 6006609693951293753695581713595898413924 6220075653217553174162844313153745332767 4042663579958801117473102870654961835096 26926847352003355728575297642999 prime_26926847352003355728575297642999 (by decide +kernel)

private theorem prime_5274290710871373701134033974310786660033657 : Nat.Prime 5274290710871373701134033974310786660033657 := by
  apply pocklington_prime 142 5274290710871373701134033974310786660033657 2 1548888 [(3405211164959231204021229407362434637, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3405211164959231204021229407362434637
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12856171770398661751629241474820825890130263 : Nat.Prime 12856171770398661751629241474820825890130263 :=
  ECPP.compact_sound 12856171770398661751629241474820825890130263 0 10212704645986705143472786038873424967091544 3493662725772067753746693085899265369542922 1104442164969691538788531729361026807 prime_1104442164969691538788531729361026807 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_937466007379407671816014488827669784665944879 : Nat.Prime 937466007379407671816014488827669784665944879 :=
  ECPP.compact_sound 937466007379407671816014488827669784665944879 545362677120247414432055125000002428635039167 801476960122822180750057316758877632053154623 100721672710781460892711236572323279828422388 19238754050636341976195864004284955112493 prime_19238754050636341976195864004284955112493 (by decide +kernel)

private theorem prime_1378777993455114591597328233467850588004842343 : Nat.Prime 1378777993455114591597328233467850588004842343 := by
  apply pocklington_prime 150 1378777993455114591597328233467850588004842343 2 53152779317346 [(25939904011852133132156668469027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_25939904011852133132156668469027
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17811854140208745764504519815473296483139342629 : Nat.Prime 17811854140208745764504519815473296483139342629 :=
  ECPP.compact_sound 17811854140208745764504519815473296483139342629 2352859840512 5773149216670358183258700827282939921252443115 6179925065382339649181203519287020868535337246 937466007379407671816014488827669784665944879 prime_937466007379407671816014488827669784665944879 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1118102089678510261566162587031170840629004181997141 : Nat.Prime 1118102089678510261566162587031170840629004181997141 :=
  ECPP.compact_sound 1118102089678510261566162587031170840629004181997141 0 470037171061809410915800982566856921878248677557279 820367706091437352700151686964481731119599473192207 1378777993455114591597328233467850588004842343 prime_1378777993455114591597328233467850588004842343 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3099783317448922449231191073328610730812233228867273 : Nat.Prime 3099783317448922449231191073328610730812233228867273 :=
  ECPP.compact_sound 3099783317448922449231191073328610730812233228867273 0 1661396027514652854171544063286935818958120555326395 2381455399108943957231147290093894694264544737574237 12856171770398661751629241474820825890130263 prime_12856171770398661751629241474820825890130263 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18055408562322246650550790127762810826492258158799521 : Nat.Prime 18055408562322246650550790127762810826492258158799521 :=
  ECPP.compact_sound 18055408562322246650550790127762810826492258158799521 1 11986778876237386287020118334399289526230760714904914 16830969396251741487238467851373121616754629091879267 11531042119251496372074776920809740053 prime_11531042119251496372074776920809740053 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_845312603339610656803278435881714547531155648087880061 : Nat.Prime 845312603339610656803278435881714547531155648087880061 :=
  ECPP.compact_sound 845312603339610656803278435881714547531155648087880061 845312603339610656803278435881714547531155648087880060 42078372080552125781350726112492980998538150423585424 272468014563334600221733939044751249997217445681391436 5274290710871373701134033974310786660033657 prime_5274290710871373701134033974310786660033657 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_974992062365401319129742667520944412088741956325106243 : Nat.Prime 974992062365401319129742667520944412088741956325106243 :=
  ECPP.compact_sound 974992062365401319129742667520944412088741956325106243 974992062365401319129742667520944412088741956174578243 354416305666339666824608145835545776248464340025501658 495627216242074273648921691354493709653166090437088980 18055408562322246650550790127762810826492258158799521 prime_18055408562322246650550790127762810826492258158799521 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7375802040946939868116189534204743957380118406586385971569 : Nat.Prime 7375802040946939868116189534204743957380118406586385971569 :=
  ECPP.compact_sound 7375802040946939868116189534204743957380118406586385971569 2770685010073154792722285845601565808285958208762203556568 3546171101869298898014806025054575454965717941281425497573 1655424522484149126341296720609874094010789633540569987434 17811854140208745764504519815473296483139342629 prime_17811854140208745764504519815473296483139342629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20885304967929261657078217680783440116975020591539225257939 : Nat.Prime 20885304967929261657078217680783440116975020591539225257939 :=
  ECPP.compact_sound 20885304967929261657078217680783440116975020591539225257939 0 5168277200359191107442835834994376990938060034187724362471 5048877371722954370741635881166615638026189901080272371754 974992062365401319129742667520944412088741956325106243 prime_974992062365401319129742667520944412088741956325106243 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_255320754650506021612832628610018497830593052490577162112797 : Nat.Prime 255320754650506021612832628610018497830593052490577162112797 :=
  ECPP.compact_sound 255320754650506021612832628610018497830593052490577162112797 0 200070616039905007038773084029232348650329775100257003275121 219655242979655660501740756832817335214958053749436584735636 845312603339610656803278435881714547531155648087880061 prime_845312603339610656803278435881714547531155648087880061 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_743860651629747816453019498977918290228357322798265155228813457 : Nat.Prime 743860651629747816453019498977918290228357322798265155228813457 :=
  ECPP.compact_sound 743860651629747816453019498977918290228357322798265155228813457 1 650067478798842245349192327831557777073817843791404585789520987 269294597226487774007980689959268592595208330124821702391767636 1118102089678510261566162587031170840629004181997141 prime_1118102089678510261566162587031170840629004181997141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_71977634094661428362161457266790010031437286158084601956666703981 : Nat.Prime 71977634094661428362161457266790010031437286158084601956666703981 :=
  ECPP.compact_sound 71977634094661428362161457266790010031437286158084601956666703981 69180124697233095414361398221420054991022386728203708185132289390 47205683326053369119593559051664369593861181131534290512864681136 2809190732490877373994737565531974387132821519598435254313801479 3099783317448922449231191073328610730812233228867273 prime_3099783317448922449231191073328610730812233228867273 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_260024113264276028461231271844877173274177109625718769269156797613 : Nat.Prime 260024113264276028461231271844877173274177109625718769269156797613 :=
  ECPP.compact_sound 260024113264276028461231271844877173274177109625718769269156797613 0 224581611161553222747590396188288368873061315503774082413391657051 108618525253836714875901790031438169325085160679288838310456839049 7375802040946939868116189534204743957380118406586385971569 prime_7375802040946939868116189534204743957380118406586385971569 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24682040281726662297727639995586302538976976020354956410687011168107 : Nat.Prime 24682040281726662297727639995586302538976976020354956410687011168107 :=
  ECPP.compact_sound 24682040281726662297727639995586302538976976020354956410687011168107 0 14681124820872266281181698370701072156644414974258682524078486560954 9806621531048406781872793141651957211547187222781560288327030115613 743860651629747816453019498977918290228357322798265155228813457 prime_743860651629747816453019498977918290228357322798265155228813457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_182171623026573550126507585111997977321755353562410908929918127206991 : Nat.Prime 182171623026573550126507585111997977321755353562410908929918127206991 :=
  ECPP.compact_sound 182171623026573550126507585111997977321755353562410908929918127206991 144304588185528282470827044861659752545454497902839281876283223542641 63855663167223639248306718928395266842339454586941540616026923945755 173426932112477450063323670365597360927256817645966930554459884404892 20885304967929261657078217680783440116975020591539225257939 prime_20885304967929261657078217680783440116975020591539225257939 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3398821468769513009149820053450777920375320076485292879863194644227656481 : Nat.Prime 3398821468769513009149820053450777920375320076485292879863194644227656481 :=
  ECPP.compact_sound 3398821468769513009149820053450777920375320076485292879863194644227656481 2126736440174346844662045804538697826593098711723194068690567404062511987 2557663860137740993216269926140790140463954098072857135195482420625711533 1925384922169086878647138895580734582309183011682707353496945146149945525 260024113264276028461231271844877173274177109625718769269156797613 prime_260024113264276028461231271844877173274177109625718769269156797613 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_225981126334129134932525971509056538904365731920382801824300398348812360539 : Nat.Prime 225981126334129134932525971509056538904365731920382801824300398348812360539 :=
  ECPP.compact_sound 225981126334129134932525971509056538904365731920382801824300398348812360539 0 160523610219837105062832366507698382436312592994558739508193619970453769688 75729622474000739713806460055164354211964677927709590879948584437206523948 71977634094661428362161457266790010031437286158084601956666703981 prime_71977634094661428362161457266790010031437286158084601956666703981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_903924505336516539730103886036226155670415801704261978263045838750191134923 : Nat.Prime 903924505336516539730103886036226155670415801704261978263045838750191134923 :=
  ECPP.compact_sound 903924505336516539730103886036226155670415801704261978263045838750191134923 0 587995052370661018045416047823397358279261552600155178977722714078476054694 436793272740933852274353040103190416711756880020665844071930367163613729356 225981126334129134932525971509056538904365731920382801824300398348812360539 prime_225981126334129134932525971509056538904365731920382801824300398348812360539 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2404487242457227724144530905999464231522889773799449690186494121940830389777 : Nat.Prime 2404487242457227724144530905999464231522889773799449690186494121940830389777 :=
  ECPP.compact_sound 2404487242457227724144530905999464231522889773799449690186494121940830389777 0 1071130516016802916724514150813873798964910172800264846526329147051918265216 409935016255307862993308601085565534364162101815002354058605778150607927176 24682040281726662297727639995586302538976976020354956410687011168107 prime_24682040281726662297727639995586302538976976020354956410687011168107 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8670932044169637209501457433126834925184350845565738567914013023370604892931 : Nat.Prime 8670932044169637209501457433126834925184350845565738567914013023370604892931 :=
  ECPP.compact_sound 8670932044169637209501457433126834925184350845565738567914013023370604892931 8670932044169637209501457433126834925184350845565738567914013023370553225056 7788774230660436313317818848479655726053459406496957413766553729208769994062 8598107215753094764329393645629410069222225352867185007473129164667270776418 182171623026573550126507585111997977321755353562410908929918127206991 prime_182171623026573550126507585111997977321755353562410908929918127206991 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_459559398340990772103577243955722251033414810295135142862239238005909821025087 : Nat.Prime 459559398340990772103577243955722251033414810295135142862239238005909821025087 :=
  ECPP.compact_sound 459559398340990772103577243955722251033414810295135142862239238005909821025087 404501857037900731440883249290706229062304023183809235931012571756320363617796 15890896603313955463394553463552144007826875323037272979842699558214141965066 76619836338046784864394487248594048401328781773699889586934737504202755926732 8670932044169637209501457433126834925184350845565738567914013023370604892931 prime_8670932044169637209501457433126834925184350845565738567914013023370604892931 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5514712780091889265242926927468667012405618372206231916148125110127187753805519 : Nat.Prime 5514712780091889265242926927468667012405618372206231916148125110127187753805519 :=
  ECPP.compact_sound 5514712780091889265242926927468667012405618372206231916148125110127187753805519 5514712780091889265242926927468667012405618372206231916148125110127184362710735 897800658506413752874109857203040717776827880589159233296850105022242439108735 488796794645845734447658534576697515652607300216934558480783992449692264504790 459559398340990772103577243955722251033414810295135142862239238005909821025087 prime_459559398340990772103577243955722251033414810295135142862239238005909821025087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4836174176677914781314382620759359069389528439899764097918889415913783825243549489 : Nat.Prime 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 :=
  ECPP.compact_sound 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 0 3659393490652368629065800381763877609651316924465827791043913896304454255169226414 3660076671315409917052120953316531822804940587532451288196882452904245035160643265 903924505336516539730103886036226155670415801704261978263045838750191134923 prime_903924505336516539730103886036226155670415801704261978263045838750191134923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 : Nat.Prime 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 :=
  ECPP.compact_sound 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 417848113340064258817447946192894577805949277041800313761083313790421737923490496061468 179528692601767704195079191212896475794702118900373433082323708641869821902158139854598 197837368750640756477590674081108882733572737747856959734886376343010069295588805380336 2404487242457227724144530905999464231522889773799449690186494121940830389777 prime_2404487242457227724144530905999464231522889773799449690186494121940830389777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 : Nat.Prime 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 :=
  ECPP.compact_sound 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 97384525062952056528710320059410040434598110847771664038417089624018548060505083501593281 31899424477931590639581247380609429423391722210302105387494294921748489081194349438584119 23056389042007211634306313985487987483666969571887362783340381622158436145950612538326651 5514712780091889265242926927468667012405618372206231916148125110127187753805519 prime_5514712780091889265242926927468667012405618372206231916148125110127187753805519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 : Nat.Prime 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 :=
  ECPP.compact_sound 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 10030773611696761771672379980494621131539898097577228721069764148281210938252783782888611032 7073101772098695213750056814005166296240883092800474134860450219728716251496126433494513677 26452036909771507372494827462161343243519336140078137360426951031443549009764747192451182361 4836174176677914781314382620759359069389528439899764097918889415913783825243549489 prime_4836174176677914781314382620759359069389528439899764097918889415913783825243549489 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 : Nat.Prime 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 :=
  ECPP.compact_sound 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 101167838933612872860489496986822565063757385269812138908080931093443214340878247624618611414 44643348336709745585061317710482113009631707080797152216338209752569365495382841044506571819 51802730395701058210007594208012477396918931096618160434373031324672800804305992484322134901 417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 prime_417848113340064258817447946192894577805949277041800313761083313790421737923490496061469 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 : Nat.Prime 518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 :=
  ECPP.compact_sound 518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 441482294126033952964254251642848887947746315282784771514602971647301342365488381296186931140 407731229779373817169790898307456409948177638679437699364665362130706138672010072370211603864 176070883100033298575623701203589661954533656383096160181718943430484991275263016321390068970 97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 prime_97384525062952056528710320059410040434598110847771664038417089624018550408783039061017281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 : Nat.Prime 738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 :=
  ECPP.compact_sound 738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 738458956771396318908587896555268839922164373728940459757115747851656052001609200040831470762791 466932258665229057530591093498873935747298062192230457308031640607598325980552068671618941915688 105524741212736287238063496334002395476174116358758476461555890701093081633235273055397404240557 35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 prime_35501937191782338278736618886744161463551094842384088080705782123827856873724051839852774329 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 : Nat.Prime 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 :=
  ECPP.compact_sound 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579992851583169 3055320848872461630113841211719768913039755396065945465688604909330767136104387580031454931872858704 1578507338017120339703508035809220480202347407551196216248089830903641004378836062059077858507686226 111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 prime_111335629799460121761909005263096760256395184850553010266649826193237737302486174814671225737 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 : Nat.Prime 12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 :=
  ECPP.compact_sound 12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 5013072792505340959341899878804768708577722782266198459352628185329624467317837668683285624520780056 2628340084617681896281618831654935845818717270012481302412515307775272538579439008862624217667729741 4580115344839553122514466609306571740533170324810024594147205624829299292303083911423601463755895417 518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 prime_518183057859967892789267613036120825152496547781957664292140302150345773258981291753441308371 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 : Nat.Prime 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 :=
  ECPP.compact_sound 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923229186713 572004909939701130615486360062444290577228208583110366155100919592106568978846143974690086813268658165 2317851614803734359851644511557903490736742963116154884309696645815556540275581311258314218146197725984 738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 prime_738866316835374024257066512270919488379425385858797111396848090432767575672905651796479765199321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 : Nat.Prime 31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 :=
  ECPP.compact_sound 31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 25397767966205863157653565830296368497370412404243534677458734468966124777964883820002249634055443255117 3569995085457636641216837095639430709629891986453043909647817308447042158096015229865144608235184938820 19741806589718878602416343264953720840099887629105318004936094488921801902454702398778197429886794611015 3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 prime_3114073266378644826571384974873802614571182514465177856910749499665109702998993294879265939923379714713 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629 : Nat.Prime 249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629 :=
  ECPP.compact_sound 249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629 249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954628 220635264870360830144088862286704432886587381052421286536834467922347723233333928105351925092545831621382 229455685520303820094152771466412497713376709955029260341659658820930146766516991860733478327391196673116 31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 prime_31140732663786448265713849748738026145711825144651787319479004793872481719173854582693873730581621130397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 : Nat.Prime 27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 :=
  ECPP.compact_sound 27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 23094162444365048488989545257136335138215794980152685825705357055920991053830277224224406192377492078310083 17793578928552188907806096602565269547928227448726792790324412319985033907220970610783374631310817548643638 17415758425020854731474367227583110333970582054490254624789228180252046090508905826480221151039337248704252 3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 prime_3869500542314061182828753764804380517416845414551887699144101423401182369456782433470579993002111169 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 : Nat.Prime 301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 :=
  ECPP.compact_sound 301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 23248331787048366457810196146596221639640744611140268518180331262744636502895629375733382551528684839974721 53417075468582164994619387595533591693923105706057456186216475180290636525659284559275432505556819966379687 246363810933283996074396366725125867008850841516030584406072450401842106539523210509110775806918357993648707 27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 prime_27374804803604079722289115481631178796748577386319816845314567917870526328108524245610513690637524276548049 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 : Nat.Prime 490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 :=
  ECPP.compact_sound 490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 0 166187565271433921051869401411487573424384251196341923042667030062554553930741709977630009435698194708720691139758 394940840362233126786372224352593757246745565325377913917506021750251003720861919850175118025208046300021703086724 301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 prime_301122852839644876945180270297942966764234351249517985274949469555197417318895054975659757530848262480202023 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 : Nat.Prime 153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 :=
  ECPP.compact_sound 153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 115493776490535759572000990249666244920653755303025229957792123323489347917273145197080716012566656193295122314140463085 71621677246156348939182397665515207788773968945633830884191265772171267649637730861684427091857029783898750908362486291 15310158143801947701499260315680495347724951531985880919148469356888768416454174274063476648349146618493502660159173403 490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 prime_490623378728720313390182501739952349007534963537405897141732837206463255831450532117793564651560785466678280593189 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 : Nat.Prime 13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 :=
  ECPP.compact_sound 13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 9118952939398178436168181300295684541547072447631609512900892309380502697708743181645599503006086440734324411690034953986943 10109278641003628946558515110786695014149920049263605255660201492136706742408322392789166644607799495394169547457422484475326 6123976064363879553962373347858760922027999477291497687466917403067333508894138336947092298158376264612039677554412875488456 153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 prime_153021506838458035983890800832677218036658094847608600071329777866353060829646941858601900595382488470569706560925927397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 : Nat.Prime 524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 :=
  ECPP.compact_sound 524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 0 205918122735374399910858242510433186769783897437559810216897335582400166164817768445461313970331584440535511225337479127184632193 484811789430904683549487754770275277163450998347518785035909028300150152154720265423967216114038806634142771323437843341427058365 13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 prime_13908124756547450890575834887682032347351854240699145660483163622739079075637159820281017624589497258258816102951357011650073 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 : Nat.Prime 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 :=
  ECPP.compact_sound 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718572022734317288521917 4110825340608793928108948276528168526582256330042027349707410691062216551905082618390199653099089626464593151855569885927060637508367633 3445148710027118218161749462325067860045366907314014638567865420053955589610937409576230157503260681929937520579176266964236648464637628 524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 prime_524113773325734139360459761907409706977607275206506605069647537944905403382913362119132895365959573272348996459621541505737802547 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 : Nat.Prime 52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 :=
  ECPP.compact_sound 52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 1 13293472449654343157619273512738831049641410552353967159393032025947097290594857668503232798897409015129483084685880811033490001205616206544423711637 32104556590304977982799180200801455478087096025831779321358463578872282033151458100253621972978803034028762645251267784793179059320345911671912940235 5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 prime_5621174726750924520991424434272207477944363697746404816058897087803177866874735286864455065252246203487047956139718574371012272847945917 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 : Nat.Prime 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 :=
  ECPP.compact_sound 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 41716803942039771535388441710465254703732576291212571517373058237530678707704233745202784556972691516150291174757691346146389644515807186822977600318 54861132951485790697260316225420745230451051484714109680548692815734571755707108926634252452004788094242509486942221438698355996595685679399242998930 99380383505564768709117853104676280948799086216781601743400442024035889002033847660254276336515624764760898019287972036389499663405587688071624884712 52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 prime_52252249824342854888292861571724533122474959281088943429499541917290889960585189354615711936531312333275474633549022310859445786591638486632234199353 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 : Nat.Prime 19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 :=
  ECPP.compact_sound 19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 6739417143145792836545166784920062996059949157788023606753602482292475628416619106258457262562768223913873104618386100322304000 79178242003727641733106413403240781912824199731696777880461877080055048975575481465901017582067490618626687436099099503303686302220314777860204243274533533441 2488949800427083002271776125715055703903290207381801868720918804318732197805194256388199523524249742265462590260318737291027853593745334513870660101869969651291 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 prime_104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 (by decide +kernel)

private theorem case_607_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 607 ∣ p - 1 → 4 * 607 ∣ q - 1 →
      p * q ∣ 2 ^ 607 + 2 ^ ((607 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (7889023609, 1), (695864724733, 1), (19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_7889023609
    · exact prime_695864724733
    · exact prime_19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_619_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 619 ∣ p - 1 → 4 * 619 ∣ q - 1 →
      p * q ∣ 2 ^ 619 - 2 ^ ((619 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (114519953, 1), (1219416313117078333, 1), (255320754650506021612832628610018497830593052490577162112797, 1), (12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_114519953
    · exact prime_1219416313117078333
    · exact prime_255320754650506021612832628610018497830593052490577162112797
    · exact prime_12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_631_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 631 ∣ p - 1 → 4 * 631 ∣ q - 1 →
      p * q ∣ 2 ^ 631 - 2 ^ ((631 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(10523982032237, 1), (3398821468769513009149820053450777920375320076485292879863194644227656481, 1), (249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_10523982032237
    · exact prime_3398821468769513009149820053450777920375320076485292879863194644227656481
    · exact prime_249125861310291586125710797989904209165694601157214329912105231226398795497035739722559861675447895954629
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_607_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_619_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_631_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

theorem omaChildProof2 : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3.window

end

section

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

open OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_383 : Nat.Prime 383 := by
  norm_num

private theorem prime_607 : Nat.Prime 607 := by
  norm_num

private theorem prime_613 : Nat.Prime 613 := by
  norm_num

private theorem prime_619 : Nat.Prime 619 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_661 : Nat.Prime 661 := by
  norm_num

private theorem prime_683 : Nat.Prime 683 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_919 : Nat.Prime 919 := by
  norm_num

private theorem prime_953 : Nat.Prime 953 := by
  norm_num

private theorem prime_1277 : Nat.Prime 1277 := by
  norm_num

private theorem prime_1549 : Nat.Prime 1549 := by
  norm_num

private theorem prime_1669 : Nat.Prime 1669 := by
  norm_num

private theorem prime_1747 : Nat.Prime 1747 := by
  norm_num

private theorem prime_2477 : Nat.Prime 2477 := by
  norm_num

private theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

private theorem prime_6661 : Nat.Prime 6661 := by
  norm_num

private theorem prime_7487 : Nat.Prime 7487 := by
  norm_num

private theorem prime_8941 : Nat.Prime 8941 := by
  norm_num

private theorem prime_17471 : Nat.Prime 17471 := by
  apply pocklington_prime 15 17471 2 10 [(1747, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1747
  · decide +kernel
  · decide +kernel

private theorem prime_31729 : Nat.Prime 31729 := by
  apply pocklington_prime 15 31729 2 48 [(661, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_661
  · decide +kernel
  · decide +kernel

private theorem prime_45329 : Nat.Prime 45329 := by
  apply pocklington_prime 16 45329 2 16 [(2833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2833
  · decide +kernel
  · decide +kernel

private theorem prime_47189 : Nat.Prime 47189 := by
  apply pocklington_prime 16 47189 2 188 [(251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_251
  · decide +kernel
  · decide +kernel

private theorem prime_103993 : Nat.Prime 103993 := by
  apply pocklington_prime 17 103993 2 168 [(619, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_619
  · decide +kernel
  · decide +kernel

private theorem prime_141233 : Nat.Prime 141233 := by
  apply pocklington_prime 18 141233 3 91 [(97, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_284741 : Nat.Prime 284741 := by
  apply pocklington_prime 19 284741 2 460 [(619, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_619
  · decide +kernel
  · decide +kernel

private theorem prime_315593 : Nat.Prime 315593 := by
  apply pocklington_prime 19 315593 2 8 [(383, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_383
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_328121 : Nat.Prime 328121 := by
  apply pocklington_prime 19 328121 2 520 [(631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_631
  · decide +kernel
  · decide +kernel

private theorem prime_446951 : Nat.Prime 446951 := by
  apply pocklington_prime 19 446951 2 350 [(1277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1277
  · decide +kernel
  · decide +kernel

private theorem prime_631187 : Nat.Prime 631187 := by
  apply pocklington_prime 20 631187 2 2 [(315593, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_315593
  · decide +kernel
  · decide +kernel

private theorem prime_651193 : Nat.Prime 651193 := by
  apply pocklington_prime 20 651193 3 24 [(631, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_631
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_698039 : Nat.Prime 698039 := by
  apply pocklington_prime 20 698039 2 22 [(31729, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_31729
  · decide +kernel
  · decide +kernel

private theorem prime_893903 : Nat.Prime 893903 := by
  apply pocklington_prime 20 893903 2 2 [(446951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_446951
  · decide +kernel
  · decide +kernel

private theorem prime_1251329 : Nat.Prime 1251329 := by
  apply pocklington_prime 21 1251329 3 611 [(2, 11)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_1518709 : Nat.Prime 1518709 := by
  apply pocklington_prime 21 1518709 2 228 [(6661, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6661
  · decide +kernel
  · decide +kernel

private theorem prime_5240951 : Nat.Prime 5240951 := by
  apply pocklington_prime 23 5240951 2 286 [(733, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_733
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_17458241 : Nat.Prime 17458241 := by
  apply pocklington_prime 25 17458241 3 320 [(613, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_613
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_49359683 : Nat.Prime 49359683 := by
  apply pocklington_prime 26 49359683 2 1102 [(953, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_953
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_326682253 : Nat.Prime 326682253 := by
  apply pocklington_prime 29 326682253 2 468 [(698039, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_698039
  · decide +kernel
  · decide +kernel

private theorem prime_607235609 : Nat.Prime 607235609 := by
  apply pocklington_prime 30 607235609 2 4088 [(1669, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1669
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_763895533 : Nat.Prime 763895533 := by
  apply pocklington_prime 30 763895533 2 16188 [(47189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_47189
  · decide +kernel
  · decide +kernel

private theorem prime_1561956937 : Nat.Prime 1561956937 := by
  apply pocklington_prime 31 1561956937 2 696 [(8941, 1), (251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_8941
    · exact prime_251
  · decide +kernel
  · decide +kernel

private theorem prime_1745639881 : Nat.Prime 1745639881 := by
  apply pocklington_prime 31 1745639881 2 12360 [(141233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_141233
  · decide +kernel
  · decide +kernel

private theorem prime_3553897177 : Nat.Prime 3553897177 := by
  apply pocklington_prime 32 3553897177 2 72 [(49359683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_49359683
  · decide +kernel
  · decide +kernel

private theorem prime_17593685741 : Nat.Prime 17593685741 := by
  apply pocklington_prime 35 17593685741 2 14060 [(1251329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1251329
  · decide +kernel
  · decide +kernel

private theorem prime_143142470243 : Nat.Prime 143142470243 := by
  apply pocklington_prime 38 143142470243 2 82 [(1745639881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1745639881
  · decide +kernel
  · decide +kernel

private theorem prime_319850745931 : Nat.Prime 319850745931 := by
  apply pocklington_prime 39 319850745931 2 90 [(3553897177, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3553897177
  · decide +kernel
  · decide +kernel

private theorem prime_618590811011 : Nat.Prime 618590811011 := by
  apply pocklington_prime 40 618590811011 2 8810 [(45329, 1), (1549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_45329
    · exact prime_1549
  · decide +kernel
  · decide +kernel

private theorem prime_1237181622023 : Nat.Prime 1237181622023 := by
  apply pocklington_prime 41 1237181622023 2 2 [(618590811011, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_618590811011
  · decide +kernel
  · decide +kernel

private theorem prime_2003994583403 : Nat.Prime 2003994583403 := by
  apply pocklington_prime 41 2003994583403 2 14 [(143142470243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_143142470243
  · decide +kernel
  · decide +kernel

private theorem prime_5601953783117 : Nat.Prime 5601953783117 := by
  apply pocklington_prime 43 5601953783117 2 508 [(631187, 1), (17471, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_631187
    · exact prime_17471
  · decide +kernel
  · decide +kernel

private theorem prime_6391568743817 : Nat.Prime 6391568743817 := by
  apply pocklington_prime 43 6391568743817 3 42008 [(683, 1), (607, 1), (367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_683
    · exact prime_607
    · exact prime_367
  · decide +kernel
  · decide +kernel

private theorem prime_7423089732139 : Nat.Prime 7423089732139 := by
  apply pocklington_prime 43 7423089732139 2 6 [(1237181622023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1237181622023
  · decide +kernel
  · decide +kernel

private theorem prime_64917013069133 : Nat.Prime 64917013069133 := by
  apply pocklington_prime 46 64917013069133 2 351764 [(157, 2), (7487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_7487
  · decide +kernel
  · decide +kernel

private theorem prime_2366069394177173 : Nat.Prime 2366069394177173 := by
  apply pocklington_prime 52 2366069394177173 3 7242724 [(326682253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_326682253
  · decide +kernel
  · decide +kernel

private theorem prime_2546217853022803 : Nat.Prime 2546217853022803 := by
  apply pocklington_prime 52 2546217853022803 2 1630146 [(1561956937, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1561956937
  · decide +kernel
  · decide +kernel

private theorem prime_9918043278133553 : Nat.Prime 9918043278133553 := by
  apply pocklington_prime 54 9918043278133553 2 12073136 [(893903, 1), (919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_893903
    · exact prime_919
  · decide +kernel
  · decide +kernel

private theorem prime_12649211642278187 : Nat.Prime 12649211642278187 := by
  apply pocklington_prime 54 12649211642278187 2 2258 [(5601953783117, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5601953783117
  · decide +kernel
  · decide +kernel

private theorem prime_18201416023204829 : Nat.Prime 18201416023204829 := by
  apply pocklington_prime 55 18201416023204829 3 2452 [(7423089732139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7423089732139
  · decide +kernel
  · decide +kernel

private theorem prime_61109228472547273 : Nat.Prime 61109228472547273 := by
  apply pocklington_prime 56 61109228472547273 2 24 [(2546217853022803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2546217853022803
  · decide +kernel
  · decide +kernel

private theorem prime_277671279398657939 : Nat.Prime 277671279398657939 := by
  apply pocklington_prime 58 277671279398657939 2 363493786 [(763895533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_763895533
  · decide +kernel
  · decide +kernel

private theorem prime_1130854367664296861 : Nat.Prime 1130854367664296861 := by
  apply pocklington_prime 60 1130854367664296861 2 17420 [(64917013069133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_64917013069133
  · decide +kernel
  · decide +kernel

private theorem prime_13883563969932896951 : Nat.Prime 13883563969932896951 := by
  apply pocklington_prime 64 13883563969932896951 2 50 [(277671279398657939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_277671279398657939
  · decide +kernel
  · decide +kernel

private theorem prime_228670732944271895567 : Nat.Prime 228670732944271895567 := by
  apply pocklington_prime 68 228670732944271895567 2 3742 [(61109228472547273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_61109228472547273
  · decide +kernel
  · decide +kernel

private theorem prime_944082349955436992669 : Nat.Prime 944082349955436992669 := by
  apply pocklington_prime 70 944082349955436992669 2 68 [(13883563969932896951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_13883563969932896951
  · decide +kernel
  · decide +kernel

private theorem prime_1888164699910873985339 : Nat.Prime 1888164699910873985339 := by
  apply pocklington_prime 71 1888164699910873985339 2 2 [(944082349955436992669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_944082349955436992669
  · decide +kernel
  · decide +kernel

private theorem prime_22061405182131487143329 : Nat.Prime 22061405182131487143329 := by
  apply pocklington_prime 75 22061405182131487143329 3 11008714976 [(2003994583403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2003994583403
  · decide +kernel
  · decide +kernel

private theorem prime_52574875485906530523839 : Nat.Prime 52574875485906530523839 := by
  apply pocklington_prime 76 52574875485906530523839 2 57009398 [(607235609, 1), (1518709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_607235609
    · exact prime_1518709
  · decide +kernel
  · decide +kernel

private theorem prime_74972134207564643096321 : Nat.Prime 74972134207564643096321 := by
  apply pocklington_prime 76 74972134207564643096321 2 234397246720 [(319850745931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_319850745931
  · decide +kernel
  · decide +kernel

private theorem prime_1102609612271103591049519 : Nat.Prime 1102609612271103591049519 := by
  apply pocklington_prime 80 1102609612271103591049519 2 11957898 [(17593685741, 1), (5240951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17593685741
    · exact prime_5240951
  · decide +kernel
  · decide +kernel

private theorem prime_3514735575983823378579684829 : Nat.Prime 3514735575983823378579684829 := by
  apply pocklington_prime 92 3514735575983823378579684829 3 66852 [(52574875485906530523839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_52574875485906530523839
  · decide +kernel
  · decide +kernel

private theorem prime_12261301833398564613112983301 : Nat.Prime 12261301833398564613112983301 := by
  apply pocklington_prime 94 12261301833398564613112983301 2 53619900 [(228670732944271895567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_228670732944271895567
  · decide +kernel
  · decide +kernel

private theorem prime_26075875493768154586109097631 : Nat.Prime 26075875493768154586109097631 := by
  apply pocklington_prime 95 26075875493768154586109097631 2 13810170 [(1888164699910873985339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1888164699910873985339
  · decide +kernel
  · decide +kernel

private theorem prime_63095057790153977730058936543 : Nat.Prime 63095057790153977730058936543 := by
  apply pocklington_prime 96 63095057790153977730058936543 2 55794149622 [(1130854367664296861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1130854367664296861
  · decide +kernel
  · decide +kernel

private theorem prime_324109557879556474691230572769 : Nat.Prime 324109557879556474691230572769 := by
  apply pocklington_prime 99 324109557879556474691230572769 2 25622905762464 [(12649211642278187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12649211642278187
  · decide +kernel
  · decide +kernel

private theorem prime_478378432621123177908381690793 : Nat.Prime 478378432621123177908381690793 := by
  apply pocklington_prime 99 478378432621123177908381690793 2 48233146317864 [(9918043278133553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9918043278133553
  · decide +kernel
  · decide +kernel

private theorem prime_15259726204085277941412517827110059 : Nat.Prime 15259726204085277941412517827110059 := by
  apply pocklington_prime 114 15259726204085277941412517827110059 2 47082 [(324109557879556474691230572769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_324109557879556474691230572769
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_125700223182136014015004060153767821 : Nat.Prime 125700223182136014015004060153767821 :=
  ECPP.compact_sound 125700223182136014015004060153767821 1 49975292500326811761918985250811015 122997113994213141469796934565202281 74972134207564643096321 prime_74972134207564643096321 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8934625191464590236848250329432415281 : Nat.Prime 8934625191464590236848250329432415281 :=
  ECPP.compact_sound 8934625191464590236848250329432415281 1914418424769964358950855950938070932 7020276724978936704124072790071873775 2467800271478538862277616092142757688 478378432621123177908381690793 prime_478378432621123177908381690793 (by decide +kernel)

private theorem prime_15611941650451428178747476398487086923 : Nat.Prime 15611941650451428178747476398487086923 := by
  apply pocklington_prime 124 15611941650451428178747476398487086923 2 247435254 [(63095057790153977730058936543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_63095057790153977730058936543
  · decide +kernel
  · decide +kernel

private theorem prime_23976607462796037392994465734063240923 : Nat.Prime 23976607462796037392994465734063240923 := by
  apply pocklington_prime 125 23976607462796037392994465734063240923 2 919493862 [(26075875493768154586109097631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_26075875493768154586109097631
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2280045643161707961300003580011036179865373 : Nat.Prime 2280045643161707961300003580011036179865373 :=
  ECPP.compact_sound 2280045643161707961300003580011036179865373 0 1038731938837397126723339637344340073915859 522416163059995987238529879309810900900424 12261301833398564613112983301 prime_12261301833398564613112983301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9077114249849226866961086634987051454347721 : Nat.Prime 9077114249849226866961086634987051454347721 :=
  ECPP.compact_sound 9077114249849226866961086634987051454347721 0 5583257548621048246109285972703849626260896 1320311468753190539967506262220918222635069 1102609612271103591049519 prime_1102609612271103591049519 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_378335509339194578390873024416804837578005227 : Nat.Prime 378335509339194578390873024416804837578005227 :=
  ECPP.compact_sound 378335509339194578390873024416804837578005227 0 9539348141851956922324591180609299372647083 348468110917157885230596596463667964030995748 15259726204085277941412517827110059 prime_15259726204085277941412517827110059 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_676192011120191789829720548357749284707368349 : Nat.Prime 676192011120191789829720548357749284707368349 :=
  ECPP.compact_sound 676192011120191789829720548357749284707368349 672485281816437748343077835372792601409371602 362441103346172655617374042772070283136584403 261169003588372189577049430055013532664318374 125700223182136014015004060153767821 prime_125700223182136014015004060153767821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9478762725119130693420244224963028166940828757909 : Nat.Prime 9478762725119130693420244224963028166940828757909 :=
  ECPP.compact_sound 9478762725119130693420244224963028166940828757909 0 9119977743807510556691261073571220705822669247410 1486628825366954436605922120443405671112591848233 15611941650451428178747476398487086923 prime_15611941650451428178747476398487086923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1903080269967211861769654524260131317757992079210269 : Nat.Prime 1903080269967211861769654524260131317757992079210269 :=
  ECPP.compact_sound 1903080269967211861769654524260131317757992079210269 873049451839314018824195255800509312616467370137993 1172246874737099992013392619413000758784252177657067 1493825571593036758439222389622171397886156659508052 9077114249849226866961086634987051454347721 prime_9077114249849226866961086634987051454347721 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5146968159739687966527192489855797859822579298700173 : Nat.Prime 5146968159739687966527192489855797859822579298700173 :=
  ECPP.compact_sound 5146968159739687966527192489855797859822579298700173 0 1477202963160310346171964216609873482708348137646066 1061529344200722628870980225100799874390249672430329 9478762725119130693420244224963028166940828757909 prime_9478762725119130693420244224963028166940828757909 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20243600651080765008240780023580526984749037837072577 : Nat.Prime 20243600651080765008240780023580526984749037837072577 :=
  ECPP.compact_sound 20243600651080765008240780023580526984749037837072577 1 11092348230927265631616266041397006986495448448732472 14731716924012336418078703096193739219226805591916510 8934625191464590236848250329432415281 prime_8934625191464590236848250329432415281 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3724672582751643097721782364063541271745392513530851257 : Nat.Prime 3724672582751643097721782364063541271745392513530851257 :=
  ECPP.compact_sound 3724672582751643097721782364063541271745392513530851257 0 2025827558904465538849969414941107028621108857894193856 441551179341544768285370787629997282643855949517613262 23976607462796037392994465734063240923 prime_23976607462796037392994465734063240923 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17373523880209118260267246322289604570093722329026516309 : Nat.Prime 17373523880209118260267246322289604570093722329026516309 :=
  ECPP.compact_sound 17373523880209118260267246322289604570093722329026516309 17373523880209118260267246322289604570093719976166675797 7502904501285533686918562405723568261958857263403485682 14411371098735005610622775555380767669931583789090046554 378335509339194578390873024416804837578005227 prime_378335509339194578390873024416804837578005227 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29515169749275755382015057274509405444270210392356518611 : Nat.Prime 29515169749275755382015057274509405444270210392356518611 :=
  ECPP.compact_sound 29515169749275755382015057274509405444270210392356518611 29515169749275755382015057274509405444270210392205990611 391795735309156068944350685256545166062036297720854226 17682044035289867533755801364391134094781764478038893659 20243600651080765008240780023580526984749037837072577 prime_20243600651080765008240780023580526984749037837072577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_95852443957438559841752189408254267161471275651599198057 : Nat.Prime 95852443957438559841752189408254267161471275651599198057 :=
  ECPP.compact_sound 95852443957438559841752189408254267161471275651599198057 0 17010750624529802156655694201568526740028196790854851542 77201408495389612585944479530415883912248604462374172795 1903080269967211861769654524260131317757992079210269 prime_1903080269967211861769654524260131317757992079210269 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3067278206638033914936070060979964425377932183065846430361 : Nat.Prime 3067278206638033914936070060979964425377932183065846430361 :=
  ECPP.compact_sound 3067278206638033914936070060979964425377932183065846430361 1 566788881489629588698521879277794896419425012644476828118 1075868182669637400810495255575355575879191515821819425273 95852443957438559841752189408254267161471275651599198057 prime_95852443957438559841752189408254267161471275651599198057 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3318664361596237890633278866044662502588513448137458402509 : Nat.Prime 3318664361596237890633278866044662502588513448137458402509 :=
  ECPP.compact_sound 3318664361596237890633278866044662502588513448137458402509 2545694849895330689544727481480442946616805165475881334260 3166738449212710647525860729635832636900636119557648211668 941898684631704497062049994082797094557636079081348262874 676192011120191789829720548357749284707368349 prime_676192011120191789829720548357749284707368349 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23316450368025285791738357599244217344774950871225789430449 : Nat.Prime 23316450368025285791738357599244217344774950871225789430449 :=
  ECPP.compact_sound 23316450368025285791738357599244217344774950871225789430449 21827458270337583720763714202038541034331698352088688979708 10387871253390976972536001953950239586598862309764948850402 15260416993312031609545489114233646467399651840196288775014 3724672582751643097721782364063541271745392513530851257 prime_3724672582751643097721782364063541271745392513530851257 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11028681024075960179492243144447818610618031733896965547782587 : Nat.Prime 11028681024075960179492243144447818610618031733896965547782587 :=
  ECPP.compact_sound 11028681024075960179492243144447818610618031733896965547782587 459644648325383990625945783721789861290863595981280118043068 2966935431679055695597911657993225996737520893202562760523381 5877974113898087939515677779732171539368134984197504304206544 23316450368025285791738357599244217344774950871225789430449 prime_23316450368025285791738357599244217344774950871225789430449 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_163494662167258458320615844550899145631598373489879170728087167577 : Nat.Prime 163494662167258458320615844550899145631598373489879170728087167577 :=
  ECPP.compact_sound 163494662167258458320615844550899145631598373489879170728087167577 122072751932996992896484509007373038477769208543603519204864129304 32406003798397876121887993393067798787210093776432940119873148445 90437485534823598619201710650478480586049769206058126318719078013 29515169749275755382015057274509405444270210392356518611 prime_29515169749275755382015057274509405444270210392356518611 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1365692599892350224986703960820118463358370505289190964191363182879 : Nat.Prime 1365692599892350224986703960820118463358370505289190964191363182879 :=
  ECPP.compact_sound 1365692599892350224986703960820118463358370505289190964191363182879 0 1177828092885333574493170225575221567703074295072583297344401598257 1066064914751004134621178534597581194685894339859567838904914370706 11028681024075960179492243144447818610618031733896965547782587 prime_11028681024075960179492243144447818610618031733896965547782587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_897598530066714904370876645025860711224363813208358168060198012721981 : Nat.Prime 897598530066714904370876645025860711224363813208358168060198012721981 :=
  ECPP.compact_sound 897598530066714904370876645025860711224363813208358168060198012721981 0 773468233952454708907022948674688393748282755753445206025632110959161 443464455468443724256723204363698567576242168878829389699544009985455 17373523880209118260267246322289604570093722329026516309 prime_17373523880209118260267246322289604570093722329026516309 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_907893227888614243878335664896711243531119585004299646853951295338001 : Nat.Prime 907893227888614243878335664896711243531119585004299646853951295338001 :=
  ECPP.compact_sound 907893227888614243878335664896711243531119585004299646853951295338001 907893227888614243878335664896711243531119585004299646853951243670126 301371538065092876198834457139285307306208186391428160130930162722155 817544964398134609076629290135714568112250099834433864170779242583321 3318664361596237890633278866044662502588513448137458402509 prime_3318664361596237890633278866044662502588513448137458402509 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3631543436059144876217519139164571934954374482004613570702005111328561 : Nat.Prime 3631543436059144876217519139164571934954374482004613570702005111328561 :=
  ECPP.compact_sound 3631543436059144876217519139164571934954374482004613570702005111328561 2222193620573627885980345267172022287582308198657237533327038954226056 3139523114269840338423395986665135267861191877944411931996414167294418 2920058322057960057371338267073107751897527724453950054257168361075213 163494662167258458320615844550899145631598373489879170728087167577 prime_163494662167258458320615844550899145631598373489879170728087167577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_381479375278353834357622574135990803170190059914445259531378960535574059 : Nat.Prime 381479375278353834357622574135990803170190059914445259531378960535574059 :=
  ECPP.compact_sound 381479375278353834357622574135990803170190059914445259531378960535574059 381479375278353834357622574135990803170190059914445259531376607675733547 13313427936488182238571566766806697079311861894937834630318879331241256 261666477788380381978514368401203601713751698855101449973063756763974211 897598530066714904370876645025860711224363813208358168060198012721981 prime_897598530066714904370876645025860711224363813208358168060198012721981 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4908446698813895082426512599215274325713864466991618161000251960389325609 : Nat.Prime 4908446698813895082426512599215274325713864466991618161000251960389325609 :=
  ECPP.compact_sound 4908446698813895082426512599215274325713864466991618161000251960389325609 0 4669219123249704747836260705456088130110139181079390743028056974415822653 3643711215823495121747309323456256628409675749261849622463977658834676353 1365692599892350224986703960820118463358370505289190964191363182879 prime_1365692599892350224986703960820118463358370505289190964191363182879 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34906395507400500550202793965649865436071825686485540467516730211795271433 : Nat.Prime 34906395507400500550202793965649865436071825686485540467516730211795271433 :=
  ECPP.compact_sound 34906395507400500550202793965649865436071825686485540467516730211795271433 9989545966480288540712298648322593325057143885448724631118383430521002731 30699711079074439247194299983855567094182702515982032573493402219110821765 1124314258077469717872907210685494636673444979021879751472951415430194136 3631543436059144876217519139164571934954374482004613570702005111328561 prime_3631543436059144876217519139164571934954374482004613570702005111328561 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_490844669881389508242651259921527432586127648433610150011316906368960242117 : Nat.Prime 490844669881389508242651259921527432586127648433610150011316906368960242117 :=
  ECPP.compact_sound 490844669881389508242651259921527432586127648433610150011316906368960242117 1 312892756011763260825694063849681117212473081358893178505983535827393417970 461300096760795609564005354830140743177280578560000765554845856556260666744 4908446698813895082426512599215274325713864466991618161000251960389325609 prime_4908446698813895082426512599215274325713864466991618161000251960389325609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_197290947407827629109746191493853039444999666829264226937986805166714517850459 : Nat.Prime 197290947407827629109746191493853039444999666829264226937986805166714517850459 :=
  ECPP.compact_sound 197290947407827629109746191493853039444999666829264226937986805166714517850459 197290947407827629109746191493853039444999666829264226937986805166711126755675 162189808157963138727859113259750455407660903057940833752944536699691887004302 106119418917386480044439453859871272937620244783885151323279543045080770208132 34906395507400500550202793965649865436071825686485540467516730211795271433 prime_34906395507400500550202793965649865436071825686485540467516730211795271433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9890668962429638681502404656237532262526779202262705131169713260789051631187228777 : Nat.Prime 9890668962429638681502404656237532262526779202262705131169713260789051631187228777 :=
  ECPP.compact_sound 9890668962429638681502404656237532262526779202262705131169713260789051631187228777 7984493418805291532012689743072847733728695942761315011538954638482649599980609663 6278706480974567277975608281271661365142339291165401328776199706060225504412681889 1286584542795466335430522265664709532089930989752478329702700921905029254217679109 381479375278353834357622574135990803170190059914445259531378960535574059 prime_381479375278353834357622574135990803170190059914445259531378960535574059 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_255374049568256702368313473998868749585207618860762420180955556932606007909974473377 : Nat.Prime 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 :=
  ECPP.compact_sound 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 1 75604503708339561269291323778678105559896718712020477756565073747787423449349424953 27712361970189500313481511033728307455426436565786956624426005626754756915447907787 907893227888614243878335664896711243531119585004299646853951295338001 prime_907893227888614243878335664896711243531119585004299646853951295338001 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 : Nat.Prime 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 :=
  ECPP.compact_sound 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 0 1584278748867392613738374290027779127350537535719110763593367249445210155919735578451 756068233476599025765926838006701564217086910107995992089492480202037339031684317890 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 prime_255374049568256702368313473998868749585207618860762420180955556932606007909974473377 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 : Nat.Prime 68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 :=
  ECPP.compact_sound 68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 68694756285353822225106470268833371140482709231957853693276492573215346530701235080078 19284747360623522941581966037399321766701428513428820441345951120014930670297551678744 6564225428737941969176911640545258364198485883962945747520793280795223365134790021163 197290947407827629109746191493853039444999666829264226937986805166714517850459 prime_197290947407827629109746191493853039444999666829264226937986805166714517850459 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 : Nat.Prime 2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 :=
  ECPP.compact_sound 2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 1 2312357205074837209291754354705747738363926922052017213750555933967047253922148444790113 2452264205049157909602281587086819136221717496442367587426180296830433378784762031176154 490844669881389508242651259921527432586127648433610150011316906368960242117 prime_490844669881389508242651259921527432586127648433610150011316906368960242117 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 : Nat.Prime 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 :=
  ECPP.compact_sound 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 0 25877141435541281966167401197909398592547431515984183507256627424938354452405592384601853 23839202312659919460545899370116325546386824385261014929705713902764094050717872365737719 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 prime_2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 : Nat.Prime 178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 :=
  ECPP.compact_sound 178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 165715442341868776037837567110430884121685141505398266448984739795637819635177947081406289 14869825650007580616390170749939817331885307987243108074356580453506528190812589060451226 138386625246394519753442091956453268069489054437567044499899119857967261855728751895353078 9890668962429638681502404656237532262526779202262705131169713260789051631187228777 prime_9890668962429638681502404656237532262526779202262705131169713260789051631187228777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 : Nat.Prime 2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 :=
  ECPP.compact_sound 2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 2886024154494684929749503523537229903849810329921245040511733569538863900774321953249999113907 842267423471003078170121414952798116151421988416160200346208164798347426162398571046680635654 1524532556716236183386168615518381883389119306070103553247961005992781833537032956091280463061 178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 prime_178138642953810562912752516729660508848207538423631940605752272449831555648801341242572389 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 : Nat.Prime 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 :=
  ECPP.compact_sound 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287140739723 172042836418045136972086959036999537442998252571961686503850029617552075843035873510033431820982 173484697504993759411248614271089811392912824925010495856603259798469434499314158274120743856455 68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 prime_68694756285353822225106470268833371140482709231957853693276492573215346530701286747953 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 : Nat.Prime 3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 :=
  ECPP.compact_sound 3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 3224715217682341712472536485590360885661737926788939249575743012641371494237640711697618065756357534 1880840124417715794172836776201607847076117229100439134246572582150068396037377010353799846826835765 701561249187111326801094410661586999732074570055062998937753435658546467149715245325551881667351384 2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 prime_2886024154494684929749503523537229903849810329921245040511733569538863965776033935307094281907 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 : Nat.Prime 4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 :=
  ECPP.compact_sound 4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 0 682988538661646049489017682337068192071571368159185915944142003710481118490999186737289710063190087897 3586926001905342615082740852361506324126624486383075233398443030403588369029643431580204222691149299633 3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 prime_3558756384907395986874112794873758194437201117825931274371530395582260645056074142153039727482557401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 : Nat.Prime 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 :=
  ECPP.compact_sound 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 0 1576050629112062041242256926168712768006426750852086185071558744671400097935561229404217608304034895423 13330129395249426462193106484746371899234768562137408811304280041686327465447446558076353901277681952640 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 prime_35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 : Nat.Prime 26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 :=
  ECPP.compact_sound 26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 3391094784 10225174008817967227633368554534599611204732916452816129917683688322526927214015449509864236994843035731 22053000850779153857649643038243777904886239219673329984031364365610760043940416829582076563396656303039 183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 prime_183679101630624738368176831001038311809441368383363885987237735273752848259300614473287291267723 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 : Nat.Prime 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 :=
  ECPP.compact_sound 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 16497193927173012530954311019461572441529107385413866516207975775014093036247964181723353750699469966804 16381912374003480091211044424460313728112907855599765883897728549458126600234521182684848747033569896564 45905306826843995826299345666665069789557498783808415224389207560485572191226849659416906028788228186255 26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 prime_26821701140926025205269534220731123257698324978845133832027951880678517002044176657840366596804218042301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 : Nat.Prime 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 :=
  ECPP.compact_sound 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 0 443509321438130213882586286458345124746809210011444880831024831946471492482675824293206330474210179949524 1578354981531318386723752371744245139341835327345880681462633917259464495047889612156404612775136108217189 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 prime_17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 : Nat.Prime 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 :=
  ECPP.compact_sound 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509678215883252310474317 4833687404846739721280859295375827823351527636519145283794335978675803532075709167169119980346491575385995 41486267400731987387445783931824105670992288361523799235128624236485826890972106554899764733492679504508695 53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 prime_53643402281852050410539068441462246515396649957690280109515602376578914469765783571393382057201435656801 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 : Nat.Prime 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 :=
  ECPP.compact_sound 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 0 437612667757193700520671392381895916240470004491505136105113177063295720880124746237164241832544052121642663034 527408339538442696009416892480866112575692457066020619550378869174668826878244087061332022881599222696311500360 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 prime_1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 : Nat.Prime 15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 :=
  ECPP.compact_sound 15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 2314275136724662963715625881214609405986593075965930537529958737931039451588180993912853766932184711634865317704 33844809746076340299157528835591891730647277813498329689006938909584218571140754287228332157954350192956704152 12537720464704501011861126296321937077068417501386801906270231869691866988119392478612868490746103208972926689171 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 prime_592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 : Nat.Prime 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 :=
  ECPP.compact_sound 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452513335968 30616271210619147403830310231219117778988974363339897984763624558753217699106650951695908274440441714414564766633 31352279064390280775722990942754732463108559742125672584506293253913088098824112284225521550489308563690305124347 56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 prime_56486502602790209082297639068859745580712672405447865413687375468209095805083516832509680564161207869898317 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 : Nat.Prime 65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 :=
  ECPP.compact_sound 65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 0 41281948428875078279564641792140357873729677196531017589867873972449596138153047118861932839146563435140951318907510 6294637900143853146346966465668753155834974984771576621073464883417301557505715220802150700955090512733096997549911 4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 prime_4028512227715172257141495683797094276102911665378954119213949666705283391982273764466285330584437548063 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 : Nat.Prime 17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 :=
  ECPP.compact_sound 17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 1 8887503379330364787716625047958545851501680601115094094772957737138670847059084465447233533423792649573545106532309199836433 6479360384494498635672606117515395920864148615872625511259550018012808591644340671444126168306975479865089660321501343366466 65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 prime_65318903822157350351195954071409233816672970732924193648257952661287986412623257060856426218095661920505352013238777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 : Nat.Prime 912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 :=
  ECPP.compact_sound 912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 596881363827338970378045593827550468316186331487725447618739569599518099975169248114801860497064216458245943110178959376350631 134498711448215904340616358633220766421597608500895215163235373088466626750546769393898752214355275436002386731630535529695418 613084690002408713134913810546817554707162746804979420103756332570680534299761203753360618368673603007064361509983610718238453 17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 prime_17540968354943588857183397716094567009632394249476442855464832387088013539316462927638602663010734658364125021908601610960649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073 : Nat.Prime 1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073 :=
  ECPP.compact_sound 1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073 0 504246846947400230696862800982567349989891160672819705672692239018169898000792567093665773618023395649943178047946552683707573 1608077134963826086760550290784537170223975049428147435860249699175867568635251666290102614978975600857395429523417699484345735 79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 prime_79340489663858305355322605455007847764704373959312828176589939272789732624607582345936324015535548513452565003843 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 : Nat.Prime 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 :=
  ECPP.compact_sound 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583104876296730492302565277 235275185235262093455772379536993295304536510727851391507429297720859365189980037226233047245643552284474334053880446184480169253268 18863637452018240545735532348905496719616527100971018997236661100049742655219697893301566952418113933956771156637346849638071684966 912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 prime_912130354457066620573536681236917484500884500972775028484171285658538628673210393394013612428957576192748475688481937694504633 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 : Nat.Prime 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 :=
  ECPP.compact_sound 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791469562168 1247537570958445077004641692223878097413154151659185497521115361091952230573618184527085542934179759399313912895498145285010428019248 3786028758955985754727173336234325041494210998184195480064822931876129869826316506070744932850198642898573435351400122732939449243083 361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 prime_361853969307726270247589457423541246028799393034412499875041043246517913083929796044476940592659415975078583169878008712549397733277 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 : Nat.Prime 4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 :=
  ECPP.compact_sound 4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 1172226672631674076827690438492090820044733889452679372273701590349779277486572293017374645184711318262945891104423033859342768166720975158 3049476947155698860459495702302031936134167498918093351632069941749607371702743834943963488717343734170821793321578563084956986451668943737 371983765140771049934988000109344446754579771421029356335388898907211126570371110725676320949049213628460422716497433701310001298611028116 5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 prime_5789663508923620323961431318776659936460790288550599998000656691946826795186162566547418868573206367105966252557119918435791521230043 (by decide +kernel)

private theorem case_607_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 607 ∣ p - 1 → 4 * 607 ∣ q - 1 →
      p * q ∣ 2 ^ 607 - 2 ^ ((607 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(6391568743817, 1), (2366069394177173, 1), (2280045643161707961300003580011036179865373, 1), (15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_6391568743817
    · exact prime_2366069394177173
    · exact prime_2280045643161707961300003580011036179865373
    · exact prime_15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_613_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 613 ∣ p - 1 → 4 * 613 ∣ q - 1 →
      p * q ∣ 2 ^ 613 + 2 ^ ((613 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(17458241, 1), (18201416023204829, 1), (22061405182131487143329, 1), (4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_17458241
    · exact prime_18201416023204829
    · exact prime_22061405182131487143329
    · exact prime_4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_619_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 619 ∣ p - 1 → 4 * 619 ∣ q - 1 →
      p * q ∣ 2 ^ 619 + 2 ^ ((619 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(2477, 1), (103993, 1), (284741, 1), (3514735575983823378579684829, 1), (3067278206638033914936070060979964425377932183065846430361, 1), (2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2477
    · exact prime_103993
    · exact prime_284741
    · exact prime_3514735575983823378579684829
    · exact prime_3067278206638033914936070060979964425377932183065846430361
    · exact prime_2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_631_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 631 ∣ p - 1 → 4 * 631 ∣ q - 1 →
      p * q ∣ 2 ^ 631 + 2 ^ ((631 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (328121, 1), (651193, 1), (5146968159739687966527192489855797859822579298700173, 1), (1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_328121
    · exact prime_651193
    · exact prime_5146968159739687966527192489855797859822579298700173
    · exact prime_1620548481010275363898895155989794753810228737902130507523229809266829518746728119520681690865691068813478696823059270956957073
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_607_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_613_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_619_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_631_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4

theorem omaChildProof3 : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4.window

end

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2 _root_.omaChildProof3
