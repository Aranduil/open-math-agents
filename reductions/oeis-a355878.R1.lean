import OMAStatements.S_oeis_a355878

/-!
# Separating real and imaginary prime discriminants by quadratic excess

Source: https://oeis.org/A355878 and https://oeis.org/A002148
Credit: @winsid96

The bound of M. Le (Acta Arith. 68 (1994), 141–144, Theorem (a))
suggests the cutoff 4h² for a class number h. We allow larger
cutoffs for h ≤ 145, where the real bound has a finite refinement
to check. The value 53 uses 9h² since its listed imaginary minimum
22619 exceeds 7h². The largest cutoff at small h is 7 · 145².

For q ≡ 3 mod 8 the doubling permutation converts the weighted
Dirichlet sum into three times the imaginary class number on the
lower half. This leaves a descent question involving only primes
and Legendre symbols. It does not require every odd number to occur
on the imaginary side. The real occurrence question remains open.
-/

namespace OMA.R_oeis_a355878_R1

open Finset
open scoped Classical

section

/-- Multiplication by two permutes the residue system for odd q. -/
lemma twiceSum {q : ℕ} (hq : q % 8 = 3) (f : ℕ → ℤ) :
    (∑ i ∈ range q, f (2*i % q)) = ∑ i ∈ range q, f i := by
  let d (i : ℕ) := 2*i % q
  have pos : 0 < q := by omega
  have val (i : ℕ) (hi : i < q) :
      d i = if 2*i < q then 2*i else 2*i-q := by
    unfold d
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ 2*i), Nat.mod_eq_of_lt (by omega)]
  have inj : Set.InjOn d (range q) := by
    intro i hi j hj e
    rw [val i (mem_range.mp hi),val j (mem_range.mp hj)] at e
    split_ifs at e <;> omega
  have eq : (range q).image d = range q := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ pos)
    · exact (card_image_of_injOn inj).symm.le
  calc
    _ = ∑ i ∈ (range q).image d, f i := (sum_image inj).symm
    _ = _ := by rw [eq]

lemma symbolDouble {q : ℕ} [Fact q.Prime] (hq : q % 8 = 3) (i : ℕ) :
    legendreSym q ↑(2*i % q) = -legendreSym q i := by
  have two : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight,hq]
    decide
  rw [Int.natCast_emod,← legendreSym.mod, Nat.cast_mul,Nat.cast_ofNat,legendreSym.mul,two,neg_one_mul]

end

section

/-- The full weighted sum determines the quadratic excess below q/2.
The term at zero vanishes. -/
lemma excess {q : ℕ} [Fact q.Prime] (hq : q % 8 = 3) :
    3 * (∑ i ∈ range q, (i : ℤ) * legendreSym q i) =
      -(q : ℤ) * (∑ i ∈ range (q/2+1), legendreSym q i) := by
  let χ (i : ℕ) : ℤ := legendreSym q i
  have neg (i : ℕ) : χ (2*i % q) = -χ i := symbolDouble hq i
  have zero : ∑ i ∈ range q, χ i = 0 := by
    have h := twiceSum hq χ
    simp only [neg,sum_neg_distrib] at h
    omega
  have cut : (range q).filter (fun i => 2*i < q) = range (q/2+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have point (i : ℕ) (hi : i ∈ range q) :
      (↑(2*i % q) : ℤ) * χ (2*i % q) =
      (-2) * ((i : ℤ)*χ i) + (q : ℤ) * χ i -
        (q : ℤ) * (if 2*i < q then χ i else 0) := by
    rw [neg]
    have lt := mem_range.mp hi
    split
    · rw [Nat.mod_eq_of_lt (by omega : 2*i < q), Nat.cast_mul,Nat.cast_ofNat]
      ring
    · have le : q ≤ 2*i := by omega
      rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega : 2*i-q < q),
        Nat.cast_sub le, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have w := twiceSum hq (fun i => (i : ℤ) * χ i)
  rw [sum_congr rfl point, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← sum_filter, cut, zero, mul_zero, add_zero] at w
  change 3 * (∑ i ∈ range q, (i : ℤ) * χ i) =
    -(q : ℤ) * (∑ i ∈ range (q/2+1), χ i)
  rw [neg_mul]
  omega

lemma classIff {q h c : ℕ} [Fact q.Prime] (hq : q % 8 = 3)
    (formula : (∑ i ∈ range q, (i : ℤ) * legendreSym q i) = -(q : ℤ) * c) :
    c = h ↔ (∑ i ∈ range (q/2+1), legendreSym q i) = 3 * (h : ℤ) := by
  have e := excess hq
  rw [formula,mul_left_comm] at e
  have nz : -(q : ℤ) ≠ 0 := by omega
  have s := mul_left_cancel₀ nz e
  rw [← s]
  omega

end

section

/-- Strict separation follows from a uniform real bound and its finite
refinement. The primality conditions exclude equality. -/
lemma separate {p h : ℕ} (hp : p.Prime) (res : p % 4 = 1) (hi : 1 < h)
    (le : 4 * h^2 ≤ p)
    (strong : p ≤ 147175 → 1 < h →
      7 * h^2 ≤ p ∧ (h = 53 → 9 * h^2 ≤ p)) :
    (if 145 < h then 4 else if h = 53 then 9 else 7) * h^2 < p := by
  have small : h ≤ 145 → h^2 ≤ 21025 := fun e => Nat.pow_le_pow_left e 2
  have strict (a : ℕ) (ha : 1 < a) (lb : a * h^2 ≤ p) : a * h^2 < p := by
    apply lt_of_le_of_ne lb
    intro eq
    have h2 : 1 < h^2 := one_lt_pow₀ hi (by decide)
    exact (Nat.not_prime_mul ha.ne' h2.ne') (eq.symm ▸ hp)
  split_ifs with hbig h53
  · omega
  · subst h
    apply strict 9 (by decide)
    by_cases size : p ≤ 147175
    · exact (strong size hi).2 rfl
    · omega
  · apply strict 7 (by decide)
    by_cases size : p ≤ 147175
    · exact (strong size hi).1
    · have := small (by omega)
      omega

/-- Reduce comparison of the two least witnesses to descent for the
quadratic excess. An empty imaginary set gives zero automatically. -/
lemma comparison (hReal hImag : ℕ → ℕ)
    (existsReal : ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ hReal p = 2*n+1)
    (realBound : ∀ p : ℕ, p.Prime → p % 4 = 1 →
        4 * (hReal p)^2 ≤ p ∧
        (p ≤ 147175 → 1 < hReal p →
          7 * (hReal p)^2 ≤ p ∧ (hReal p = 53 → 9 * (hReal p)^2 ≤ p)))
    (dirichlet : hImag 3 = 1 ∧
      ∀ (q : ℕ) [Fact q.Prime], 3 < q → q % 8 = 3 →
        (∑ i ∈ range q, (i : ℤ) * legendreSym q i) = -(q : ℤ) * (hImag q : ℤ))
    (descent : ∀ n : ℕ, 0 < n →
        let h := 2*n+1
        let B := (if 145 < h then 4 else if h = 53 then 9 else 7) * h^2
        ∀ (q : ℕ) [Fact q.Prime], 3 < q → q % 8 = 3 → B < q →
          (∑ i ∈ range (q/2+1), legendreSym q i) = 3 * (h : ℤ) →
          ∃ (r : ℕ) (_prime : Fact r.Prime), 3 < r ∧ r < q ∧ r % 8 = 3 ∧
            (∑ i ∈ range (r/2+1), legendreSym r i) = 3 * (h : ℤ)) :
    ∀ n : ℕ,
      sInf {q : ℕ | q.Prime ∧ q % 8 = 3 ∧ hImag q = 2*n+1} <
      sInf {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ hReal p = 2*n+1} := by
  intro n
  let A := {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ hReal p = 2*n+1}
  let I := {q : ℕ | q.Prime ∧ q % 8 = 3 ∧ hImag q = 2*n+1}
  change sInf I < sInf A
  let p := sInf A
  let q := sInf I
  obtain ⟨hp,res,e⟩ : p.Prime ∧ p % 4 = 1 ∧ hReal p = 2*n+1 :=
    Nat.sInf_mem (show A.Nonempty from existsReal n)
  have pbig : 3 < p := by have := hp.two_le; omega
  by_cases z : n = 0
  · have mem : 3 ∈ I := ⟨by decide,by decide,by rw [dirichlet.1,z]⟩
    exact lt_of_le_of_lt (Nat.sInf_le mem) pbig
  by_cases ex : I.Nonempty
  case neg =>
    have empty := Set.not_nonempty_iff_eq_empty.mp ex
    rw [empty,Nat.sInf_empty]
    exact hp.pos
  obtain ⟨hq,qmod,eq⟩ : q.Prime ∧ q % 8 = 3 ∧ hImag q = 2*n+1 := Nat.sInf_mem ex
  have : Fact q.Prime := ⟨hq⟩
  by_contra! h
  change p ≤ q at h
  have gt : 3 < q := pbig.trans_le h
  have bounds := realBound p hp res
  rw [e] at bounds
  have sp := separate hp res (by omega : 1 < 2*n+1) bounds.1 bounds.2
  have sum := (classIff qmod (dirichlet.2 q gt qmod)).mp eq
  obtain ⟨r,pr,rg,lt,rm,s⟩ :=
    descent n (by omega) q gt qmod (sp.trans_le h) sum
  have mem : r ∈ I := ⟨pr.out,rm,(classIff rm (dirichlet.2 r rg rm)).mpr s⟩
  exact lt.not_ge (Nat.sInf_le mem)

end

open OMA.S_oeis_a355878

/-- Occurrence of each positive odd class number in the real family. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ hReal p = 2*n+1

/-- Le's real quadratic bound together with a finite strengthening
for the small discriminants. Both are inputs here. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    4 * (hReal p)^2 ≤ p ∧
    (p ≤ 147175 → 1 < hReal p →
      7 * (hReal p)^2 ≤ p ∧ (hReal p = 53 → 9 * (hReal p)^2 ≤ p))

/-- The exceptional value at 3 and the weighted form of Dirichlet's
class number formula for the other imaginary prime discriminants. -/
def H3 : Prop :=
  hImag 3 = 1 ∧
  ∀ (q : ℕ) [Fact q.Prime], 3 < q → q % 8 = 3 →
    (∑ i ∈ range q, (i : ℤ) * legendreSym q i) = -(q : ℤ) * (hImag q : ℤ)

/-- Descent for the lower-half Legendre sum. Above the cutoff, the
same excess must already occur at a smaller eligible prime. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n →
    let h := 2*n+1
    let B := (if 145 < h then 4 else if h = 53 then 9 else 7) * h^2
    ∀ (q : ℕ) [Fact q.Prime], 3 < q → q % 8 = 3 → B < q →
      (∑ i ∈ range (q/2+1), legendreSym q i) = 3 * (h : ℤ) →
      ∃ (r : ℕ) (_prime : Fact r.Prime), 3 < r ∧ r < q ∧ r % 8 = 3 ∧
        (∑ i ∈ range (r/2+1), legendreSym r i) = 3 * (h : ℤ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a355878.main := by
  intro occurrence bound formula smaller
  exact comparison hReal hImag occurrence bound formula smaller

end OMA.R_oeis_a355878_R1
