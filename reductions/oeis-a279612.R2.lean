import OMAStatements.S_oeis_a279612

-- Reduction oeis-a279612.R2 of A279612: Number of ways to write n = x^2 + y^2 + z^2 + w^2 with x + 2*y - 2*z a power of 4 (including 4^0 = 1), where x,y,z,w are nonnegati
-- Credit: @Daikine-yurp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a279612_R2

/-!
A279612(i), after Zhi-Wei Sun. See https://oeis.org/A279612 and, for
existence, Conjecture 1.1(i) of https://arxiv.org/abs/1701.05868.

The two open inequalities are at the end. Both are arithmetic, with
one outer summation, prime exponents and a finite square test. They
prescribe a common t in {1,4} and the order y≤z for two witnesses.
This stronger restriction is justified through a billion by fixedLast.
It is deliberately sufficient for the original assertion. The theorem
exactStrength records precisely what the two steps together would give.

* countSector is a bijection after an orthogonal change of coordinates.
  signedExistence obtains a signed point at all scales by Legendre.
  The signs and the second point still matter.
* Binary.nonnegativeCount evaluates the number of pairs j²+2w²=m.
  oriented sums these counts with the exact angular correction. The
  calculation also gives unbounded multiplicity at any fixed gap.
* diagZero and diagOne characterize the entire y=z contribution by
  factorization. They apply without a size bound.
* fixedLast, leastPower and through have no unproved hypotheses.
  through includes all dilations by powers of 16. The converse direction
  for the exceptional list is unconditional even without a cutoff.

The shell transform builds on the observation by @12fn in the team notes.
Source and credit lines below identify reused LTS Wiki material.
-/

/- The signed coordinates are u = 2x+y+2z and v = 2x−2y−z.
   Here t denotes the positive linear form, not its exponent. -/
theorem fourth (k : ℕ) : (4 : ℤ)^k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide

/-- Once the signs modulo 3 are fixed, the norm forces integrality modulo 9. -/
theorem integral (t u v w n : ℤ) (ht : t % 3 = 1) (hu : u % 3 = 2) (hv : v % 3 = 2)
    (hs : t^2 + u^2 + v^2 + 9*w^2 = 9*n) : 9 ∣ t + 2*u + 2*v := by
  obtain ⟨a,rfl⟩ : ∃ a : ℤ, t = 3*a+1 := ⟨t/3, by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℤ, u = 3*b+2 := ⟨u/3, by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c : ℤ, v = 3*c+2 := ⟨v/3, by omega⟩
  have eq : 2 * (3*a+1 + 2*(3*b+2) + 2*(3*c+2)) =
      9*(n - a^2 - b^2 - c^2 - w^2 + 1) := by linear_combination hs
  omega

/-- The three signs of the inverse are exactly two inequalities. -/
theorem sector (t u v : ℤ) (n w : ℕ) (ht : t % 3 = 1) :
    (u % 3 = 2 ∧ v % 3 = 2 ∧
      t^2 + u^2 + v^2 + 9*(w:ℤ)^2 = 9*(n:ℤ) ∧
      -t ≤ 2*(u+v) ∧ |4*t-(u+v)| ≤ 3*(u-v)) ↔
    ∃ x y z : ℕ, t = (x:ℤ)+2*y-2*z ∧ u = 2*(x:ℤ)+y+2*z ∧
      v = 2*(x:ℤ)-2*y-z ∧ x^2+y^2+z^2+w^2=n := by
  constructor
  · rintro ⟨hu,hv,hs,hx,hy⟩
    rw [abs_le] at hy
    have h := integral t u v w n ht hu hv hs
    let x := ((t + 2*u + 2*v)/9).toNat
    let y := ((2*t + u - 2*v)/9).toNat
    let z := ((-2*t + 2*u - v)/9).toNat
    have e₁ : t = (x:ℤ)+2*y-2*z := by unfold x y z; omega
    have e₂ : u = 2*(x:ℤ)+y+2*z := by unfold x y z; omega
    have e₃ : v = 2*(x:ℤ)-2*y-z := by unfold x y z; omega
    refine ⟨x,y,z,e₁,e₂,e₃,?_⟩
    rw [e₁,e₂,e₃] at hs
    zify
    linarith only [hs]
  · rintro ⟨x,y,z,rfl,rfl,rfl,he⟩
    zify at he
    rw [abs_le]
    refine ⟨by omega,by omega,?_,by omega,by omega⟩
    linear_combination 9 * he

open OMA.S_oeis_a279612

theorem finiteReps (n : ℕ) :
    {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
  have f := Set.finite_Iic n
  apply (f.prod (f.prod (f.prod f))).subset
  rintro ⟨x,y,z,w⟩ hp
  have h : x^2+y^2+z^2+w^2=n := hp.2
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have aux (r : ℕ) : r ≤ r^2 := by nlinarith
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

/-- Exact count in a sector of the three-square shells. The order of
    u and v matters. Their sum determines x and their difference y+z. -/
theorem countSector (n : ℕ) :
    a n = Set.ncard {p : ℤ × ℤ × ℤ × ℕ |
      let t := p.1
      let u := p.2.1
      let v := p.2.2.1
      let w := p.2.2.2
      (∃ k : ℕ, t = 4^k) ∧ u%3=2 ∧ v%3=2 ∧
        t^2 + u^2 + v^2 + 9*(w:ℤ)^2 = 9*(n:ℤ) ∧
        -t ≤ 2*(u+v) ∧ |4*t-(u+v)| ≤ 3*(u-v)} := by
  let f := fun p : ℕ × ℕ × ℕ × ℕ =>
    let x := (p.1:ℤ)
    let y := (p.2.1:ℤ)
    let z := (p.2.2.1:ℤ)
    (x+2*y-2*z,2*x+y+2*z,2*x-2*y-z,p.2.2.2)
  unfold a
  apply Set.ncard_congr (fun p _ => f p)
  · rintro ⟨x,y,z,w⟩ ⟨⟨k,hk⟩,hs⟩
    change (x:ℤ)+2*y-2*z=4^k at hk
    refine ⟨⟨k,hk⟩,?_⟩
    apply (sector ((x:ℤ)+2*y-2*z) _ _ n w (by rw [hk]; exact fourth k)).mpr
    exact ⟨x,y,z,rfl,rfl,rfl,hs⟩
  · rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ _ _ he
    simp only [f,Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨t,u,v,w⟩ ⟨⟨k,hk⟩,h⟩
    change t = 4^k at hk
    obtain ⟨x,y,z,ht,hu,hv,hs⟩ := (sector t u v n w (by rw [hk]; exact fourth k)).mp h
    refine ⟨(x,y,z,w),⟨⟨k,ht.symm.trans hk⟩,hs⟩,?_⟩
    exact Prod.ext ht.symm (Prod.ext hu.symm (Prod.ext hv.symm rfl))

/-- Removing y=z removes precisely the plane u+v=4t. -/
theorem offCount (n : ℕ) :
    Set.ncard {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 ≠ p.2.2.1} =
    Set.ncard {p : ℤ × ℤ × ℤ × ℕ |
      let t := p.1
      let u := p.2.1
      let v := p.2.2.1
      let w := p.2.2.2
      (∃ k : ℕ, t = 4^k) ∧ u+v ≠ 4*t ∧ u%3=2 ∧ v%3=2 ∧
        t^2 + u^2 + v^2 + 9*(w:ℤ)^2 = 9*(n:ℤ) ∧
        -t ≤ 2*(u+v) ∧ |4*t-(u+v)| ≤ 3*(u-v)} := by
  let f := fun p : ℕ × ℕ × ℕ × ℕ =>
    let x := (p.1:ℤ)
    let y := (p.2.1:ℤ)
    let z := (p.2.2.1:ℤ)
    (x+2*y-2*z,2*x+y+2*z,2*x-2*y-z,p.2.2.2)
  apply Set.ncard_congr (fun p _ => f p)
  · rintro ⟨x,y,z,w⟩ ⟨⟨⟨k,hk⟩,hs⟩,hne⟩
    change (x:ℤ)+2*y-2*z=4^k at hk
    change y ≠ z at hne
    refine ⟨⟨k,hk⟩,by dsimp [f]; omega,?_⟩
    apply (sector ((x:ℤ)+2*y-2*z) _ _ n w (by rw [hk]; exact fourth k)).mpr
    exact ⟨x,y,z,rfl,rfl,rfl,hs⟩
  · rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ _ _ he
    simp only [f,Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨t,u,v,w⟩ ⟨⟨k,hk⟩,hne,h⟩
    change t = 4^k at hk
    change u+v ≠ 4*t at hne
    obtain ⟨x,y,z,ht,hu,hv,hs⟩ := (sector t u v n w (by rw [hk]; exact fourth k)).mp h
    refine ⟨(x,y,z,w),⟨⟨⟨k,ht.symm.trans hk⟩,hs⟩,show y ≠ z by omega⟩,?_⟩
    exact Prod.ext ht.symm (Prod.ext hu.symm (Prod.ext hv.symm rfl))

theorem partition (n : ℕ) :
    a n = Set.ncard {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 = p.2.2.1} +
    Set.ncard {p : ℤ × ℤ × ℤ × ℕ |
      let t := p.1
      let u := p.2.1
      let v := p.2.2.1
      let w := p.2.2.2
      (∃ k : ℕ, t = 4^k) ∧ u+v ≠ 4*t ∧ u%3=2 ∧ v%3=2 ∧
        t^2 + u^2 + v^2 + 9*(w:ℤ)^2 = 9*(n:ℤ) ∧
        -t ≤ 2*(u+v) ∧ |4*t-(u+v)| ≤ 3*(u-v)} := by
  let D := {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 = p.2.2.1}
  let O := {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 ≠ p.2.2.1}
  have hd : D.Finite := (finiteReps n).subset fun _ h => h.1
  have ho : O.Finite := (finiteReps n).subset fun _ h => h.1
  have dis : Disjoint D O := Set.disjoint_left.mpr fun _ h g => g.2 h.2
  rw [← offCount,← Set.ncard_union_eq dis hd ho]
  unfold a
  congr 1
  ext p
  exact ⟨fun h => (eq_or_ne p.2.1 p.2.2.1).imp (And.intro h) (And.intro h),
    fun h => h.elim And.left And.left⟩

-- Credit: @deepqntm, accepted H3 of the first reduction
namespace Scaling

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/proofs/oeis-a279612.R1.H3.lean#L7-L17 (via LTS Wiki)
theorem sq_res (x : ℕ) :
    (x % 4 = 0 ∧ x ^ 2 % 16 = 0) ∨ (x % 4 = 2 ∧ x ^ 2 % 16 = 4) ∨
      (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have e16 : x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
  have e8 : x ^ 2 % 8 = x ^ 2 % 16 % 8 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h4 : x % 4 = x % 16 % 4 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h2 : x % 2 = x % 16 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have hr : x % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [e8, e16, h4, h2]
  generalize x % 16 = r at hr ⊢
  interval_cases r <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/proofs/oeis-a279612.R1.H3.lean#L19-L29 (via LTS Wiki)
theorem pow_four_res (k : ℕ) :
    (k = 0 ∧ (4 : ℤ) ^ k = 1) ∨ (1 ≤ k ∧ (4 : ℤ) ^ k % 4 = 0) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · left
    subst h
    simp
  · right
    refine ⟨h, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, pow_one]
    exact Int.mul_emod_right 4 _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/proofs/oeis-a279612.R1.H3.lean#L31-L39 (via LTS Wiki)
theorem descent {n x y z w k : ℕ} (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n)
    (hl : (x : ℤ) + 2 * (y : ℤ) - 2 * (z : ℤ) = 4 ^ k) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w ∧ 1 ≤ k := by
  have hx := sq_res x
  have hy := sq_res y
  have hz := sq_res z
  have hw := sq_res w
  have hk := pow_four_res k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/proofs/oeis-a279612.R1.H3.lean#L41-L48 (via LTS Wiki)
theorem scale_injective :
    Function.Injective
      (fun t : ℕ × ℕ × ℕ × ℕ => (4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2)) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Prod.mk.injEq]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/proofs/oeis-a279612.R1.H3.lean#L50-L72 (via LTS Wiki)
theorem image_eq (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P (16 * n) t.1 t.2.1 t.2.2.1 t.2.2.2} =
      (fun t : ℕ × ℕ × ℕ × ℕ => (4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2)) ''
        {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  ext ⟨x, y, z, w⟩
  constructor
  · rintro ⟨⟨k, hk⟩, hs⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩, hk1⟩ := descent hs hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
    refine ⟨(x', y', z', w'), ⟨⟨j, ?_⟩, ?_⟩, rfl⟩
    · rw [pow_add, pow_one] at hk
      push_cast at hk
      linarith
    · nlinarith
  · rintro ⟨⟨x', y', z', w'⟩, ⟨⟨k, hk⟩, hs⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨⟨k + 1, ?_⟩, ?_⟩
    · push_cast
      rw [pow_succ]
      linarith
    · rw [← hs]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/proofs/oeis-a279612.R1.H3.lean#L76-L80 (via LTS Wiki)
theorem exactScale : ∀ n : ℕ, a (16*n) = a n := by
  intro n
  unfold OMA.S_oeis_a279612.a
  rw [image_eq n,
    Set.ncard_image_of_injective _ scale_injective]

end Scaling

section
open Nat

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/917f6ce8b2186d7667975ee47bbad426d4ae8b65/reductions/oeis-a263998.R1.H1.R1.lean#L30-L87 (via LTS Wiki)
theorem split_norm {prime : ℕ} (hp : prime.Prime)
    (residue : prime % 8 = 1 ∨ prime % 8 = 3) :
    ∃ horiz vert : ℕ, prime = horiz ^ 2 + 2 * vert ^ 2 := by
  let : Fact prime.Prime := ⟨hp⟩
  have notTwo : prime ≠ 2 := by omega
  obtain ⟨root, hroot⟩ := (ZMod.exists_sq_eq_neg_two_iff notTwo).2 residue
  have rootSq : root ^ 2 = -2 := by simpa [pow_two] using hroot.symm
  let tag (point : Fin (prime.sqrt + 1) × Fin (prime.sqrt + 1)) : ZMod prime :=
    (point.1.val : ZMod prime) - root * point.2.val
  have cardLt : Fintype.card (ZMod prime) <
      Fintype.card (Fin (prime.sqrt + 1) × Fin (prime.sqrt + 1)) := by
    simpa [pow_two] using Nat.lt_succ_sqrt' prime
  obtain ⟨left, right, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt tag cardLt
  let horiz : ℤ := (left.1.val : ℤ) - right.1.val
  let vert : ℤ := (left.2.val : ℤ) - right.2.val
  have linear : (horiz : ZMod prime) = root * (vert : ZMod prime) := by
    dsimp [horiz, vert, tag] at same ⊢
    push_cast
    linear_combination same
  have divides : (prime : ℤ) ∣ horiz ^ 2 + 2 * vert ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [linear, mul_pow, rootSq]
    ring
  have horizBound : horiz.natAbs ≤ prime.sqrt :=
    Int.natAbs_coe_sub_coe_le_of_le (by have := left.1.isLt; omega) (by have := right.1.isLt; omega)
  have vertBound : vert.natAbs ≤ prime.sqrt :=
    Int.natAbs_coe_sub_coe_le_of_le (by have := left.2.isLt; omega) (by have := right.2.isLt; omega)
  have strict : prime.sqrt ^ 2 < prime := lt_of_le_of_ne (Nat.sqrt_le' _) fun equal =>
    Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (equal.symm ▸ hp)
  have hsq := lt_of_le_of_lt (Nat.pow_le_pow_left horizBound 2) strict
  have vsq := lt_of_le_of_lt (Nat.pow_le_pow_left vertBound 2) strict
  have positive : 0 < horiz.natAbs ^ 2 + 2 * vert.natAbs ^ 2 := by
    by_contra! failure
    have hz : horiz.natAbs = 0 := by nlinarith
    have vz : vert.natAbs = 0 := by nlinarith
    have heq := Int.natAbs_eq_zero.mp hz
    have veq := Int.natAbs_eq_zero.mp vz
    dsimp [horiz, vert] at heq veq
    exact distinct (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have dividesNat : prime ∣ horiz.natAbs ^ 2 + 2 * vert.natAbs ^ 2 := by
    exact_mod_cast (show (prime : ℤ) ∣ (horiz.natAbs : ℤ)^2 + 2 * (vert.natAbs : ℤ)^2 by
      simpa only [Int.natAbs_pow_two] using divides)
  obtain ⟨multiplier, equation⟩ := dividesNat
  have small : multiplier < 3 := by
    by_contra! large
    have := Nat.mul_le_mul_left prime large
    omega
  have cases : multiplier = 1 ∨ multiplier = 2 := by
    by_cases zero : multiplier = 0
    · rw [zero, Nat.mul_zero] at equation; omega
    · omega
  rcases cases with first | second
  · exact ⟨horiz.natAbs, vert.natAbs, by simpa [first] using equation.symm⟩
  · rw [second] at equation
    have evenSq : 2 ∣ horiz.natAbs ^ 2 := by omega
    obtain ⟨half, halfEq⟩ := Nat.prime_two.dvd_of_dvd_pow evenSq
    exact ⟨vert.natAbs, half, by rw [halfEq] at equation; nlinarith⟩

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/917f6ce8b2186d7667975ee47bbad426d4ae8b65/reductions/oeis-a263998.R1.H1.R1.lean#L89-L95 (via LTS Wiki)
private theorem product_plus (realA imagA realB imagB : ℕ) :
    (realA^2 + 2*imagA^2) * (realB^2 + 2*imagB^2) =
    (realA*realB + 2*imagA*imagB)^2 +
      2 * ((realA*imagB : ℕ) - (imagA*realB : ℕ) : ℤ).natAbs^2 := by
  zify
  rw [sq_abs]
  ring

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/917f6ce8b2186d7667975ee47bbad426d4ae8b65/reductions/oeis-a263998.R1.H1.R1.lean#L105-L111 (via LTS Wiki)
private theorem norm_mul {left right : ℕ}
    (hl : ∃ horiz vert : ℕ, left = horiz^2 + 2*vert^2)
    (hr : ∃ horiz vert : ℕ, right = horiz^2 + 2*vert^2) :
    ∃ horiz vert : ℕ, left * right = horiz^2 + 2*vert^2 := by
  obtain ⟨realA, imagA, rfl⟩ := hl
  obtain ⟨realB, imagB, rfl⟩ := hr
  exact ⟨_, _, product_plus realA imagA realB imagB⟩

/- For the slice y=z one needs w²+2y²=n−16^k. The squarefree part
   controls existence, while repeated split factors control multiplicity. -/
private theorem inert (p x y : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (h8 : ¬ (p%8=1 ∨ p%8=3)) (h : p ∣ x^2+2*y^2) :
    p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at he
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    apply h8
    apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
    refine ⟨(x:ZMod p)/y,?_⟩
    rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero 2 hn)]
    linear_combination -he
  rw [hy] at he
  have hx : (x : ZMod p) = 0 := by simpa using he
  exact ⟨(ZMod.natCast_eq_zero_iff _ p).mp hx, (ZMod.natCast_eq_zero_iff _ p).mp hy⟩

private theorem removeSquare (p r s x y : ℕ) (hp : p.Prime)
    (h8 : ¬ (p%8=1 ∨ p%8=3))
    (h : r*(p*s)^2=x^2+2*y^2) :
    ∃ a b : ℕ, x=p*a ∧ y=p*b ∧ r*s^2=a^2+2*b^2 := by
  have ht : p ∣ x^2+2*y^2 := ⟨r*p*s^2,by rw [← h]; ring⟩
  have hxy : p ∣ x ∧ p ∣ y := by
    by_cases h2 : p=2
    · subst p
      have hh : 2 ∣ x^2 := by omega
      obtain ⟨a,ha⟩ := Nat.prime_two.dvd_of_dvd_pow hh
      have h4 : 4 ∣ x^2+2*y^2 := ⟨r*s^2,by rw [← h]; ring⟩
      rw [ha,mul_pow] at h4
      norm_num at h4
      exact ⟨⟨a,ha⟩,Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ y^2 by omega)⟩
    · exact inert p x y hp h2 h8 ht
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := hxy
  refine ⟨a,b,rfl,rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by exact pow_pos hp.pos _)
  linear_combination h

private theorem squarefreeCriterion (r s : ℕ) (hr : Squarefree r) (hs : 0 < s) :
    (∃ x y : ℕ, r*s^2=x^2+2*y^2) ↔
    ∀ p : ℕ, p.Prime → p ∣ r → p=2 ∨ p%8=1 ∨ p%8=3 := by
  constructor
  · rintro ⟨x,y,he⟩ p hp hpr
    by_contra! hn
    have h8 : ¬ (p%8=1 ∨ p%8=3) := by omega
    induction s using Nat.strong_induction_on generalizing x y with
    | h s ih =>
      by_cases hps : p ∣ s
      · obtain ⟨u,rfl⟩ := hps
        obtain ⟨a,b,_,_,hab⟩ := removeSquare p r u x y hp h8 he
        have hu : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hs; omega)
        exact ih u (by nlinarith [hp.one_lt]) hu a b hab
      · have ht : p ∣ x^2+2*y^2 := by rw [← he]; exact dvd_mul_of_dvd_left hpr _
        obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert p x y hp hn.1 h8 ht
        obtain ⟨c,hc⟩ := hpr
        rw [hc] at he
        have hc' : c*s^2=p*(a^2+2*b^2) := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          linear_combination he
        have hd := hp.dvd_mul.mp (show p ∣ c*s^2 from ⟨_,hc'⟩)
        obtain ⟨d,hd⟩ := hd.resolve_right (fun h => hps (hp.dvd_of_dvd_pow h))
        exact (Nat.squarefree_iff_prime_squarefree.mp hr) p hp ⟨d,by rw [hc,hd]; ring⟩
  · intro h
    refine norm_mul ?_ ⟨s,0,by simp⟩
    clear hs
    induction r using induction_on_primes with
    | zero => exact (hr.ne_zero rfl).elim
    | one => exact ⟨1,0,by decide⟩
    | prime_mul p m hp ih =>
      refine norm_mul ?_ (ih hr.of_mul_right (fun q hq he => h q hq (dvd_mul_of_dvd_right he _)))
      rcases h p hp (dvd_mul_right p m) with h2|hp'
      · exact ⟨0,1,by rw [h2]; decide⟩
      · exact split_norm hp hp'

private theorem uniqueAtPrime (p x y u v : ℕ) (hp : p.Prime)
    (he : p=x^2+2*y^2) (hf : p=u^2+2*v^2) : x=u ∧ y=v := by
  have bound : x*v+y*u < p := by
    have hl : 2*(x*v+y*u)^2 ≤ p^2 := by
      calc
        _ ≤ (x^2+2*y^2)*(u^2+2*v^2) := by
          zify
          nlinarith only [sq_nonneg ((x:ℤ)*u-2*y*v)]
        _ = _ := by rw [← he,← hf,pow_two]
    nlinarith only [hl,hp.pos]
  let : Fact p.Prime := ⟨hp⟩
  have h1 : (x:ZMod p)^2+2*y^2=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr (show p ∣ x^2+2*y^2 by rw [← he])
    push_cast at h
    exact h
  have h2 : (u:ZMod p)^2+2*v^2=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr (show p ∣ u^2+2*v^2 by rw [← hf])
    push_cast at h
    exact h
  have hs : ((x*v:ℕ):ZMod p)^2=((y*u:ℕ):ZMod p)^2 := by
    push_cast
    linear_combination (v:ZMod p)^2 * h1 - (y:ZMod p)^2 * h2
  have h : x*v=y*u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · have hz := congrArg ZMod.val h
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show x*v < p by omega),
          Nat.mod_eq_of_lt (show y*u < p by omega)] at hz
      exact hz
    · have hd : p ∣ x*v+y*u := by
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        rw [Nat.cast_add,h,neg_add_cancel]
      have := Nat.eq_zero_of_dvd_of_lt hd bound
      omega
  have hh : y^2*p=v^2*p := by
    calc
      _ = y^2*(u^2+2*v^2) := by rw [← hf]
      _ = v^2*(x^2+2*y^2) := by linear_combination (x*v+y*u)*h.symm
      _ = _ := by rw [← he]
  have := Nat.eq_of_mul_eq_mul_right hp.pos hh
  constructor <;> nlinarith

private theorem uniqueTwicePrime (p x y u v : ℕ) (hp : p.Prime)
    (he : 2*p=x^2+2*y^2) (hf : 2*p=u^2+2*v^2) : x=u ∧ y=v := by
  obtain ⟨a,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x^2 by omega)
  obtain ⟨b,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ u^2 by omega)
  obtain ⟨h1,h2⟩ := uniqueAtPrime p y a v b hp (by nlinarith) (by nlinarith)
  exact ⟨by rw [h2],h1⟩

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/reductions/oeis-a263998.R1.H1.R1.lean#L97-L103 (via LTS Wiki)
private theorem product_minus (realA imagA realB imagB : ℕ) :
    (realA^2 + 2*imagA^2) * (realB^2 + 2*imagB^2) =
    ((realA*realB : ℕ) - (2*imagA*imagB : ℕ) : ℤ).natAbs^2 +
      2 * (realA*imagB + imagA*realB)^2 := by
  zify
  rw [sq_abs]
  ring

private theorem positivePrime (p : ℕ) (hp : p.Prime) (hr : p%8=1 ∨ p%8=3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p=a^2+2*b^2 := by
  obtain ⟨a,b,h⟩ := split_norm hp hr
  have ha : 0 < a := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    norm_num at h
    omega
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    norm_num at h
    have hd := hp.dvd_of_dvd_pow (show p ∣ a^2 by rw [← h])
    have hl : a < p := by nlinarith [hp.one_lt]
    have := Nat.eq_zero_of_dvd_of_lt hd hl
    omega
  exact ⟨a,b,ha,hb,h⟩

/-- Multiplication by a split odd prime can preserve strict positivity
    of both coordinates, even if one input coordinate vanishes. -/
private theorem mixedPrime (p m : ℕ) (hp : p.Prime) (hr : p%8=1 ∨ p%8=3)
    (hm : 0 < m) (hb : ∃ c d : ℕ, m=c^2+2*d^2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p*m=a^2+2*b^2 := by
  obtain ⟨a,b,ha,hb',he⟩ := positivePrime p hp hr
  obtain ⟨c,d,h⟩ := hb
  have hp1 : 0 < a*c+2*b*d := by
    by_cases hc : c=0
    · have hd : 0 < d := by by_contra! hh; simp [hc,Nat.eq_zero_of_le_zero hh] at h; omega
      have : 0 < 2*b*d := by positivity
      omega
    · exact Nat.add_pos_left (by positivity) _
  by_cases hne : a*d=b*c
  · have hd : 0 < d := by
      by_contra! h0
      have h1 := Nat.eq_zero_of_le_zero h0
      have hc : c=0 := by rw [h1,Nat.mul_zero] at hne; exact (Nat.mul_eq_zero.mp hne.symm).resolve_left hb'.ne'
      simp [hc,h1] at h
      omega
    have hne' : a*c ≠ 2*b*d := by
      intro h2
      have eq : p*d=4*b^2*d := by
        calc
          _ = (a^2+2*b^2)*d := by rw [← he]
          _ = _ := by linear_combination a*hne+b*h2
      have := Nat.eq_of_mul_eq_mul_right hd eq
      omega
    refine ⟨(((a*c:ℕ):ℤ)-((2*b*d:ℕ):ℤ)).natAbs,a*d+b*c,?_,by positivity,?_⟩
    · exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne'))
    · rw [he,h]
      exact product_minus a b c d
  · refine ⟨a*c+2*b*d,(((a*d:ℕ):ℤ)-((b*c:ℕ):ℤ)).natAbs,hp1,?_,?_⟩
    · exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne))
    · rw [he,h]
      exact product_plus a b c d

private theorem twoProducts (a b c d : ℕ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) :
    ∃ x y u v : ℕ, x ≠ u ∧
      (a^2+2*b^2)*(c^2+2*d^2)=x^2+2*y^2 ∧
      (a^2+2*b^2)*(c^2+2*d^2)=u^2+2*v^2 := by
  refine ⟨_,_,_,_,?_,product_plus a b c d,product_minus a b c d⟩
  have : 0 < a*c := Nat.mul_pos ha hc
  have : 0 < 2*b*d := by positivity
  omega

private theorem sparseUnique (r : ℕ)
    (hr : r=1 ∨ r=2 ∨ ∃ p : ℕ, p.Prime ∧ (r=p ∨ r=2*p))
    (x y u v : ℕ) (h : r=x^2+2*y^2) (h' : r=u^2+2*v^2) :
    x=u ∧ y=v := by
  rcases hr with rfl|rfl|⟨p,hp,rfl|rfl⟩
  · have : y=0 := by nlinarith
    have : v=0 := by nlinarith
    constructor <;> nlinarith
  · have hx : 2 ∣ x^2 := by omega
    have hu : 2 ∣ u^2 := by omega
    obtain ⟨b,hb⟩ := Nat.prime_two.dvd_of_dvd_pow hx
    obtain ⟨c,hc⟩ := Nat.prime_two.dvd_of_dvd_pow hu
    have : x=0 := by have : x ≤ 1 := by nlinarith
                     omega
    have : u=0 := by have : u ≤ 1 := by nlinarith
                     omega
    constructor <;> nlinarith
  · exact uniqueAtPrime _ x y u v hp h h'
  · exact uniqueTwicePrime p x y u v hp h h'

private theorem singleNorm (r s : ℕ) (hs : 0<s)
    (hr : r=1 ∨ r=2 ∨ ∃ p : ℕ, p.Prime ∧ (r=p ∨ r=2*p))
    (hn : ∀ p : ℕ, p.Prime → p ∣ s → ¬ (p%8=1 ∨ p%8=3)) :
    ∀ x y u v : ℕ, r*s^2=x^2+2*y^2 → r*s^2=u^2+2*v^2 → x=u ∧ y=v := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y u v hx hu
    by_cases h1 : s=1
    · rw [h1,one_pow,mul_one] at hx hu
      exact sparseUnique r hr x y u v hx hu
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd h1
    have h8 := hn p hp hps
    obtain ⟨a,rfl⟩ := hps
    obtain ⟨b,c,rfl,rfl,hbc⟩ := removeSquare p r a x y hp h8 hx
    obtain ⟨d,e,rfl,rfl,hde⟩ := removeSquare p r a u v hp h8 hu
    have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hs; omega)
    obtain ⟨rfl,rfl⟩ := ih a (by nlinarith [hp.one_lt]) ha
      (fun q hq hd => hn q hq (dvd_mul_of_dvd_right hd _)) b c d e hbc hde
    exact ⟨rfl,rfl⟩

private theorem splitPair (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (rp : p%8=1 ∨ p%8=3) (rq : q%8=1 ∨ q%8=3)
    (hm : 0 < m) (h : ∃ x y : ℕ, m=x^2+2*y^2) :
    ∃ x y u v : ℕ, x ≠ u ∧ p*(q*m)=x^2+2*y^2 ∧ p*(q*m)=u^2+2*v^2 := by
  obtain ⟨a,b,ha,hb,he⟩ := positivePrime p hp rp
  obtain ⟨c,d,hc,hd,hf⟩ := mixedPrime q m hq rq hm h
  rw [hf,he]
  exact twoProducts a b c d ha hb hc hd

private theorem oddFactor (r : ℕ) (hr : Squarefree r) :
    r=1 ∨ r=2 ∨ ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ r := by
  by_cases h1 : r=1
  · exact .inl h1
  right
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd h1
  by_cases h2 : p=2
  · subst p
    obtain ⟨t,rfl⟩ := hpr
    by_cases ht : t=1
    · exact .inl (by rw [ht,mul_one])
    obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht
    refine .inr ⟨q,hq,?_,dvd_mul_of_dvd_right hqt _⟩
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp hr) 2 Nat.prime_two
      (Nat.mul_dvd_mul_left 2 hqt)
  · exact .inr ⟨p,hp,h2,hpr⟩

/-- For positive m=r s² represented by u²+2v², with r squarefree,
    characterize existence of a unique nonnegative pair solely from
    the prime factors. A repeated split prime counts twice. -/
theorem uniqueNorm (r s : ℕ) (hr : Squarefree r) (hs : 0<s)
    (hg : ∀ p : ℕ, p.Prime → p ∣ r → p=2 ∨ p%8=1 ∨ p%8=3) :
    (∀ x y u v : ℕ, r*s^2=x^2+2*y^2 → r*s^2=u^2+2*v^2 → x=u ∧ y=v) ↔
    ((r=1 ∨ r=2 ∨ ∃ p : ℕ, p.Prime ∧ (r=p ∨ r=2*p)) ∧
      ∀ p : ℕ, p.Prime → p ∣ s → ¬ (p%8=1 ∨ p%8=3)) := by
  refine ⟨fun h => ?_,fun h => singleNorm r s hs h.1 h.2⟩
  constructor
  · rcases oddFactor r hr with h1|h2|⟨p,hp,hne,hpr⟩
    · exact .inl h1
    · exact .inr (.inl h2)
    have rp := (hg p hp hpr).resolve_left hne
    obtain ⟨a,rfl⟩ := hpr
    rcases oddFactor a hr.of_mul_right with h1|h2|⟨q,hq,hne',hqa⟩
    · exact .inr (.inr ⟨p,hp,.inl (by rw [h1,mul_one])⟩)
    · exact .inr (.inr ⟨p,hp,.inr (by rw [h2,mul_comm])⟩)
    have rq := (hg q hq (dvd_mul_of_dvd_right hqa p)).resolve_left hne'
    obtain ⟨b,rfl⟩ := hqa
    have hsq : Squarefree b := hr.of_mul_right.of_mul_right
    have hg' := (squarefreeCriterion b s hsq hs).mpr
      (fun t ht hd => hg t ht (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _))
    have hpos : 0<b*s^2 := Nat.mul_pos (Nat.pos_of_ne_zero hsq.ne_zero) (pow_pos hs _)
    obtain ⟨x,y,u,v,hne,hx,hu⟩ := splitPair p q (b*s^2) hp hq rp rq hpos hg'
    rw [mul_assoc,mul_assoc] at h
    exact (hne (h x y u v hx hu).1).elim
  · intro p hp hps rp
    obtain ⟨a,rfl⟩ := hps
    have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hs; omega)
    have hpos : 0 < r*a^2 := Nat.mul_pos (Nat.pos_of_ne_zero hr.ne_zero) (pow_pos ha _)
    obtain ⟨x,y,u,v,hne,hx,hu⟩ := splitPair p p (r*a^2) hp hp rp rp hpos
      ((squarefreeCriterion r a hr ha).mpr hg)
    rw [show r*(p*a)^2=p*(p*(r*a^2)) by ring] at h
    exact hne (h x y u v hx hu).1

private theorem pow16 (k : ℕ) : ((4:ℕ)^k)^2 = 16^k := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  rfl

private theorem diagPow (n k x y : ℕ) (h : n=16^k+(x^2+2*y^2)) : P n (4^k) y y x := by
  refine ⟨⟨k,?_⟩,?_⟩
  · push_cast
    ring
  · rw [pow16,h]
    ring

private theorem extractPow (n a y x : ℕ) (h : P n a y y x) :
    ∃ k : ℕ, a=4^k ∧ n=16^k+(x^2+2*y^2) := by
  obtain ⟨⟨k,hk⟩,hs⟩ := h
  have ha : a=4^k := by
    have : (a:ℤ)=4^k := by omega
    exact_mod_cast this
  refine ⟨k,ha,?_⟩
  rw [ha,pow16] at hs
  linarith only [hs]

/-- For fixed exponent k, test the existence of a diagonal point by
    factoring the difference n−16^k. The difference is positive whenever
    it is represented, as n is greater than 1 and is not a multiple of 16. -/
theorem diagPrime (n k : ℕ) (hn : 1<n) (hd : ¬16 ∣ n) :
    let L := fun k r s : ℕ => n = 16^k + r*s^2 ∧ Squarefree r ∧ 0 < s ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p=2 ∨ p%8=1 ∨ p%8=3
    (∃ x y : ℕ, n=16^k+(x^2+2*y^2)) ↔ ∃ r s, L k r s := by
  dsimp only
  constructor
  · rintro ⟨x,y,he⟩
    obtain ⟨r,s,hrs,hr⟩ := Nat.sq_mul_squarefree (x^2+2*y^2)
    rw [mul_comm] at hrs
    have hs : 0<s := by
      by_contra! hz
      have hzero : s=0 := by omega
      rw [hzero] at hrs
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at hrs
      rw [← hrs,add_zero] at he
      cases k with
      | zero => simp at he; omega
      | succ k => exact hd (he ▸ (by rw [pow_succ]; exact dvd_mul_left _ _))
    exact ⟨r,s,by rw [hrs,he],hr,hs,(squarefreeCriterion r s hr hs).mp ⟨x,y,hrs⟩⟩
  · rintro ⟨r,s,he,hr,hs,hg⟩
    obtain ⟨x,y,hxy⟩ := (squarefreeCriterion r s hr hs).mpr hg
    exact ⟨x,y,by rw [← hxy,he]⟩

theorem diagZero (n : ℕ) (hn : 1<n) (hd : ¬16 ∣ n) :
    let L := fun k r s : ℕ => n = 16^k + r*s^2 ∧ Squarefree r ∧ 0 < s ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p=2 ∨ p%8=1 ∨ p%8=3
    Set.ncard {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 = p.2.2.1} = 0 ↔
      ¬∃ k r s, L k r s := by
  let D := {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 = p.2.2.1}
  have hf : D.Finite := (finiteReps n).subset fun _ h => h.1
  have hz : 0 < D.ncard ↔ ∃ k r s : ℕ, (fun k r s : ℕ => n = 16^k + r*s^2 ∧ Squarefree r ∧ 0 < s ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p=2 ∨ p%8=1 ∨ p%8=3) k r s := by
    rw [Set.ncard_pos hf]
    constructor
    · rintro ⟨⟨a,y,z,x⟩,hp,hy⟩
      change y=z at hy
      subst z
      obtain ⟨k,_,he⟩ := extractPow n a y x hp
      exact ⟨k,(diagPrime n k hn hd).mp ⟨x,y,he⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨x,y,he⟩ := (diagPrime n k hn hd).mpr hk
      exact ⟨(4^k,y,y,x),diagPow n k x y he,rfl⟩
  exact (show D.ncard = 0 ↔ ¬0 < D.ncard by omega).trans (not_congr hz)

theorem diagOne (n : ℕ) (hn : 1<n) (hd : ¬16 ∣ n) :
    let L := fun k r s : ℕ => n = 16^k + r*s^2 ∧ Squarefree r ∧ 0 < s ∧
      ∀ p : ℕ, p.Prime → p ∣ r → p=2 ∨ p%8=1 ∨ p%8=3
    Set.ncard {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 = p.2.2.1} = 1 ↔
    ∃ k r s, L k r s ∧
      ((r=1 ∨ r=2 ∨ ∃ p : ℕ, p.Prime ∧ (r=p ∨ r=2*p)) ∧
      (∀ p : ℕ, p.Prime → p ∣ s → ¬ (p%8=1 ∨ p%8=3))) ∧
      ∀ l a b, L l a b → l = k := by
  let D := {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.1 = p.2.2.1}
  have hf : D.Finite := (finiteReps n).subset fun _ h => h.1
  constructor
  · intro ho
    have hall : ∀ {a b}, a ∈ D → b ∈ D → a = b := (Set.ncard_le_one_iff hf).mp (le_of_eq ho)
    obtain ⟨⟨a,y,z,x⟩,hp,hy⟩ := (Set.ncard_pos hf).mp (Nat.zero_lt_one.trans_eq ho.symm)
    change y=z at hy
    subst z
    obtain ⟨k,hak,he⟩ := extractPow n a y x hp
    obtain ⟨r,s,hrs,hr,hs,hg⟩ := (diagPrime n k hn hd).mp ⟨x,y,he⟩
    refine ⟨k,r,s,⟨hrs,hr,hs,hg⟩,(uniqueNorm r s hr hs hg).mp ?_,?_⟩
    · intro b c d e hbc hde
      have eq : (4^k,c,c,b)=(4^k,e,e,d) :=
        hall ⟨diagPow n k b c (by rw [← hbc]; exact hrs),rfl⟩
          ⟨diagPow n k d e (by rw [← hde]; exact hrs),rfl⟩
      simp only [Prod.mk.injEq] at eq
      exact ⟨eq.2.2.2,eq.2.1⟩
    · intro l b c hl
      obtain ⟨d,e,hde⟩ := (diagPrime n l hn hd).mpr ⟨b,c,hl⟩
      have eq : (4^l,e,e,d)=(4^k,y,y,x) :=
        hall ⟨diagPow n l d e hde,rfl⟩ ⟨diagPow n k x y he,rfl⟩
      exact Nat.pow_right_injective (by decide : 2 ≤ 4) (congrArg Prod.fst eq)
  · rintro ⟨k,r,s,⟨he,hr,hs,hg⟩,hu,hl⟩
    obtain ⟨x,y,hxy⟩ := (squarefreeCriterion r s hr hs).mpr hg
    have ht : (4^k,y,y,x) ∈ D := ⟨diagPow n k x y (by rw [← hxy,he]),rfl⟩
    apply Set.ncard_eq_one.mpr
    refine ⟨(4^k,y,y,x),Set.ext ?_⟩
    rintro ⟨a,b,c,d⟩
    constructor
    · rintro ⟨hp,hb⟩
      change b=c at hb
      subst c
      obtain ⟨l,ha,hdb⟩ := extractPow n a b d hp
      obtain ⟨u,v,huv⟩ := (diagPrime n l hn hd).mp ⟨d,b,hdb⟩
      have hkl := hl l u v huv
      subst l
      have he' : r*s^2=d^2+2*b^2 := Nat.add_left_cancel (he.symm.trans hdb)
      obtain ⟨rfl,rfl⟩ := (uniqueNorm r s hr hs hg).mpr hu d b x y he' hxy
      exact Set.mem_singleton_iff.mpr (by rw [ha])
    · intro h
      exact (Set.mem_singleton_iff.mp h).symm ▸ ht

/- The split-prime recurrence has the same shape as the Gaussian
   integer count in proofs/Erdos653.erdos_653.R2.H1.lean. Here we
   derive it directly for integer pairs of norm x²+2y². -/

/- Counts for x²+2y². We work on integer pairs first. For a split prime,
   two multiplication maps cover the new shell. Their overlap consists
   of the pairs divisible by p, giving a second-order recurrence. -/
namespace Binary

private theorem shellFinite (n : ℕ) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    (S n).Finite := by
  have h := Set.finite_Icc (-(n:ℤ)) (n:ℤ)
  apply (h.prod h).subset
  rintro ⟨x,y⟩ he
  change x^2+2*y^2=(n:ℤ) at he
  change (-(n:ℤ) ≤ x ∧ x ≤ n) ∧ (-(n:ℤ) ≤ y ∧ y ≤ n)
  constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

private theorem inj (a b : ℤ) (hp : 0 < a^2+2*b^2) :
    let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
    Function.Injective (F a b) := by
  dsimp only
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change (a*x-2*b*y,b*x+a*y)=(a*u-2*b*v,b*u+a*v) at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  apply Prod.ext
  · change x=u
    apply mul_left_cancel₀ hp.ne'
    linear_combination a*hx + 2*b*hy
  · change y=v
    apply mul_left_cancel₀ hp.ne'
    linear_combination a*hy - b*hx

private theorem image (p n : ℕ) (a b x y : ℤ)
    (hp : 0 < p) (he : a^2+2*b^2=(p:ℤ))
    (hn : x^2+2*y^2=(p:ℤ)*n) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
    (x,y) ∈ F a b '' S n ↔
      (p:ℤ) ∣ a*x+2*b*y ∧ (p:ℤ) ∣ a*y-b*x := by
  constructor
  · rintro ⟨⟨u,v⟩,_,eq⟩
    change (a*u-2*b*v,b*u+a*v)=(x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨⟨u,?_⟩,⟨v,?_⟩⟩
    · linear_combination u*he
    · linear_combination v*he
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have h0 : (p:ℤ) ≠ 0 := by omega
    have hx : a*u-2*b*v=x := by
      apply mul_left_cancel₀ h0
      linear_combination x*he - a*hu + 2*b*hv
    have hy : b*u+a*v=y := by
      apply mul_left_cancel₀ h0
      linear_combination y*he - b*hu - a*hv
    refine ⟨(u,v),?_,Prod.ext hx hy⟩
    change u^2+2*v^2=(n:ℤ)
    apply mul_left_cancel₀ h0
    rw [← hx,← hy] at hn
    linear_combination hn - (u^2+2*v^2)*he

private theorem map_mem (n p : ℕ) (a b : ℤ) (he : a^2+2*b^2=(p:ℤ)) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
    F a b '' S n ⊆ S (p*n) := by
  dsimp only
  rintro _ ⟨⟨x,y⟩,hx,rfl⟩
  change x^2+2*y^2=(n:ℤ) at hx
  change (a*x-2*b*y)^2+2*(b*x+a*y)^2=↑(p*n)
  rw [Nat.cast_mul,← he,← hx]
  ring

private theorem splitUnion (p n : ℕ) (hp : p.Prime) (a b : ℤ)
    (ha : ¬ (p:ℤ) ∣ a) (he : a^2+2*b^2=(p:ℤ)) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
    F a b '' S n ∪ F a (-b) '' S n = S (p*n) := by
  have he' : a^2+2*(-b)^2=(p:ℤ) := by rwa [neg_sq]
  have hpr := Nat.prime_iff_prime_int.mp hp
  refine Set.Subset.antisymm (Set.union_subset (map_mem n p a b he) (map_mem n p a (-b) he')) ?_
  rintro ⟨x,y⟩ hn
  change x^2+2*y^2=↑(p*n) at hn
  rw [Nat.cast_mul] at hn
  have clear (c : ℤ) (hc : a^2+2*c^2=(p:ℤ))
      (hd : (p:ℤ) ∣ a*y-c*x) : (p:ℤ) ∣ a*x+2*c*y := by
    apply Or.resolve_left (hpr.dvd_mul.mp ?_) ha
    rw [show a*(a*x+2*c*y)=(p:ℤ)*x+2*c*(a*y-c*x) by linear_combination x*hc]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  have hd : (p:ℤ) ∣ (a*y-b*x)*(a*y-(-b)*x) := by
    refine ⟨y^2-b^2*n,?_⟩
    linear_combination y^2*he - b^2*hn
  rcases hpr.dvd_mul.mp hd with h|h
  · exact .inl ((image p n a b x y hp.pos he hn).mpr ⟨clear b he h,h⟩)
  · exact .inr ((image p n a (-b) x y hp.pos he' hn).mpr ⟨clear (-b) he' h,h⟩)

private theorem common (p n : ℕ) (hp : p.Prime) (a b : ℤ)
    (ha : ¬ (p:ℤ) ∣ a) (h2 : ¬ (p:ℤ) ∣ 2) (he : a^2+2*b^2=(p:ℤ)) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
    F a b '' S n ∩ F a (-b) '' S n = {z | ∃ u v : ℤ,
      z=((p:ℤ)*u,(p:ℤ)*v) ∧ (n:ℤ)=(p:ℤ)*(u^2+2*v^2)} := by
  have he' : a^2+2*(-b)^2=(p:ℤ) := by rwa [neg_sq]
  have hpr := Nat.prime_iff_prime_int.mp hp
  have strip (x : ℤ) (h : (p:ℤ) ∣ 2*(a*x)) : (p:ℤ) ∣ x :=
    (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h).resolve_left h2)).resolve_left ha
  apply Set.ext
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨h,g⟩
    have hn : x^2+2*y^2=↑(p*n) := map_mem n p a b he h
    rw [Nat.cast_mul] at hn
    obtain ⟨hx,hy⟩ := (image p n a b x y hp.pos he hn).mp h
    obtain ⟨hx',hy'⟩ := (image p n a (-b) x y hp.pos he' hn).mp g
    obtain ⟨u,rfl⟩ := strip x (by
      rw [show 2*(a*x)=(a*x+2*b*y)+(a*x+2*(-b)*y) by ring]
      exact dvd_add hx hx')
    obtain ⟨v,rfl⟩ := strip y (by
      rw [show 2*(a*y)=(a*y-b*((p:ℤ)*u))+(a*y-(-b)*((p:ℤ)*u)) by ring]
      exact dvd_add hy hy')
    refine ⟨u,v,rfl,?_⟩
    apply mul_left_cancel₀ hpr.ne_zero
    linear_combination -hn
  · rintro ⟨u,v,h,hn⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hh : ((p:ℤ)*u)^2+2*((p:ℤ)*v)^2=(p:ℤ)*n := by rw [hn]; ring
    constructor
    · apply (image p n a b _ _ hp.pos he hh).mpr
      exact ⟨⟨a*u+2*b*v,by ring⟩,⟨a*v-b*u,by ring⟩⟩
    · apply (image p n a (-b) _ _ hp.pos he' hh).mpr
      exact ⟨⟨a*u-2*b*v,by ring⟩,⟨a*v+b*u,by ring⟩⟩

private theorem overlap (p n : ℕ) (hp : 0<p) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    Set.ncard {z : ℤ × ℤ | ∃ u v : ℤ,
      z=((p:ℤ)*u,(p:ℤ)*v) ∧ (n:ℤ)=(p:ℤ)*(u^2+2*v^2)} =
    if p ∣ n then (S (n/p)).ncard else 0 := by
  dsimp only
  let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
  let f := fun z : ℤ × ℤ => ((p:ℤ)*z.1,(p:ℤ)*z.2)
  have h0 : (p:ℤ) ≠ 0 := by omega
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ h0 h1) (mul_left_cancel₀ h0 h2)
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp,
      ← Set.ncard_image_of_injective (S m) hi]
    congr 1
    ext z
    constructor
    · rintro ⟨u,v,h,e⟩
      rw [Nat.cast_mul] at e
      exact ⟨(u,v),(mul_left_cancel₀ h0 e).symm,h.symm⟩
    · rintro ⟨⟨u,v⟩,h,rfl⟩
      change u^2+2*v^2=(m:ℤ) at h
      exact ⟨u,v,rfl,by rw [h,Nat.cast_mul]⟩
  · rw [if_neg hd]
    have hz : {z : ℤ × ℤ | ∃ u v : ℤ,
        z=((p:ℤ)*u,(p:ℤ)*v) ∧ (n:ℤ)=(p:ℤ)*(u^2+2*v^2)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨u,v,_,he⟩
      exact hd (Int.natCast_dvd_natCast.mp ⟨_,he⟩)
    rw [hz,Set.ncard_empty]

private theorem recurrence (p n : ℕ) (hp : p.Prime) (hr : p%8=1 ∨ p%8=3) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    (S (p*n)).ncard + (if p ∣ n then (S (n/p)).ncard else 0) = 2*(S n).ncard := by
  dsimp only
  obtain ⟨u,v,hu,hv,he⟩ := positivePrime p hp hr
  have ha : ¬(p:ℤ) ∣ u := by
    rw [Int.natCast_dvd_natCast]
    intro h
    have := Nat.le_of_dvd hu h
    nlinarith
  have h2 : ¬(p:ℤ) ∣ 2 := by
    have hl : 2 < p := by have := hp.two_le; omega
    intro h
    have : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    exact Nat.not_le_of_gt hl (Nat.le_of_dvd (by decide) this)
  have e : (u:ℤ)^2+2*v^2=p := by exact_mod_cast he.symm
  have e' : (u:ℤ)^2+2*(-(v:ℤ))^2=p := by rwa [neg_sq]
  let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
  let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
  have hi := inj u v (by rw [e]; exact_mod_cast hp.pos)
  have hj := inj u (-(v:ℤ)) (by rw [e']; exact_mod_cast hp.pos)
  have h := Set.ncard_union_add_ncard_inter (F u v '' S n) (F u (-(v:ℤ)) '' S n)
    ((shellFinite n).image _) ((shellFinite n).image _)
  rw [splitUnion p n hp u v ha e,common p n hp u v ha h2 e,overlap p n hp.pos,
    Set.ncard_image_of_injective _ hi,Set.ncard_image_of_injective _ hj,← two_mul] at h
  exact h

private theorem splitPower (p m : ℕ) (hp : p.Prime) (hm : ¬p ∣ m)
    (hr : p%8=1 ∨ p%8=3) (e : ℕ) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    (S (p^e*m)).ncard = (e+1)*(S m).ncard := by
  let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
  suffices h : ∀ k : ℕ, (S (p^k*m)).ncard=(k+1)*(S m).ncard ∧
      (S (p^(k+1)*m)).ncard=(k+2)*(S m).ncard from (h e).1
  intro k
  induction k with
  | zero =>
    have h := recurrence p m hp hr
    dsimp only at h
    rw [if_neg hm,add_zero] at h
    exact ⟨by simp,by simpa only [zero_add,pow_one] using h⟩
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have h := recurrence p (p^(k+1)*m) hp hr
    change (S (p*(p^(k+1)*m))).ncard +
      (if p ∣ p^(k+1)*m then (S (p^(k+1)*m/p)).ncard else 0) =
      2*(S (p^(k+1)*m)).ncard at h
    have he : p^(k+1)*m=p*(p^k*m) := by rw [pow_succ',mul_assoc]
    have hdiv : p ∣ p^(k+1)*m := ⟨_,he⟩
    have hc : p^(k+1)*m/p=p^k*m := by rw [he,Nat.mul_div_cancel_left _ hp.pos]
    rw [if_pos hdiv,hc,ih.1,ih.2] at h
    rw [pow_succ' p (k+1),mul_assoc]
    nlinarith only [h]

private theorem twice (n : ℕ) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    (S (2*n)).ncard = (S n).ncard := by
  let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
  let F := fun a b : ℤ => fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)
  have he : (0:ℤ)^2+2*1^2=(↑(2:ℕ):ℤ) := by decide
  have eq : S (2*n)=F 0 1 '' S n := by
    refine Set.Subset.antisymm ?_ (map_mem n 2 0 1 he)
    rintro ⟨x,y⟩ h
    change x^2+2*y^2=↑(2*n) at h
    rw [Nat.cast_mul] at h
    apply (image 2 n 0 1 x y (by decide) he h).mpr
    have hx : (↑(2:ℕ):ℤ) ∣ x^2 := by norm_num at h ⊢; omega
    have := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow hx
    obtain ⟨a,rfl⟩ := this
    exact ⟨⟨y,by norm_num⟩,⟨-a,by norm_num⟩⟩
  change (S (2*n)).ncard=(S n).ncard
  rw [eq,Set.ncard_image_of_injective _ (inj 0 1 (by decide))]

private theorem inertShell (p n : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (hr : ¬(p%8=1 ∨ p%8=3)) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    (S (p*n)).ncard = if p ∣ n then (S (n/p)).ncard else 0 := by
  dsimp only
  rw [← overlap p n hp.pos]
  congr 1
  ext ⟨x,y⟩
  change x^2+2*y^2=↑(p*n) ↔ _
  rw [Nat.cast_mul]
  constructor
  · intro he
    have hd : p ∣ x.natAbs^2+2*y.natAbs^2 := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
        Int.natAbs_sq,Int.natAbs_sq, Nat.cast_ofNat,he]
      exact dvd_mul_right _ _
    obtain ⟨hx,hy⟩ := inert p _ _ hp h2 hr hd
    obtain ⟨a,rfl⟩ := Int.natCast_dvd.mpr hx
    obtain ⟨b,rfl⟩ := Int.natCast_dvd.mpr hy
    refine ⟨a,b,rfl,?_⟩
    apply mul_left_cancel₀ (Nat.prime_iff_prime_int.mp hp).ne_zero
    linear_combination -he
  · rintro ⟨a,b,h,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [he]
    ring

private theorem inertPower (p m : ℕ) (hp : p.Prime) (hm : ¬p ∣ m)
    (h2 : p ≠ 2) (hr : ¬(p%8=1 ∨ p%8=3)) (e : ℕ) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    (S (p^e*m)).ncard = if e%2=0 then (S m).ncard else 0 := by
  dsimp only
  let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
  suffices h : ∀ k : ℕ, (S (p^(2*k)*m)).ncard=(S m).ncard ∧
      (S (p^(2*k+1)*m)).ncard=0 by
    by_cases he : e%2=0
    · rw [if_pos he,show e=2*(e/2) by omega]
      exact (h (e/2)).1
    · rw [if_neg he,show e=2*(e/2)+1 by omega]
      exact (h (e/2)).2
  have step (k : ℕ) : (S (p^(k+2)*m)).ncard=(S (p^k*m)).ncard := by
    have h := inertShell p (p*(p^k*m)) hp h2 hr
    dsimp only at h
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos] at h
    rw [_root_.pow_succ' p (k+1),_root_.pow_succ' p k,mul_assoc,mul_assoc]
    exact h
  intro k
  induction k with
  | zero =>
    have h := inertShell p m hp h2 hr
    dsimp only at h
    rw [if_neg hm] at h
    exact ⟨by simp,by simpa only [mul_zero,zero_add,pow_one] using h⟩
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,show 2*(k+1)=2*k+2 by omega,
      step (2*k+1),step (2*k)]
    exact ih

private theorem factor (p m e : ℕ) (hp : p.Prime) (hm : ¬p ∣ m) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    (S (p^e*m)).ncard = W p e * (S m).ncard := by
  dsimp only
  by_cases hr : p%8=1 ∨ p%8=3
  · rw [if_pos hr]
    exact splitPower p m hp hm hr e
  rw [if_neg hr]
  by_cases h2 : p=2
  · subst p
    rw [if_pos (Or.inl rfl),one_mul]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [_root_.pow_succ' 2 e,mul_assoc,twice]
      exact ih
  have h := inertPower p m hp hm h2 hr e
  dsimp only at h
  simpa only [h2,false_or,ite_mul,one_mul,zero_mul] using h

private theorem prodFactor (m p e : ℕ) (hp : p.Prime) (hm : ¬p ∣ m) (he : 0<e)
    (W : ℕ → ℕ → ℕ) :
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    D (p^e*m) = W p e * D m := by
  have hm0 : m ≠ 0 := fun h => hm (by rw [h]; apply dvd_zero)
  have hp0 := pow_ne_zero e hp.ne_zero
  have hn : p ∉ m.primeFactors := fun h => hm (Nat.mem_primeFactors.mp h).2.1
  dsimp only
  rw [Nat.primeFactors_mul hp0 hm0,Nat.primeFactors_prime_pow he.ne' hp,
    Finset.singleton_union,Finset.prod_insert hn,Nat.factorization_mul hp0 hm0,
    hp.factorization_pow,Finsupp.add_apply,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm,add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hne : p ≠ q := fun h => hn (h ▸ hq)
  rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hne.symm,zero_add]

private theorem first :
    Set.ncard {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = 1} = 2 := by
  have he : {z : ℤ × ℤ | z.1^2+2*z.2^2=1} = {(-1,0),(1,0)} := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · intro h
      have hy : y=0 := by nlinarith [sq_nonneg x]
      subst y
      have hsq : x^2=1^2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
      · exact .inr ⟨h,rfl⟩
      · exact .inl ⟨h,rfl⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  rw [he,Set.ncard_pair (by decide)]

/-- Exact signed representation count at each positive integer.
    A factor 2 does not affect the count. An inert prime to odd exponent
    kills it, and each split prime of exponent e contributes e+1. -/
theorem signedCount (m : ℕ) (hm : 0 < m) :
    let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    (S m).ncard = 2 * D m := by
  let S := fun n : ℕ => {z : ℤ × ℤ | z.1^2 + 2*z.2^2 = (n:ℤ)}
  let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
  let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
  change (S m).ncard=2*D m
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    have h : (S 1).ncard=2 := by simpa [S] using first
    simp [h,D]
  | prime_pow_mul m p e hp hd he ih =>
    have h0 : 0 < m := Nat.pos_of_ne_zero (fun h => hd (by rw [h]; apply dvd_zero))
    have eq : D (p^e*m)=W p e*D m := prodFactor m p e hp hd he W
    have hh : (S (p^e*m)).ncard=W p e*(S m).ncard := factor p m e hp hd
    rw [hh,eq,ih h0]
    ring

private theorem noTwin (x y : ℕ) (hy : 0<y) (he : x^2=2*y^2) : False := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    obtain ⟨k,hk⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x^2 from ⟨_,he⟩)
    subst x
    have h : y^2=2*k^2 := by nlinarith
    exact ih k (by nlinarith) y (by nlinarith) h

theorem finitePairs (m : ℕ) :
    {z : ℕ × ℕ | z.1^2 + 2*z.2^2 = m}.Finite := by
  have h := Set.finite_Iic m
  apply (h.prod h).subset
  rintro ⟨x,y⟩ he
  change x^2+2*y^2=m at he
  change x ≤ m ∧ y ≤ m
  constructor <;> nlinarith

private theorem axis (m : ℕ) (hm : 0 < m) :
    let B := {z : ℕ × ℕ | z.1^2 + 2*z.2^2=m}
    let I := {z | z ∈ B ∧ 0<z.1 ∧ 0<z.2}
    B.ncard ≤ I.ncard+1 := by
  let B := {z : ℕ × ℕ | z.1^2 + 2*z.2^2=m}
  let I := {z | z ∈ B ∧ 0<z.1 ∧ 0<z.2}
  have hb : B.Finite := finitePairs m
  have hi : I ⊆ B := fun _ h => h.1
  have hc : (B \ I).ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff hb.sdiff).mpr
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨h,f⟩ ⟨g,l⟩
    change x^2+2*y^2=m at h
    change u^2+2*v^2=m at g
    have hx : x=0 ∨ y=0 := by
      by_contra! he
      exact f ⟨h,Nat.pos_of_ne_zero he.1,Nat.pos_of_ne_zero he.2⟩
    have hu : u=0 ∨ v=0 := by
      by_contra! he
      exact l ⟨g,Nat.pos_of_ne_zero he.1,Nat.pos_of_ne_zero he.2⟩
    rcases hx with rfl|rfl <;> rcases hu with rfl|rfl
    · exact Prod.ext rfl (by dsimp; nlinarith)
    · exact (noTwin u y (by nlinarith) (by nlinarith)).elim
    · exact (noTwin x v (by nlinarith) (by nlinarith)).elim
    · exact Prod.ext (by dsimp; nlinarith) rfl
  change B.ncard ≤ I.ncard + 1
  have he := Set.ncard_sdiff_add_ncard_of_subset hi hb
  omega

/-- The positive half of the integer shell contains the closed first
    quadrant and a reflected copy of its interior. At most one of the
    two positive axes can be present, so rounding up handles them both. -/
theorem nonnegativeCount (m : ℕ) (hm : 0 < m) :
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    Set.ncard {z : ℕ × ℕ | z.1^2 + 2*z.2^2=m} = (D m+1)/2 := by
  let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
  let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
  let S := {z : ℤ × ℤ | z.1^2 + 2*z.2^2=(m:ℤ)}
  let H := {z | z ∈ S ∧ (0<z.1 ∨ z.1=0 ∧ 0<z.2)}
  let B := {z : ℕ × ℕ | z.1^2 + 2*z.2^2=m}
  let I := {z | z ∈ B ∧ 0<z.1 ∧ 0<z.2}
  let f := fun z : ℕ × ℕ => ((z.1:ℤ),(z.2:ℤ))
  let g := fun z : ℕ × ℕ => ((z.1:ℤ),-(z.2:ℤ))
  let neg := fun z : ℤ × ℤ => (-z.1,-z.2)
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simpa [f] using he
  have hg : Function.Injective g := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simpa [g] using he
  have hneg : Function.Injective neg := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    simpa [neg] using he
  have hh : H.Finite := (shellFinite m).subset fun _ h => h.1
  have hb : B.Finite := finitePairs m
  have hi : I ⊆ B := fun _ h => h.1
  have total : S.ncard=2*H.ncard := by
    have he : S=H ∪ neg '' H := by
      ext ⟨x,y⟩
      constructor
      · intro h
        change x^2+2*y^2=(m:ℤ) at h
        have hz : x≠0 ∨ y≠0 := by
          by_contra! he
          rw [he.1,he.2] at h
          norm_num at h
          omega
        by_cases ht : 0<x ∨ x=0 ∧ 0<y
        · exact .inl ⟨h,ht⟩
        · have hn : (-x)^2+2*(-y)^2=(m:ℤ) := by simpa only [neg_sq] using h
          exact .inr ⟨(-x,-y),⟨hn,show 0 < -x ∨ -x=0 ∧ 0 < -y by omega⟩,by simp [neg]⟩
      · rintro (h | ⟨⟨x,y⟩,h,he⟩)
        · exact h.1
        rw [← he]
        simpa only [S,Set.mem_ofPred_eq,neg,neg_sq] using h.1
    have hd : Disjoint H (neg '' H) := by
      apply Set.disjoint_left.mpr
      rintro _ h ⟨⟨x,y⟩,g,rfl⟩
      have h₁ : 0 < -x ∨ -x=0 ∧ 0 < -y := h.2
      have h₂ : 0 < x ∨ x=0 ∧ 0 < y := g.2
      omega
    rw [he,Set.ncard_union_eq hd hh (hh.image _),Set.ncard_image_of_injective _ hneg,two_mul]
  have half : H.ncard=B.ncard+I.ncard := by
    have he : H=f '' B ∪ g '' I := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hs,ht⟩
        change x^2+2*y^2=(m:ℤ) at hs
        change 0<x ∨ x=0 ∧ 0<y at ht
        have ha : x.natAbs^2+2*y.natAbs^2=m := by
          zify
          rw [sq_abs,sq_abs]
          exact hs
        by_cases hy : 0≤y
        · exact .inl ⟨(x.natAbs,y.natAbs),ha,by simp [f,abs_of_nonneg hy,
            abs_of_nonneg (show 0≤x by omega)]⟩
        · refine .inr ⟨(x.natAbs,y.natAbs),⟨ha,?_,?_⟩,?_⟩
          · change 0<x.natAbs
            omega
          · change 0<y.natAbs
            omega
          · simp [g,abs_of_neg (show y<0 by omega),abs_of_nonneg (show 0≤x by omega)]
      · rintro (⟨⟨a,b⟩,ha,h⟩|⟨⟨a,b⟩,⟨ha,hu,hv⟩,h⟩)
        · rw [← h]
          change a^2+2*b^2=m at ha
          refine ⟨show (a:ℤ)^2+2*(b:ℤ)^2=m by exact_mod_cast ha,?_⟩
          change 0<(a:ℤ) ∨ (a:ℤ)=0 ∧ 0<(b:ℤ)
          have : a≠0 ∨ b≠0 := by
            by_contra! hh
            rw [hh.1,hh.2] at ha
            norm_num at ha
            omega
          omega
        · rw [← h]
          change a^2+2*b^2=m at ha
          change 0<a at hu
          refine ⟨?_,Or.inl (show 0<(a:ℤ) by omega)⟩
          change (a:ℤ)^2+2*(-(b:ℤ))^2=m
          rw [neg_sq]
          exact_mod_cast ha
    have hd : Disjoint (f '' B) (g '' I) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨⟨a,b⟩,_,rfl⟩ ⟨⟨x,y⟩,hy,he⟩
      have hb : -(y:ℤ)=b := congrArg Prod.snd he
      have hv : 0<y := hy.2.2
      omega
    rw [he,Set.ncard_union_eq hd (hb.image _) ((hb.subset hi).image _),
      Set.ncard_image_of_injective _ hf,Set.ncard_image_of_injective _ hg]
  have h₁ : B.ncard ≤ I.ncard+1 := axis m hm
  have h₂ : I.ncard ≤ B.ncard := Set.ncard_le_ncard hi hb
  have all : S.ncard=2*D m := signedCount m hm
  change B.ncard=(D m+1)/2
  omega

/-- Counting only j≥d costs exactly one pair for each small j passing
    a square test. The equality in the filter checks parity and rules out
    truncation of the natural subtraction at the same time. -/
theorem cut (m d : ℕ) :
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
    Set.ncard {z : ℕ × ℕ | z.1^2+2*z.2^2=m ∧ d≤z.1} =
      (D m+1)/2 - E m d := by
  let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
  let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
  let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
  let B := {z : ℕ × ℕ | z.1^2+2*z.2^2=m}
  let L := {z | z ∈ B ∧ z.1<d}
  have hb : B.ncard=(D m+1)/2 := by
    rcases Nat.eq_zero_or_pos m with h|h
    · subst m
      have he : {z : ℕ × ℕ | z.1^2+2*z.2^2=0} = {(0,0)} := by
        ext ⟨x,y⟩
        simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,Prod.mk.injEq]
        constructor
        · intro he
          constructor <;> nlinarith
        · rintro ⟨rfl,rfl⟩
          rfl
      simp [B,he,D]
    · exact nonnegativeCount m h
  have hl : L.ncard=E m d := by
    unfold E
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_congr (fun z _ => z.1)
    · rintro ⟨j,w⟩ ⟨he,hj⟩
      change j^2+2*w^2=m at he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hj,?_⟩
      change m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2
      rw [show (m-j^2)/2=w^2 by omega,Nat.sqrt_eq',he]
    · rintro ⟨j,w⟩ ⟨l,v⟩ ⟨he,_⟩ ⟨hf,_⟩ h
      change j=l at h
      change j^2+2*w^2=m at he
      change l^2+2*v^2=m at hf
      subst l
      exact Prod.ext rfl (by dsimp; nlinarith)
    · intro j hj
      obtain ⟨h,hj'⟩ := Finset.mem_filter.mp hj
      exact ⟨(j,Nat.sqrt ((m-j^2)/2)),⟨hj'.symm,Finset.mem_range.mp h⟩,rfl⟩
  have hs : L ⊆ B := fun _ h => h.1
  have hh : B \ L = {z : ℕ × ℕ | z.1^2+2*z.2^2=m ∧ d≤z.1} := by
    ext z
    simp only [B,L,Set.mem_sdiff,Set.mem_ofPred_eq]
    omega
  have hc := Set.ncard_sdiff_add_ncard_of_subset hs (finitePairs m)
  rw [hh,hl,hb] at hc
  change Set.ncard {z : ℕ × ℕ | z.1^2+2*z.2^2=m ∧ d≤z.1} = (D m+1)/2-E m d
  omega

end Binary

private theorem sumSlices {α : Type} (A : Set α) (ha : A.Finite) (f : α → ℕ) (K : ℕ)
    (hk : ∀ x ∈ A, f x < K) :
    A.ncard = ∑ d ∈ Finset.range K, Set.ncard {x | x ∈ A ∧ f x=d} := by
  suffices h : ∀ k : ℕ, Set.ncard {x | x ∈ A ∧ f x < k} =
      ∑ d ∈ Finset.range k, Set.ncard {x | x ∈ A ∧ f x=d} by
    have eq : {x | x ∈ A ∧ f x < K} = A :=
      Set.ext fun x => ⟨And.left,fun hx => ⟨hx,hk x hx⟩⟩
    rw [← h,eq]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let L := {x | x ∈ A ∧ f x<k}
    let R := {x | x ∈ A ∧ f x=k}
    have hL : L.Finite := ha.subset fun _ h => h.1
    have hR : R.Finite := ha.subset fun _ h => h.1
    have hD : Disjoint L R :=
      Set.disjoint_left.mpr fun _ hl hr => (Nat.ne_of_lt hl.2) hr.2
    have he : {x | x ∈ A ∧ f x < k+1} = L ∪ R := by
      ext x
      by_cases h : x ∈ A <;> simp [L,R,h]
      omega
    rw [he,Set.ncard_union_eq hD hL hR,Finset.sum_range_succ,← ih]

private theorem squareParity (j : ℕ) : j^2%2=j%2 := by
  rw [Nat.pow_mod]
  rcases (show j%2=0 ∨ j%2=1 by omega) with h|h <;> rw [h]

private theorem block (n t d m : ℕ) (hm : 2*(t+2*d)^2+d^2+m=2*n) :
    let A := {p : ℕ × ℕ × ℕ × ℕ |
      p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
      p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n}
    Set.ncard {p | p ∈ A ∧ p.2.2.1-p.2.1=d} =
      Set.ncard {z : ℕ × ℕ | z.1^2+2*z.2^2=m ∧ d≤z.1} := by
  dsimp only
  apply Set.ncard_congr (fun p _ => (p.2.1+p.2.2.1,p.2.2.2))
  · rintro ⟨x,y,z,w⟩ ⟨⟨hy,hx,hs⟩,hd⟩
    change y≤z at hy
    change x+2*y=2*z+t at hx
    change x^2+y^2+z^2+w^2=n at hs
    change z-y=d at hd
    change (y+z)^2+2*w^2=m ∧ d≤y+z
    have hz : z=y+d := by omega
    have ha : x=t+2*d := by omega
    rw [ha,hz] at hs
    rw [hz]
    exact ⟨by linarith only [hm,hs],by omega⟩
  · rintro ⟨x,y,z,w⟩ ⟨a,b,c,e⟩ ⟨⟨hy,hx,_⟩,hd⟩ ⟨⟨hb,ha,_⟩,hd'⟩ he
    simp only [Prod.mk.injEq] at *
    omega
  · rintro ⟨j,w⟩ ⟨he,hj⟩
    change j^2+2*w^2=m at he
    change d≤j at hj
    have hpar : j%2=d%2 := by
      have := squareParity j
      have := squareParity d
      omega
    obtain ⟨y,hy⟩ : ∃ y : ℕ, j=2*y+d := ⟨(j-d)/2,by omega⟩
    subst j
    refine ⟨(t+2*d,y,y+d,w),⟨⟨Nat.le_add_right _ _,?_,?_⟩,?_⟩,?_⟩
    · dsimp
      omega
    · dsimp
      linarith only [hm,he]
    · dsimp
      omega
    · exact Prod.ext (show y+(y+d)=2*y+d by omega) rfl

/-- Count one oriented sector by an arithmetic sum. Q=9n−t² is the
    three-square shell. In the d-th slice, j=y+z and d=z−y satisfy
      (9d+4t)² + 9(j²+2w²) = 2Q.
    The parity of j is then forced. No congruence sieve is omitted. -/
theorem oriented (n t Q : ℕ) (hq : Q+t^2=9*n) (ht : t^2≤n) :
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
    Set.ncard {p : ℕ × ℕ × ℕ × ℕ |
      p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
      p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n} =
    ∑ d ∈ Finset.range ((Nat.sqrt (2*Q)-4*t)/9 + 1),
      let m := (2*Q-(9*d+4*t)^2)/9
      (D m+1)/2 - E m d := by
  let A := {p : ℕ × ℕ × ℕ × ℕ |
      p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
      p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n}
  let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
  let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
  let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
  let K := (Nat.sqrt (2*Q)-4*t)/9 + 1
  let gap := fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1-p.2.1
  have hf : A.Finite := by
    have h := Set.finite_Iic n
    apply (h.prod (h.prod (h.prod h))).subset
    rintro ⟨x,y,z,w⟩ hp
    have hs : x^2+y^2+z^2+w^2=n := hp.2.2
    change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
    have aux (r : ℕ) : r ≤ r^2 := by nlinarith
    have := aux x
    have := aux y
    have := aux z
    have := aux w
    omega
  have bound : ∀ p ∈ A, gap p<K := by
    rintro ⟨x,y,z,w⟩ ⟨hy,hx,hs⟩
    change y≤z at hy
    change x+2*y=2*z+t at hx
    change x^2+y^2+z^2+w^2=n at hs
    let d := z-y
    have hz : z=y+d := by unfold d; omega
    have hx' : x=t+2*d := by unfold d; omega
    rw [hz,hx'] at hs
    have hu : (9*d+4*t)^2 ≤ 2*Q := by
      have he : (9*d+4*t)^2+9*((y+(y+d))^2+2*w^2)=2*Q := by linarith only [hq,hs]
      omega
    have := Nat.le_sqrt'.mpr hu
    change d < (Nat.sqrt (2*Q)-4*t)/9 + 1
    omega
  dsimp only
  rw [sumSlices A hf gap K bound]
  apply Finset.sum_congr rfl
  intro d hd
  have ht' : 4*t ≤ Nat.sqrt (2*Q) := Nat.le_sqrt'.mpr (by linarith only [ht,hq])
  have hd' : d<(Nat.sqrt (2*Q)-4*t)/9 + 1 := Finset.mem_range.mp hd
  have hle : (9*d+4*t)^2≤2*Q := Nat.le_sqrt'.mp (by omega)
  let m := (2*Q-(9*d+4*t)^2)/9
  have hm : 2*(t+2*d)^2+d^2+m=2*n := by
    have e : (9*d+4*t)^2+18*n = 9*(2*(t+2*d)^2+d^2)+2*Q := by
      linarith only [hq]
    unfold m
    omega
  exact (block n t d m hm).trans (Binary.cut m d)

/-- Even a single prescribed value of the linear form and a prescribed
    nonnegative gap z−y allow arbitrarily high multiplicity at unbounded n.
    For that slice choose the residual norm to be 9^e or twice 9^e.
    Only d small first coordinates can be lost. -/
theorem abundant (t d L B : ℕ) :
    ∃ n : ℕ, B<n ∧
      Set.ncard {p : ℕ × ℕ × ℕ × ℕ |
        (p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
          p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n) ∧ p.2.2.1-p.2.1=d} ≥ L := by
  let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
  let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
  let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
  let e := L+B+d+1
  let r := 3^(2*e)
  let m := if d%2=1 then r else 2*r
  have he : 0<e := by unfold e; omega
  have hr : r%2=1 := by
    unfold r
    rw [Nat.pow_mod]
    norm_num
  have h0 : D r=2*e+1 := by
    have hp : Nat.Prime 3 := by decide
    have h : D (3^(2*e)*1) = W 3 (2*e) * D 1 :=
      Binary.prodFactor 1 3 (2*e) hp (by decide) (by omega) W
    simpa [r,D,W] using h
  have h1 : D m=2*e+1 := by
    unfold m
    split
    · exact h0
    · have h : D (2^1*r)=W 2 1*D r :=
        Binary.prodFactor r 2 1 Nat.prime_two (by omega) (by decide) W
      rw [h0,pow_one] at h
      simpa [W] using h
  have hr' : 2*e+1 ≤ r := by
    have aux (i : ℕ) : i+1≤3^i := by
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ]; omega
    exact aux (2*e)
  have hm : 2*e+1 ≤ m := by unfold m; split <;> omega
  have hpar : (d^2+m)%2=0 := by
    have := squareParity d
    unfold m
    split <;> omega
  let n := (t+2*d)^2+(d^2+m)/2
  have hc : 2*(t+2*d)^2+d^2+m=2*n := by unfold n; omega
  have hl : E m d ≤ d := by
    unfold E
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range d)
  refine ⟨n,by unfold e at hm; omega,?_⟩
  have hi := (block n t d m hc).trans (Binary.cut m d)
  apply le_trans _ (le_of_eq hi.symm)
  change L ≤ (D m+1)/2-E m d
  rw [h1]
  unfold e
  omega

theorem unbounded (L B : ℕ) : ∃ n : ℕ, B<n ∧ L ≤ a n := by
  obtain ⟨n,hn,h⟩ := abundant 1 1 L B
  refine ⟨n,hn,le_trans h (Set.ncard_le_ncard ?_ (finiteReps n))⟩
  rintro ⟨x,y,z,w⟩ ⟨⟨_,ht,hs⟩,_⟩
  change x+2*y=2*z+1 at ht
  exact ⟨⟨0,show (x:ℤ)+2*y-2*z=4^0 by rw [pow_zero]; omega⟩,hs⟩

end

/-- A second representation from an integer reflection fixing z and
    the linear form. This applies to both diagonal and general tuples. -/
theorem reflect (n x y z w : ℕ) (hp : P n x y z w) (r d : ℤ)
    (hr : r ≠ 0) (hx : 2*r ≤ x) (hy : 0 ≤ (y:ℤ)+r)
    (h : (5+d^2)*r = 2*(2*(x:ℤ)-y-d*w)) : 1 < a n := by
  let X := ((x:ℤ)-2*r).toNat
  let Y := ((y:ℤ)+r).toNat
  let W := ((w:ℤ)+d*r).natAbs
  have hX : (X:ℤ) = (x:ℤ)-2*r := by unfold X; omega
  have hY : (Y:ℤ) = (y:ℤ)+r := by unfold Y; omega
  apply (Set.one_lt_ncard_iff (finiteReps n)).mpr
  refine ⟨(x,y,z,w),(X,Y,z,W),hp,?_,?_⟩
  · obtain ⟨⟨k,hk⟩,hs⟩ := hp
    change P n X Y z W
    refine ⟨⟨k,by omega⟩,?_⟩
    zify at hs ⊢
    unfold W
    rw [hX,hY,Int.natCast_natAbs,sq_abs]
    linear_combination hs + r*h
  · intro e
    have : x=X := congrArg Prod.fst e
    omega

theorem reflectedFamily (k j : ℕ) (hj : 0 < j) :
    1 < a (16^k + 2*(2*4^k+3*j)^2) := by
  let t : ℕ := 4^k
  let b := 2*t+3*j
  have h0 : (0:ℤ) ≤ t := Int.natCast_nonneg t
  apply reflect _ t b b 0 _ (-(j:ℤ)) 1
  · omega
  · omega
  · unfold b
    omega
  · unfold b
    push_cast
    ring
  · refine ⟨⟨k,?_⟩,?_⟩
    · unfold t
      push_cast
      ring
    · have he : t^2=16^k := by unfold t; rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
      change t^2+b^2+b^2+0^2=16^k+2*b^2
      rw [he]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/reductions/mo-302465.R1.H2.R2.lean#L21-L590 (via LTS Wiki)
-- Credit: @jh005479-sudo for the adaptation of the following three-square proof.
-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre



/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a39c961ee83f72ba267f00101991a6900be37e0/reductions/mo-302465.R1.H2.R2.lean#L562-L588 (via LTS Wiki)
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x^2+y^2+z^2=n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H1Legendre

/-- The fixed-power rule avoids the forbidden three-square classes.
    Even the case 8 mod 16 has just one removable factor of four. -/
private theorem admissible (Q : ℕ)
    (h : (Q%4≠0 ∧ Q%8≠7) ∨ Q%16=8) :
    ∀ a b : ℕ, Q≠4^a*(8*b+7) := by
  rintro (_|(_|a)) b hq
  · simp only [pow_zero,one_mul] at hq
    omega
  · rw [pow_one] at hq
    omega
  · have hd : 16 ∣ Q := ⟨4^a*(8*b+7),by rw [hq,pow_succ,pow_succ]; ring⟩
    omega

private theorem mod3sq (x : ℕ) :
    (3 ∣ x ∧ x^2%3=0) ∨ (¬3 ∣ x ∧ x^2%3=1) := by
  rw [Nat.pow_mod]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h
  · exact .inl ⟨by omega,by rw [h]⟩
  · exact .inr ⟨by omega,by rw [h]⟩
  · exact .inr ⟨by omega,by rw [h]⟩

private theorem signedRoots (Q : ℕ) (hq : Q%3=2)
    (h : ∃ x y z : ℕ, x^2+y^2+z^2=Q) :
    ∃ u v : ℤ, ∃ w : ℕ, v ≤ u ∧ u%3=2 ∧ v%3=2 ∧
      u^2+v^2+9*(w:ℤ)^2=(Q:ℤ) := by
  obtain ⟨a,b,c,he⟩ := h
  have swap : ∃ x y z : ℕ, x^2+y^2+z^2=Q ∧ ¬3 ∣ x ∧ ¬3 ∣ y ∧ 3 ∣ z := by
    rcases mod3sq a with ha|ha <;> rcases mod3sq b with hb|hb <;>
      rcases mod3sq c with hc|hc <;> first | omega |
      exact ⟨b,c,a,by linarith only [he],hb.1,hc.1,ha.1⟩ |
      exact ⟨a,c,b,by linarith only [he],ha.1,hc.1,hb.1⟩ |
      exact ⟨a,b,c,he,ha.1,hb.1,hc.1⟩
  obtain ⟨x,y,z,hh,hx,hy,w,rfl⟩ := swap
  have sign (m : ℕ) (hm : ¬3 ∣ m) : ∃ u : ℤ, u%3=2 ∧ u^2=(m:ℤ)^2 := by
    by_cases h : (m:ℤ)%3=2
    · exact ⟨m,h,rfl⟩
    · exact ⟨-(m:ℤ),by omega,neg_sq _⟩
  obtain ⟨u,hu,h1⟩ := sign x hx
  obtain ⟨v,hv,h2⟩ := sign y hy
  zify at hh
  rcases le_total v u with h|h
  · exact ⟨u,v,w,h,hu,hv,by linarith only [hh,h1,h2]⟩
  · exact ⟨v,u,w,h,hv,hu,by linarith only [hh,h1,h2]⟩

/-- At all scales the residue choice produces a signed lattice point.
    Ordering the two coordinates also imposes y+z≥0. The extra sector
    restrictions and multiplicity are the substantive issue. -/
theorem signedExistence (n : ℕ) (hn : 1<n) (hd : ¬16 ∣ n) :
    let t : ℕ := if n%8≠0 ∧ n%4≠1 then 1 else 4
    ∃ x y z : ℤ, ∃ w : ℕ, 0≤y+z ∧ x+2*y-2*z=t ∧
      x^2+y^2+z^2+(w:ℤ)^2=n := by
  intro t
  let Q := 9*n-t^2
  have hq : Q+t^2=9*n ∧ Q%3=2 ∧ ((Q%4≠0 ∧ Q%8≠7) ∨ Q%16=8) := by
    unfold Q t
    split <;> norm_num <;> omega
  have he := OMAmo302465R1H1Legendre.legendre_three_squares Q (admissible Q hq.2.2)
  obtain ⟨u,v,w,hvu,hu,hv,hw⟩ := signedRoots Q hq.2.1 he
  have ht : (t:ℤ)%3=1 := by unfold t; split <;> decide
  have hh : (t:ℤ)^2+u^2+v^2+9*(w:ℤ)^2=9*n := by
    have h := hq.1
    zify at h
    linarith only [hw,h]
  have hi := integral t u v w n ht hu hv hh
  let x := ((t:ℤ)+2*u+2*v)/9
  let y := (2*(t:ℤ)+u-2*v)/9
  let z := (-(2*(t:ℤ))+2*u-v)/9
  have h1 : (t:ℤ) = x+2*y-2*z := by unfold x y z; omega
  have h2 : u=2*x+y+2*z := by unfold x y z; omega
  have h3 : v=2*x-2*y-z := by unfold x y z; omega
  refine ⟨x,y,z,w,by omega,h1.symm,?_⟩
  rw [h1,h2,h3] at hh
  linarith only [hh]

/- Finite verification. A bit at index r encodes a norm counted back
   from the upper endpoint. Separate the two parities, then sweep the
   last square. The second mask records hits at distinct last roots.
   The explicit witnesses cover positions omitted by the truncated
   masks. Every window is a closed arithmetic check in the kernel. -/

/- Reverse the indices so that a right shift automatically discards any
   triple whose norm is too large. Only the implication from a marked
   position to a witness is needed. -/
private theorem backwards (q : ℕ → ℕ) (hq : Monotone q) (d a r : ℕ)
    (hit : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun k f j =>
        let h := (1 : ℕ) <<< k
        let b := j+h
        let e := b-1
        f b ||| (f j <<< (q (e+h) - q e))) d a).testBit r = true) :
    ∃ j : ℕ, r + q j = q (a + ((1:ℕ) <<< d) - 1) := by
  induction d generalizing a r with
  | zero =>
    change (1:ℕ).testBit r = true at hit
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    exact ⟨a, by simp [he]⟩
  | succ d ih =>
    let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun k f j =>
        let h := (1 : ℕ) <<< k
        let b := j+h
        let e := b-1
        f b ||| (f j <<< (q (e+h) - q e))) d
    let h := (1 : ℕ) <<< d
    let b := a+h
    let e := b-1
    have hp : 0 < h := by unfold h; rw [Nat.one_shiftLeft]; positivity
    have hn : (1:ℕ) <<< (d+1) = h+h := by
      unfold h
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_succ, Nat.mul_two]
    have he : a+((1:ℕ) <<< (d+1))-1 = e+h := by unfold e b; omega
    rw [he]
    change (f b ||| (f a <<< (q (e+h) - q e))).testBit r = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hr|hl
    · obtain ⟨j,hj⟩ := ih b r hr
      have hh : b+((1:ℕ) <<< d)-1 = e+h := by change b+h-1=b-1+h; unfold b; omega
      exact ⟨j,by rw [hh] at hj; exact hj⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hl
      obtain ⟨j,hj⟩ := ih a _ hl.2
      change r-(q (e+h)-q e)+q j=q e at hj
      have := hq (Nat.le_add_right e h)
      exact ⟨j,by omega⟩

private theorem orScan (f : ℕ → ℕ) (d r : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 0
      (fun i c => c ||| f i) d).testBit r = true) : ∃ i : ℕ, (f i).testBit r = true := by
  induction d with
  | zero => change (0:ℕ).testBit r = true at h; simp at h
  | succ d ih =>
    let s := Nat.rec (motive := fun _ => ℕ) 0 (fun i c => c ||| f i) d
    change (s ||| f d).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih (fun ht => ⟨d,ht⟩)

/-- The two accumulators count different shifts. No duplicate index can
    contribute both hits at a position. -/
private theorem twoHits (f : ℕ → ℕ) (d r : ℕ) :
    let p := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
      (fun i a => (a.1 ||| f i, a.2 ||| (a.1 &&& f i))) d
    (p.1.testBit r = true → ∃ i : ℕ, i < d ∧ (f i).testBit r = true) ∧
    (p.2.testBit r = true → ∃ i j : ℕ, i < j ∧ (f i).testBit r = true ∧ (f j).testBit r = true) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let p := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
      (fun i a => (a.1 ||| f i, a.2 ||| (a.1 &&& f i))) d
    constructor
    · intro h
      change (p.1 ||| f d).testBit r = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨i,hi,hf⟩ := ih.1 h
        exact ⟨i,by omega,hf⟩
      · exact ⟨d,by omega,h⟩
    · intro h
      change (p.2 ||| (p.1 &&& f d)).testBit r = true at h
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
      rcases h with h|⟨hl,hr⟩
      · exact ih.2 h
      · obtain ⟨i,hi,hf⟩ := ih.1 hl
        exact ⟨i,d,hi,hf,hr⟩

/-- A set bit represents x²+y²+z², up to the low bit p. Write
    z−y=2k+i, y=j−k, z=j+k+i. We may round the minimum j up to a multiple
    of eight so that eight consecutive columns can use the same mask. -/
private theorem column (i t p rad length B : ℕ) (hi : i ≤ 1) (ht : (t*t+i)%2=p)
    (hB : ∀ r : ℕ, B.testBit r = true → ∃ j : ℕ, r + j*(j+i) = rad) :
    let q := fun j : ℕ => j*(j+i)
    let line := Nat.rec (motive := fun _ => ℕ) 0
      (fun a c =>
        let k := length - (a+1)
        let u := q k
        let m := t+(4*k+2*i)
        let g := u+(m*m+i)/2
        let v := q (8*((k+7)/8))
        let row := B &&& (((1:ℕ) <<< (rad+1-v))-1)
        c ||| (row >>> g)) length
    ∀ r : ℕ, line.testBit r = true →
      ∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+t ∧ x^2+y^2+z^2+2*r=2*rad+p := by
  intro q line r h
  let F := fun a : ℕ =>
    let k := length - (a+1)
    let u := q k
    let m := t+(4*k+2*i)
    let g := u+(m*m+i)/2
    let v := q (8*((k+7)/8))
    let row := B &&& (((1:ℕ) <<< (rad+1-v))-1)
    row >>> g
  obtain ⟨a,ha⟩ := orScan F length r h
  let k := length - (a+1)
  let m := t+(4*k+2*i)
  let g := q k+(m*m+i)/2
  let v := q (8*((k+7)/8))
  change ((B &&& (((1:ℕ) <<< (rad+1-v))-1)) >>> g).testBit r = true at ha
  rw [Nat.testBit_shiftRight,Nat.testBit_and,Bool.and_eq_true,
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at ha
  obtain ⟨j,hj⟩ := hB _ ha.1
  have hkj : k ≤ j := by
    have hd : k ≤ 8*((k+7)/8) := by omega
    have hq : q k ≤ v := Nat.mul_le_mul hd (Nat.add_le_add_right hd i)
    have hi' : q k ≤ j*(j+i) := by omega
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right h (show 0 < k+i by omega)
    have hh : j*(j+i) ≤ j*(k+i) := Nat.mul_le_mul_left _ (by omega)
    unfold q at hi'
    omega
  have hm : m*m+i = 2*((m*m+i)/2)+p := by
    have he : m*m+i = (t*t+i)+2*((2*k+i)*(m+t)) := by unfold m; ring
    omega
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hkj
  refine ⟨m,y,j+k+i,by omega,by unfold m; omega,?_⟩
  have hii : i*i=i := by rcases (show i=0 ∨ i=1 by omega) with h0|h0 <;> rw [h0]
  change (k*(k+i)+(m*m+i)/2) + r + j*(j+i) = rad at hj
  have he : m^2+y^2+(j+k+i)^2+2*r =
      m*m + i*i + 2*k*(k+i) + 2*(j*(j+i)) + 2*r := by rw [hy]; ring
  rw [he,hii]
  linarith only [hm,hj]

private theorem baseMask (depth rad i : ℕ)
    (hle : rad ≤ (((1:ℕ) <<< depth)-1)*((((1:ℕ) <<< depth)-1)+i)) :
    let q := fun j : ℕ => j*(j+i)
    let marks := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun d f a =>
        let h := (1:ℕ) <<< d
        let b := a+h
        let e := b-1
        f b ||| (f a <<< (q (e+h) - q e))) depth 0
    let top := q (((1:ℕ) <<< depth)-1)
    let B := marks >>> (top-rad)
    ∀ r : ℕ, B.testBit r = true → ∃ j : ℕ, r + j*(j+i) = rad := by
  intro q marks top B r hr
  have hmono : Monotone q := fun _ _ h => Nat.mul_le_mul h (Nat.add_le_add_right h _)
  unfold B at hr
  rw [Nat.testBit_shiftRight] at hr
  obtain ⟨j,hj⟩ := backwards q hmono depth 0 _ hr
  rw [zero_add] at hj
  change rad ≤ top at hle
  change top-rad+r+j*(j+i)=top at hj
  exact ⟨j,by omega⟩

private theorem family {A : ℕ → Prop} (u depth rad length : ℕ)
    (hle : rad ≤ (((1:ℕ) <<< depth)-1)*(((1:ℕ) <<< depth)-1))
    (hA : ∀ x y z : ℕ, y ≤ z →
      x+2*y=2*z+u →
      A (x^2+y^2+z^2)) :
    let q := fun (i j : ℕ) => Nat.mul j (Nat.add j i)
    let marks := fun (i : ℕ) =>
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun d f a =>
          let h := Nat.shiftLeft 1 d
          let b := Nat.add a h
          let e := Nat.sub b 1
          Nat.lor (f b) (Nat.shiftLeft (f a) (Nat.sub (q i (Nat.add e h)) (q i e)))) depth 0
    let line := fun i t =>
      let top := q i (Nat.sub (Nat.shiftLeft 1 depth) 1)
      let B := Nat.shiftRight (marks i) (Nat.sub top rad)
      Nat.rec (motive := fun _ => ℕ) 0
        (fun a c =>
          let k := Nat.sub length (Nat.add a 1)
          let u := q i k
          let m := Nat.add t (Nat.add (Nat.mul 4 k) (Nat.mul 2 i))
          let g := Nat.add u (Nat.div (Nat.add (Nat.mul m m) i) 2)
          let v := q i (Nat.mul 8 (Nat.div (Nat.add k 7) 8))
          let row := Nat.land B (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.add rad 1) v)) 1)
          Nat.lor c (Nat.shiftRight row g)) length
    let t := u
    let even := line (t*t%2) t
    let odd := line (1-t*t%2) t
    (∀ r : ℕ, even.testBit r = true → ∃ s, A s ∧ s+2*r=2*rad) ∧
    (∀ r : ℕ, odd.testBit r = true → ∃ s, A s ∧ s+2*r=2*rad+1) := by
  intro q marks line t even odd
  have hit (i t' p : ℕ) (hi : i ≤ 1) (ht : (t'*t'+i)%2=p)
      (r : ℕ) (hr : (line i t').testBit r = true) :
      ∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+t' ∧ x^2+y^2+z^2+2*r=2*rad+p := by
    let top := q i (((1:ℕ) <<< depth)-1)
    let B := marks i >>> (top-rad)
    have hl : rad ≤ top := le_trans hle (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    exact column i t' p rad length B hi ht (baseMask depth rad i hl) r hr
  constructor
  · intro r h
    obtain ⟨x,y,z,hy,hx,he⟩ := hit (t*t%2) t 0 (by omega) (by omega) r h
    exact ⟨_,hA x y z hy hx,by simpa using he⟩
  · intro r h
    obtain ⟨x,y,z,hy,hx,he⟩ := hit (1-t*t%2) t 1 (by omega) (by omega) r h
    exact ⟨_,hA x y z hy hx,he⟩

private theorem runHits {A : ℕ → Prop} (even odd rad base lo count : ℕ)
    (h0 : ∀ r : ℕ, even.testBit r = true → ∃ s, A s ∧ s+2*r=2*rad)
    (h1 : ∀ r : ℕ, odd.testBit r = true → ∃ s, A s ∧ s+2*r=2*rad+1) :
    let run := fun (p : ℕ) =>
      let band := fun w =>
        let v := Nat.add (Nat.mul w w) p
        let s := Nat.add rad (Nat.div (Nat.add v 1) 2)
        let bits := if Nat.mod v 2 = 0 then even else odd
        if s ≤ base then Nat.shiftLeft bits (Nat.sub base s)
        else Nat.shiftRight bits (Nat.sub s base)
      let sweep := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
        (fun i a =>
          let b := band (Nat.add lo i)
          (Nat.lor a.1 b, Nat.lor a.2 (Nat.land a.1 b))) count
      sweep.2
    ∀ p r : ℕ, (run p).testBit r = true →
    ∀ n : ℕ, n+2*r+p=2*base →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  intro run p r hr n hn
  let band := fun w =>
    let v := Nat.add (Nat.mul w w) p
    let s := Nat.add rad (Nat.div (Nat.add v 1) 2)
    let bits := if Nat.mod v 2 = 0 then even else odd
    if s ≤ base then Nat.shiftLeft bits (Nat.sub base s)
    else Nat.shiftRight bits (Nat.sub s base)
  have hband (w : ℕ) (h : (band w).testBit r = true) : ∃ a, A a ∧ a+w^2=n := by
    let v := w*w+p
    let s := rad+(v+1)/2
    let bits := if v%2=0 then even else odd
    have take (k : ℕ) (hk : bits.testBit k = true) : ∃ a, A a ∧ a+2*k=2*rad+v%2 := by
      unfold bits at hk
      split at hk
      · rename_i hz
        rw [hz,Nat.add_zero]
        exact h0 _ hk
      · rename_i hz
        rw [show v%2=1 by omega]
        exact h1 _ hk
    change (if s ≤ base then bits <<< (base-s) else bits >>> (s-base)).testBit r = true at h
    rw [pow_two]
    have hv : 2*s=2*rad+(w*w+p)+v%2 := by unfold s v; omega
    split at h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨a,ha,he⟩ := take _ h.2
      exact ⟨a,ha,by omega⟩
    · rw [Nat.testBit_shiftRight] at h
      obtain ⟨a,ha,he⟩ := take _ h
      exact ⟨a,ha,by omega⟩
  obtain ⟨i,j,hij,hi,hj⟩ := (twoHits (fun i => band (lo+i)) count r).2 hr
  exact ⟨lo+i,lo+j,by omega,hband _ hi,hband _ hj⟩

/-- Each extra 80-bit record stores two triples and their final coordinates.
    The equal norms, strict ordering of the roots and parity are checked here. -/
private theorem extraHits {A : ℕ → Prop} (u base tape size : ℕ)
    (hA : ∀ x y z : ℕ, y ≤ z →
      x+2*y=2*z+u →
      A (x^2+y^2+z^2)) :
    let read := fun (v : ℕ) =>
      let t := u
      let d := v/2%2048
      let y := v/4096%4096
      let w := v/16777216
      let x := t+2*d
      let z := y+d
      (x*x+y*y+z*z,w)
    let patch := fun (p i : ℕ) =>
      let a := tape >>> (80*i)
      let u := read (a%1099511627776)
      let v := read (a/1099511627776%1099511627776)
      let n := u.1+u.2*u.2
      if n=v.1+v.2*v.2 ∧ v.2 < u.2 ∧ n ≤ 2*base ∧ n%2=p then
        (1:ℕ) <<< ((2*base-n)/2)
      else 0
    let fill := fun p => Nat.rec (motive := fun _ => ℕ) 0
      (fun i c => c ||| patch p i) size
    ∀ p r : ℕ, (fill p).testBit r = true →
    ∀ n : ℕ, n+2*r+p=2*base →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  intro read patch fill p r h n hn
  have hr (v : ℕ) : A (read v).1 := by
    let t : ℕ := u
    let d := v/2%2048
    let y := v/4096%4096
    let x := t+2*d
    let z := y+d
    have he : (read v).1 = x^2+y^2+z^2 := by
      change x*x+y*y+z*z = _
      simp only [pow_two]
    rw [he]
    apply hA _ _ _ (by unfold z; omega)
    unfold x t z
    omega
  obtain ⟨i,hi⟩ := orScan (patch p) size r h
  let a := tape >>> (80*i)
  let u := read (a%1099511627776)
  let v := read (a/1099511627776%1099511627776)
  let m := u.1+u.2*u.2
  change (if m=v.1+v.2*v.2 ∧ v.2 < u.2 ∧ m ≤ 2*base ∧ m%2=p then
    (1:ℕ) <<< ((2*base-m)/2) else 0).testBit r = true at hi
  split at hi
  · rename_i he
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hi
    have eq : m=n := by omega
    refine ⟨v.2,u.2,he.2.1,⟨v.1,hr _,?_⟩,⟨u.1,hr _,?_⟩⟩
    · rw [pow_two,← he.1,eq]
    · rw [pow_two]; exact eq
  · simp at hi

private theorem multiple (s d r : ℕ)
    (hit : (Nat.rec (motive := fun _ => ℕ) 1
      (fun i a => a ||| (a <<< (s <<< i))) d).testBit r = true) :
    ∃ j : ℕ, r=s*j := by
  induction d generalizing r with
  | zero =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    exact ⟨0,by rw [he,Nat.mul_zero]⟩
  | succ d ih =>
    let a := Nat.rec (motive := fun _ => ℕ) 1 (fun i a => a ||| (a <<< (s <<< i))) d
    change (a ||| (a <<< (s <<< d))).testBit r = true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hit|hit
    · exact ih _ hit
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq] at hit
      obtain ⟨j,hj⟩ := ih _ hit.2
      exact ⟨j+2^d,by rw [Nat.mul_add]; omega⟩

/-- With u=1 use the five residues 2,3,4,6,7 modulo 8.
    With u=2 use residue 2 modulo 4 on the quarter-scale interval.
    With u=4 use residue 1 modulo 4. -/
private theorem window (u depth rad length base width lo count height tape size : ℕ)
    (hb : base%4=0) (hd : rad ≤ (((1:ℕ) <<< depth)-1)*(((1:ℕ) <<< depth)-1))
    (test :
      let q := fun (i j : ℕ) => Nat.mul j (Nat.add j i)
      let marks := fun (i : ℕ) =>
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun d f a =>
            let h := Nat.shiftLeft 1 d
            let b := Nat.add a h
            let e := Nat.sub b 1
            Nat.lor (f b) (Nat.shiftLeft (f a) (Nat.sub (q i (Nat.add e h)) (q i e)))) depth 0
      let line := fun i t =>
        let top := q i (Nat.sub (Nat.shiftLeft 1 depth) 1)
        let B := Nat.shiftRight (marks i) (Nat.sub top rad)
        Nat.rec (motive := fun _ => ℕ) 0
          (fun a c =>
            let k := Nat.sub length (Nat.add a 1)
            let u := q i k
            let m := Nat.add t (Nat.add (Nat.mul 4 k) (Nat.mul 2 i))
            let g := Nat.add u (Nat.div (Nat.add (Nat.mul m m) i) 2)
            let v := q i (Nat.mul 8 (Nat.div (Nat.add k 7) 8))
            let row := Nat.land B (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.add rad 1) v)) 1)
            Nat.lor c (Nat.shiftRight row g)) length
      let t := u
      let even := line (t*t%2) t
      let odd := line (1-t*t%2) t
      let run := fun (p : ℕ) =>
        let band := fun w =>
          let v := Nat.add (Nat.mul w w) p
          let s := Nat.add rad (Nat.div (Nat.add v 1) 2)
          let bits := if Nat.mod v 2 = 0 then even else odd
          if s ≤ base then Nat.shiftLeft bits (Nat.sub base s)
          else Nat.shiftRight bits (Nat.sub s base)
        let sweep := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
          (fun i a =>
            let b := band (Nat.add lo i)
            (Nat.lor a.1 b, Nat.lor a.2 (Nat.land a.1 b))) count
        sweep.2
      let read := fun (v : ℕ) =>
        let t := u
        let d := v/2%2048
        let y := v/4096%4096
        let w := v/16777216
        let x := t+2*d
        let z := y+d
        (x*x+y*y+z*z,w)
      let patch := fun (p i : ℕ) =>
        let a := tape >>> (80*i)
        let u := read (a%1099511627776)
        let v := read (a/1099511627776%1099511627776)
        let n := u.1+u.2*u.2
        if n=v.1+v.2*v.2 ∧ v.2 < u.2 ∧ n ≤ 2*base ∧ n%2=p then
          (1:ℕ) <<< ((2*base-n)/2)
        else 0
      let fill := fun p => Nat.rec (motive := fun _ => ℕ) 0
        (fun i c => c ||| patch p i) size
      let step : ℕ := if u=1 then 4 else 2
      let excl := Nat.rec (motive := fun _ => ℕ) 1
        (fun i a => Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft step i))) height
      let full := Nat.sub (Nat.shiftLeft 1 width) 1
      let X := if u=1 ∨ u=2 then Nat.lor (Nat.lor (run 0) (fill 0)) excl else full
      let half := Nat.rec (motive := fun _ => ℕ) 1
        (fun i a => Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 2 i))) height
      let skip := if u=1 then half <<< 1 else half
      let Y := if u=2 then full else Nat.lor (Nat.lor (run 1) (fill 1)) skip
      Nat.land (Nat.land X Y) full = full) :
    let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧
          x+2*y=2*z+u ∧
          x^2+y^2+z^2=s
    ∀ n : ℕ, 2*(base-width) < n → n ≤ 2*base →
      (if u=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if u=2 then n%4=2 else n%4=1) →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  intro A n hlow hhigh hm
  have hA : ∀ x y z : ℕ, y ≤ z →
      x+2*y=2*z+u →
      A (x^2+y^2+z^2) := fun x y z hy hx => ⟨x,y,z,hy,hx,rfl⟩
  let q := fun (i j : ℕ) => Nat.mul j (Nat.add j i)
  let marks := fun (i : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun d f a =>
        let h := Nat.shiftLeft 1 d
        let b := Nat.add a h
        let e := Nat.sub b 1
        Nat.lor (f b) (Nat.shiftLeft (f a) (Nat.sub (q i (Nat.add e h)) (q i e)))) depth 0
  let line := fun i t =>
    let top := q i (Nat.sub (Nat.shiftLeft 1 depth) 1)
    let B := Nat.shiftRight (marks i) (Nat.sub top rad)
    Nat.rec (motive := fun _ => ℕ) 0
      (fun a c =>
        let k := Nat.sub length (Nat.add a 1)
        let u := q i k
        let m := Nat.add t (Nat.add (Nat.mul 4 k) (Nat.mul 2 i))
        let g := Nat.add u (Nat.div (Nat.add (Nat.mul m m) i) 2)
        let v := q i (Nat.mul 8 (Nat.div (Nat.add k 7) 8))
        let row := Nat.land B (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.add rad 1) v)) 1)
        Nat.lor c (Nat.shiftRight row g)) length
  let t := u
  let even := line (t*t%2) t
  let odd := line (1-t*t%2) t
  let run := fun (p : ℕ) =>
    let band := fun w =>
      let v := Nat.add (Nat.mul w w) p
      let s := Nat.add rad (Nat.div (Nat.add v 1) 2)
      let bits := if Nat.mod v 2 = 0 then even else odd
      if s ≤ base then Nat.shiftLeft bits (Nat.sub base s)
      else Nat.shiftRight bits (Nat.sub s base)
    let sweep := Nat.rec (motive := fun _ => ℕ × ℕ) (0,0)
      (fun i a =>
        let b := band (Nat.add lo i)
        (Nat.lor a.1 b, Nat.lor a.2 (Nat.land a.1 b))) count
    sweep.2
  let read := fun (v : ℕ) =>
    let t := u
    let d := v/2%2048
    let y := v/4096%4096
    let w := v/16777216
    let x := t+2*d
    let z := y+d
    (x*x+y*y+z*z,w)
  let patch := fun (p i : ℕ) =>
    let a := tape >>> (80*i)
    let u := read (a%1099511627776)
    let v := read (a/1099511627776%1099511627776)
    let n := u.1+u.2*u.2
    if n=v.1+v.2*v.2 ∧ v.2 < u.2 ∧ n ≤ 2*base ∧ n%2=p then
      (1:ℕ) <<< ((2*base-n)/2)
    else 0
  let fill := fun p => Nat.rec (motive := fun _ => ℕ) 0
    (fun i c => c ||| patch p i) size
  let step : ℕ := if u=1 then 4 else 2
  let excl := Nat.rec (motive := fun _ => ℕ) 1
    (fun i a => Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft step i))) height
  let full := Nat.sub (Nat.shiftLeft 1 width) 1
  let X := if u=1 ∨ u=2 then Nat.lor (Nat.lor (run 0) (fill 0)) excl else full
  let half := Nat.rec (motive := fun _ => ℕ) 1
    (fun i a => Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 2 i))) height
  let skip := if u=1 then half <<< 1 else half
  let Y := if u=2 then full else Nat.lor (Nat.lor (run 1) (fill 1)) skip
  change (X &&& Y) &&& full = full at test
  let r := (2*base-n)/2
  have hr : r < width := by unfold r; omega
  have bit : (X &&& Y).testBit r = true := by
    have h := congrArg (fun m : ℕ => m.testBit r) test
    change ((X &&& Y) &&& (((1:ℕ) <<< width)-1)).testBit r =
      (((1:ℕ) <<< width)-1).testBit r at h
    simpa only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true hr, Bool.and_true] using h
  rw [Nat.testBit_and,Bool.and_eq_true] at bit
  have take (p : ℕ) (hit : (run p ||| fill p).testBit r = true)
      (hn : n+2*r+p=2*base) :
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hs|he
    · have hh := family (A:=A) u depth rad length hd hA
      exact runHits (A:=A) even odd rad base lo count hh.1 hh.2 p r hs n hn
    · exact extraHits (A:=A) u base tape size hA p r he n hn
  by_cases hn : n%2=0
  · have hu : u=1 ∨ u=2 := by split_ifs at hm <;> omega
    have h := bit.1
    unfold X at h
    rw [if_pos hu] at h
    change ((run 0 ||| fill 0) ||| excl).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hs|he
    · exact take 0 hs (by unfold r; omega)
    · obtain ⟨j,hj⟩ := multiple step height r he
      unfold step r at hj
      split_ifs at hm hj <;> omega
  · have hu : u≠2 := by split_ifs at hm <;> omega
    have h := bit.2
    unfold Y at h
    rw [if_neg hu] at h
    change ((run 1 ||| fill 1) ||| skip).testBit r = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hs|he
    · exact take 1 hs (by unfold r; omega)
    · unfold skip at he
      split at he
      · rename_i h1
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at he
        obtain ⟨j,hj⟩ := multiple 2 height (r-1) he.2
        rw [if_pos h1] at hm
        unfold r at hj he
        omega
      · rename_i h1
        obtain ⟨j,hj⟩ := multiple 2 height r he
        rw [if_neg h1,if_neg hu] at hm
        unfold r at hj
        omega

private theorem joinRange (u a b c : ℕ)
    (ha :
      let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧
            x+2*y=2*z+u ∧
            x^2+y^2+z^2=s
      ∀ n : ℕ, a < n → n ≤ b →
        (if u=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if u=2 then n%4=2 else n%4=1) →
        ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n))
    (hb :
      let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧
            x+2*y=2*z+u ∧
            x^2+y^2+z^2=s
      ∀ n : ℕ, b < n → n ≤ c →
        (if u=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if u=2 then n%4=2 else n%4=1) →
        ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n)) :
    let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧
          x+2*y=2*z+u ∧
          x^2+y^2+z^2=s
    ∀ n : ℕ, a < n → n ≤ c →
      (if u=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if u=2 then n%4=2 else n%4=1) →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  intro A n hl hh hm
  by_cases h : n ≤ b
  · exact ha n hl h hm
  · exact hb n (by omega) hh hm



set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000000 in
theorem layer0 :
    let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+1 ∧ x^2+y^2+z^2=s
    ∀ n : ℕ, 1592 < n → n ≤ 1000000000 →
      (if 1=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if 1=2 then n%4=2 else n%4=1) →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  refine joinRange _ _ 361592 _ (window 1 10 439000 222 180796 180000 0 602 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 721592 _ (window 1 10 439000 222 360796 180000 0 850 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1081592 _ (window 1 10 439000 222 540796 180000 0 1040 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1441592 _ (window 1 10 439000 222 720796 180000 451 750 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1801592 _ (window 1 10 439000 222 900796 180000 750 593 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 2161592 _ (window 1 10 439000 222 1080796 180000 961 510 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 3000000 _ (window 1 10 439000 222 1500000 419204 1132 601 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 3950000 _ (window 1 10 810000 302 1975000 475000 1174 814 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 4900000 _ (window 1 10 810000 302 2450000 475000 1526 688 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 5850000 _ (window 1 10 810000 302 2925000 475000 1811 608 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 6800000 _ (window 1 10 810000 302 3400000 475000 2056 552 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 8300000 _ (window 1 10 810000 302 4150000 750000 2275 606 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 9800000 _ (window 1 10 810000 302 4900000 750000 2584 547 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 11300000 _ (window 1 10 810000 302 5650000 750000 2860 502 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 12800000 _ (window 1 10 810000 302 6400000 750000 3111 467 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 14300000 _ (window 1 10 810000 302 7150000 750000 3343 439 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 15000000 _ (window 1 10 810000 302 7500000 350000 3560 313 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 17100000 _ (window 1 11 1283000 379 8550000 1050000 3526 610 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 19200000 _ (window 1 11 1283000 379 9600000 1050000 3812 570 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 21300000 _ (window 1 11 1283000 379 10650000 1050000 4078 538 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 23400000 _ (window 1 11 1283000 379 11700000 1050000 4328 510 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 25500000 _ (window 1 11 1283000 379 12750000 1050000 4564 486 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 27600000 _ (window 1 11 1283000 379 13800000 1050000 4788 466 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 29700000 _ (window 1 11 1283000 379 14850000 1050000 5003 447 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 31800000 _ (window 1 11 1283000 379 15900000 1050000 5209 431 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 34800000 _ (window 1 11 1283000 379 17400000 1500000 5406 494 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 37800000 _ (window 1 11 1283000 379 18900000 1500000 5677 472 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 40800000 _ (window 1 11 1283000 379 20400000 1500000 5935 453 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 43800000 _ (window 1 11 1283000 379 21900000 1500000 6183 436 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 46800000 _ (window 1 11 1283000 379 23400000 1500000 6421 421 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 49800000 _ (window 1 11 1283000 379 24900000 1500000 6650 407 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 52800000 _ (window 1 11 1283000 379 26400000 1500000 6872 395 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 55800000 _ (window 1 11 1283000 379 27900000 1500000 7087 383 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 58800000 _ (window 1 11 1283000 379 29400000 1500000 7296 373 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 60000000 _ (window 1 11 1283000 379 30000000 600000 7498 248 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 63800000 _ (window 1 11 1553000 417 31900000 1900000 7542 446 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 67600000 _ (window 1 11 1553000 417 33800000 1900000 7790 432 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 71400000 _ (window 1 11 1553000 417 35700000 1900000 8030 420 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 75200000 _ (window 1 11 1553000 417 37600000 1900000 8264 408 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 79000000 _ (window 1 11 1553000 417 39500000 1900000 8490 399 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 82800000 _ (window 1 11 1553000 417 41400000 1900000 8711 389 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 86600000 _ (window 1 11 1553000 417 43300000 1900000 8927 379 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 90400000 _ (window 1 11 1553000 417 45200000 1900000 9137 371 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 94200000 _ (window 1 11 1553000 417 47100000 1900000 9343 363 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 98000000 _ (window 1 11 1553000 417 49000000 1900000 9544 356 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 101800000 _ (window 1 11 1553000 417 50900000 1900000 9741 349 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 105600000 _ (window 1 11 1553000 417 52800000 1900000 9934 343 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 109400000 _ (window 1 11 1553000 417 54700000 1900000 10123 337 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 113200000 _ (window 1 11 1553000 417 56600000 1900000 10309 331 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 117000000 _ (window 1 11 1553000 417 58500000 1900000 10492 325 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 120000000 _ (window 1 11 1553000 417 60000000 1500000 10672 283 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 124500000 _ (window 1 11 1823000 452 62250000 2250000 10786 372 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 129000000 _ (window 1 11 1823000 452 64500000 2250000 10993 365 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 133500000 _ (window 1 11 1823000 452 66750000 2250000 11196 359 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 138000000 _ (window 1 11 1823000 452 69000000 2250000 11395 353 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 142500000 _ (window 1 11 1823000 452 71250000 2250000 11591 347 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 147000000 _ (window 1 11 1823000 452 73500000 2250000 11783 342 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 151500000 _ (window 1 11 1823000 452 75750000 2250000 11973 336 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 156000000 _ (window 1 11 1823000 452 78000000 2250000 12159 331 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 160500000 _ (window 1 11 1823000 452 80250000 2250000 12343 326 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 165000000 _ (window 1 11 1823000 452 82500000 2250000 12524 322 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 169500000 _ (window 1 11 1823000 452 84750000 2250000 12702 318 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 174000000 _ (window 1 11 1823000 452 87000000 2250000 12878 313 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 178500000 _ (window 1 11 1823000 452 89250000 2250000 13051 310 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 183000000 _ (window 1 11 1823000 452 91500000 2250000 13223 305 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 187500000 _ (window 1 11 1823000 452 93750000 2250000 13392 302 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 192000000 _ (window 1 11 1823000 452 96000000 2250000 13559 298 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 196500000 _ (window 1 11 1823000 452 98250000 2250000 13724 294 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 201000000 _ (window 1 11 1823000 452 100500000 2250000 13887 291 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 205500000 _ (window 1 11 1823000 452 102750000 2250000 14048 288 21 0x371109b6a0371f3fd2e0 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 210000000 _ (window 1 11 1823000 452 105000000 2250000 14207 285 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 214500000 _ (window 1 11 1823000 452 107250000 2250000 14365 281 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 219000000 _ (window 1 11 1823000 452 109500000 2250000 14520 279 21 0x39271995d839931111e4 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 223500000 _ (window 1 11 1823000 452 111750000 2250000 14674 276 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 228000000 _ (window 1 11 1823000 452 114000000 2250000 14827 273 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 232500000 _ (window 1 11 1823000 452 116250000 2250000 14978 270 21 0x3a8904f6983a8d309450 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 237000000 _ (window 1 11 1823000 452 118500000 2250000 15127 268 21 0x3b1d5290a03b7918b238 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 240000000 _ (window 1 11 1823000 452 120000000 1500000 15275 217 20 0x3bb31ad5cc3c1905729c 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 245000000 _ (window 1 11 2039000 477 122500000 2500000 15359 294 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 250000000 _ (window 1 11 2039000 477 125000000 2500000 15521 291 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 255000000 _ (window 1 11 2039000 477 127500000 2500000 15681 288 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 260000000 _ (window 1 11 2039000 477 130000000 2500000 15840 285 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 265000000 _ (window 1 11 2039000 477 132500000 2500000 15997 282 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 270000000 _ (window 1 11 2039000 477 135000000 2500000 16153 279 21 0x3f3d3994703f513d3364 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 275000000 _ (window 1 11 2039000 477 137500000 2500000 16307 277 21 0x40130a171c4061351170 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 280000000 _ (window 1 11 2039000 477 140000000 2500000 16459 275 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 285000000 _ (window 1 11 2039000 477 142500000 2500000 16610 272 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 290000000 _ (window 1 11 2039000 477 145000000 2500000 16760 270 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 295000000 _ (window 1 11 2039000 477 147500000 2500000 16909 267 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 300000000 _ (window 1 11 2039000 477 150000000 2500000 17056 265 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 305000000 _ (window 1 11 2039000 477 152500000 2500000 17202 263 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 310000000 _ (window 1 11 2039000 477 155000000 2500000 17347 260 21 0x443f56d14c44812d92ac442944d32444432a745443df3d13e044332cd0a8 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 315000000 _ (window 1 11 2039000 477 157500000 2500000 17490 259 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 320000000 _ (window 1 11 2039000 477 160000000 2500000 17632 257 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 325000000 _ (window 1 11 2039000 477 162500000 2500000 17774 254 21 0x45d559b09c460b299370 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 330000000 _ (window 1 11 2039000 477 165000000 2500000 17914 252 21 0x462f52d260463b309518 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 335000000 _ (window 1 11 2039000 477 167500000 2500000 18053 251 21 0x46f330b4ec47471c1258468d1cb6ac46a740f348 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 340000000 _ (window 1 11 2039000 477 170000000 2500000 18191 249 21 0x475f4d323c47c117b160 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 345000000 _ (window 1 11 2039000 477 172500000 2500000 18328 247 21 0x4817179648481b3ed390 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 350000000 _ (window 1 11 2039000 477 175000000 2500000 18464 245 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 355000000 _ (window 1 11 2039000 477 177500000 2500000 18598 244 21 0x48f91c1638495315926448ab3f33e848e123b3ac 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 360000000 _ (window 1 11 2039000 477 180000000 2500000 18732 242 21 0x496d36d538498356b0a8 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 365300000 _ (window 1 11 2228000 499 182650000 2650000 18855 258 21 0x4a1f27b5d04a6b313148 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 370600000 _ (window 1 11 2228000 499 185300000 2650000 18995 256 21 0x4a635eb0d84aa324d3e84a4b2a35e84a59561110 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 375900000 _ (window 1 11 2228000 499 187950000 2650000 19134 255 21 0x4b012896244b271bf57c4abf12d7244b330dd1c8 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 381200000 _ (window 1 11 2228000 499 190600000 2650000 19272 253 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 386500000 _ (window 1 11 2228000 499 193250000 2650000 19409 251 21 0x4c294694744c773592504c1f1176e04c673630bc 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 391800000 _ (window 1 11 2228000 499 195900000 2650000 19545 249 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 397100000 _ (window 1 11 2228000 499 198550000 2650000 19681 247 21 0x4d2f3495044d4355102c4d1b54f2644d8f00f230 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 402400000 _ (window 1 11 2228000 499 201200000 2650000 19815 245 21 0x4d7729d5e44deb0cd088 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 407700000 _ (window 1 11 2228000 499 203850000 2650000 19948 244 21 0x4e2561317c4e872f91984df54074184e591a5120 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 413000000 _ (window 1 11 2228000 499 206500000 2650000 20080 243 21 0x4ed15232b04ee12455d04ebb3235204f29099018 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 418300000 _ (window 1 11 2228000 499 209150000 2650000 20212 241 21 0x4f0562d1504f4715b5484eef3d14fc4ef361d0504ee50597c04f1938b2e8 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 423600000 _ (window 1 11 2228000 499 211800000 2650000 20343 239 21 0x4f6f0277c04f813c1424 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 428900000 _ (window 1 11 2228000 499 214450000 2650000 20473 237 21 0x50375ab17850a1207034 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 434200000 _ (window 1 11 2228000 499 217100000 2650000 20602 236 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 439500000 _ (window 1 11 2228000 499 219750000 2650000 20730 235 21 0x515b30b5b8516f29157051254513a8515d40506c 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 444800000 _ (window 1 11 2228000 499 222400000 2650000 20857 234 21 0x51a936756051d54671a851a349435a51c40d75ec519d31553c51cd303308 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 450100000 _ (window 1 11 2228000 499 225050000 2650000 20984 232 21 0x523f4393f052ab05911852072a9600525519536c 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 455400000 _ (window 1 11 2228000 499 227700000 2650000 21110 231 21 0x52c95a50b053012053a0 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 460700000 _ (window 1 11 2228000 499 230350000 2650000 21235 229 21 0x5321597310539f1451c0 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 466000000 _ (window 1 11 2228000 499 233000000 2650000 21359 229 21 0x53a76b30f053dd23f598538f24967c540101319453974ab31853b54cd0c0537b61f01853892a5580 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 471300000 _ (window 1 11 2228000 499 235650000 2650000 21483 227 21 0x54353035bc544310b6d0543d5a70ac547914b40453ff5eb04454373d111c 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 476600000 _ (window 1 11 2228000 499 238300000 2650000 21606 226 21 0x54b54b530c54bd2bb55454ab58d0f4550516d160 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 481900000 _ (window 1 11 2228000 499 240950000 2650000 21728 225 21 0x55595a90bc55973830a8553954b1fc556345710855293bb4a8554154d00855214a738c55791fd20055113fd450555f23322c550b403468554f31b1cc553d0132505543001184 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 487200000 _ (window 1 11 2228000 499 243600000 2650000 21850 223 21 0x55b15d919c55ff3a308855a54b332455eb1a7348 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 492500000 _ (window 1 11 2228000 499 246250000 2650000 21971 222 21 0x56291d5658562d025734562154b1a4565933d1bc56094253d0564b3350cc560110f6e8564506f42055d55432f0561b40b06c55e323762855fd33b3f8559177f04455a363b29c 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 497800000 _ (window 1 11 2228000 499 248900000 2650000 22091 221 21 0x56b14df344571b0a9184569b53b32056df27b39456952ef5ec56a755b148568759b0f056c31a33b456835db05056df051268566d1736f0569b45d0f4566354f20456a9085434565d5ab114566f33547456615bd07c56a125929c 9 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 500000000 _ (window 1 11 2228000 499 250000000 1100000 22211 150 20 0x56ed57f11c57173e918856dd5e5064573322712c56cd55b1f857093e705c56cd31156456dd33948456cb331530570d3630ac56b95c513056db2ad488 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 505300000 _ (window 1 11 2363000 514 252650000 2650000 22254 225 21 0x570368d1885723403498570365b05057411c7494 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 510600000 _ (window 1 11 2363000 514 255300000 2650000 22373 224 21 0x57cb56f2b057e75071c857d55a11a0583718b134579561f06857b50016ac576b54b320579b435254 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 515900000 _ (window 1 11 2363000 514 257950000 2650000 22491 223 21 0x583d4c13c458571c960c583527567058534392f4580b47943058790d915858051d16c85869155154580915d608582700156c 5 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 521200000 _ (window 1 11 2363000 514 260600000 2650000 22609 221 21 0x589d5ef0bc59011a3058589b4eb2e458d7009500587d56f26058c120939c58715f903058ab3df0885851449510585940b50c585d3495b0589b295384585151328c58ad1f3084 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 526500000 _ (window 1 11 2363000 514 263250000 2650000 22726 220 21 0x5913275640597503726c58c107f814591b09141058af2ef69058b36091c8 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 531800000 _ (window 1 11 2363000 514 265900000 2650000 22842 219 21 0x598d55f2c459d50d7498595b38d5a859a91fb390594b1d1730599b37f0dc594330361c597725d47c594f4473f0595549b318592f08785459891833d8 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 537100000 _ (window 1 11 2363000 514 268550000 2650000 22958 218 21 0x59fa6a50405a354e302659eb4b73885a1527146c59a932b5a85a0b065284 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 542400000 _ (window 1 11 2363000 514 271200000 2650000 23073 217 21 0x5a835232bc5ab940f0f45a6d2036745a792375cc5a2501981c5a5b41b1c8 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 547700000 _ (window 1 11 2363000 514 273850000 2650000 23187 216 21 0x5b0350b2a45b1358b0045af75fb0dc5b053354fc5adf27d6605b034f70b85adf5f10a85af940f3045ac33b15005ac929d5e85aa10817785ab72395685a815f923c5ac94650485a955c91445adf2ed16c 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 553000000 _ (window 1 11 2363000 514 276500000 2650000 23301 215 21 0x5b4b2bd5f45b594b52a85b4c5e209e5bac14f09e5b2f5052e05b4916d5f05b034b53d45b31291458 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 558300000 _ (window 1 11 2363000 514 279150000 2650000 23415 214 21 0x5bd11257245c35043154 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 563600000 _ (window 1 11 2363000 514 281800000 2650000 23528 213 21 0x5c495b31e45cb30291a05c4d5f90805c733613445c493155805c6723b4fc5c3b4b13a85c495192105c373475a45c932950045c2b5e32085ca10390e05c272756205c8b0131345bfb6771845c3b29b478 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 568900000 _ (window 1 11 2363000 514 284450000 2650000 23640 212 21 0x5ca52316845cf12a71a85ca55691c85cdd22d36c5c9d5891845ce30594045c871277905cb90d95b05c8963100c5cb94850485c6d52b2f85c811896605c7d1f353c5c97001528 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 574200000 _ (window 1 11 2363000 514 287100000 2650000 23752 211 21 0x5d275ef08c5d8709d1645d255d90e45d2d5a10d05d190e17405d1b5b90f85d1358d0805d690011485ce94734f45d353892005cdd6050645ced469300 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 579500000 _ (window 1 11 2363000 514 289750000 2650000 23863 210 21 0x5d875792d05db50376545d7b61b09c5db33d11845d6d2536c05d8917b6485d7121d6a05d794713a05d6d6170545d893893c05d5f31562c5d953273805d676230545d754b92c45d672756385dc318f1305d655192b45d8b1175905d454973945d495dd0745d2b50f35c5d812d90dc 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 584800000 _ (window 1 11 2363000 514 292400000 2650000 23974 209 21 0x5e0d1797045e671e50ec5ded5c50e45e130f15805dd754332c5e0913d5845dd74ed3285e1f3490885db94b736c5de53532f85db111f7245de33512745da96450305dcd23151c 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 590100000 _ (window 1 11 2363000 514 295050000 2650000 24084 208 21 0x5e6b2397145eab45d0945e7953924c5eb50414b05e6f3d54905e9f05b5505e6b5b91245ebf0af2a85e632216505ebd0871dc5e4f52f37c5e8f1554e05e830e759c5ec100106c5e535ab1cc5e990e74245e5356f1fc5e8f09b4a45e2354f4a85eb30e10585e3f38d52c5e6341b2605e2f56926c5e792e119c5e310017985e8d1070fc 13 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 595400000 _ (window 1 11 2363000 514 297700000 2650000 24194 207 21 0x5edb0617a45f031315745ed760b0bc5f3b09d15c5ebf55526c5f170fb2745eab1257845ebf5850ec5ea90e17745ec74172dc5e965eb14c5efd0ea0ea5e972c161c5ef51131f05e993954fc5ea556f1005e7d5f71d45e894254705e892b35cc5eaf0f9570 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 600700000 _ (window 1 11 2363000 514 300350000 2650000 24303 207 21 0x5f390f17305f8d0cd26c5f215f51485f7b1f91845f255cd1345f592d73245f215472305f2f1bd6145f135e70745f1f5451345f034ab3805f1304f6fc5efb1996f85f233fb2485ef947d3985f130796505eef5fb10c5f410e3350 9 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 606000000 _ (window 1 11 2363000 514 303000000 2650000 24412 206 21 0x5fb363f14c601d0332905fba5b3140600b27107a5fb144b4145fed2693045fad53b2605fd34311b05fa521f6985fb15272005f995b51985fd73172185f935e31605fb71dd55c5f8d50b2985fa741b29c5f7b4514085f994c11305f6d2f95b85f8f46f1ac5f6f18d6c05faf22d2b45f673c94945f854bf0d45f5b6090c85f9d3331a4 13 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 611300000 _ (window 1 11 2363000 514 305650000 2650000 24520 205 21 0x602d4f330860455170e860275e314c6043483254601960b1e4608d0db02c60251f968c605f3751545ffb37166c601762b00c5ff75e127c6029313434600d0057a860252d54985fff56f1c460314290185fe95052ec60193f916c5fdf30759c602b2f70085fd74933e460152813145fc767d0b85fcd26b6c05fb96d70445fff3512fc5fb14e745c5fd3515218 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 616600000 _ (window 1 11 2363000 514 308300000 2650000 24628 204 21 0x60990017a460cf2ed280607f3db524609b353470606f0637c0608945f2ac606d29f5f860ab2552cc603f3fb5e860770376a4605d0137b46083237494604d5132f8606d3cf32860494ad36a60793bd1ba60475af164607b2553a0603b563288609716d1c0602f3f14b060335751dc 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 621900000 _ (window 1 11 2363000 514 310950000 2650000 24736 202 21 0x60fd36752c61411f12c860d915384c614907535060f15911f061491771c0611346b1a8613d0013c860d95f91cc60eb32f55060bb6c90fc611b36f0d460c951b32c610106b55c60c13d74ac60ff3870ac60c359d15861171591a460b35092d460e13b720460a114f6fc60af03b700609f1676e460cb4470a0 12 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 627200000 _ (window 1 11 2363000 514 313600000 2650000 24842 202 21 0x61734b135061a119948c61673fd4ac61a71a93b861512e56cc616f5bb0d861633135c461850c5618612b5af1a461632f72b4612f051790614722555061210378206175307098611d1db746617b01b36e61256010a4614518d59061270bf74461334df220611d4fb2d061553351e0611334d534614b39d0e4 12 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 632500000 _ (window 1 11 2363000 514 316250000 2650000 24949 201 21 0x61b90ef7e461d559109461bd22367061ed00958061ad28f64061f1399008619b3355a061ab36f49c61976010c061af4fd160619d33554c61bb415258618115177461a54cd168 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 637800000 _ (window 1 11 2363000 514 318900000 2650000 25055 200 21 0x6241425424626d1354ec62172896b0622f3b146062255a7138623d45b244621940d43c624d0974d061f74e73c0624d25d19862012e35d062371df3fc62034fd2c0620d4992d461e50f17c061eb61f0ac61f1411450620128955061e75ab1bc6239011370 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 643100000 _ (window 1 11 2363000 514 321550000 2650000 25160 200 21 0x629349342062e71492dc62876ad01862a1583144629b38b4f862df0c93b0629747d3cc629d531224629745f3e062cf2b12b062953c74c062e12c104c62910057a462cf1a536462875fb06c62e50c906c627f5372ec62df17d0c462874613c062d30ab2f462835c30fc62bd2ef2106273497418629b1a556c626f64106862d7077068626b2a166462b73210dc625145f46c625f589160625b33554c62a122f1fc 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 648400000 _ (window 1 11 2363000 514 324200000 2650000 25266 198 21 0x62db65d0fc62f548533862df47d3a0632d27d01c62c92bd66462ff1c14b062d315f704632d1650a862c362d0bc63033431e862cd42d410631d1d712c62c911f70c630139d0b462a915b74062bd4732f8 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 653700000 _ (window 1 11 2363000 514 326850000 2650000 25370 198 21 0x637933157063d30dd148636756d22063a72c121463675092ac637100573863591c96ec63733973e0633f26b6cc634d1dd6ac633764907063833250c86335117730636d21738063312bb604633d5c502063295042e8637920c1586325577200637318f250631f3255b863553d9150 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 659000000 _ (window 1 11 2363000 514 329500000 2650000 25474 197 21 0x63d13dd5a0644505905863c33a362863e944138463db4ed2f864090e751063bd67d05063e50a965463c54df360642115510c63a96d301863c349738063b150737863d11c15c863bb317568640d1a310863ab0897ec63c551d18863a118176c63af5731d8638d1c978c63c14d50b063970617a063b929547063835c326c63d322b2d063c900148463db03d2ec637d6190b063a339f31c638551528863cd2cb048 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 664300000 _ (window 1 11 2363000 514 332150000 2650000 25578 197 21 0x644f24b64864873471a864415f9170645f4e31a0644d1dd68c648f2a318c644956b21464a70dd01c64331876f46473081448642720f6f8647f18524864293c451c64780333be642701d7dc64294c9368642532f59c644300f68c6427333570643129f59064214493e464551eb3b463fd33b5ac644d2c108064015651dc645b0c30a063f156d2b0644d0f124c63ed55f218644517d08c 15 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 669600000 _ (window 1 11 2363000 514 334800000 2650000 25682 195 21 0x64b162103464e52e32e464b52fd58864d51d750464b510571864c30376e864912236fc64ed155238649f5d70c864b54d5170649d5811bc64f101f270648b5e123064db2a321c649752d2a064a14353b0647b361614648b37f53c648d4e130064a9457204647f5ef14064b12f5344647f54d28c6487357514647f5252a464a12f53f0647166707864d90ff0c464772cb5c064af3bd044645958b32864bd1ad1d4646f38950064cd02d008646d01979464ab3330d064674613d0649717547464600b376a648409c5d26459437440646f109654645b42d41c649d2e910c 22 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 674900000 _ (window 1 11 2363000 514 337450000 2650000 25785 194 21 0x65173dd4a4653305b6546509287638654106f4e865032cb624654f28b18c64fd57524065095cf03464ef2cb63865530bd0c064f506179c650b46b28864e7531354654515b1e864e55eb1d8651f1854b464ef563250654f0a706c64dd65301c64f501170064e321d65c64e95411c064df5dd08c64e336d4d464dd33b55464f929f48c64d3421420651d23313064c85e910864e72d446a64bf13573865071fd26c64b30f57d06509263184 17 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 680200000 _ (window 1 11 2363000 514 340100000 2650000 25887 194 21 0x656d30760c65892d74e865731696f065b30d33dc656b10976865c31c30d8656528f678659f2393c465630577dc65bb10b22c65a92c119065af0013c4653115985065733e529c654b0d378465673833cc654b2cb6046575151538654f2c95d0657d00f574653903986865972111bc65493f14b8657d3b718c65513794746569005604653610b74265463044e665355a7158657b26b188653135752865454332d0 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 685500000 _ (window 1 11 2363000 514 342750000 2650000 25989 194 21 0x65e352927465f154510865df5ff0ac66013bb2ec65df5052c865f90e761465d55e50ac661b29313865d132159865ef37339865cb41148c66152351e865bf5f517865cf22362865c35e00d465f042d0ca65c552925865e14a512065bf43344465cb48730c65a34bf47065db4211e065b35a91c065f7163378659b6471fc659d57938465ab54d2e0660b0f915465af1bd6a465d343317865ab23566465ef0f138c65ab61301065d13fd1e8658f2cb66865e11772f8658f1a172065d334910c658b28b68465b1505060658b47145865df2a9074659514b6f065a52d54e4 22 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 690800000 _ (window 1 11 2363000 514 345400000 2650000 26091 193 21 0x663d3e74d8664f46931466435e50a866510e56a4663745d3f8665346b1fc663a3994d6666a17c452662f4e7354665f3cb1d4661f45d494662b51f2a466155db28066592b334466133e9510665139316466016291d8667108b0e465f73f3564662d46114065f16a9074663735724065fb257668661b4ad148662b001508663126d2a465eb343550661144d128 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 696100000 _ (window 1 11 2363000 514 348050000 2650000 26193 191 21 0x66a24f338866e23e900866a32bd5e466e5261210669152333066d70fb3fc669b51129066d72372a4668d2136cc66ed063170668713770866b53b7190667b12975066a71b54cc667165706066c11a72ac667309f76c6687269538666925f624667550b1bc66630097c4667913d62866535512f4668f00154c66574074a06693357174664f383570668d18b404665530959c66a91cd074664b37556c6685407024 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 700000000 _ (window 1 11 2363000 514 350000000 1950000 26293 165 20 0x66f95c312467530a90c066ed57524c66f952721066eb1eb6e0674717d08866ef56b22c673f0f128066ef3dd480673d22104866e961f01c67450cf03466dd5d91ec67054b114866e92a95e4674104313c66e332756c671515f45c66df32958066ef14966066df20768466e528b5cc66c120d748670b2ed24466f306b4a4671100120466bb38b4e866df3c3250 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 705300000 _ (window 1 11 2484000 527 352650000 2650000 26363 195 21 0x67434054cc67633434046741471444676f0f55706737093818679b1870bc67570576d4675f001698673f59f1ac675b44725867192ad774677b32b10867052a3710675b2cb1ec67151f96c467493272986713117744671933353c66fb0d7768670750b210 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 710600000 _ (window 1 11 2484000 527 355300000 2650000 26463 195 21 0x67b12256ac67b909575c67ad2216b067bb45138467ab63504467d33bf29c67a93d350067d14930f067a957f21467ef2c313867a75332cc68030ef0f4679553330c67c3465100678d56f2c067912a964867810937c867d51af1d0677b4e73986795179628676f62712c67855c301467651477d467b902f41c676f62703867b5333000676b0c977c679129f42c676b58d1f067b30833a0675f3c556c677b3e33cc675b58b2ec67873d9308679d3cd04c67b900127067574ed3dc6793187490 19 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 715900000 _ (window 1 11 2484000 527 357950000 2650000 26563 194 21 0x68231337386851449084681d27d64c6871225004681123f6e0687315f08867ef2eb77c682f1db5a067ff1eb7806817047780680949d3ec684d3330f0680b46b418681d43535867ff44d474681916f62067fb365584685d01903067ef2ef610683320330867f1469404681506f5f867d539f5e4684112306067d769100067e522f66867dd65901468191fb3b467d956f2d068192f727067dd58723068173a711467d94e335868192d51ec67bf6491d867cd29d68067c740d49467cf0a1740 19 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 721200000 _ (window 1 11 2484000 527 360600000 2650000 26663 193 21 0x68873fb49468c5389020687103780868bf277184686500f80068bb1fb0d0685d4114cc687f50908468434475ac686156124868433f753c684b49b3f0684b5a71d0685f1a161c6839489498688b031410684704f7ac688724928068415f710068950e523c68331b3708687d20d23c6827583210683d0a7698 12 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 726500000 _ (window 1 11 2484000 527 363250000 2650000 26762 192 21 0x68dd48346069192a333468d552935068d72b965868cb3495a868d35cf0e468cb42949868f742d18468c960f0ec690b1193ec689755147068ed3dd0e868b53c64d668d73d32a6689b10382868b75a5100688302995468ef34702868a942f44c68c11b95b4689b1dd74c68a961304c68931197a468b90e560c689310579068d10194e8686d6ff05068994af294 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 731800000 _ (window 1 11 2484000 527 365900000 2650000 26861 191 21 0x693b6b303469532cf5a469435b922c69454c13dc694504b7cc698b2c71406939499420693d2176b869255373a0695d3952a069310eb76c69554291fc69232f365c697f0f9258696f32f03469830011e469172b96d869432994e0692561708c696924f23869231b56fc6931473340691917378869631173dc692309d79c6947133590691f24568c696f27305869113795c869413f12486913563288696b13f16869175db10869233a345c68e71998c469333b1348690122d6e4694323f32868d13517a869233e530468fd5cd210695f09b168690350f2e0691f50108868f31317c4692d3f118468f90397e069050a772868ef3fd528692b38f1e068e75a7214690f47f148 26 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 737100000 _ (window 1 11 2484000 527 368550000 2650000 26959 191 21 0x69ab1db6f469cf0b5604699d0bd81069c12af4f8698b5f9210699929d62c698d0457b069a125f55869875f113c69b12eb3b8697b05782c69d50c32b0697559b2f469d5149208697300984c697d4c538c696d21d72069b907d438697762305469895690a8697161d0b069934032a4695f0d183869ab11f440696b33559469a53111f469655af1e0698b39f300694552346069b51970bc695f5931e069a71a328c695b5e5134696521363c69575a51fc69a10433c469574cf3706983303344694d64105069a11a1198 20 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 742400000 _ (window 1 11 2484000 527 371200000 2650000 27057 191 21 0x6a0a3865366a4e01540a69f95af1a46a1150711469c70d99406a4520d10c69f33035bc6a3133b0f869df6311a06a273df01c6a1316353c6a3100140c69d51ad7ac69f715567069df5bb1c86a272811ac69dd2616606a230073ec69d71b76fc6a2f19108069c33495886a0b1bd28869b36ad03469ef4490cc69b72236d869ff2e115c69a941952069cb18160c 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 747700000 _ (window 1 11 2484000 527 373850000 2650000 27155 190 21 0x6a6d0bf7886a813214a46a670597c46a7342b3c86a515c52e86a8b48b0cc6a613955206a6f58d0946a5959b2586a5d3615846a4966d0706a972232506a425a02e26a970b438c6a473136286a5539f4e06a4f3df4b86a7b3d51b46a4d0377b86a7134335c6a4757f23c6a633c136c6a435b51d46a9b1ad0706a3d6210a46a951a50746a214f54306a2f5ff1206a2113d7706a710bb3106a1346b4e86a1f4354946a111497c06a551ef3b86a174794306a5d2f71246a0b6411446a1908b7946a170ab77c6a6917313c 20 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 753000000 _ (window 1 11 2484000 527 376500000 2650000 27253 188 21 0x6ac762b16c6b2b0bb1386acb47d4086b190e12c46ac14df3b46ae54871bc6aa346544c6af715b1dc6a836f30a46aed27106c6a975253306a9d58b1f46a756911fc6acf39f0ac6a854015286aaf3593a06a8749d3e46ac30d94686a835c31a06aa30556546a695973586aa53f12246a774dd3486aa72453c86a754614246a8f0a56686a615bd2f86a8b4fd160 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 758300000 _ (window 1 11 2484000 527 379150000 2650000 27350 188 21 0x6b2f5752906b451536686b2f3075dc6b612d53206b2724d6d46b711593646b293175c86b3d5071a06b230517b06b2f2a35846b192736a86b790b111c6b490015b06b533f30386b174554686b233c74806b175ef1306b5719f3706b1736d5446b6126b0c06afb40b5306b3d2813146aeb5bd29c6b0f2ff4ac6aef5e51146b1d4250dc6add45f5046b391f91b06ad114979c6b0f05b5086ad35632bc6ae157d1686ad15bd1fc6b1121d3386ab56232ec6b11343138 18 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 763600000 _ (window 1 11 2484000 527 381800000 2650000 27446 188 21 0x6b8b4f53b46bdf2a30086b875b31e06bb146710c6b7c0757de6ba44c80666b811797106bd12210506b7d5472886bcd0452ac6b6f26d6a46bb52b91dc6b6b5273506b9f4470b46b6d6170a86baf16336c6b4957b4646bb71932646b613156386ba30b14a46b5f23b7106bb115d3046b5d4554906b636410046b6360109c6b993af0cc6b615b518c6b9f2572886b456c10086b4b0138486b4d54d2706b830474e06b3b0bd8286ba30731486b436410606b8f29b0e86b453635686b8931f05c6b335473346b4552922c6b3d10b7506b51563054 21 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 768900000 _ (window 1 11 2484000 527 384450000 2650000 27543 187 21 0x6bef4854046c430152886beb1b76e46c252ad26c6be538f5546c1f2753046bd36c30646c0d2af4046bd12c36ac6c0f1354c46bcb5ad2046bd35ff05c6bc32d15e46be105b6346ba355b3146be33a31146b9d3c25b26bf51152ea6b936f30346bff1db01c6ba35013606c010ad0b86b9710b7b46b9f3b75046b8c37061e6bf702c0f86b8f11779c6bb32c7478 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 774200000 _ (window 1 11 2484000 527 387100000 2650000 27639 186 21 0x6c555c71546c615112006c515772386c6555b09c6c4d4694146c5d3094f46c4d42f4486c6f4d90046c335691d86c7d0012d86c275392906c7b0391e86c212176b46c251e16b06c135692246c352494946c0b1b970c6c3b3932386bff43d4a86c372e92dc6bfb0457ac6c250b1558 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 779500000 _ (window 1 11 2484000 527 389750000 2650000 27735 185 21 0x6cb160b0f86ce34490306ca71f37206ccb4332946ca93e34cc6cc35070d46c7b74f0b06cb300b7306c993ad5186cc33393146c875d72906c911417806c950a77a46caf3f73306c8d2356886ccd11f3a46c894674446c9353d2246c751957ec6cbf0954e06c895132fc6c9b1416686c7d4e33486cc12bb1206c673975986c695592e86c6f43943c6c874112ec6c5f22b6a06c7b0436846c516091d86c930f7490 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 784800000 _ (window 1 11 2484000 527 392400000 2650000 27830 185 21 0x6d0f5153386d374371c46d0361d0bc6d4b2f70486d055dd1306d2f4331246d010957986d1d0bf62c6cff5a51a06d570b30306cfb5872146d0148d3846cfb4993b46d2145b1146cf31a57186d2f29b29c6ced1217886cf71776e06cf15951f46d4904f1606ced5193146d150bb5ac6cf16150546d152554686ce707f7e86d134910a46cc16093986ced55f1fc6ce15e71ac6d292092906ce540f4746d012a748c6cdb46b4606ce95ed0086cc738b6646cfd0c76206cd502d8346cf71c95ac6cd736354c6ce94f71a06cb749d4c86d0f0a937c6cc148f3d86cf52993146cb74554586cef3711986cb917d6fc6cff171298 24 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 790100000 _ (window 1 11 2484000 527 395050000 2650000 27925 184 21 0x6d4778700c6d554f54cc6d690897c06db922d0a46d6344347c6d8d4b50146d675a51ac6d815010bc6d9113b49c6d990014c46d5d5a51d46d8b39d2106d4b1557c06da51552206d496351a46da108733c6d356e51146d4731d64c6d4b2e36486da307d2686d4f0017c46d7138f2ec6d336b50d06d7d2f328c6d4124f6bc6d6f3cb2406d3d1fb7086d991370e06d394f73586d495810dc6d313016086d4b3c73b06d2f3295e86d693d90ac6d434e11d46d6d0014746d275153786d573952986d2b18b7106d3548734c6d2358320c6d3533f4906d134c93b46d671df0b86d172256886d391b35246d2c49b2166d6e0000f2 24 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 795400000 _ (window 1 11 2484000 527 397700000 2650000 28020 183 21 0x6dcb4f332c6dd509f7206dc556b2686e190a91f06dbb31763c6ded1fd4a46daf33369c6e091e92646dbf5b91fc6de52a345c6daf22377c6de720b4d06da91e97d46df31ef4046dc10fb76c6dc929f5d06dbb2e95d46df32413046db12756846e0b12d09c6db33135cc6dc95730186da52096e46df127b1186d9b1377686ddb38104c6d9757b2ac6ded0c72586d851c77d86daf06b6d06d956290886ded1510586d955bd1606dbf2693e86d931477386da33114e86d850877d86dcb0d73b46d811657286dbd36b0bc6d6d2e969c6dd312507c6d794c53946dc51a51f86d6d60f1c06d895a10186d6f0c97ec6d7130162c 24 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 800700000 _ (window 1 11 2484000 527 400350000 2650000 28114 183 21 0x6e2b0377ec6e331457006e2a2706766e561155366e195d92586e3101d7586e233675686e3508b6d46e213135d46e234ab3ac6e170a77dc6e2708d7346e1329165c6e2713d6706e235b30186e6f0010246e153615646e4719f4386e0d4294cc6e254b925c6e0f5dd1a06e530eb3c86e0b0577d86e3f41b0506e095d91806e570693006e074f73486e492ed12c6e0304d7e06e2d2a53f46dfd5133606e293db2486df52c16686e032f55886df11e16c86e4517b05c6de95732106deb40146c6de74bb3786e332210a06ddf51931c6dfb52707c6dd75193046df318f5b86dcd66d0506e2707922c6dd14a33f86e271731146dcf2036cc6dd75a91346dcd6530286e2b051018 26 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 806000000 _ (window 1 11 2484000 527 403000000 2650000 28208 183 21 0x6e8548d4186e8f5252646e715ef1a86e953d93046e7923b6786ea93dd10c6e7b0d37346ec90011f46e6d2716b06e714974046e294fb5dc6eaf1830ac6e4b6591186ead07d1986e494d54446e613a74906e3f6910586e5d2235c06e2f3716686e991590d86e3d4d33846e8f0272806e3f6330106e413ab4f06e3927f6686e691cb4646e375ab1d46e3962b0286e3330d5d86e7d10f2d86e315dd1686e633db13c 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 811300000 _ (window 1 11 2484000 527 405650000 2650000 28302 182 21 0x6ee11b57506eff4f11846ed76212106ef11276ec6edf6530006f2f0b52806edf2f95c86f1b02f45c6edd0557bc6f0b12b4d86ed936f5786f310471846ed92b16206ef14d11946ed315b7486f053e71246ecd2316e86f2719f0806ecd49d3dc6ed95511a46ecd1337306eff25b3546ecb5f90dc6f1d1c10186ec56370646f0134f13c6edb0016e46ee72bd43c6ebd5bf2406f1116921c6ec30137e06f130532806ebf49d3e46f190410f06eb91ad6f86ecf2315786ee73fb0946f0d0011146ea75053286eeb1eb27c6ea524967c6eb35bb0046e9956b2c86ecb45d0706e8d3bd5906ecd3ab10c6e9115174c6ec52cd2f06e9508b78c6ebb3b1260 25 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 816600000 _ (window 1 11 2484000 527 408300000 2650000 28395 182 21 0x6f475572646f9b1130c06f4749b3b06f852a31c46f3f0957dc6f554b72706f415792486f9b07d0206f3b2c76486f4513570c6f394354c06f654a30746f374cb3886f4947b2d46f2d3cb5386f890d90b06f331197446f4f4b11486f250f57e06f772211986f1f65b0ec6f473cf31c6f274a13e86f730a72fc6f2357927c6f311d765c6f032d57586f473bf2806f1749d45c6f591514086f156450d06f195e11886f135452fc6f6b1a90386f174ad3b06f6f0b10706f0f64b0c46f1754529c6f1365d0086f530874446efd5653b46f2d3b53546f0b5a42206f452143786f070337d06f2337b3a86eff3bd50c6f4710b2f46ee56c90306f0139d4986eef5472fc6f253db1246ed12b77646f193fb188 27 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 821900000 _ (window 1 11 2484000 527 410950000 2650000 28489 180 21 0x6f9f64906c6fb136b4a46f9f0357cc6fc708d5986fc13013b46ff50010d86f876d30186f8948d4cc6f7f3036ac6fc53f10686f916090b46fcd16d3986fa90656886fe90050886f8f5ed0d86fdb1e50e06f895fb1486fb330d3806f8115b7606f9755b0d06f7d51d3546fab24f4406f832cb6006f9b1a55c46f7d6290b86fb33532046f796410906f934832786f7b4004cc6fd505a0dc6f733f750c6f7946b4186f6d67b0906f915330746f6f4c33ec6fb90c53746f7325d6546fc713101c6f6b4ab3d06f790077546f6f5f70b06f751b568c6f4d55f4386fbb1011986f4d6152dc6fa71ad3246f630417e46fa72731d86f531f17846f7950f1486f655f70d86f813d33106f1973b2cc6f614853806f590197d06fad06d1886f5145147a6f7e01d5c86f376093186fa512d1946f5351f2f46f675750446f493b35586f8139f1746f470558146f8301f5086f355314186f951ff1486f452f56106f8f2db0386f4361d10c6f472b1630 36 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 827200000 _ (window 1 11 2484000 527 413600000 2650000 28582 180 21 0x6ff74733ec70050cf6c46fdb65d1fc70313210e06fdd5553b4704703d0bc6fe90837a4704102f0746fdf59b2a070074012a06fe9619054703d00b1846fdf3295f86ff75570d86fdb47547c70212812246fdb4ff350700548707c6fdf3a15086ffb31f3fc6fc916d7c46fe914f6606fc95093b06fdf1f96246fc95752146ff74150946fc36270846fff2812846fbf64f0586fcf5890fc6fc11ff6a870170db0086fb701f81070091691d06fb71597586fd750906c6fb95372b46fc151f2486fb13935446ff531702c6faf1357506fc14fd1d06faf3b15146fb74d92e06f9d6b70786ff51df2246f9d1217ac6fa92ef5b0 24 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 832500000 _ (window 1 11 2484000 527 416250000 2650000 28674 180 21 0x70572f3604706d587000705132b594707924542c702d02d918705330357470473f14b0705d25354470315b32f0703d60114c703942d494706b1374b4703b145730708328905070353ef4e070515110ac7037451420704f1975bc70295eb1dc706b3b300870110758d870633e300c70271db700708307700470292076bc703748d300702755f24470692b90ec702320d6b4702f3fb4047025083794703553113c70233c94ec705d335148701f5cd134704b2a536870115db238704133b358701754b2d0702340f414700533560c70231a35f4700f2db5e4701d52319c700b4993cc704927d2246ff965b188702135d42c700963704c702d29b4486fef3576ac703345d0887001127788702d3bb260700128f678703739d18c6ffd44b4bc703542306c7007239670703938b15c 30 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 837800000 _ (window 1 11 2484000 527 418900000 2650000 28766 179 21 0x70b934f57470c73474b870b52eb5d870eb1bf3a870ad55127470eb1d52e470a34af39c70a72eb5a870974eb3c470ab1ab660709d10d75870d506948c70833e360c70935f51c4709556d29c70ef015150709738352870e70f1168708935d60070b74cd040708751b3b870e50af1b0708746749870d91b71d4708d45744c709b169690708566507670cf2e10d670815e91dc70b31db48c70735a12d870bb03d478707d3ad51c70ab07f548706328177070cb16518470713835cc707517376870772db628709f4291cc707752330c70b912138470790dd76c708554518070710c97cc70bb11332c7073539290709b483010707121968870775ef008705155f43470834fd150706055734070ad20425e70695c9198708f4191e8706558121c708b3f91fc7061453454708f419108 30 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 843100000 _ (window 1 11 2484000 527 421550000 2650000 28858 179 21 0x71133f94a8713b3bd2287111239670711f3334bc710d5252ec714b34509c70fd32167071051d573071090d7768715919f02470f74bb464714b12b2c071014ff34c713b1a73b470f55ab280710b07371c70ff15f71c710104f79c70ff42f44c713f22522470fb5232f0713921f2b470d94735d071194dd0b070fb38953871253d11d870df5df32471351f52e470f1453458713d1f316070f319b700712738515870e54c33b471193ef0b070df1db6c0711731d18470cb22575c70ef17762c70d34ed3c8710935b25c70d963702c70f10af67070d363309c71071294a870d72a761870f31ff53070d13fd4a071191db1ac70c959f24870e936d3c870cd4b53b470e12115b870c75f714870e331146070c93ab52070e331d44870bf59b2a4710b11934470c14b73f470f146f03871131351d0711500127070bd65b05470c746f3cc70af025858710d0a71ac70b739d53c70c919f634 34 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 848400000 _ (window 1 11 2484000 527 424200000 2650000 28950 178 21 0x716f02d7cc719d41f090716154d354719722342c71672a5658717b54313071672ff5f871bb12b130716947d3ec71a922b238716350f31c71890435e8716538b52471b511912c71595bb25071a50393b871573a5588717b4fb09c716037b538716817b6a4715d2cf60c71ab1b5120715b3fd4b471a70392d8715b4763fa71764b516871456531e071a10d32f471575112f071594ab38071532d95e871752194b8713f0ff82c716f21750c714305183c719715f240717b43706471a50050487147469418716b14755c713b559280716135931871190e38cc7143185698713114178071553333d471390db74871770013e8711b231754718303d0a4711b08781471652611fc71230ab79c714d2bb3a0712347d3ec715f12b3b0711b5a5260716927f0c871235272c0712704778871235bf16871273fb460711b1ab724714f199450711f51b2d4716f16f0b871174034e071511f9384710d0db814715f1dd24071070f5828710d5ff1e0711544b458713f0db55c7113475438711904d7a4 38 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 853700000 _ (window 1 11 2484000 527 426850000 2650000 29041 178 21 0x71c740b4b8720525f27071cb61305071ff0af48471c50cf7a072130c327c71b91357e871c757923871c563505871e32754cc71bd683020720f19b1e471bf51336471f138323871c3267664721708b14071c318171071d552314c71a75ef32871bf60111c71bd21d6d471f50874cc71b949b428720f07920c71ab3df5d871b554d33c71b751f2cc71c35af03871b34e137071df29f3a871ad49342871ef29b20071a758723071c340b2d871a358725071e31bd32071a55092f871f1095260719b33b5ac71d521d324719c2006b671c431f332718d3995ec71cb3d513c719353135471a3481370719b50930c71eb1850c8718f28f6b871cb231394716173b24071697a306c719519772c71a73c5418718556333471892776b071834614dc71972915e071915d712871e50e5050718d4b53c071973714e871815892d4718d5831f471752a570071a505f63c717d06b82471bf09b47071533bb76471793855f4717f08e7f071dc0c700a71850e776871c33170b4718164703471c329b1b0717b67104471b12253ec717b3fd51071a516f54c71834873cc71c522d1d4717d1eb6ea71d01710f8717b43745871bb1db2a8717b4793f471bd2ef06c717752d300719d21b4b871631697f871a11b5490717358d22c7175547298 47 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 859000000 _ (window 1 11 2484000 527 429500000 2650000 29133 176 21 0x721f141774722f10d6d4721d1037ac726f0b327472135a52d8721565b0f872310016cc72690e31e871ff0a183c721b0e76d0720b5372c472531192a87205659064721b58108071fb59d2d4721349930472052f95e0721d0c566072015a91f8722d14550071ff0a17b0720737150471fd64504872155250f872015f70c0722131f3ac71f1473408721b3df1bc71eb6310a8722128932471eb31d5d472133e722071cd5b33c471df5113c471e552533071f35bd09471e34c13f4722f2b106c721200454a72271a825c71c969917472192a927071d90b97e4720f3f70fc71e13c74e872292350f871dd551298721f24520471df5eb0d4723103d15c71c956f39c72271e513471db1e76b471e954d12071c94f7420722913710c71cb10b7c4720b14740871cd53731c71df3514cc72093d300472290050c871cb07f7f471d95cb09c71c753736c721724b15071bf6ab02472112df024 34 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 864300000 _ (window 1 11 2484000 527 432150000 2650000 29223 176 21 0x727759729c72a14bf08c72712d568c72c50bf2cc727138b5c072bf25317c726b5153a8729f46506072672a46a272af344036726500981c72b50032f4726317b744726f4eb2ac725922373c726f1676c072650fd75072910f14ec72635e3128728d47501c72633df4c4728f29138072551597b4727b30145072592f962c72933bd0d072594f13a072850895ac725146f4d87269195688725b5f514872a91bd164723f59541072690e16f472476f3018724d1477ec724b0018927296259284725956b24072931353c8725157f2887257453428724b65d0d0728740b02872495c726c72a104729c725158b24872992910d8724d4a5404725134359472471597a872891c938872453bb56c728d2c513472415a52787269163584723709384c72773e70cc72450237d8725b25f544723d6470d072612c34787243579248724b5cd0ac723b0017fc72653732b4723730d600726b19145c723366d05072851f5120722d0b580872792bb11c723519970c72771f9260722d49943c72531415a8721f2db6c0726102f51c722d44b44072494831c8722160f1ac727329b018722216278e72470f6600722759b2187231207654721f2556e8726b1f3250722563f05c72532573ec722150737c727501f284 46 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 869600000 _ (window 1 11 2484000 527 434800000 2650000 29314 175 21 0x72d960f0c472ef42131c72cb6650d872e54c127c72d70c077072fa3c925a72d102d7f4731b29903872bf52343872e15bb01872d51c36d072f32f540072cf177714731722b0f872c1641168731504333c72ab4f34a872e949b03c72c115174072cf12b6ac72c361d05072db50f0b072b56710c472bf26b67872b342f53072eb37b27072ad36562c72f738901472b1321614730d0bf0b472b163704473030f315c72a34c146c72f10d13a072a34ad48472f52b909472a14ff3c872bd2a553472a941b48c72bb33b49872a560b12a72f10a02f6729d65f07c72b3449354729d15d73872b310f65472995ef14072d52b9218729945144872ef0690d8728912b80072bf239464728f4af42472d11fd30c728f62310c72cd2a7264728f1dd714729715b71072853d55a472c70614dc728942550472d12ff0fc728d3ef4f472cf275200728d223698729b167674728d1b96d472d722d01c72555bf4a072696d310872833fb4a072cd225080 36 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 874900000 _ (window 1 11 2484000 527 437450000 2650000 29404 175 21 0x733547d3e073410d56d873311db6ec735307960c732b0747da736f0413de732f5dd12c735d37f1f0732d62d03873314fb2dc73290ab7bc733d4b526873275e310c7333313508731d46148c73632731e4730d6991547337199608731b58928c737313f094730955f3c0731747f44c73173fb4c4735325529073012cd680734527f264730d35755873194bb29073031db72c733f0434d4730b39551c73135bf088733d2b72a0734500145072fd415524734d25712c72ff5772d8730b5a71707303273664734729511472e73736b0734723b19072ed62925c73491a5224730355b244732731f35072eb4055a872fb57f26472f56150a8733927315072f5359568733713330072f026366473243311e872e5401524733f18302472ed5292d473252a926072eb46143472fb44735072df54d35473391b507072dd31961872f12e754072cd5a5368730547114872e319e6fc72f345631c 34 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 880200000 _ (window 1 11 2484000 527 440100000 2650000 29494 175 21 0x73855a726873993d5424738755b288738f37f4e873873d74d8739b39b3ec737315f80073b11314e873872b160c73cd17322c737d0c57d873cf0d9250738361b09073c313734c737162b20073d11d1010736b309694739b2434c0737528b67c73c708b238736b3955ec738d5410c8737500f7f473cd00b04473753175c873bf0cf29c737124d6a87375619080736a6240c2738e15957673675a920c738b2554a0737736346873bb0050c473590817c8735d18b6fc73575592bc736141b42473475a532c73ab01f1bc733d41d5f873870af50c73575c3198738b38316073593e34b073a914505073574bf380739533d008735326b67c73575b517c734d679034734f123798735528963473630bb6d0734f61d09873614a1288734911d76073951691bc732f595370735b533074732925978e738c1b717073236ad15c7385277008732f43d510736538327473212137d0735d35d34873392356a0738b16f09473332216cc738d02904c73334eb38473553af318 37 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 885500000 _ (window 1 11 2484000 527 442750000 2650000 29584 174 21 0x73e165d040743716906073e518d71073eb4e32ec73df5d31ac741933119473d505f83c73ef45733873db6190b0742d14b0b073d729165c73e951f19873cd061840741b2211f073d756926c74291270e473cf28965874112711ac73c30077f073d54a728073c5259654740d1db12c73bf52d30c741316707c73bd57f21873cf29d53473bd50f2f8740f0fb09c73af0a581473f923b22c73b95c319073f71093a0739128780073dd27d42873ae0cd7dc73d349217e73b55e712874031a90c873a566310c73d12214ec73ab24167073c750502873a325f68873dd3171a873a358124873f50a91ac739967b06873d70e547c73970e17dc73bf4c90ac73c70015c473d537111873c80a554473f3000006739f12d73073bb3c12fc739728168c73d30ef440739333560473c13dd21c73974833fc73a1031760738f66504c73d92e3014737f11583873a33c1400739348b3c073c53c308c738962710073cb345088 35 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 890800000 _ (window 1 11 2484000 527 445400000 2650000 29673 174 21 0x74330cd80074594ff094743f4df338744d4bf26074352f963c744d4e7204742962b230745905764c74236d30a4744941f37c742f4494d4745151b09c742f58d2bc74870e3198743713d7387453421274742b0c7804744736346c743721169c747b29d070742b603134744f401260742f11974c746b3290a4741d6a1094747b1a509074470036887457409128742116977c746336307074250d778c745f09d448741b48f43074730f5084741916f774743105f6e8740f09383c7429441384741b2ad60c744733d27074073795e0743b257404740b2a5660743542d17473fb5e72ac74531bd20074075a71b0745b01d0b873f304589873f762b1cc73f3087878743540109874033a3524743f25326c73ef5f92a074052df5d473fd663008740b3934a473f932e5f0745407f03273fb2f3610744b17716073f9479458740d55912473ff38d51c744d09b1ac73ef2d5660740940b37073e555b3a8744b04b0c873f73975147419359328743105f3ac744500108873e90ff7b073f32f55ac73ed293654743113b30073eb4d738c73ff5430f873ed56325c743918b14873ed603090743704528c73d326777874094e108073e95f50f8742f17d24c 44 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 896100000 _ (window 1 11 2484000 527 448050000 2650000 29762 173 21 0x746f62b38474bb19150074933b153074b3029650748f0b17d4749154d2d4748b5df1e474e315905c749163501c74db0f723c74911c36d074d721311c7477709008747d38b620748957929c74d709f2b4748750f35874b93a71b474791c77a0748d5092c874832216d474bf3ab01874831816fc74af015554747d0817c474c326712c74795c51ec74bb33d054747f121744748b25d5bc747f0397b4749350911c74772496c0748f2d94f4747b03b7d874a92693a474755e312874972cf3fc74596791fc749b3e51d074735951e874933d52a8746d03d808748b1995bc74671d375c74893c737c746b2076e474af315034746d6210a4748d31d3e474530eb8a4748355b058746b5cf19c74bf09b14874752c15a874b5001328746b5fb10c74af2211d874695bf1c8748f46113c745d67d0e074bf0bd068745d59b2cc747352d1f0745f66509474a5127384745f2436ec74af1a51e4746635b564748144623e74631fb6cc74930f54d074614e3378749715342874595c914c747b1a1510745539f508748f087410744705b83c74a113513074435a72cc74535931ac743d6c3050748f01d3dc74433396287453537258744d61903c74931e116874371717ec746f1af4d874490337c074613793c474351bf7b0746324f4e074432b362c74753bd114743f27768c746f3d3190743d3f7508747120f3ec743761d1a4743b63d0e8 51 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 901400000 _ (window 1 11 2484000 527 450700000 2650000 29851 173 21 0x74f353929c75292452e474dd28571074e52ef65074ed48e3ca74f25691c874d75553d4750140732074c973b05474e511d78474dd011830750d0bd55474db2a365c752f1350bc74d13975d0751302f4b474db2f35f8752126911074d56290f4752b1310b474d54d5360751333500474d115174c74df47f32474d141149074e34a126874c560d1cc750f2d511474d15931d4750905945874b15d333c74f73e511074f9003504751910b01874bf5a5260750d0f929c74ad3076cc75011bd2b874b76670c074ff33b04074bd63905074d71f557874b52856ac74db2af46874cd03770474ef00351074b74054f474e92613b474b861f0d474f70dc3da74a705789474f90833c874b35d711874c754706074af5ab19074c12115a074a950f33474e50bf42074ad24167074e52352c4748930774c748b22d7ec74a73215b474b31fb624749937f5f074b14b72cc74a34913dc74e32d90dc749b68100c74d1057530749f5e717074c117d574747f4c556474b11c7600749f4f532874e90d3248749137160874b938f388749b47d40474d536f080749312d7a874e71ab10074bf0015f074c31414fc 42 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 906700000 _ (window 1 11 2484000 527 453350000 2650000 29940 172 21 0x753d33364c7567427268754724f69875713dd1e8753700989c758f15b22475413d353c757f2d71fc753d613134759115d0e075355a52c4754348d3c0753f42d48c755d4ab15c753767b054758324f170752a43757a75662ed35e751d08790c75351e57347531659114755156d020753d2ef5c8754b2095dc752b66d104758706d1f875211bf7f0754544b36475291a17a0752b4ad46875375d7114754732f498753160510075672992c47527499478757726d0cc75190f5864753b293598752b3a753c752f5d911c751d4c7474757f049114751f0d77e075374872d0751f3cb4f6756d06a222751d63b050755930316475154394ec75532cb27475275970b8756f0010f8751b60d08c753f4650f475451af470756700124c7515185744756514b190751128f6a075670811f075035b933c750f0e37e0750f61d134752d09367474ff26d73475333f1248750b46147c755129116075075bb25475234432fc7505205728752b39935874d74936a0755b17b0c8750520570075374230b8750d2eb5d075571d50ac75093d34e4754d1d320c74ff53d360754332111c7501569260751d08364474ef2ed6a8750f3cf3e474f544d48c751d3ed23c74ed577324750956d0c074eb2d5690750d15161074e901b860750d4252cc74eb57d2d075292cb254 48 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 912000000 _ (window 1 11 2484000 527 456000000 2650000 30028 172 21 0x759b52d35875cf27f38c759c42d4c475b91b35ba759d1b970475bb1595b4759156336075e709f2ac759b5d919c75d326d2ec75955cf1f875d50e13fc759139558875c90874d4758f2616a875a11f5618759360109475db0512a475755ab3bc759b1cd65475710d18d875b53cf240758724b6d0758d0597c8758d3155b875e102f05c758502782475cd2c70b4756f62f2d475b718149875735d130c758b4c9348758547242675c1326106756d4f94b475bb373110758337557475b53f10a075813a155c759928153875814f7374759107f71475731737ec759f453248757f27169c75af1154f8758134557475c117d2b475774a543075a93312c0757d5f111875815112c4757f38d51c758f0956bc757952930075c523b018757366d04c75c51211e8754555558475615db318756969b04475af3530a8757349b3e875a51a3424756128f71475774cf32475715dd15075bf1970c075676051d475a93a1030756f34d59075a537511c755b6a10ec75a902f440756b0917bc75a105f4c0756f56323075934530f8756362711875b127701075655d718475a710f34c75675dd13c75a92e3034756911574075b714b08075575e328c75833ff2b875615e514c75ad209074756163903475b30031a8755939f57c759b22129c755f61f074759335318c75590477fc75ad0ef148755958925475a12b9004755d37f53c756b17166075570f979c7571545068754549c50a759710939e755933b594758d1fb38075475d72b8755b60506475530db7847591187320754f09d7c075533095bc754f63d010759322d18c752f00792875615410ac 59 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 917300000 _ (window 1 11 2484000 527 458650000 2650000 30116 171 21 0x75f54c73c476191075ac75f350f35076133533c075f143d4ac760557d0b075ef4cd3f076312f515075f33c152076490270c875f10ef79476372850ec75f362d060764101d24875d36e715875e14c949475ed5d3180763518f20075ef15b71876192453d875eb2f75d2762c1e722c75d933b65c76331c10f875db3855f4763500b25c75e16510a4760b23948875e13db52475e953328875d95e51e875f10b16c875ce6aa0b275e61ff66675d22f865275e93de3fc75d751532075e51ad65c75bd0618f075c764b1c875d53f94e076012933b875cb2bb66c76131a129075cd6230b4761d10d17c75cd56b26476091fd2d475b7265770761510526c75c139d5c875e118160c75c164313c760b30b06475cd54f25c760722f27475c71c770475df4e917c75bf38f57875db21d56075c356526075ed37b25c75c15af1cc760b00b2e875bd3f14e075c537b4fc75a33a966075fb1eb28075b964b03c76051c315475af54f37475f735704875e900154475f91cd2a475ab61d19875b92c55e075b056528a75e82df226759d23b78475d142f22075b35bf16475d5263454759d6411d075fb1d104475a169f04875d919b48875a522f6e475d545b06475a33455e875ef1ad21075a31a773475cb15554875a71bf6e875bf1c959c75a33d350875c9115570759b56930875ab1596dc 49 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 922600000 _ (window 1 11 2484000 527 461300000 2650000 30204 171 21 0x764f56329876670616a8768b2931a87693005348764d35156876631d159c764519773c764904f7c8763b24d6f4763f45b48876436190ac76930611cc76231bf854768101d40076431ad6f0765b4b51a0763d641068767b2bb1c476374ab42c768d187054763731761876610a95b8763b275644763f2d15b876355432e8765f489044763524b694765d0af58476151dd81076375a911c762f4f1350763504d78876293bd56076553ef1f876276370dc764f4bf04c762343d4e8764b2cf43876274e33b4767b105144760f6c116876492cb43876211eb73476454052c0761f3a758476353fd3c4762164b074765f069448762537f550765f01946876254d534c763f3ff2bc76234fd30876432094cc760d5cd30c76392e1494760b5693e0762353329c76113a15e0766109136476076971847655351130761f4b9390763b4fb058761765f060763d3d92a875fb2537d875fd6f90dc7611633120762f01b6c076155f7148764d3830f4761106d800763d2af3d876114cf3a0764d16938c760f52d31c764b329154760f499408765901132c760d379598765d1471a8760918177c762d10f5f075bb8491e4765f02522876094374dc7633405228760d465460761b4213e0760949d438760d4f137075fb3e95d076015f9228760941b4cc764729f22076015b129c76512550f876091c170c764f07f3547605655094764d261184760b46741476432a922c761b17363c763f0014c8760b4d735076175ab03876073035e4761b3e739c76270b35f4764f0053287607263664761d26353075f72e56a8763b36113476033255c0763f10b3c476030fb76c762d2f932475fd5b3224764127d1b075fd5c91dc764b2070a475ff1ff6d476053e5494764128b15c765500106c75ff15b72c763f1f924475f73ef52c763b33f04475f965f01075ff4f730c75fd4c1378764119122475f1677074764913b104 69 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 927900000 _ (window 1 11 2484000 527 463950000 2650000 30292 170 21 0x76a341f4d076e52eb11076952c16f076e52b115476a75ef0f476f708313476a327f66876cd12351876956371d076db1913b076a547f3f076e70d332476a125567876b54a324076954e53c476cd1cf3dc768d4f341476e71cd00476933b354476af3c5364767d10588076d323d240768f59526c76ad0d3640768f01981876b142925876935b31a876af46f1dc769328764476c731b1e0767f0f184476cd2cb184769309b78876c119143476891c374076d518523c768f5312d876a93cb348767f60924c769f3db3e4768b5ed17876c320536c76811fd74476c731f0f076890bb7b076bb1b342476873295aa76d1212056767d61716c76a7467148768557322c76c528d130766f083888767520975476810757b476b921730076a71d74ac76d500101876734534e876933b13c8767f1b36e876d10370d876754b542476cf0830d8767751f35076c91c107076714354d476cb0ab078766956534c766f66d038766b3a356076bb0e11f4766d43f46c769935128c76634df408766558b2b4766b2b3600767f40f314766501d800769d371120765b557360768110960c765748b4d476ad2310f076576231e8769b2df22c76671b76d4767b36d404765f01981876610b37b8765b1d173c766f30752076655db0c076a90012ec765b6450347671389408765a24968c76aa0791b876595d812c76a711c0f4764756934876950f5330 51 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 933200000 _ (window 1 11 2484000 527 466600000 2650000 30379 170 21 0x76fe1cc6f2770233b57276f9647098771348f25076f54c93f877411eb1a076fb4a33c876fd46140c76f75e9158772321d42476fb0137c877114d716076f331f5d0770147333876d3649304770940534c76f350732876fb21b64876f124b66c770159100076e71377ac77330e72f476ed13b730772f21119c76cf6e90f8772915b31476e52d9640771d0754c076df0f77e8771d06d4b476eb14972077330ef21076e364108076f91fd5c876b75b14b4772d1f10b876db5592d476f94cf14876d92756ac773306b03076d75cf22c773307900876dd42d494770f15b46476dd4ff314770b0fb4b876cf62918476ed0956ac76d941948c76fd3d324c76cd65310476cf35d5e476d94e7328771f1f310876c36b70b877111bf31076b34915c876bb4b952c76cb5ef20077171c124876d327765877111c32c076d536d54476e344333c76d10757a4771f0ab17076c909b7e4770f10133c76c951730476d550d22076b756d368770904d36876c761d04476f926730076c35372d876ff2192b47707167274771700102876c318f70c76df03d65876a730372876c954521c76bb6270f0770317128476b967102877071ff11476bf5112ec77031bf1dc768d76311476f11373d076b715b72476db3612f476b32cf61c77070d703476b511d73c76ef29f1c076b520569876e93a703c76b20427c276da3d61ca76b106b7b076db3d119c76a511d7b076bf16363876ad5d713876c10436bc76ad54527476bd5470dc76a30b17e876c352505c 55 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 938500000 _ (window 1 11 2484000 527 469250000 2650000 30466 169 21 0x77533c950477831b9420774f48f40c779d08d22c774f31b5c477872272f4774d4eb36877694c5144774d1df6d47797091260774d5a11bc7773471068774b131750778b1b329c77312e3734777f1773f477470e179c776943320877892d70b8779d0010547735677164774d267618774351b2e877590ab670773f20d6c87773241350773f53b2d4774f50f1d4773d63507c777139313c772746957c776d275374773f2fe5be774959a0aa773129b6c477534cd19477352b7678776b3cb11477332396f8775147f260773553b30c776d1bf3bc77333fb4e0777513d324772357736877613a918077275f1210773b2fd558772b2576c277653171f27731261658777b1e5044772958d274774700769c772b33f5a0777d119010772b097794775d1eb398772917171077531f542c772944943077672d90b4771d4334f477692491607721529314775f3250d4771f117798773f21b52877195073d8771d5b125077154e7440772326167077210197f477390436ac77155ab2d4771b63b0f477234af390773f2ff4087720277662773e4561f6771953334477710e308877175ed1d87727527234770b3dd5cc774f39d10077195d915c772b4a726c77156350a8775f259090771559124c774940b010770f57d2d077231096cc76ff65b214770507987477135d117c77471953f077154f1328774532921c771306b7b877511cd2b076f75094a477211d55f477071d770c772905f62c77086090d8772b4b106e76fb1c978477133794b4770545b430771b5270c0770163104477432d704476ff3df4f4771535b44076f523f71877530730c476f936f5c8771b3fd2e0 60 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 943800000 _ (window 1 11 2484000 527 471900000 2650000 30553 169 21 0x77ad3b550077b713f6b8779d2a36ec77a7617124779f3975e077c92c545477a94bf3bc77ef2ad02477a75b520477ef13529477a727568877fd07508477a15df1a077a52fd5d877951637a477e71e112077931177d8779d61909c779318776877cf15d3f0779b4fd31077d332111477c93f705877cf0014ac779954529477d92c709c778f68103077d72451d0778707986c77cf2cb1f4778560324477db24508c778f65105c77cb395020779362d00477c9397008778b2196dc77a34fb178778933b59077b903950477831a9738778f4c330c77855a91a877a51b551877835d313877bd33f06877814a13a0779528b508777748f45877c919b114776b69b11c77b72bb1f8776d65919c77a145d140776d1817b077c51e70407779123754779949d0f8777724968c778156d17c776f63b0dc77af195354776b19b77077af22528c775f2d16f477ad163368776d65903077b529306c776f18572477a5149408776f633048779b33f29077711e16c077775631bc776d5eb13c7773313580776d36355c77811c15cc776858b20c77882234cc77650e3778777d4d515c77594b5440777f23b4f0775f63707c77b30f703477634c136c778d44900c779d00142877ad1830d4774365125c77771a3590775751f334778141518877514a545077713cb370775905f7b8779519b30c775935d56077751bb554 50 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 949100000 _ (window 1 11 2484000 527 474550000 2650000 30640 168 21 0x77f73a35d8780b49735c77fb4a7448783326b35477ff6230b878174f115c77f960b160784d1490b877fc5162e678352a61e477f735b59478431091f077f70f777078431a30a477ed5db224781946b12077f346545478253a916077f5423490780352d1b477d16a327078411850d077ed4bf41077fd18d6a077f30437b878074f515477ef48d40c781f25339877e54bf45c780340138077e518576c77eb26367877e649b42678241513a677e765d004783b06911877dd4dd42c77f539547c77e74194a4780504d64877e70797b878272351ec77e70dd77c782d1c31a077e763102c782d0772e077e656423a77f92de4c477e363d02677f327d57e77f154d10c77fd00167077db1bf70c780128b42477df57921078133a305477d52636cc77d936f59477d765107c78111d538877c95b5328780d01f50077cb601204780137924c77c05d632278180a634277c551b41477cd17178c778b1c39f477db33b54877d50a179478250c90b477cb57d2c478071c139c77c53d958478151e51b077cf476418781a0c222e77c923b6dc77e93e731077c36810a0781d14b0b077cf4da33c77ef0ba5b477c553731877cb2bb60877c12316fc77c549d41477c745f42877e93e924c77b949b4a877d521d5e477a76b21e277be54d32477b51af7b077b70ff80877b709183c78150a90c077c14cf37077ed31b2a877b95bd23c77bd4f537477b75d122077e140322077ab5f729c77f93030f877b724d69477dd1d54cc77b525f68877c954f0cc77b16210c077b337b55877b362704877c91ef59077a322b73877bd3c542c77b15132e877cb23d50077a962113077d72eb360 60 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 954400000 _ (window 1 11 2484000 527 477200000 2650000 30726 168 21 0x78575a7200788b3e902c785b547270786f0116bc7859147720786700b710784b57d2f878911d72cc785557123c789115734078530e377878873ab08078495af27c786548927c785125765c78990ed204784f25f66c789722d054784f5971cc786f4c9024784f5152d4787f3dd040784b405490787f1b938c7849417478787b3a70ac7847425474786b2f9388783f13778078653b12bc783b30b63478534972a4783b65b094786b46b028783f455464788f179084784340b48478612c5424783b04b7dc787b0373dc78214495ac786924d37878394913e878592ef3f878373dd4dc785f1f54687821655210783b5fb06878313a3560784737944078275d726c78810131fc781b51149478574870a4783524366c786d1e92f078236c102c788306d10c782f3f94ac785b3f90e4782d5bb1847865315138782b627074783f5410c4782d1e56b8786b1692d878215732f478352875b078212f564c785342f0bc781762b2207875043228782955b26678363814787827195714782d55b20478056972747825519328780b6132f878414c311c7819057840786d04b294781f5c51ac785d1df2bc78095773dc783d0ef5e4781f10d764783b4c111c781d14b748785133b1bc781b0417ec78451f1478781d185710782919566878150837e078354ed0a078152d763078254992f0781360116c785f04f2ec7813165760781f5e30447815587244785b15f26877ff5db32878572df02478114f338a786408b18078093d358c78432f32b4780f193748782d4cf14c780b2b965c783525f43478052c7684782f4251f478032d5664783b2b32e0780d1a56e078571870b477f165b24478311a34c477ed1eb7f4783f2b91f0780736354c78570a5010 63 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 959700000 _ (window 1 11 2484000 527 479850000 2650000 30812 168 21 0x78ad1e56dc78ef1672b078a958726478db40b05c78a70e37b878f913510c78a762310478f70ed1c878ad16570c78c145d28478a719973078c52494fc78a716d73878bd51911078a557d27478f50d119478a63a752a78e92900bc78a33df4e278eb18d1a678994f73e8789f65903c789d1ef6fc78c745b0d478934dd44878b31a160c789d5c319c78af4e51ec789545f4b078d72d31a4789763d0b878a1073778789152b39c78a94a32cc788f0ef7e878d12c11ec788d4a347878e514b0f4788f0c97bc78af10b5e8788769506878b14e3068788d60d14878df10b15078933c54e078d91c3148788f2f95f078992ad5b0788f4b2394789908671c78851317a478874074f478893d151878db159010787565522478b933f25478731cd7ec78db0c3014788b29f614788d34f544787d2df67078cd15f1fc787f0db7d4788510577478850957a878892b75ec78871e16b478d7009094787d4fd3a478cd14f1ac787d0bb7c8789d3dd2f8788161e08878bc1f82c6788159d1d4788726760c787f53b2a878a91694ac787f4ab38c7899299490786d5433b478a9293350787d4d735078a30ff53078744bf3fc78b0351120787956926478c1137210786802c89a78ae0a246e787b54327c7895509030787b4b537c78c509f1d8786b2f568c78ab15b41878713fe49e78aa18b34878674174e878bd09310c78693e94fc78a921d25c786d5cd15478a524b28c789700156c78b323504478674e937c789f3a7048785b63b1b078b51db00c78693ef4bc78b70b9150786560f10c789d3af050785f67901478b30cf178786347d42478970834c4785f603134789b2ff17078553b15b4785755f328785b4f537c785d42d48c785d153728787d4b7078785b629044786f49b2387855659064789b09736c 65 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 965000000 _ (window 1 11 2484000 527 482500000 2650000 30898 167 21 0x78f12cd710791d4f31247901663010791b47126879035272dc792d01f57c78ff65302c79095a512078e535b6b0793b0cd38478f912377c791340331878f96310a0793920726c78f552b344792338b25478c314f99079293a116878f52ad66878fd52929c78f85322e2793811d33278f365f03079111f955878f74e335c790558b09478f55c5184791117959878eb5af28079050836d078ed38f57879015590f078e73755dc78ff3b142c78e356932879270dd3e478eb54f29c791b38d18078d160d2f0791f36710c78ec550262791614e4a678e560f13a79370db16a78e74b53d4791145f08c78eb5a11b478f74c328478eb36754c792521b27078dd4394c079211772f878dd277694791d2cb16878cd0eb85c78db4194e478c92bd73478e72e159078c53176e878d141953478d910378478e74b52c878d922f6b078f547120878d74df3a478e931d4e878db1df6c478fd23547c78d50757cc790110550078d76010bc791521122078cd01783878db5c70c878a763f3c0792113508078cc51f360791417928478cf1a172078fd0d350478d35ad19079170e928c78d13215b478f54770c878d357520c78ef39932478c15af2f478cb59d25478c93a357c790b0d73b478cf55b26078dd4f71f878c7609154791312323878c15c327478ed2e13e078c11477b878ff0eb45478c74cf3bc79131db0f878c511d788791b08101878b543956078ff2b11f878bf63111878eb0c958078bd47d47c790b24508c78b540756878e33d928878bd40d4c878d900969478bd5172e478fb12f31878bb6150ac78e700557078bd26964478bf4f32e878b95bb18878fb23116478b536757c78c55750c078b11e770078bb1736d478a93655e478e33db07478b115d73478f909f28c78a16970d878cd51700078af0e979078f311d2dc 66 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 970300000 _ (window 1 11 2484000 527 485150000 2650000 30984 166 21 0x794f34563479754dd10c794d5b52a879893cf0b07959613080798f309184794f4dd3f079550f9788794b4734a879612535d0794765f1347973029630795652e2a6799c10421a794d5bb23479590d1740795361d064799b0ef210794f635080798d333054795157f218796b4711f079415cd2bc7957081758794b51b33c795d4013c079492a9664797521144c793702d898795350f21c79454cf3a8797d3091bc79434014a4794b325534793b515380797f31705879334474e0798b159014793d5c315c798512b1b079372b163879414233f479395112e079851230c47937633008794f40b2d879355b1198797703b34c792923b710798505909879315332cc797724d08079255dd224796f2191d8792f4b9388796109349479255093487953291378791d69501c79470596047921275688794940d1bc791519a7a6795f19f2e679214f1340795f0953a4791d17374c793d2754b0791928b66479530a742c791367105479454210c0791922d68c79550f5380790b28569c792159f000790b5572e87929451264790f3dd4d0793935d260790d39353c793d0a54d479014a147c79471e12d879070dd7bc793f3431a47907127788792947f184790b5112f4793d10f44c78ff353614790d5fb09078e30ed90c79511f5050790744144c791354b17078f70b584879154e123079075931ec791d533074 50 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 975600000 _ (window 1 11 2484000 527 487800000 2650000 31069 166 21 0x79af56926479f327b08479a32b16b079b95431a8799f64715c79e52092b879a165b0ec79b958909479710dd9e879ef06b30479a161312879bb4e317c79a109f79479df14f2f8799d43949079ad1eb61c799d57327479db241238799b50935479dd2391e4799b41f49c799d15373079995592b079bd4cf008799d50b2ec79a52b9590799b10374c79cd29329c799741b4a479b54af130799747d3fc79bb3ed204799950b2e879ad0a567479934ab3e479e30bd16879953d34f079d113b364799526765c79bb311330798760520c79e3121004799133d59879db091230798f5432a479c72332b4797d17d7d479bd0b94b0798323b6cc79cb295060797b4a348c79895d3134798110979c79b730d22c798554527479a52f53b479755af2c479cd11f15879736051f879b72b71ec796d0bb85479895291e079732876d0798515b6d0797522f6f879bd0ed32879755dd1cc799305167c797741149079931fb524797560f07879b9213100795940b60c79ab29922c79616bd0947983295558797f5bb01079b90012f4795d6cb08079a923129c796b45f464798753b00c796f467408797f3d13cc79651217b4797b5251a0796b379568798350110c795d23972879b90d90a4796364b09479b31c107c796901f7c0796d307578795d5ab290797d52f0807959525368798314754c795b36359c79794dd0ec795b3c151c798146110079475ab374798b409060799500946479ab0011a4795963b08079695b1030 54 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 980900000 _ (window 1 11 2484000 527 490450000 2650000 31154 166 21 0x7a053015b47a4925700479fd2036f47a5306104879f74a54647a035b517879f56730cc7a293332d479fd54f28c7a2b1e73f079f91197887a250bd54479fd13d7387a4d09b02879f70297d47a4108922079f754d2787a371e51fc79e562b1d27a0c3bb35879ef57f2747a0d42928079ed3156087a1b45505c79f31e96c07a253970d079ef5293147a1b3db19879f14354707a3129b10c79f14114887a013c13e879eb65f0387a4103b08c79e90398107a1b21d3d879d15b93c87a2129929c79dd58b3487a2b1f524c79e551538c7a074ed0c479ed4384547a1e35818e79df53939c79f53ab4807a290013d47a2f07f2ec79df44d4dc7a331df02c79e95eb1047a0d3752c479e32db61879f70c36a079e35152d87a173a700079d367d0f07a310950bc79d34035707a270892ac79dd3255d87a231192a879e152d2a879f10e168c79dd44d4547a2115926c79dd5ff0bc79f751501c79db60d09079fb4411a479cd1d57647a1530907079cd1037dc79df44b3b879d717171479fb38929c79d248441e79dc4623a679d35372b87a1326b14879cb4654307a011b738879b940158c79cd13371079ca38b5207a062a713079bf30963879db25d55079c72fb5c07a1700d03479bd2af64c79f53a703c79ad6830f879db29f45479b52c765c79e140b18879a96cd05479cb3d73d479a94df46c7a0310d1bc79a54b94a479f12851c879af4214e07a0305b19879b30857c479b74d734879b33255b479d54890e079b55d911479d50815d079b362701c79dd3851f479b35372947a0103b11c79b31d36c079bd42d3a0 58 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 986200000 _ (window 1 11 2484000 527 493100000 2650000 31239 165 21 0x7a3d18b8587a4f4854907a5561d0b07a612635d87a416152787a491d176c7a4310b8247a7b02f5947a3b6a91747a734112247a4718f7847aa109d05c7a4b4294cc7a793e91847a5161d06c7a9300b3607a4d0c57b07a951c71907a5160b0987a951ad1b07a372557a47a793d11a07a5b1136c87a930053487a4f44d43c7a8d2ff0207a4d3cf5007a971f30647a6f4a507c7a9d0051247a3f4834c07a693ff28c7a3d3ed59c7a793e30ec7a4d4bf37c7a5b3a342c7a7d2e52587a9b0051287a494554407a654492287a274f35087a7909d45c7a413135e87a8b1d11107a8f17d0847a930051287a2b1958207a733c70ac7a3d4e13b07a6d3792147a415592847a5b0776587a2d49d4e07a554372c07a3f3e94c07a8d10906c7a3332f63c7a3d64b0007a3b2356b87a4949d3007a3b3895647a832110f07a3757329c7a573e32dc7a2f0a98187a513ed3287a2d5f92207a7f0392e87a2b5bf29c7a4318d6707a395bd1607a710474207a371537307a772df0007a372336787a4b4452b47a330177d87a593952647a3132b5b07a750833087a335ed0d87a4b3713ac7a2960b1747a531cd4d47a1d0a78607a213d559c7a2d5c31787a7707f2107a2d1eb6bc7a7d07d0207a2357f2c87a5741707c7a195733647a392195b87a295572647a2b2d95d07a235372f47a632cd0f87a1f5cf2047a550b94c07a1762d1a07a2f2675c07a234154847a710bb0e87a1f3635747a4b06353c7a1f0c776c7a631fb0f87a0d27d7107a374a516c7a194114a47a5517932c7a1563503c7a4f2e51647a150417cc7a195252907a050b983c7a3d0bd52c7a131ad6fc7a492c12247a0f3295b47a254752687a0f06f7bc7a273ab38c79e50b99687a0155f3807a0f26d6487a4f1c920c7a0560b1787a075b122479f16033107a135272287a0763d0547a590371107a073955447a313a12107a0552f3047a4b28b058 69 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 991500000 _ (window 1 11 2484000 527 495750000 2650000 31324 165 21 0x7aa91957507ac532f4447a9f6b30487aa10d78147aaf23b6707ad14551107aad4973c87aeb2112087a954a55207ab13d34947aad34357c7aed16f27c7aa33bd5587ab71e760c7aa52536a47aa95ad1b07aa72056c87abb33d4747aa72ef5ec7ab30d96e87aa73e34d07ad71b33f07a9f53934c7aad5b90f07aa73ef4b87acd0915747aa75f50d47aeb1af1987aa32e96047af30c30f07a916dd0487abf4ff0687a815bb4187a8d0578bc7aa318b7087abd3813887a975133ac7a9b10b7a47a9114f7ec7aed0db1247a956151bc7aa34653e87adf18b2887ae50012f47a7f69b2307add1133187a9d5133147aaf5790507a7d5424ce7aae51518c7a9f5412807ab94ab13c7a990a17cc7abb45f1b07a9b1c16f47ad719130c7a9c15572e7aab3304b87a9c5ac1a67aa332e5307a970238087ae31e10b07a870b58787ae108b2987a995352cc7ab50236607a994c938c7ad728f1647a955632a07a9b5592347a9753b2b47aad30f4707a975911f07ab14552247a9728f6347aa13dd4287a954c539c7abb3d32147a8953939c7ab52e53f07a9547f3f87acf2af1ac7a9536f5587ab51ff4d87a911337647aa54a12607a856091fc7abd12b4b87a8f45b42c7aa905765c7a873c95507abd3611b87a8f6130507acb27117c7a872256e47abb34920c7a895692a07a934e12dc7a834a54507adb0770fc7a894234587ad11bf0547a854833e67aa24372107a7b5ed1c07aa905f5847a776630c07abb2672147a814614107ad10090507a7d54f2bc7a970d963c7a7d62709c7a8d5251a07a691c97e87aa33d721c7a792c76547a912f74c47a652c77247a7131b6407a6d1d77847abd2a902c7a6b4335507abb2d10247a4d6973247aa10475807a6764b0ec7abb0d71887a6d56f22c7aa101549c7a672df60c7a7d1036547a6524d6a47a9f29b2387a5756b3747a5901f8747a613e95107a9b2cb2187a6163f0947aab2070f07a6755f2447a9341702c7a6558b20c7a6d30d5547a535d629a7ab10de0427a636210347a9730d1987a634bf3707a7f4571c8 75 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 996800000 _ (window 1 11 2484000 527 498400000 2650000 31409 164 21 0x7af16a30647b4320711c7af831f5e47b2d2c028e7af70617d87b232993807af95872087b312b91c87af124f6d47b4709d0cc7af339f56c7afd5bf1007ae12117707ae74834907af10ff7607af33515587aef6170987b0157f0187aed5b51dc7b350392d87aeb5e51307b1f2c72487ae95ee13a7b024dd1447ae72456ac7b233310c07add6391847b3317310c7ae951d2d47b074c307c7ae94bf3707b1b2772b87ae50567d67b1e1173d47ae74f73287b094351887ae561907c7af52af5347ad56690fc7b0b2f33087acb6c50f07aed4f32407ad74714a07b0b4010ec7aef53d13c7af900168c7acd1218107aff1f94b87ad14df4207b0901b5407add41547c7b050bd52c7add10b7507adf5472547adc2eb5e27af224e5327ac54bf4f87ac748d5207adb18d7107b1d2051a07add5172d47afb0ff5a47af53ed2ec7af90016447ac30f18647ae52bd5547ad142b4c87b0138f1f87ad556d2607b0516d4407acb3e954c7aeb4b51ac7ac367d0f87aef41f23c7abb6b30e87ae12955307acb61d0dc7adf1976207acd3fb4887adb0057087acb42545c7ad74213907abd57931c7ac70b57a47ac32e16387ac91cd6d47ac94214707add5051287abd1657ac7ad54a72b87ac943d4407aff1013e07ac52cb6247ae91c74ec7ac32e16247adb5510547ab53816387b033090687ab16ab0f87ab32d56e07ac15c91987af73830a87abb09b7f87aff0573d07ac30e37647ad73e93507abf2d75fc7af92eb1307ab35333887add4911087a933437947ad94af1207ab95332bc7b090a10147ab127b6b07ae33212ac7ab166902c7aeb12d4047ab50f577c7ac90bf6907aab0278587ab741f4707ab55832107b030cd0c07a973e96487adb1334f07aa744d4e87ae90cf4087ab31e16bc7ac52cb4e47ab333f5747aed2f50bc 66 (by decide) (by decide) (by decide +kernel)) ?_
  exact window 1 11 2484000 527 500000000 1600000 31493 130 20 0x7b374194747b493973f07b316190a07b7b00b2687b273d15847b2d5f71747b335d911c7b6f2f305c7b2f29165c7b652a92707b311657287b355af14c7b274554cc7b7b0352207b230bd8247b5925d3c87b293fd4f47b475010947b1543f5947b5d01d4cc7b1d3d35a47b5b21137c7b2b4c53747b5d2a328c7b296010c47b652611cc7b214c54007b235d31d47b1b42b5207b652891347b1d41b5147b5b3930647b1b5533547b3b54f0347b1d3995a87b313634bc7b1d1c17287b611a727c7b2156f2187b6311726c7b0d6711387b1b4414687b1b3395a87b2356f1a47b1d1217447b512c72187b1901d7e47b5d0e72b87b112197107b611291d47b0b2577287b6713702c7b195bd1907b2520960c7b133b55507b214e72947b0b1b577c7b611af0207b1706d7a07b5d0012ac7b0d5792c07b471653ec7b113cf5087b570253187b013a96087b610d30747af75f933c7b155112c47b135e10f87b1d5790f87afd5ad32c7b3f3bd0c47ae527d83c7afd5773887afd4715087b192575cc7b0d60f0907b4f0e72c47af921b78c7b4b2cf0687b0b42d4547b155870dc7af538b64c7b1b4c32107b091677207b1157d1547b075c91987b1d51d0f07b075e31347b4d19f1907b0119f7447b3330b29c7b252294c47b3f0054487afb3835dc7b510591e87aff5912887b2106d6387b0761b0407b233f128c7b0560d0a07b2b0b55607b015332f47b031ef6cc7b010f77887b1746929c 53 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000000 in
theorem layer2 :
    let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+4 ∧ x^2+y^2+z^2=s
    ∀ n : ℕ, 1592 < n → n ≤ 1000000000 →
      (if 4=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if 4=2 then n%4=2 else n%4=1) →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  refine joinRange _ _ 361592 _ (window 4 10 358000 201 180796 180000 0 602 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 721592 _ (window 4 10 358000 201 360796 180000 0 850 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1081592 _ (window 4 10 358000 201 540796 180000 74 966 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1441592 _ (window 4 10 358000 201 720796 180000 604 597 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1801592 _ (window 4 10 358000 201 900796 180000 851 492 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 2161592 _ (window 4 10 358000 201 1080796 180000 1041 430 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 3000000 _ (window 4 10 358000 201 1500000 419204 1202 531 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 3950000 _ (window 4 10 660000 272 1975000 475000 1296 692 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 4900000 _ (window 4 10 660000 272 2450000 475000 1621 593 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 5850000 _ (window 4 10 660000 272 2925000 475000 1892 527 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 6800000 _ (window 4 10 660000 272 3400000 475000 2128 480 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 8300000 _ (window 4 10 660000 272 4150000 750000 2340 541 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 9800000 _ (window 4 10 660000 272 4900000 750000 2641 490 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 11300000 _ (window 4 10 660000 272 5650000 750000 2912 450 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 12800000 _ (window 4 10 660000 272 6400000 750000 3159 419 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 14300000 _ (window 4 10 660000 272 7150000 750000 3388 394 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 15000000 _ (window 4 10 660000 272 7500000 350000 3602 271 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 17100000 _ (window 4 10 1045000 342 8550000 1050000 3593 543 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 19200000 _ (window 4 10 1045000 342 9600000 1050000 3874 508 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 21300000 _ (window 4 10 1045000 342 10650000 1050000 4136 480 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 23400000 _ (window 4 10 1045000 342 11700000 1050000 4382 456 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 25500000 _ (window 4 10 1045000 342 12750000 1050000 4616 434 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 27600000 _ (window 4 10 1045000 342 13800000 1050000 4838 416 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 29700000 _ (window 4 10 1045000 342 14850000 1050000 5050 400 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 31800000 _ (window 4 10 1045000 342 15900000 1050000 5254 386 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 34800000 _ (window 4 10 1045000 342 17400000 1500000 5450 450 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 37800000 _ (window 4 10 1045000 342 18900000 1500000 5719 430 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 40800000 _ (window 4 10 1045000 342 20400000 1500000 5975 413 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 43800000 _ (window 4 10 1045000 342 21900000 1500000 6221 398 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 46800000 _ (window 4 10 1045000 342 23400000 1500000 6458 384 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 49800000 _ (window 4 10 1045000 342 24900000 1500000 6686 371 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 52800000 _ (window 4 10 1045000 342 26400000 1500000 6907 360 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 55800000 _ (window 4 10 1045000 342 27900000 1500000 7121 349 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 58800000 _ (window 4 10 1045000 342 29400000 1500000 7328 341 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 60000000 _ (window 4 10 1045000 342 30000000 600000 7530 216 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 63800000 _ (window 4 11 1265000 376 31900000 1900000 7580 408 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 67600000 _ (window 4 11 1265000 376 33800000 1900000 7827 395 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 71400000 _ (window 4 11 1265000 376 35700000 1900000 8066 384 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 75200000 _ (window 4 11 1265000 376 37600000 1900000 8298 374 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 79000000 _ (window 4 11 1265000 376 39500000 1900000 8524 365 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 82800000 _ (window 4 11 1265000 376 41400000 1900000 8744 356 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 86600000 _ (window 4 11 1265000 376 43300000 1900000 8959 347 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 90400000 _ (window 4 11 1265000 376 45200000 1900000 9168 340 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 94200000 _ (window 4 11 1265000 376 47100000 1900000 9373 333 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 98000000 _ (window 4 11 1265000 376 49000000 1900000 9574 326 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 101800000 _ (window 4 11 1265000 376 50900000 1900000 9770 320 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 105600000 _ (window 4 11 1265000 376 52800000 1900000 9963 314 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 109400000 _ (window 4 11 1265000 376 54700000 1900000 10152 308 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 113200000 _ (window 4 11 1265000 376 56600000 1900000 10337 303 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 117000000 _ (window 4 11 1265000 376 58500000 1900000 10519 298 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 120000000 _ (window 4 11 1265000 376 60000000 1500000 10699 256 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 124500000 _ (window 4 11 1485000 408 62250000 2250000 10818 340 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 129000000 _ (window 4 11 1485000 408 64500000 2250000 11024 334 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 133500000 _ (window 4 11 1485000 408 66750000 2250000 11226 329 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 138000000 _ (window 4 11 1485000 408 69000000 2250000 11424 324 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 142500000 _ (window 4 11 1485000 408 71250000 2250000 11620 318 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 147000000 _ (window 4 11 1485000 408 73500000 2250000 11812 313 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 151500000 _ (window 4 11 1485000 408 75750000 2250000 12001 308 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 156000000 _ (window 4 11 1485000 408 78000000 2250000 12187 303 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 160500000 _ (window 4 11 1485000 408 80250000 2250000 12370 299 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 165000000 _ (window 4 11 1485000 408 82500000 2250000 12551 295 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 169500000 _ (window 4 11 1485000 408 84750000 2250000 12729 291 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 174000000 _ (window 4 11 1485000 408 87000000 2250000 12904 287 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 178500000 _ (window 4 11 1485000 408 89250000 2250000 13077 284 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 183000000 _ (window 4 11 1485000 408 91500000 2250000 13248 280 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 187500000 _ (window 4 11 1485000 408 93750000 2250000 13417 277 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 192000000 _ (window 4 11 1485000 408 96000000 2250000 13584 273 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 196500000 _ (window 4 11 1485000 408 98250000 2250000 13748 270 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 201000000 _ (window 4 11 1485000 408 100500000 2250000 13911 267 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 205500000 _ (window 4 11 1485000 408 102750000 2250000 14072 264 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 210000000 _ (window 4 11 1485000 408 105000000 2250000 14231 261 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 214500000 _ (window 4 11 1485000 408 107250000 2250000 14388 258 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 219000000 _ (window 4 11 1485000 408 109500000 2250000 14544 255 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 223500000 _ (window 4 11 1485000 408 111750000 2250000 14697 253 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 228000000 _ (window 4 11 1485000 408 114000000 2250000 14850 250 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 232500000 _ (window 4 11 1485000 408 116250000 2250000 15000 248 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 237000000 _ (window 4 11 1485000 408 118500000 2250000 15150 245 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 240000000 _ (window 4 11 1485000 408 120000000 1500000 15298 194 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 245000000 _ (window 4 11 1661000 431 122500000 2500000 15384 269 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 250000000 _ (window 4 11 1661000 431 125000000 2500000 15545 267 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 255000000 _ (window 4 11 1661000 431 127500000 2500000 15705 264 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 260000000 _ (window 4 11 1661000 431 130000000 2500000 15864 261 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 265000000 _ (window 4 11 1661000 431 132500000 2500000 16021 258 21 0x3f233803853f6c2940d3 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 270000000 _ (window 4 11 1661000 431 135000000 2500000 16176 256 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 275000000 _ (window 4 11 1661000 431 137500000 2500000 16330 254 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 280000000 _ (window 4 11 1661000 431 140000000 2500000 16482 252 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 285000000 _ (window 4 11 1661000 431 142500000 2500000 16633 249 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 290000000 _ (window 4 11 1661000 431 145000000 2500000 16783 247 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 295000000 _ (window 4 11 1661000 431 147500000 2500000 16931 245 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 300000000 _ (window 4 11 1661000 431 150000000 2500000 17078 243 21 0x42cc02467f42d349015d 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 305000000 _ (window 4 11 1661000 431 152500000 2500000 17224 241 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 310000000 _ (window 4 11 1661000 431 155000000 2500000 17368 239 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 315000000 _ (window 4 11 1661000 431 157500000 2500000 17512 237 21 0x446339e38144aa20d1cf 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 320000000 _ (window 4 11 1661000 431 160000000 2500000 17654 235 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 325000000 _ (window 4 11 1661000 431 162500000 2500000 17795 233 21 0x45bc3f02bb460212726f 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 330000000 _ (window 4 11 1661000 431 165000000 2500000 17935 231 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 335000000 _ (window 4 11 1661000 431 167500000 2500000 18074 230 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 340000000 _ (window 4 11 1661000 431 170000000 2500000 18212 228 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 345000000 _ (window 4 11 1661000 431 172500000 2500000 18348 227 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 350000000 _ (window 4 11 1661000 431 175000000 2500000 18484 225 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 355000000 _ (window 4 11 1661000 431 177500000 2500000 18619 223 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 360000000 _ (window 4 11 1661000 431 180000000 2500000 18753 221 21 0x49bc50503b4a02114243 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 365300000 _ (window 4 11 1815000 451 182650000 2650000 18877 236 21 0x49c43b949f49d64e51db 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 370600000 _ (window 4 11 1815000 451 185300000 2650000 19017 234 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 375900000 _ (window 4 11 1815000 451 187950000 2650000 19156 233 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 381200000 _ (window 4 11 1815000 451 190600000 2650000 19294 231 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 386500000 _ (window 4 11 1815000 451 193250000 2650000 19431 229 21 0x4bf423f55b4c4f0001c5 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 391800000 _ (window 4 11 1815000 451 195900000 2650000 19567 227 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 397100000 _ (window 4 11 1815000 451 198550000 2650000 19702 226 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 402400000 _ (window 4 11 1815000 451 201200000 2650000 19836 224 21 0x4dd43d837f4de747c11d 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 407700000 _ (window 4 11 1815000 451 203850000 2650000 19969 223 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 413000000 _ (window 4 11 1815000 451 206500000 2650000 20101 222 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 418300000 _ (window 4 11 1815000 451 209150000 2650000 20232 221 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 423600000 _ (window 4 11 1815000 451 211800000 2650000 20363 219 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 428900000 _ (window 4 11 1815000 451 214450000 2650000 20493 217 21 0x507433844750c4163123507c0d754f509d000409 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 434200000 _ (window 4 11 1815000 451 217100000 2650000 20622 216 21 0x50964452ab509e19e57b 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 439500000 _ (window 4 11 1815000 451 219750000 2650000 20750 215 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 444800000 _ (window 4 11 1815000 451 222400000 2650000 20877 214 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 450100000 _ (window 4 11 1815000 451 225050000 2650000 21004 212 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 455400000 _ (window 4 11 1815000 451 227700000 2650000 21129 212 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 460700000 _ (window 4 11 1815000 451 230350000 2650000 21254 210 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 466000000 _ (window 4 11 1815000 451 233000000 2650000 21379 209 21 0x53f651f08f544607e143 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 471300000 _ (window 4 11 1815000 451 235650000 2650000 21502 208 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 476600000 _ (window 4 11 1815000 451 238300000 2650000 21625 207 21 0x54d53a83a954da46f20b54763893eb548a25e453 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 481900000 _ (window 4 11 1815000 451 240950000 2650000 21747 206 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 487200000 _ (window 4 11 1815000 451 243600000 2650000 21869 204 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 492500000 _ (window 4 11 1815000 451 246250000 2650000 21990 203 21 0x562410064b564340a0dd 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 497800000 _ (window 4 11 1815000 451 248900000 2650000 22110 202 21 0x567e58705f56a23172ef 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 500000000 _ (window 4 11 1815000 451 250000000 1100000 22229 132 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 505300000 _ (window 4 11 1925000 464 252650000 2650000 22274 205 21 0x572f58c095578015f1bb 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 510600000 _ (window 4 11 1925000 464 255300000 2650000 22393 204 21 0x57de2f14b358122a21db 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 515900000 _ (window 4 11 1925000 464 257950000 2650000 22511 203 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 521200000 _ (window 4 11 1925000 464 260600000 2650000 22628 202 21 0x58964ed18758da07b2d3 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 526500000 _ (window 4 11 1925000 464 263250000 2650000 22745 201 21 0x593e56a0f3599802912f593c27a557594411b617 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 531800000 _ (window 4 11 1925000 464 265900000 2650000 22861 200 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 537100000 _ (window 4 11 1925000 464 268550000 2650000 22977 199 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 542400000 _ (window 4 11 1925000 464 271200000 2650000 23092 198 21 0x5a985b80435ad42c71cb5a4853721f5a733b0221 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 547700000 _ (window 4 11 1925000 464 273850000 2650000 23206 197 21 0x5afa5081575b143aa2375ade4fe1ef5b2227e0ef 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 553000000 _ (window 4 11 1925000 464 276500000 2650000 23320 196 21 0x5b444dc1e75b6731c29d 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 558300000 _ (window 4 11 1925000 464 279150000 2650000 23433 196 21 0x5bbc20d5b35be03b615f5bb730a4995bee119347 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 563600000 _ (window 4 11 1925000 464 281800000 2650000 23546 195 21 0x5c500286db5c581855b7 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 568900000 _ (window 4 11 1925000 464 284450000 2650000 23659 193 21 0x5c6c52c13b5c923f30a7 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 574200000 _ (window 4 11 1925000 464 287100000 2650000 23770 193 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 579500000 _ (window 4 11 1925000 464 289750000 2650000 23882 191 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 584800000 _ (window 4 11 1925000 464 292400000 2650000 23992 191 21 0x5e0249027b5e044aa2235dcd54c1295e1c0b71b7 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 590100000 _ (window 4 11 1925000 464 295050000 2650000 24102 190 21 0x5e2c2db55b5e2d3f23fd 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 595400000 _ (window 4 11 1925000 464 297700000 2650000 24212 189 21 0x5ea857d0b35ed240c033 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 600700000 _ (window 4 11 1925000 464 300350000 2650000 24321 189 21 0x5f424872735f643df0df5f0e0816fb5f1e4b116b5f083ec3b75f2f0ce4c5 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 606000000 _ (window 4 11 1925000 464 303000000 2650000 24430 188 21 0x5fc041f4475fd45670375fb54e21cd60050100ad5f8c1226975f8d4ba2715f704163c75f842b6477 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 611300000 _ (window 4 11 1925000 464 305650000 2650000 24538 187 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 616600000 _ (window 4 11 1925000 464 308300000 2650000 24646 186 21 0x608646b2af60d10d80ed6081558071608449621f60563e23df60803551cf604b5181b5607c2f81d7 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 621900000 _ (window 4 11 1925000 464 310950000 2650000 24753 185 21 0x60e047030f61081004b3 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 627200000 _ (window 4 11 1925000 464 313600000 2650000 24860 184 21 0x616b5d805d61c409510f61663254cf61b60bc0f361500106ff616840c1bb 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 632500000 _ (window 4 11 1925000 464 316250000 2650000 24966 184 21 0x61b219664761dd31c21d 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 637800000 _ (window 4 11 1925000 464 318900000 2650000 25072 183 21 0x6225344471622c43729f621a5370c7623d0364fd62153022b1622800340f 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 643100000 _ (window 4 11 1925000 464 321550000 2650000 25178 182 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 648400000 _ (window 4 11 1925000 464 324200000 2650000 25283 181 21 0x632626f54f633637e32362e253d0ef631414d363 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 653700000 _ (window 4 11 1925000 464 326850000 2650000 25387 181 21 0x637a52c13b63823cf353635450720b63901882df634d4ec2b163762613d7634f4d22656382382043 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 659000000 _ (window 4 11 1925000 464 329500000 2650000 25492 179 21 0x63eb49a29164311201a163e742c31963ee47820b 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 664300000 _ (window 4 11 1925000 464 332150000 2650000 25595 180 21 0x642850316764681ad13b641b1de5e1644825e29f641e4312fb643d3761d5 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 669600000 _ (window 4 11 1925000 464 334800000 2650000 25699 178 21 0x64bf35a4c164e135a2a1649154e26164a119663964982035b764a847d143646a3c35cb647a1d46ef64841de5db64b03530ef 5 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 674900000 _ (window 4 11 1925000 464 337450000 2650000 25802 177 21 0x65234722c9653a23346365042c04fb654025b07b65013f237d65441990cf64df51024565011824ed64da48128f650e15730b64c82615c364e446e0f3 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 680200000 _ (window 4 11 1925000 464 340100000 2650000 25904 177 21 0x659655d04365da0921a3655c5d503b65a42360cb65381a85f365571b443565382c34e765650b63f1 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 685500000 _ (window 4 11 1925000 464 342750000 2650000 26006 177 21 0x65b851e28365ca4c71db65bf33848165ec30b157 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 690800000 _ (window 4 11 1925000 464 345400000 2650000 26108 176 21 0x665c3c13ab66921202cf663224755f667809c10f 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 696100000 _ (window 4 11 1925000 464 348050000 2650000 26209 175 21 0x66b70b469166ba23d54f66ae16e61b66d635511b66822595bf669831a3bb667845639b668a1985b766595cc0e166a206433f666a18060f666f18a5c9 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 700000000 _ (window 4 11 1925000 464 350000000 1950000 26310 148 20 0x66fa4ac227671d180411 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 705300000 _ (window 4 11 2024000 476 352650000 2650000 26380 178 21 0x67361c260767474b40c567244063bf6759044419672057e07b673f2a4379 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 710600000 _ (window 4 11 2024000 476 355300000 2650000 26481 177 21 0x67973305d567ec2390d7 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 715900000 _ (window 4 11 2024000 476 357950000 2650000 26581 176 21 0x684800154768680012a768094c22c5682c3c91cf67c75bc27167ca5e41df67e052415b67e44572bb67d754c1516824113047 5 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 721200000 _ (window 4 11 2024000 476 360600000 2650000 26680 176 21 0x688c50d1976898094633685f378449686c23d4eb 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 726500000 _ (window 4 11 2024000 476 363250000 2650000 26779 175 21 0x68f83a041f692703a4456914000597693028b0e368e455517f691d33401d69001501a7690b004025 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 731800000 _ (window 4 11 2024000 476 365900000 2650000 26878 174 21 0x695b4882fd69a2117197695e4a4283699614b2c3694a56c0cb696640417769461c0603699004f0af69381f062b694d1165bd692e4253d3695a312247690f24e5f16946080413691038c44f694b25e115 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 737100000 _ (window 4 11 2024000 476 368550000 2650000 26976 174 21 0x69ac4f729f69e522c2a169895c809969d21fd0d7696b54023d696d34e51d 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 742400000 _ (window 4 11 2024000 476 371200000 2650000 27074 174 21 0x6a0939246d6a320bd4ab69f04e522f6a0d22043d69e835847b6a042f332b69cb45c31d69cd49828d69c436048369f81bc2c7 5 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 747700000 _ (window 4 11 2024000 476 373850000 2650000 27172 173 21 0x6a782f107f6a8a0051cb6a4359600d6a552184cd6a3c3195036a861390c76a373be4096a5b260361 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 753000000 _ (window 4 11 2024000 476 376500000 2650000 27269 172 21 0x6ada5740ab6aee36033f6aca0657276ae13bc2c96a8e00071f6acc24a07b 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 758300000 _ (window 4 11 2024000 476 379150000 2650000 27366 172 21 0x6b3158604d6b7709e1656b2d5421656b3653a07f6b295401a56b6925e0b56b0219367f6b491f805d6af85ba0c76b312ec1516aea2ac53f6b2222c193 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 763600000 _ (window 4 11 2024000 476 381800000 2650000 27463 171 21 0x6b5f5a60dd6ba919a0dd6b5601e71f6b7125641d6b545710936b9619f0cb6b464fb2976b5042735b6b4707c6d96b742ea1976b4651f1876b8c0e0137 6 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 768900000 _ (window 4 11 2024000 476 384450000 2650000 27559 171 21 0x6bd217563b6bff10e3c56bb85211bb6c020a9107 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 774200000 _ (window 4 11 2024000 476 387100000 2650000 27655 170 21 0x6c565331f36ca309a1516c5642739f6c7c03351b6c4834e4b76c4a2b15476c4226c5776c683ba08f6c292de6296c5a3bc1fb6c2a2b86076c701a52836c332e05316c523b01ef6c305a10276c3200e70b6c1557216d6c4c34c05f6c1852814f6c540492df 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 779500000 _ (window 4 11 2024000 476 389750000 2650000 27751 169 21 0x6cc45940536cc854c0bf6cbd4a02d16ceb39c0296cb45750876cc23ef2b76caa58b14b6ccd46a0696cab52815d6cd017c40f6c985a002b6cbc2403876c992e24f96cd70a62596c963ca3f76ca43973536c825940136caf24c2896c612be5896c981c22eb 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 784800000 _ (window 4 11 2024000 476 392400000 2650000 27846 169 21 0x6d1531050d6d242b049b6d0251f17b6d301073bf6cf64cf26b6d2d0043d16ce61e960f6d2c1320fb 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 790100000 _ (window 4 11 2024000 476 395050000 2650000 27941 168 21 0x6d8242a36f6dac13b3fb6d7106c7756daa23d29b6d601a561f6d9807832b6d3959a1016d55178531 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 795400000 _ (window 4 11 2024000 476 397700000 2650000 28036 167 21 0x6dc62985f36dc94de2c96dca1466a36dd65360676dce0776db6e032541796dc41d56576dfe22f1ff6da54f23556de52e41956d870807556dba15e3df6d8823a5ab6da03422ff 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 800700000 _ (window 4 11 2024000 476 400350000 2650000 28130 167 21 0x6e3a5770836e4137e3e16e2c56a0ef6e5e2572236e2647d3176e403e22176e133ca3dd6e1b2c44a5 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 806000000 _ (window 4 11 2024000 476 403000000 2650000 28225 166 21 0x6e904d223f6eb006a52b6e860ee6936ec503025d6e6c47f3276eb21780e36e416320856e644b80f36e493ee3bd6e7c2491df 5 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 811300000 _ (window 4 11 2024000 476 405650000 2650000 28318 166 21 0x6ede2265eb6ee14003a56f130001a56f150041256ec442a37b6efe1592676eb30507256efb16401d 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 816600000 _ (window 4 11 2024000 476 408300000 2650000 28412 165 21 0x6f5253b1bf6f940c12676f4c2075e76f6b2104016f4201472b6f5037f38f6f3c3424976f771a01a16f290c27096f6e1541876f2750425d6f3631e44f6f1e3dc3d76f3416751f6f144e326b6f224472776f0e2a45436f194e00e96f050bc6f96f0639c4676f000c37276f154ce1096f2e0034876f420d320f6ef222f67f6f1333e385 13 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 821900000 _ (window 4 11 2024000 476 410950000 2650000 28505 164 21 0x6f9c4c925b6fa23873fb6f823435c76fa246d21b6f884873236fc90e02656f8857e07f6fb920c2696f782d05836fbc0972836f800386f76fa23a213b6f7651917b6fb21f20cf6f700047276fa818c25b 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 827200000 _ (window 4 11 2024000 476 413600000 2650000 28598 164 21 0x70113ac411705807200370094c82697034202327700150a1bd701946a0a56fea5811db70220af4376fd944a32570121cb1a76fcb1c26216fea0105676fae3bb5336fd505a5f96fbc44839b6fe816340b 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 832500000 _ (window 4 11 2024000 476 416250000 2650000 28690 164 21 0x70681bb61b70a01ac203705f40e3c9708c17a3ab70524fb21b70604ab17f704e5241bf707d292221704d592059708c1121e3703c47e393706e3b9037703846132b70602ce267702653f1f3706e008253702548e301705510a3d1701c59e0b3706008223f701013174770482542f7701e3de3cf70482f91a7701e257583703e3b912f70193be3f970570d6209 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 837800000 _ (window 4 11 2024000 476 418900000 2650000 28782 163 21 0x70c62bf52770ee1ea34b70bb53c12d70ee2ae0e370b835749b70e920228570aa54c19b70d63a00a370a83714b770aa55d13b70ac59900770ea18e11f709e5c108b70ba0f1583709e52116b70ca31f0f7709051818b70c61d61f7707c58d01770b52360b5 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 843100000 _ (window 4 11 2024000 476 421550000 2650000 28874 163 21 0x71183424bb711e54f08371185730b771252924a970f331a52d714007b06370d80b882370f657e07f70de4b125b711824004770d92225d171033a800970d44b82ab70ec4251af 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 848400000 _ (window 4 11 2024000 476 424200000 2650000 28966 162 21 0x717a2d153f71962773db714b57c0a1716810f4f771373624ad71400c966f713015266b7170027247 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 853700000 _ (window 4 11 2024000 476 426850000 2650000 29057 162 21 0x71d63034df71d851c14771d357c055721309a1a571c03f53ef71e811c45371ac54e2bf71ec16336f71c028a55371d748801971a45a11bf71ec1c01bf71b33ce3d571ce1df44771914a02b571d018f13371845b507f71a011b54b717e06775b71be10f2b3717b4fa2b971ca0f005b 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 859000000 _ (window 4 11 2024000 476 429500000 2650000 29148 161 21 0x721014b683723004054772042fc597723809945f721152e139724f16e0f171f84ae2ff72341de1fb71f05e10eb72064a01e371f136651572193fc10571ef5b809972301c616b71e609571371fc4d902f71eb3164d172221dc1bf 9 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 864300000 _ (window 4 11 2024000 476 432150000 2650000 29239 160 21 0x728d37449572c62ae033728e1e15ef72b80ce403728230d53f72b818a303727e532193728a09e64f727e404383729046a127727c23e5a372ac0813b372524982f772841c62eb7257504025729000003f 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 869600000 _ (window 4 11 2024000 476 434800000 2650000 29330 159 21 0x72e328a565731a0992fb72e14f020572ff1224cd72ca3384fb72e74540d172a259e1cf72d00cc4f7729125e5d572c42881df72901236bf72c80dd333729347c2cd72ba07e47772844c334f728f22c5d9 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 874900000 _ (window 4 11 2024000 476 437450000 2650000 29420 159 21 0x733b46e2f1736e0ad35773275720f173541393bb732a3004db735b1922a9731b5c8125736b0d00e5731408b6f7733b37613972fd27661173480761df72fe14f6a7732e1223bf72ed22a68173301bb23f 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 880200000 _ (window 4 11 2024000 476 440100000 2650000 29510 159 21 0x739035351373d41db0f3737e46e30773b501435d736b47434d739635116b73545be117735e1076ab733859b1f3738e096053 5 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 885500000 _ (window 4 11 2024000 476 442750000 2650000 29599 159 21 0x73f12ec4fd741203a50773ed57e079740828a3a373e843839b741a1aa2ff73da5a3043740e29512773be07475b73f425124b73c64a028373fe0442eb73c44882b373e72902dd73ac5e601773e62b10d773a75e005d73f00b719373a606d73b73df29410d 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 890800000 _ (window 4 11 2024000 476 445400000 2650000 29689 158 21 0x741a01582b74672ac005740a0f3837741a46a43374291c0621745e29c0a3740f50a261744c1212ab740264504b74343f70c374003e7417744419106374004832cf743f1bc01173f21356cf743404b297 8 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 896100000 _ (window 4 11 2024000 476 448050000 2650000 29778 157 21 0x74aa00570774d039b057749d4343bd74cb33813d748b26a639749202375b749216269774d60431ef749258305b74ac3f615f747549a38974ab1163d9746201881374ae0bf2d3746217671774a52ca055746631256f748b3e8175746e3f33c3747043b32f746a5a507b748624e41b7454097747746412a61f745955e0cd74642a449b 13 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 901400000 _ (window 4 11 2024000 476 450700000 2650000 29867 157 21 0x74fd45430975361a715b74f84dc22b753c0d002374f62f3503750649b11b74ec4073d3752720412d74e058a14374e337a4a974de48435374f347e19174e24932b3750634d19f74e031e4eb74e945029974d7294565751609b1d774c841047f75062e50d374b812173f74ba382513 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 906700000 _ (window 4 11 2024000 476 453350000 2650000 29955 157 21 0x75553604c5759b0f60b575563e43b775643ce2c775364782c3754329c4717528382483755f1b4231752a1f85eb756b15e001752646a30375414200ed75263644737566170017750b0887d175481313cb74fe11677f755118003d74fd43849d7516326477 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 912000000 _ (window 4 11 2024000 476 456000000 2650000 30044 156 21 0x759e27456775d41991d375944d92af75b720440d758e58015b75b21c544f758c5e5067759e53104b759058107375c22ec01775850fe72975983ed32b75a400358f75af350159757c40a3db75a72ee1e975713644a975972ec261756c09671f759028335f755b4b8289758a144357 11 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 917300000 _ (window 4 11 2024000 476 458650000 2650000 30132 155 21 0x760024a5bf762f34202175c93285f575d45641eb75ce2f950b75d533045d75be31a54775c901e6e575c24932a775fa1cd15b75b25132ab75bf10c68175b81f35e375db0d247d 7 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 922600000 _ (window 4 11 2024000 476 461300000 2650000 30220 155 21 0x765a50525b769227b13f764b2bc5fd768431b0fb764813468f764e4af217764a0796d7768818f00f76440e16c3765a31c367763c4962bf763e594003763458a0c7763657d0af762705c745766228e07b76264d72c7764206a5bf762235a497764037f20376174f427d763845104f761c22e5bb76442ce1fb75ff27e665762215a56376084ba2b3761a00464f 14 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 927900000 _ (window 4 11 2024000 476 463950000 2650000 30307 155 21 0x76b635149f76cc12254b76aa5471ab76de21f23376a347a31576ca2d9253769c54f16f76d61ef16b76995b408d76de13b0b7769e42e35376ae4321eb76904b933f76d216e1ff768447f42b76bc36912f76744f21df768633935f7660159743768e34c267 10 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 933200000 _ (window 4 11 2024000 476 466600000 2650000 30394 155 21 0x770a18c68f7717530081770e379453773b1de2a5770c13c67b771a48d17377083cd3fb773e0e42c377063144ff772740409177052685ad77323320cb76f65af08377163e915776e530855176f056f01f76df44837d76f945c0dd76d4619067771c23901776e429f53f771229f14b76de0326f7770f05637d76d030a55376ec28541b76cf45e36976e03fa2bb76ca51a23776d209a6c376c05021b776e51d237976bc5a503b76fb1b206176b024764376b45411ef 18 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 938500000 _ (window 4 11 2024000 476 469250000 2650000 30481 154 21 0x77605441cb77a90220b577524643f7778e2601cf77555b80a57792109283775c3034db778634706f77584d924f77720d354777545a5037776a27f427774a53f1d3775b2644e1774352e1cd77680544f37747182639776b3a8081774317c64177800671ef77351fa5ed777609e11777071847a5772f4721dd 12 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 943800000 _ (window 4 11 2024000 476 471900000 2650000 30568 154 21 0x77b83b644f77c905863977b235c4bf77f410a12377ac32851b77ee12f167779061422377d51f435577a84043e777ee022107779506080d77aa47930377a341040977b004e6a777a849b2c777ca2b52e777a035d4ef77c63d90eb77a051816f77b14900c5779215f6bb77a04362c377923614cf77d90c6061778c52324f77a42d341f77884073ff77ce02917f778612a6a377944f709377702cf593777c0c867f777234d4d3779e19337f77702255cf777455b07b 18 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 949100000 _ (window 4 11 2024000 476 474550000 2650000 30655 153 21 0x780650b2bb782d3a61d1780a2335ef782c19144f780a443323781323e511780812b68778461440f3780333a4c178410c81b977fc12169f783916614577f612a66b781e37102b77f259202b783500805577d703680977e505075177ec5640ab782c104027780800053f78111ea32d77dc3eb48b77f251f03f77e42e552f77e84542ff77e401a70f781f0da1f177e232a4db78201a509777da2cb58777df0a06e577d81f5657782302c02d77d754c1ed781724c02d77de31e4c777ec4b40f377dd0306fd780d23a1bd77cc2365bf780a0ad1b777c05ae05b77de373253 22 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 954400000 _ (window 4 11 2024000 476 477200000 2650000 30741 153 21 0x78601a869f78864020b778664fb203789f1a4191786353a1b578943000c7785f47435578740cc5d7786405f6eb788709c495785c4ce22b78941f20c3784f1ca67578584882a3784241b3a378850a60d178294d63957832413427783900070d78461ad553782c4153eb785e02c413781e3bf50f783516c5fd782355e111782a3f3353781432b51b78250f460578144e820b78343f806b 15 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 959700000 _ (window 4 11 2024000 476 479850000 2650000 30827 153 21 0x78b45630af78cc19d4a378b44c523378f505a07978ad38e47978f304601978a302c75178d136e06178a41ae62b78ad4a21c978a045036b78a851811b78965631b778d215227778922e854378ce0b727378a612053f78b000152b787c20b6e778b82b620f787a21067778991b84f1787e0a36f778993b021d78794e02b978ab2ee149786d562291788744c281787c3d540f78b029d0cf787032852378a42cf113786e3d93d778780c162b 17 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 965000000 _ (window 4 11 2024000 476 482500000 2650000 30913 152 21 0x790f4722f1791256805f790654512f791a1e04c778fb578169792f2ba15978f81266d7793a1870cb78fe32e4b779020e766f78f64c027f790642f22378f1452369791808749f78e80ec713792e0da14f78ee1a9643792e0c715778e63784bb79090c04f178e95800bd79191f027578e442a363791a2400a778e444d32778eb03a69d78da3b6433790627223b78d4404383790524015d78c244145378e249110b78cc297553790224208778c946830978de3f31fb78c50586fd78f224722f 19 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 970300000 _ (window 4 11 2024000 476 485150000 2650000 30999 151 21 0x795c37548b799b1ae009794405d6e379542224b7794245732b797c15e1937942454307796523432179424043837947464279793c3514cb797321c171792c43845779542f832b79370f66d579672c016579395560f97963340099793412f6b3793a11e66b792949234179374a61e9790c01d8b7794c01d54779254ba2f1795b20e219791250937f79680f6043791a53327379393802e1791f49632579492b427d79205b5033794d25e259792157808d793c43407b791034e55779542110c379145311e77952062293791622e5d7792443424f 21 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 975600000 _ (window 4 11 2024000 476 487800000 2650000 31084 151 21 0x79bd55e12179be44035779b83d33eb79cb3e623d79b02a655f79b32a653179a432a51779de26809779a455017f79dc01734b799820866379c904e465799d40238579cd2161bd797f5e624979cf226131798f4003957996315453798a4e622379c2127227797c4b42a3798d4cc09579785870ab799445c02b799730c27179a200544779774ca22d799a1c639b79704a626f797549a211796c54c103798518c4a5 16 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 980900000 _ (window 4 11 2024000 476 490450000 2650000 31169 151 21 0x7a0c45036b7a152d44c57a0d1d46257a3b2ae1857a090a470d7a391523557a1007367f7a4a0040cf79e26b90937a1e19e47779f44af37379fc5241eb79fe3014e77a1b03053979ee5462937a1345e0c579ec0767a77a0227950779f64fb20b79fa0356e779eb2e04f97a1e23f0eb79e037948b79ef37638179db4d62397a003ad05b79d626c5bf79f42db33779cb54623179f70f847979d441f37f79fe16737379d23b041b79e03fe28b79d85370377a0400134b79c85940f379f43580f779ca2b656779eb2203bd79b931454d79ba3fa423 21 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 986200000 _ (window 4 11 2024000 476 493100000 2650000 31254 150 21 0x7a6550a1b17a7e2883ab7a621166a77a8218944b7a8c2f91237a8d0004297a590966e17a7242f0f37a560e76af7a7b1f83557a4e57a13f7a643c02bb7a3b2a664d7a8e01f0df7a444113ff7a7134e0fd7a474742e97a623d516f7a2f0007bd7a6824021f7a3c3b53ff7a6238e0337a3b41a3797a780d21577a3434c4937a5e2092b37a2541445d7a481f347b7a2a2ee56f7a4724443d7a2f45633d7a4910e5157a2a2545db7a464680637a2e2b15337a5b2721a57a2810c6cf7a560b93f37a252b05857a4301c5857a242e84f77a56289083 21 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 991500000 _ (window 4 11 2024000 476 495750000 2650000 31339 150 21 0x7ab93f24157af126a0cd7abc5590df7ac41c15977abc4822b77abd3e23a97aba59e00f7af00103037ab33e63d17adc1b33377ab43c53eb7ae72201397aaf0c26e17acf27a3617aaa48130b7ae01002bb7aa22866037ad62991f37a9e45632b7ac02f125f7a9036f54b7ada1b30177a9f0006a57aac40c1a77a8704c72d7a893b642d7a855d80117a904fe1437a8721a5d17aba2800a37a7e5591237a885230737a674ac3097a9f1a0251 17 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 996800000 _ (window 4 11 2024000 476 498400000 2650000 31423 150 21 0x7b0c34e4b77b183ff2df7b0541a4017b4907c1a97b0030357f7b0a5081b77b102085637b1400466b7af16041897b3d1da1517b0652d1837b094b823d7b0628456b7b273e20497aff3424b17b2e0543bb7afc3a745f7b3705a2a17b1a1d13337b1b0044657af03a14437b290fe2217ae512c7257b004ab0f37aee3de3f37b0e2993237ae62ac55b7b241091237ae429058f7ae717664d7ad72665e97ade43134f7ad70227097b0222426b7acc0016f37afe1841fb7ac43b24437b001a50fb7abe4953137ac41d45f7 20 (by decide) (by decide) (by decide +kernel)) ?_
  exact window 4 11 2024000 476 500000000 1600000 31507 116 20 0x7b3e12f6a77b604040437b3e27657b7b464e31377b363c845f7b732380317b5b0005157b7c08500f7b3546632d7b6a22e1437b363e93cb7b5d3460fd7b2e5131d37b302425a77b310006ed7b4918c47d7b2f13c6617b4b3662017b1e30d5977b2526a5d17b295401517b4a0c34b37b204133d77b363203877b234263617b5f02c1e97b144514277b1f5ba01d7b1936646d7b3c3890df 15 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000000 in
theorem layer1 :
    let A := fun s : ℕ => ∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+2 ∧ x^2+y^2+z^2=s
    ∀ n : ℕ, 398 < n → n ≤ 250000000 →
      (if 2=1 then n%8 ≠ 0 ∧ n%4 ≠ 1 else if 2=2 then n%4=2 else n%4=1) →
      ∃ w v : ℕ, w < v ∧ (∃ s, A s ∧ s+w^2=n) ∧ (∃ s, A s ∧ s+v^2=n) := by
  refine joinRange _ _ 360392 _ (window 2 10 299000 184 180196 179997 0 601 17 0xd00300e0015002006 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 720392 _ (window 2 10 299000 184 360196 180000 0 849 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1080392 _ (window 2 10 299000 184 540196 180000 349 691 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1440392 _ (window 2 10 299000 184 720196 180000 694 507 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 1800392 _ (window 2 10 299000 184 900196 180000 917 425 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 2160392 _ (window 2 10 299000 184 1080196 180000 1096 374 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 3360392 _ (window 2 10 299000 184 1680196 600000 1249 585 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 4000000 _ (window 2 10 299000 184 2000000 319804 1662 339 18 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 5200000 _ (window 2 10 517000 241 2600000 600000 1722 559 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 6400000 _ (window 2 10 517000 241 3200000 600000 2041 489 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 8400000 _ (window 2 10 517000 241 4200000 1000000 2316 583 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 10400000 _ (window 2 10 517000 241 5200000 1000000 2714 511 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 12400000 _ (window 2 10 517000 241 6200000 1000000 3060 462 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 14400000 _ (window 2 10 517000 241 7200000 1000000 3371 424 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 16400000 _ (window 2 10 517000 241 8200000 1000000 3655 395 19 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 19100000 _ (window 2 10 517000 241 9550000 1350000 3919 452 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 21800000 _ (window 2 10 517000 241 10900000 1350000 4250 420 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 24500000 _ (window 2 10 517000 241 12250000 1350000 4556 394 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 25000000 _ (window 2 10 517000 241 12500000 250000 4844 157 17 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 28500000 _ (window 2 10 776000 295 14250000 1750000 4842 497 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 32000000 _ (window 2 10 776000 295 16000000 1750000 5191 466 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 35500000 _ (window 2 10 776000 295 17750000 1750000 5517 442 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 39000000 _ (window 2 10 776000 295 19500000 1750000 5826 419 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 42500000 _ (window 2 10 776000 295 21250000 1750000 6119 401 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 46000000 _ (window 2 10 776000 295 23000000 1750000 6399 384 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 49500000 _ (window 2 10 776000 295 24750000 1750000 6666 370 20 0x1ae715c38a1b0d28c0e2 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 53000000 _ (window 2 10 776000 295 26500000 1750000 6924 357 20 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 57700000 _ (window 2 10 776000 295 28850000 2350000 7172 425 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 62400000 _ (window 2 10 776000 295 31200000 2350000 7493 407 21 0x1e271c53321e630812a2 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 67100000 _ (window 2 10 776000 295 33550000 2350000 7800 392 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 71800000 _ (window 2 10 776000 295 35900000 2350000 8096 378 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 76500000 _ (window 2 10 776000 295 38250000 2350000 8381 366 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 81200000 _ (window 2 10 776000 295 40600000 2350000 8657 355 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 85900000 _ (window 2 10 776000 295 42950000 2350000 8924 345 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 90600000 _ (window 2 10 776000 295 45300000 2350000 9184 335 21 0x244937205a248c199070 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 95300000 _ (window 2 10 776000 295 47650000 2350000 9436 327 21 0x25b125a27225f417f008 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 100000000 _ (window 2 10 776000 295 50000000 2350000 9682 319 21 0x26871c736626b80f927c26481b3330265f2e900a 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 105500000 _ (window 2 11 1093000 350 52750000 2750000 9890 382 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 111000000 _ (window 2 11 1093000 350 55500000 2750000 10164 372 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 116500000 _ (window 2 11 1093000 350 58250000 2750000 10431 363 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 122000000 _ (window 2 11 1093000 350 61000000 2750000 10691 355 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 127500000 _ (window 2 11 1093000 350 63750000 2750000 10945 347 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 133000000 _ (window 2 11 1093000 350 66500000 2750000 11194 339 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 138500000 _ (window 2 11 1093000 350 69250000 2750000 11437 332 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 144000000 _ (window 2 11 1093000 350 72000000 2750000 11675 326 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 149500000 _ (window 2 11 1093000 350 74750000 2750000 11908 320 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 155000000 _ (window 2 11 1093000 350 77500000 2750000 12137 313 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 161500000 _ (window 2 11 1093000 350 80750000 3250000 12361 348 21 0x30aa27135c30db12f2c2 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 168000000 _ (window 2 11 1093000 350 84000000 3250000 12621 341 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 174500000 _ (window 2 11 1093000 350 87250000 3250000 12876 334 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 181000000 _ (window 2 11 1093000 350 90500000 3250000 13126 328 21 0 0 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 187500000 _ (window 2 11 1093000 350 93750000 3250000 13372 322 21 0x34b505751634bb2ca2aa343f17647a3480195154 2 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 194000000 _ (window 2 11 1093000 350 97000000 3250000 13613 316 21 0x36133e50b6365f0af07a 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 200500000 _ (window 2 11 1093000 350 100250000 3250000 13849 311 21 0x365a42b010368319029e 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 207000000 _ (window 2 11 1093000 350 103500000 3250000 14082 306 21 0x379726135e37b611335c3773307326378f34615a377328733a37a20a72f0370f294376372d20d2d6 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 213500000 _ (window 2 11 1093000 350 106750000 3250000 14311 301 21 0x37f238b274381d2e414a 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 220000000 _ (window 2 11 1093000 350 110000000 3250000 14536 297 21 0x399c3252c039c82b70e0392b2da33e392c2353f838df3bd122391f06d1d238db02652e38e93a1072 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 226500000 _ (window 2 11 1093000 350 113250000 3250000 14758 292 21 0x39b042901839c5381042 1 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 233000000 _ (window 2 11 1093000 350 116500000 3250000 14977 288 21 0x3b353811de3b7f09806a3b1538f2163b4716327e3ac939c17e3b0607f1f03ac335e2063af8081298 4 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 239500000 _ (window 2 11 1093000 350 119750000 3250000 15192 284 21 0x3c0e1d146c3c3b2641863b9d4210063bcd2140f63b9d2601c23ba900434e 3 (by decide) (by decide) (by decide +kernel)) ?_
  refine joinRange _ _ 246000000 _ (window 2 11 1093000 350 123000000 3250000 15404 281 21 0x3d012b424e3d2e0032303cd52283a23d1316901e3caa1cf4203cbe2652903c9c4171003ca91cf3e63c782b93583cbf1420963c781fd3d03c951653123c6543205e3ca719305e3c653f60ea3c8516332e 8 (by decide) (by decide) (by decide +kernel)) ?_
  exact window 2 11 1093000 350 125000000 2000000 15614 198 20 0x3d610215423d8c2531103d4028b33c3d6d1ff14e 2 (by decide) (by decide) (by decide +kernel)

/-- In the entire interval above the two small obstructions, one can
    prescribe the power by the residue of n alone. Even with this choice
    y≤z and two distinct last coordinates can be imposed simultaneously. -/
theorem fixedLast (n : ℕ) (hn : 1592 < n) (hb : n ≤ 1000000000) (hd : ¬16 ∣ n) :
    let t := if n%8 ≠ 0 ∧ n%4 ≠ 1 then 1 else 4
    ∃ w v : ℕ, w < v ∧
      (∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+t ∧ x^2+y^2+z^2+w^2=n) ∧
      (∃ x y z : ℕ, y ≤ z ∧ x+2*y=2*z+t ∧ x^2+y^2+z^2+v^2=n) := by
  dsimp only
  by_cases h : n%8 ≠ 0 ∧ n%4 ≠ 1
  · rw [if_pos h]
    obtain ⟨w,v,hv,⟨s,⟨x,y,z,hy,ht,hs⟩,hw⟩,⟨s',⟨x',y',z',hy',ht',hs'⟩,hw'⟩⟩ :=
      layer0 n hn hb (by rw [if_pos rfl]; exact h)
    exact ⟨w,v,hv,⟨x,y,z,hy,ht,by rw [hs,hw]⟩,
      ⟨x',y',z',hy',ht',by rw [hs',hw']⟩⟩
  rw [if_neg h]
  by_cases hc : n%4=1
  · obtain ⟨w,v,hv,⟨s,⟨x,y,z,hy,ht,hs⟩,hw⟩,⟨s',⟨x',y',z',hy',ht',hs'⟩,hw'⟩⟩ :=
      layer2 n hn hb (by simpa using hc)
    exact ⟨w,v,hv,⟨x,y,z,hy,ht,by rw [hs,hw]⟩,
      ⟨x',y',z',hy',ht',by rw [hs',hw']⟩⟩
  have hq : 4*(n/4)=n := by omega
  obtain ⟨w,v,hv,⟨s,⟨x,y,z,hy,ht,hs⟩,hw⟩,⟨s',⟨x',y',z',hy',ht',hs'⟩,hw'⟩⟩ :=
    layer1 (n/4) (by omega) (by omega) (by norm_num; omega)
  refine ⟨2*w,2*v,by omega,⟨2*x,2*y,2*z,by omega,by omega,?_⟩,
    ⟨2*x',2*y',2*z',by omega,by omega,?_⟩⟩
  · linarith only [hs,hw,hq]
  · linarith only [hs',hw',hq]

theorem distinctLast (n : ℕ) (hn : 1592 < n) (hb : n ≤ 1000000000) (hd : ¬16 ∣ n) :
    ∃ w v : ℕ, w < v ∧
      (∃ x y z : ℕ, y ≤ z ∧ (x+2*y=2*z+1 ∨ x+2*y=2*z+4) ∧ x^2+y^2+z^2+w^2=n) ∧
      (∃ x y z : ℕ, y ≤ z ∧ (x+2*y=2*z+1 ∨ x+2*y=2*z+4) ∧ x^2+y^2+z^2+v^2=n) := by
  obtain ⟨w,v,hv,⟨x,y,z,hy,ht,hs⟩,⟨a,b,c,hb',ht',hs'⟩⟩ := fixedLast n hn hb hd
  refine ⟨w,v,hv,⟨x,y,z,hy,?_,hs⟩,⟨a,b,c,hb',?_,hs'⟩⟩
  · split at ht <;> omega
  · split at ht' <;> omega

private theorem upperTwo (n x y z w : ℕ)
    (h : x+2*y=2*z+1 ∨ x+2*y=2*z+4) (hn : x^2+y^2+z^2+w^2=n) :
    P n x y z w ∧ (x:ℤ)+2*y-2*z ≤ 16 := by
  refine ⟨⟨?_,hn⟩,by omega⟩
  rcases h with h|h
  · exact ⟨0,by rw [pow_zero]; omega⟩
  · exact ⟨1,by rw [pow_one]; omega⟩

private theorem highPair (n : ℕ) (hn : 1592 < n) (hb : n ≤ 1000000000) (hd : ¬16 ∣ n) :
    let T := fun p : ℕ × ℕ × ℕ × ℕ =>
      P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (p.1:ℤ)+2*p.2.1-2*p.2.2.1 ≤ 16
    ∃ p q, T p ∧ T q ∧ p ≠ q := by
  intro T
  obtain ⟨w,v,hv,⟨x,y,z,_,ht,hs⟩,⟨a,b,c,_,ht',hs'⟩⟩ := distinctLast n hn hb hd
  refine ⟨(x,y,z,w),(a,b,c,v),upperTwo n x y z w ht hs,upperTwo n a b c v ht' hs',?_⟩
  intro eq
  simp only [Prod.mk.injEq] at eq
  omega

private theorem everyCheck (f : ℕ → Bool) (d : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun n c => c && f n) d = true) :
    ∀ n < d, f n = true := by
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    let b := Nat.rec (motive := fun _ => Bool) true (fun n c => c && f n) d
    change (b && f d) = true at h
    rw [Bool.and_eq_true] at h
    intro n hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl|rfl
    · exact ih h.1 n hl
    · exact h.2

private theorem smallCheck (bound tape : ℕ)
    (data :
      let read := fun a : ℕ => (a%64, a/64%64, a/4096%64, a/262144%64)
      let ok := fun (n : ℕ) (p : ℕ × ℕ × ℕ × ℕ) =>
        let x := p.1
        let y := p.2.1
        let z := p.2.2.1
        let w := p.2.2.2
        decide (x*x+y*y+z*z+w*w=n ∧
          (x+2*y=2*z+1 ∨ x+2*y=2*z+4 ∨ x+2*y=2*z+16))
      let check := fun n : ℕ =>
        let v := tape >>> (48*n)
        let a := read v
        let b := read (v >>> 24)
        if n%16=0 then true else
          (ok n a && ok n b && decide (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ a ≠ b))
      Nat.rec (motive := fun _ => Bool) true (fun n c => c && check n) bound = true) :
    ∀ n : ℕ, n < bound → ¬16 ∣ n →
      let T := fun p : ℕ × ℕ × ℕ × ℕ =>
        P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (p.1:ℤ)+2*p.2.1-2*p.2.2.1 ≤ 16
      ∃ p q, T p ∧ T q ∧ (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ p ≠ q) := by
  intro n hn hd T
  let read := fun a : ℕ => (a%64, a/64%64, a/4096%64, a/262144%64)
  let ok := fun (n : ℕ) (p : ℕ × ℕ × ℕ × ℕ) =>
    let x := p.1
    let y := p.2.1
    let z := p.2.2.1
    let w := p.2.2.2
    decide (x*x+y*y+z*z+w*w=n ∧
      (x+2*y=2*z+1 ∨ x+2*y=2*z+4 ∨ x+2*y=2*z+16))
  let check := fun n : ℕ =>
    let v := tape >>> (48*n)
    let a := read v
    let b := read (v >>> 24)
    if n%16=0 then true else
      (ok n a && ok n b && decide (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ a ≠ b))
  have h := everyCheck check bound data n hn
  let v := tape >>> (48*n)
  let a := read v
  let b := read (v >>> 24)
  change (if n%16=0 then true else (ok n a && ok n b &&
    decide (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ a ≠ b))) = true at h
  rw [if_neg (by omega : ¬ n%16=0),Bool.and_eq_true,Bool.and_eq_true] at h
  have good (t : ℕ × ℕ × ℕ × ℕ) (ht : ok n t = true) : T t := by
    rcases t with ⟨x,y,z,w⟩
    change decide (x*x+y*y+z*z+w*w=n ∧
      (x+2*y=2*z+1 ∨ x+2*y=2*z+4 ∨ x+2*y=2*z+16)) = true at ht
    rw [decide_eq_true_eq] at ht
    change P n x y z w ∧ (x:ℤ)+2*y-2*z ≤ 16
    refine ⟨⟨?_,by simpa only [pow_two] using ht.1⟩,by omega⟩
    rcases ht.2 with h1|h4|h16
    · exact ⟨0,by rw [pow_zero]; omega⟩
    · exact ⟨1,by rw [pow_one]; omega⟩
    · exact ⟨2,by norm_num; omega⟩
  exact ⟨a,b,good _ h.1.1,good _ h.1.2,of_decide_eq_true h.2⟩

set_option maxRecDepth 15000 in
private theorem firstCases (n : ℕ) (hn : n ≤ 1592) (hd : ¬16 ∣ n) :
    let T := fun p : ℕ × ℕ × ℕ × ℕ =>
      P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (p.1:ℤ)+2*p.2.1-2*p.2.2.1 ≤ 16
    ∃ p q, T p ∧ T q ∧ (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ p ≠ q) :=
  smallCheck 1593 0x38a02488c1909c61430530a30130a398500b8090169c20086cf0d994704d80b0559c404790804f50f01f90c20959009d0000000000009870c964f09b39415f98814751211d90a10d7cd0d59c50c570d0599c30072110238c801115002438f02290a18c78a01815206339106168d01b94600d98820169011984d1519c51411151619c51033d002190700f98818521412100000000000094a1c755319b1120635ce01d98608980a0150d51616511599480cb1d10236d431159215b6121993120a198610860e09c8ca0cf0d20632161df98710768e0da3100629491499c30459090cd9c40c36ce09909206378e11570c01900000000000084a05398504978b0179c200581028d88a09135b4d135106190b1c94cf01f1da39939939761639180e19169019848e02094708b9c308355009d49005f3900219840092530e19c30c15110dd1510239860c72d20a149839579230d0000000000008c908f9c204339311f60f09b41419d90808d94924174f1558490139c10039c208111102388701294400c80a09498408888905194604b90b28351319b9c008030f0227cb0559c10410d102364d01b9850879c000198610558e01d0000000000003d20df78d0d570e0d70910239861812920a184f2c945315d05102394500b01102335002111a39990a18990a2849820087522cf55529798404748f01f0941218880119470c954f05d7cd11345005f0da39905412101412149211d0000000000008cb18b9850c57ca01598300768e09990600d4d10dd2d10616cf1178c700f2520a16cc01971229190a2811941a09841809851411930e174e1159851030920e29830869841044594519481c374b0179080cb9460899840853100210000000000004d319b5cf09b70d09780a05361640d90a20564f0d98c90cd90914994710731311f84a0919810062120a188809090608c2910619830459840c354e01d6945019841018cb1c99450497cc0d344f01f41005f60d01b80c1119820050000000000008ca14b68d05945211d90708b5163155921999471450d30e125415f50f05d80901394400961648941629968e1189821009830c178b0554d009d8c808d90710a9820c22510618490512d311f0130e170c0579820435185099081090000000000006911d55ce05b90604b9810031920a19820812d51dd3d315d9091c584b10f39109f64e09919006298004298008088601094508798104194610588804f68c0199800017cd1518c704d2110613d005f84801190500b88a10d78a0150000000000004d215b94614329311f3120df70e11550e01d4552597cf24d9070c994404751111b70b0177124811120a180e38421629c7ce1cf6cd09788700f8c600d78d1921100621d10614cf05d5cd01b9430070d20a125002190820149009d00000000000035109f7ca05380e24b19415f9081850920a194514164d0599451038c80cb80c14f0520a180a09190608970e19438e0208890cd19106194408539005f7904014942192551dd8c914915415f3cf01f68e0d758e05b69019521002100000000000084d28788b1c970f1933d211d11621d61221574b0559430459050497c901321311f94410180e28960e09919212068c09884908f8c708b4ce01d94200510f0228070124d31d935315d1110618090511d002164c01988808d90400900000000000094308348f05d9060c745009d69229101621d9430c10d106174d11335005f8c810978b0937123895121992900a050e09c8c604b94204358d01b74a0155901191900217cb0d10510616cb01794100368d09794208139211d8080110000000000002d109f88704d88910b90508790610570c0953d525994104160d0598c500b15002194000151639190618101629c09212068f15554e05b70e15390614358e0da2500a03d10dd8c70c915311f84700f78a05390404748e01d88600d0000000000004931d964e0d780a0cf50f09b88a28141009d1551dd44f05d9050c534f01f0d002190300721a49131629959019868a0183d319b6cf1938880cb68c05778c1110900216cd0d58490cd0d311f70b0558c608905002101002160c0190000000000001d20df58f0d909311f78901321419d9040850d51dd84b1c92d005f54d01b01311f55011988920690204659439078c1903910dd25109f41215b80908f58d09a9010067c90518c50490151dd90304588708b30f01f68e11590410100000000000064d09774b09344e01d68b01770a0159020058c71455cd0597cb10f40f05d8891878c400960f19688710a90208428e0208c60c74cf09b90308329005f59431188810984b24564f1557cd20b9030c188604b7c801180c20919419d0000000000008891c56ce15360e0d790204380a10d58e0993510dd84704d84910b2cf01f84a18990100370e19190208178e30880a18c8c508774a0538c610588500b24e02064a0184d115954f0d964c0579010415cc01980700f39009d9000010000000000007ca0cf8870c90120df84600d78a09140e01d3cf05d6cb05521315d8c404774c11119109f5164896122910900a070a09484a1c74ce05b0d419d28f01f6902118882016512518c50c57490138c300748f09b21005f88818529211d00000000000015109f58d05964e11560d09701419d8860898491498c51418c510364b01745219939215b78701221629978a1108861087c908f7890518c40856ca01521111e1ce02074f2c92d52591d005f24f01f41425754e09949429568c09500000000000038f05d88504978b10f3ce01d71038580808d74b0d18c30458c40c34cd01b8c410109109f80604e11a58988620018e02088714505109f19005f8c200578801188400984924115315d5501577c804f60c05720f01f59438d78c18d0000000000008c308384604b7ca10d70a05321211d31009d64d0d58c30c115005f80704d6101d380910b41219980a18940e09c88408868b0558c204369024f09521b61025251121634f05d54d05984500b8c10038c208111005f88610538e01d00000000000009315d5cd0971d211d39111b60e11580600d8470c98c10418481470d005f7090138c000180a28150e09908e0208820084d538f49535118f01f48d01b5944094901194cf0d97c90cd3d00db05005f8080cb01005f19211d68a0150000000000006cb09344e05b64c09588300770e20d80a2056cd15174905130f05d14f01f84608954c0193ce09c01629958c09880608c7ca14b88514188510334e01d8830865ca0186cf24d3531d970b0d15cc05770f30710f01f29009d8840850000000000006ce1cf2d215b7c808d80708b68e19111211d1d525984504950d0590cf01f1141db7480116c80148810064901987860106ca05388304578804f08f01f78c2098841012cf05d64b05504f01f44d01b00f01f8440098081098820050000000000008460c73cf09b40e05b80604b01211d30e01d74d3417c704d7c910b5cb0176cc11188308370e38170a09129429888210074a0cf8830c155019578700f84408870805245325574d24964d1136c901388204380500b78c28550c01900000000000084508728f05d7c600d88100360c0958820813d11591510dd3500db8070c980814768b09388004270e28988008058a0187890cd88104158c0572ce01d69030988000174b14d4cd05970905184404738f09b40d01b80820141011900000000000074908f3ce05b5901d31d009d80818548e0998450c524f05d01525984300778a14b70b10f41648980608978a30001219c0910dd54d09711319b21215b80404a6090168451410510dd64c0d360b0553100db68a05328e01d7080110000000000003911597c708b84408558b01751019570c18d4d32d154f15574804f80504909319b4cc01964a09431219978a20830e09c1d215b34f09b74a10d15009d19421968c1117c92418430458440c33cd01b6ca09138e05b59230d80400900000000000078704d7c604b68901384200511009d60a0157c91c51cf05d54c05774700f19215b44e09931639151229180618448e11864b0938430834111970d009d84210068a0d264d1518430c15501d37c500b58f19368d18f09009d78600d00000000000018f05d84204350d09780508701009d20e01d7c70c96c90517c814784100321111b84208160e19180618111639459029068b0d134e05b70908f38d01b39011948c0195cb0558410416cb10f54b01780404784000101421978a20500000000000078914964a0537c81851ce01d4122152921993cf0d944d0598050c510f05d6c801180300715011c40e09941229460a09405215b2cf09b01215b74808d38e0da40c05a64f3c10cf05d7c71072500db50c05770804f58c09518e01d0000000000003521d708f05d30e05b5ca01568a09180408504f05d7c504934d01b64901358e15335011968805280204670a18c7881886ca0cf4cd09760b09314e01d49440978810954d0d574704d74910b80304570700f7c400949019580410100000000000038f0d97c60c764e20d78920310e01d8020053532554cf1551131d940d0593ce09950b01751248121219948c09880208458b05568905174600d78500b38d09a7c40886cb14d64b0d17090cd8030c174a28130d01b31011908e01d0000000000006c908f7c508780204304e01d49229100e01d4d34450531d97480cb4cc05701111b80100321639180208119641050e19474a2437c61431900db54c09578820168801174914934f0d97c404780104148d09728e05b58a01580000100000000000054e15344e0d750f19320f09b70808d7860897c50c53cd0592cd01b7c300764a09160901370604e78404a60e28c7861085cb09374708b6ca10d7871073ce11844c0985cd1517c51417c51034cb0171100db68a0cf59028d51021100000000000024e05b7850493901577c408560e20d58e19154f1d154b05570704d6c700f70910b74810911219970a18968809048a01878714574604b48c05728d01b2901197840096490517c304560b0d17c40c334e0993cc0195c801441440900000000000038d0595ca05320e05b7c200550c09570600d1d11596c90cd64b10f74500b05219968908f70a28101219900e09c78408814f09b7c308350e15354a0157c210028e0da7470c97c30c174814724d01b78508764801148e1157861050000000000001ce05b7c204310f09b48b01770a2057861810574c96cb2c15c90137c100358b0937c208130e09960a09168601078200858d1510cf09b68804f78404768c20938c01934d0597c104144c05750b05520d01b7c000121011968a10d0000000000007850c504f09b70708b78300774610811429564d2496cb24574710754c0d368b18b31015721648960e28929439078418078514114e05b4cc09568700f7830866070126c704d7450496090511cd01b2ce09958a0537081097840850000000000004ce15348d0d510e05b70604b01429550a01574714524f0d930d05944b01734c0197440090cc01c78100658e4004902900ce05b78304518d01b6c600d58c1117841012d54491d32551d42d32d015740c05770500b60801178200500000000000054b09304e05b00e05b58901360c18d28e09954d1514cb0557070c914d01b5ca09178308328c05a50e19178210038c0987830c17450872111977461057820c26460106c91492cd05941125164804f78204310d01b68808d30c01900000000000044f19374614360a0cf78100340e1157820811cf0d944d0d57440470cd01b24e09940b01741248170608950a09478008054a05378104108d01b4ca0150901197800017450c55c905164700f74300738d09700d01b21431101011900000000000028d05968704d64c28568910b21221568a1896c92417451417451037050496c81092cc01901648920e09940e19428e11848b0556c604b60908f74408518d09a20c05a14f0d96490cd7071455490134ce1915c801168600d7040090000000000002911d51511977060c744c09531019558a09124d0597430453cb0176c500b7441011ce0997061c258805270618438a01864a14b34d09738c05774200519431128c0190cf0d96c70c92d43cb6c814768a24360804f68a20548a0150000000000005ca0cf74308370508750a05370610518e09954b0d17430c100f0d920d0596c820109119731229170618160a18c58a1105890517420436c818570614308d09a5c809044f1d144b05524f11774100324c01960700f38e11550c1110000000000003cf1934cb09330d09738b01748e19140c09564704d7410417050c534c05770300774000140a05610e09948e2106881886892415c908f40e15348c0d36881095880114cf24d6c504944d1136090cd54a09168604b58c18d20c0190000000000006891c518d05944a01564600d08e0997040856c71c16c714550f2c960b1c904e0996c40094c801400e09918e11828c0982cd0974ca05334e11568500b5c60107010061d32d114d05970304534b01730c0571cc01911450170410100000000000038d0d56870c95ca10d3cc09560808d70200564914954905105015710d0594cc11148b09364608c60604e58809070208448d1516c50876c610570308368820118c0191511d50cd0594c90135c700f40d11328d09749038568818500000000000064708b08d05920e0d770204368608940a0151532d104d05960704d6c404754801170100350a09170208108e11868610864918728f15554c18d6871075080527000426c50c53cb0557010416c300764810948a05310c01970000100000000000064604b6850491122531d019541028d60600d6c51414cb0d10cf1176c510338e1530cc01960a28140e19128a01858601054a0cf44b09328c05758804f08c01968400924f15544d1512cb01764500b6860c704c01958a10d00c0190000000000003523c70522533ca01548901350e30560a2056470c96c304530d0d56c40c350b10f6c410110f19638901660608c68408814e0d738b05558700f6c200548a0d224a0185cb24554b14d4cc14f24c0574ca0916850876861055080110000000000006c308344a05360708b28b01750c18d6861816c30c15c704d6481c35c910b6861436460896c00043123892924086820085890cd6c204340b0936840476461080944091cf1552cd0d53cc0d36c10036c208120c05760810938a01500000000000004e0d76850c55c600d68300701019530c0956450496c104124b01744901358a14b6c000130a05611229168418008c09868514114d09754a10d6851036830861ca0186471c16471455c80cb1cc05760500b64400958808d68408500000000000028d0d56460c710d09740a05320e11548a09114f1555c91496070c954700f20b0174c801121248101229158a20818a0183cb09368304518c05734a0152902116841013cd15144b0d110f15530b05531024f08d09740c11168200500000000000064508758704d64610500d09758a18960818524d0d55490cd14c0571cb01768308340901348701260608948a1106821006830c14890513902cb35028d60404a64200854b1c904f15500f15564404750804f68204328c09558600d0000000000003ca0535c604b18b01768100368208130a0156450c52cb05560504964300738b09344a0912cc11468004268008008a01838d15168104154808d08c0574880116800014cb14d64514114b0175c500b00c05750700f48c18d6040090000000000005891494c908f24c09564408550c28510e1151cd0d55c70c92cd1133c901338e1cf10b01721238930e19148c38060618424e15328b0550ce1152ca0153cc19044a11054704d6430456440c30cb01758708b38a05331040108e11500000000000018d0d534b09308b01764200560610520c0953cf2c934d1514c804f04b0175c608900b01760618140a09130a09448809014f1936430834ca10d54600d38c1115881096430c124b05540d1cd5c710760404744801109230d28a01500000000000048b14d6420431cc09538901301230d50808d08e1945c50494c700f64100364208160300734801440e28900e19438c1901ce15334a05330b09358500b2090164070120cd0d564104120b0554090515c400964000138e20d18c0950000000000005870c95c60c758814724a01528e19160408504d0d54c90cd00d0d550704d50910b3ca09111238950a18928e21048601038b0d154708b14c09548804f48c2095882014cb1c91cb05560304534901320d1136040c36041014080110000000000002cb0935c50875c610530a05350600d6020052cd15144b14d1d130b44c1cb5c618154810901238950a28158610860208418b05554604b60308348700f3ca1105c20085491c53c90516030c15c404738e24b5080cb30c11108c0950000000000000ce1535850496020431ca01500c09538a0915c50c514b05554500b5c300730901360100320e19160208158620050608c4890cd2ca05300e15318d1132903095840095470c94c704d44804f6010415860c73c801118a01560000100000000000028f24d48b1c950708b5c408538e28930e20d0cf1d10cb05540b14d14d11348a14b2cc11108901638701220a09458408808b05538905114a0154c600d50710a00901604b0555c30452c901344700f58508728a05358610548808d0000000000004ca1c73ca0cf50604b5c200558618110a0153cd24934d1cd5471074c80cb5092035861433090925c208448a2085820082cd18f5c30835840470ca01528c1113880115c30c154504920d15104d11340804f50500b38c18d08a01500000000000048704d5c204328901358300740a10d00a0152cb0d13490515070c95c10035c208154400910e19130a09140a18c5841803c908f4c708b40b18b5851035c00803080521cd1515c104130d1cd34b10f40700f5c000158408548600d00000000000038d2494c918744808d20a05308e1915081851cf24d4c92410cc0d324901318b09334801100e19150608910a0943880904c604b5830454880cb5840c319030958410144b2454c91c53090513c804f00c0d32ca09120c11158200500000000000014b0931ca05338c1cb3ca10d54200830e30514d15144704d5440474c500b58308320901304a09440708e58210000a09434a0cf5830c140a14b10b09328e3465820c24c70c95450c53c700f54300718a05358204330801150400900000000000014e1cf0cb09344600d58100340808d5820815451412c90515451031c901348918708b09358004214801458008038601014a05358104154408538804f48810958000134b14d3c90cd20b0d14480cb4c608948604b01030938a10d0000000000001cd18f34908f10a05318901328e2895061054491495430455440c340704d24a0912c801140a18950618118c19028a1100ca05328905148500b54200518a0d24860ca1cb0d14c50491cf30714901308a05350404718e20d10c11100000000000054308304a0533c808d00a05334601040600d4c71455430c15050c534804f4c400950300740a28120a09108e40010e28c4c60c754204334a10d30908f08c1112880114492412490510c90135410034080cb54208148818500c11100000000000034b18b44604b10d18f0890134860895040853c704d54104104901334700f00901354000150204620e28948610840608c0cd18f4c50874871074c61052070125010061cd1cd2cb14d50304544500b30804f24801150410138808d0000000000002c908f48504940708b3c600d18a0915020053490cd4470c94481474c40473ca28120b10f10909218805228809050208448714508b0d140918750308340710a4840094c50c51c90515030c14c300714a09130700f40810920801100000000000024a0cf38704d40604b50204320c18d38a1893c91494c51414c51032c804f44608950100310a09150208118a1104840880ce24b18905134808d4c408510805250004228c3045000803090cd5010411c801140500b38600d5000010000000000002cb18b3c708b18b10f20a0cf48618108a0914450494c30454c40c32c700f4c410104a09110e28900a0912860104820083c918724908f4840474c200528c20918801144714534704d34910b1090513c810944400918c18d28a10d0000000000004c30833c604b20d28748300740818530808d4c30c10c90513c920320b14d10b10f14801100e28940608948418008a1100890514c204328700f34600d0070122460102cb1c90490513c500b4c100338708b4c20814840851080110000000000002ca14b44508724a10d44610500e30510c18d3c70c94c104130704d4050490c80114c000148100630a1893881881880901c908f4830454840c32c808d48410108801114d24934914944404724700f38604b0480114040094820050000000000003891c518b14d10a0cf4060c720a10d30600d2cb2454450c53c81c34430073c60894830832c810c30a2814061844821004830c134708b20b18b38500b4820c21c60102490cd2c704d4451031c804f48204320700f44410428808d0000000000003870c914908f44408548100340610548208124b1c93c504910b14d30914910c1cb34810934400c40618148008018601034604b48104118804f2c600d3882014800013c71454430454440c31c700f4040473c400938818518a10d0000000000000c908f28704d30708b44200528a18938608904d2c504b14d14804f34500b08908f40300744208438404a08c28838610804908f44308300908f18700f4421003c40883470c94430c134814740514140510310804f30810928600d0000000000003850494420433c610530604b20808d4040851cb1c924704d14700f4410033c618144208120604e40204610a18c0860101890cd2c708b2880cb08804f08c2093840091cb2c14410413c404740304530500b44000108a10d4041010000000000002c91872891491c808d24600d00a10d4020051490cd3c50c50c700f3c300720910b2c81092c400c20a18938408840208404b18b2c604b40308308700f1ca2083c41803c51413450494030c104700f38508700700f38610518808d00000000000024a24314a14b3c408540204338618120600d0c90cd1c704d1c910b2c500b3440094010033060894020812881883820080890cd3460c714808d3840474000422881092c70c93c30453c40c34010412080cb28604b18500e40000100000000000024708b18704d3830073c200518a18910808d14b24504b1c92091493050492c820108a14b3c208410604e38418020608c3450873c30830c808d28500b2860ca3830863c30c114704d14910b1c80cb2481092c608918600d30400900000000000024604b3c204304808d20708b18a28100808d2491c51c91493440473c100310910b3c208138100610a18908a20830618408b2453830453840c314600d2882013841012c50493c104124500b3430070ca1893c00012081093820050000000000001c708b08704d30508720604b28608910600d2470c904704d1480cb00704d3830832c400900a1893061812861083821002c60c73830c13440850c600d1c81883820c21c92411491492472400c70cc38204320500b28300a08600d0000000000001c604b28504904600d38100338208100600d1c91c53430453050c53440c324608930300738004200a28110608c3800802c50873810410880cb34200528400938000118400c0c91490480cb1c500b2860c718604b08a2052082010000000000002c614334308318920310708b2081853040853430c12450491c81472c40472081c314810934000420608900608c28408814604b34204310918718500b20404a3010062471452c50c52c30073410033420812440092861053041010000000000002460c704708b00708b10604b2861813020052c514134104120504914500b1c60893400012c41040c400c3020842820080491870c604b3030832840471882010881090c91c51470c91c71073030c108604b10500b00810920400900000000000024508704604b3020432830071871861860891c50492c30452c40c30c500b2c410130100318404a30208128418018610824614328514108500b2c20053000422420081c71450c70c930104104500b00500b1c40092840853000010000000000002c30831850490881472050871081852061052450c52c30c10070c92430071081c30081472061811060890842841862002830452c20432061432840c32841011840092451411450492451032c10032c20812040470881852820050000000000001c50871c50871c61052440850081850860891471452c10412050c51050492030072c000108404a0060892821001840881460c72830c124100608710700404a1c20080c50492430452440c31c40471850872820431861051040090000000000000850490850492420052810032040852820811c50c50450490050491c30071861430c40092020462800422800801820082430832810411461051840470840092800011c51412430c11c51032030452040c30440092041010040090000000000001850c52420431c40851830071061052020050861840861841440472410031c20462420810461841061810840882020841851410c50871851032030831830862400801c30452410412030c11430071040472400010861051840850000000000000c61430450872020431c20050861810061051451411451411050c50c40471030072010030061812020810820080820081c30831830451440850840470420081841010c50c51c30c12010410c30071051030040471820052000010000000000000850c51c20431410060830070040c61040850450c51430450430071c10031c20810030070c41041020460841801821000851411830c10c40851420051c00801010060451411c10410451031030451820431c00011041010840850000000000001430831430830440851810031820811020051430c10c30451410440c40c30420460c41010810061400041020841800801420431810411030830c20050841011800011021000430450030451410030040c31420810041010820050000000000000c30830c30831020430420051400800020050c30c11410410c10440c10441010031400010c00041020810821000020840430830c20430810440030830820c21000420800040430c11010410c10030c20810820430400041000010000000000000420430420430020430810030c00800820810c10410c10410410c00410030010030c0001080042002081080080080080081041081041040042040042000042080001000080041041001041001041040001040001000001000001000000000000 (by decide +kernel) n (by omega) hd

/-- For a listed input and for 136 under the strict bound, a tuple has
    a single four-digit hexadecimal code. Enumerate k, y, z, w and
    recover x using the linear form. -/
private theorem seedCheck (bound tape : ℕ) (hb : 5184 ≤ bound)
    (verify :
      let check := fun a : ℕ =>
        let k := a%3
        let y := a/3%12
        let z := a/36%12
        let w := a/432
        let u := 2*z+4^k
        let x := u-2*y
        let n := x^2+y^2+z^2+w^2
        if 2*y ≤ u ∧ (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ n=136 ∧ k<2)
        then decide (x+16*y+256*z+4096*w=(tape >>> (16*n))%65536) else true
      Nat.rec (motive := fun _ => Bool) true (fun i c => c && check i) bound = true)
    (n x y z w : ℕ) (hp : P n x y z w)
    (h : n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ n=136 ∧ (x:ℤ)+2*y-2*z<16) :
    x<12 ∧ y<12 ∧ z<12 ∧ w<12 ∧ x+16*y+256*z+4096*w=(tape >>> (16*n))%65536 := by
  have hn : n ≤ 136 := by
    rcases h with h|h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    · omega
  rcases hp with ⟨⟨k,hk⟩,hs⟩
  have hsmall (b : ℕ) (ha : b^2 ≤ n) : b < 12 := by nlinarith
  have hx := hsmall x (by omega)
  have hy := hsmall y (by omega)
  have hz := hsmall z (by omega)
  have hw := hsmall w (by omega)
  have hpow : x+2*y=2*z+4^k := by
    zify
    linarith
  have hk3 : k<3 := by
    by_contra! hh
    have hc : (4:ℕ)^3 ≤ 4^k := Nat.pow_le_pow_right (by decide) hh
    norm_num at hc
    omega
  have hm : n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ n=136 ∧ k<2 := by
    rcases h with h|h
    · exact Or.inl h
    · right
      refine ⟨h.1,?_⟩
      by_contra! hk2
      rw [show k=2 by omega] at hpow
      norm_num at hpow
      omega
  let check := fun a : ℕ =>
    let k := a%3
    let y := a/3%12
    let z := a/36%12
    let w := a/432
    let u := 2*z+4^k
    let x := u-2*y
    let n := x^2+y^2+z^2+w^2
    if 2*y ≤ u ∧ (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ n=136 ∧ k<2)
    then decide (x+16*y+256*z+4096*w=(tape >>> (16*n))%65536) else true
  let a := k+3*y+36*z+432*w
  have ha := everyCheck check bound verify a (by unfold a; omega)
  have he : 2*z+4^k-2*y=x := by omega
  have hl : 2*y ≤ 2*z+4^k := by omega
  unfold check at ha
  dsimp only at ha
  rw [show a%3=k by unfold a; omega, show a/3%12=y by unfold a; omega,
      show a/36%12=z by unfold a; omega, show a/432=w by unfold a; omega,he,hs,
      if_pos ⟨hl,hm⟩,decide_eq_true_eq] at ha
  exact ⟨hx,hy,hz,hw,ha⟩

set_option maxRecDepth 24000 in
private theorem seedCode :
    ∃ tape : ℕ, ∀ n x y z w : ℕ, P n x y z w →
      (n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ n=136 ∧ (x:ℤ)+2*y-2*z<16) →
      x<12 ∧ y<12 ∧ z<12 ∧ w<12 ∧ x+16*y+256*z+4096*w=(tape >>> (16*n))%65536 :=
  ⟨0x66800000000000000000000000000000000075270000000000000000000000000000000000000000000000000000000000002519000000000000000000000000000000000000000000000000000000000000000000000000266400000000000000000000000000000000000000000000000000000000000055510000000000002208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000532300000000000000000000000000000000000000000000000000000000000033230000000000003114000000000000000000000000000000000000000000001213000000003111000000000000202021111012000000000111100100010000,seedCheck 5184 _ (by decide) (by decide +kernel)⟩

theorem uniqueLow (n : ℕ) (p q : ℕ × ℕ × ℕ × ℕ)
    (hp : P n p.1 p.2.1 p.2.2.1 p.2.2.2) (hq : P n q.1 q.2.1 q.2.2.1 q.2.2.2)
    (h : n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∨ n=136 ∧
      (p.1:ℤ)+2*p.2.1-2*p.2.2.1<16 ∧ (q.1:ℤ)+2*q.2.1-2*q.2.2.1<16) : p=q := by
  obtain ⟨t,c⟩ := seedCode
  rcases p with ⟨x,y,z,w⟩
  rcases q with ⟨u,v,b,d⟩
  have a1 := c n x y z w hp (h.imp_right (fun r => ⟨r.1,r.2.1⟩))
  have a2 := c n u v b d hq (h.imp_right (fun r => ⟨r.1,r.2.2⟩))
  simp only [Prod.mk.injEq]
  omega

private theorem seedBound (n : ℕ) (h : n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ)) : n ≤ 127 ∧ ¬16 ∣ n := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  omega

theorem seedCount (n : ℕ) (h : n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ)) : a n = 1 := by
  obtain ⟨hl,hd⟩ := seedBound n h
  obtain ⟨p,_,hp,_,_⟩ := firstCases n (by omega) hd
  unfold a
  apply Set.ncard_eq_one.mpr
  refine ⟨p,?_⟩
  ext q
  exact ⟨fun hq => Set.mem_singleton_iff.mpr (uniqueLow n q p hq hp.1 (.inl h)),
    fun hq => (Set.mem_singleton_iff.mp hq).symm ▸ hp.1⟩

private theorem twoBelow (n : ℕ) (hb : n ≤ 1000000000) (hd : ¬16 ∣ n)
    (he : n ∉ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ)) :
    let T := fun p : ℕ × ℕ × ℕ × ℕ =>
      P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (p.1:ℤ)+2*p.2.1-2*p.2.2.1 ≤ 16
    ∃ p q, T p ∧ T q ∧ p ≠ q := by
  by_cases hn : n ≤ 1592
  · obtain ⟨p,q,hp,hq,hne⟩ := firstCases n hn hd
    exact ⟨p,q,hp,hq,hne.resolve_left he⟩
  · exact highPair n (by omega) hb hd

/-- The least uniform upper bound for the linear form in the two-witness
    assertion through a billion is 16. Necessity already occurs at 136. -/
theorem leastPower : IsLeast {b : ℕ | ∀ n : ℕ, n ≤ 1000000000 → ¬16 ∣ n →
    n ∉ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) →
    let T := fun p : ℕ × ℕ × ℕ × ℕ =>
      P n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ (p.1:ℤ)+2*p.2.1-2*p.2.2.1 ≤ (b:ℤ)
    ∃ p q, T p ∧ T q ∧ p ≠ q} 16 := by
  constructor
  · intro n hn hd he
    exact twoBelow n hn hd he
  · intro b hb
    by_contra! h
    have hne : 136 ∉ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) := by decide
    obtain ⟨p,q,hp,hq,hpq⟩ := hb 136 (by decide) (by decide) hne
    apply hpq
    apply uniqueLow 136 p q hp.1 hq.1
    exact Or.inr ⟨rfl,lt_of_le_of_lt hp.2 (by omega),lt_of_le_of_lt hq.2 (by omega)⟩

theorem band (n : ℕ) (hn : 127 < n) (hb : n ≤ 1000000000) (hd : ¬16 ∣ n) :
    2 ≤ a n := by
  have he : n ∉ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) := fun h => Nat.not_le_of_gt hn (seedBound n h).1
  obtain ⟨p,q,hp,hq,hpq⟩ := twoBelow n hb hd he
  exact (Set.one_lt_ncard_iff (finiteReps n)).mpr ⟨p,q,hp.1,hq.1,hpq⟩

theorem certified (n : ℕ) (hb : n ≤ 1000000000) (hd : ¬16 ∣ n) :
    0 < a n ∧ (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ)) := by
  by_cases he : n ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ)
  · rw [seedCount n he]
    exact ⟨by decide,iff_of_true rfl he⟩
  · obtain ⟨p,q,hp,hq,hpq⟩ := twoBelow n hb hd he
    have h : 1 < a n := (Set.one_lt_ncard_iff (finiteReps n)).mpr ⟨p,q,hp.1,hq.1,hpq⟩
    exact ⟨by omega,iff_of_false (by omega) he⟩

/-- A divisor-product inequality for Q≡8 mod 9 in the admissible
    classes with 4∤Q. D measures the whole binary shell and E counts
    its deleted initial interval. -/
def H1 : Prop :=
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
    let t : ℕ := 1
    ∀ Q : ℕ, 9*1000000000 < Q+1 → Q%9=8 → Q%4≠0 → Q%8≠7 →
    2 ≤ ∑ d ∈ Finset.range ((Nat.sqrt (2*Q)-4*t)/9 + 1),
      let m := (2*Q-(9*d+4*t)^2)/9
      (D m+1)/2 - E m d

/-- The companion inequality for Q≡2 mod 9. In the 8 mod 16 class
    one factor of four can be removed from the three-square shell. -/
def H2 : Prop :=
    let W := fun p e : ℕ =>
      if p%8=1 ∨ p%8=3 then e+1 else if p=2 ∨ e%2=0 then 1 else 0
    let D := fun m : ℕ => ∏ p ∈ m.primeFactors, W p (m.factorization p)
    let E := fun m d : ℕ =>
      ((Finset.range d).filter fun j => m=j^2+2*(Nat.sqrt ((m-j^2)/2))^2).card
    let t : ℕ := 4
    ∀ Q : ℕ, 9*1000000000 < Q+16 → Q%9=2 → (Q%4=1 ∨ Q%16=8) →
    2 ≤ ∑ d ∈ Finset.range ((Nat.sqrt (2*Q)-4*t)/9 + 1),
      let m := (2*Q-(9*d+4*t)^2)/9
      (D m+1)/2 - E m d

private theorem subcount (n t : ℕ) (ht : t=1 ∨ t=4) :
    {p : ℕ × ℕ × ℕ × ℕ |
      p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
      p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n} ⊆
      {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rintro ⟨x,y,z,w⟩ ⟨_,hx,hs⟩
  change x+2*y=2*z+t at hx
  refine ⟨?_,hs⟩
  change ∃ k : ℕ, (x:ℤ)+2*y-2*z=4^k
  rcases ht with rfl|rfl
  · exact ⟨0,by rw [pow_zero]; omega⟩
  · exact ⟨1,by rw [pow_one]; omega⟩

private theorem boundedSector (n : ℕ) (hn : 1592<n) (hb : n≤1000000000) (hd : ¬16 ∣ n) :
    let t : ℕ := if n%8 ≠ 0 ∧ n%4 ≠ 1 then 1 else 4
    2 ≤ Set.ncard {p : ℕ × ℕ × ℕ × ℕ |
      p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
      p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n} := by
  intro t
  have ht : t=1 ∨ t=4 := by unfold t; split <;> simp
  have hf := (finiteReps n).subset (subcount n t ht)
  obtain ⟨w,v,hv,⟨x,y,z,hy,hx,hs⟩,⟨a,b,c,hc,ha,hg⟩⟩ := fixedLast n hn hb hd
  apply (Set.one_lt_ncard_iff hf).mpr
  refine ⟨(x,y,z,w),(a,b,c,v),⟨hy,hx,hs⟩,⟨hc,ha,hg⟩,?_⟩
  intro h
  exact (Nat.ne_of_lt hv) (congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) h)

/-- These two inequalities together are exactly a strengthened tail
    assertion. It prescribes a single small power for both witnesses and
    orders y≤z. The original question does not require either restriction. -/
theorem exactStrength : (H1 ∧ H2) ↔
    ∀ n : ℕ, 1592 < n → ¬16 ∣ n →
      let t : ℕ := if n%8 ≠ 0 ∧ n%4 ≠ 1 then 1 else 4
      2 ≤ Set.ncard {p : ℕ × ℕ × ℕ × ℕ |
      p.2.1 ≤ p.2.2.1 ∧ p.1+2*p.2.1=2*p.2.2.1+t ∧
      p.1^2+p.2.1^2+p.2.2.1^2+p.2.2.2^2=n} := by
  constructor
  · rintro ⟨h1,h2⟩ n hn hd
    by_cases h : n ≤ 1000000000
    · exact boundedSector n hn h hd
    dsimp only
    by_cases hc : n%8 ≠ 0 ∧ n%4 ≠ 1
    · rw [if_pos hc]
      have he := oriented n 1 (9*n-1) (by norm_num; omega) (by norm_num; omega)
      exact le_trans (h1 (9*n-1) (by omega) (by omega) (by omega) (by omega)) (le_of_eq he.symm)
    · rw [if_neg hc]
      have he := oriented n 4 (9*n-16) (by norm_num; omega) (by norm_num; omega)
      exact le_trans (h2 (9*n-16) (by omega) (by omega) (by omega)) (le_of_eq he.symm)
  · intro h
    constructor
    · intro Q hb hr h4 h8
      let n := (Q+1)/9
      have hn : Q+1=9*n := by unfold n; omega
      have hc : n%8 ≠ 0 ∧ n%4 ≠ 1 := by omega
      have hh := h n (by omega) (by omega)
      dsimp only at hh
      rw [if_pos hc] at hh
      exact le_trans hh (le_of_eq (oriented n 1 Q (by norm_num; omega) (by norm_num; omega)))
    · intro Q hb hr hc
      let n := (Q+16)/9
      have hn : Q+16=9*n := by unfold n; omega
      have hh := h n (by omega) (by omega)
      dsimp only at hh
      rw [if_neg (show ¬(n%8 ≠ 0 ∧ n%4 ≠ 1) by omega)] at hh
      exact le_trans hh (le_of_eq (oriented n 4 Q (by norm_num; omega) (by norm_num; omega)))

theorem scalePower (e m : ℕ) : a (16^e*m)=a m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [_root_.pow_succ' 16 e,mul_assoc,Scaling.exactScale,ih]

private theorem strip16 (n : ℕ) (hn : 0<n) :
    ∃ k m : ℕ, n=16^k*m ∧ m≤n ∧ ¬16 ∣ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 16 ∣ n
    · obtain ⟨r,rfl⟩ := hd
      obtain ⟨k,m,he,hle,hm⟩ := ih r (by omega) (by omega)
      exact ⟨k+1,m,by rw [_root_.pow_succ' 16 k,mul_assoc,← he],by omega,hm⟩
    · exact ⟨0,n,by simp,le_rfl,hd⟩

/-- The entire converse to the only-if clause holds unconditionally. -/
theorem seedFamily (n : ℕ) (h : ∃ k m : ℕ, m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∧ n=16^k*m) : a n=1 := by
  obtain ⟨k,m,hm,rfl⟩ := h
  rw [scalePower]
  exact seedCount m hm

private theorem liftResult (n k m : ℕ) (he : n=16^k*m)
    (h : 0<a m ∧ (a m=1 → m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ))) :
    0<a n ∧ (a n=1 ↔ ∃ k m : ℕ, m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∧ n=16^k*m) := by
  have e : a n=a m := by rw [he,scalePower]
  exact ⟨by rw [e]; exact h.1,fun ha => ⟨k,m,h.2 (e.symm.trans ha),he⟩,seedFamily n⟩

/-- Both conclusions, with an iff for uniqueness, through a billion
    and at every multiple of these arguments by a power of 16. -/
theorem through (k b : ℕ) (hb : 0<b) (hu : b≤1000000000) :
    let n := 16^k*b
    0<a n ∧ (a n=1 ↔ ∃ k m : ℕ, m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∧ n=16^k*m) := by
  obtain ⟨e,m,he,hle,hm⟩ := strip16 b hb
  have h := certified m (le_trans hle hu) hm
  exact liftResult _ (k+e) m (by rw [he,pow_add,mul_assoc]) ⟨h.1,h.2.mp⟩

/-- The two proposed steps suffice even for the iff version. -/
theorem strengthened (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0<n) :
    0<a n ∧ (a n=1 ↔ ∃ k m : ℕ, m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∧ n=16^k*m) := by
  obtain ⟨k,m,he,hle,hm⟩ := strip16 n hn
  apply liftResult n k m he
  by_cases hl : m≤1592
  · have h := certified m (by omega) hm
    exact ⟨h.1,h.2.mp⟩
  · have h := exactStrength.mp ⟨h1,h2⟩ m (by omega) hm
    let t : ℕ := if m%8 ≠ 0 ∧ m%4 ≠ 1 then 1 else 4
    have ht : t=1 ∨ t=4 := by unfold t; split <;> simp
    have hc : 2 ≤ a m := le_trans h (Set.ncard_le_ncard (subcount m t ht) (finiteReps m))
    exact ⟨by omega,fun h => (by omega : False).elim⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279612.main := by
  intro h1 h2 n hn
  have h := strengthened h1 h2 n hn
  exact ⟨h.1,h.2.mp⟩

end OMA.R_oeis_a279612_R2
