import OMAStatements.S_mo_277642

/-!
# A finite test on generators for Latyshev's problem

Source: https://mathoverflow.net/questions/277642
Credit: @winsid96

In positive characteristic, let S generate a division ring as a ring.
Suppose each member of S has finite multiplicative order. If S is
finite, the following finite list of extra elements suffices to test
for finiteness. For each ordered pair a,b in S, with m the order of a,
form the m components

  z_j = ∑_{0 ≤ i < m} a^(ji) b a^(-i),   0 ≤ j < m.

Every nonzero component must have finite multiplicative order. Conversely
this implies finiteness, even with no common bound on the orders.
The argument localizes Jacobson's commutativity theorem to a prescribed
set of generators. Compare S. W. Dolan, A proof of Jacobson's theorem,
Canad. Math. Bull. 19 (1976), Lemma 1, for a related eigenvector argument.

Indeed z_j a = a^j z_j. If z_j has finite order, the two elements
generate a finite monoid of words of the form a^r z_j^s. Its span over
the prime field is a finite domain and hence commutative by Wedderburn.
Summing over j recovers m b, and m is invertible. This forces S to
commute, so its multiplicative monoid and hence its ring are finite.

The hypotheses separate characteristic zero, finding torsion generators,
and controlling the nonzero components of pairs of torsion elements.
All three are open here. No finite-dimensionality over the center is
assumed.
-/

namespace OMA.R_mo_277642_R2

open Finset

section

variable {D : Type} [DivisionRing D]

/-- Moving one extra generator past arbitrary words. -/
lemma moveAcross {s : Set D} {y : D}
    (h : ∀ a ∈ s, ∃ b ∈ Submonoid.closure s, y * a = b * y)
    {x : D} (hx : x ∈ Submonoid.closure s) :
    ∃ b ∈ Submonoid.closure s, y * x = b * y := by
  induction hx using Submonoid.closure_induction with
  | mem a ha => exact h a ha
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu, eu⟩ := ha
    obtain ⟨v, hv, ev⟩ := hb
    exact ⟨u*v, mul_mem hu hv, by rw [← mul_assoc, eu, mul_assoc, ev, mul_assoc]⟩

/-- Adjoining a finite-order element which moves past each generator preserves
finiteness of the multiplicative monoid. -/
lemma extendFinite {s : Set D} {y : D}
    (hs : (Submonoid.closure s : Set D).Finite) (hy : IsOfFinOrder y)
    (h : ∀ a ∈ s, ∃ b ∈ Submonoid.closure s, y * a = b * y) :
    (Submonoid.closure (insert y s) : Set D).Finite := by
  refine (Set.Finite.image2 (· * ·) hs hy.finite_powers).subset ?_
  intro x hx
  change x ∈ Submonoid.closure (insert y s) at hx
  induction hx using Submonoid.closure_induction_left with
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_mul _⟩
  | mul_left a ha z _ ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := ih
    rcases ha with rfl | ha
    · obtain ⟨w, hw, ew⟩ := moveAcross h hu
      exact ⟨w, hw, a*v, mul_mem (Submonoid.mem_powers _) hv,
        by rw [← mul_assoc, ew, mul_assoc]⟩
    · exact ⟨a*u, mul_mem (Submonoid.subset_closure ha) hu, v, hv, mul_assoc _ _ _⟩

lemma commutingFinite (s : Finset D)
    (tors : ∀ x ∈ s, IsOfFinOrder x)
    (comm : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    (Submonoid.closure (s : Set D) : Set D).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [coe_insert]
    have sub : ∀ x ∈ s, x ∈ insert a s := fun x hx => mem_insert_of_mem hx
    have ha := mem_insert_self a s
    refine extendFinite (ih (fun x hx => tors x (sub x hx))
      (fun x hx y hy => comm x (sub x hx) y (sub y hy))) (tors a ha) ?_
    exact fun x hx => ⟨x, Submonoid.subset_closure hx, (comm a ha x (sub x hx)).eq⟩

end

section

variable {D : Type} [DivisionRing D]

/-- A finite order remains nonzero in the ambient division ring. -/
lemma periodNonzero (p : ℕ) [Fact p.Prime] [CharP D p] {a : D}
    (ha : IsOfFinOrder a) : (orderOf a : D) ≠ 0 := by
  intro e
  have hp := (Fact.out : p.Prime)
  have hd := (CharP.cast_eq_zero_iff D p _).mp e
  have hs := ha.orderOf_pos
  have h := Nat.div_mul_cancel hd
  have hl : orderOf a / p ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact hs.ne h
  apply pow_ne_one_of_lt_orderOf hl (Nat.div_lt_self hs hp.one_lt) (x := a)
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := p)
  rw [sub_pow_char_of_commute p (Commute.one_right _), ← pow_mul, h,
    pow_orderOf_eq_one, one_pow, sub_self]

lemma shiftSum (f : ℕ → D) (m : ℕ) (hf : f m = f 0) :
    (∑ i ∈ range m, f (i+1)) = ∑ i ∈ range m, f i := by
  apply add_right_cancel (b := f 0)
  rw [← sum_range_succ', sum_range_succ, hf]

/-- Each of the cyclic sums intertwines right multiplication by a with
left multiplication by a power of a. -/
lemma intertwines {a : D} (ha : IsOfFinOrder a) (b : D) (j : ℕ) :
    let z := ∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i
    z * a = a ^ j * z := by
  have an : a ≠ 0 := (pow_ne_zero_iff ha.orderOf_pos.ne').mp
    (by rw [pow_orderOf_eq_one]; exact one_ne_zero)
  let f := fun i : ℕ => (a ^ j) ^ i * b * a⁻¹ ^ i
  have hf : f (orderOf a) = f 0 := by
    dsimp [f]
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, inv_pow, pow_orderOf_eq_one]
    simp
  change (∑ i ∈ range (orderOf a), f i) * a = a ^ j * ∑ i ∈ range (orderOf a), f i
  conv_lhs => rw [← shiftSum f _ hf]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp [f]
  rw [pow_succ' (a ^ j), pow_succ (a⁻¹)]
  simp only [mul_assoc, inv_mul_cancel₀ an, mul_one]

end

section

variable {D : Type} [DivisionRing D]

/-- A finite multiplicative monoid spans a finite ring in positive characteristic. -/
lemma closureFinite (p : ℕ) [Fact p.Prime] [CharP D p] {s : Set D}
    (h : (Submonoid.closure s : Set D).Finite) : (Subring.closure s : Set D).Finite := by
  let _ := ZMod.algebra D p
  let A := Algebra.adjoin (ZMod p) s
  have hf : Finite A.toSubmodule := by
    dsimp [A]
    rw [Algebra.adjoin_eq_span]
    have := Module.Finite.span_of_finite (ZMod p) h
    exact Module.finite_of_finite (ZMod p)
  have ht : (A.toSubring : Set D).Finite := Set.finite_coe_iff.mp hf
  exact ht.subset (show Subring.closure s ≤ A.toSubring from
    Subring.closure_le.mpr (fun _ hx => Algebra.subset_adjoin hx))

lemma normalizingCommutes (p : ℕ) [Fact p.Prime] [CharP D p] {a z : D}
    (ha : IsOfFinOrder a) (hz : IsOfFinOrder z) (j : ℕ) (he : z * a = a ^ j * z) :
    Commute a z := by
  have hf : (Submonoid.closure ({a} : Set D) : Set D).Finite := by
    refine ha.finite_powers.subset (show Submonoid.closure {a} ≤ Submonoid.powers a from ?_)
    exact Submonoid.closure_le.mpr (Set.singleton_subset_iff.mpr (Submonoid.mem_powers _))
  have hh : (Submonoid.closure ({z, a} : Set D) : Set D).Finite := by
    refine extendFinite hf hz ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨a ^ j, pow_mem (Submonoid.subset_closure (Set.mem_singleton a)) _, he⟩
  let R := Subring.closure ({z, a} : Set D)
  have : Finite R := Set.finite_coe_iff.mpr (closureFinite p hh)
  let x : R := ⟨a, Subring.subset_closure (by simp)⟩
  let y : R := ⟨z, Subring.subset_closure (by simp)⟩
  exact congrArg Subtype.val ((Finite.isDomain_to_isField R).mul_comm x y)

/-- Orthogonality for powers of one element, with no commutativity
assumption on the ambient ring. -/
lemma orthogonality {a : D} {i : ℕ} (hi : i < orderOf a) (hne : i ≠ 0) :
    ∑ j ∈ range (orderOf a), (a ^ j) ^ i = 0 := by
  have h : ∀ j : ℕ, (a ^ j) ^ i = (a ^ i) ^ j := fun j => by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [h]
  have hg := geom_sum_mul (a ^ i) (orderOf a)
  rw [← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (pow_ne_one_of_lt_orderOf hne hi))

/-- Summing all components recovers the original element up to a scalar. -/
lemma reassemble {a : D} (ha : IsOfFinOrder a) (b : D) :
    (∑ j ∈ range (orderOf a),
      ∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i) = (orderOf a : D) * b := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single 0]
  · simp
  · intro i hi hne
    rw [orthogonality (mem_range.mp hi) hne, zero_mul, zero_mul]
  · exact fun h => (h (mem_range.mpr ha.orderOf_pos)).elim

end

variable {D : Type} [DivisionRing D]

/-- A finite test for commutation. Only the nonzero components have to be
of finite order. No bound on the orders is required. -/
lemma cyclicTest (p : ℕ) [Fact p.Prime] [CharP D p] {a : D}
    (ha : IsOfFinOrder a) (b : D)
    (h : ∀ j < orderOf a,
      let z := ∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i
      z ≠ 0 → IsOfFinOrder z) :
    Commute a b := by
  have hc : Commute a (∑ j ∈ range (orderOf a),
      ∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i) := by
    refine Commute.sum_right _ _ _ fun j hj => ?_
    by_cases hz : (∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i) = 0
    · rw [hz]
      exact Commute.zero_right _
    · exact normalizingCommutes p ha (h j (mem_range.mp hj) hz) j (intertwines ha b j)
  rw [reassemble ha b] at hc
  have e := hc.eq
  rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, mul_assoc] at e
  exact mul_left_cancel₀ (periodNonzero p ha) e

/-- Thus the positive-characteristic case is finite once one generating set
passes the cyclic tests on its ordered pairs. -/
lemma finiteOfTests (p : ℕ) [Fact p.Prime] [CharP D p] (s : Finset D)
    (gen : Algebra.adjoin ℤ (s : Set D) = ⊤) (tors : ∀ a ∈ s, IsOfFinOrder a)
    (check : ∀ a ∈ s, ∀ b ∈ s, ∀ j < orderOf a,
      let z := ∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i
      z ≠ 0 → IsOfFinOrder z) :
    Finite D := by
  have hfin := closureFinite p (commutingFinite s tors
    (fun a ha b hb => cyclicTest p (tors a ha) b (check a ha b hb)))
  rw [Algebra.adjoin_int] at gen
  have hall : (Set.univ : Set D).Finite := hfin.subset fun x _ => by
    change x ∈ subalgebraOfSubring (Subring.closure (s : Set D))
    rw [gen]
    trivial
  exact Set.finite_univ_iff.mp hall

/-- Exclude characteristic zero. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D], Algebra.FiniteType ℤ D →
    ∃ p : ℕ, p.Prime ∧ CharP D p

/-- In positive characteristic, find a finite generating set consisting
of elements of finite multiplicative order. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] (p : ℕ) [Fact p.Prime] [CharP D p],
    Algebra.FiniteType ℤ D →
    ∃ s : Finset D, Algebra.adjoin ℤ (s : Set D) = ⊤ ∧ ∀ a ∈ s, IsOfFinOrder a

/-- For a pair of finite-order elements, rule out a cyclic sum of infinite
multiplicative order among the nonzero components. -/
def H3 : Prop :=
  ∀ (D : Type) [DivisionRing D] (p : ℕ) [Fact p.Prime] [CharP D p],
    Algebra.FiniteType ℤ D →
    ∀ a b : D, IsOfFinOrder a → IsOfFinOrder b → ∀ j < orderOf a,
      let z := ∑ i ∈ range (orderOf a), (a ^ j) ^ i * b * a⁻¹ ^ i
      z ≠ 0 → IsOfFinOrder z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_277642.main := by
  intro pos generators components D _ fg
  obtain ⟨p, hp, hc⟩ := pos D fg
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, gen, tors⟩ := generators D p fg
  exact finiteOfTests p s gen tors
    (fun a ha b hb => components D p fg a b (tors a ha) (tors b hb))

end OMA.R_mo_277642_R2
