import OMAReductions.R_Erdos979_erdos_979_R1_H3_R3

-- Reduction Erdos979.erdos_979.R1.H3.R3.H2.R1 of step Erdos979.erdos_979.R1.H3.R3.H2
-- Credit: @kumagi

/-!
# A binary matrix test for sums of prime powers

An entry tests membership in a sumset of two fewer terms.
It does not count completions. Row and column labels can repeat across
sides, as both chosen primes are used even if equal. At the least arity with unbounded
transversal number one can even realize every identity matrix.
Conversely it suffices to find nonsingular matrices over the two-element field.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H3_R3_H2_R1

open Finset
open scoped Classical

/-- Below the first successful length the whole prime support is uniformly
bounded, even as the target sum varies. -/
def H1 : Prop := ∀ (k j : ℕ), 0 < k → 1 ≤ j →
    let large := fun j : ℕ => ∀ B : ℕ, ∃ n : ℕ, ∀ S : Finset ℕ, S.card ≤ B →
      ∃ P : Multiset ℕ, P.card = j ∧ (∀ p ∈ P, Nat.Prime p) ∧
        (P.map (· ^ k)).sum = n ∧ ∀ p ∈ P, p ∉ S
    (∀ l, 2 ≤ l → l ≤ j → ¬ large l) →
    ∃ D : ℕ, ∀ n : ℕ, ∃ S : Finset ℕ, #S ≤ D ∧
      ∀ P : Multiset ℕ, P.card = j → (∀ p ∈ P, Nat.Prime p) →
        (P.map (· ^ k)).sum = n → ∀ p ∈ P, p ∈ S

/-- No forbidden sets and no multiplicity weights. The two prime variables
may coincide, as allowed in the original problem. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ t : ℕ, t + 2 ≤ k ∧
    let R := fun (n p q : ℕ) => Nat.Prime p ∧ Nat.Prime q ∧
      ∃ P : Multiset ℕ, P.card = t ∧ (∀ a ∈ P, Nat.Prime a) ∧
        p^k + q^k + (P.map (· ^ k)).sum = n
    ∀ m : ℕ, ∃ (n : ℕ) (x y : Fin m → ℕ),
      (Matrix.of fun i j => if R n (x i) (y j) then (1 : ZMod 2) else 0).det ≠ 0

theorem support_bound : H1 := by
  intro k j hk hj large
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    refine ⟨1, fun n => ?_⟩
    by_cases h : ∃ p : ℕ, p^k = n
    · obtain ⟨p,hp⟩ := h
      refine ⟨{p}, by simp, ?_⟩
      intro P hc _ he q hq
      obtain ⟨r,rfl⟩ := Multiset.card_eq_one.mp hc
      simp only [Multiset.map_singleton, Multiset.sum_singleton] at he
      have eq := Nat.pow_left_injective hk.ne' (he.trans hp.symm)
      simpa [eq] using hq
    · refine ⟨∅, by simp, ?_⟩
      intro P hc _ he
      obtain ⟨r,rfl⟩ := Multiset.card_eq_one.mp hc
      exact (h ⟨r, by simpa using he⟩).elim
  | succ j hj ih =>
    intro fail
    obtain ⟨D,hD⟩ := ih fun l hl hl' => fail l hl (by omega)
    have hit := fail (j+1) (by omega) le_rfl
    unfold large at hit
    push Not at hit
    obtain ⟨B,hB⟩ := hit
    refine ⟨B+B*D, fun n => ?_⟩
    obtain ⟨S,hs,meet⟩ := hB n
    choose T size cover using hD
    let f (r : ℕ) := T (n - r^k)
    refine ⟨S ∪ S.biUnion f, ?_, ?_⟩
    · exact (card_union_le _ _).trans (Nat.add_le_add hs
        ((card_biUnion_le_card_mul S f D fun r _ => size _).trans (Nat.mul_le_mul_right _ hs)))
    intro P hc prime he q hq
    obtain ⟨r, hr, rs⟩ := meet P hc prime he
    by_cases h : q = r
    · exact mem_union_left _ (h.symm ▸ rs)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨r,rs,?_⟩
    have eq : (P.erase r |>.map (· ^ k)).sum = n - r^k := by
      have add : r^k + ((P.erase r).map (· ^ k)).sum = n := by
        simpa only [Multiset.map_cons, Multiset.sum_cons] using
          congrArg (fun Q : Multiset ℕ => (Q.map (· ^ k)).sum) (Multiset.cons_erase hr) |>.trans he
      omega
    exact cover _ (P.erase r) (by rw [Multiset.card_erase_of_mem hr, hc]; rfl)
      (fun p hp => prime p (Multiset.mem_of_mem_erase hp)) eq q
        ((Multiset.mem_erase_of_ne h).mpr hq)

private lemma many_rows {m : ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R] (x y : Fin m → ℕ)
    (h : (Matrix.of fun i j => if R (x i) (y j) then (1 : ZMod 2) else 0).det ≠ 0)
    (S : Finset ℕ) (cover : ∀ p q, R p q → p ∈ S) : m ≤ #S := by
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext a; simp [eq]))
  have sub : univ.image x ⊆ S := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    by_contra hn
    apply h
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have bad : ¬ R (x i) (y j) := fun e => hn (cover _ _ e)
    simp [bad]
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1_H3_R3.H2 := by
  intro bound matrices k hk
  obtain ⟨t, ht, det⟩ := matrices k hk
  let R := fun (n p q : ℕ) => Nat.Prime p ∧ Nat.Prime q ∧
      ∃ P : Multiset ℕ, P.card = t ∧ (∀ a ∈ P, Nat.Prime a) ∧
        p^k + q^k + (P.map (· ^ k)).sum = n
  change ∀ m : ℕ, ∃ (n : ℕ) (x y : Fin m → ℕ),
    (Matrix.of fun i j => if R n (x i) (y j) then (1 : ZMod 2) else 0).det ≠ 0 at det
  by_contra! fail
  obtain ⟨D,hD⟩ := bound k (t+2) (by omega) (by omega)
    (fun j hj le => by
      intro h
      obtain ⟨B,hB⟩ := fail j hj (by omega)
      obtain ⟨n,hn⟩ := h B
      obtain ⟨S,hs,hit⟩ := hB n
      obtain ⟨P,hp,pr,eq,avoid⟩ := hn S hs
      obtain ⟨p,a,b⟩ := hit P hp pr eq
      exact avoid p a b)
  obtain ⟨n,x,y,ne⟩ := det (D+1)
  obtain ⟨S,hs,cover⟩ := hD n
  refine (Nat.not_succ_le_self D) ((many_rows (R n) x y ne S ?_).trans hs)
  rintro p q ⟨hp,hq,P,hc,hprime,eq⟩
  refine cover (p ::ₘ q ::ₘ P) (by simp [hc]) ?_ ?_ p (by simp)
  · simpa [hp,hq] using hprime
  · simpa [add_assoc] using eq

/-- Greedily extend an identity submatrix. Each previous row and column
costs at most D forbidden labels. The sum n stays fixed throughout. -/
theorem induced {D : ℕ} (R : ℕ → ℕ → Prop) (sym : ∀ p q, R p q → R q p)
    (deg : ∀ p, ∃ S : Finset ℕ, #S ≤ D ∧ ∀ q, R p q → q ∈ S)
    (m : ℕ) (A : Finset ℕ)
    (fresh : ∀ S : Finset ℕ, #S ≤ #A + m*(D+D) → ∃ p q, R p q ∧ p ∉ S ∧ q ∉ S) :
    ∃ x y : Fin m → ℕ, (∀ i, x i ∉ A ∧ y i ∉ A) ∧
      ∀ i j, R (x i) (y j) ↔ i = j := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x,y,out,diag⟩ := ih fun S h => fresh S (h.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _))
    choose B size cover using deg
    let C (i : Fin m) := B (x i) ∪ B (y i)
    have cost : #(univ.biUnion C) ≤ m * (D+D) := by
      have b (i : Fin m) (_ : i ∈ univ) : #(C i) ≤ D+D :=
        (card_union_le _ _).trans (Nat.add_le_add (size _) (size _))
      simpa using card_biUnion_le_card_mul univ C (D+D) b
    obtain ⟨p,q,edge,left,right⟩ := fresh (A ∪ univ.biUnion C) (by
      have h := card_union_le A (univ.biUnion C)
      rw [Nat.succ_mul]
      omega)
    have l (i : Fin m) : ¬ R p (y i) := fun h => left (mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_univ i, mem_union_right _ (cover _ _ (sym _ _ h))⟩))
    have r (i : Fin m) : ¬ R (x i) q := fun h => right (mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_univ i, mem_union_left _ (cover _ _ h)⟩))
    refine ⟨Fin.cons p x, Fin.cons q y, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using (show p ∉ A ∧ q ∉ A from
          ⟨fun h => left (mem_union_left _ h), fun h => right (mem_union_left _ h)⟩)
      | succ i => simpa using out i
    · intro i j
      have no (a : Fin m) : (0 : Fin (m+1)) ≠ a.succ := (Fin.succ_ne_zero _).symm
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [edge, l, r, diag, no]

private lemma split_one {P : Multiset ℕ} (h : P ≠ 0) : ∃ p Q, P = p ::ₘ Q := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
  exact ⟨p, P.erase p, (Multiset.cons_erase hp).symm⟩

/-- At the first successful length there are identity matrices of every
order, even after deleting any prescribed finite list of primes. -/
theorem identity_minors (h : OMA.R_Erdos979_erdos_979_R1_H3_R3.H2) (k : ℕ) (hk : 4 ≤ k) :
    ∃ t : ℕ, t + 2 ≤ k ∧
    let R := fun (n p q : ℕ) => Nat.Prime p ∧ Nat.Prime q ∧
      ∃ P : Multiset ℕ, P.card = t ∧ (∀ a ∈ P, Nat.Prime a) ∧
        p^k + q^k + (P.map (· ^ k)).sum = n
    ∃ D : ℕ, (∀ n p, ∃ S : Finset ℕ, #S ≤ D ∧ ∀ q, R n p q → q ∈ S) ∧
      ∀ m : ℕ, ∀ A : Finset ℕ, ∃ (n : ℕ) (x y : Fin m → ℕ),
        (∀ i, x i ∉ A ∧ y i ∉ A) ∧ ∀ i j, R n (x i) (y j) ↔ i = j := by
  let large := fun j : ℕ => ∀ B : ℕ, ∃ n : ℕ, ∀ S : Finset ℕ, S.card ≤ B →
      ∃ P : Multiset ℕ, P.card = j ∧ (∀ p ∈ P, Nat.Prime p) ∧
        (P.map (· ^ k)).sum = n ∧ ∀ p ∈ P, p ∉ S
  have exists_t : ∃ t : ℕ, t+2 ≤ k ∧ large (t+2) := by
    obtain ⟨j,hj,le,good⟩ := h k hk
    refine ⟨j-2, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hj]
  let t := Nat.find exists_t
  obtain ⟨le, good⟩ := (show t+2 ≤ k ∧ large (t+2) from Nat.find_spec exists_t)
  have small (j : ℕ) (hj : 2 ≤ j) (hi : j ≤ t+1) : ¬ large j := by
    intro g
    apply Nat.find_min exists_t (show j-2 < t by omega)
    rw [Nat.sub_add_cancel hj]
    exact ⟨by omega, g⟩
  obtain ⟨D, supports⟩ := support_bound k (t+1) (by omega) (by omega) small
  refine ⟨t, le, ?_⟩
  intro R
  have deg (n p : ℕ) : ∃ S : Finset ℕ, #S ≤ D ∧ ∀ q, R n p q → q ∈ S := by
    obtain ⟨S,hs,cov⟩ := supports (n-p^k)
    refine ⟨S,hs,?_⟩
    rintro q ⟨_,hq,P,size,pr,eq⟩
    refine cov (q ::ₘ P) (by simp [size]) ?_ ?_ q (by simp)
    · simpa [hq] using pr
    · rw [Multiset.map_cons, Multiset.sum_cons]
      omega
  refine ⟨D, deg, fun m A => ?_⟩
  obtain ⟨n, hn⟩ := good (#A + m*(D+D))
  refine ⟨n, induced (R n) ?_ (deg n) m A ?_⟩
  · rintro p q ⟨hp,hq,P,size,pr,eq⟩
    exact ⟨hq,hp,P,size,pr,by rwa [add_comm (q^k)]⟩
  · intro S hs
    obtain ⟨P,size,pr,eq,avoid⟩ := hn S hs
    obtain ⟨p,Q,rfl⟩ := split_one
      (show P ≠ 0 by intro e; simp [e] at size)
    rw [Multiset.card_cons] at size
    obtain ⟨q,T,rfl⟩ := split_one
      (show Q ≠ 0 by intro e; simp [e] at size)
    have hp : p ∈ p ::ₘ q ::ₘ T := by simp
    have hq : q ∈ p ::ₘ q ::ₘ T := by simp
    refine ⟨p,q, ⟨pr _ hp, pr _ hq, T, by simpa using size,
      fun a ha => pr _ (by simp [ha]), ?_⟩, avoid _ hp, avoid _ hq⟩
    simpa [add_assoc] using eq

theorem criterion : OMA.R_Erdos979_erdos_979_R1_H3_R3.H2 ↔ H2 := by
  refine ⟨?_, main support_bound⟩
  intro h k hk
  obtain ⟨t,le,_,_,all⟩ := identity_minors h k hk
  refine ⟨t,le,?_⟩
  intro R m
  obtain ⟨n,x,y,_,diag⟩ := all m ∅
  change ∀ i j, R n (x i) (y j) ↔ i = j at diag
  refine ⟨n,x,y,?_⟩
  have e : (Matrix.of fun i j => if R n (x i) (y j) then (1 : ZMod 2) else 0) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, diag]
  rw [e, Matrix.det_one]
  exact one_ne_zero

end OMA.R_Erdos979_erdos_979_R1_H3_R3_H2_R1
