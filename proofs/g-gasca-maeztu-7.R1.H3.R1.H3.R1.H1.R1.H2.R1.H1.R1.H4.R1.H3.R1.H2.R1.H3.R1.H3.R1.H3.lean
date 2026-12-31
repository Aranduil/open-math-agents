import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402613
-- Credit: @drdedge for the reduction, @thatoneguy006 for the original statement.

/-!
Pick one diagonal representative per sum. If there are at most ten other
marked cells, their equations and three anchors give at most thirteen
homogeneous constraints on fourteen coordinates.

Maximize the number of these rows in a nonsingular completion by small
rows. The cofactor vector of a spare row annihilates all constraints.
Each cofactor is bounded by 2^13. Indeed one can split each of thirteen
rows into at most two incidence rows, and incidence matrices have
determinant 0 or ±1. Translating this vector into the box contradicts
rigidity, including when several diagonal sums agree.
-/

open Finset Matrix
open scoped Classical

namespace GridBound

abbrev Idx := Fin 7 ⊕ Fin 7
abbrev Row := Idx → ℤ
def atom (v : Row) : Prop :=
  (∃ i : Idx, v = Pi.single i 1) ∨ (∃ i j : Idx, v = Pi.single i 1 - Pi.single j 1)
def small (v : Row) : Prop :=
  atom v ∨ ∃ x y : Row, atom x ∧ atom y ∧ v = x + y

-- If a coordinate difference is a multiple of d, dividing the two
-- coordinates separately gives exactly the quotient of their difference.
private theorem atom_ediv {v : Row} (hv : atom v) (x : Row) {d t : ℤ}
    (hd : d ≠ 0) (e : v ⬝ᵥ x = d * t) :
    v ⬝ᵥ (fun i => x i / d) = t := by
  rcases hv with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · simp only [single_dotProduct, one_mul] at e ⊢
    rw [e, Int.mul_ediv_cancel_left _ hd]
  · simp only [sub_dotProduct, single_dotProduct, one_mul] at e ⊢
    apply Int.sub_eq_iff_eq_add.mpr
    rw [Int.sub_eq_iff_eq_add.mp e, Int.mul_add_ediv_left _ _ hd]

-- Apply this observation to every entry of A times its adjugate.
-- Entrywise integer division then gives an integer right inverse.
theorem atom_det (A : Matrix Idx Idx ℤ) (h : ∀ i, atom (A i)) : |A.det| ≤ 1 := by
  by_cases hd : A.det = 0
  · simp [hd]
  let B : Matrix Idx Idx ℤ := Matrix.of fun i j => A.adjugate i j / A.det
  have inv : A * B = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply']
    refine atom_ediv (h i) (fun k => A.adjugate k j) hd ?_
    change (A * A.adjugate) i j = _
    rw [Matrix.mul_adjugate, Matrix.smul_apply, smul_eq_mul]
  apply Int.le_of_dvd (by decide)
  refine ⟨|B.det|, ?_⟩
  rw [← abs_mul, ← Matrix.det_mul, inv, Matrix.det_one, abs_one]

-- Expanding each row that is a sum of two incidence rows costs a
-- factor of two. In a cofactor at most thirteen rows can incur it.
set_option maxHeartbeats 850000 in
private theorem det_bound (S : Finset Idx) (A : Matrix Idx Idx ℤ)
    (hs : ∀ i, small (A i)) (ha : ∀ i, i ∉ S → atom (A i)) :
    |A.det| ≤ (2 : ℤ) ^ S.card := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    rw [card_empty, pow_zero]
    exact atom_det A fun i => ha i (notMem_empty i)
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj, pow_succ]
    have rest (i : Idx) (ne : i ≠ j) (hi : i ∉ S) : atom (A i) :=
      ha i (fun h => (mem_insert.mp h).elim ne hi)
    have aux (r : Row) (hr : atom r) :
        |(A.updateRow j r).det| ≤ (2 : ℤ) ^ S.card := by
      apply ih
      · intro i
        by_cases eq : i = j
        · subst i
          rw [updateRow_self]
          exact Or.inl hr
        rw [updateRow_ne eq]
        exact hs i
      · intro i hi
        by_cases eq : i = j
        · subst i
          rw [updateRow_self]
          exact hr
        rw [updateRow_ne eq]
        exact rest i eq hi
    rcases hs j with h | ⟨x,y,hx,hy,e⟩
    · have low := aux (A j) h
      rw [updateRow_eq_self] at low
      linarith only [low, abs_nonneg A.det]
    · have eq : A.det = (A.updateRow j x).det + (A.updateRow j y).det := by
        rw [← det_updateRow_add, ← e, updateRow_eq_self]
      rw [eq]
      exact (abs_add_le _ _).trans (by linarith only [aux x hx, aux y hy])

theorem adj_bound (A : Matrix Idx Idx ℤ) (h : ∀ i, small (A i)) (i j : Idx) :
    |A.adjugate i j| ≤ 15625 := by
  rw [Matrix.adjugate_apply]
  apply le_trans (b := (2 : ℤ) ^ (univ.erase j : Finset Idx).card)
  · apply det_bound
    · intro k
      by_cases eq : k = j
      · subst k
        rw [updateRow_self]
        exact Or.inl (Or.inl ⟨i,rfl⟩)
      rw [updateRow_ne eq]
      exact h k
    · intro k off
      have eq : k = j :=
        Classical.byContradiction fun ne => off (mem_erase.mpr ⟨ne,mem_univ _⟩)
      subst k
      rw [updateRow_self]
      exact Or.inl ⟨i,rfl⟩
  · rw [card_erase_of_mem (mem_univ j), card_univ]
    norm_num [Idx]

set_option maxHeartbeats 850000 in
/-- Complete as many prescribed rows as possible to a nonsingular small matrix.
The cofactor vector of a remaining row then annihilates every prescribed row. -/
theorem bounded_kernel (S : Finset Row) (hs : S.card ≤ 13) (hsmall : ∀ v ∈ S, small v) :
    ∃ z : Row, z ≠ 0 ∧ (∀ i, |z i| ≤ 15625) ∧ ∀ v ∈ S, v ⬝ᵥ z = 0 := by
  let choices := (univ : Finset (Finset Idx)).filter fun t =>
    ∃ A : Matrix Idx Idx ℤ, A.det ≠ 0 ∧ (∀ i, small (A i)) ∧ ∀ i ∈ t, A i ∈ S
  have hstart : choices.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, ?_, ?_, ?_⟩⟩
    · rw [Matrix.det_one]
      exact one_ne_zero
    · intro i
      exact Or.inl (Or.inl ⟨i, funext fun _ => Matrix.one_eq_pi_single⟩)
    · intro i hi
      exact (Finset.notMem_empty i hi).elim
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image choices Finset.card hstart
  obtain ⟨A, hdet, hA, htS⟩ := (Finset.mem_filter.mp ht).2
  have htcard : t.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun i : Idx => A i) (fun i hi => htS i hi) ?_
    intro i _ k _ he
    apply Classical.byContradiction
    intro hik
    exact hdet (Matrix.det_zero_of_row_eq (M := A) hik he)
  have hlt : t.card < (univ : Finset Idx).card := by
    have hcard : (univ : Finset Idx).card = 14 := by simp [Idx]
    rw [hcard]
    exact Nat.lt_succ_of_le (Nat.le_trans htcard hs)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let z : Row := fun i => A.adjugate i j
  have expand (v : Row) : v ⬝ᵥ z = (A.updateRow j v).det := by
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
        ← Matrix.adjugate_transpose]
    exact dotProduct_comm v z
  refine ⟨z, ?_, fun i => adj_bound A hA i j, ?_⟩
  · intro hz
    have h := expand (A j)
    rw [Matrix.updateRow_eq_self, hz, dotProduct_zero] at h
    exact hdet h.symm
  · intro v hv
    rw [expand]
    apply Classical.byContradiction
    intro hn
    have hnew : insert j t ∈ choices := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.updateRow j v, hn, ?_, ?_⟩
      · intro i
        by_cases hij : i = j
        · rw [hij, Matrix.updateRow_self]
          exact hsmall v hv
        · rw [Matrix.updateRow_ne hij]
          exact hA i
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · rw [Matrix.updateRow_self]
          exact hv
        · have hij : i ≠ j := fun e => hj (e ▸ hit)
          rw [Matrix.updateRow_ne hij]
          exact htS i hit
    have hle := hmax _ hnew
    rw [Finset.card_insert_of_notMem hj] at hle
    exact Nat.not_succ_le_self _ hle

set_option maxHeartbeats 850000 in
/-- Use one diagonal representative per sum. Each other marked cell contributes
one equation, and three more rows fix the origins and equate X coordinates a and b. -/
theorem represent (X Y : Fin 7 → ℚ) (a b : Fin 7)
    (low : ((univ : Finset (Fin 7 × Fin 7)).filter fun e =>
      ∃ z, X e.1 + Y e.2 = X z + Y z).card < 11 + (univ.image fun n => X n + Y n).card) :
    ∃ S : Finset Row, S.card ≤ 13 ∧ (∀ v ∈ S, small v) ∧
      ∀ z : Row, (∀ v ∈ S, v ⬝ᵥ z = 0) →
        z (.inl a) = 0 ∧ z (.inr a) = 0 ∧ z (.inl a) = z (.inl b) ∧
        ∀ i j k, X i + Y j = X k + Y k →
          z (.inl i) + z (.inr j) = z (.inl k) + z (.inr k) := by
  let total : Fin 7 × Fin 7 → ℚ := fun p => X p.1 + Y p.2
  let diagonal : Fin 7 → ℚ := fun k => X k + Y k
  let sums := univ.image diagonal
  let cells := (univ : Finset (Fin 7 × Fin 7)).filter fun p => ∃ k, total p = diagonal k
  change cells.card < 11 + sums.card at low
  let rep : ℚ → Fin 7 := fun s => if h : ∃ k, diagonal k = s then h.choose else 0
  let mark : ℚ → Fin 7 × Fin 7 := fun s => (rep s, rep s)
  have mark_sum (s : ℚ) (hs : s ∈ sums) : total (mark s) = s := by
    obtain ⟨k, _, hk⟩ := mem_image.mp hs
    have hex : ∃ j, diagonal j = s := ⟨k, hk⟩
    change diagonal (rep s) = s
    simp only [rep, dif_pos hex, hex.choose_spec]
  let chosen := sums.image mark
  have inside : chosen ⊆ cells := by
    intro p hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _, rep s, rfl⟩
  have size : chosen.card = sums.card := by
    apply card_image_of_injOn
    intro s hs t ht he
    exact (mark_sum s hs).symm.trans ((congrArg total he).trans (mark_sum t ht))
  have few : (cells \ chosen).card ≤ 10 := by
    rw [card_sdiff_of_subset inside, size]
    omega
  let unitRow : Idx → Row := fun i => Pi.single i 1
  let anchors : Finset Row :=
    {unitRow (.inl a), unitRow (.inr a), unitRow (.inl a) - unitRow (.inl b)}
  let row : Fin 7 × Fin 7 → Row := fun p =>
    (unitRow (.inl p.1) - unitRow (.inl (rep (total p)))) +
    (unitRow (.inr p.2) - unitRow (.inr (rep (total p))))
  refine ⟨anchors ∪ (cells \ chosen).image row, ?_, ?_, ?_⟩
  · have hA : anchors.card ≤ 3 := card_le_three
    have hR : ((cells \ chosen).image row).card ≤ 10 := Nat.le_trans card_image_le few
    exact Nat.le_trans (card_union_le _ _) (Nat.add_le_add hA hR)
  · intro v hv
    rcases mem_union.mp hv with h | h
    · simp only [anchors, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨.inl a, rfl⟩)
      · exact Or.inl (Or.inl ⟨.inr a, rfl⟩)
      · exact Or.inl (Or.inr ⟨.inl a, .inl b, rfl⟩)
    · obtain ⟨p, _, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨_, _, Or.inr ⟨.inl p.1, .inl (rep (total p)), rfl⟩,
        Or.inr ⟨.inr p.2, .inr (rep (total p)), rfl⟩, rfl⟩
  · intro z hz
    have fixed (v : Row) (hv : v ∈ anchors) : v ⬝ᵥ z = 0 :=
      hz v (mem_union.mpr (Or.inl hv))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [unitRow, single_one_dotProduct] using
        fixed (unitRow (.inl a)) (by simp [anchors])
    · simpa only [unitRow, single_one_dotProduct] using
        fixed (unitRow (.inr a)) (by simp [anchors])
    · have h := fixed (unitRow (.inl a) - unitRow (.inl b)) (by simp [anchors])
      simp only [unitRow, sub_dotProduct, single_one_dotProduct] at h
      exact Int.sub_eq_zero.mp h
    · have agree (p : Fin 7 × Fin 7) (hp : p ∈ cells) :
          z (.inl p.1) + z (.inr p.2) =
            z (.inl (rep (total p))) + z (.inr (rep (total p))) := by
        by_cases h : p ∈ chosen
        · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
          exact congrArg (fun t => z (.inl (rep t)) + z (.inr (rep t))) (mark_sum s hs).symm
        · have hm := mem_image_of_mem row (mem_sdiff.mpr ⟨hp, h⟩)
          have he := hz (row p) (mem_union.mpr (Or.inr hm))
          simp only [row, unitRow, add_dotProduct, sub_dotProduct, single_one_dotProduct] at he
          omega
      intro i j k h
      have left := agree (i, j) (mem_filter.mpr ⟨mem_univ _, k, h⟩)
      have right := agree (k, k) (mem_filter.mpr ⟨mem_univ _, k, rfl⟩)
      rw [show total (i, j) = total (k, k) from h] at left
      exact left.trans right.symm

-- Translate the integral solution into the prescribed finite box.
private def encode (z : Row) (hz : ∀ i, |z i| ≤ 15625) (i : Idx) : Fin (2*5^6+1) :=
  ⟨(z i + 15625).toNat, by
    have up := (abs_le.mp (hz i)).2
    change (z i + 15625).toNat < 31251
    omega⟩

private theorem encode_val (z : Row) (hz : ∀ i, |z i| ≤ 15625) (i : Idx) :
    ((encode z hz i).val : ℤ) = z i + 15625 := by
  have lo := (abs_le.mp (hz i)).1
  exact Int.toNat_of_nonneg (by omega)

private theorem encode_eq (z : Row) (hz : ∀ i, |z i| ≤ 15625) (i j : Idx) :
    encode z hz i = encode z hz j ↔ z i = z j := by
  rw [Fin.ext_iff, ← Int.natCast_inj, encode_val, encode_val, add_left_inj]

end GridBound
open GridBound

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro X Y a b rigid
  apply le_of_not_gt
  intro low
  obtain ⟨S,hs,hsmall,reprS⟩ := represent X Y a b low
  obtain ⟨z,ne,hz,kill⟩ := bounded_kernel S hs hsmall
  obtain ⟨za,zb,tie,sums⟩ := reprS z kill
  let A := fun i : Fin 7 => encode z hz (.inl i)
  let B := fun i : Fin 7 => encode z hz (.inr i)
  have preserve (i j k : Fin 7) (h : X i + Y j = X k + Y k) :
      ((A i).val : ℚ) + (B j).val = (A k).val + (B k).val := by
    have e : ((A i).val : ℤ) + ((B j).val : ℤ) =
        ((A k).val : ℤ) + ((B k).val : ℤ) := by
      unfold A B
      simp only [encode_val]
      linarith only [sums i j k h]
    exact_mod_cast e
  have flat := rigid A B preserve ((encode_eq z hz _ _).mpr tie)
  apply ne
  funext t
  cases t with
  | inl i => exact ((encode_eq z hz _ _).mp (flat i).1).trans za
  | inr i => exact ((encode_eq z hz _ _).mp (flat i).2).trans zb
