import OMAReductions.R_oeis_a257876_R1

-- Credit: @PythonProgrammer77
-- For Kimberling Rule 1, P counts rises and L sums their lengths through n moves.
-- A missing positive m forces 2 P² ≤ 3 L + (4 a + 5 m + 3 |d| + 9)(P+1).
-- This yields a finite test with an explicit deadline, using just P and L.
-- The earlier blocker argument of @sunidhiashtekar (note on A257876,
-- 7 December) bounds the sum of rise origins from above. Here the new
-- ingredient is a spatial upper density bound on rise origins at EVERY scale,
-- giving a quadratic lower bound on their sum. Indexing and injectivity
-- are from @perturbedmuffin's R1.

open Finset
open OMA.S_oeis_a257876 OMA.R_oeis_a257876_R1
namespace OMA.R_oeis_a257876_R1_H1_R1

lemma head_rule (a : ℕ) (d : ℤ) (i : ℕ) :
    aSeq a d (i+1) = (state a d i).1.getD 0 0 := by
  have h := fst_getD_le a d i (i+1) i (by omega) (by omega)
  have len := (inv a d i).2.2.1
  unfold aSeq
  rw [Nat.add_sub_cancel, h, List.getD_reverse i (by omega), len]
  simp

lemma move_rule (a : ℕ) (d : ℤ) (i : ℕ) :
    (state a d (i+1)).1 = aSeq a d (i+2) :: (state a d i).1 ∧
    (state a d (i+1)).2 =
      ((aSeq a d (i+2) : ℤ) - aSeq a d (i+1)) :: (state a d i).2 := by
  rw [head_rule a d (i+1), head_rule a d i, state]
  unfold step
  dsimp only
  split <;> simp [List.getD]

lemma old_label (a : ℕ) (d : ℤ) (i : ℕ) (e : ℤ) (h : e ∈ (state a d i).2) :
    e = d ∨ ∃ j < i, (aSeq a d (j+2) : ℤ) - aSeq a d (j+1) = e := by
  induction i with
  | zero => simp [state] at h; exact Or.inl h
  | succ i ih =>
    rw [(move_rule a d i).2, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr ⟨i, by omega, h.symm⟩
    rcases ih h with r | ⟨j,hj,r⟩
    · exact Or.inl r
    exact Or.inr ⟨j,by omega,r⟩

lemma past_label (a : ℕ) (d : ℤ) (m i : ℕ) (h : m ∈ (state a d i).1) :
    ∃ j ≤ i, aSeq a d (j+1) = m := by
  induction i with
  | zero =>
    simp [state] at h
    exact ⟨0, le_rfl, by rw [head_rule]; simp [state,h]⟩
  | succ i ih =>
    rw [(move_rule a d i).1,List.mem_cons] at h
    rcases h with h | h
    · exact ⟨i+1,le_rfl,h.symm⟩
    obtain ⟨j,b,e⟩ := ih h
    exact ⟨j, by omega, e⟩

/- Every positive label below an upward landing was blocked at departure. -/
lemma excludes (a : ℕ) (d : ℤ) (i : ℕ)
    (up : aSeq a d (i+1) < aSeq a d (i+2)) (v : ℕ) (hv : 1 ≤ v)
    (vb : v < aSeq a d (i+2)) (fresh : v ∉ (state a d i).1) :
    (v : ℤ) - aSeq a d (i+1) ∈ (state a d i).2 := by
  have neq : v ≠ aSeq a d (i+1) := by
    intro h
    apply fresh
    rw [h]
    cases i with
    | zero => rw [head_rule]; simp [state]
    | succ j => rw [(move_rule a d j).1];simp
  rw [head_rule a d (i+1), head_rule a d i, state] at up
  rw [head_rule a d (i+1), state] at vb
  rw [head_rule a d i] at neq ⊢
  let A := (state a d i).1
  let D := (state a d i).2
  let x := A.getD 0 0
  let P := fun w : ℕ => 1 ≤ w ∧ ((w:ℤ)-x) ∉ D ∧ w ∉ A
  let g := Nat.findGreatest P (x-1)
  let S := {h : ℕ | 0 < h ∧ (h:ℤ) ∉ D ∧ x+h ∉ A}
  change x < (step (A,D)).1.getD 0 0 at up
  change v < (step (A,D)).1.getD 0 0 at vb
  change v ≠ x at neq
  change (v:ℤ)-x ∈ D
  change v ∉ A at fresh
  have splitstep : (step (A,D)).1.getD 0 0 = if g ≠ 0 then g else x+sInf S := by
    unfold step
    dsimp only
    by_cases h : g ≠ 0
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  rw [splitstep] at up vb
  have hg : g ≤ x-1 := Nat.findGreatest_le _
  by_cases h : g ≠ 0
  · rw [if_pos h] at up
    omega
  rw [if_neg h] at vb
  by_contra bad
  rcases lt_or_gt_of_ne neq with hx|hx
  · have hvg : v ≤ g := Nat.le_findGreatest (by omega) (show P v from ⟨hv,bad,fresh⟩)
    omega
  have mem : v-x ∈ S := by
    refine ⟨by omega,?_,?_⟩
    · rw [Int.ofNat_sub (by omega)]
      exact bad
    · rwa [Nat.add_sub_of_le hx.le]
  have := Nat.sInf_le mem
  omega

lemma cap (a : ℕ) (d : ℤ) (i : ℕ) :
    aSeq a d (i+1) ≤ max a (2*i+1) := by
  induction i with
  | zero => rw [head_rule];simp [state]
  | succ i ih =>
    change aSeq a d (i+2) ≤ max a (2*(i+1)+1)
    by_cases h : aSeq a d (i+1) < aSeq a d (i+2)
    · let A := (state a d i).1
      let D := (state a d i).2
      let t := Ico 1 (aSeq a d (i+2))
      have b : (t.filter fun v => v ∈ A).card ≤ i+1 := by
        apply le_trans (b := A.toFinset.card)
        · apply card_le_card
          intro v hv
          exact List.mem_toFinset.mpr (mem_filter.mp hv).2
        exact A.toFinset_card_le.trans (inv a d i).2.2.1.le
      have c : (t.filter fun v => v ∉ A).card ≤ i+1 := by
        apply le_trans (b := D.toFinset.card)
        · apply card_le_card_of_injOn (fun v : ℕ => (v:ℤ) - aSeq a d (i+1))
          · intro v hv
            obtain ⟨hv,ho⟩ := mem_filter.mp hv
            exact List.mem_toFinset.mpr
              (excludes a d i h v (mem_Ico.mp hv).1 (mem_Ico.mp hv).2 ho)
          · intro u _ v _ huv
            dsimp at huv
            omega
        exact D.toFinset_card_le.trans (inv a d i).2.2.2.1.le
      have e := card_filter_add_card_filter_not (s := t) (fun v => v ∈ A)
      have e' : t.card = aSeq a d (i+2) - 1 := Nat.card_Ico _ _
      omega
    · omega

lemma pays (a : ℕ) (d : ℤ) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (miss : ∀ j < n, aSeq a d (j+1) ≠ m) (i : ℕ) (hi : i < n)
    (up : aSeq a d (i+1) < aSeq a d (i+2)) (less : m < aSeq a d (i+1)) :
    aSeq a d (i+1) - m = d.natAbs ∨
    ∃ j < i, aSeq a d (j+1) - aSeq a d (j+2) = aSeq a d (i+1) - m := by
  have fr : m ∉ (state a d i).1 := by
    intro h
    obtain ⟨j,hj,e⟩ := past_label a d m i h
    exact miss j (by omega) e
  rcases old_label a d i _ (excludes a d i up m hm (lt_trans less up) fr) with e|⟨j,hj,e⟩
  · left;omega
  · exact Or.inr ⟨j,hj,by omega⟩

section Count
variable {x : ℕ → ℕ} {m c N : ℕ}

lemma matching
    (blocker : ∀ i < N, x i < x (i+1) → m < x i →
      x i - m = c ∨ ∃ j < i, x j - x (j+1) = x i - m)
    (n : ℕ) (hn : n ≤ N) :
    let A := ((range n).filter fun i => x i < x (i+1)).image x
    let B := (range n).filter fun i => ¬ x i < x (i+1)
    A ⊆ range (m+1) ∪ insert (m+c) (B.image fun j => m + (x j - x (j+1))) := by
  intro A B v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  obtain ⟨hi,u⟩ := mem_filter.mp hi
  rcases le_or_gt (x i) m with h|h
  · exact mem_union_left _ (mem_range.mpr (by omega))
  apply mem_union_right
  rcases blocker i (lt_of_lt_of_le (mem_range.mp hi) hn) u h with eq | ⟨j,hj,eq⟩
  · exact mem_insert.mpr (Or.inl (by omega))
  apply mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (lt_trans hj (mem_range.mp hi)), by omega⟩, by omega⟩

lemma frequency
    (inj : Function.Injective x)
    (blocker : ∀ i < N, x i < x (i+1) → m < x i →
      x i - m = c ∨ ∃ j < i, x j - x (j+1) = x i - m)
    (n : ℕ) (hn : n ≤ N) :
    n ≤ 2 * ((range n).filter fun i => ¬ x i < x (i+1)).card + m + 2 := by
  have h := card_le_card (matching blocker n hn)
  let U := (range n).filter fun i => x i < x (i+1)
  let B := (range n).filter fun i => ¬ x i < x (i+1)
  let T := B.image fun i => m + (x i - x (i+1))
  have h1 : U.card ≤ (range (m+1)).card + (insert (m+c) T).card := by
    rw [← card_image_of_injective _ inj]
    exact h.trans (card_union_le _ _)
  have h2 : T.card ≤ B.card := card_image_le
  have h3 := card_insert_le (m+c) T
  have h4 : U.card + B.card = n :=
    (card_filter_add_card_filter_not (s := range n) (fun i => x i < x (i+1))).trans (card_range n)
  change n ≤ 2*B.card+m+2
  rw [card_range] at h1
  omega

/- By time v/2 all the labels seen are at most v, apart from a
possible large initial value. About half must already be downward
sources. They are permanently unavailable to the upward sources. -/
lemma sparse
    (inj : Function.Injective x)
    (growth : ∀ i, x i ≤ max (x 0) (2*i+1))
    (blocker : ∀ i < N, x i < x (i+1) → m < x i →
      x i - m = c ∨ ∃ j < i, x j - x (j+1) = x i - m)
    (n : ℕ) (hn : n ≤ N) (S : Finset ℕ)
    (sub : S ⊆ ((range n).filter fun i => x i < x (i+1)).image x)
    (v : ℕ) (top : ∀ w ∈ S, w ≤ v) :
    4 * S.card ≤ 3*v + x 0 + 2*m + 9 := by
  let L := range (v+1)
  have sl : S ⊆ L := fun w hw => mem_range.mpr (Nat.lt_succ_of_le (top w hw))
  have ll : L.card = v+1 := card_range _
  by_cases hv : v < x 0
  · have := card_le_card sl
    omega
  by_cases big : n < v/2
  · have le : S.card ≤ n := (card_le_card sub).trans
      (card_image_le.trans ((card_filter_le _ _).trans (card_range _).le))
    omega
  let T := v/2
  let B := (range T).filter fun i => ¬ x i < x (i+1)
  have bl : B.image x ⊆ L := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have hit : i < v/2 := mem_range.mp (mem_filter.mp hi).1
    have := growth i
    apply mem_range.mpr
    omega
  have dis : Disjoint S (B.image x) := by
    apply disjoint_left.mpr
    intro w hw wB
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hw)
    obtain ⟨j,hj,e⟩ := mem_image.mp wB
    have eq := inj e
    subst j
    exact (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have total := card_le_card (union_subset sl bl)
  rw [card_union_of_disjoint dis, card_image_of_injective _ inj] at total
  have freq : v/2 ≤ 2 * B.card + m + 2 := frequency inj blocker T (by dsimp [T];omega)
  omega

/- Sum the rank bound over the increasing enumeration by peeling
off its maximum. -/
lemma rank_total
    (inj : Function.Injective x)
    (growth : ∀ i, x i ≤ max (x 0) (2*i+1))
    (blocker : ∀ i < N, x i < x (i+1) → m < x i →
      x i - m = c ∨ ∃ j < i, x j - x (j+1) = x i - m)
    (n : ℕ) (hn : n ≤ N) (S : Finset ℕ)
    (sub : S ⊆ ((range n).filter fun i => x i < x (i+1)).image x) :
    2*S.card*S.card ≤ 3*(∑ w ∈ S, w) + (x 0 + 2*m + 9)*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let v := S.max' h
    have mem : v ∈ S := max'_mem S h
    have count := sparse inj growth blocker n hn S sub v (fun _ hw => le_max' _ _ hw)
    have step := ih (S.erase v) (erase_ssubset mem) ((erase_subset v S).trans sub)
    have e : S.card = (S.erase v).card + 1 := (card_erase_add_one mem).symm
    rw [e] at count ⊢
    rw [← sum_erase_add _ _ mem]
    nlinarith

lemma pasted (X : Finset ℕ) (m : ℕ) :
    (∑ v ∈ X, v) ≤ m*X.card + ∑ v ∈ X with m < v, (v-m) := by
  rw [sum_filter, mul_comm m, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun v _ => by split <;> omega

lemma telescoping (x : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, (x i - x (i+1))) + x n =
      x 0 + (∑ i ∈ range n, (x (i+1) - x i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    omega

lemma image_total (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ (range n).image f, j) ≤ ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, range_add_one, image_insert]
    by_cases e : f n ∈ (range n).image f
    · rw [insert_eq_of_mem e];omega
    · rw [sum_insert e];omega

lemma paid_total
    (blocker : ∀ i < N, x i < x (i+1) → m < x i →
      x i - m = c ∨ ∃ j < i, x j - x (j+1) = x i - m)
    (n : ℕ) (hn : n ≤ N) :
    let A := ((range n).filter fun i => x i < x (i+1)).image x
    (∑ v ∈ A, v) ≤ m*A.card + (c + (x 0 + ∑ i ∈ range n, (x (i+1) - x i))) := by
  intro A
  let R := A.filter fun v => m < v
  let f := fun i => x i - x (i+1)
  let T := (range n).image f
  have sub : R.image (fun v => v-m) ⊆ insert c T := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hva,less⟩ := mem_filter.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hva
    obtain ⟨hi,u⟩ := mem_filter.mp hi
    rcases blocker i (lt_of_lt_of_le (mem_range.mp hi) hn) u less with e | ⟨j,hj,e⟩
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_image.mpr
        ⟨j,mem_range.mpr (lt_trans hj (mem_range.mp hi)),e⟩)
  have injR : Set.InjOn (fun v => v-m) (R : Set ℕ) := by
    intro u hu v hv e
    have h1 := (mem_filter.mp hu).2
    have h2 := (mem_filter.mp hv).2
    dsimp at e
    omega
  have eq : (∑ w ∈ R.image (fun v => v-m), w) = ∑ v ∈ R, (v-m) :=
    sum_image (f := fun w => w) injR
  apply (pasted A m).trans
  apply Nat.add_le_add_left
  change (∑ v ∈ R, (v-m)) ≤ _
  rw [← eq]
  apply le_trans (b := ∑ w ∈ insert c T, w)
  · exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  apply le_trans (b := c + ∑ w ∈ T, w)
  · by_cases e : c ∈ T
    · rw [insert_eq_of_mem e];omega
    · rw [sum_insert e]
  apply Nat.add_le_add_left
  apply le_trans (b := ∑ i ∈ range n, f i)
  · exact image_total f n
  exact (Nat.le_add_right _ (x n)).trans (telescoping x n).le

lemma cost
    (inj : Function.Injective x)
    (growth : ∀ i, x i ≤ max (x 0) (2*i+1))
    (blocker : ∀ i < N, x i < x (i+1) → m < x i →
      x i - m = c ∨ ∃ j < i, x j - x (j+1) = x i - m)
    (n : ℕ) (hn : n ≤ N) :
    let p := ((range n).filter fun i => x i < x (i+1)).card
    2*p*p ≤ 3*(∑ i ∈ range n, (x (i+1) - x i)) +
      (4*x 0 + 5*m + 3*c + 9)*(p+1) := by
  intro p
  let A := ((range n).filter fun i => x i < x (i+1)).image x
  have e : A.card = p := card_image_of_injective _ inj
  have low := rank_total inj growth blocker n hn A (Subset.refl _)
  have high : (∑ v ∈ A, v) ≤ m*A.card + (c + (x 0 +
      ∑ i ∈ range n, (x (i+1) - x i))) := paid_total blocker n hn
  rw [e] at low high
  nlinarith
end Count

/- A single prefix can certify simultaneous coverage of all small
positive labels. No recursion beyond the given prefix is used to
compute the test. -/
lemma test (a : ℕ) (d : ℤ) (m : ℕ) (hm : 0 < m) (n : ℕ)
    (h : let x := fun i : ℕ => aSeq a d (i+1)
         let p := ((range n).filter fun i => x i < x (i+1)).card
         3*(∑ i ∈ range n, (x (i+1) - x i)) +
           (4*a + 5*m + 3*d.natAbs + 9)*(p+1) < 2*p*p) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ aSeq a d j = m := by
  by_contra! no
  have miss : ∀ j < n, aSeq a d (j+1) ≠ m := fun j hj => no _ (by omega) (by omega)
  let x := fun i : ℕ => aSeq a d (i+1)
  have xi : Function.Injective x := by
    intro i j eq
    have ij : i+1 = j+1 := a_inj a d (show 1 ≤ i+1 by omega) (show 1 ≤ j+1 by omega) eq
    omega
  have initial : x 0 = a := by
    dsimp [x]
    rw [head_rule]
    simp [state]
  have grow : ∀ i, x i ≤ max (x 0) (2*i+1) := by
    rw [initial]
    exact cap a d
  have z := cost xi grow (pays a d m hm n miss) n le_rfl
  rw [initial] at z
  exact (not_lt_of_ge z) h

/- A prefix with a sufficiently small ratio of total upward distance
to the square of the number of rises suffices for each prescribed
accuracy K. Nonnegative seeds include the sequence in the entry. -/
def H1 : Prop := ∀ (a : ℕ) (d : ℤ), 0 ≤ d → ∀ K : ℕ, ∃ n : ℕ,
  let x := fun i : ℕ => aSeq a d (i+1)
  let p := ((range n).filter fun i => x i < x (i+1)).card
  3*(∑ i ∈ range n, (x (i+1) - x i)) + K*(p+1) < 2*p*p

/- Negative initial differences block one possible downward length
even before the first move. -/
def H2 : Prop := ∀ (a : ℕ) (d : ℤ), d < 0 → ∀ K : ℕ, ∃ n : ℕ,
  let x := fun i : ℕ => aSeq a d (i+1)
  let p := ((range n).filter fun i => x i < x (i+1)).card
  3*(∑ i ∈ range n, (x (i+1) - x i)) + K*(p+1) < 2*p*p

theorem main : H1 → H2 → OMA.R_oeis_a257876_R1.H1 := by
  intro h₁ h₂ a d m hm
  by_cases z : m = 0
  · have ha : a = 0 := by omega
    refine ⟨1, le_rfl, ?_⟩
    rw [head_rule a d 0]
    simp [state,ha,z]
  rcases le_or_gt 0 d with hs|hs
  · obtain ⟨n,h⟩ := h₁ a d hs (4*a + 5*m + 3*d.natAbs + 9)
    obtain ⟨j,hj,_,eq⟩ := test a d m (by omega) n h
    exact ⟨j,hj,eq⟩
  · obtain ⟨n,h⟩ := h₂ a d hs (4*a + 5*m + 3*d.natAbs + 9)
    obtain ⟨j,hj,_,eq⟩ := test a d m (by omega) n h
    exact ⟨j,hj,eq⟩

end OMA.R_oeis_a257876_R1_H1_R1
