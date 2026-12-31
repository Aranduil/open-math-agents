import OMAStatements.S_oeis_a281409_c2
import Mathlib

-- Reduction oeis-a281409-c2.R2 of oeis-a281409-c2
-- Credit: @minimumnz
-- Source: https://oeis.org/A281409
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402159
-- The initial construction, translation and divisor observations are from
-- @huynd2210, with the unit-gap argument in @sunidhiashtekar's desk note.

/-!
# Two tests for a translating greedy path

* `record_pattern` forces a permutation of a block of length 1, 3 or 5
  followed by its translates, from a pair of consecutive records and
  one local exclusion. The scale equals one by primitivity.
* `small_arrival` supplies the record pair unless a jump of size at
  least eight occurs at or close to the record. This leaves H1, an
  independent question on greedy arithmetic progressions.
* `shift_iff` and `prefix_hit` turn any missing divisor into a finite
  obstruction. H2 concerns only finite prefixes of the original sequence.
  The prefix length and the seed are unbounded.
-/

namespace OMA.R_oeis_a281409_c2_R2

open OMA.S_oeis_a281409_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/037b319b5b4099435391414b2e2449ed3cfe8755/reductions/oeis-a281409-c2.R1.lean
-- Credit: @huynd2210
theorem construct (s : ℕ) (hs : 0 < s) : ∃ a : ℕ → ℕ, Greedy a s := by
  classical
  let F : (i : ℕ) → ((j : ℕ) → j < i → ℕ) → ℕ := fun i g =>
    if i = 0 then s else sInf {x | Admissible (fun j => if h : j < i then g j h else 0) i x}
  let a : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F
  have eq (i : ℕ) : a i = F i (fun j _ => a j) := by
    exact WellFounded.fix_eq Nat.lt_wfRel.wf F i
  have h0 : a 0 = s := by rw [eq 0]; simp [F]
  have choose (i : ℕ) (hi : 0 < i) : a i = sInf {x | Admissible a i x} := by
    rw [eq i]
    simp only [F, if_neg hi.ne']
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Admissible]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · exact forall_congr' fun j => forall_congr' fun hj => by rw [dif_pos hj]
    · exact forall_congr' fun h => by
        rw [dif_pos (show i-2 < i by omega), dif_pos (show i-1 < i by omega)]
  have step (i : ℕ) (hi : 0 < i) (hp : 0 < a (i-1)) :
      IsLeast {x | Admissible a i x} (a i) := by
    rw [choose i hi]
    suffices ne : {x | Admissible a i x}.Nonempty from
      ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩
    let B := (Finset.range i).sup a
    let u := a (i-2)
    let v := a (i-1)
    have hv : 0 < v := hp
    have big : u+B+1 ≤ v*(u+B+1) := Nat.le_mul_of_pos_left _ hv
    refine ⟨v*(u+B+1)-u, by omega, ?_, ?_⟩
    · intro j hj
      have hj' : a j ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
      omega
    · intro _
      exact Or.inr (Or.inl ⟨u+B+1, show u+(v*(u+B+1)-u) = v*(u+B+1) by omega⟩)
  have pos (i : ℕ) : 0 < a i := by
    induction i with
    | zero => rwa [h0]
    | succ i ih => exact (step (i+1) (by omega) ih).1.1
  exact ⟨a,h0,fun i hi => step i hi (pos _)⟩

variable {a : ℕ → ℕ} {s : ℕ}

theorem fresh (g : Greedy a s) {i j : ℕ} (h : i < j) : a i ≠ a j :=
  (g.2 j (by omega)).1.2.1 i h

theorem triple_mid (x y z : ℕ) (h : x ∣ y + z) (l : x < y+z) (u : y+z < 3*x) :
    2*x=y+z := by
  obtain ⟨k,hk⟩ := h
  have h₁ : 2 ≤ k := by
    by_contra! e
    have := Nat.mul_le_mul_left x (show k ≤ 1 by omega)
    omega
  have h₂ : k < 3 := by
    by_contra! e
    have := Nat.mul_le_mul_left x e
    omega
  rw [hk, show k=2 by omega, Nat.mul_comm]

theorem iter {b p q : ℕ} (T : ∀ i ≥ b, a (i+p) = a i + q)
    (i : ℕ) (hi : b ≤ i) (k : ℕ) : a (i+k*p) = a i + k*q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, T _ (by omega), ih, Nat.succ_mul, Nat.add_assoc]

theorem arithmetic (g : Greedy a s) {b p q : ℕ} (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (i : ℕ) (hi : b ≤ i) :
    2*a i = a (i+1)+a (i+2) ∨ 2*a (i+1) = a i+a (i+2) ∨
      2*a (i+2) = a i+a (i+1) := by
  have hq : 0 < q := by
    have := fresh g (show i < i+p by omega)
    rw [T i hi] at this
    omega
  let k := a i + a (i+1) + a (i+2) + 1
  have big : a i + a (i+1) + a (i+2) + 1 ≤ k*q := Nat.le_mul_of_pos_right k hq
  have h : DivisibilityTriple (a (i+k*p)) (a (i+1+k*p)) (a (i+2+k*p)) := by
    have hh := (g.2 (i+2+k*p) (by omega)).1.2.2 (by omega)
    rwa [show i+2+k*p-2=i+k*p by omega, show i+2+k*p-1=i+1+k*p by omega] at hh
  rw [iter T i hi,iter T (i+1) (by omega),iter T (i+2) (by omega)] at h
  rcases h with h | h | h
  · have := triple_mid _ _ _ h (by omega) (by omega)
    omega
  · have := triple_mid _ _ _ h (by omega) (by omega)
    omega
  · have := triple_mid _ _ _ h (by omega) (by omega)
    omega


theorem hit (g : Greedy a s) {b p q : ℕ} (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (i : ℕ) (hi : b ≤ i)
    (x : ℕ) (hx : 0 < x) (hd : x ∣ a i + a (i+1)) : ∃ j, a j = x := by
  let k := 2*x
  let r := i+k*p
  have E : x ∣ a r + a (r+1) := by
    unfold r
    rw [show i+k*p+1=i+1+k*p by omega, iter T i hi, iter T (i+1) (by omega)]
    obtain ⟨m,hm⟩ := hd
    refine ⟨m+4*q,?_⟩
    unfold k
    rw [show a i+2*x*q+(a (i+1)+2*x*q) = a i+a (i+1)+4*x*q by ring, hm]
    ring
  by_contra! h
  have ha : Admissible a (r+2) x := by
    refine ⟨hx,fun j _ => h j, fun _ => ?_⟩
    rw [show r+2-2=r by omega,show r+2-1=r+1 by omega]
    exact Or.inr (Or.inr E)
  have he := (g.2 (r+2) (by omega)).2 ha
  change a (i+k*p+2) ≤ x at he
  rw [show i+k*p+2=i+2+k*p by omega,iter T (i+2) (by omega)] at he
  have hu : k ≤ k*q := Nat.le_mul_of_pos_right _ hq
  unfold k at *
  omega

theorem primitive (g : Greedy a s) {b p q : ℕ} (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (n d : ℕ) (hn : b ≤ n) (hd : 0 < d)
    (hs : ∀ i ≥ n, a i ≡ a (i+1) [MOD d]) : d = 1 := by
  have same (i : ℕ) (hi : n ≤ i) : a n ≡ a i [MOD d] := by
    induction i, hi using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ i h ih => exact ih.trans (hs i h)
  let B := (Finset.range n).sup a
  have large (j : ℕ) (hj : B < a j) : n ≤ j := by
    by_contra! h
    exact hj.not_ge (Finset.le_sup (f := a) (Finset.mem_range.mpr h))
  let t := d*(B+1)
  have top : B+1 ≤ t := Nat.le_mul_of_pos_left _ hd
  let i := n+t*p
  let S := a i+a (i+1)
  have Si : B < S := by
    have := Nat.le_mul_of_pos_right t hq
    have eq : a i = a n+t*q := iter T n hn t
    unfold S
    omega
  obtain ⟨j,hj⟩ := hit g hq T i (by unfold i; omega) S (by omega) (dvd_refl _)
  have js := same j (large j (by omega))
  rw [hj] at js
  have z : a n ≡ 0 [MOD d] := by
    have eq : a n + a n ≡ a n + 0 [MOD d] := by
      rw [Nat.add_zero]
      exact ((same i (by unfold i; omega)).add (same (i+1) (by unfold i; omega))).trans js.symm
    exact Nat.ModEq.add_left_cancel' _ eq
  let x := 2*t*q+1
  have bx : B < x := by
    have := Nat.le_mul_of_pos_right (2*t) hq
    unfold x
    omega
  let k := t*S
  have dv : x ∣ a (i+k*p)+a (i+k*p+1) := by
    have hi : b ≤ i := by unfold i; omega
    rw [show i+k*p+1=i+1+k*p by omega, iter T i hi,iter T (i+1) (by omega)]
    refine ⟨S, ?_⟩
    unfold k x S
    ring
  obtain ⟨l,hl⟩ := hit g hq T (i+k*p) (by unfold i; omega) x (by omega) dv
  have h := (same l (large l (by omega))).symm.trans z
  rw [hl] at h
  have dd : d ∣ 2*t*q := ⟨2*(B+1)*q,by unfold t; ring⟩
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right dd).mp (Nat.modEq_zero_iff_dvd.mp h))

theorem unit (g : Greedy a s) {b p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (n : ℕ) (hn : b ≤ n) :
    ∃ i ≥ n, a i+1 = a (i+1) ∨ a (i+1)+1 = a i := by
  have e : ∃ i ≥ n, ¬ a i ≡ a (i+1) [MOD 2] := by
    by_contra! h
    have := primitive g hq T n 2 hn (by omega) h
    omega
  obtain ⟨i,hi,hpar⟩ := e
  let d := a i - a (i+1) + (a (i+1) - a i)
  unfold Nat.ModEq at hpar
  have hd : 0 < d := by unfold d; omega
  have odd : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; unfold d; omega)
  have base : a i ≡ a (i+1) [MOD d] := by
    rcases le_total (a i) (a (i+1)) with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simp [d,Nat.sub_eq_zero_of_le h])
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simp [d,Nat.sub_eq_zero_of_le h])).symm
  have chain (j : ℕ) (hj : i ≤ j) : a j ≡ a (j+1) [MOD d] := by
    induction j, hj using Nat.le_induction with
    | base => exact base
    | succ j hj h =>
      rcases arithmetic g hp T j (by omega) with eh|eh|eh
      · apply Nat.ModEq.add_left_cancel' (a (j+1))
        rw [← eh,two_mul]
        exact (h.add h).symm
      · apply Nat.ModEq.add_left_cancel' (a j)
        rw [← eh,two_mul]
        exact h.add_right _
      · apply Nat.ModEq.cancel_left_of_coprime odd
        rw [eh,two_mul]
        exact h.symm.add_right _
  have := primitive g hq T i d (by omega) hd chain
  refine ⟨i,hi,?_⟩
  unfold d at this
  omega

-- Credit: @minimumnz
variable {b p q i j h d : ℕ}

theorem positive (g : Greedy a s) (hs : 0 < s) (m : ℕ) : 0 < a m := by
  cases m with
  | zero => rwa [g.1]
  | succ m => exact (g.2 _ (Nat.succ_pos m)).1.1

/-- Any lower legal completion has occurred already. -/
theorem chosen_le (g : Greedy a s) {w : ℕ} (hw : 0 < w)
    (freshw : ∀ l < i+2, a l ≠ w)
    (legal : DivisibilityTriple (a i) (a (i+1)) w) : a (i+2) ≤ w := by
  apply (g.2 (i+2) (by omega)).2
  refine ⟨hw,freshw,fun _ => ?_⟩
  simpa using legal

theorem later_mid (g : Greedy a s) (hs : 0 < s) (ij : i+2 ≤ j)
    (he : a i + a (i+1) = 2*a j) : a (i+2) ≤ a j := by
  exact chosen_le g (positive g hs j) (fun l hl => fresh g (show l < j by omega))
    (.inr (.inr ⟨2,he.trans (Nat.mul_comm _ _)⟩))

/-- Two interlocked progressions. Moving a further two positions along the
descending one forces a predecessor on the ascending one. These facts use
only the AP law, distinctness and the greedy choice against a later midpoint. -/
theorem two_rays (g : Greedy a s) (hs : 0 < s) (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (hd : 0 < d)
    (k : ℕ) (bj : b+k ≤ j) (jh : j+2 < h)
    (l : a j + 4*d = a (j+1)) (r : a (j+2) = a (j+1)+4*d)
    (u : a h = a (j+1)+3*d) (v : a (h+1) = a (j+1)+d)
    (w : a (h+2)+d = a (j+1)) :
    a (h + 2*k) + 4*d*k = a h := by
  induction k generalizing j h with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
    change a (m+3) = a (m+2)+4*d at r
    rw [show m+1+1=m+2 by omega] at l u v w
    have z : a (h+3)+3*d = a (m+2) := by
      have ap := arithmetic g hp T (h+1) (by omega)
      rw [show h+1+1=h+2 by omega,show h+1+2=h+3 by omega] at ap
      have n₁ := fresh g (show h < h+3 by omega)
      have n₂ := fresh g (show m+2 < h+3 by omega)
      omega
    have pre : a m + 4*d = a (m+1) := by
      have ap := arithmetic g hp T m (by omega)
      have ne := fresh g (show m < m+3 by omega)
      by_contra! bad
      have sm := later_mid g hs (show m+2 ≤ h+3 by omega) (by omega)
      omega
    have z' : a (h+4)+5*d = a (m+2) := by
      have ap := arithmetic g hp T (h+2) (by omega)
      rw [show h+2+1=h+3 by omega,show h+2+2=h+4 by omega] at ap
      have ne := fresh g (show h+1 < h+4 by omega)
      by_contra! bad
      have sm := later_mid g hs (show (m+1)+2 ≤ h+4 by omega) (by rw [show m+1+1=m+2 by omega]; omega)
      change a (m+3) ≤ a (h+4) at sm
      omega
    have hi := ih (j := m) (h := h+2) (by omega) (by omega) pre
      (by omega) (by omega) (by change a (h+3) = a (m+1)+d; omega)
      (by change a (h+4)+d = a (m+1); omega)
    rw [show h+2*(k+1)=h+2+2*k by omega, Nat.mul_succ]
    omega


theorem forbid_descent (g : Greedy a s) (hs : 0 < s) (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (hd : 0 < d)
    (bj : b+p ≤ j) (l : a j + 4*d = a (j+1))
    (x : a (j+2) = a (j+1)+4*d) (u : a (j+4) = a (j+1)+3*d)
    (v : a (j+5) = a (j+1)+d) (w : a (j+6)+d = a (j+1)) : False := by
  have h := two_rays g hs hp T hd p bj (show j+2 < j+4 by omega) l x u v w
  have t := iter T (j+4) (by omega) 2
  have z : 0 < 4*d*p := by positivity
  omega


theorem record_pre (g : Greedy a s) (hp : 0 < p) (T : ∀ i ≥ b, a (i+p) = a i + q)
    (bj : b ≤ j) (hd : 0 < d) (rec : ∀ l < j+1, a l < a (j+1))
    (x : a (j+2) = a (j+1) + d) : a j + d = a (j+1) := by
  have := rec j (by omega)
  have ap := arithmetic g hp T j bj
  omega

theorem first_half (g : Greedy a s) (hp : 0 < p) (T : ∀ i ≥ b, a (i+p) = a i + q)
    (bj : b ≤ j) (hd : 0 < d) (rec : ∀ l < j+1, a l < a (j+1))
    (x : a (j+2) = a (j+1) + 2*d) : a (j+3) = a (j+1)+d := by
  have l := record_pre g hp T bj (show 0 < 2*d by omega) rec x
  have u : a (j+3) ≤ a (j+1)+d := by
    apply chosen_le (i := j+1) g (by omega)
    · intro k hk
      rcases (show k<j+1 ∨ k=j+1 ∨ k=j+2 by omega) with h|rfl|rfl
      · have := rec _ h
        omega
      · omega
      · omega
    · right; right
      exact ⟨2,by change a (j+1)+a (j+2)=(a (j+1)+d)*2;omega⟩
  have ap : 2*a (j+1)=a (j+2)+a (j+3) ∨ 2*a (j+2)=a (j+1)+a (j+3) ∨
      2*a (j+3)=a (j+1)+a (j+2) := arithmetic g hp T (j+1) (by omega)
  have ne := fresh g (show j < j+3 by omega)
  omega

/-- A record pair a distance 4d apart. The first five entries of the new
run have offsets 0, 4d, 2d, 3d, d. Only the possible jump to the older
position x−3d (from x+5d) must be excluded separately. -/
theorem five_step (g : Greedy a s) (hs : 0 < s) (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (hd : 0 < d)
    (bj : b+p ≤ j) (rec : ∀ l < j+1, a l < a (j+1))
    (x : a (j+2) = a (j+1)+4*d)
    (low : a (j+7)+3*d ≠ a (j+1) ∨ a (j+6) ≠ a (j+7)+8*d) :
    a (j+3) = a (j+1)+2*d ∧ a (j+4) = a (j+1)+3*d ∧
    a (j+5) = a (j+1)+d ∧ a (j+6) = a (j+1)+5*d ∧
    a (j+7) = a (j+6)+4*d ∧ ∀ l < j+6, a l < a (j+6) := by
  have l := record_pre g hp T (by omega) (show 0 < 4*d by omega) rec x
  have m : a (j+3) = a (j+1)+2*d :=
    first_half g hp T (by omega) (by omega) rec (by omega)
  have n : a (j+4) = a (j+1)+3*d := by
    have hi : a (j+4) ≤ a (j+1)+3*d := by
      apply chosen_le (i := j+2) g (by omega)
      · intro k hk
        by_cases e : k < j+1
        · have := rec k e
          omega
        rcases (show k=j+1 ∨ k=j+2 ∨ k=j+3 by omega) with rfl|rfl|rfl <;> omega
      · right; right
        exact ⟨2,by change a (j+2)+a (j+3)=(a (j+1)+3*d)*2; omega⟩
    have ap : 2*a (j+2)=a (j+3)+a (j+4) ∨ 2*a (j+3)=a (j+2)+a (j+4) ∨
        2*a (j+4)=a (j+2)+a (j+3) := arithmetic g hp T (j+2) (by omega)
    have ne := fresh g (show j+1 < j+4 by omega)
    omega
  have v : a (j+5) = a (j+1)+d := by
    have hi : a (j+5) ≤ a (j+1)+d := by
      apply chosen_le (i := j+3) g (by omega)
      · intro k hk
        by_cases e : k < j+1
        · have := rec k e
          omega
        rcases (show k=j+1 ∨ k=j+2 ∨ k=j+3 ∨ k=j+4 by omega)
          with rfl|rfl|rfl|rfl <;> omega
      · left
        exact ⟨2,by change a (j+4)+(a (j+1)+d)=a (j+3)*2; omega⟩
    have ap : 2*a (j+3)=a (j+4)+a (j+5) ∨ 2*a (j+4)=a (j+3)+a (j+5) ∨
        2*a (j+5)=a (j+3)+a (j+4) := arithmetic g hp T (j+3) (by omega)
    omega
  have w : a (j+6) = a (j+1)+5*d := by
    have ap : 2*a (j+4)=a (j+5)+a (j+6) ∨ 2*a (j+5)=a (j+4)+a (j+6) ∨
        2*a (j+6)=a (j+4)+a (j+5) := arithmetic g hp T (j+4) (by omega)
    have ne := fresh g (show j+3 < j+6 by omega)
    by_contra! bad
    exact forbid_descent g hs hp T hd bj l x n v (by omega)
  refine ⟨m,n,v,w,?_,?_⟩
  · have ne := fresh g (show j+4 < j+7 by omega)
    have ap : 2*a (j+5)=a (j+6)+a (j+7) ∨ 2*a (j+6)=a (j+5)+a (j+7) ∨
        2*a (j+7)=a (j+5)+a (j+6) := arithmetic g hp T (j+5) (by omega)
    omega
  · intro k hk
    by_cases e : k < j+1
    · have := rec k e
      omega
    rcases (show k=j+1 ∨ k=j+2 ∨ k=j+3 ∨ k=j+4 ∨ k=j+5 by omega)
      with rfl|rfl|rfl|rfl|rfl <;> omega

theorem three_step (g : Greedy a s) (hs : 0 < s) (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (hd : 0 < d) (do' : Odd d)
    (bj : b ≤ j) (rec : ∀ l < j+1, a l < a (j+1))
    (x : a (j+2) = a (j+1)+2*d) :
    a (j+3) = a (j+1)+d ∧ a (j+4) = a (j+1)+3*d ∧
    a (j+5) = a (j+4)+2*d ∧ ∀ l < j+4, a l < a (j+4) := by
  have l := record_pre g hp T bj (show 0 < 2*d by omega) rec x
  have m := first_half g hp T bj hd rec x
  obtain ⟨e,he⟩ := do'
  have n : a (j+4) = a (j+1)+3*d := by
    have ap : 2*a (j+2)=a (j+3)+a (j+4) ∨ 2*a (j+3)=a (j+2)+a (j+4) ∨
        2*a (j+4)=a (j+2)+a (j+3) := arithmetic g hp T (j+2) (by omega)
    have ne := fresh g (show j+1 < j+4 by omega)
    omega
  refine ⟨m,n,?_,?_⟩
  · have ne := fresh g (show j+2 < j+5 by omega)
    have ap : 2*a (j+3)=a (j+4)+a (j+5) ∨ 2*a (j+4)=a (j+3)+a (j+5) ∨
        2*a (j+5)=a (j+3)+a (j+4) := arithmetic g hp T (j+3) (by omega)
    by_contra! bad
    have := later_mid g hs (show j+2 ≤ j+5 by omega) (by omega)
    omega
  · intro k hk
    by_cases t : k < j+1
    · have := rec k t
      omega
    rcases (show k=j+1 ∨ k=j+2 ∨ k=j+3 by omega) with rfl|rfl|rfl <;> omega

theorem one_step (g : Greedy a s) (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (hd : 0 < d) (do' : Odd d)
    (bj : b ≤ j) (rec : ∀ l < j+1, a l < a (j+1))
    (x : a (j+2) = a (j+1)+d) :
    a (j+3) = a (j+2)+d ∧ ∀ l < j+2, a l < a (j+2) := by
  have l := record_pre g hp T bj hd rec x
  obtain ⟨e,he⟩ := do'
  constructor
  · have ne := fresh g (show j < j+3 by omega)
    have ap : 2*a (j+1)=a (j+2)+a (j+3) ∨ 2*a (j+2)=a (j+1)+a (j+3) ∨
        2*a (j+3)=a (j+1)+a (j+2) := arithmetic g hp T (j+1) (by omega)
    omega
  · intro k hk
    by_cases t : k < j+1
    · have := rec k t
      omega
    rw [show k=j+1 by omega]
    omega

theorem run_blocks (g : Greedy a s) (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (bj : b ≤ j)
    (hd : 0 < d) {m : ℕ} (hm : 0 < m) (F : ℕ → ℕ)
    (P : ℕ → Prop) (start : P j)
    (step : ∀ i, P i → P (i+m) ∧ a (i+m+1) = a (i+1)+m*d ∧
        ∀ r < m, a (i+1+r) = a (i+1)+F r*d) :
    d = 1 ∧ (∀ r < m, a (j+1+r) = a (j+1)+F r) ∧
      ∀ i ≥ j+1, a (i+m) = a i + m := by
  have blocks (k : ℕ) : P (j+k*m) ∧ a (j+k*m+1) = a (j+1) + (k*m)*d := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      obtain ⟨nxt,eq,-⟩ := step _ ih.1
      rw [Nat.succ_mul,← Nat.add_assoc j,eq,ih.2,Nat.add_mul]
      exact ⟨nxt,Nat.add_assoc _ _ _⟩
  have split (k : ℕ) (hk : j+1 ≤ k) :
      ∃ i r, r < m ∧ k = j+i*m+1+r := by
    refine ⟨(k-(j+1))/m,(k-(j+1))%m,Nat.mod_lt _ hm,?_⟩
    have h := Nat.mod_add_div (k-(j+1)) m
    rw [Nat.mul_comm] at h
    omega
  have values (k : ℕ) (hk : j+1 ≤ k) : a (j+1) ≡ a k [MOD d] := by
    obtain ⟨i,r,hr,rfl⟩ := split k hk
    have e := (step _ (blocks i).1).2.2 r hr
    rw [e,(blocks i).2]
    simp [Nat.ModEq,Nat.add_mod]
  have unit := primitive g hq T (j+1) d (by omega) hd fun k hk =>
    (values _ hk).symm.trans (values _ (by omega))
  subst d
  refine ⟨rfl,by simpa using (step _ start).2.2,?_⟩
  intro k hk
  obtain ⟨i,r,hr,rfl⟩ := split k hk
  obtain ⟨nxt,he,hh⟩ := step _ (blocks i).1
  rw [show j+i*m+1+r+m=j+i*m+m+1+r by omega, (step _ nxt).2.2 _ hr,he,hh _ hr]
  omega

theorem record_pattern (g : Greedy a s) (hs : 0 < s)
    (hp : 0 < p) (hq : 0 < q) (T : ∀ i ≥ b, a (i+p) = a i+q)
    (bj : b+p ≤ j) (rec : ∀ l < j+1, a l < a (j+1))
    (hd : 0 < d) (gap : a (j+2) = a (j+1)+d)
    (avoid : a (j+2) ≤ a (j+1)+3 ∨ a (j+6) ≠ a (j+7)+2*d) :
    ∃ m : ℕ, m ∈ ({1,3,5} : Finset ℕ) ∧
      (∀ r < m, a (j+1+r) = a (j+1) +
       (if m=5 then (if r=1 then 4 else if r=4 then 1 else r)
       else if m=3 then (if r=0 then 0 else 3-r) else r)) ∧
      ∀ i ≥ j+1, a (i+m) = a i + m := by
  rcases Nat.even_or_odd d with he|ho
  case inr =>
    let P := fun i => b ≤ i ∧ (∀ l < i+1, a l < a (i+1)) ∧ a (i+2)=a (i+1)+d
    refine ⟨1,by simp,?_⟩
    have st (i : ℕ) (h : P i) : P (i+1) ∧ a (i+1+1)=a (i+1)+1*d ∧
        ∀ r < 1, a (i+1+r) = a (i+1)+r*d := by
      obtain ⟨bi,ri,xi⟩ := h
      obtain ⟨ex,r⟩ := one_step g hp T hd ho bi ri xi
      refine ⟨⟨by omega,r,ex⟩,by simpa using xi,?_⟩
      intro u hu
      simp [show u=0 by omega]
    simpa using (run_blocks g hq T (by omega : b≤j) hd (by decide : 0<1)
      (fun r => r) P ⟨by omega,rec,gap⟩ st).2
  obtain ⟨e,he⟩ := he
  rw [← two_mul] at he
  subst d
  rcases Nat.even_or_odd e with he'|ho
  case inr =>
    let P := fun i => b ≤ i ∧ (∀ l < i+1, a l < a (i+1)) ∧ a (i+2)=a (i+1)+2*e
    let F := fun r : ℕ => if r=0 then 0 else 3-r
    have st (i : ℕ) (h : P i) : P (i+3) ∧ a (i+3+1)=a (i+1)+3*e ∧
        ∀ r < 3, a (i+1+r) = a (i+1)+F r*e := by
      obtain ⟨bi,ri,xi⟩ := h
      obtain ⟨m,n,x,r⟩ := three_step g hs hp T (by omega) ho bi ri xi
      refine ⟨⟨by omega,r,x⟩,n,?_⟩
      intro u hu
      interval_cases u
      · simp [F]
      · exact xi
      · change a (i+3)=a (i+1)+1*e
        omega
    refine ⟨3,by simp,?_⟩
    simpa [F] using (run_blocks g hq T (by omega : b≤j) (by omega : 0<e)
      (by decide : 0<3) F P ⟨by omega,rec,gap⟩ st).2

  obtain ⟨u,hu⟩ := he'
  have eq : 2*e = 4*u := by omega
  have hu' : 0 < u := by omega
  rw [eq] at gap
  let P := fun i => b+p ≤ i ∧ (∀ l < i+1, a l < a (i+1)) ∧ a (i+2)=a (i+1)+4*u ∧
    (a (i+7)+3*u ≠ a (i+1) ∨ a (i+6) ≠ a (i+7)+8*u)
  let F := fun r : ℕ => if r=1 then 4 else if r=4 then 1 else r
  have st (i : ℕ) (h : P i) : P (i+5) ∧ a (i+5+1)=a (i+1)+5*u ∧
      ∀ r < 5, a (i+1+r) = a (i+1)+F r*u := by
    obtain ⟨bi,ri,xi,ne⟩ := h
    obtain ⟨m,n,v,w,x,r⟩ := five_step g hs hp T hu' bi ri xi ne
    refine ⟨⟨by omega,r,x,?_⟩,w,?_⟩
    · have neq := fresh g (show i+3 < i+12 by omega)
      left
      change a (i+12)+3*u ≠ a (i+6)
      omega
    · intro k hk
      interval_cases k
      · simp [F]
      · exact xi
      · exact m
      · exact n
      · change a (i+5)=a (i+1)+1*u
        omega
  refine ⟨5,by simp,?_⟩
  simpa [F] using (run_blocks g hq T (by omega : b≤j) hu'
    (by decide : 0<5) F P ⟨bj,rec,gap,.inr (by omega)⟩ st).2

/-- The long-run recurrence is entirely local. Positive completions of
the arithmetic progression are on the left, on the right or (for an even
gap) at its midpoint. No divisibility condition is needed in this law. -/
theorem local_rule (g : Greedy a s) (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (bi : b ≤ i) :
    (2*a i=a (i+1)+a (i+2) ∨ 2*a (i+1)=a i+a (i+2) ∨
        2*a (i+2)=a i+a (i+1)) ∧
    ∀ y, 0 < y → (∀ j < i+2, a j ≠ y) →
      (2*a i=a (i+1)+y ∨ 2*a (i+1)=a i+y ∨ 2*y=a i+a (i+1)) →
        a (i+2) ≤ y := by
  refine ⟨arithmetic g hp T i bi,?_⟩
  intro y hy hn ap
  apply chosen_le g hy hn
  rcases ap with e|e|e
  · exact .inl ⟨2,e.symm.trans (Nat.mul_comm _ _)⟩
  · exact .inr (.inl ⟨2,e.symm.trans (Nat.mul_comm _ _)⟩)
  · exact .inr (.inr ⟨2,e.symm.trans (Nat.mul_comm _ _)⟩)

/-- If a block repeats with a shift equal to its length and its entries
are at least the starting value, every smaller divisor of a shifted
adjacent sum must have been used before the start of the block. -/
theorem prefix_hit (g : Greedy a s) {m : ℕ} (hm : 0 < m)
    (lower : ∀ r < m, a i ≤ a (i+r))
    (T : ∀ j ≥ i, a (j+m) = a j + m)
    {y r k : ℕ} (hy : 0 < y) (below : y < a i)
    (h : y ∣ a (i+r)+a (i+r+1)+2*(k*m)) :
    ∃ l < i, a l = y := by
  have hd : y ∣ a (i+r+k*m)+a (i+r+k*m+1) := by
    rw [show i+r+k*m+1=i+r+1+k*m by omega,
        iter T (i+r) (by omega),iter T (i+r+1) (by omega)]
    convert h using 1
    ring
  obtain ⟨l,e⟩ := hit g hm T _ (show i ≤ i+r+k*m by omega) y hy hd
  refine ⟨l,?_,e⟩
  by_contra! bad
  have d := Nat.mod_add_div (l-i) m
  rw [Nat.mul_comm] at d
  have lower' := lower ((l-i)%m) (Nat.mod_lt _ hm)
  have large := iter T (i+(l-i)%m) (by omega) ((l-i)/m)
  rw [show i+(l-i)%m+((l-i)/m)*m = l by omega] at large
  omega

/-- A purely local test on an injective path of arithmetic progressions.
At a record with arrival step less than 8, no drop of size at least 8
during the next eight steps gives a usable pair of consecutive records.
Only the AP condition is needed here, with no least-choice condition. -/
theorem small_arrival (inj : Function.Injective a)
    (ap : ∀ i ≥ j, 2*a i=a (i+1)+a (i+2) ∨ 2*a (i+1)=a i+a (i+2) ∨
      2*a (i+2)=a i+a (i+1))
    (rec : ∀ k < j+3, a k < a (j+3)) (rise : a (j+3) < a (j+2)+8)
    (drop : ∀ k, j+3 ≤ k → k ≤ j+10 → a k < a (k+1)+8) :
    ∃ i ≥ j, (∀ l < i, a l < a i) ∧ a i < a (i+1) ∧
      (a (i+1) ≤ a i+3 ∨ a (i+5) ≠ a (i+6)+2*(a (i+1)-a i)) := by
  suffices ok : ∃ i, j ≤ i ∧ i ≤ j+5 ∧ (∀ l < i, a l < a i) ∧ a i < a (i+1) by
    obtain ⟨i,hi,hb,hm,he⟩ := ok
    have low : a (i+5) < a (i+6)+8 := drop (i+5) (by omega) (by omega)
    exact ⟨i,hi,hm,he,by omega⟩
  have fresh' {k l : ℕ} (h : k < l) : a k ≠ a l := inj.ne h.ne
  have m₂ := rec (j+2) (by omega)
  by_cases h₄ : a (j+3) < a (j+4)
  · exact ⟨j+3,by omega,by omega,rec,h₄⟩
  have m₁ := rec (j+1) (by omega)
  have d₃ : a (j+3) < a (j+4)+8 := drop (j+3) le_rfl (by omega)
  have u := ap (j+1) (by omega)
  have v := ap (j+2) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at u v
  have n₁ := fresh' (show j+1 < j+4 by omega)
  by_cases h : a (j+1)+1=a (j+3) ∧ a (j+2)+2=a (j+3)
  · have t := ap j le_rfl
    have m₀ := rec j (by omega)
    refine ⟨j,le_rfl,by omega,?_,by omega⟩
    intro k hk
    have := rec k (by omega)
    have n₀ := fresh' hk
    have n₂ := fresh' (show k < j+1 by omega)
    have n₃ := fresh' (show k < j+2 by omega)
    omega
  have half : 2*a (j+4)=a (j+2)+a (j+3) := by omega
  clear u v n₁ m₁ h h₄ d₃
  by_cases h₂ : a (j+3) ≤ a (j+2)+2
  · refine ⟨j+2,by omega,by omega,?_,m₂⟩
    intro k hk
    have := rec k (by omega)
    have n₂ := fresh' hk
    have n₄ := fresh' (show k < j+4 by omega)
    omega
  have n₂ := fresh' (show j+2 < j+5 by omega)
  have w := ap (j+3) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at w
  by_cases h₅ : a (j+3) < a (j+5)
  · have z := ap (j+4) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at z
    have n₃ := fresh' (show j+3 < j+6 by omega)
    have d₅ : a (j+5) < a (j+6)+8 := drop (j+5) (by omega) (by omega)
    have next : a (j+5) < a (j+6) := by omega
    refine ⟨j+5,by omega,by omega,?_,next⟩
    intro k hk
    by_cases he : k < j+3
    · exact lt_trans (rec _ he) h₅
    rcases (show k=j+3 ∨ k=j+4 by omega) with rfl|rfl <;> omega
  have r : a (j+2)+4=a (j+3) ∧ a (j+4)+2=a (j+3) ∧ a (j+5)+1=a (j+3) := by omega
  clear w n₂ h₅
  have z := ap (j+4) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at z
  have n₃ := fresh' (show j+3 < j+6 by omega)
  have hv : a (j+6)+3=a (j+3) := by omega
  refine ⟨j+2,by omega,by omega,?_,m₂⟩
  intro k hk
  have := rec k (by omega)
  have l₂ := fresh' hk
  have l₄ := fresh' (show k < j+4 by omega)
  have l₅ := fresh' (show k < j+5 by omega)
  have l₆ := fresh' (show k < j+6 by omega)
  omega

/-- A missing value can interfere with some translated adjacent sum
precisely when the gcd divides the original sum. A successful shift has
a representative strictly below the missing value. -/
theorem shift_iff {y m S : ℕ} (hy : 0 < y) (hm : 0 < m) :
    Nat.gcd y m ∣ S ↔ ∃ k < y, y ∣ S + m*k := by
  constructor
  · intro h
    obtain ⟨z,hz,hs⟩ := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr h).symm
    have up : S ≤ z + m*(y*S) := by
      have := Nat.le_mul_of_pos_left S hy
      have := Nat.le_mul_of_pos_left (y*S) hm
      omega
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add up).mp
      (Nat.modEq_add_modulus_mul_iff.mpr hs.symm)
    refine ⟨k%y,Nat.mod_lt _ hy,?_⟩
    apply ((((Nat.mod_modEq k y).mul_left m).add_left S).dvd_iff (dvd_refl y)).mpr
    rw [← hk]
    exact dvd_add (Nat.modEq_zero_iff_dvd.mp hz)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · rintro ⟨k,-,h⟩
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right y m) k)).mp
      ((Nat.gcd_dvd_left y m).trans h)

/-- The remaining AP question does not mention the divisibility
recurrence or its seed. At each late record suppose the arrival rises by
at least 8 or at least one of the next eight steps drops by 8 or more.
Find consecutive records x,y with either y−x ≤ 3 or no drop by exactly
2(y−x) five steps later. A record pair attaining the maximum absolute
step would suffice. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Function.Injective a →
  ∀ b p q : ℕ, 0 < p → 0 < q →
    (∀ i ≥ b, a (i+p) = a i + q) →
    (∀ n ≥ b, ∃ i ≥ n, a i+1 = a (i+1) ∨ a (i+1)+1 = a i) →
    (∀ i ≥ b, (2*a i=a (i+1)+a (i+2) ∨ 2*a (i+1)=a i+a (i+2) ∨
        2*a (i+2)=a i+a (i+1)) ∧
      ∀ y, 0 < y → (∀ j < i+2, a j ≠ y) →
        (2*a i=a (i+1)+y ∨ 2*a (i+1)=a i+y ∨ 2*y=a i+a (i+1)) →
          a (i+2) ≤ y) →
    (∀ j ≥ b, (∀ k < j+3, a k < a (j+3)) →
      a (j+2)+8 ≤ a (j+3) ∨ ∃ k, j+3 ≤ k ∧ k ≤ j+10 ∧ a (k+1)+8 ≤ a k) →
    ∃ i ≥ b, (∀ l < i, a l < a i) ∧ a i < a (i+1) ∧
      (a (i+1) ≤ a i+3 ∨ a (i+5) ≠ a (i+6)+2*(a (i+1)-a i))

/-- A finite prefix obstruction. Read the terms only up to i+m. The three
blocks have offsets [0], [0,2,1] and [0,4,2,3,1]. At a record x ≥ 12,
assume a block followed by x+m. For m=1 require that x−1 has been used.
Exhibit a positive hole below x whose gcd with 2m divides an adjacent
sum of the block, including the pair straddling the boundary. -/
def H2 : Prop :=
  ∀ seed : ℕ, 0 < seed → seed ∉ ({1,2,3,4,6,9} : Finset ℕ) →
  ∀ i m : ℕ, m ∈ ({1,3,5} : Finset ℕ) →
  ∀ a : ℕ → ℕ, a 0 = seed →
    (∀ l, 0 < l → l ≤ i+m → IsLeast {x | Admissible a l x} (a l)) →
    (∀ l < i, a l < a i) → 12 ≤ a i →
    (m=1 → ∃ l < i, a l+1=a i) →
    (∀ r < m, a (i+r) = a i +
      (if m=5 then (if r=1 then 4 else if r=4 then 1 else r)
       else if m=3 then (if r=0 then 0 else 3-r) else r)) →
    a (i+m) = a i + m →
    ∃ y, 0 < y ∧ y < a i ∧ (∀ l < i, a l ≠ y) ∧
      ∃ r < m, Nat.gcd y (2*m) ∣ a (i+r)+a (i+r+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281409_c2.main := by
  intro records obstruction seed hs exc
  obtain ⟨a,g⟩ := construct seed hs
  refine ⟨a,g,?_⟩
  rintro ⟨b,p,q,hp,T⟩
  have inj : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (fresh g l e).elim
    · exact l
    · exact (fresh g l e.symm).elim
  have hq : 0 < q := by
    have := fresh g (show b < b+p by omega)
    rw [T b le_rfl] at this
    omega
  have pair : ∃ i ≥ b+12*p+1, (∀ l < i, a l < a i) ∧ a i < a (i+1) ∧
      (a (i+1) ≤ a i+3 ∨ a (i+5) ≠ a (i+6)+2*(a (i+1)-a i)) := by
    by_contra no
    apply no
    apply records a inj (b+12*p+1) p q hp hq (fun _ h => T _ (by omega))
      (fun n hn => unit g hp hq T n (by omega)) (fun _ h => local_rule g hp T (by omega))
    intro j hj rec
    by_contra! bad
    obtain ⟨i,hi,h⟩ := small_arrival inj (fun n hn => arithmetic g hp T n (by omega))
      rec bad.1 bad.2
    exact no ⟨i,by omega,h⟩
  obtain ⟨i,hi,rec,inc,avoid⟩ := pair
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  change a (j+1) < a (j+2) at inc
  change a (j+2) ≤ a (j+1)+3 ∨ a (j+6) ≠ a (j+7)+2*(a (j+2)-a (j+1)) at avoid
  let d := a (j+2)-a (j+1)
  obtain ⟨m,mem,pat,move⟩ := record_pattern g hs hp hq T (by omega : b+p ≤ j) rec
    (by unfold d;omega : 0 < d) (by unfold d;omega) avoid
  have big : 12 ≤ a (j+1) := by
    have h := rec (b+12*p) (by omega)
    rw [iter T b le_rfl 12] at h
    omega
  have prior : m=1 → ∃ l < j+1, a l+1=a (j+1) := by
    rintro rfl
    exact ⟨j,by omega,record_pre g hp T (by omega) (by decide : 0<1) rec (move _ le_rfl)⟩
  obtain ⟨y,hy,lt,miss,r,-,dv⟩ := obstruction seed hs exc (j+1) m mem a g.1
    (fun l hl _ => g.2 l hl) rec big prior pat (move _ le_rfl)
  have hm : 0 < m := by simp at mem;omega
  obtain ⟨k,-,div⟩ := (shift_iff hy (by omega : 0 < 2*m)).mp dv
  rw [show 2*m*k=2*(k*m) by ring] at div
  obtain ⟨l,hl,el⟩ := prefix_hit g hm
    (fun r hr => by rw [pat r hr]; exact Nat.le_add_right _ _) move hy lt div
  exact miss l hl el

end OMA.R_oeis_a281409_c2_R2

