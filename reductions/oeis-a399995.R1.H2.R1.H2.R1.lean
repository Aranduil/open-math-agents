import OMAReductions.R_oeis_a399995_R1_H2_R1

/-!
A399995, record mismatch: overlap and surplus layers.
Credit: @shika198610 with Codex. The reflection and histogram are those
of the parent reduction. Both record estimates below remain conjectural.

Match two *copies* of the prefix histogram, one reflected about z/2.
M is the maximum number of matches (a central bin can match itself).
On the first side D counts bins with leftovers, L counts leftovers
after the first in each such bin. For any finite integer histogram,
the reflected square discrepancy is at least 2D + 6L, with equality
when the gaps have magnitude at most two. Only the overlap bound and
the relative thickness of the leftover bins use the sequence.
-/
namespace OMA.R_oeis_a399995_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a399995

/-- The maximum matching leaves at least floor(r/3) entries unmatched. -/
def H1 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 128 ≤ r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let I := range l.length
    let g := fun i : ℕ => (l.getD i 0 : ℤ)
    let z := (l.getLast?.getD 0 : ℤ)
    let S := I.image g ∪ I.image (fun i => z - g i)
    let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
    3 * (∑ x ∈ S, min (f x) (f (z-x))) ≤ 2 * (r : ℤ) + 2

/-- Three times the surplus beyond the first layer pays for every
nonempty residual bin with two units to spare. -/
def H2 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 128 ≤ r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let I := range l.length
    let g := fun i : ℕ => (l.getD i 0 : ℤ)
    let z := (l.getLast?.getD 0 : ℤ)
    let S := I.image g ∪ I.image (fun i => z - g i)
    let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
    (∑ x ∈ S, if f (z-x) < f x then (1 : ℤ) else 0) + 2 ≤
      3 * (∑ x ∈ S, max (f x - f (z-x) - 1) 0)

theorem gap (a b : ℤ) :
    let w := fun u v : ℤ => 3*u - 3*min u v + 3*max (u-v-1) 0 -
      (if v < u then 1 else 0)
    w a b + w b a ≤ (a-b)^2 + (b-a)^2 := by
  have aux (d : ℤ) (h : 1 ≤ d) : 6*d - 4 ≤ 2*d^2 := by
    by_cases hd : d = 1
    · subst d; norm_num
    · have h' : 2 ≤ d := by omega
      nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ d-2 by omega)]
  dsimp only
  rcases lt_trichotomy a b with h|h|h
  · rw [if_neg (not_lt.mpr h.le), if_pos h, min_eq_left h.le, min_eq_right h.le,
        max_eq_right (show a-b-1 ≤ 0 by omega), max_eq_left (show 0 ≤ b-a-1 by omega)]
    nlinarith [aux (b-a) (by omega)]
  · subst b; simp
  · rw [if_pos h, if_neg (not_lt.mpr h.le), min_eq_right h.le, min_eq_left h.le,
        max_eq_left (show 0 ≤ a-b-1 by omega), max_eq_right (show b-a-1 ≤ 0 by omega)]
    nlinarith [aux (a-b) (by omega)]

/-- Integer two-layer bound on any reflection-stable finite set. -/
theorem layers (S : Finset ℤ) (z : ℤ) (f : ℤ → ℤ)
    (flip : ∀ x ∈ S, z-x ∈ S) :
    3 * (∑ x ∈ S, f x) - 3 * (∑ x ∈ S, min (f x) (f (z-x))) +
    3 * (∑ x ∈ S, max (f x - f (z-x) - 1) 0) -
    (∑ x ∈ S, if f (z-x) < f x then (1 : ℤ) else 0) ≤
      ∑ x ∈ S, (f x - f (z-x))^2 := by
  let w := fun u v : ℤ => 3*u - 3*min u v + 3*max (u-v-1) 0 -
    (if v < u then 1 else 0)
  have sym (p : ℤ → ℤ → ℤ) :
      (∑ x ∈ S, p (f (z-x)) (f x)) = ∑ x ∈ S, p (f x) (f (z-x)) := by
    apply sum_nbij' (fun x : ℤ => z-x) (fun x : ℤ => z-x)
    · exact flip
    · exact flip
    · intro x _; omega
    · intro x _; omega
    · intro x _; rw [sub_sub_cancel]
  have h : (∑ x ∈ S, (w (f x) (f (z-x)) + w (f (z-x)) (f x))) ≤
      ∑ x ∈ S, ((f x - f (z-x))^2 + (f (z-x) - f x)^2) :=
    sum_le_sum fun x _ => gap (f x) (f (z-x))
  rw [sum_add_distrib, sum_add_distrib, sym w, sym (fun u v => (u-v)^2)] at h
  simp only [w, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  omega

theorem histogram (I : Finset ℕ) (g : ℕ → ℤ) (z : ℤ) :
    let S := I.image g ∪ I.image (fun i => z-g i)
    let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
    (∑ x ∈ S, f x) = I.card := by
  let S := I.image g ∪ I.image (fun i => z-g i)
  let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
  change (∑ x ∈ S, f x) = _
  have ff (x : ℤ) : f x = ∑ j ∈ I, (if g j=x then (1:ℤ) else 0) := by simp [f]
  simp_rw [ff]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ I, (1:ℤ) := by
      apply sum_congr rfl
      intro i hi
      have hgi : g i ∈ S := mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)
      simp [Finset.sum_ite_eq, hgi]
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_oeis_a399995_R1_H2_R1.H2 := by
  intro overlap surplus r hr record high
  have hm := overlap r hr record high
  have hs := surplus r hr record high
  let l := lists (r-1)
  let I := range l.length
  let g := fun i : ℕ => (l.getD i 0 : ℤ)
  let z := (l.getLast?.getD 0 : ℤ)
  let S := I.image g ∪ I.image (fun i => z-g i)
  let f := fun x : ℤ => ((I.filter (fun i => g i=x)).card : ℤ)
  have flip (x : ℤ) (h : x ∈ S) : z-x ∈ S := by
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨i,hi,by ring⟩)
  have len (i : ℕ) : (lists i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [lists, ih]
  have size : I.card = r := by
    rw [show I = range l.length from rfl, card_range]
    unfold l
    rw [len]; omega
  have total : (∑ x ∈ S, f x) = (r:ℤ) := (histogram I g z).trans (by rw [size])
  have estimate := layers S z f flip
  rw [total] at estimate
  change 3 * (∑ x ∈ S, min (f x) (f (z-x))) ≤ 2 * (r : ℤ) + 2 at hm
  change (∑ x ∈ S, if f (z-x) < f x then (1 : ℤ) else 0) + 2 ≤
      3 * (∑ x ∈ S, max (f x - f (z-x) - 1) 0) at hs
  change (r:ℤ) ≤ ∑ x ∈ S, (f x - f (z-x))^2
  omega

end OMA.R_oeis_a399995_R1_H2_R1_H2_R1
