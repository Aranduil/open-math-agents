import OMAStatements.S_oeis_a270082_c2

/-!
Proof for oeis-a270082-c2 (two-dimensional Rule 62). Known correction: see @pankajarm, pull request #404129 (closed).

Idea: from step 7 on the cell (x, y) off the axes is ON exactly when d = |x| + |y| satisfies d <= t and either d is even or
d >= t - 1; on the axes there is a pattern that depends on t mod 4. This goes by induction on t; by the symmetries of the
square only the cells with 0 <= x <= y need a check. Counting by the value of d gives the closed forms for each class mod 4.
-/

open PowerSeries
open OMA.S_oeis_a270082_c2

namespace OMA.P_oeis_a270082_c2

/-- One step of the rule. -/
def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 62 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


/-- A step commutes with the symmetries of the square. -/
lemma stp_nx (s : ℤ → ℤ → Bool) (h : ∀ x y, s (-x) y = s x y) (x y : ℤ) : stp s (-x) y = stp s x y := by
  unfold stp
  rw [h, show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, h, h, h, h, Nat.add_comm (s (x+1) y).toNat]
lemma stp_ny (s : ℤ → ℤ → Bool) (h : ∀ x y, s x (-y) = s x y) (x y : ℤ) : stp s x (-y) = stp s x y := by
  unfold stp
  rw [h, show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, h, h, h, h]
  congr 2; ring
lemma stp_sw (s : ℤ → ℤ → Bool) (h : ∀ x y, s y x = s x y) (x y : ℤ) : stp s y x = stp s x y := by
  unfold stp
  rw [h x y, h x (y - 1), h x (y + 1), h (x - 1) y, h (x + 1) y]
  congr 2; ring

/-- Two symmetric functions that agree for 0 <= x <= y agree. -/
lemma wedge (f g : ℤ → ℤ → Bool) (fx : ∀ x y, f (-x) y = f x y) (fy : ∀ x y, f x (-y) = f x y)
    (fs : ∀ x y, f y x = f x y) (gx : ∀ x y, g (-x) y = g x y) (gy : ∀ x y, g x (-y) = g x y)
    (gs : ∀ x y, g y x = g x y) (h : ∀ x y, 0 ≤ x → x ≤ y → f x y = g x y) (x y : ℤ) : f x y = g x y := by
  have q : ∀ x y, 0 ≤ x → 0 ≤ y → f x y = g x y := by
    intro x y hx hy
    rcases le_total x y with h' | h'
    · exact h x y hx h'
    · rw [← fs, ← gs]; exact h y x hy h'
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact q x y hx hy
  · rw [← fy, ← gy]; exact q _ _ hx (by omega)
  · rw [← fx, ← gx]; exact q _ _ (by omega) hy
  · rw [← fx, ← gx, ← fy, ← gy]; exact q _ _ (by omega) (by omega)

/-- A background with finitely many exceptions. -/
def xl (b : Bool) (L : List (ℤ × ℤ)) (x y : ℤ) : Bool := if (x, y) ∈ L then !b else b

lemma xl_far (b : Bool) (L : List (ℤ × ℤ)) (K : ℤ) (hL : ∀ p ∈ L, -K < p.1 ∧ p.1 < K ∧ -K < p.2 ∧ p.2 < K) (x y : ℤ)
    (h : K ≤ x ∨ x ≤ -K ∨ K ≤ y ∨ y ≤ -K) : xl b L x y = b := by
  unfold xl
  rw [if_neg]
  intro hm
  have := hL _ hm
  simp only at this
  omega

lemma lstep (b b' : Bool) (L L' : List (ℤ × ℤ)) (K : ℤ) (hL : ∀ p ∈ L, -K < p.1 ∧ p.1 < K ∧ -K < p.2 ∧ p.2 < K)
    (hL' : ∀ p ∈ L', -K < p.1 ∧ p.1 < K ∧ -K < p.2 ∧ p.2 < K) (hb : stp (fun _ _ => b) 0 0 = b')
    (hin : ∀ x ∈ Finset.Icc (-K) K, ∀ y ∈ Finset.Icc (-K) K, stp (xl b L) x y = xl b' L' x y) :
    stp (xl b L) = xl b' L' := by
  funext x y
  by_cases h : K < x ∨ x < -K ∨ K < y ∨ y < -K
  · rw [xl_far b' L' K hL' x y (by omega), ← hb]
    unfold stp
    rw [xl_far b L K hL _ _ (by omega), xl_far b L K hL _ _ (by omega), xl_far b L K hL _ _ (by omega),
      xl_far b L K hL _ _ (by omega), xl_far b L K hL _ _ (by omega)]
  · exact hin x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega))

/-- Folding a sum over -n..n of a function of the absolute value. -/
lemma fold (g : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), g (((i : ℤ) - n).natAbs) = g 0 + 2 * ∑ u ∈ Finset.range n, g (u + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ (fun u => g (u + 1)) n,
      Finset.sum_congr rfl (g := fun i : ℕ => g (((i : ℤ) - n).natAbs)) (fun i _ => by congr 1; omega), ih,
      show (((2 * n + 1 + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega,
      show (((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega]
    ring

/-- Summing a triangle by diagonals. -/
lemma tri (G : ℕ → ℤ) (N : ℕ) :
    ∑ u ∈ Finset.range N, ∑ v ∈ Finset.range (N - u), G (u + v) = ∑ d ∈ Finset.range N, ((d : ℤ) + 1) * G d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun d : ℕ => ((d : ℤ) + 1) * G d), ← ih,
      Finset.sum_congr rfl (g := fun u => (∑ v ∈ Finset.range (N - u), G (u + v)) + G N) (fun u hu => ?_),
      Finset.sum_add_distrib, Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_zero]
    · simp
    · have := Finset.mem_range.mp hu
      rw [show N + 1 - u = (N - u) + 1 by omega, Finset.sum_range_succ, show u + (N - u) = N by omega]

/-- The pattern on the axes at distance u from the origin; it depends on t mod 4. -/
def A (t u : ℕ) : Bool := decide (2 ≤ u ∧ u ≤ t ∧ (t ≤ u + 1 ∨ (u % 2 = 0 ∧ ((t % 4 = 0 ∧ u + 6 ≤ t) ∨
  (t % 4 = 1 ∧ u + 7 ≤ t) ∨ (t % 4 = 2 ∧ u + 4 ≤ t) ∨ (t % 4 = 3 ∧ u + 5 ≤ t))) ∨
  (t % 4 = 1 ∧ u + 4 = t) ∨ (t % 4 = 2 ∧ u + 5 = t)))

/-- The pattern off the axes at distance d = |x| + |y|. -/
def B (t d : ℕ) : Bool := decide (d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1))

lemma A_t (t u : ℕ) (h : A t u = true) : 2 ≤ u ∧ u ≤ t ∧ (t ≤ u + 1 ∨ (u % 2 = 0 ∧ ((t % 4 = 0 ∧ u + 6 ≤ t) ∨
  (t % 4 = 1 ∧ u + 7 ≤ t) ∨ (t % 4 = 2 ∧ u + 4 ≤ t) ∨ (t % 4 = 3 ∧ u + 5 ≤ t))) ∨
  (t % 4 = 1 ∧ u + 4 = t) ∨ (t % 4 = 2 ∧ u + 5 = t)) := of_decide_eq_true h
lemma A_f (t u : ℕ) (h : A t u = false) : ¬ (2 ≤ u ∧ u ≤ t ∧ (t ≤ u + 1 ∨ (u % 2 = 0 ∧ ((t % 4 = 0 ∧ u + 6 ≤ t) ∨
  (t % 4 = 1 ∧ u + 7 ≤ t) ∨ (t % 4 = 2 ∧ u + 4 ≤ t) ∨ (t % 4 = 3 ∧ u + 5 ≤ t))) ∨
  (t % 4 = 1 ∧ u + 4 = t) ∨ (t % 4 = 2 ∧ u + 5 = t))) := of_decide_eq_false h
lemma B_t (t d : ℕ) (h : B t d = true) : d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1) := of_decide_eq_true h
lemma B_f (t d : ℕ) (h : B t d = false) : ¬ (d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1)) := of_decide_eq_false h

/-- The pattern. -/
def W (t u v : ℕ) : Bool := if u = 0 ∨ v = 0 then A t (u + v) else B t (u + v)
def Wz (t : ℕ) (x y : ℤ) : Bool := W t x.natAbs y.natAbs

lemma W0 (t v : ℕ) : W t 0 v = A t v := by simp [W]
lemma W1 (t u : ℕ) : W t u 0 = A t u := by simp [W]
lemma W2 (t u v : ℕ) : W t (u + 1) (v + 1) = B t (u + 1 + (v + 1)) := by simp [W]

set_option maxHeartbeats 1600000 in
lemma v00 (t : ℕ) (ht : 7 ≤ t) : Nat.testBit 62 ((A t 0).toNat + 2 * ((A t 1).toNat + (A t 1).toNat +
    (A t 1).toNat + (A t 1).toNat)) = A (t + 1) 0 := by
  generalize e0 : A t 0 = b0; generalize e1 : A t 1 = b1; generalize e2 : A (t + 1) 0 = b2
  cases b0 <;> cases b1 <;> cases b2 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := A_f _ _ e0 | replace e0 := A_t _ _ e0
     first | replace e1 := A_f _ _ e1 | replace e1 := A_t _ _ e1
     first | replace e2 := A_f _ _ e2 | replace e2 := A_t _ _ e2
     omega)

set_option maxHeartbeats 1600000 in
lemma v0 (t v : ℕ) (ht : 7 ≤ t) : Nat.testBit 62 ((A t (v + 1)).toNat + 2 * ((B t (v + 2)).toNat + (B t (v + 2)).toNat +
    (A t v).toNat + (A t (v + 2)).toNat)) = A (t + 1) (v + 1) := by
  have hr : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  have hc : v = 0 ∨ (v % 2 = 0 ∧ 2 ≤ v ∧ v + 9 ≤ t) ∨ (v % 2 = 1 ∧ v + 9 ≤ t) ∨ t + 2 ≤ v ∨
    t + 1 = v ∨ t = v ∨ (t = v + 1 ∧ 1 ≤ v) ∨ (t = v + 2 ∧ 1 ≤ v) ∨ (t = v + 3 ∧ 1 ≤ v) ∨ (t = v + 4 ∧ 1 ≤ v) ∨ (t = v + 5 ∧ 1 ≤ v) ∨ (t = v + 6 ∧ 1 ≤ v) ∨ (t = v + 7 ∧ 1 ≤ v) ∨ (t = v + 8 ∧ 1 ≤ v) := by omega
  rcases hr with hr | hr | hr | hr <;> rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
  (
    first
    | rw [show A t (v + 1) = true from decide_eq_true (by omega)]
    | rw [show A t (v + 1) = false from decide_eq_false (by omega)]
    first
    | rw [show B t (v + 2) = true from decide_eq_true (by omega)]
    | rw [show B t (v + 2) = false from decide_eq_false (by omega)]
    first
    | rw [show A t v = true from decide_eq_true (by omega)]
    | rw [show A t v = false from decide_eq_false (by omega)]
    first
    | rw [show A t (v + 2) = true from decide_eq_true (by omega)]
    | rw [show A t (v + 2) = false from decide_eq_false (by omega)]
    first
    | rw [show A (t + 1) (v + 1) = true from decide_eq_true (by omega)]
    | rw [show A (t + 1) (v + 1) = false from decide_eq_false (by omega)]
    rfl)

set_option maxHeartbeats 1600000 in
lemma v11 (t : ℕ) (ht : 7 ≤ t) : Nat.testBit 62 ((B t 2).toNat + 2 * ((A t 1).toNat + (B t 3).toNat +
    (A t 1).toNat + (B t 3).toNat)) = B (t + 1) 2 := by
  generalize e0 : B t 2 = b0; generalize e1 : A t 1 = b1; generalize e2 : B t 3 = b2; generalize e3 : B (t + 1) 2 = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := B_f _ _ e0 | replace e0 := B_t _ _ e0
     first | replace e1 := A_f _ _ e1 | replace e1 := A_t _ _ e1
     first | replace e2 := B_f _ _ e2 | replace e2 := B_t _ _ e2
     first | replace e3 := B_f _ _ e3 | replace e3 := B_t _ _ e3
     omega)

set_option maxHeartbeats 1600000 in
lemma v1 (t v : ℕ) (ht : 7 ≤ t) : Nat.testBit 62 ((B t (v + 3)).toNat + 2 * ((A t (v + 2)).toNat + (B t (v + 4)).toNat +
    (B t (v + 2)).toNat + (B t (v + 4)).toNat)) = B (t + 1) (v + 3) := by
  generalize e0 : B t (v + 3) = b0; generalize e1 : A t (v + 2) = b1; generalize e2 : B t (v + 4) = b2; generalize e3 : B t (v + 2) = b3; generalize e4 : B (t + 1) (v + 3) = b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := B_f _ _ e0 | replace e0 := B_t _ _ e0
     first | replace e1 := A_f _ _ e1 | replace e1 := A_t _ _ e1
     first | replace e2 := B_f _ _ e2 | replace e2 := B_t _ _ e2
     first | replace e3 := B_f _ _ e3 | replace e3 := B_t _ _ e3
     first | replace e4 := B_f _ _ e4 | replace e4 := B_t _ _ e4
     omega)

set_option maxHeartbeats 1600000 in
lemma v2 (t d : ℕ) (ht : 7 ≤ t) : Nat.testBit 62 ((B t (d + 1)).toNat + 2 * ((B t d).toNat + (B t (d + 2)).toNat +
    (B t d).toNat + (B t (d + 2)).toNat)) = B (t + 1) (d + 1) := by
  generalize e0 : B t (d + 1) = b0; generalize e1 : B t d = b1; generalize e2 : B t (d + 2) = b2; generalize e3 : B (t + 1) (d + 1) = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := B_f _ _ e0 | replace e0 := B_t _ _ e0
     first | replace e1 := B_f _ _ e1 | replace e1 := B_t _ _ e1
     first | replace e2 := B_f _ _ e2 | replace e2 := B_t _ _ e2
     first | replace e3 := B_f _ _ e3 | replace e3 := B_t _ _ e3
     omega)

lemma W_sw (t u v : ℕ) : W t v u = W t u v := by simp only [W, or_comm, Nat.add_comm]
lemma Wz_nx (t : ℕ) (x y : ℤ) : Wz t (-x) y = Wz t x y := by simp only [Wz, Int.natAbs_neg]
lemma Wz_ny (t : ℕ) (x y : ℤ) : Wz t x (-y) = Wz t x y := by simp only [Wz, Int.natAbs_neg]
lemma Wz_sw (t : ℕ) (x y : ℤ) : Wz t y x = Wz t x y := W_sw _ _ _

lemma step_W (t : ℕ) (ht : 7 ≤ t) : ∀ x y, stp (Wz t) x y = Wz (t + 1) x y := by
  refine wedge _ _ (stp_nx _ (Wz_nx t)) (stp_ny _ (Wz_ny t)) (stp_sw _ (Wz_sw t)) (Wz_nx _) (Wz_ny _) (Wz_sw _) ?_
  intro x y hx hxy
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le (hx.trans hxy)
  unfold stp Wz
  rcases u with _ | _ | u
  · rcases v with _ | v
    · have q0 : W t (((0 : ℕ) : ℤ)).natAbs (((0 : ℕ) : ℤ)).natAbs = A t 0 :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = 0 by omega)).trans (by rw [W0])
      have q1 : W t ((((0 : ℕ) : ℤ) - 1)).natAbs (((0 : ℕ) : ℤ)).natAbs = A t 1 :=
        (congrArg₂ (W t) (show _ = 1 by omega) (show _ = 0 by omega)).trans (by rw [W1])
      have q2 : W t ((((0 : ℕ) : ℤ) + 1)).natAbs (((0 : ℕ) : ℤ)).natAbs = A t 1 :=
        (congrArg₂ (W t) (show _ = 1 by omega) (show _ = 0 by omega)).trans (by rw [W1])
      have q3 : W t (((0 : ℕ) : ℤ)).natAbs ((((0 : ℕ) : ℤ) - 1)).natAbs = A t 1 :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = 1 by omega)).trans (by rw [W0])
      have q4 : W t (((0 : ℕ) : ℤ)).natAbs ((((0 : ℕ) : ℤ) + 1)).natAbs = A t 1 :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = 1 by omega)).trans (by rw [W0])
      have q5 : W (t + 1) (((0 : ℕ) : ℤ)).natAbs (((0 : ℕ) : ℤ)).natAbs = A (t + 1) 0 :=
        (congrArg₂ (W (t + 1)) (show _ = 0 by omega) (show _ = 0 by omega)).trans (by rw [W0])
      rw [q0, q1, q2, q3, q4, q5]
      exact v00 t ht
    · have q0 : W t (((0 : ℕ) : ℤ)).natAbs (((v + 1 : ℕ) : ℤ)).natAbs = A t (v + 1) :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = v + 1 by omega)).trans (by rw [W0])
      have q1 : W t ((((0 : ℕ) : ℤ) - 1)).natAbs (((v + 1 : ℕ) : ℤ)).natAbs = B t (v + 2) :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = v + 1 by omega)).trans (by rw [W2, show 0 + 1 + (v + 1) = v + 2 by ring])
      have q2 : W t ((((0 : ℕ) : ℤ) + 1)).natAbs (((v + 1 : ℕ) : ℤ)).natAbs = B t (v + 2) :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = v + 1 by omega)).trans (by rw [W2, show 0 + 1 + (v + 1) = v + 2 by ring])
      have q3 : W t (((0 : ℕ) : ℤ)).natAbs ((((v + 1 : ℕ) : ℤ) - 1)).natAbs = A t v :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = v by omega)).trans (by rw [W0])
      have q4 : W t (((0 : ℕ) : ℤ)).natAbs ((((v + 1 : ℕ) : ℤ) + 1)).natAbs = A t (v + 2) :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = v + 2 by omega)).trans (by rw [W0])
      have q5 : W (t + 1) (((0 : ℕ) : ℤ)).natAbs (((v + 1 : ℕ) : ℤ)).natAbs = A (t + 1) (v + 1) :=
        (congrArg₂ (W (t + 1)) (show _ = 0 by omega) (show _ = v + 1 by omega)).trans (by rw [W0])
      rw [q0, q1, q2, q3, q4, q5]
      exact v0 t v ht
  · rcases v with _ | _ | v
    · exfalso; omega
    · have q0 : W t (((0 + 1 : ℕ) : ℤ)).natAbs (((0 + 1 : ℕ) : ℤ)).natAbs = B t 2 :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = 0 + 1 by omega)).trans (by rw [W2])
      have q1 : W t ((((0 + 1 : ℕ) : ℤ) - 1)).natAbs (((0 + 1 : ℕ) : ℤ)).natAbs = A t 1 :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = 1 by omega)).trans (by rw [W0])
      have q2 : W t ((((0 + 1 : ℕ) : ℤ) + 1)).natAbs (((0 + 1 : ℕ) : ℤ)).natAbs = B t 3 :=
        (congrArg₂ (W t) (show _ = 1 + 1 by omega) (show _ = 0 + 1 by omega)).trans (by rw [W2])
      have q3 : W t (((0 + 1 : ℕ) : ℤ)).natAbs ((((0 + 1 : ℕ) : ℤ) - 1)).natAbs = A t 1 :=
        (congrArg₂ (W t) (show _ = 1 by omega) (show _ = 0 by omega)).trans (by rw [W1])
      have q4 : W t (((0 + 1 : ℕ) : ℤ)).natAbs ((((0 + 1 : ℕ) : ℤ) + 1)).natAbs = B t 3 :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = 1 + 1 by omega)).trans (by rw [W2])
      have q5 : W (t + 1) (((0 + 1 : ℕ) : ℤ)).natAbs (((0 + 1 : ℕ) : ℤ)).natAbs = B (t + 1) 2 :=
        (congrArg₂ (W (t + 1)) (show _ = 0 + 1 by omega) (show _ = 0 + 1 by omega)).trans (by rw [W2])
      rw [q0, q1, q2, q3, q4, q5]
      exact v11 t ht
    · have q0 : W t (((0 + 1 : ℕ) : ℤ)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B t (v + 3) :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show 0 + 1 + (v + 1 + 1) = v + 3 by ring])
      have q1 : W t ((((0 + 1 : ℕ) : ℤ) - 1)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = A t (v + 2) :=
        (congrArg₂ (W t) (show _ = 0 by omega) (show _ = v + 2 by omega)).trans (by rw [W0])
      have q2 : W t ((((0 + 1 : ℕ) : ℤ) + 1)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B t (v + 4) :=
        (congrArg₂ (W t) (show _ = 1 + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show 1 + 1 + (v + 1 + 1) = v + 4 by ring])
      have q3 : W t (((0 + 1 : ℕ) : ℤ)).natAbs ((((v + 1 + 1 : ℕ) : ℤ) - 1)).natAbs = B t (v + 2) :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = v + 1 by omega)).trans (by rw [W2, show 0 + 1 + (v + 1) = v + 2 by ring])
      have q4 : W t (((0 + 1 : ℕ) : ℤ)).natAbs ((((v + 1 + 1 : ℕ) : ℤ) + 1)).natAbs = B t (v + 4) :=
        (congrArg₂ (W t) (show _ = 0 + 1 by omega) (show _ = v + 2 + 1 by omega)).trans (by rw [W2, show 0 + 1 + (v + 2 + 1) = v + 4 by ring])
      have q5 : W (t + 1) (((0 + 1 : ℕ) : ℤ)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B (t + 1) (v + 3) :=
        (congrArg₂ (W (t + 1)) (show _ = 0 + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show 0 + 1 + (v + 1 + 1) = v + 3 by ring])
      rw [q0, q1, q2, q3, q4, q5]
      exact v1 t v ht
  · rcases v with _ | _ | v
    · exfalso; omega
    · exfalso; omega
    · have q0 : W t (((u + 1 + 1 : ℕ) : ℤ)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B t (u + v + 3 + 1) :=
        (congrArg₂ (W t) (show _ = u + 1 + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show u + 1 + 1 + (v + 1 + 1) = u + v + 3 + 1 by ring])
      have q1 : W t ((((u + 1 + 1 : ℕ) : ℤ) - 1)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B t (u + v + 3) :=
        (congrArg₂ (W t) (show _ = u + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show u + 1 + (v + 1 + 1) = u + v + 3 by ring])
      have q2 : W t ((((u + 1 + 1 : ℕ) : ℤ) + 1)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B t (u + v + 3 + 2) :=
        (congrArg₂ (W t) (show _ = u + 2 + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show u + 2 + 1 + (v + 1 + 1) = u + v + 3 + 2 by ring])
      have q3 : W t (((u + 1 + 1 : ℕ) : ℤ)).natAbs ((((v + 1 + 1 : ℕ) : ℤ) - 1)).natAbs = B t (u + v + 3) :=
        (congrArg₂ (W t) (show _ = u + 1 + 1 by omega) (show _ = v + 1 by omega)).trans (by rw [W2, show u + 1 + 1 + (v + 1) = u + v + 3 by ring])
      have q4 : W t (((u + 1 + 1 : ℕ) : ℤ)).natAbs ((((v + 1 + 1 : ℕ) : ℤ) + 1)).natAbs = B t (u + v + 3 + 2) :=
        (congrArg₂ (W t) (show _ = u + 1 + 1 by omega) (show _ = v + 2 + 1 by omega)).trans (by rw [W2, show u + 1 + 1 + (v + 2 + 1) = u + v + 3 + 2 by ring])
      have q5 : W (t + 1) (((u + 1 + 1 : ℕ) : ℤ)).natAbs (((v + 1 + 1 : ℕ) : ℤ)).natAbs = B (t + 1) (u + v + 3 + 1) :=
        (congrArg₂ (W (t + 1)) (show _ = u + 1 + 1 by omega) (show _ = v + 1 + 1 by omega)).trans (by rw [W2, show u + 1 + 1 + (v + 1 + 1) = u + v + 3 + 1 by ring])
      rw [q0, q1, q2, q3, q4, q5]
      exact v2 t (u + v + 3) ht

/-- Counting a function of |x| + |y| over the open quadrant, by diagonals. -/
lemma quad (F : ℕ → ℤ) (n : ℕ) (h : ∀ d, n < d → F d = 0) :
    ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, F (u + 1 + (v + 1)) = ∑ d ∈ Finset.range n, (d : ℤ) * F (d + 1) := by
  have t := tri (fun d => F (d + 2)) (n - 1)
  have s : ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, F (u + 1 + (v + 1)) =
      ∑ u ∈ Finset.range (n - 1), ∑ v ∈ Finset.range (n - 1 - u), F (u + v + 2) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_range] at hu
      exact Finset.sum_eq_zero fun v _ => h _ (by omega)
    · intro u hu
      have hu' := Finset.mem_range.mp hu
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
      · intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_range] at hv
        exact h _ (by omega)
      · intro v _
        congr 1; ring
  have r : ∑ d ∈ Finset.range n, (d : ℤ) * F (d + 1) = ∑ d ∈ Finset.range (n - 1), ((d : ℤ) + 1) * F (d + 2) := by
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ']
      simp
  rw [s, t, ← r]

/-- The number of ON cells of the pattern. -/
lemma cntW (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
    ((Wz n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ) =
      4 * ∑ u ∈ Finset.range n, ((A n (u + 1)).toNat : ℤ) + 4 * ∑ d ∈ Finset.range n, (d : ℤ) * ((B n (d + 1)).toNat : ℤ) := by
  unfold Wz
  have e : ∀ u, ∑ j ∈ Finset.range (2 * n + 1), ((W n u ((j : ℤ) - n).natAbs).toNat : ℤ) =
      ((W n u 0).toNat : ℤ) + 2 * ∑ v ∈ Finset.range n, ((W n u (v + 1)).toNat : ℤ) :=
    fun u => fold (fun t => ((W n u t).toNat : ℤ)) n
  simp only [e]
  rw [fold (fun u => ((W n u 0).toNat : ℤ) + 2 * ∑ v ∈ Finset.range n, ((W n u (v + 1)).toNat : ℤ)) n]
  simp only [W0, W1, W2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [quad (fun d => ((B n d).toNat : ℤ)) n (fun d hd => ?_)]
  · have z : A n 0 = false := decide_eq_false (by omega)
    rw [z, Bool.toNat_false]
    push_cast; ring
  · have : B n d = false := decide_eq_false (by omega)
    simp only [this]
    rfl

lemma ev0 (N : ℕ) : ∑ d ∈ Finset.range (2 * N), (if (d + 1) % 2 = 0 then (1 : ℤ) else 0) = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_neg (by omega), if_pos (by omega)]
    push_cast; ring

lemma ev1 (N : ℕ) : ∑ d ∈ Finset.range (2 * N), (d : ℤ) * (if (d + 1) % 2 = 0 then (1 : ℤ) else 0) = (N : ℤ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_neg (by omega), if_pos (by omega)]
    push_cast; ring

lemma one_of {b : Bool} (h : b = true) : ((b.toNat : ℕ) : ℤ) = 1 := by rw [h]; rfl
lemma zero_of {b : Bool} (h : b = false) : ((b.toNat : ℕ) : ℤ) = 0 := by rw [h]; rfl

lemma headA (t k : ℕ) (h : 4 * k + 7 ≤ t) (h' : t ≤ 4 * k + 10) :
    ∑ u ∈ Finset.range (4 * k + 2), ((A t (u + 1)).toNat : ℤ) = 2 * k + 1 := by
  have e := ev0 (2 * k + 1)
  rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring] at e
  push_cast at e
  rw [← e]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.mp hu
  by_cases c : (u + 1) % 2 = 0
  · rw [if_pos c, one_of (b := A t (u + 1)) (decide_eq_true (by omega))]
  · rw [if_neg c, zero_of (b := A t (u + 1)) (decide_eq_false (by omega))]

lemma headB (t k : ℕ) (h : 4 * k + 7 ≤ t) :
    ∑ d ∈ Finset.range (4 * k + 2), (d : ℤ) * ((B t (d + 1)).toNat : ℤ) = (2 * k + 1) ^ 2 := by
  have e := ev1 (2 * k + 1)
  rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring] at e
  push_cast at e
  rw [← e]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.mp hu
  by_cases c : (u + 1) % 2 = 0
  · rw [if_pos c, one_of (b := B t (u + 1)) (decide_eq_true (by omega))]
  · rw [if_neg c, zero_of (b := B t (u + 1)) (decide_eq_false (by omega))]

def L0 : List (ℤ × ℤ) := [(0, 0)]
def L1 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
def L2 : List (ℤ × ℤ) := [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 0)]
def L3 : List (ℤ × ℤ) := [(-3, 0), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 1), (-1, 2), (0, -3), (0, -2), (0, 2), (0, 3), 
  (1, -2), (1, -1), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (3, 0)]
def L4 : List (ℤ × ℤ) := [(-4, 0), (-3, -1), (-3, 0), (-3, 1), (-2, -2), (-2, -1), (-2, 1), (-2, 2), (-1, -3), (-1, -2), (-1, -1), (-1, 
  1), (-1, 2), (-1, 3), (0, -4), (0, -3), (0, 3), (0, 4), (1, -3), (1, -2), (1, -1), (1, 1), (1, 2), (1, 3), (2, 
  -2), (2, -1), (2, 1), (2, 2), (3, -1), (3, 0), (3, 1), (4, 0)]
def L5 : List (ℤ × ℤ) := [(-5, 0), (-4, -1), (-4, 0), (-4, 1), (-3, -2), (-3, -1), (-3, 1), (-3, 2), (-2, -3), (-2, -2), (-2, 2), (-2, 
  3), (-1, -4), (-1, -3), (-1, -1), (-1, 0), (-1, 1), (-1, 3), (-1, 4), (0, -5), (0, -4), (0, -1), (0, 1), (0, 
  4), (0, 5), (1, -4), (1, -3), (1, -1), (1, 0), (1, 1), (1, 3), (1, 4), (2, -3), (2, -2), (2, 2), (2, 3), (3, 
  -2), (3, -1), (3, 1), (3, 2), (4, -1), (4, 0), (4, 1), (5, 0)]
def L6 : List (ℤ × ℤ) := [(-6, 0), (-5, -1), (-5, 0), (-5, 1), (-4, -2), (-4, -1), (-4, 1), (-4, 2), (-3, -3), (-3, -2), (-3, -1), (-3, 
  1), (-3, 2), (-3, 3), (-2, -4), (-2, -3), (-2, -2), (-2, 0), (-2, 2), (-2, 3), (-2, 4), (-1, -5), (-1, -4), 
  (-1, -3), (-1, -1), (-1, 0), (-1, 1), (-1, 3), (-1, 4), (-1, 5), (0, -6), (0, -5), (0, -2), (0, -1), (0, 1), 
  (0, 2), (0, 5), (0, 6), (1, -5), (1, -4), (1, -3), (1, -1), (1, 0), (1, 1), (1, 3), (1, 4), (1, 5), (2, -4), 
  (2, -3), (2, -2), (2, 0), (2, 2), (2, 3), (2, 4), (3, -3), (3, -2), (3, -1), (3, 1), (3, 2), (3, 3), (4, -2), 
  (4, -1), (4, 1), (4, 2), (5, -1), (5, 0), (5, 1), (6, 0)]
def L7 : List (ℤ × ℤ) := [(-7, 0), (-6, -1), (-6, 0), (-6, 1), (-5, -2), (-5, -1), (-5, 1), (-5, 2), (-4, -3), (-4, -2), (-4, 2), (-4, 
  3), (-3, -4), (-3, -3), (-3, -1), (-3, 1), (-3, 3), (-3, 4), (-2, -5), (-2, -4), (-2, -2), (-2, 0), (-2, 2), 
  (-2, 4), (-2, 5), (-1, -6), (-1, -5), (-1, -3), (-1, -1), (-1, 1), (-1, 3), (-1, 5), (-1, 6), (0, -7), (0, -6), 
  (0, -2), (0, 2), (0, 6), (0, 7), (1, -6), (1, -5), (1, -3), (1, -1), (1, 1), (1, 3), (1, 5), (1, 6), (2, -5), 
  (2, -4), (2, -2), (2, 0), (2, 2), (2, 4), (2, 5), (3, -4), (3, -3), (3, -1), (3, 1), (3, 3), (3, 4), (4, -3), 
  (4, -2), (4, 2), (4, 3), (5, -2), (5, -1), (5, 1), (5, 2), (6, -1), (6, 0), (6, 1), (7, 0)]

lemma st_succ (n : ℕ) : state (n + 1) = stp (state n) := by
  funext x y
  unfold stp
  rw [state, ca]
  congr 1
  ring


lemma s0 : state 0 = xl false L0 := by
  funext x y
  simp only [state, xl, L0, List.mem_singleton, Prod.mk.injEq, Bool.not_false]
  by_cases h : x = 0 ∧ y = 0 <;> simp [h]
lemma s1 : state 1 = xl false L1 := by
  rw [st_succ, s0]
  exact lstep _ _ _ _ 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s2 : state 2 = xl false L2 := by
  rw [st_succ, s1]
  exact lstep _ _ _ _ 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s3 : state 3 = xl false L3 := by
  rw [st_succ, s2]
  exact lstep _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s4 : state 4 = xl false L4 := by
  rw [st_succ, s3]
  exact lstep _ _ _ _ 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s5 : state 5 = xl false L5 := by
  rw [st_succ, s4]
  exact lstep _ _ _ _ 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s6 : state 6 = xl false L6 := by
  rw [st_succ, s5]
  exact lstep _ _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s7 : state 7 = xl false L7 := by
  rw [st_succ, s6]
  exact lstep _ _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s7' : state 7 = Wz 7 := by
  rw [s7]
  funext x y
  by_cases h : 8 ≤ x ∨ x ≤ -8 ∨ 8 ≤ y ∨ y ≤ -8
  · rw [xl_far _ _ 8 (by decide +kernel) x y h]
    symm
    unfold Wz W
    split_ifs
    · exact decide_eq_false (by omega)
    · exact decide_eq_false (by omega)
  · have q : ∀ x ∈ Finset.Icc (-8 : ℤ) 8, ∀ y ∈ Finset.Icc (-8 : ℤ) 8, xl false L7 x y = Wz 7 x y := by decide +kernel
    exact q x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega))

lemma st_all (n : ℕ) : state (n + 7) = Wz (n + 7) := by
  induction n with
  | zero => exact s7'
  | succ n ih =>
    rw [show n + 1 + 7 = n + 7 + 1 by ring, st_succ, ih]
    funext x y
    exact step_W (n + 7) (by omega) x y

/-- The number of ON cells in the square at step n. -/
def cnt (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
  ((state n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma c0 : cnt 0 = 1 := by
  unfold cnt
  rw [s0]
  decide +kernel
lemma c1 : cnt 1 = 5 := by
  unfold cnt
  rw [s1]
  decide +kernel
lemma c2 : cnt 2 = 12 := by
  unfold cnt
  rw [s2]
  decide +kernel
lemma c3 : cnt 3 = 20 := by
  unfold cnt
  rw [s3]
  decide +kernel
lemma c4 : cnt 4 = 32 := by
  unfold cnt
  rw [s4]
  decide +kernel
lemma c5 : cnt 5 = 44 := by
  unfold cnt
  rw [s5]
  decide +kernel
lemma c6 : cnt 6 = 68 := by
  unfold cnt
  rw [s6]
  decide +kernel

lemma C7 (k : ℕ) : cnt (4 * k + 7) = (16) * (k : ℤ) ^ 2 + (72) * (k : ℤ) + (72) := by
  unfold cnt
  rw [show 4 * k + 7 = 4 * k + 0 + 7 by ring, st_all, cntW]
  rw [show 4 * k + 0 + 7 = 4 * k + 7 by ring]
  have a0 : ((A (4 * k + 7) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b0 : ((B (4 * k + 7) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a1 : ((A (4 * k + 7) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b1 : ((B (4 * k + 7) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a2 : ((A (4 * k + 7) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b2 : ((B (4 * k + 7) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a3 : ((A (4 * k + 7) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b3 : ((B (4 * k + 7) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a4 : ((A (4 * k + 7) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b4 : ((B (4 * k + 7) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have hA : ∑ u ∈ Finset.range (4 * k + 7), ((A (4 * k + 7) (u + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun u => ((A (4 * k + 7) (u + 1)).toNat : ℤ)) (4 * k + 2) 5
  have hB : ∑ d ∈ Finset.range (4 * k + 7), (d : ℤ) * ((B (4 * k + 7) (d + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun d => (d : ℤ) * ((B (4 * k + 7) (d + 1)).toNat : ℤ)) (4 * k + 2) 5
  rw [hA, hB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, headA (4 * k + 7) k (by omega) (by omega), headB (4 * k + 7) k (by omega), a0, b0, a1, b1, a2, b2, a3, b3, a4, b4]
  push_cast; ring

lemma C8 (k : ℕ) : cnt (4 * k + 8) = (16) * (k : ℤ) ^ 2 + (88) * (k : ℤ) + (100) := by
  unfold cnt
  rw [show 4 * k + 8 = 4 * k + 1 + 7 by ring, st_all, cntW]
  rw [show 4 * k + 1 + 7 = 4 * k + 8 by ring]
  have a0 : ((A (4 * k + 8) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b0 : ((B (4 * k + 8) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a1 : ((A (4 * k + 8) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b1 : ((B (4 * k + 8) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a2 : ((A (4 * k + 8) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b2 : ((B (4 * k + 8) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a3 : ((A (4 * k + 8) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b3 : ((B (4 * k + 8) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a4 : ((A (4 * k + 8) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b4 : ((B (4 * k + 8) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a5 : ((A (4 * k + 8) (4 * k + 2 + 5 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b5 : ((B (4 * k + 8) (4 * k + 2 + 5 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have hA : ∑ u ∈ Finset.range (4 * k + 8), ((A (4 * k + 8) (u + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun u => ((A (4 * k + 8) (u + 1)).toNat : ℤ)) (4 * k + 2) 6
  have hB : ∑ d ∈ Finset.range (4 * k + 8), (d : ℤ) * ((B (4 * k + 8) (d + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun d => (d : ℤ) * ((B (4 * k + 8) (d + 1)).toNat : ℤ)) (4 * k + 2) 6
  rw [hA, hB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, headA (4 * k + 8) k (by omega) (by omega), headB (4 * k + 8) k (by omega), a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5]
  push_cast; ring

lemma C9 (k : ℕ) : cnt (4 * k + 9) = (16) * (k : ℤ) ^ 2 + (88) * (k : ℤ) + (112) := by
  unfold cnt
  rw [show 4 * k + 9 = 4 * k + 2 + 7 by ring, st_all, cntW]
  rw [show 4 * k + 2 + 7 = 4 * k + 9 by ring]
  have a0 : ((A (4 * k + 9) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b0 : ((B (4 * k + 9) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a1 : ((A (4 * k + 9) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b1 : ((B (4 * k + 9) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a2 : ((A (4 * k + 9) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b2 : ((B (4 * k + 9) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a3 : ((A (4 * k + 9) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b3 : ((B (4 * k + 9) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a4 : ((A (4 * k + 9) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b4 : ((B (4 * k + 9) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a5 : ((A (4 * k + 9) (4 * k + 2 + 5 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b5 : ((B (4 * k + 9) (4 * k + 2 + 5 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a6 : ((A (4 * k + 9) (4 * k + 2 + 6 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b6 : ((B (4 * k + 9) (4 * k + 2 + 6 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have hA : ∑ u ∈ Finset.range (4 * k + 9), ((A (4 * k + 9) (u + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun u => ((A (4 * k + 9) (u + 1)).toNat : ℤ)) (4 * k + 2) 7
  have hB : ∑ d ∈ Finset.range (4 * k + 9), (d : ℤ) * ((B (4 * k + 9) (d + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun d => (d : ℤ) * ((B (4 * k + 9) (d + 1)).toNat : ℤ)) (4 * k + 2) 7
  rw [hA, hB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, headA (4 * k + 9) k (by omega) (by omega), headB (4 * k + 9) k (by omega), a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6]
  push_cast; ring

lemma C10 (k : ℕ) : cnt (4 * k + 10) = (16) * (k : ℤ) ^ 2 + (104) * (k : ℤ) + (156) := by
  unfold cnt
  rw [show 4 * k + 10 = 4 * k + 3 + 7 by ring, st_all, cntW]
  rw [show 4 * k + 3 + 7 = 4 * k + 10 by ring]
  have a0 : ((A (4 * k + 10) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b0 : ((B (4 * k + 10) (4 * k + 2 + 0 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a1 : ((A (4 * k + 10) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b1 : ((B (4 * k + 10) (4 * k + 2 + 1 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a2 : ((A (4 * k + 10) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b2 : ((B (4 * k + 10) (4 * k + 2 + 2 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a3 : ((A (4 * k + 10) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b3 : ((B (4 * k + 10) (4 * k + 2 + 3 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a4 : ((A (4 * k + 10) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b4 : ((B (4 * k + 10) (4 * k + 2 + 4 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have a5 : ((A (4 * k + 10) (4 * k + 2 + 5 + 1)).toNat : ℤ) = 0 := zero_of (decide_eq_false (by omega))
  have b5 : ((B (4 * k + 10) (4 * k + 2 + 5 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a6 : ((A (4 * k + 10) (4 * k + 2 + 6 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b6 : ((B (4 * k + 10) (4 * k + 2 + 6 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have a7 : ((A (4 * k + 10) (4 * k + 2 + 7 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have b7 : ((B (4 * k + 10) (4 * k + 2 + 7 + 1)).toNat : ℤ) = 1 := one_of (decide_eq_true (by omega))
  have hA : ∑ u ∈ Finset.range (4 * k + 10), ((A (4 * k + 10) (u + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun u => ((A (4 * k + 10) (u + 1)).toNat : ℤ)) (4 * k + 2) 8
  have hB : ∑ d ∈ Finset.range (4 * k + 10), (d : ℤ) * ((B (4 * k + 10) (d + 1)).toNat : ℤ) = _ :=
    Finset.sum_range_add (fun d => (d : ℤ) * ((B (4 * k + 10) (d + 1)).toNat : ℤ)) (4 * k + 2) 8
  rw [hA, hB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, headA (4 * k + 10) k (by omega) (by omega), headB (4 * k + 10) k (by omega), a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7]
  push_cast; ring

lemma C6 (k : ℕ) : cnt (4 * k + 6) = (16) * (k : ℤ) ^ 2 + (72) * (k : ℤ) + (68) := by
  rcases k with _ | k
  · rw [show 4 * 0 + 6 = 6 by rfl, c6]; norm_num
  · rw [show 4 * (k + 1) + 6 = 4 * k + 10 by ring, C10]; push_cast; ring

lemma cnt_eq (n : ℕ) : (on n : ℤ) = cnt n := by
  unfold on cnt
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases state n ((i : ℤ) - n) ((j : ℤ) - n) <;> rfl

lemma a_def (n : ℕ) : a n = cnt (n + 1) - cnt n := by
  unfold a
  rw [cnt_eq, cnt_eq]
lemma a0 : a 0 = 4 := by rw [a_def, c1, c0]; norm_num
lemma a1 : a 1 = 7 := by rw [a_def, c2, c1]; norm_num
lemma a2 : a 2 = 8 := by rw [a_def, c3, c2]; norm_num
lemma a3 : a 3 = 12 := by rw [a_def, c4, c3]; norm_num
lemma a4 : a 4 = 12 := by rw [a_def, c5, c4]; norm_num
lemma a5 : a 5 = 24 := by rw [a_def, c6, c5]; norm_num

lemma d6 (k : ℕ) : a (4 * k + 6) = (4) := by
  rw [a_def, show 4 * k + 6 + 1 = 4 * k + 7 by ring, C7, C6]; ring

lemma d7 (k : ℕ) : a (4 * k + 7) = (16) * (k : ℤ) + (28) := by
  rw [a_def, show 4 * k + 7 + 1 = 4 * k + 8 by ring, C8, C7]; ring

lemma d8 (k : ℕ) : a (4 * k + 8) = (12) := by
  rw [a_def, show 4 * k + 8 + 1 = 4 * k + 9 by ring, C9, C8]; ring

lemma d9 (k : ℕ) : a (4 * k + 9) = (16) * (k : ℤ) + (44) := by
  rw [a_def, show 4 * k + 9 + 1 = 4 * k + 10 by ring, C10, C9]; ring

lemma a6 : a 6 = 4 := by
  have h : a 6 = _ := d6 0
  norm_num at h
  exact h
lemma a7 : a 7 = 28 := by
  have h : a 7 = _ := d7 0
  norm_num at h
  exact h
lemma a8 : a 8 = 12 := by
  have h : a 8 = _ := d8 0
  norm_num at h
  exact h
lemma a9 : a 9 = 44 := by
  have h : a 9 = _ := d9 0
  norm_num at h
  exact h
lemma a10 : a 10 = 4 := by
  have h : a 10 = _ := d6 1
  norm_num at h
  exact h
lemma a11 : a 11 = 44 := by
  have h : a 11 = _ := d7 1
  norm_num at h
  exact h

lemma rec_shift (t : ℕ) : a (t + 12) = a (t + 10) + a (t + 8) - a (t + 6) := by
  obtain ⟨k, hk⟩ : ∃ k, t = 4 * k + 0 ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := ⟨t / 4, by omega⟩
  rcases hk with rfl | rfl | rfl | rfl
  · have h0 := d8 (k + 1)
    rw [show 4 * (k + 1) + 8 = 4 * k + 0 + 12 by ring] at h0
    have h2 := d6 (k + 1)
    rw [show 4 * (k + 1) + 6 = 4 * k + 0 + 10 by ring] at h2
    have h4 := d8 (k + 0)
    rw [show 4 * (k + 0) + 8 = 4 * k + 0 + 8 by ring] at h4
    have h6 := d6 (k + 0)
    rw [show 4 * (k + 0) + 6 = 4 * k + 0 + 6 by ring] at h6
    push_cast at h0 h2 h4 h6
    linarith
  · have h0 := d9 (k + 1)
    rw [show 4 * (k + 1) + 9 = 4 * k + 1 + 12 by ring] at h0
    have h2 := d7 (k + 1)
    rw [show 4 * (k + 1) + 7 = 4 * k + 1 + 10 by ring] at h2
    have h4 := d9 (k + 0)
    rw [show 4 * (k + 0) + 9 = 4 * k + 1 + 8 by ring] at h4
    have h6 := d7 (k + 0)
    rw [show 4 * (k + 0) + 7 = 4 * k + 1 + 6 by ring] at h6
    push_cast at h0 h2 h4 h6
    linarith
  · have h0 := d6 (k + 2)
    rw [show 4 * (k + 2) + 6 = 4 * k + 2 + 12 by ring] at h0
    have h2 := d8 (k + 1)
    rw [show 4 * (k + 1) + 8 = 4 * k + 2 + 10 by ring] at h2
    have h4 := d6 (k + 1)
    rw [show 4 * (k + 1) + 6 = 4 * k + 2 + 8 by ring] at h4
    have h6 := d8 (k + 0)
    rw [show 4 * (k + 0) + 8 = 4 * k + 2 + 6 by ring] at h6
    push_cast at h0 h2 h4 h6
    linarith
  · have h0 := d7 (k + 2)
    rw [show 4 * (k + 2) + 7 = 4 * k + 3 + 12 by ring] at h0
    have h2 := d9 (k + 1)
    rw [show 4 * (k + 1) + 9 = 4 * k + 3 + 10 by ring] at h2
    have h4 := d7 (k + 1)
    rw [show 4 * (k + 1) + 7 = 4 * k + 3 + 8 by ring] at h4
    have h6 := d9 (k + 0)
    rw [show 4 * (k + 0) + 9 = 4 * k + 3 + 6 by ring] at h6
    push_cast at h0 h2 h4 h6
    linarith

lemma gf_expand (f : ℤ⟦X⟧) : f * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) = f - C (1 : ℤ) * (f * X ^ 2) - C (1 : ℤ) * (f * X ^ 4) + C (1 : ℤ) * (f * X ^ 6) := by
  simp only [map_one]; ring

lemma num_eq : (4 + 7 * X + 4 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 5 - 12 * X ^ 6 - X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 11 : ℤ⟦X⟧) = C (4 : ℤ) + C (7 : ℤ) * X + C (4 : ℤ) * X ^ 2 + C (5 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 5 - C (12 : ℤ) * X ^ 6 - C (1 : ℤ) * X ^ 7 + C (4 : ℤ) * X ^ 8 + C (4 : ℤ) * X ^ 9 - C (4 : ℤ) * X ^ 11 := by
  simp only [map_ofNat, map_one, one_mul]

theorem result :
    (∀ n : ℕ, 11 < n → (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      (4 + 7 * X + 4 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 5 - 12 * X ^ 6 - X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 11 : PowerSeries ℤ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 12 := ⟨n - 12, by omega⟩
    have h := rec_shift t
    simp only [show t + 12 - 2 = t + 10 by omega, show t + 12 - 4 = t + 8 by omega, show t + 12 - 6 = t + 6 by omega]
    linarith
  · rw [gf_expand, num_eq]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
    · simp [coeff_X, coeff_one, a0]
    · simp [coeff_X, coeff_one, a0, a1]
    · simp [coeff_X, coeff_one, a0, a1, a2]
    · simp [coeff_X, coeff_one, a0, a1, a2, a3]
    · simp [coeff_X, coeff_one, a0, a1, a2, a3, a4]
    · simp [coeff_X, coeff_one, a0, a1, a2, a3, a4, a5]
    · simp [coeff_X, coeff_one, a0, a1, a2, a3, a4, a5, a6]
    · simp [coeff_X, coeff_one, a1, a2, a3, a4, a5, a6, a7]
    · simp [coeff_X, coeff_one, a2, a3, a4, a5, a6, a7, a8]
    · simp [coeff_X, coeff_one, a3, a4, a5, a6, a7, a8, a9]
    · simp [coeff_X, coeff_one, a4, a5, a6, a7, a8, a9, a10]
    · simp [coeff_X, coeff_one, a5, a6, a7, a8, a9, a10, a11]
    · have h := rec_shift t
      simp only [if_pos (show 2 ≤ t + 12 by omega), show t + 12 - 2 = t + 10 by omega, if_pos (show 4 ≤ t + 12 by omega), show t + 12 - 4 = t + 8 by omega, if_pos (show 6 ≤ t + 12 by omega), show t + 12 - 6 = t + 6 by omega]
      simp
      linarith

end OMA.P_oeis_a270082_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270082_c2.main :=
  OMA.P_oeis_a270082_c2.result
