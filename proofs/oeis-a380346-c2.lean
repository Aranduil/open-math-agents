import OMAStatements.S_oeis_a380346_c2
import Mathlib

/-!
# Proof of oeis-a380346-c2

The unit triangles outside the hexagon that touch it form a ring. On side i (i = 0, ..., 5) they are
v 0, b 0, v 1, b 1, ..., b (n-1), v n, where b k has an edge on the hexagon and v k only a vertex; o k is the triangle
behind v k. So a lozenge of a corona is one of L i k = {v i k, next triangle}, R i k = {b i k, v i (k+1)} and
U i k = {v i k, o i k} (`lozenge_cases`). Since every b k is covered once, on side i the L i k with k < s i and the R i k with
k ≥ s i occur, for a number s i ≤ n + 1. This gives a bijection between the coronas and the s : Fin 6 → {0, ..., n + 1} such that
s i = n + 1 implies s (i + 1) = 0 (`Phi_corona`, `surj`). Their number is the trace of the sixth power of a matrix of rank 2, thus
of a 2 x 2 matrix with trace n + 1 and determinant -1 (`card_good`).
-/

namespace OMA.P_oeis_a380346_c2
open OMA.S_oeis_a380346_c2

private inductive Pos
  | v (i : Fin 6) (k : ℕ)
  | b (i : Fin 6) (k : ℕ)
  | o (i : Fin 6) (k : ℕ)

private def pos (n : ℕ) : Pos → Tri
  | .v 0 k => (n, -n - 1 + k, false)
  | .v 1 k => (n - k, k, true)
  | .v 2 k => (-1 - k, n, false)
  | .v 3 k => (-1 - n, n - k, true)
  | .v 4 k => (-1 - n + k, -1 - k, false)
  | .v 5 k => (k, -1 - n, true)
  | .b 0 k => (n, -n + k, true)
  | .b 1 k => (n - k - 1, k, false)
  | .b 2 k => (-1 - k, n, true)
  | .b 3 k => (-1 - n, n - k - 1, false)
  | .b 4 k => (-n + k, -1 - k, true)
  | .b 5 k => (k, -1 - n, false)
  | .o 0 k => (n + 1, -n - 1 + k, true)
  | .o 1 k => (n - k, k, false)
  | .o 2 k => (-1 - k, n + 1, true)
  | .o 3 k => (-2 - n, n - k, false)
  | .o 4 k => (-1 - n + k, -1 - k, true)
  | .o 5 k => (k, -2 - n, false)

private def Valid (n : ℕ) : Pos → Prop
  | .v _ k => k ≤ n
  | .b _ k => k < n
  | .o _ k => k ≤ n

private lemma pos_inj {n : ℕ} {p q : Pos} (hp : Valid n p) (hq : Valid n q)
    (h : pos n p = pos n q) : p = q := by
  rcases p with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ <;> rcases q with ⟨j, m⟩ | ⟨j, m⟩ | ⟨j, m⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [pos, Valid] at * <;> omega

/-- Two triangles share an edge exactly when they are neighbours of opposite orientation. -/
private def Adj : Tri → Tri → Prop
  | (x, y, true), (x', y', false) =>
      (x' = x ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨ (x' = x ∧ y' = y - 1)
  | (x', y', false), (x, y, true) =>
      (x' = x ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨ (x' = x ∧ y' = y - 1)
  | _, _ => False

private lemma card_inter (t u : Tri) (h : t ≠ u) : (verts t ∩ verts u).card = 2 ↔ Adj t u := by
  obtain ⟨x, y, d⟩ := t
  obtain ⟨x', y', d'⟩ := u
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  cases d <;> cases d' <;> simp only [verts, Adj] <;>
    (rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]) <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
    simp only [ne_eq, Prod.mk.injEq, and_true, reduceCtorEq, and_false, not_false_eq_true] at h <;>
    split_ifs <;> simp <;> omega

private lemma self_inter (t : Tri) : (verts t ∩ verts t).card = 3 := by
  obtain ⟨x, y, d⟩ := t
  cases d <;> simp [verts, Finset.card_insert_of_notMem]

private lemma inside_iff (n : ℕ) (x y : ℤ) (d : Bool) : Inside n (x, y, d) ↔
    -n ≤ x ∧ x + 1 ≤ n ∧ -n ≤ y ∧ y + 1 ≤ n ∧
      (if d then -n ≤ x + y ∧ x + y + 1 ≤ n else -n ≤ x + y + 1 ∧ x + y + 2 ≤ n) := by
  cases d <;> simp [Inside, verts, InHexagon, abs_le] <;> omega

private lemma touches_iff (n : ℕ) (x y : ℤ) (d : Bool) : Touches n (x, y, d) ↔
    if d then InHexagon n (x, y) ∨ InHexagon n (x + 1, y) ∨ InHexagon n (x, y + 1)
    else InHexagon n (x + 1, y) ∨ InHexagon n (x, y + 1) ∨ InHexagon n (x + 1, y + 1) := by
  cases d <;> simp [Touches, verts]

/-- Positions on the ring. -/
private def Ring : Pos → Prop
  | .o _ _ => False
  | _ => True

private lemma pos_not_inside {n : ℕ} {p : Pos} (hp : Valid n p) : ¬ Inside n (pos n p) := by
  rcases p with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ <;> fin_cases i <;>
    simp [pos, Valid, inside_iff] at * <;> omega

private lemma pos_touches {n : ℕ} {p : Pos} (hp : Valid n p) (hr : Ring p) :
    Touches n (pos n p) := by
  rcases p with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ <;> first | exact hr.elim | skip
  all_goals fin_cases i <;>
    simp [pos, Valid, touches_iff, InHexagon, abs_le] at * <;> omega

private lemma ring_pos {n : ℕ} {t : Tri} (h1 : Touches n t) (h2 : ¬ Inside n t) :
    ∃ p, Valid n p ∧ Ring p ∧ pos n p = t := by
  obtain ⟨x, y, d⟩ := t
  rw [inside_iff] at h2
  rw [touches_iff] at h1
  cases d
  · simp only [InHexagon, abs_le, Bool.false_eq_true, if_false] at h1 h2
    have : (x = n ∧ -n - 1 ≤ y ∧ y ≤ -1) ∨ (y = n ∧ -n - 1 ≤ x ∧ x ≤ -1) ∨
      (x + y = -n - 2 ∧ x ≤ -1 ∧ y ≤ -1) ∨ (x + y = n - 1 ∧ 0 ≤ x ∧ 0 ≤ y) ∨
      (x = -1 - n ∧ 0 ≤ y ∧ y < n) ∨ (y = -1 - n ∧ 0 ≤ x ∧ x < n) := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨.v 0 (y + n + 1).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.v 2 (-1 - x).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.v 4 (-1 - y).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.b 1 y.toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.b 3 (n - 1 - y).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.b 5 x.toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
  · simp only [InHexagon, abs_le, if_true] at h1 h2
    have : (x + y = n ∧ 0 ≤ x ∧ 0 ≤ y) ∨ (x = -1 - n ∧ 0 ≤ y ∧ y ≤ n) ∨
      (y = -1 - n ∧ 0 ≤ x ∧ x ≤ n) ∨ (x = n ∧ -n ≤ y ∧ y < 0) ∨
      (y = n ∧ -n ≤ x ∧ x < 0) ∨ (x + y = -1 - n ∧ x < 0 ∧ y < 0) := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨.v 1 y.toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.v 3 (n - y).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.v 5 x.toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.b 0 (y + n).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.b 2 (-1 - x).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩
    · exact ⟨.b 4 (-1 - y).toNat, by simp [Valid]; omega, trivial, by simp [pos]; omega⟩

/-- The triangle after `v i k` going round the hexagon. -/
private def nxt (n : ℕ) (i : Fin 6) (k : ℕ) : Pos := if k < n then .b i k else .v (i + 1) 0

private lemma adj_v_b (n k : ℕ) (i : Fin 6) : Adj (pos n (.v i k)) (pos n (.b i k)) := by
  fin_cases i <;> simp [pos, Adj] <;> omega
private lemma adj_b_v (n k : ℕ) (i : Fin 6) : Adj (pos n (.b i k)) (pos n (.v i (k + 1))) := by
  fin_cases i <;> simp [pos, Adj] <;> omega
private lemma adj_v_o (n k : ℕ) (i : Fin 6) : Adj (pos n (.v i k)) (pos n (.o i k)) := by
  fin_cases i <;> simp [pos, Adj] <;> omega
private lemma adj_v_v (n : ℕ) (i : Fin 6) : Adj (pos n (.v i n)) (pos n (.v (i + 1) 0)) := by
  fin_cases i <;> simp [pos, Adj] <;> omega

private lemma add_five_one : ∀ i : Fin 6, i = i + 5 + 1 := by decide

private lemma adj_v {n k : ℕ} {i : Fin 6} (hk : k ≤ n) {u : Tri}
    (h : Adj (pos n (.v i k)) u) : u = pos n (nxt n i k) ∨ u = pos n (.o i k) ∨
      (∃ m, k = m + 1 ∧ u = pos n (.b i m)) ∨ (k = 0 ∧ ∃ j, i = j + 1 ∧ u = pos n (.v j n)) := by
  obtain ⟨x, y, d⟩ := u
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have key : (x, y, d) = pos n (nxt n i 0) ∨ (x, y, d) = pos n (.o i 0) ∨
        (x, y, d) = pos n (.v (i + 5) n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · fin_cases i <;> cases d <;> simp [pos, Adj, nxt] at * <;> omega
      · fin_cases i <;> cases d <;> simp [pos, Adj, nxt, hn] at * <;> omega
    rcases key with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨rfl, i + 5, add_five_one i, h⟩))
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have key : (x, y, d) = pos n (nxt n i (m + 1)) ∨ (x, y, d) = pos n (.o i (m + 1)) ∨
        (x, y, d) = pos n (.b i m) := by
      rcases hk.lt_or_eq with hn | rfl
      · fin_cases i <;> cases d <;> simp [pos, Adj, nxt, hn] at * <;> omega
      · fin_cases i <;> cases d <;> simp [pos, Adj, nxt] at * <;> omega
    rcases key with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨m, rfl, h⟩))

private lemma adj_b {n k : ℕ} {i : Fin 6} (hk : k < n) {u : Tri}
    (h : Adj (pos n (.b i k)) u) (hu : ¬ Inside n u) :
    u = pos n (.v i k) ∨ u = pos n (.v i (k + 1)) := by
  obtain ⟨x, y, d⟩ := u
  rw [inside_iff] at hu
  fin_cases i <;> cases d <;> simp [pos, Adj] at * <;> omega

private lemma adj_ne {t u : Tri} (h : (verts t ∩ verts u).card = 2) : t ≠ u := by
  rintro rfl
  rw [self_inter] at h
  omega

private def L (n : ℕ) (i : Fin 6) (k : ℕ) : Finset Tri := {pos n (.v i k), pos n (nxt n i k)}
private def R (n : ℕ) (i : Fin 6) (k : ℕ) : Finset Tri := {pos n (.b i k), pos n (.v i (k + 1))}
private def U (n : ℕ) (i : Fin 6) (k : ℕ) : Finset Tri := {pos n (.v i k), pos n (.o i k)}

private lemma adj_nxt {n k : ℕ} (i : Fin 6) (hk : k ≤ n) :
    Adj (pos n (.v i k)) (pos n (nxt n i k)) := by
  unfold nxt
  split_ifs with h
  · exact adj_v_b n k i
  · obtain rfl : k = n := by omega
    exact adj_v_v k i

private lemma valid_nxt {n k : ℕ} (i : Fin 6) : Valid n (nxt n i k) := by
  unfold nxt
  split_ifs with h
  · exact h
  · exact Nat.zero_le n

private lemma lozenge_of_adj {t u : Tri} (h : Adj t u) : IsLozenge {t, u} := by
  refine ⟨t, u, rfl, (card_inter t u ?_).2 h⟩
  rintro rfl
  obtain ⟨x, y, d⟩ := t
  cases d <;> exact h

private lemma lozenge_cases {n : ℕ} {l : Finset Tri} (h : IsLozenge l)
    (ho : ∀ t ∈ l, ¬ Inside n t) (ht : ∃ t ∈ l, Touches n t) :
    (∃ i k, k ≤ n ∧ l = L n i k) ∨ (∃ i k, k < n ∧ l = R n i k) ∨
      (∃ i k, k ≤ n ∧ l = U n i k) := by
  obtain ⟨t, htl, htt⟩ := ht
  have key : ∃ u, l = {t, u} ∧ Adj t u := by
    obtain ⟨a, b, rfl, hab⟩ := h
    have hne := adj_ne hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at htl
    rcases htl with rfl | rfl
    · exact ⟨b, rfl, (card_inter _ _ hne).1 hab⟩
    · refine ⟨a, Finset.pair_comm _ _, (card_inter _ _ hne.symm).1 ?_⟩
      rwa [Finset.inter_comm]
  obtain ⟨u, rfl, hadj⟩ := key
  obtain ⟨p, hp, hr, rfl⟩ := ring_pos htt (ho t htl)
  have hu : ¬ Inside n u := ho u (by simp)
  rcases p with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩
  · rcases adj_v hp hadj with rfl | rfl | ⟨m, rfl, rfl⟩ | ⟨rfl, j, rfl, rfl⟩
    · exact .inl ⟨i, k, hp, rfl⟩
    · exact .inr (.inr ⟨i, k, hp, rfl⟩)
    · exact .inr (.inl ⟨i, m, hp, Finset.pair_comm _ _⟩)
    · exact .inl ⟨j, n, le_rfl, by simp [L, nxt, Finset.pair_comm]⟩
  · have hk : k < n := hp
    rcases adj_b hp hadj hu with rfl | rfl
    · exact .inl ⟨i, k, hk.le, by simp [L, nxt, hk, Finset.pair_comm]⟩
    · exact .inr (.inl ⟨i, k, hk, rfl⟩)
  · exact hr.elim

private def Good (n : ℕ) (s : Fin 6 → ℕ) : Prop :=
  (∀ i, s i ≤ n + 1) ∧ ∀ i, s i = n + 1 → s (i + 1) = 0

private def Phi (n : ℕ) (s : Fin 6 → ℕ) : Set (Finset Tri) :=
  {l | ∃ i k, k ≤ n ∧ ((k < s i ∧ l = L n i k) ∨ (s i ≤ k ∧ k < n ∧ l = R n i k) ∨
    (k = s i ∧ ¬ (k = 0 ∧ s (i + 5) = n + 1) ∧ l = U n i k))}

private lemma five_add_one : ∀ i : Fin 6, i + 5 + 1 = i := by decide
private lemma add_one_five : ∀ i : Fin 6, i + 1 + 5 = i := by decide
private lemma succ_ne : ∀ i : Fin 6, i + 1 ≠ i := by decide

/-- The position pairs of the lozenges. -/
private def LP (n : ℕ) (s : Fin 6 → ℕ) (p q : Pos) : Prop :=
  ∃ i k, k ≤ n ∧ ((k < s i ∧ k < n ∧ p = .v i k ∧ q = .b i k) ∨
    (s i = n + 1 ∧ k = n ∧ p = .v i n ∧ q = .v (i + 1) 0) ∨
    (s i ≤ k ∧ k < n ∧ p = .b i k ∧ q = .v i (k + 1)) ∨
    (k = s i ∧ ¬ (k = 0 ∧ s (i + 5) = n + 1) ∧ p = .v i k ∧ q = .o i k))

private lemma mem_Phi {n : ℕ} {s : Fin 6 → ℕ} (hs : Good n s) (l : Finset Tri) :
    l ∈ Phi n s ↔ ∃ p q, LP n s p q ∧ l = {pos n p, pos n q} := by
  constructor
  · rintro ⟨i, k, hk, ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
    · rcases hk.lt_or_eq with h | rfl
      · exact ⟨_, _, ⟨i, k, hk, .inl ⟨h1, h, rfl, rfl⟩⟩, by simp [L, nxt, h]⟩
      · have := hs.1 i
        exact ⟨_, _, ⟨i, k, hk, .inr (.inl ⟨by omega, rfl, rfl, rfl⟩)⟩, by simp [L, nxt]⟩
    · exact ⟨_, _, ⟨i, k, hk, .inr (.inr (.inl ⟨h1, h2, rfl, rfl⟩))⟩, rfl⟩
    · exact ⟨_, _, ⟨i, k, hk, .inr (.inr (.inr ⟨h1, h2, rfl, rfl⟩))⟩, rfl⟩
  · rintro ⟨p, q, ⟨i, k, hk, ⟨h1, h2, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ |
      ⟨h1, h2, rfl, rfl⟩⟩, rfl⟩
    · exact ⟨i, k, hk, .inl ⟨h1, by simp [L, nxt, h2]⟩⟩
    · exact ⟨i, k, hk, .inl ⟨by omega, by simp [L, nxt]⟩⟩
    · exact ⟨i, k, hk, .inr (.inl ⟨h1, h2, rfl⟩)⟩
    · exact ⟨i, k, hk, .inr (.inr ⟨h1, h2, rfl⟩)⟩

private lemma LP_valid {n : ℕ} {s : Fin 6 → ℕ} {p q : Pos} (h : LP n s p q) :
    Valid n p ∧ Valid n q ∧ Ring p ∧ Adj (pos n p) (pos n q) := by
  obtain ⟨i, k, hk, ⟨h1, h2, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ |
      ⟨h1, h2, rfl, rfl⟩⟩ := h
  · exact ⟨hk, h2, trivial, adj_v_b n k i⟩
  · exact ⟨hk, Nat.zero_le _, trivial, adj_v_v k i⟩
  · exact ⟨h2, h2, trivial, adj_b_v n k i⟩
  · exact ⟨hk, hk, trivial, adj_v_o n k i⟩

private lemma LP_unique {n : ℕ} {s : Fin 6 → ℕ} (hs : Good n s) {p q p' q' : Pos}
    (h : LP n s p q) (h' : LP n s p' q')
    (hh : p = p' ∨ p = q' ∨ q = p' ∨ q = q') : p = p' ∧ q = q' := by
  obtain ⟨i, k, hk, h⟩ := h
  obtain ⟨j, m, hm, h'⟩ := h'
  have a1 := hs.2 i
  have a2 := hs.2 j
  have a3 : s (i + 1 + 5) = s i := by rw [add_one_five]
  have a4 : s (j + 1 + 5) = s j := by rw [add_one_five]
  have a5 := succ_ne i
  have a6 := succ_ne j
  rcases h with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ |
      ⟨h1, h2, rfl, rfl⟩ <;>
  rcases h' with ⟨g1, g2, rfl, rfl⟩ | ⟨g1, rfl, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩ |
      ⟨g1, g2, rfl, rfl⟩ <;>
  simp only [Pos.v.injEq, Pos.b.injEq, Pos.o.injEq, reduceCtorEq, false_or, or_false,
    add_left_inj, and_true] at hh ⊢ <;>
  first
  | (rcases hh with rfl | ⟨rfl, hh⟩ | ⟨rfl, hh⟩ | rfl <;> first | rfl | omega)
  | (rcases hh with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ <;> first | omega | simp_all)

private lemma same {n : ℕ} {c : Set (Finset Tri)} (hc : IsCorona n c) {l m : Finset Tri}
    (hl : l ∈ c) (hm : m ∈ c) {t : Tri} (h1 : t ∈ l) (h2 : t ∈ m) : l = m := by
  by_contra h
  exact Finset.disjoint_left.1 (hc.disjoint l hl m hm h) h1 h2

private lemma Phi_corona {n : ℕ} {s : Fin 6 → ℕ} (hs : Good n s) : IsCorona n (Phi n s) where
  lozenge := by
    intro l hl
    obtain ⟨p, q, h, rfl⟩ := (mem_Phi hs l).1 hl
    exact lozenge_of_adj (LP_valid h).2.2.2
  outside := by
    intro l hl t ht
    obtain ⟨p, q, h, rfl⟩ := (mem_Phi hs l).1 hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact pos_not_inside (LP_valid h).1
    · exact pos_not_inside (LP_valid h).2.1
  disjoint := by
    intro l hl m hm hne
    obtain ⟨p, q, h, rfl⟩ := (mem_Phi hs l).1 hl
    obtain ⟨p', q', h', rfl⟩ := (mem_Phi hs m).1 hm
    obtain ⟨v1, v2, -⟩ := LP_valid h
    obtain ⟨w1, w2, -⟩ := LP_valid h'
    rw [Finset.disjoint_left]
    intro t ht ht'
    apply hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
    have : p = p' ∨ p = q' ∨ q = p' ∨ q = q' := by
      rcases ht with rfl | rfl <;> rcases ht' with e | e
      · exact .inl (pos_inj v1 w1 e)
      · exact .inr (.inl (pos_inj v1 w2 e))
      · exact .inr (.inr (.inl (pos_inj v2 w1 e)))
      · exact .inr (.inr (.inr (pos_inj v2 w2 e)))
    obtain ⟨rfl, rfl⟩ := LP_unique hs h h' this
    rfl
  touching := by
    intro l hl
    obtain ⟨p, q, h, rfl⟩ := (mem_Phi hs l).1 hl
    exact ⟨pos n p, by simp, pos_touches (LP_valid h).1 (LP_valid h).2.2.1⟩
  surrounding := by
    intro t h1 h2
    obtain ⟨p, hp, hr, rfl⟩ := ring_pos h1 h2
    rcases p with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩
    · have hk : k ≤ n := hp
      rcases lt_trichotomy k (s i) with h | h | h
      · exact ⟨L n i k, ⟨i, k, hk, .inl ⟨h, rfl⟩⟩, by simp [L]⟩
      · by_cases h0 : k = 0 ∧ s (i + 5) = n + 1
        · refine ⟨L n (i + 5) n, ⟨i + 5, n, le_rfl, .inl ⟨by omega, rfl⟩⟩, ?_⟩
          simp [L, nxt, h0.1, five_add_one i]
        · exact ⟨U n i k, ⟨i, k, hk, .inr (.inr ⟨h, h0, rfl⟩)⟩, by simp [U]⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact ⟨R n i m, ⟨i, m, by omega, .inr (.inl ⟨by omega, by omega, rfl⟩)⟩, by simp [R]⟩
    · have hk : k < n := hp
      rcases lt_or_ge k (s i) with h | h
      · exact ⟨L n i k, ⟨i, k, hk.le, .inl ⟨h, rfl⟩⟩, by simp [L, nxt, hk]⟩
      · exact ⟨R n i k, ⟨i, k, hk.le, .inr (.inl ⟨h, hk, rfl⟩)⟩, by simp [R]⟩
    · exact hr.elim

private lemma mem_pair {n : ℕ} {p q r : Pos} (hp : Valid n p) (hq : Valid n q) (hr : Valid n r)
    (h : pos n p ∈ ({pos n q, pos n r} : Finset Tri)) : p = q ∨ p = r := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  exact h.imp (pos_inj hp hq) (pos_inj hp hr)

private lemma nxt_mem (n : ℕ) (i : Fin 6) (k : ℕ) : pos n (nxt n i k) ∈ L n i k := by simp [L]
private lemma v_mem_L (n : ℕ) (i : Fin 6) (k : ℕ) : pos n (.v i k) ∈ L n i k := by simp [L]

private lemma L_ne_R {n k m : ℕ} {i j : Fin 6} (hk : k ≤ n) (hm : m < n) : L n i k ≠ R n j m := by
  intro h
  have h1 := mem_pair (p := .v i k) (q := .b j m) (r := .v j (m + 1)) hk hm hm
    (by have := v_mem_L n i k; rw [h] at this; exact this)
  have h2 := mem_pair (q := .b j m) (r := .v j (m + 1)) (valid_nxt i) hm hm (by have := nxt_mem n i k; rw [h] at this; exact this)
  have a5 := succ_ne i
  unfold nxt at h2
  split_ifs at h2 with h3 <;> simp at h1 h2 <;> omega

private lemma L_ne_U {n k m : ℕ} {i j : Fin 6} (hk : k ≤ n) (hm : m ≤ n) : L n i k ≠ U n j m := by
  intro h
  have h1 := mem_pair (p := .v i k) (q := .v j m) (r := .o j m) hk hm hm
    (by have := v_mem_L n i k; rw [h] at this; exact this)
  have h2 := mem_pair (q := .v j m) (r := .o j m) (valid_nxt i) hm hm (by have := nxt_mem n i k; rw [h] at this; exact this)
  have a5 := succ_ne i
  unfold nxt at h2
  split_ifs at h2 with h3 <;> simp at h1 h2
  exact a5 (h2.1.trans h1.1.symm)

private lemma succ_succ_ne : ∀ i : Fin 6, i + 1 + 1 ≠ i := by decide

private lemma L_inj {n k m : ℕ} {i j : Fin 6} (hk : k ≤ n) (hm : m ≤ n) (h : L n i k = L n j m) :
    i = j ∧ k = m := by
  have h1 := mem_pair (p := .v i k) (q := .v j m) (r := nxt n j m) hk hm (valid_nxt j)
    (by have := v_mem_L n i k; rw [h] at this; exact this)
  have h2 := mem_pair (q := .v j m) (r := nxt n j m) (valid_nxt i) hm (valid_nxt j)
    (by have := nxt_mem n i k; rw [h] at this; exact this)
  have a5 := succ_ne i
  have a6 := succ_succ_ne j
  unfold nxt at h1 h2
  split_ifs at h1 h2 with h3 h4 <;> simp at h1 h2
  · exact h1
  · omega
  · rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact absurd (h1.1 ▸ h2.1) a6
      · exact absurd (by have := h1.1; rw [← h2] at this; exact this.symm) a5

private lemma L_mem_Phi {n k : ℕ} {s : Fin 6 → ℕ} (i : Fin 6) (hk : k ≤ n) :
    L n i k ∈ Phi n s ↔ k < s i := by
  constructor
  · rintro ⟨j, m, hm, ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩⟩
    · obtain ⟨rfl, rfl⟩ := L_inj hk hm h
      exact h1
    · exact absurd h (L_ne_R hk h2)
    · exact absurd h (L_ne_U hk hm)
  · intro h
    exact ⟨i, k, hk, .inl ⟨h, rfl⟩⟩

private lemma thr (x : ℕ → Prop) (n : ℕ) (h : ∀ k, k < n → x (k + 1) → x k) :
    ∃ s ≤ n + 1, ∀ k ≤ n, (x k ↔ k < s) := by
  induction n with
  | zero =>
    by_cases h0 : x 0
    · exact ⟨1, le_rfl, fun k hk => by obtain rfl : k = 0 := by omega
                                       simpa using h0⟩
    · exact ⟨0, by omega, fun k hk => by obtain rfl : k = 0 := by omega
                                         simpa using h0⟩
  | succ n ih =>
    obtain ⟨s, hs, H⟩ := ih fun k hk => h k (by omega)
    by_cases h0 : x (n + 1)
    · have h1 := (H n le_rfl).1 (h n (by omega) h0)
      refine ⟨n + 2, le_rfl, fun k hk => ?_⟩
      rcases hk.lt_or_eq with h2 | rfl
      · exact iff_of_true ((H k (by omega)).2 (by omega)) (by omega)
      · exact iff_of_true h0 (by omega)
    · refine ⟨s, by omega, fun k hk => ?_⟩
      rcases hk.lt_or_eq with h2 | rfl
      · exact H k (by omega)
      · exact iff_of_false h0 (by omega)

private lemma eq_of_subset {n : ℕ} {c d : Set (Finset Tri)} (hc : IsCorona n c) (hd : IsCorona n d)
    (h : c ⊆ d) : c = d := by
  refine h.antisymm fun l hl => ?_
  obtain ⟨t, ht, ht'⟩ := hd.touching l hl
  obtain ⟨m, hm, htm⟩ := hc.surrounding t ht' (hd.outside l hl t ht)
  rwa [same hd hl (h hm) ht htm]

private lemma surj {n : ℕ} {c : Set (Finset Tri)} (hc : IsCorona n c) :
    ∃ s, Good n s ∧ Phi n s = c := by
  -- a base triangle is covered by one of its two lozenges
  have cov : ∀ i k, k < n → L n i k ∉ c → R n i k ∈ c := by
    intro i k hk h
    have hv : Valid n (.b i k) := hk
    obtain ⟨l, hl, hb⟩ := hc.surrounding _ (pos_touches hv trivial) (pos_not_inside hv)
    rcases lozenge_cases (hc.lozenge l hl) (hc.outside l hl) (hc.touching l hl) with
      ⟨j, m, hm, rfl⟩ | ⟨j, m, hm, rfl⟩ | ⟨j, m, hm, rfl⟩
    · have := mem_pair (q := .v j m) (r := nxt n j m) hv hm (valid_nxt j) hb
      unfold nxt at this
      split_ifs at this <;> simp at this
      obtain ⟨rfl, rfl⟩ := this
      exact absurd hl h
    · have := mem_pair (q := .b j m) (r := .v j (m + 1)) hv hm hm hb
      simp at this
      obtain ⟨rfl, rfl⟩ := this
      exact hl
    · have := mem_pair (q := .v j m) (r := .o j m) hv hm hm hb
      simp at this
  have down : ∀ i k, k < n → L n i (k + 1) ∈ c → L n i k ∈ c := by
    intro i k hk h
    by_contra h'
    exact L_ne_R (by omega) hk (same hc h (cov i k hk h') (v_mem_L n i (k + 1)) (by simp [R]))
  choose s hs1 hs2 using fun i => thr (fun k => L n i k ∈ c) n (down i)
  have hs : Good n s := by
    refine ⟨hs1, fun i hi => ?_⟩
    by_contra h0
    have h1 : L n i n ∈ c := (hs2 i n le_rfl).2 (by omega)
    have h2 : L n (i + 1) 0 ∈ c := (hs2 (i + 1) 0 (by omega)).2 (by omega)
    have h3 := same hc h1 h2 (t := pos n (.v (i + 1) 0)) (by simp [L, nxt]) (by simp [L])
    exact succ_ne i (L_inj le_rfl (by omega) h3).1.symm
  refine ⟨s, hs, (eq_of_subset hc (Phi_corona hs) fun l hl => ?_).symm⟩
  rcases lozenge_cases (hc.lozenge l hl) (hc.outside l hl) (hc.touching l hl) with
      ⟨i, k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩
  · exact ⟨i, k, hk, .inl ⟨(hs2 i k hk).1 hl, rfl⟩⟩
  · refine ⟨i, k, hk.le, .inr (.inl ⟨?_, hk, rfl⟩)⟩
    by_contra h
    have h1 : L n i k ∈ c := (hs2 i k hk.le).2 (by omega)
    exact L_ne_R hk.le hk (same hc h1 hl (t := pos n (.b i k)) (by simp [L, nxt, hk])
      (by simp [R]))
  · refine ⟨i, k, hk, .inr (.inr ⟨?_, ?_, rfl⟩)⟩
    · rcases lt_trichotomy k (s i) with h | h | h
      · exact absurd (same hc ((hs2 i k hk).2 h) hl (v_mem_L n i k) (by simp [U]))
          (L_ne_U hk hk)
      · exact h
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have h1 : L n i m ∉ c := fun h1 => by
          have := (hs2 i m (by omega)).1 h1
          omega
        have h2 := same hc (cov i m (by omega) h1) hl (t := pos n (.v i (m + 1)))
          (by simp [R]) (by simp [U])
        have h3 := mem_pair (p := .b i m) (q := .v i (m + 1)) (r := .o i (m + 1)) hk hk hk
          (by have h4 : pos n (.b i m) ∈ R n i m := by simp [R]
              rw [h2] at h4; exact h4)
        simp at h3
    · rintro ⟨rfl, h0⟩
      have h1 : L n (i + 5) n ∈ c := (hs2 (i + 5) n le_rfl).2 (by omega)
      exact L_ne_U le_rfl hk (same hc h1 hl (t := pos n (.v i 0))
        (by simp [L, nxt, five_add_one i]) (by simp [U]))

private lemma sum_cons {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) (f : (Fin (m + 1) → α) → ℤ) :
    ∑ s, f s = ∑ a, ∑ s : Fin m → α, f (Matrix.vecCons a s) := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

private def M (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  fun a b => if a = Fin.last (n + 1) ∧ b ≠ 0 then 0 else 1

private lemma M_eq (n : ℕ) : M n =
    (Matrix.of fun a : Fin (n + 2) => ![(1 : ℤ), if a = Fin.last (n + 1) then 1 else 0]) *
    (Matrix.of fun (j : Fin 2) (b : Fin (n + 2)) => ![(1 : ℤ), if b = 0 then 0 else -1] j) := by
  ext a b
  simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  by_cases h : a = Fin.last (n + 1) <;> by_cases h' : b = 0 <;> simp [h, h']

private lemma VU (n : ℕ) :
    (Matrix.of fun (j : Fin 2) (b : Fin (n + 2)) => ![(1 : ℤ), if b = 0 then 0 else -1] j) *
    (Matrix.of fun a : Fin (n + 2) => ![(1 : ℤ), if a = Fin.last (n + 1) then 1 else 0]) =
    !![(n : ℤ) + 2, 1; -((n : ℤ) + 1), -1] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  · simp [Fin.last_eq_zero_iff]

private lemma card_good (n : ℕ) :
    ((Finset.univ.filter fun s : Fin 6 → Fin (n + 2) =>
      ∀ i, s i = Fin.last (n + 1) → s (i + 1) = 0).card : ℤ) =
      (n : ℤ) ^ 6 + 6 * n ^ 5 + 21 * n ^ 4 + 44 * n ^ 3 + 60 * n ^ 2 + 48 * n + 18 := by
  have h1 : ((Finset.univ.filter fun s : Fin 6 → Fin (n + 2) =>
      ∀ i, s i = Fin.last (n + 1) → s (i + 1) = 0).card : ℤ) =
      ∑ s : Fin 6 → Fin (n + 2), ∏ i, M n (s i) (s (i + 1)) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · refine (Finset.prod_eq_one fun i _ => ?_).symm
      simp only [M]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h2 (h i h1)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      simp [M, hi]
  have h2 : ∑ s : Fin 6 → Fin (n + 2), ∏ i, M n (s i) (s (i + 1)) =
      (M n * (M n * (M n * (M n * (M n * M n))))).trace := by
    simp only [sum_cons, Fin.prod_univ_six, Matrix.trace, Matrix.diag, Fintype.sum_unique]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun f _ => ?_
    have e1 : (0 : Fin 6) + 1 = 1 := rfl
    have e2 : (1 : Fin 6) + 1 = 2 := rfl
    have e3 : (2 : Fin 6) + 1 = 3 := rfl
    have e4 : (3 : Fin 6) + 1 = 4 := rfl
    have e5 : (4 : Fin 6) + 1 = 5 := rfl
    have e6 : (5 : Fin 6) + 1 = 0 := rfl
    simp only [e1, e2, e3, e4, e5, e6]
    change M n a b * M n b c * M n c d * M n d e * M n e f * M n f a = _
    ring
  rw [h1, h2]
  have h3 := VU n
  set U := (Matrix.of fun a : Fin (n + 2) => ![(1 : ℤ), if a = Fin.last (n + 1) then 1 else 0])
  set V := (Matrix.of fun (j : Fin 2) (b : Fin (n + 2)) => ![(1 : ℤ), if b = 0 then 0 else -1] j)
  have h4 : M n = U * V := M_eq n
  have h5 : M n * (M n * (M n * (M n * (M n * M n)))) =
      U * ((V * U) * ((V * U) * ((V * U) * ((V * U) * ((V * U) * V))))) := by
    rw [h4]; simp only [Matrix.mul_assoc]
  rw [h5, Matrix.trace_mul_comm]
  have h6 : (V * U) * ((V * U) * ((V * U) * ((V * U) * ((V * U) * V)))) * U =
      (V * U) * ((V * U) * ((V * U) * ((V * U) * ((V * U) * (V * U))))) := by
    simp only [Matrix.mul_assoc]
  rw [h6, h3]
  simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  ring

private lemma count (n : ℕ) : {c | IsCorona n c}.ncard =
    n ^ 6 + 6 * n ^ 5 + 21 * n ^ 4 + 44 * n ^ 3 + 60 * n ^ 2 + 48 * n + 18 := by
  have h1 : {c | IsCorona n c} = (fun s : Fin 6 → Fin (n + 2) => Phi n fun i => (s i : ℕ)) ''
      ((Finset.univ.filter fun s : Fin 6 → Fin (n + 2) =>
        ∀ i, s i = Fin.last (n + 1) → s (i + 1) = 0 : Finset _) : Set _) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      obtain ⟨s, hs, rfl⟩ := surj hc
      refine ⟨fun i => ⟨s i, by have := hs.1 i; omega⟩, fun i hi => ?_, rfl⟩
      have := hs.2 i (by simpa [Fin.ext_iff] using hi)
      simpa [Fin.ext_iff] using this
    · rintro ⟨s, hs, rfl⟩
      refine Phi_corona ⟨fun i => Nat.le_of_lt_succ (s i).2, fun i hi => ?_⟩
      have h2 := hs i (Fin.ext hi)
      change ((s (i + 1) : Fin (n + 2)) : ℕ) = 0
      rw [h2]
      rfl
  rw [h1, Set.ncard_image_of_injective, Set.ncard_coe_finset]
  · exact_mod_cast card_good n
  · intro s s' h
    simp only at h
    funext i
    have key : ∀ k ≤ n, (k < (s i : ℕ) ↔ k < (s' i : ℕ)) := by
      intro k hk
      rw [← L_mem_Phi (s := fun i => (s i : ℕ)) i hk, h, L_mem_Phi i hk]
    have b1 := (s i).2
    have b2 := (s' i).2
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h2 | h2
    · exact lt_irrefl _ ((key (s i) (by omega)).2 h2)
    · exact lt_irrefl _ ((key (s' i) (by omega)).1 h2)
end OMA.P_oeis_a380346_c2

open OMA.S_oeis_a380346_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a380346_c2.main := by
  intro n
  exact OMA.P_oeis_a380346_c2.count n
