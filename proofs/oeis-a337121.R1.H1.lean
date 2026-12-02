import OMAReductions.R_oeis_a337121_R1

/-! An explicit representing pair of odd primes for each prime index from 4 through 100.
The kernel checks the successive primes using the same bounded search as the statement,
and checks membership of each pair without constructing the full finset of pairs.
-/

open OMA.S_oeis_a337121

namespace PrimePairCertificate

private def rows : List (ℕ × ℕ × ℕ) :=
  [(2, 0, 0), (3, 0, 0), (5, 0, 0), (7, 5, 3),
   (11, 7, 5), (13, 11, 5), (17, 11, 7), (19, 17, 7),
   (23, 13, 11), (29, 17, 13), (31, 23, 13), (37, 23, 17),
   (41, 23, 19), (43, 29, 19), (47, 31, 19), (53, 31, 23),
   (59, 31, 29), (61, 41, 23), (67, 41, 31), (71, 43, 31),
   (73, 47, 29), (79, 47, 37), (83, 43, 41), (89, 47, 43),
   (97, 53, 47), (101, 61, 47), (103, 59, 47), (107, 67, 43),
   (109, 59, 53), (113, 61, 53), (127, 71, 61), (131, 73, 61),
   (137, 71, 67), (139, 83, 59), (149, 79, 73), (151, 83, 73),
   (157, 89, 71), (163, 89, 79), (167, 97, 73), (173, 97, 83),
   (179, 103, 79), (181, 101, 83), (191, 113, 83), (193, 107, 89),
   (197, 101, 97), (199, 107, 97), (211, 113, 103), (223, 137, 103),
   (227, 127, 103), (229, 127, 107), (233, 127, 113), (239, 139, 113),
   (241, 131, 113), (251, 151, 103), (257, 131, 127), (263, 139, 127),
   (269, 139, 131), (271, 163, 113), (277, 149, 131), (281, 151, 137),
   (283, 149, 139), (293, 157, 139), (307, 173, 137), (311, 163, 151),
   (313, 167, 149), (317, 163, 157), (331, 173, 163), (337, 173, 167),
   (347, 193, 167), (349, 179, 173), (353, 181, 173), (359, 181, 179),
   (367, 191, 181), (373, 197, 179), (379, 239, 151), (383, 193, 191),
   (389, 197, 193), (397, 211, 191), (401, 211, 197), (409, 239, 193),
   (419, 223, 199), (421, 233, 193), (431, 223, 211), (433, 233, 211),
   (439, 281, 199), (443, 239, 211), (449, 227, 223), (457, 233, 227),
   (461, 233, 229), (463, 239, 229), (467, 241, 229), (479, 241, 239),
   (487, 251, 241), (491, 263, 233), (499, 263, 239), (503, 269, 241),
   (509, 271, 239), (521, 271, 257), (523, 269, 257), (541, 281, 263)]

private def row (k : ℕ) : ℕ × ℕ × ℕ := rows.getD k (0, 0, 0)

private def maxCert (n t : ℕ) : Prop :=
  0 < n ∧ 1 ≤ t ∧ (t = 1 ∨ t.Prime ∧ t ≠ 2 ∧ t ∣ n) ∧
  ∀ p : Fin (n+1), p.val.Prime → p.val ≠ 2 → p.val ∣ n → p.val ≤ t

private instance (n t : ℕ) : Decidable (maxCert n t) := by unfold maxCert; infer_instance

private theorem max_eq {n t : ℕ} (h : maxCert n t) : M n = t := by
  rcases h with ⟨hn, ht, hlow, hall⟩
  apply le_antisymm
  · apply max_le ht (Finset.sup_le _)
    intro p hp
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hP, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hall ⟨p, by have := Nat.le_of_dvd hn hdvd; omega⟩ hP hne hdvd
  · rcases hlow with rfl | ⟨hp, hne, hdvd⟩
    · exact le_max_left .. 
    · apply (Finset.le_sup (f := id) (b := t) _).trans (le_max_right ..)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn.ne'⟩, hne⟩

private def valid (r : ℕ × ℕ × ℕ) : Prop :=
  r.2.1 < r.1 ∧ r.2.2 < r.1 ∧ r.2.1.Prime ∧ r.2.2.Prime ∧
  r.2.1 ≠ 2 ∧ r.2.2 ≠ 2 ∧ r.2.2 < r.2.1 ∧
  r.1 ≤ r.2.1 + r.2.2 ∧ maxCert (r.2.1 - r.2.2) (r.2.1 + r.2.2 - r.1)

private instance (r : ℕ × ℕ × ℕ) : Decidable (valid r) := by unfold valid; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem next_checked : ∀ k : Fin 99, nextPrime (row k).1 = (row (k.val+1)).1 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem witnesses_checked : ∀ k : Fin 97, valid (row (k.val+3)) := by
  decide

private theorem prime0_eq (k : ℕ) (hk : k < 100) : prime0 k = (row k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prime0, ih (by omega)]
    exact next_checked ⟨k, by omega⟩

private theorem positive {n : ℕ} (hlo : 4 ≤ n) (hhi : n ≤ 100) : 0 < a n := by
  let k := n-1
  have hp : pr n = (row k).1 := prime0_eq k (by dsimp [k]; omega)
  have good := witnesses_checked ⟨k-3, by dsimp [k]; omega⟩
  change valid (row (k-3+3)) at good
  rw [show k-3+3=k by dsimp [k]; omega] at good
  rcases good with ⟨hx, hy, hxP, hyP, hx2, hy2, hyx, hl, he⟩
  have hM := max_eq he
  have hsum : (row k).2.1 + (row k).2.2 = pr n + M ((row k).2.1 - (row k).2.2) := by omega
  apply Finset.card_pos.mpr
  use ((row k).2.1, (row k).2.2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hp ▸ hx),
    Finset.mem_range.mpr (hp ▸ hy)⟩, hxP, hyP, hx2, hy2, hyx, by omega, hsum⟩

end PrimePairCertificate

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  exact fun _ hlo hhi => PrimePairCertificate.positive hlo hhi
