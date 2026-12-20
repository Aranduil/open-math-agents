import OMAReductions.R_oeis_a282355_R1
import Mathlib

-- Step oeis-a282355.R1.H1
-- Credit: @mkahugu

namespace OeisA282355H1
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
lemma X {p E : ℕ} (hp : p.Prime) (h : E < p) : p.gcd E.factorial = 1 :=
  (Nat.coprime_or_dvd_of_prime hp _).resolve_right fun d => by
    have := hp.dvd_factorial.1 d
    omega
/-- The primes below `100`. -/
def ps : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
lemma V : ps.all pb = true := by
  decide +kernel
/-- `m / p` is prime for the least prime `p ∣ m` below `100`. -/
def s (m : ℕ) : Bool :=
  ((ps.find? fun p => m % p == 0).map fun p => pb (m / p)).getD false
lemma S {m : ℕ} (h : s m = true) : ∃ p q, p.Prime ∧ q.Prime ∧ m = p * q := by
  unfold s at h
  cases e : ps.find? (fun p => m % p == 0) with
  | none => simp [e] at h
  | some p =>
    simp [e] at h
    have hd := List.find?_some e
    simp only [beq_iff_eq] at hd
    exact ⟨p, m / p, L (List.all_eq_true.1 V p (List.mem_of_find?_eq_some e)), L h,
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm⟩
/-- Pairs `(j, p_j)`. -/
def xs : List (ℕ × ℕ) :=
  [(97, 509), (101, 547), (83, 431), (37, 157), (2, 3), (89, 461), (29, 109), (149, 859), (277, 1787), (191, 1153), (7, 17), (17, 59), (67, 331), (257, 1621), (137, 773), (179, 1063), (199, 1217), (109, 599), (127, 709), (43, 191), (293, 1913), (73, 367), (151, 877), (467, 3319), (23, 83), (421, 2909), (53, 241), (41, 179), (59, 277), (19, 67), (113, 617), (443, 3109), (5, 11), (79, 401), (31, 127), (107, 587), (211, 1297), (223, 1409), (47, 211), (349, 2351), (491, 3517)]
lemma C' {k E : ℕ} (hp : k.Prime) (a : E < k) (b : k < (E + 1) ^ 2) : g E k = true := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨b, by rw [X hp a]; rfl⟩
lemma C {k : ℕ} (hp : k.Prime) (h : k < 390625) : pb k = true := by
  have := hp.two_le
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq]
  refine ⟨by omega, ?_⟩
  rcases (by omega : 624 < k ∨ 24 < k ∧ k ≤ 624 ∨ 4 < k ∧ k ≤ 24 ∨ k = 4 ∨ k < 4) with a | a | a | a | a
  · exact Or.inl (Or.inl (Or.inl (C' hp a (by norm_num; omega))))
  · exact Or.inl (Or.inl (Or.inr (C' hp a.1 (by norm_num; omega))))
  · exact Or.inl (Or.inr (C' hp a.1 (by norm_num; omega)))
  · subst a
    norm_num at hp
  · exact Or.inr (C' hp (by omega) (by norm_num; omega))
lemma tP (k : ℕ) : (pb k || Nat.ble 390625 k && decide k.Prime) = true ↔ k.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  refine ⟨fun h => h.elim L And.right, fun hp => ?_⟩
  rcases lt_or_ge k 390625 with h | h
  · exact Or.inl (C hp h)
  · exact Or.inr ⟨h, hp⟩
/-- A decidable instance through `pb`. -/
def I : DecidablePred Nat.Prime := fun k => decidable_of_iff _ (tP k)
lemma W : xs.all (fun x => pb x.1 && @Nat.count Nat.Prime I x.2 == x.1 - 1 && pb x.2) = true := by
  decide +kernel
/-- The test for one `n`: `n - p_j` is a product of two primes for a listed `j`. -/
def r (n : ℕ) : Bool :=
  xs.any fun x => Nat.blt x.2 n && s (n - x.2)
lemma T : ((List.range 9473).all fun k => r (528 + k)) = true := by
  decide +kernel
end OeisA282355H1
open OeisA282355H1 in
theorem OMA.solution : OMA.R_oeis_a282355_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 528) (List.mem_range.2 (by omega))
  rw [show 528 + (n - 528) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨x, hx, a, b⟩ := h
  obtain ⟨p, q, c, d, e⟩ := S b
  have w := List.all_eq_true.1 W x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at w
  refine ⟨x.1, p, q, L w.1.1, c, d, ?_⟩
  rw [← w.1.2, @Nat.nth_count _ I _ (L w.2)]
  omega
