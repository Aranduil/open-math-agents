import OMAReductions.R_oeis_a399375_R2

-- Credit: @Aranduil
-- Sources: https://oeis.org/A399375 and https://oeis.org/A364297
-- The modulo-three obstruction is due to @saphitv (desk note 733245).
-- For its earlier use in R1.H1, see @Cameron-Lyons:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/proofs/oeis-a399375.R1.H1.lean#L152-L196 (via LTS Wiki)
-- Here the inverse is the greatest smaller prime, and the induction
-- carries square and twice-square values simultaneously.
open OMA.S_oeis_a399375 OMA.R_oeis_a399375_R2

namespace SquareOrbit

noncomputable def previous (q : ℕ) := sSup {p : ℕ | p.Prime ∧ p < q}

lemma previous_next {p : ℕ} (hp : p.Prime) : previous (nextPrime p) = p := by
  unfold previous
  apply IsGreatest.csSup_eq
  refine ⟨⟨hp, (Nat.find_spec (Nat.exists_infinite_primes (p+1))).1⟩, ?_⟩
  intro q hq
  by_contra! h
  exact hq.2.not_ge (Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨h, hq.1⟩)

lemma shifted_factors (n : ℕ) :
    (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
  apply Nat.primeFactorsList_unique rfl
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2

lemma not_even_shift (n : ℕ) : ¬ 2 ∣ A003961 n := by
  intro hd
  have h := (Nat.mem_primeFactorsList_iff_dvd (shift_positive n).ne' Nat.prime_two).mpr hd
  obtain ⟨p, hp, he⟩ := List.mem_map.mp ((shifted_factors n).mem_iff.mpr h)
  have hl := (Nat.prime_of_mem_primeFactorsList hp).two_le
  have hn : p < nextPrime p := (Nat.find_spec (Nat.exists_infinite_primes (p+1))).1
  omega

lemma inverse {n : ℕ} (hn : 0 < n) :
    ((A003961 n).primeFactorsList.map previous).prod = n := by
  have he : n.primeFactorsList.map (previous ∘ nextPrime) = n.primeFactorsList.map id := by
    exact List.map_congr_left (fun _ hp => previous_next (Nat.prime_of_mem_primeFactorsList hp))
  rw [← ((shifted_factors n).map previous).prod_eq, List.map_map, he, List.map_id,
    Nat.prod_primeFactorsList hn.ne']

lemma lift_square (f : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hs : IsSquare n) :
    IsSquare (n.primeFactorsList.map f).prod := by
  obtain ⟨u, rfl⟩ := hs
  have hu : u ≠ 0 := by rintro rfl; simp at hn
  refine ⟨(u.primeFactorsList.map f).prod, ?_⟩
  rw [((Nat.perm_primeFactorsList_mul hu hu).map f).prod_eq, List.map_append, List.prod_append]

lemma shift_iff {n : ℕ} (hn : 0 < n) : IsSquare (A003961 n) ↔ IsSquare n := by
  refine ⟨fun h => ?_, lift_square nextPrime hn⟩
  have hh := lift_square previous (shift_positive n) h
  rw [inverse hn] at hh
  exact hh

lemma normalize {n : ℕ} (hn : 0 < n) : IsSquare n ↔ IsSquare (A348717 n) := by
  obtain ⟨hpos, i, hi⟩ := normal_mem hn
  have iter (m j : ℕ) (hm : 0 < m) : IsSquare (A003961^[j] m) ↔ IsSquare m := by
    induction j generalizing m with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, ih _ (shift_positive m), shift_iff hm]
  simpa only [hi] using iter _ i hpos

lemma strip_two {u : ℕ} (h : IsSquare (2*u)) : ∃ t, u = 2*(t*t) := by
  obtain ⟨r, hr⟩ := h
  have h2 : 2 ∣ r*r := ⟨u, hr.symm⟩
  obtain ⟨t, rfl⟩ := (Nat.prime_two.dvd_mul.mp h2).elim id id
  exact ⟨t, by nlinarith⟩

lemma residues (n : ℕ) (hn : 0 < n) :
    (IsSquare (A163511 n) → n % 3 = 2) ∧ (IsSquare (2*A163511 n) → n % 3 = 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · have he : n = 1 := by omega
      subst n
      rw [A163511, if_pos (by decide : 1 ≤ 1)]
      exact ⟨fun hs => (Nat.prime_two.prime.not_isSquare hs).elim, fun _ => rfl⟩
    obtain ⟨sq, twice⟩ := ih (n/2) (by omega) (by omega)
    rw [A163511, if_neg h]
    split_ifs with even
    · constructor
      · intro hs
        have := twice hs
        omega
      · intro hs
        obtain ⟨t, ht⟩ := strip_two hs
        have := sq ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht⟩
        omega
    · constructor
      · intro hs
        have := sq ((shift_iff (tree_pos _)).mp hs)
        omega
      · intro hs
        obtain ⟨t, ht⟩ := strip_two hs
        exact (not_even_shift _ ⟨t*t, ht⟩).elim

end SquareOrbit

theorem OMA.solution : OMA.R_oeis_a399375_R2.H1 := by
  intro k hk _ hs he
  have hp : 0 < k := hk.pos
  have h := (SquareOrbit.normalize hp).mp hs
  rw [← he] at h
  have hm := (SquareOrbit.residues k hp).1 ((SquareOrbit.normalize (tree_pos k)).mpr h)
  obtain ⟨t, rfl⟩ := hs
  rw [Nat.mul_mod] at hm
  have ht := Nat.mod_lt t (by decide : 0 < 3)
  interval_cases t % 3 <;> norm_num at hm
