import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Five choices of the odd variable in the 125 form

Source: https://oeis.org/A187054. We use the reduction of @qadmium and
the observation from @jmillertasirio's preceding interval that a sum of
two squares suffices for all the valuation tests.

For n = 127 + 8m we look for
  n = 125(2j+1)² + 2((2u)² + (2v+1)²).
Thus m = 125 j(j+1)/2 + u² + v(v+1). We represent sets of possible m
by binary digits. Union and translation build the image of the two
square variables. A final pass counts distinct choices of j, allowing a
shift to be used only once. We certify five witnesses even without the
squarefree restriction or the exclusion of multiples of five.
-/

namespace FiveChoices

private def squares : ℕ → ℕ
  | 0 => 0
  | u+1 => squares u ||| 2 ^ ((u+1)^2)

private def pairs : ℕ → ℕ
  | 0 => 0
  | v+1 => pairs v ||| (squares 562 <<< (v*(v+1)))

private def layer (j : ℕ) : ℕ := pairs 562 <<< (125 * (j*(j+1)/2))

-- Bit m in counts j k records at least k+1 choices among 0,...,j-1.
private def counts : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, k => counts j k |||
      (if k = 0 then layer j else counts j (k-1) &&& layer j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem certificate :
    (counts 62 4 >>> 157976) % 2^157991 = 2^157991 - 1 := by
  decide +kernel

private lemma in_range (m : ℕ) (lo : 157976 ≤ m) (hi : m ≤ 315966) :
    (counts 62 4).testBit m = true := by
  have ok := congrArg (fun x : ℕ => x.testBit (m-157976)) certificate
  have lt : m-157976 < 157991 := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel' lo, decide_eq_true lt,
    Bool.true_and] using ok

private lemma square_sound (r m : ℕ) (h : (squares r).testBit m = true) :
    ∃ u : ℕ, 0 < u ∧ m = u^2 := by
  induction r with
  | zero => simp [squares] at h
  | succ u ih =>
    rw [squares, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim ih (fun e => ⟨u+1, Nat.succ_pos _, e.symm⟩)

private lemma pair_sound (r m : ℕ) (h : (pairs r).testBit m = true) :
    ∃ u v : ℕ, 0 < u ∧ m = u^2 + v*(v+1) := by
  induction r with
  | zero => simp [pairs] at h
  | succ v ih =>
    rw [pairs, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    obtain ⟨u, hu, he⟩ := square_sound _ _ h
    exact ⟨u, v, hu, by omega⟩

def Represents (n z : ℕ) : Prop :=
  Odd z ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = 125*z^2 + 2*(x^2 + y^2)

private lemma layer_sound (j m : ℕ) (h : (layer j).testBit m = true) :
    Represents (127 + 8*m) (2*j+1) := by
  rw [layer, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, v, hu, he⟩ := pair_sound _ _ h.2
  have hm : m = u^2 + v*(v+1) + 125 * (j*(j+1)/2) := by omega
  have hj : 2 * (j*(j+1)/2) = j*(j+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd j with hj | hj
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hj) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (hj.add_odd (by decide : Odd 1))) _
  refine ⟨⟨j, rfl⟩, 2*u, 2*v+1, by omega, by omega, ?_⟩
  rw [hm]
  linear_combination (500 : ℕ) * hj

private lemma counts_sound (j k m : ℕ) (h : (counts j k).testBit m = true) :
    ∃ S : Finset ℕ, S.card = k+1 ∧
      ∀ z ∈ S, z < 2*j+1 ∧ Represents (127 + 8*m) z := by
  induction j generalizing k with
  | zero => simp [counts] at h
  | succ j ih =>
    rw [counts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with old | add
    · obtain ⟨S, hS, good⟩ := ih k old
      exact ⟨S, hS, fun z hz => ⟨by have := (good z hz).1; omega, (good z hz).2⟩⟩
    cases k with
    | zero =>
      rw [if_pos rfl] at add
      refine ⟨{2*j+1}, Finset.card_singleton _, ?_⟩
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst z
      exact ⟨by omega, layer_sound _ _ add⟩
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, Nat.testBit_and,
        Bool.and_eq_true] at add
      obtain ⟨S, hS, good⟩ := ih k add.1
      have fresh : 2*j+1 ∉ S := fun hz => lt_irrefl _ (good _ hz).1
      refine ⟨insert (2*j+1) S, by rw [Finset.card_insert_of_notMem fresh, hS], ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨by omega, layer_sound _ _ add.2⟩
      · exact ⟨by have := (good z hz).1; omega, (good z hz).2⟩

/-- The five odd witnesses can always be taken at most 123. -/
theorem five (n : ℕ) (lo : 1263931 < n) (hi : n ≤ 2527862) (res : n % 8 = 7) :
    ∃ S : Finset ℕ, S.card = 5 ∧ ∀ z ∈ S, z ≤ 123 ∧ Represents n z := by
  let m := (n-127)/8
  have eq : n = 127 + 8*m := by unfold m; omega
  have h := counts_sound 62 4 m (in_range m (by omega) (by omega))
  rw [← eq] at h
  obtain ⟨S, size, ok⟩ := h
  refine ⟨S, size, fun z hz => ⟨?_, (ok z hz).2⟩⟩
  have bound := (ok z hz).1
  obtain ⟨t, ht⟩ := (ok z hz).2.1
  omega

/-- Every represented quotient has even valuations at all primes 3 mod 4. -/
theorem valuation {n z : ℕ} (h : Represents n z) :
    125*z^2 < n ∧ ∀ p : ℕ, p.Prime → p%4 = 3 →
      Even (padicValNat p ((n-125*z^2)/2)) := by
  obtain ⟨_, x, y, hx, hy, eq⟩ := h
  have pos : 0 < x^2 + y^2 := by positivity
  have repr : (n-125*z^2)/2 = x^2 + y^2 := by omega
  refine ⟨by omega, ?_⟩
  intro p hp h4
  by_cases hd : p ∣ (n-125*z^2)/2
  · have hn : (n-125*z^2)/2 ≠ 0 := by omega
    exact Nat.eq_sq_add_sq_iff.mp ⟨x, y, repr⟩ p
      (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) h4
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Even.zero

-- Precisely the condition on z in the proposed reduction.
def Admissible (n z : ℕ) : Prop :=
  Odd z ∧ 125*z^2 < n ∧ ∀ p : ℕ, p.Prime → p%4 = 3 →
    p*p < (n-125*z^2)/2 → Even (padicValNat p ((n-125*z^2)/2))

theorem five_admissible (n : ℕ) (lo : 1263931 < n) (hi : n ≤ 2527862) (h8 : n%8 = 7) :
    ∃ S : Finset ℕ, S.card = 5 ∧ ∀ z ∈ S, z ≤ 123 ∧ Admissible n z := by
  obtain ⟨S, size, good⟩ := five n lo hi h8
  refine ⟨S, size, ?_⟩
  intro z hz
  obtain ⟨small, repr⟩ := good z hz
  obtain ⟨lt, all⟩ := valuation repr
  exact ⟨small, repr.1, lt, fun p hp h4 _ => all p hp h4⟩

-- For each excluded odd z we give a prime below the square root of
-- the quotient whose valuation is odd.
private lemma restrict (n b : ℕ) (S : Finset ℕ) (P : List ℕ)
    (cert : ∀ i : Fin b, Odd i.val → i.val ∈ S ∨
      ∃ p ∈ P,
        let r := (n-125*i.val^2)/2
        p.Prime ∧ p%4 = 3 ∧ p*p < r ∧ padicValNat p r % 2 = 1)
    {z : ℕ} (hz : z < b) (h : Admissible n z) : z ∈ S := by
  rcases cert ⟨z, hz⟩ h.1 with mem | ⟨p, _, hp, h4, lt, odd⟩
  · exact mem
  · have he := Nat.even_iff.mp (h.2.2 p hp h4 lt)
    exact absurd (he.symm.trans odd) Nat.zero_ne_one

/-- Five is best possible even without an auxiliary cutoff on z. -/
theorem sharp {z : ℕ} (h : Admissible 1290383 z) :
    z ∈ ({3, 27, 39, 53, 69} : Finset ℕ) := by
  have lt : z < 102 := by
    by_contra! hz
    have hsq : 102^2 ≤ z^2 := Nat.pow_le_pow_left hz 2
    have := h.2.1
    omega
  exact restrict 1290383 102 {3,27,39,53,69} [3,7,23,31,43,59,67,71,79,107]
    (by decide +kernel) lt h

/-- Below 123 there are only four possibilities at this input. -/
theorem sharp_cutoff {z : ℕ} (lt : z < 123) (h : Admissible 2397671 z) :
    z ∈ ({45, 57, 69, 99} : Finset ℕ) :=
  restrict 2397671 123 {45,57,69,99} [3,7,11,19,31,43,47,59,79,191,331]
    (by decide +kernel) lt h

private lemma small_prime (p : ℕ) (size : 2 ≤ p ∧ p.sqrt ≤ 90)
    (test : ∀ d : Fin 91, 2 ≤ d.val → ¬ d.val ∣ p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨size.1, ?_⟩
  intro m hm hu
  exact test ⟨m, by omega⟩ hm

/-- Both inputs satisfy the squarefree and 5-adic restrictions. -/
theorem examples :
    Squarefree (1290383 : ℕ) ∧ ¬ (5 : ℕ) ∣ 1290383 ∧
    Squarefree (2397671 : ℕ) ∧ ¬ (5 : ℕ) ∣ 2397671 := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel⟩
  · rw [show (1290383 : ℕ) = 157 * 8219 by decide +kernel]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(small_prime 157 (by decide +kernel) (by decide +kernel)).squarefree,
       (small_prime 8219 (by decide +kernel) (by decide +kernel)).squarefree⟩
  · rw [show (2397671 : ℕ) = 919 * 2609 by decide +kernel]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(small_prime 919 (by decide +kernel) (by decide +kernel)).squarefree,
       (small_prime 2609 (by decide +kernel) (by decide +kernel)).squarefree⟩

end FiveChoices

theorem OMA.solution : OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ h8 _
  obtain ⟨S, size, good⟩ := FiveChoices.five_admissible n lo hi h8
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨z, (good z hz).2⟩
