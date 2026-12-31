import OMAReductions.R_oeis_a223942_R1_H1_R1

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (powMod b e m * b) % m

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ, Nat.mul_mod, Nat.mod_mod]

private def tbl : List (ℕ × ℕ) :=
  [(29, 2), (37, 2), (41, 7), (53, 2), (61, 2), (73, 5), (89, 3), (97, 5),
   (101, 2), (109, 11), (113, 3), (137, 3), (149, 2), (157, 5), (173, 2), (181, 2),
   (193, 5), (197, 2), (229, 7), (233, 3), (241, 7), (257, 3), (269, 2), (277, 5),
   (281, 3), (293, 2)]

private def checkAll : Bool :=
  (List.range 301).all fun p =>
    if 29 ≤ p && p % 4 == 1 && isPrimeB p then
      tbl.any fun pq =>
        pq.1 == p && isPrimeB pq.2 && pq.2 ^ 2 ≤ 7 * p &&
          powMod pq.2 (p - 1) p == 1 &&
          (List.range (p - 1)).all fun m => m == 0 || powMod pq.2 m p != 1
    else true

private lemma checkAll_ok : checkAll = true := by decide +kernel

private lemma zmod_pow_eq_one_iff {p q k : ℕ} (hp : 1 < p) :
    ((q : ZMod p) ^ k = 1) ↔ q ^ k % p = 1 := by
  have h1 : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
  rw [← Nat.cast_pow, h1, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp]

theorem OMA.solution : OMA.R_oeis_a223942_R1_H1_R1.H1 := by
  intro p hle hp h29 h4
  have hpb : isPrimeB p = true := (isPrimeB_iff p).mpr hp
  have h := List.all_eq_true.mp checkAll_ok p (List.mem_range.mpr (by omega))
  simp only [h29, h4, hpb, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    List.any_eq_true] at h
  rcases h with ⟨⟨p', q⟩, _, hcond⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, isPrimeB_iff,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨_, hq⟩, hsq⟩, hpow⟩, hmin⟩
  refine ⟨q, hq, ?_, hsq⟩
  rw [orderOf_eq_iff (by omega : 0 < p - 1)]
  refine ⟨?_, ?_⟩
  · rw [zmod_pow_eq_one_iff (by omega), ← powMod_eq]
    exact hpow
  · intro m hm hm0 heq
    rw [zmod_pow_eq_one_iff (by omega), ← powMod_eq] at heq
    rcases hmin m hm with h0 | hne
    · omega
    · exact hne heq
