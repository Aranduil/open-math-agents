import OMAReductions.R_oeis_a359945_R3

-- Credit: @sashaMSU
-- For each k we compute the full image of the consecutive product modulo
-- each listed modulus as a bit set. Every tested factorial misses at least
-- one such image. The moduli need only be positive, not necessarily prime.
-- The explicit products reduce directly in the kernel. Their agreement
-- with the finite products is proved at the point where each row is used.

private noncomputable def imageBits (P : ℕ → ℕ) (p : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun n bits => Nat.lor bits (Nat.shiftLeft 1 (Nat.mod (P n) p))

private def excluded (f : ℕ) (t : ℕ × ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight t.2 (Nat.mod f t.1)) 2) 0

private noncomputable def checkAll (ts : List (ℕ × ℕ)) (m : ℕ) :
    ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) fun _ prev a f =>
    ts.any (excluded f) && prev (Nat.add a 1) (Nat.mod (Nat.mul f (Nat.add a 1)) m)

private noncomputable def checkRow (P : ℕ → ℕ) (ps : List ℕ) (a f n : ℕ) : Bool :=
  checkAll (ps.map fun p => (p, imageBits P p p)) ps.prod n a f
private def poly3 (x : ℕ) := (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3))
private def primes3 : List ℕ := [6359, 6047, 6211, 6301, 6151, 6199, 6133, 6323, 6317, 6073, 6067, 6221, 6113, 6101, 6043]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert3 : checkRow poly3 primes3 7 5040 5994 = true := by
  decide +kernel

private def poly6 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6))
private def primes6 : List ℕ := [6317, 6359, 6101, 6011, 6197, 6091, 6007, 6029]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert6 : checkRow poly6 primes6 8 40320 5993 = true := by
  decide +kernel

private def poly9 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9))
private def primes9 : List ℕ := [6203, 6221, 6353, 6343, 6199, 6277, 6079, 6047, 6197, 6329, 6229, 6101, 6163, 6089]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert9 : checkRow poly9 primes9 11 39916800 5990 = true := by
  decide +kernel

private def poly12 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9)) (Nat.add x 10)) (Nat.add x 11)) (Nat.add x 12))
private def primes12 : List ℕ := [6197, 6263, 6011, 6029, 6037, 6337, 6079, 6007]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert12 : checkRow poly12 primes12 14 87178291200 5987 = true := by
  decide +kernel

private def poly15 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9)) (Nat.add x 10)) (Nat.add x 11)) (Nat.add x 12)) (Nat.add x 13)) (Nat.add x 14)) (Nat.add x 15))
private def primes15 : List ℕ := [6287, 6311, 6247, 6271, 6151, 6043, 6073, 6337, 6079, 6101, 6089, 6007, 6329, 6037]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert15 : checkRow poly15 primes15 17 355687428096000 5984 = true := by
  decide +kernel

private def poly7 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7))
private def primes7 : List ℕ := [10259, 10067, 10093, 10037, 10163, 10343, 10193, 10331, 10289, 10301, 10169, 10211, 10159, 10007, 10103]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert7 : checkRow poly7 primes7 9 362880 9992 = true := by
  decide +kernel

private def poly10 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9)) (Nat.add x 10))
private def primes10 : List ℕ := [10141, 10313, 10399, 10067, 10039, 10007, 10103, 10091]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert10 : checkRow poly10 primes10 12 479001600 9989 = true := by
  decide +kernel

private def poly13 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9)) (Nat.add x 10)) (Nat.add x 11)) (Nat.add x 12)) (Nat.add x 13))
private def primes13 : List ℕ := [10079, 10243, 10321, 10369, 10181, 10193, 10039, 10343, 10391, 10007, 10399, 10159, 10273, 10267, 10009]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert13 : checkRow poly13 primes13 15 1307674368000 9986 = true := by
  decide +kernel

private def poly5 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5))
private def primes5 : List ℕ := [11093, 11243, 11351, 11171, 11423, 11069, 11113, 11311, 11353, 11261, 11027, 11251, 11131, 11383, 11003]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert5 : checkRow poly5 primes5 7 5040 10994 = true := by
  decide +kernel

private def poly8 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8))
private def primes8 : List ℕ := [11173, 11353, 11311, 11369, 11117, 11393, 11171, 11093]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert8 : checkRow poly8 primes8 10 3628800 10991 = true := by
  decide +kernel

private def poly11 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9)) (Nat.add x 10)) (Nat.add x 11))
private def primes11 : List ℕ := [11239, 11047, 11093, 11353, 11057, 11069, 11171, 11161, 11399, 11411, 11149, 11213, 11317, 11243, 11003]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert11 : checkRow poly11 primes11 13 6227020800 10988 = true := by
  decide +kernel

private def poly14 (x : ℕ) := (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.add x 1) (Nat.add x 2)) (Nat.add x 3)) (Nat.add x 4)) (Nat.add x 5)) (Nat.add x 6)) (Nat.add x 7)) (Nat.add x 8)) (Nat.add x 9)) (Nat.add x 10)) (Nat.add x 11)) (Nat.add x 12)) (Nat.add x 13)) (Nat.add x 14))
private def primes14 : List ℕ := [11257, 11317, 11003, 11437, 11329, 11161, 11117, 11057]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 50000 in
private theorem cert14 : checkRow poly14 primes14 16 20922789888000 10985 = true := by
  decide +kernel

private theorem image_mem (P : ℕ → ℕ) (p n x : ℕ) (h : x < n) :
    (imageBits P p n).testBit (P x % p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (imageBits P p n ||| (1 <<< (P n % p))).testBit _ = true
    rw [Nat.testBit_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with l | rfl
    · simp [ih l]
    · simp [Nat.testBit_shiftLeft]

private theorem reduceProd (B p k : ℕ) :
    (∏ i ∈ Finset.range k, (B+1+i)) ≡
      (∏ i ∈ Finset.range k, (B%p+1+i)) [MOD p] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ih.mul (((Nat.mod_modEq B p).symm.add_right 1).add_right k)

private theorem verifyRow {P : ℕ → ℕ} {ps : List ℕ} {a f n A B k : ℕ}
    (hs : checkRow P ps a f n = true) (hp : ∀ p ∈ ps, 0 < p)
    (hP : ∀ x, P x = ∏ i ∈ Finset.range k, (x+1+i))
    (hf : f ≡ a.factorial [MOD ps.prod])
    (lo : a ≤ A) (hi : A < a+n)
    (e : A.factorial = ∏ i ∈ Finset.range k, (B+1+i)) : False := by
  unfold checkRow at hs
  induction n generalizing a f with
  | zero => omega
  | succ n ih =>
    let ts := ps.map fun p => (p, imageBits P p p)
    change (ts.any (excluded f) && checkAll ts ps.prod n (a+1)
      (f*(a+1)%ps.prod)) = true at hs
    rw [Bool.and_eq_true] at hs
    rcases lo.eq_or_lt with rfl | l
    · obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp hs.1
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ht
      have m := image_mem P p p (B%p) (Nat.mod_lt _ (hp p hp'))
      rw [hP] at m
      have r : f ≡ (∏ i ∈ Finset.range k, (B%p+1+i)) [MOD p] := by
        apply (hf.of_dvd (List.dvd_prod hp')).trans
        rw [e]
        exact reduceProd B p k
      unfold Nat.ModEq at r
      rw [← r] at m
      have hbit : ((imageBits P p p >>> (f%p)) % 2) = 1 := by
        simpa only [Nat.testBit_zero, decide_eq_true_eq] using
          (show (imageBits P p p >>> (f%p)).testBit 0 = true by
            rw [Nat.testBit_shiftRight, Nat.add_zero, m])
      unfold excluded at ht'
      rw [Nat.beq_eq] at ht'
      exact one_ne_zero (hbit.symm.trans ht')
    · apply ih hs.2 _ l (by omega)
      rw [Nat.factorial_succ, mul_comm f]
      exact (Nat.mod_modEq _ _).trans (hf.mul_left _)

private theorem small {A B k : ℕ} (h : 2 ≤ A) (hb : A ≤ B) (hk : 0 < k)
    (e : A.factorial = ∏ i ∈ Finset.range k, (B+1+i)) : k+2 ≤ A := by
  by_contra! hA
  rw [← Nat.ascFactorial_eq_prod_range] at e
  have t := (Nat.ascFactorial_le k (show 2+1 ≤ B+1 by omega)).trans
    (e.symm.le.trans (Nat.factorial_le (show A ≤ k+1 by omega)))
  have g := Nat.factorial_mul_ascFactorial 2 k
  rw [show 2+k=k+1+1 by omega, Nat.factorial_succ (k+1), show Nat.factorial 2 = 2 by decide] at g
  nlinarith [Nat.factorial_pos (k+1)]
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_oeis_a359945_R3.H4 := by
  intro A B k h hB hk he
  have large := small h hB (k := k) (by
    by_contra! h0
    have : k = 0 := by omega
    simp [this] at hk) he
  rcases hk with ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · by_cases l : 7 ≤ A
      · exact False.elim (verifyRow cert3 (by decide +kernel)
          (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
          (by decide +kernel) l (by omega) he)
      have : 5 ≤ A := large
      interval_cases A <;> norm_num [Finset.prod_range_succ, Nat.factorial] at he ⊢
      · nlinarith [Nat.pow_le_pow_left hB 2, Nat.pow_le_pow_left hB 3]
      · rcases lt_trichotomy B 7 with lt | eq | gt
        · nlinarith [Nat.pow_le_pow_left (show B ≤ 6 by omega) 2,
            Nat.pow_le_pow_left (show B ≤ 6 by omega) 3]
        · exact eq
        · nlinarith [Nat.pow_le_pow_left gt 2, Nat.pow_le_pow_left gt 3]
    · exact False.elim (verifyRow cert6 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert9 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert12 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert15 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact False.elim (verifyRow cert7 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert10 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert13 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact False.elim (verifyRow cert5 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert8 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert11 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
    · exact False.elim (verifyRow cert14 (by decide +kernel)
        (by intro x; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; rfl)
        (by decide +kernel) large (by omega) he)
