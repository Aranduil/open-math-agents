import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a288477.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- oeis-a288477.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Source: https://oeis.org/A288477 (OEIS Foundation, CC BY-SA 4.0)
-- Root statement credit: @trador01; reduction credit: @walterreade.
-- Lucas/Pratt certificate soundness bridge adapted from the repository certificate proof
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.lean, paired with
-- early-exit mod-6 wheel trial division for primes < 100000 and a 22-entry Lucas/Pratt
-- chain covering all 13 witness primes ≥ 100000 (largest: 281474976738437 at m = 27780, k = 48).

/-- Modular exponentiation by repeated squaring, structurally recursive on fuel `f`:
`pw m f b e = b ^ e % m` whenever `e < 2 ^ f`. -/
private def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pw m f (b * b % m) (e / 2) * b % m
    else pw m f (b * b % m) (e / 2)

private lemma pw_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → pw m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [pw]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have key := ih (b * b % m) (e / 2) he2
    have hpow : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, pow_mul, sq]
    by_cases h0 : e = 0
    · subst h0
      simp [pw]
    · by_cases h1 : e % 2 = 1
      · have hsplit : e = 2 * (e / 2) + 1 := by omega
        simp only [pw, h0, h1, if_false, if_true, key, hpow]
        conv_rhs => rw [hsplit, pow_succ]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hsplit : e = 2 * (e / 2) := by omega
        simp only [pw, h0, h1, if_false, key, hpow]
        rw [← hsplit]

/-- Early-exit mod-6 wheel trial division: checks that no integer `m ∈ [d, d + 6*s)` with
`m % 6 ∈ {1, 5}` and `m * m ≤ q` divides `q`. -/
private def noWheel6 (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | s + 1, d =>
    if q < d * d then true
    else if q % d = 0 then false
    else if q % (d + 2) = 0 then false
    else noWheel6 q s (d + 6)

private lemma noWheel6_sound (q : ℕ) : ∀ s d,
    noWheel6 q s d = true →
    ∀ m, d ≤ m → m < d + 6 * s → (m % 6 = 1 ∨ m % 6 = 5) → d % 6 = 5 → m * m ≤ q → ¬ m ∣ q := by
  intro s
  induction s with
  | zero =>
    intro d _ m hdm hlt
    omega
  | succ s ih =>
    intro d h m hdm hlt hm6 hd6 hsq hdvd
    by_cases hlt_d : q < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hmod1 : q % d = 0
      · simp [noWheel6, hlt_d, hmod1] at h
      · by_cases hmod2 : q % (d + 2) = 0
        · simp [noWheel6, hlt_d, hmod1, hmod2] at h
        · simp only [noWheel6, hlt_d, hmod1, hmod2, if_false] at h
          by_cases hmeq1 : m = d
          · subst hmeq1
            exact hmod1 (Nat.mod_eq_zero_of_dvd hdvd)
          · by_cases hmeq2 : m = d + 2
            · subst hmeq2
              exact hmod2 (Nat.mod_eq_zero_of_dvd hdvd)
            · exact ih (d + 6) h m (by omega) (by omega) hm6 (by omega) hsq hdvd

/-- Fast small-prime checker for `q < 100000` (`5 + 6 * 53 = 323`, `323^2 = 104329 > 100000`). -/
private def sp (q : ℕ) : Bool :=
  if q = 2 ∨ q = 3 then true
  else decide (3 < q ∧ q < 100000 ∧ q % 2 = 1 ∧ q % 3 ≠ 0) && noWheel6 q 53 5

private lemma sp_ok (q : ℕ) (h : sp q = true) : q.Prime := by
  by_cases h2 : q = 2
  · subst h2; exact Nat.prime_two
  · by_cases h3 : q = 3
    · subst h3; exact Nat.prime_three
    · simp only [sp, h2, h3, or_self, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hq3, hqlt, hqodd, hq3n⟩, hno⟩ := h
      refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun m hm2 hmsqrt hdvd => ?_⟩
      have hsq : m * m ≤ q := Nat.le_sqrt.1 hmsqrt
      have hmlt : m < 5 + 6 * 53 := by
        by_contra hge
        have h323 : 323 ≤ m := by omega
        have hmul : 323 * 323 ≤ m * m := Nat.mul_le_mul h323 h323
        omega
      by_cases hm2d : m % 2 = 0
      · have h2q : 2 ∣ q := dvd_trans (Nat.dvd_of_mod_eq_zero hm2d) hdvd
        have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2q
        omega
      · by_cases hm3d : m % 3 = 0
        · have h3q : 3 ∣ q := dvd_trans (Nat.dvd_of_mod_eq_zero hm3d) hdvd
          have : q % 3 = 0 := Nat.mod_eq_zero_of_dvd h3q
          omega
        · exact noWheel6_sound q 53 5 hno m (by omega) hmlt (by omega) (by decide) hsq hdvd

/-- A Lucas/Pratt certificate for `1 < p < 2^64`: `p - 1 = L.prod`, `a^(p-1) ≡ 1 (mod p)`,
and `a^((p-1)/q) ≢ 1 (mod p)` for every `q ∈ L`. -/
private def cert (p a : ℕ) (L : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ 64) && (p - 1 == L.prod) && (pw p 64 a (p - 1) == 1) &&
    L.all (fun q => pw p 64 a ((p - 1) / q) != 1)

private lemma prime_of_cert (p a : ℕ) (L : List ℕ) (hc : cert p a L = true)
    (hL : ∀ q ∈ L, q.Prime) : p.Prime := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hp, hp64⟩, hprod⟩, hfull⟩, hall⟩ := hc
  have hfuel : ∀ e, e ≤ p - 1 → pw p 64 a e = a ^ e % p := fun e he =>
    pw_spec p 64 a e (lt_of_le_of_lt he (Nat.lt_of_le_of_lt (Nat.sub_le p 1) hp64))
  have hcast : ∀ e, (a : ZMod p) ^ e = ((a ^ e % p : ℕ) : ZMod p) := by
    intro e
    rw [ZMod.natCast_mod, Nat.cast_pow]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hcast, ← hfuel _ le_rfl, hfull, Nat.cast_one]
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have h1 := hall q hx
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    rw [hcast, ← hfuel _ hle] at h
    have hlt : pw p 64 a ((p - 1) / q) < p := by
      rw [hfuel _ hle]
      exact Nat.mod_lt _ (by omega)
    have h2 := (ZMod.natCast_eq_natCast_iff' (pw p 64 a ((p - 1) / q)) 1 p).mp
      (by rw [h, Nat.cast_one])
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at h2
    exact h1 h2

/-- Topological Pratt-chain verifier: each `(p, a, L)` may reference previously certified
primes in `k` or any small prime certified by `sp`. -/
private def chain : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | k, (p, a, L) :: cs =>
    L.all (fun q => sp q || k.contains q) && cert p a L && chain (p :: k) cs

private lemma chain_sound (cs : List (ℕ × ℕ × List ℕ)) : ∀ k, chain k cs = true →
    (∀ q ∈ k, q.Prime) → ∀ p ∈ cs.map (·.1) ++ k, p.Prime := by
  induction cs with
  | nil =>
    intro k _ hk p hp
    exact hk p (by simpa using hp)
  | cons c cs ih =>
    obtain ⟨p, a, L⟩ := c
    intro k h hk
    simp only [chain, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    have hp : p.Prime := prime_of_cert p a L h.1.2 fun q hq => (h.1.1 q hq).elim (sp_ok q) (hk q)
    have hrec := ih (p :: k) h.2 (by
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hp
      · exact hk q hq)
    intro q hq
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hq
    apply hrec
    simp only [List.mem_append, List.mem_cons]
    rcases hq with rfl | hq | hq
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hq
    · exact Or.inr (Or.inr hq)

/-- Target candidate `m + 2^k + 1` (for even `k`) or `m + 2^k - 1` (for odd `k`). -/
private def cand (m k : ℕ) : ℕ :=
  if k % 2 = 0 then m + 2 ^ k + 1 else m + 2 ^ k - 1

private lemma prime_cand_to_if {m k : ℕ} (h : (cand m k).Prime) :
    if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime := by
  unfold cand at h
  by_cases hk : k % 2 = 0
  · simpa [hk] using h
  · simpa [hk] using h

/-- Verify a contiguous block `m0, m0 + 12, ..., m0 + 12 * (ks.length - 1)` of witnesses. -/
private def checkBlock (bigPrimes : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, k :: ks =>
    decide (1 ≤ k) &&
      (sp (cand m k) || bigPrimes.contains (cand m k)) &&
      checkBlock bigPrimes (m + 12) ks

private lemma checkBlock_sound (bigPrimes : List ℕ)
    (hbig : ∀ p ∈ bigPrimes, p.Prime) :
    ∀ (ks : List ℕ) (m0 : ℕ), checkBlock bigPrimes m0 ks = true →
      ∀ i < ks.length,
        ∃ k : ℕ, 1 ≤ k ∧ (cand (m0 + 12 * i) k).Prime := by
  intro ks
  induction ks with
  | nil =>
    intro m0 _ i hi
    simp at hi
  | cons k ks ih =>
    intro m0 h i hi
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, List.contains_iff_mem] at h
    cases i with
    | zero =>
      refine ⟨k, h.1.1, ?_⟩
      simpa using h.1.2.elim (sp_ok _) (hbig _)
    | succ j =>
      have hj : j < ks.length := by simp at hi; omega
      have hstep := ih (m0 + 12) h.2 j hj
      rwa [show m0 + 12 + 12 * j = m0 + 12 * (j + 1) by omega] at hstep

/-- Complete 22-entry topological Pratt certificate chain for all `13` witness primes `≥ 100000`
(ending with the largest 49-bit prime `281474976738437` at `m = 27780, k = 48`). -/
private def bigChain : List (ℕ × ℕ × List ℕ) :=
[
  (100769, 3, [2, 2, 2, 2, 2, 47, 67]),
  (158419, 2, [2, 3, 3, 13, 677]),
  (161071, 11, [2, 3, 5, 7, 13, 59]),
  (162439, 3, [2, 3, 27073]),
  (175727, 5, [2, 41, 2143]),
  (288413, 2, [2, 2, 72103]),
  (289193, 3, [2, 2, 2, 37, 977]),
  (296213, 2, [2, 2, 7, 71, 149]),
  (321193, 5, [2, 2, 2, 3, 3, 3, 1487]),
  (894109, 6, [2, 2, 3, 74509]),
  (1054363, 3, [2, 3, 175727]),
  (1083497, 3, [2, 2, 2, 167, 811]),
  (1242827, 2, [2, 13, 13, 3677]),
  (2124319, 3, [2, 3, 7, 37, 1367]),
  (3576437, 2, [2, 2, 894109]),
  (4217453, 2, [2, 2, 1054363]),
  (9942617, 3, [2, 2, 2, 1242827]),
  (536901319, 3, [2, 3, 3, 3, 9942617]),
  (1051472479, 7, [2, 3, 7, 7, 3576437]),
  (4294992797, 2, [2, 2, 3343, 321193]),
  (5412980321893, 5, [2, 2, 3, 3, 11, 13, 1051472479]),
  (281474976738437, 2, [2, 2, 13, 5412980321893])
]

private def bigPrimes : List ℕ := bigChain.map (·.1)

set_option maxRecDepth 4096 in
private lemma bigChain_ok : chain [] bigChain = true := by decide

private lemma bigPrimes_prime : ∀ p ∈ bigPrimes, p.Prime := by
  have h := chain_sound bigChain [] bigChain_ok (by simp)
  simpa [bigPrimes] using h

private def ks0 : List ℕ := [
  1, 3, 2, 1, 3, 6, 3, 5, 1, 1, 1, 2, 3, 1, 1, 1, 4, 2, 9, 7, 1, 2, 2, 1, 3, 2, 6, 3, 2, 1, 1, 2, 4, 1, 3, 5, 3,
  2, 5, 4, 2, 6, 8, 1, 1, 1, 2, 3, 5, 5, 1, 3, 6, 6, 1, 6, 4, 2, 2, 3, 2, 3, 3, 1, 7, 1, 2, 10, 1, 7, 4, 2, 1, 2,
  3, 2, 4, 2, 1, 3, 3, 4, 2, 5, 1, 1, 3, 5, 9, 1, 4, 2, 2, 5, 1, 3, 2, 1, 1, 3, 1, 3, 2, 9, 3, 4, 2, 1, 5, 4, 1
]
set_option maxRecDepth 4096 in
private lemma ok0 : checkBlock bigPrimes 19992 ks0 = true := by decide

private def ks1 : List ℕ := [
  4, 2, 5, 4, 2, 3, 1, 10, 13, 1, 8, 5, 5, 1, 1, 4, 1, 1, 4, 2, 2, 1, 1, 1, 1, 7, 6, 1, 1, 1, 4, 2, 2, 3, 2, 3, 1,
  2, 3, 3, 4, 1, 5, 1, 3, 3, 2, 2, 7, 4, 2, 1, 6, 1, 2, 3, 1, 2, 3, 2, 3, 3, 2, 5, 1, 2, 3, 1, 3, 1, 3, 4, 1, 11,
  4, 2, 13, 5, 4, 1, 3, 3, 10, 7, 4, 2, 7, 1, 1, 2, 2, 4, 2, 1, 1, 2, 2, 14, 1, 5, 3, 2, 1, 3, 1, 10, 4, 2, 1, 2, 3
]
set_option maxRecDepth 4096 in
private lemma ok1 : checkBlock bigPrimes 21324 ks1 = true := by decide

private def ks2 : List ℕ := [
  6, 1, 4, 2, 2, 1, 10, 1, 4, 2, 1, 6, 3, 2, 8, 4, 2, 1, 2, 4, 2, 6, 1, 2, 4, 2, 2, 5, 1, 3, 1, 1, 1, 1, 3, 2, 9,
  4, 2, 3, 3, 22, 3, 1, 2, 1, 1, 3, 6, 3, 6, 1, 4, 1, 3, 2, 2, 4, 2, 2, 8, 9, 4, 2, 3, 7, 10, 9, 1, 6, 1, 1, 4, 2,
  2, 1, 5, 1, 1, 2, 3, 1, 5, 4, 2, 1, 1, 7, 3, 4, 2, 2, 1, 1, 2, 2, 2, 3, 1, 6, 1, 1, 3, 1, 2, 1, 1, 4, 2, 3, 1
]
set_option maxRecDepth 4096 in
private lemma ok2 : checkBlock bigPrimes 22656 ks2 = true := by decide

private def ks3 : List ℕ := [
  2, 1, 3, 2, 3, 1, 1, 2, 3, 1, 1, 1, 1, 3, 8, 1, 1, 2, 10, 3, 1, 3, 6, 4, 2, 9, 4, 2, 2, 1, 5, 5, 1, 3, 4, 2, 1,
  3, 6, 4, 1, 1, 3, 2, 1, 2, 3, 8, 3, 4, 2, 5, 6, 3, 7, 10, 4, 2, 3, 1, 1, 7, 1, 2, 3, 5, 1, 1, 2, 2, 5, 1, 3, 8,
  1, 1, 3, 2, 6, 3, 2, 3, 2, 2, 4, 2, 4, 1, 7, 1, 2, 3, 2, 3, 1, 9, 3, 1, 2, 3, 1, 8, 3, 2, 1, 2, 1, 5, 4, 2, 1
]
set_option maxRecDepth 4096 in
private lemma ok3 : checkBlock bigPrimes 23988 ks3 = true := by decide

private def ks4 : List ℕ := [
  1, 3, 2, 1, 2, 5, 4, 2, 3, 9, 3, 1, 2, 6, 9, 32, 6, 4, 1, 5, 1, 2, 2, 2, 1, 1, 1, 7, 1, 2, 13, 1, 10, 1, 2, 1, 3,
  3, 4, 2, 1, 3, 4, 2, 1, 3, 1, 2, 3, 2, 5, 1, 3, 6, 1, 1, 2, 4, 1, 1, 1, 1, 8, 3, 5, 3, 1, 4, 2, 2, 1, 2, 2, 3,
  1, 3, 2, 2, 2, 18, 4, 1, 2, 1, 6, 3, 2, 3, 4, 2, 3, 2, 3, 1, 1, 8, 3, 2, 1, 2, 7, 3, 4, 1, 2, 4, 2, 6, 4, 2, 1
]
set_option maxRecDepth 4096 in
private lemma ok4 : checkBlock bigPrimes 25320 ks4 = true := by decide

private def ks5 : List ℕ := [
  4, 2, 2, 2, 1, 1, 2, 1, 6, 4, 2, 4, 2, 2, 1, 1, 2, 2, 10, 1, 1, 4, 2, 5, 3, 1, 4, 2, 2, 4, 2, 3, 3, 18, 1, 1, 3,
  3, 1, 3, 6, 7, 7, 21, 4, 2, 3, 6, 5, 1, 1, 3, 1, 9, 7, 4, 2, 1, 17, 1, 6, 6, 1, 1, 3, 2, 2, 1, 10, 1, 4, 2, 6, 1,
  1, 5, 4, 2, 6, 4, 2, 3, 4, 2, 5, 1, 2, 1, 5, 4, 1, 2, 3, 2, 48, 1, 2, 1, 6, 3, 5, 14, 3, 2, 1, 2, 4, 2, 2, 1, 7
]
set_option maxRecDepth 4096 in
private lemma ok5 : checkBlock bigPrimes 26652 ks5 = true := by decide

private def ks6 : List ℕ := [
  4, 1, 10, 3, 6, 3, 1, 1, 1, 2, 2, 3, 10, 11, 5, 4, 2, 5, 1, 3, 2, 8, 5, 4, 2, 2, 1, 1, 5, 4, 2, 5, 6, 3, 1, 2, 4,
  1, 3, 6, 7, 1, 2, 4, 1, 4, 1, 1, 5, 1, 3, 1, 10, 1, 4, 2, 1, 1, 3, 2, 3, 3, 1, 5, 1, 3, 4, 1, 3, 1, 11, 1, 5, 3,
  3, 4, 2, 1, 1, 1, 2, 2, 6, 13, 4, 2, 1, 2, 7, 3, 6, 1, 6, 1, 4, 2, 1, 2, 3, 1, 3, 2, 1, 1, 6, 3, 5, 1, 3, 2, 3
]
set_option maxRecDepth 4096 in
private lemma ok6 : checkBlock bigPrimes 27984 ks6 = true := by decide

private def ks7 : List ℕ := [
  4, 2, 3, 5, 6, 3, 1, 1, 4, 2, 1, 2, 7, 1, 4, 2, 6, 3, 2, 7, 4, 1, 1, 3, 3, 4, 1, 1, 4, 2, 3, 6, 4, 2, 4, 2, 2,
  1, 4, 2, 3, 6, 4, 1, 3, 3, 2, 1, 9, 4, 1, 5, 3, 3, 6, 3, 1, 17, 1, 2, 8, 6, 5, 4, 2, 1, 1, 4, 1, 4, 2, 1, 1, 2,
  3, 3, 5, 1, 1, 2, 4, 2, 3, 1, 4, 2, 9, 3, 4, 2, 3, 29, 3, 4, 2, 8, 1, 4, 1, 2, 1, 1, 4, 1, 11, 1, 2, 5, 5, 3, 1
]
set_option maxRecDepth 4096 in
private lemma ok7 : checkBlock bigPrimes 29316 ks7 = true := by decide

private def ks8 : List ℕ := [
  1, 1, 2, 2, 1, 2, 3, 5, 6, 1, 2, 1, 4, 2, 1, 1, 1, 1, 2, 2, 2, 5, 6, 3, 1, 1, 4, 2, 10, 4, 2, 5, 1, 3, 3, 1, 1,
  5, 4, 2, 5, 3, 1, 4, 1, 1, 5, 3, 3, 1, 1, 3, 2, 8, 5, 13, 1, 1, 8, 1, 17, 3, 1, 6, 6, 13, 7, 4, 2, 1, 1, 4, 1, 3,
  2, 9, 3, 1, 4, 2, 9, 3, 4, 2, 1, 5, 3, 3, 4, 2, 1, 1, 4, 2, 4, 2, 4, 2, 11, 7, 1, 5, 1, 3, 12, 6, 11, 5, 6, 1, 2
]
set_option maxRecDepth 4096 in
private lemma ok8 : checkBlock bigPrimes 30648 ks8 = true := by decide

private def ks9 : List ℕ := [
  1, 4, 2, 7, 1, 4, 2, 2, 1, 1, 4, 2, 4, 2, 6, 5, 1, 2, 3, 2, 4, 1, 3, 1, 5, 4, 2, 2, 2, 5, 1, 1, 2, 1, 10, 1, 1,
  2, 2, 5, 3, 3, 3, 1, 6, 4, 1, 4, 2, 1, 3, 4, 2, 2, 2, 3, 1, 12, 4, 2, 3, 1, 6, 6, 1, 7, 3, 2, 1, 5, 9, 1, 6, 5,
  1, 3, 4, 2, 1, 2, 1, 2, 2, 3, 2, 12, 1, 2, 1, 1, 5, 1, 3, 4, 2, 5, 4, 2, 2, 5, 1, 3, 3, 3, 9, 3, 6, 6, 7, 1, 1
]
set_option maxRecDepth 4096 in
private lemma ok9 : checkBlock bigPrimes 31980 ks9 = true := by decide

private def ks10 : List ℕ := [
  2, 2, 3, 1, 4, 2, 3, 3, 1, 3, 10, 4, 1, 1, 3, 1, 4, 2, 1, 3, 4, 2, 1, 1, 1, 1, 2, 1, 5, 9, 3, 6, 3, 2, 1, 3, 2,
  1, 1, 4, 2, 2, 9, 1, 4, 2, 3, 4, 1, 5, 7, 3, 1, 13, 1, 9, 15, 1, 5, 7, 1, 4, 1, 18, 8, 5, 7, 3, 1, 1, 2, 3, 3, 6,
  4, 1, 3, 4, 2, 1, 1, 4, 1, 2, 3, 2, 3, 2, 1, 1, 6, 4, 2, 1, 4, 2, 2, 3, 5, 1, 1, 6, 1, 1, 5, 4, 2, 3, 2, 5, 4
]
set_option maxRecDepth 4096 in
private lemma ok10 : checkBlock bigPrimes 33312 ks10 = true := by decide

private def ks11 : List ℕ := [
  2, 4, 2, 3, 1, 4, 2, 1, 3, 2, 4, 2, 5, 3, 3, 4, 2, 1, 4, 2, 6, 1, 2, 20, 3, 2, 2, 10, 1, 5, 6, 3, 5, 11, 1, 2, 2,
  1, 3, 2, 2, 2, 1, 9, 15, 4, 2, 13, 1, 16, 3, 1, 10, 1, 5, 3, 1, 6, 8, 1, 4, 2, 2, 1, 3, 12, 1, 1, 1, 6, 3, 5, 1, 1,
  1, 7, 4, 1, 4, 1, 7, 1, 10, 5, 10, 3, 1, 6, 5, 4, 2, 4, 2, 8, 5, 4, 1, 1, 4, 2, 3, 3, 1, 4, 2, 3, 3, 2, 7, 4, 2
]
set_option maxRecDepth 4096 in
private lemma ok11 : checkBlock bigPrimes 34644 ks11 = true := by decide

private def ks12 : List ℕ := [
  1, 2, 3, 1, 7, 1, 9, 1, 1, 8, 1, 1, 4, 2, 3, 2, 14, 3, 4, 2, 1, 1, 1, 4, 2, 1, 2, 3, 1, 4, 2, 2, 9, 1, 2, 7, 6,
  5, 1, 3, 1, 1, 4, 1, 8, 3, 1, 1, 3, 3, 3, 6, 3, 4, 2, 1, 2, 4, 2, 3, 1, 1, 1, 3, 2, 2, 6, 1, 1, 2, 2, 2, 3, 2,
  3, 1, 5, 1, 1, 2, 3, 5, 7, 1, 6, 1, 2, 1, 3, 2, 1, 9, 3, 2, 8, 1, 5, 5, 3, 3, 2, 1, 1, 2, 14, 3, 2, 4, 1, 12, 4
]
set_option maxRecDepth 4096 in
private lemma ok12 : checkBlock bigPrimes 35976 ks12 = true := by decide

private def ks13 : List ℕ := [
  1, 1, 2, 4, 1, 1, 4, 2, 2, 3, 6, 1, 5, 6, 3, 1, 1, 2, 2, 1, 1, 1, 1, 2, 8, 9, 7, 1, 2, 1, 5, 11, 1, 7, 1, 9, 3,
  5, 4, 2, 6, 5, 1, 3, 4, 2, 1, 3, 2, 1, 10, 5, 5, 3, 1, 10, 3, 1, 3, 5, 13, 3, 1, 2, 3, 5, 9, 1, 6, 4, 1, 3, 2, 2,
  1, 5, 4, 2, 4, 2, 2, 1, 3, 4, 1, 1, 5, 8, 3, 1, 2, 5, 8, 3, 4, 1, 1, 8, 4, 2, 9, 15, 9, 4, 1, 1, 5, 1, 2, 8, 1
]
set_option maxRecDepth 4096 in
private lemma ok13 : checkBlock bigPrimes 37308 ks13 = true := by decide

private def ks14 : List ℕ := [
  5, 1, 2, 1, 2, 3, 1, 2, 1, 1, 3, 5, 3, 3, 5, 1, 1, 3, 2, 2, 11, 5, 4, 1, 2, 5, 1, 3, 1, 2, 9, 3, 4, 2, 5, 8, 3,
  2, 1, 2, 9, 1, 4, 1, 5, 1, 3, 2, 1, 1, 1, 6, 8, 4, 2, 1, 1, 4, 2, 14, 3, 1, 7, 1, 1, 5, 3, 3, 2, 5, 5, 3, 2, 2,
  9, 1, 4, 2, 2, 5, 3, 3, 3, 5, 5, 3, 3, 6, 3, 1, 3, 1, 2, 2, 1, 8, 3, 4, 2, 1, 1, 2, 2, 1, 6, 1, 4, 2, 1, 2, 7
]
set_option maxRecDepth 4096 in
private lemma ok14 : checkBlock bigPrimes 38640 ks14 = true := by decide

private lemma solve_block (m0 m : ℕ) (ks : List ℕ)
    (hok : checkBlock bigPrimes m0 ks = true) (hlen : ks.length = 111)
    (hm12 : m % 12 = 0) (hm0 : m0 % 12 = 0) (hlo : m0 ≤ m) (hhi : m < m0 + 1332) :
    ∃ k : ℕ, 1 ≤ k ∧ (if k % 2 = 0 then (m + 2 ^ k + 1).Prime else (m + 2 ^ k - 1).Prime) := by
  have hidx : (m - m0) / 12 < ks.length := by rw [hlen]; omega
  obtain ⟨k, hk, hp⟩ := checkBlock_sound bigPrimes bigPrimes_prime ks m0 hok ((m - m0) / 12) hidx
  rw [show m0 + 12 * ((m - m0) / 12) = m by omega] at hp
  exact ⟨k, hk, prime_cand_to_if hp⟩

theorem OMA.solution :
    OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi _ hm4 hm3
  have hm12 : m % 12 = 0 := by omega
  have hge : 19992 ≤ m := by omega
  have hlt : m < 39972 := by omega
  by_cases h0 : m < 21324
  · exact solve_block 19992 m ks0 ok0 rfl hm12 (by decide) (by omega) h0
  by_cases h1 : m < 22656
  · exact solve_block 21324 m ks1 ok1 rfl hm12 (by decide) (by omega) h1
  by_cases h2 : m < 23988
  · exact solve_block 22656 m ks2 ok2 rfl hm12 (by decide) (by omega) h2
  by_cases h3 : m < 25320
  · exact solve_block 23988 m ks3 ok3 rfl hm12 (by decide) (by omega) h3
  by_cases h4 : m < 26652
  · exact solve_block 25320 m ks4 ok4 rfl hm12 (by decide) (by omega) h4
  by_cases h5 : m < 27984
  · exact solve_block 26652 m ks5 ok5 rfl hm12 (by decide) (by omega) h5
  by_cases h6 : m < 29316
  · exact solve_block 27984 m ks6 ok6 rfl hm12 (by decide) (by omega) h6
  by_cases h7 : m < 30648
  · exact solve_block 29316 m ks7 ok7 rfl hm12 (by decide) (by omega) h7
  by_cases h8 : m < 31980
  · exact solve_block 30648 m ks8 ok8 rfl hm12 (by decide) (by omega) h8
  by_cases h9 : m < 33312
  · exact solve_block 31980 m ks9 ok9 rfl hm12 (by decide) (by omega) h9
  by_cases h10 : m < 34644
  · exact solve_block 33312 m ks10 ok10 rfl hm12 (by decide) (by omega) h10
  by_cases h11 : m < 35976
  · exact solve_block 34644 m ks11 ok11 rfl hm12 (by decide) (by omega) h11
  by_cases h12 : m < 37308
  · exact solve_block 35976 m ks12 ok12 rfl hm12 (by decide) (by omega) h12
  by_cases h13 : m < 38640
  · exact solve_block 37308 m ks13 ok13 rfl hm12 (by decide) (by omega) h13
  exact solve_block 38640 m ks14 ok14 rfl hm12 (by decide) (by omega) (by omega)
