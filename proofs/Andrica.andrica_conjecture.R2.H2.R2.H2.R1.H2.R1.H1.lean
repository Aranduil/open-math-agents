import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
For every `m` with `300 < m ≤ 600` and `m + 1` prime (48 values of `m`), we choose
`z = (m + 1) ^ 2` and an explicit prime `y` strictly between `m * (m + 1)` and `(m + 1) ^ 2`
whose predecessor `y - 1` is smooth (all prime factors ≤ 137). Each `y` is certified prime
via `lucas_primality` with a structural binary modular exponentiation checked in the kernel.
Since both `y` and `m + 1` are prime and strictly exceed `m`, no prime `r ≤ m` divides
`y` or `z = (m + 1) ^ 2`.
-/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | fuel + 1, a, e, p =>
    if e == 0 then 1 % p
    else
      let r := powModAux fuel ((a * a) % p) (e / 2) p
      if e % 2 == 1 then (r * a) % p else r

private lemma powModAux_eq : ∀ fuel a e p, e < 2 ^ fuel → powModAux fuel a e p = a ^ e % p
  | 0, a, e, p, he => by
    have : e = 0 := by omega
    subst this
    simp [powModAux]
  | fuel + 1, a, e, p, he => by
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_eq fuel ((a * a) % p) (e / 2) p hdiv]
      have hsq : ((a * a) % p) ^ (e / 2) % p = a ^ (2 * (e / 2)) % p := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, pow_mul, sq]
      by_cases h1 : e % 2 = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        rw [Nat.mod_mul_mod, Nat.mul_mod, hsq, ← Nat.mul_mod, ← pow_succ]
        congr 2; omega
      · have h1f : (e % 2 == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        rw [hsq]
        congr 2; omega

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rs => q ^ e * prodPow rs

private lemma prime_mem_of_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ x ∈ fs, x.1.Prime) → q ∣ prodPow fs → ∃ e, (q, e) ∈ fs
  | [], _, hd => absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one
  | (r, e) :: rs, hfs, hd => by
    simp only [prodPow] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hr := hq.dvd_of_dvd_pow h
      have heq := (Nat.prime_dvd_prime_iff_eq hq (hfs (r, e) (by simp))).mp hr
      subst heq
      exact ⟨e, by simp⟩
    · obtain ⟨e', he'⟩ := prime_mem_of_dvd_prodPow hq rs (fun x hx => hfs x (by simp [hx])) h
      exact ⟨e', by simp [he']⟩

private lemma prime_of_lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
    (hp1 : 1 < p) (hp_lt : p - 1 < 2 ^ 20)
    (hprod : prodPow fs = p - 1)
    (hfs : ∀ x ∈ fs, x.1.Prime)
    (hpow : powModAux 20 a (p - 1) p = 1)
    (hdiv : ∀ x ∈ fs, powModAux 20 a ((p - 1) / x.1) p ≠ 1) : p.Prime := by
  have hcast_eq : ∀ e, e < 2 ^ 20 → powModAux 20 a e p = 1 → (a : ZMod p) ^ e = 1 := by
    intro e he h
    have hm : a ^ e % p = 1 := by rwa [← powModAux_eq 20 a e p he]
    have hc : ((a ^ e : ℕ) : ZMod p) = ((a ^ e % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ _).symm
    rw [← Nat.cast_pow, hc, hm, Nat.cast_one]
  have hcast_ne : ∀ e, e < 2 ^ 20 → powModAux 20 a e p ≠ 1 → (a : ZMod p) ^ e ≠ 1 := by
    intro e he h h1
    apply h
    rw [powModAux_eq 20 a e p he]
    have : ((a ^ e : ℕ) : ZMod p) = 1 := by simpa [Nat.cast_pow] using h1
    have hval := congrArg ZMod.val this
    rw [ZMod.val_natCast] at hval
    have : (1 : ZMod p).val = 1 := by
      have : Fact (1 < p) := ⟨hp1⟩
      exact ZMod.val_one p
    omega
  refine lucas_primality p (a : ZMod p) (hcast_eq (p - 1) hp_lt hpow) ?_
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨e, he⟩ := prime_mem_of_dvd_prodPow hq fs hfs hqd
  have he_lt : (p - 1) / q < 2 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hp_lt
  exact hcast_ne ((p - 1) / q) he_lt (hdiv (q, e) he)

private def isSmallPrime : ℕ → Bool
  | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 61 | 137 => true
  | _ => false

private lemma isSmallPrime_sound (q : ℕ) (h : isSmallPrime q = true) : q.Prime := by
  unfold isSmallPrime at h
  split at h <;> first | contradiction | norm_num

private def checkCert (c : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (m, y, a, fs) := c
  (m * (m + 1) < y) &&
  (y < (m + 1) ^ 2) &&
  (y - 1 < 1048576) &&
  (prodPow fs == y - 1) &&
  fs.all (fun x => isSmallPrime x.1) &&
  (powModAux 20 a (y - 1) y == 1) &&
  fs.all (fun x => powModAux 20 a ((y - 1) / x.1) y != 1)

private def certs : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (306, 94117, 2, [(2, 2), (3, 1), (11, 1), (23, 1), (31, 1)]),
  (310, 96601, 11, [(2, 3), (3, 1), (5, 2), (7, 1), (23, 1)]),
  (312, 97813, 2, [(2, 2), (3, 2), (11, 1), (13, 1), (19, 1)]),
  (316, 100189, 2, [(2, 2), (3, 2), (11, 2), (23, 1)]),
  (330, 109441, 14, [(2, 7), (3, 2), (5, 1), (19, 1)]),
  (336, 113437, 2, [(2, 2), (3, 2), (23, 1), (137, 1)]),
  (346, 120121, 29, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1)]),
  (348, 121501, 2, [(2, 2), (3, 5), (5, 3)]),
  (352, 124489, 11, [(2, 3), (3, 2), (7, 1), (13, 1), (19, 1)]),
  (358, 128761, 14, [(2, 3), (3, 1), (5, 1), (29, 1), (37, 1)]),
  (366, 134401, 19, [(2, 8), (3, 1), (5, 2), (7, 1)]),
  (372, 139121, 3, [(2, 4), (5, 1), (37, 1), (47, 1)]),
  (378, 143617, 5, [(2, 8), (3, 1), (11, 1), (17, 1)]),
  (382, 146609, 3, [(2, 4), (7, 2), (11, 1), (17, 1)]),
  (388, 151201, 17, [(2, 5), (3, 3), (5, 2), (7, 1)]),
  (396, 157217, 3, [(2, 5), (17, 3)]),
  (400, 160651, 2, [(2, 1), (3, 3), (5, 2), (7, 1), (17, 1)]),
  (408, 167077, 5, [(2, 2), (3, 3), (7, 1), (13, 1), (17, 1)]),
  (418, 175447, 3, [(2, 1), (3, 5), (19, 2)]),
  (420, 177101, 2, [(2, 2), (5, 2), (7, 1), (11, 1), (23, 1)]),
  (430, 185641, 41, [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1)]),
  (432, 187111, 7, [(2, 1), (3, 5), (5, 1), (7, 1), (11, 1)]),
  (438, 192557, 2, [(2, 2), (7, 1), (13, 1), (23, 2)]),
  (442, 196081, 31, [(2, 4), (3, 1), (5, 1), (19, 1), (43, 1)]),
  (448, 201251, 7, [(2, 1), (5, 4), (7, 1), (23, 1)]),
  (456, 208657, 5, [(2, 4), (3, 4), (7, 1), (23, 1)]),
  (460, 212161, 7, [(2, 6), (3, 1), (5, 1), (13, 1), (17, 1)]),
  (462, 214033, 5, [(2, 4), (3, 1), (7, 3), (13, 1)]),
  (466, 217907, 6, [(2, 1), (13, 1), (17, 2), (29, 1)]),
  (478, 229321, 23, [(2, 3), (3, 2), (5, 1), (7, 2), (13, 1)]),
  (486, 237161, 3, [(2, 3), (5, 1), (7, 2), (11, 2)]),
  (490, 240769, 29, [(2, 7), (3, 2), (11, 1), (19, 1)]),
  (498, 248821, 6, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (29, 1)]),
  (502, 252541, 2, [(2, 2), (3, 2), (5, 1), (23, 1), (61, 1)]),
  (508, 258721, 23, [(2, 5), (3, 1), (5, 1), (7, 2), (11, 1)]),
  (520, 271003, 2, [(2, 1), (3, 1), (31, 2), (47, 1)]),
  (522, 273061, 2, [(2, 2), (3, 2), (5, 1), (37, 1), (41, 1)]),
  (540, 292601, 3, [(2, 3), (5, 2), (7, 1), (11, 1), (19, 1)]),
  (546, 298817, 3, [(2, 6), (7, 1), (23, 1), (29, 1)]),
  (556, 310081, 11, [(2, 6), (3, 1), (5, 1), (17, 1), (19, 1)]),
  (562, 316801, 31, [(2, 7), (3, 2), (5, 2), (11, 1)]),
  (568, 323467, 2, [(2, 1), (3, 1), (11, 1), (13, 2), (29, 1)]),
  (570, 325729, 14, [(2, 5), (3, 3), (13, 1), (29, 1)]),
  (576, 332641, 19, [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1)]),
  (586, 344251, 3, [(2, 1), (3, 4), (5, 3), (17, 1)]),
  (592, 351121, 29, [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]),
  (598, 358531, 3, [(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (37, 1)]),
  (600, 361001, 3, [(2, 3), (5, 3), (19, 2)])
]

private lemma checkCert_sound (c : ℕ × ℕ × ℕ × List (ℕ × ℕ)) (hc : checkCert c = true) :
    let (m, y, _, _) := c
    m * (m + 1) < y ∧ y < (m + 1) ^ 2 ∧ y.Prime := by
  rcases c with ⟨m, y, a, fs⟩
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne, ne_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hlt⟩, hprod⟩, hfs⟩, hpow⟩, hdiv⟩
  have hp1 : 1 < y := by nlinarith
  have hpr : y.Prime := prime_of_lucas_cert y a fs hp1 hlt hprod
    (fun x hx => isSmallPrime_sound x.1 (hfs x hx)) hpow hdiv
  exact ⟨hlo, hhi, hpr⟩

private def hasSmallDiv (n : ℕ) : Bool :=
  n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 ||
  n % 11 == 0 || n % 13 == 0 || n % 17 == 0 || n % 19 == 0 || n % 23 == 0

private lemma not_prime_of_hasSmallDiv (n : ℕ) (h24 : 24 ≤ n) (h : hasSmallDiv n = true) :
    ¬ n.Prime := by
  intro hp
  have aux : ∀ d, 2 ≤ d → d < n → n % d = 0 → False := fun d hd hlt hm => by
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm)
    omega
  simp only [hasSmallDiv, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact aux 2 (by omega) (by omega) h
  · exact aux 3 (by omega) (by omega) h
  · exact aux 5 (by omega) (by omega) h
  · exact aux 7 (by omega) (by omega) h
  · exact aux 11 (by omega) (by omega) h
  · exact aux 13 (by omega) (by omega) h
  · exact aux 17 (by omega) (by omega) h
  · exact aux 19 (by omega) (by omega) h
  · exact aux 23 (by omega) (by omega) h

private def hasCert (m : ℕ) : Bool :=
  certs.any (fun c => c.1 == m)

private lemma certs_ok : certs.all checkCert = true := by
  decide +kernel

private lemma cover_ok : (List.range 300).all (fun i =>
    hasSmallDiv (i + 302) || hasCert (i + 301)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro m x hlo hhi _ _ _ hx hp hs
  have hmem_range : m - 301 ∈ List.range 300 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp cover_ok (m - 301) hmem_range
  have hm1 : m - 301 + 302 = m + 1 := by omega
  have hm0 : m - 301 + 301 = m := by omega
  rw [hm1, hm0] at hcov
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with hdiv | hcert
  · exact absurd hp (not_prime_of_hasSmallDiv (m + 1) (by omega) hdiv)
  · obtain ⟨c, hc_mem, hc_eq⟩ := List.any_eq_true.mp hcert
    simp only [beq_iff_eq] at hc_eq
    have hc_ok := List.all_eq_true.mp certs_ok c hc_mem
    obtain ⟨hy_lo, hy_hi, hy_prime⟩ := checkCert_sound c hc_ok
    rw [hc_eq] at hy_lo hy_hi
    refine ⟨c.2.1, (m + 1) ^ 2, lt_of_le_of_lt hx hy_lo, hy_hi, hs, ?_⟩
    intro r hr hrm
    constructor
    · intro hd
      have := (Nat.prime_dvd_prime_iff_eq hr hy_prime).mp hd
      nlinarith
    · intro hd
      have hrm1 := hr.dvd_of_dvd_pow hd
      have := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrm1
      omega
