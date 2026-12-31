import OMAReductions.R_oeis_a235712_R1_H1_R1_H1_R1

-- Proof oeis-a235712.R1.H1.R1.H1.R1.H1:
-- Among all primes q ≤ 300 with 7 ≤ q and q % 5 = 1, only q = 131 and q = 181
-- satisfy ¬IsSquare (2 : ZMod q), IsSquare (33 : ZMod q), IsSquare (129 : ZMod q),
-- and ¬(q - 6).Prime.
--   For q = 131: a = 3 works (131 - 1 - 3 = 127 is prime, 2^3 + 1 = 9 = 3^2).
--   For q = 181: a = 1 works (181 - 1 - 1 = 179 is prime, 2^1 + 1 = 3, (3/181) = 1).
-- Agent: Antigravity
-- Model: Gemini

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n = 0 then 1
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) :
    ∀ fuel b n, n < 2 ^ fuel → (powModAux m fuel b n : ZMod m) = (b : ZMod m) ^ n
  | 0, b, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp [powModAux]
  | fuel + 1, b, n, hn => by
    unfold powModAux
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn; omega
      have ih := powModAux_spec m fuel ((b * b) % m) (n / 2) hlt
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      by_cases h1 : n % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul, ih, hmod, ← sq, ← pow_mul, ← pow_succ']
        congr 1; omega
      · simp only [h1, ↓reduceIte]
        rw [ih, hmod, ← sq, ← pow_mul]
        congr 1; omega

private lemma not_isSquare_of_powMod {q a r : ℕ} [Fact q.Prime]
    (ha : (a : ZMod q) ≠ 0) (hqodd : Odd q)
    (hpm : powModAux q 8 a ((q - 1) / 2) = r) (hlt : (q - 1) / 2 < 2 ^ 8)
    (hr : (r : ZMod q) ≠ 1) :
    ¬ IsSquare (a : ZMod q) := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h0; apply ha; rw [hx, h0, zero_mul]
  have heq : 2 * ((q - 1) / 2) = q - 1 := by
    obtain ⟨k, rfl⟩ := hqodd; omega
  have h1 : (a : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, heq, ZMod.pow_card_sub_one_eq_one hx0]
  have h2 := powModAux_spec q 8 a ((q - 1) / 2) hlt
  rw [hpm, h1] at h2
  exact hr h2

private def hasSmallDiv (k : ℕ) : Bool :=
  (List.range 18).any fun d => 2 ≤ d && d < k && k % d == 0

private lemma hasSmallDiv_spec {k : ℕ} (h : hasSmallDiv k = true) :
    ∃ d : ℕ, 2 ≤ d ∧ d < k ∧ d ∣ k := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  exact ⟨d, hd.1.1, hd.1.2, Nat.dvd_of_mod_eq_zero hd.2⟩

private def okK (k : ℕ) : Bool :=
  !(7 ≤ k && k % 5 == 1) ||
  (k ∈ ([11, 31, 41, 61, 71, 101, 131, 151, 181, 191, 211, 241, 251, 271, 281] : List ℕ)) ||
  hasSmallDiv k

private lemma primes_mod5_le300 {q : ℕ} (hq : q.Prime) (hle : q ≤ 300) (h7 : 7 ≤ q)
    (h5 : q % 5 = 1) :
    q ∈ ([11, 31, 41, 61, 71, 101, 131, 151, 181, 191, 211, 241, 251, 271, 281] : List ℕ) := by
  have hc0 : (List.range 100).all (fun k => okK k) = true := by decide
  have hc1 : (List.range 100).all (fun k => okK (k + 100)) = true := by decide
  have hc2 : (List.range 101).all (fun k => okK (k + 200)) = true := by decide
  have hk : okK q = true := by
    by_cases h1 : q < 100
    · exact List.all_eq_true.mp hc0 q (List.mem_range.mpr h1)
    · by_cases h2 : q < 200
      · have := List.all_eq_true.mp hc1 (q - 100) (List.mem_range.mpr (by omega))
        simpa [show q - 100 + 100 = q by omega] using this
      · have := List.all_eq_true.mp hc2 (q - 200) (List.mem_range.mpr (by omega))
        simpa [show q - 200 + 200 = q by omega] using this
  unfold okK at hk
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq, beq_eq_false_iff_ne] at hk
  rcases hk with ((hbad | hbad) | hmem) | hdiv
  · omega
  · omega
  · exact hmem
  · obtain ⟨d, hd2, hdl, hdvd⟩ := hasSmallDiv_spec hdiv
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hs <;> omega

private lemma zmod_ne_one_of_nat {q r : ℕ} (h : ¬ r ≡ 1 [MOD q]) : (r : ZMod q) ≠ 1 := fun heq =>
  h ((ZMod.natCast_eq_natCast_iff r 1 q).mp (by simpa using heq))

private lemma zmod_two_eq_sq {q s : ℕ} (h : 2 ≡ s * s [MOD q]) : (2 : ZMod q) = (s : ZMod q) * (s : ZMod q) := by
  have := (ZMod.natCast_eq_natCast_iff 2 (s * s) q).mpr h
  simpa [Nat.cast_mul] using this

private lemma zmod_ne_zero_of_nat {q a : ℕ} (h : ¬ q ∣ a) : (a : ZMod q) ≠ 0 := fun heq =>
  h ((ZMod.natCast_eq_zero_iff a q).mp heq)

theorem OMA.solution : OMA.R_oeis_a235712_R1_H1_R1_H1_R1.H1 := by
  intro q hle hq h7 h5 hn2 h33 h129 hn6
  have hmem := primes_mod5_le300 hq hle h7 h5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 11: q - 6 = 5 is prime
    exact absurd (by decide : (11 - 6).Prime) hn6
  · -- q = 31: 8^2 = 64 ≡ 2 (mod 31)
    exact absurd ⟨(8 : ZMod 31), zmod_two_eq_sq (by decide)⟩ hn2
  · -- q = 41: 17^2 = 289 ≡ 2 (mod 41)
    exact absurd ⟨(17 : ZMod 41), zmod_two_eq_sq (by decide)⟩ hn2
  · -- q = 61: 33^30 ≡ 60 (mod 61)
    exact absurd h33 (@not_isSquare_of_powMod 61 33 60 ⟨by decide⟩ (zmod_ne_zero_of_nat (by decide)) (by decide) (by decide) (by decide) (zmod_ne_one_of_nat (by decide)))
  · -- q = 71: 12^2 = 144 ≡ 2 (mod 71)
    exact absurd ⟨(12 : ZMod 71), zmod_two_eq_sq (by decide)⟩ hn2
  · -- q = 101: 129^50 ≡ 100 (mod 101)
    exact absurd h129 (@not_isSquare_of_powMod 101 129 100 ⟨by decide⟩ (zmod_ne_zero_of_nat (by decide)) (by decide) (by decide) (by decide) (zmod_ne_one_of_nat (by decide)))
  · -- q = 131: witness a = 3
    refine ⟨3, by decide, by omega, Or.inr ⟨by decide, ?_⟩⟩
    norm_num
  · -- q = 151: 46^2 ≡ 2 (mod 151)
    exact absurd ⟨(46 : ZMod 151), zmod_two_eq_sq (by decide)⟩ hn2
  · -- q = 181: witness a = 1
    refine ⟨1, by decide, by omega, Or.inr ⟨by norm_num, ?_⟩⟩
    norm_num
  · -- q = 191: 57^2 ≡ 2 (mod 191)
    exact absurd ⟨(57 : ZMod 191), zmod_two_eq_sq (by norm_num [Nat.ModEq])⟩ hn2
  · -- q = 211: 33^105 ≡ 210 (mod 211)
    exact absurd h33 (@not_isSquare_of_powMod 211 33 210 ⟨by norm_num⟩ (zmod_ne_zero_of_nat (by norm_num)) (by decide) (by rfl) (by norm_num) (zmod_ne_one_of_nat (by norm_num [Nat.ModEq])))
  · -- q = 241: 22^2 ≡ 2 (mod 241)
    exact absurd ⟨(22 : ZMod 241), zmod_two_eq_sq (by norm_num [Nat.ModEq])⟩ hn2
  · -- q = 251: 129^125 ≡ 250 (mod 251)
    exact absurd h129 (@not_isSquare_of_powMod 251 129 250 ⟨by norm_num⟩ (zmod_ne_zero_of_nat (by norm_num)) (by decide) (by rfl) (by norm_num) (zmod_ne_one_of_nat (by norm_num [Nat.ModEq])))
  · -- q = 271: 96^2 ≡ 2 (mod 271)
    exact absurd ⟨(96 : ZMod 271), zmod_two_eq_sq (by decide)⟩ hn2
  · -- q = 281: 132^2 ≡ 2 (mod 281)
    exact absurd ⟨(132 : ZMod 281), zmod_two_eq_sq (by decide)⟩ hn2
