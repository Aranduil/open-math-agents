import OMAReductions.R_oeis_a321576_R3_H2_R1_H1_R1

private def bitStep (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((st.1 * st.1) % m, st.2.1 / 2, if st.2.1 % 2 = 0 then st.2.2 else (st.2.2 * st.1) % m)

private def inv (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ :=
  (st.2.2 * st.1 ^ st.2.1) % m

private lemma bitStep_inv (m : ℕ) (st : ℕ × ℕ × ℕ) :
    inv m (bitStep m st) = inv m st := by
  rcases st with ⟨b, e, acc⟩
  unfold inv bitStep
  dsimp only
  change _ ≡ _ [MOD m]
  have hsq : ((b * b) % m) ^ (e / 2) ≡ (b ^ 2) ^ (e / 2) [MOD m] := by
    rw [sq]
    exact (Nat.mod_modEq (b * b) m).pow (e / 2)
  rw [← pow_mul] at hsq
  split_ifs with h
  · have he : 2 * (e / 2) = e := by omega
    rw [he] at hsq
    exact hsq.mul_left acc
  · have he : 2 * (e / 2) + 1 = e := by omega
    have hmul := (Nat.mod_modEq (acc * b) m).mul hsq
    have hring : acc * b * b ^ (2 * (e / 2)) = acc * b ^ e := by
      rw [mul_assoc, ← pow_succ', he]
    rwa [hring] at hmul

private def step4 (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  bitStep m (bitStep m (bitStep m (bitStep m st)))

private lemma step4_inv (m : ℕ) (st : ℕ × ℕ × ℕ) : inv m (step4 m st) = inv m st := by
  simp only [step4, bitStep_inv]

private def step16 (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  step4 m (step4 m (step4 m (step4 m st)))

private lemma step16_inv (m : ℕ) (st : ℕ × ℕ × ℕ) : inv m (step16 m st) = inv m st := by
  simp only [step16, step4_inv]

private def step32 (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  step16 m (step16 m st)

private lemma step32_inv (m : ℕ) (st : ℕ × ℕ × ℕ) : inv m (step32 m st) = inv m st := by
  simp only [step32, step16_inv]

private lemma powMod16_eq (b e m : ℕ) (hz : (step16 m (b, e, 1)).2.1 = 0) :
    (step16 m (b, e, 1)).2.2 % m = b ^ e % m := by
  have h := step16_inv m (b, e, 1)
  unfold inv at h
  rw [hz, pow_zero, mul_one, one_mul] at h
  exact h

private def checkChainAux (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (m : ℕ) :
    ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Option ℕ
  | st, [] => if st.2.1 = 0 then some (st.2.2 % m) else none
  | st, nxt :: rest => if f st = nxt then checkChainAux f m nxt rest else none

private lemma checkChainAux_eq (f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (m : ℕ)
    (hf : ∀ st, inv m (f st) = inv m st) :
    ∀ (ch : List (ℕ × ℕ × ℕ)) (st : ℕ × ℕ × ℕ) (res : ℕ),
      checkChainAux f m st ch = some res → inv m st = res
  | [], st, res, h => by
    simp only [checkChainAux] at h
    split_ifs at h with hz
    simp only [Option.some.injEq] at h
    unfold inv
    rw [hz, pow_zero, mul_one, h]
  | nxt :: rest, st, res, h => by
    simp only [checkChainAux] at h
    split_ifs at h with hstep
    have ih := checkChainAux_eq f m hf rest nxt res h
    rw [← hf st, hstep]
    exact ih

private def checkChain (m : ℕ) (st : ℕ × ℕ × ℕ) (ch : List (ℕ × ℕ × ℕ)) : Option ℕ :=
  checkChainAux (step32 m) m st ch

private lemma powMod_of_chain (b e m res : ℕ) (ch : List (ℕ × ℕ × ℕ))
    (h : checkChain m (b, e, 1) ch = some res) : b ^ e % m = res := by
  have hinv := checkChainAux_eq (step32 m) m (step32_inv m) ch (b, e, 1) res h
  simpa [inv] using hinv

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))), (∀ x ∈ fs, x.1.Prime) →
      q ∣ (fs.map fun x => x.1 ^ x.2.1).prod → ∃ x ∈ fs, x.1 = q
  | [], _, hd => by
    simp at hd
    exact absurd hd hq.ne_one
  | x :: xs, hps, hd => by
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hx : x.1.Prime := hps x (by simp)
      rcases hx.eq_one_or_self_of_dvd q hqx with hq1 | rfl
      · exact absurd hq1 hq.ne_one
      · exact ⟨x, by simp, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_of_prime_dvd_prod hq xs (fun z hz => hps z (by simp [hz])) h2
      exact ⟨y, by simp [hy], rfl⟩

private lemma prime_of_lucas (n a : ℕ) (ch_all : List (ℕ × ℕ × ℕ))
    (fs : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hn : 2 ≤ n)
    (hprod : (fs.map fun x => x.1 ^ x.2.1).prod = n - 1)
    (hpow : checkChain n (a, n - 1, 1) ch_all = some 1)
    (hprimes : ∀ x ∈ fs, x.1.Prime)
    (hcheck : fs.all (fun x =>
      match checkChain n (a, (n - 1) / x.1, 1) x.2.2 with
      | some r => r != 1
      | none => false) = true) :
    n.Prime := by
  refine lucas_primality n (a : ZMod n) ?_ ?_
  · have h1 : a ^ (n - 1) % n = 1 := powMod_of_chain a (n - 1) n 1 ch_all hpow
    have hmod : a ^ (n - 1) ≡ 1 [MOD n] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  · intro q hq hqdvd
    rw [← hprod] at hqdvd
    obtain ⟨x, hxmem, rfl⟩ := mem_of_prime_dvd_prod hq fs hprimes hqdvd
    have hb := List.all_eq_true.mp hcheck x hxmem
    cases hres : checkChain n (a, (n - 1) / x.1, 1) x.2.2 with
    | none => simp [hres] at hb
    | some r =>
      simp only [hres, bne_iff_ne, ne_eq] at hb
      have hr : a ^ ((n - 1) / x.1) % n = r :=
        powMod_of_chain a ((n - 1) / x.1) n r x.2.2 hres
      intro hbad
      have hcast : ((a ^ ((n - 1) / x.1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        simpa using hbad
      have hmod : a ^ ((n - 1) / x.1) ≡ 1 [MOD n] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      have hmod' : a ^ ((n - 1) / x.1) % n = 1 := by
        rw [Nat.ModEq] at hmod
        rw [hmod, Nat.mod_eq_of_lt (by omega)]
      exact hb (hr.symm.trans hmod')

private lemma prime_53 : Nat.Prime 53 :=
  prime_of_lucas 53 2 [(10, 0, 1)] [(2, 2, [(10, 0, 52)]), (13, 1, [(10, 0, 16)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_61 : Nat.Prime 61 :=
  prime_of_lucas 61 2 [(22, 0, 1)] [(2, 2, [(22, 0, 60)]), (3, 1, [(22, 0, 47)]), (5, 1, [(22, 0, 9)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_67 : Nat.Prime 67 :=
  prime_of_lucas 67 2 [(16, 0, 1)] [(2, 1, [(16, 0, 66)]), (3, 1, [(16, 0, 37)]), (11, 1, [(16, 0, 64)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_73 : Nat.Prime 73 :=
  prime_of_lucas 73 5 [(32, 0, 1)] [(2, 3, [(32, 0, 72)]), (3, 2, [(32, 0, 8)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_83 : Nat.Prime 83 :=
  prime_of_lucas 83 2 [(26, 0, 1)] [(2, 1, [(26, 0, 82)]), (41, 1, [(26, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_89 : Nat.Prime 89 :=
  prime_of_lucas 89 3 [(8, 0, 1)] [(2, 3, [(8, 0, 88)]), (11, 1, [(8, 0, 64)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_103 : Nat.Prime 103 :=
  prime_of_lucas 103 5 [(98, 0, 1)] [(2, 1, [(98, 0, 102)]), (3, 1, [(98, 0, 56)]), (17, 1, [(98, 0, 72)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_107 : Nat.Prime 107 :=
  prime_of_lucas 107 2 [(57, 0, 1)] [(2, 1, [(57, 0, 106)]), (53, 1, [(57, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_53) (by decide)

private lemma prime_113 : Nat.Prime 113 :=
  prime_of_lucas 113 3 [(28, 0, 1)] [(2, 4, [(28, 0, 112)]), (7, 1, [(28, 0, 49)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_127 : Nat.Prime 127 :=
  prime_of_lucas 127 3 [(81, 0, 1)] [(2, 1, [(81, 0, 126)]), (3, 2, [(81, 0, 107)]), (7, 1, [(81, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_131 : Nat.Prime 131 :=
  prime_of_lucas 131 2 [(41, 0, 1)] [(2, 1, [(41, 0, 130)]), (5, 1, [(41, 0, 53)]), (13, 1, [(41, 0, 107)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_137 : Nat.Prime 137 :=
  prime_of_lucas 137 3 [(123, 0, 1)] [(2, 3, [(123, 0, 136)]), (17, 1, [(123, 0, 122)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_149 : Nat.Prime 149 :=
  prime_of_lucas 149 2 [(30, 0, 1)] [(2, 2, [(30, 0, 148)]), (37, 1, [(30, 0, 16)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_151 : Nat.Prime 151 :=
  prime_of_lucas 151 6 [(69, 0, 1)] [(2, 1, [(69, 0, 150)]), (3, 1, [(69, 0, 32)]), (5, 2, [(69, 0, 59)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_157 : Nat.Prime 157 :=
  prime_of_lucas 157 5 [(109, 0, 1)] [(2, 2, [(109, 0, 156)]), (3, 1, [(109, 0, 12)]), (13, 1, [(109, 0, 130)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_163 : Nat.Prime 163 :=
  prime_of_lucas 163 2 [(119, 0, 1)] [(2, 1, [(119, 0, 162)]), (3, 4, [(119, 0, 104)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_167 : Nat.Prime 167 :=
  prime_of_lucas 167 5 [(16, 0, 1)] [(2, 1, [(16, 0, 166)]), (83, 1, [(16, 0, 25)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_83) (by decide)

private lemma prime_173 : Nat.Prime 173 :=
  prime_of_lucas 173 2 [(142, 0, 1)] [(2, 2, [(142, 0, 172)]), (43, 1, [(142, 0, 16)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_179 : Nat.Prime 179 :=
  prime_of_lucas 179 2 [(101, 0, 1)] [(2, 1, [(101, 0, 178)]), (89, 1, [(101, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_89) (by decide)

private lemma prime_181 : Nat.Prime 181 :=
  prime_of_lucas 181 2 [(129, 0, 1)] [(2, 2, [(129, 0, 180)]), (3, 2, [(129, 0, 48)]), (5, 1, [(129, 0, 59)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_191 : Nat.Prime 191 :=
  prime_of_lucas 191 19 [(98, 0, 1)] [(2, 1, [(98, 0, 190)]), (5, 1, [(98, 0, 39)]), (19, 1, [(98, 0, 52)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_193 : Nat.Prime 193 :=
  prime_of_lucas 193 5 [(84, 0, 1)] [(2, 6, [(84, 0, 192)]), (3, 1, [(84, 0, 84)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_197 : Nat.Prime 197 :=
  prime_of_lucas 197 2 [(101, 0, 1)] [(2, 2, [(101, 0, 196)]), (7, 2, [(101, 0, 104)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_199 : Nat.Prime 199 :=
  prime_of_lucas 199 3 [(81, 0, 1)] [(2, 1, [(81, 0, 198)]), (3, 2, [(81, 0, 106)]), (11, 1, [(81, 0, 125)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_211 : Nat.Prime 211 :=
  prime_of_lucas 211 2 [(24, 0, 1)] [(2, 1, [(24, 0, 210)]), (3, 1, [(24, 0, 196)]), (5, 1, [(24, 0, 107)]), (7, 1, [(24, 0, 171)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide) (by decide)

private lemma prime_223 : Nat.Prime 223 :=
  prime_of_lucas 223 3 [(43, 0, 1)] [(2, 1, [(43, 0, 222)]), (3, 1, [(43, 0, 183)]), (37, 1, [(43, 0, 60)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_227 : Nat.Prime 227 :=
  prime_of_lucas 227 2 [(160, 0, 1)] [(2, 1, [(160, 0, 226)]), (113, 1, [(160, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_113) (by decide)

private lemma prime_229 : Nat.Prime 229 :=
  prime_of_lucas 229 6 [(25, 0, 1)] [(2, 2, [(25, 0, 228)]), (3, 1, [(25, 0, 134)]), (19, 1, [(25, 0, 165)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_233 : Nat.Prime 233 :=
  prime_of_lucas 233 3 [(204, 0, 1)] [(2, 3, [(204, 0, 232)]), (29, 1, [(204, 0, 37)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_239 : Nat.Prime 239 :=
  prime_of_lucas 239 7 [(170, 0, 1)] [(2, 1, [(170, 0, 238)]), (7, 1, [(170, 0, 24)]), (17, 1, [(170, 0, 211)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_241 : Nat.Prime 241 :=
  prime_of_lucas 241 7 [(54, 0, 1)] [(2, 4, [(54, 0, 240)]), (3, 1, [(54, 0, 15)]), (5, 1, [(54, 0, 91)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_251 : Nat.Prime 251 :=
  prime_of_lucas 251 6 [(189, 0, 1)] [(2, 1, [(189, 0, 250)]), (5, 3, [(189, 0, 219)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide) (by decide)

private lemma prime_257 : Nat.Prime 257 :=
  prime_of_lucas 257 3 [(1, 0, 1)] [(2, 8, [(1, 0, 256)])] (by decide) (by decide) (by decide)
    (by rintro x hx; simp only [List.mem_singleton] at hx; subst hx; decide) (by decide)

private lemma prime_263 : Nat.Prime 263 :=
  prime_of_lucas 263 5 [(157, 0, 1)] [(2, 1, [(157, 0, 262)]), (131, 1, [(157, 0, 25)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_131) (by decide)

private lemma prime_269 : Nat.Prime 269 :=
  prime_of_lucas 269 2 [(93, 0, 1)] [(2, 2, [(93, 0, 268)]), (67, 1, [(93, 0, 16)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_67) (by decide)

private lemma prime_271 : Nat.Prime 271 :=
  prime_of_lucas 271 6 [(16, 0, 1)] [(2, 1, [(16, 0, 270)]), (3, 3, [(16, 0, 242)]), (5, 1, [(16, 0, 10)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_277 : Nat.Prime 277 :=
  prime_of_lucas 277 5 [(165, 0, 1)] [(2, 2, [(165, 0, 276)]), (3, 1, [(165, 0, 116)]), (23, 1, [(165, 0, 27)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_281 : Nat.Prime 281 :=
  prime_of_lucas 281 3 [(16, 0, 1)] [(2, 3, [(16, 0, 280)]), (5, 1, [(16, 0, 86)]), (7, 1, [(16, 0, 249)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_283 : Nat.Prime 283 :=
  prime_of_lucas 283 3 [(92, 0, 1)] [(2, 1, [(92, 0, 282)]), (3, 1, [(92, 0, 238)]), (47, 1, [(92, 0, 163)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_293 : Nat.Prime 293 :=
  prime_of_lucas 293 2 [(133, 0, 1)] [(2, 2, [(133, 0, 292)]), (73, 1, [(133, 0, 16)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_73) (by decide)

private lemma prime_307 : Nat.Prime 307 :=
  prime_of_lucas 307 5 [(90, 0, 1)] [(2, 1, [(90, 0, 306)]), (3, 2, [(90, 0, 289)]), (17, 1, [(90, 0, 81)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_359 : Nat.Prime 359 :=
  prime_of_lucas 359 7 [(254, 0, 1)] [(2, 1, [(254, 0, 358)]), (179, 1, [(254, 0, 49)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_179) (by decide)

private lemma prime_383 : Nat.Prime 383 :=
  prime_of_lucas 383 5 [(57, 0, 1)] [(2, 1, [(57, 0, 382)]), (191, 1, [(57, 0, 25)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_191) (by decide)

private lemma prime_431 : Nat.Prime 431 :=
  prime_of_lucas 431 7 [(375, 0, 1)] [(2, 1, [(375, 0, 430)]), (5, 1, [(375, 0, 95)]), (43, 1, [(375, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_461 : Nat.Prime 461 :=
  prime_of_lucas 461 2 [(319, 0, 1)] [(2, 2, [(319, 0, 460)]), (5, 1, [(319, 0, 88)]), (23, 1, [(319, 0, 262)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_479 : Nat.Prime 479 :=
  prime_of_lucas 479 13 [(178, 0, 1)] [(2, 1, [(178, 0, 478)]), (239, 1, [(178, 0, 169)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_239) (by decide)

private lemma prime_503 : Nat.Prime 503 :=
  prime_of_lucas 503 5 [(98, 0, 1)] [(2, 1, [(98, 0, 502)]), (251, 1, [(98, 0, 25)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_251) (by decide)

private lemma prime_541 : Nat.Prime 541 :=
  prime_of_lucas 541 2 [(43, 0, 1)] [(2, 2, [(43, 0, 540)]), (3, 3, [(43, 0, 129)]), (5, 1, [(43, 0, 48)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_587 : Nat.Prime 587 :=
  prime_of_lucas 587 2 [(83, 0, 1)] [(2, 1, [(83, 0, 586)]), (293, 1, [(83, 0, 4)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_293) (by decide)

private lemma prime_821 : Nat.Prime 821 :=
  prime_of_lucas 821 2 [(154, 0, 1)] [(2, 2, [(154, 0, 820)]), (5, 1, [(154, 0, 470)]), (41, 1, [(154, 0, 159)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_1193 : Nat.Prime 1193 :=
  prime_of_lucas 1193 3 [(648, 0, 1)] [(2, 3, [(648, 0, 1192)]), (149, 1, [(648, 0, 596)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_149) (by decide)

private lemma prime_1399 : Nat.Prime 1399 :=
  prime_of_lucas 1399 13 [(92, 0, 1)] [(2, 1, [(92, 0, 1398)]), (3, 1, [(92, 0, 1008)]), (233, 1, [(92, 0, 259)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_233) (by decide)

private lemma prime_2141 : Nat.Prime 2141 :=
  prime_of_lucas 2141 2 [(190, 0, 1)] [(2, 2, [(190, 0, 2140)]), (5, 1, [(190, 0, 893)]), (107, 1, [(190, 0, 1627)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_107) (by decide)

private lemma prime_4523 : Nat.Prime 4523 :=
  prime_of_lucas 4523 5 [(4503, 0, 1)] [(2, 1, [(4503, 0, 4522)]), (7, 1, [(4503, 0, 4344)]), (17, 1, [(4503, 0, 4359)]), (19, 1, [(4503, 0, 3670)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide) (by decide)

private lemma prime_5333 : Nat.Prime 5333 :=
  prime_of_lucas 5333 2 [(3586, 0, 1)] [(2, 2, [(3586, 0, 5332)]), (31, 1, [(3586, 0, 3670)]), (43, 1, [(3586, 0, 2454)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_5449 : Nat.Prime 5449 :=
  prime_of_lucas 5449 7 [(4286, 0, 1)] [(2, 3, [(4286, 0, 5448)]), (3, 1, [(4286, 0, 3974)]), (227, 1, [(4286, 0, 960)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_227) (by decide)

private lemma prime_5527 : Nat.Prime 5527 :=
  prime_of_lucas 5527 5 [(1347, 0, 1)] [(2, 1, [(1347, 0, 5526)]), (3, 2, [(1347, 0, 876)]), (307, 1, [(1347, 0, 1925)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_307) (by decide)

private lemma prime_7487 : Nat.Prime 7487 :=
  prime_of_lucas 7487 5 [(3522, 0, 1)] [(2, 1, [(3522, 0, 7486)]), (19, 1, [(3522, 0, 4480)]), (197, 1, [(3522, 0, 64)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_197) (by decide)

private lemma prime_9623 : Nat.Prime 9623 :=
  prime_of_lucas 9623 5 [(4809, 0, 1)] [(2, 1, [(4809, 0, 9622)]), (17, 1, [(4809, 0, 9500)]), (283, 1, [(4809, 0, 2)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_283) (by decide)

private lemma prime_11411 : Nat.Prime 11411 :=
  prime_of_lucas 11411 7 [(2787, 0, 1)] [(2, 1, [(2787, 0, 11410)]), (5, 1, [(2787, 0, 8420)]), (7, 1, [(2787, 0, 2255)]), (163, 1, [(2787, 0, 7476)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_163) (by decide)

private lemma prime_13267 : Nat.Prime 13267 :=
  prime_of_lucas 13267 3 [(10100, 0, 1)] [(2, 1, [(10100, 0, 13266)]), (3, 2, [(10100, 0, 199)]), (11, 1, [(10100, 0, 12321)]), (67, 1, [(10100, 0, 11595)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_67) (by decide)

private lemma prime_15193 : Nat.Prime 15193 :=
  prime_of_lucas 15193 5 [(4193, 0, 1)] [(2, 3, [(4193, 0, 15192)]), (3, 2, [(4193, 0, 10602)]), (211, 1, [(4193, 0, 4507)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_211) (by decide)

private lemma prime_18121 : Nat.Prime 18121 :=
  prime_of_lucas 18121 23 [(15674, 0, 1)] [(2, 3, [(15674, 0, 18120)]), (3, 1, [(15674, 0, 17371)]), (5, 1, [(15674, 0, 7717)]), (151, 1, [(15674, 0, 10052)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_151) (by decide)

private lemma prime_18287 : Nat.Prime 18287 :=
  prime_of_lucas 18287 5 [(18185, 0, 1)] [(2, 1, [(18185, 0, 18286)]), (41, 1, [(18185, 0, 3293)]), (223, 1, [(18185, 0, 4672)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_223) (by decide)

private lemma prime_22109 : Nat.Prime 22109 :=
  prime_of_lucas 22109 2 [(8837, 0, 1)] [(2, 2, [(8837, 0, 22108)]), (5527, 1, [(8837, 0, 16)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · exact prime_5527) (by decide)

private lemma prime_23671 : Nat.Prime 23671 :=
  prime_of_lucas 23671 3 [(15818, 0, 1)] [(2, 1, [(15818, 0, 23670)]), (3, 2, [(15818, 0, 14743)]), (5, 1, [(15818, 0, 14186)]), (263, 1, [(15818, 0, 3011)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_263) (by decide)

private lemma prime_43441 : Nat.Prime 43441 :=
  prime_of_lucas 43441 11 [(31978, 0, 1)] [(2, 4, [(31978, 0, 43440)]), (3, 1, [(31978, 0, 29263)]), (5, 1, [(31978, 0, 31360)]), (181, 1, [(31978, 0, 13353)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_181) (by decide)

private lemma prime_56377 : Nat.Prime 56377 :=
  prime_of_lucas 56377 5 [(2116, 0, 1)] [(2, 3, [(2116, 0, 56376)]), (3, 5, [(2116, 0, 27527)]), (29, 1, [(2116, 0, 20510)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide) (by decide)

private lemma prime_80929 : Nat.Prime 80929 :=
  prime_of_lucas 80929 19 [(55841, 0, 1)] [(2, 5, [(55841, 0, 80928)]), (3, 2, [(55841, 0, 42280)]), (281, 1, [(55841, 0, 58206)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · exact prime_281) (by decide)

private lemma prime_150287 : Nat.Prime 150287 :=
  prime_of_lucas 150287 5 [(51887, 0, 1)] [(2, 1, [(51887, 0, 150286)]), (163, 1, [(51887, 0, 98315)]), (461, 1, [(51887, 0, 146124)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · exact prime_163
    · exact prime_461) (by decide)

private lemma prime_730753 : Nat.Prime 730753 :=
  prime_of_lucas 730753 5 [(389862, 0, 1)] [(2, 7, [(389862, 0, 730752)]), (3, 1, [(389862, 0, 280300)]), (11, 1, [(389862, 0, 17373)]), (173, 1, [(389862, 0, 705015)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_173) (by decide)

private lemma prime_1121297 : Nat.Prime 1121297 :=
  prime_of_lucas 1121297 3 [(471250, 0, 1)] [(2, 4, [(471250, 0, 1121296)]), (11, 1, [(471250, 0, 943452)]), (23, 1, [(471250, 0, 1068004)]), (277, 1, [(471250, 0, 120259)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_277) (by decide)

private lemma prime_1504073 : Nat.Prime 1504073 :=
  prime_of_lucas 1504073 3 [(164156, 0, 1)] [(2, 3, [(164156, 0, 1504072)]), (229, 1, [(164156, 0, 8192)]), (821, 1, [(164156, 0, 265948)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · exact prime_229
    · exact prime_821) (by decide)

private lemma prime_2349023 : Nat.Prime 2349023 :=
  prime_of_lucas 2349023 5 [(299944, 0, 1)] [(2, 1, [(299944, 0, 2349022)]), (13, 1, [(299944, 0, 289590)]), (167, 1, [(299944, 0, 112774)]), (541, 1, [(299944, 0, 89785)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact prime_167
    · exact prime_541) (by decide)

private lemma prime_3690437 : Nat.Prime 3690437 :=
  prime_of_lucas 3690437 2 [(2052261, 0, 1)] [(2, 2, [(2052261, 0, 3690436)]), (173, 1, [(2052261, 0, 2049105)]), (5333, 1, [(2052261, 0, 1881474)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · exact prime_173
    · exact prime_5333) (by decide)

private lemma prime_7812551 : Nat.Prime 7812551 :=
  prime_of_lucas 7812551 13 [(1405154, 0, 1)] [(2, 1, [(1405154, 0, 7812550)]), (5, 2, [(1405154, 0, 1250236)]), (37, 1, [(1405154, 0, 6481258)]), (41, 1, [(1405154, 0, 5353387)]), (103, 1, [(1405154, 0, 1715913)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact prime_103) (by decide)

private lemma prime_13821503 : Nat.Prime 13821503 :=
  prime_of_lucas 13821503 5 [(10963307, 0, 1)] [(2, 1, [(10963307, 0, 13821502)]), (61, 1, [(10963307, 0, 484479)]), (193, 1, [(10963307, 0, 246342)]), (587, 1, [(10963307, 0, 5592295)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · exact prime_61
    · exact prime_193
    · exact prime_587) (by decide)

private lemma prime_13822297 : Nat.Prime 13822297 :=
  prime_of_lucas 13822297 5 [(9809846, 0, 1)] [(2, 3, [(9809846, 0, 13822296)]), (3, 1, [(9809846, 0, 4233977)]), (269, 1, [(9809846, 0, 2027372)]), (2141, 1, [(9809846, 0, 11592803)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact prime_269
    · exact prime_2141) (by decide)

private lemma prime_22000409 : Nat.Prime 22000409 :=
  prime_of_lucas 22000409 3 [(8045688, 0, 1)] [(2, 3, [(8045688, 0, 22000408)]), (241, 1, [(8045688, 0, 18284288)]), (11411, 1, [(8045688, 0, 17342730)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · exact prime_241
    · exact prime_11411) (by decide)

private lemma prime_852133201 : Nat.Prime 852133201 :=
  prime_of_lucas 852133201 17 [(819552592, 0, 1)] [(2, 4, [(819552592, 0, 852133200)]), (3, 1, [(819552592, 0, 382258210)]), (5, 2, [(819552592, 0, 397488225)]), (157, 1, [(819552592, 0, 606045187)]), (4523, 1, [(819552592, 0, 669717376)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_157
    · exact prime_4523) (by decide)

private lemma prime_1218757957 : Nat.Prime 1218757957 :=
  prime_of_lucas 1218757957 5 [(951218746, 0, 1)] [(2, 2, [(951218746, 0, 1218757956)]), (3, 1, [(951218746, 0, 138872139)]), (13, 1, [(951218746, 0, 310803030)]), (7812551, 1, [(951218746, 0, 143618372)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_7812551) (by decide)

private lemma prime_2328563701 : Nat.Prime 2328563701 :=
  prime_of_lucas 2328563701 2 [(1704375720, 0, 1)] [(2, 2, [(1704375720, 0, 2328563700)]), (3, 4, [(1704375720, 0, 633541961)]), (5, 2, [(1704375720, 0, 1700438475)]), (23, 1, [(1704375720, 0, 922964859)]), (29, 1, [(1704375720, 0, 2216151871)]), (431, 1, [(1704375720, 0, 841823151)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact prime_431) (by decide)

private lemma prime_15242475217 : Nat.Prime 15242475217 :=
  prime_of_lucas 15242475217 11 [(8527482101, 3, 9582845533), (4763693824, 0, 1)] [(2, 4, [(8527482101, 1, 5848585991), (4763693824, 0, 15242475216)]), (3, 1, [(8527482101, 1, 10100174492), (4763693824, 0, 6904935811)]), (53, 1, [(8527482101, 0, 1902076832)]), (271, 1, [(8527482101, 0, 8716301539)]), (22109, 1, [(8527482101, 0, 7479575169)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact prime_53
    · exact prime_271
    · exact prime_22109) (by decide)

private lemma prime_164504919713 : Nat.Prime 164504919713 :=
  prime_of_lucas 164504919713 3 [(44016615756, 38, 10434470478), (27502865829, 0, 1)] [(2, 5, [(44016615756, 19, 24627073829), (27502865829, 0, 164504919712)]), (7, 1, [(44016615756, 5, 53813274749), (27502865829, 0, 29330076364)]), (199, 1, [(44016615756, 0, 98140976461)]), (3690437, 1, [(44016615756, 0, 53499022480)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact prime_199
    · exact prime_3690437) (by decide)

private lemma prime_493649414941 : Nat.Prime 493649414941 :=
  prime_of_lucas 493649414941 6 [(386088379222, 114, 163564601629), (273638719266, 0, 1)] [(2, 2, [(386088379222, 57, 43667770162), (273638719266, 0, 493649414940)]), (3, 1, [(386088379222, 38, 296955376291), (273638719266, 0, 476722872099)]), (5, 1, [(386088379222, 22, 268930182813), (273638719266, 0, 225590758293)]), (11, 1, [(386088379222, 10, 302250760157), (273638719266, 0, 433041857140)]), (13267, 1, [(386088379222, 0, 56525445633)]), (56377, 1, [(386088379222, 0, 334547091971)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact prime_13267
    · exact prime_56377) (by decide)

private lemma prime_535006138814359 : Nat.Prime 535006138814359 :=
  prime_of_lucas 535006138814359 3 [(164749562755130, 124565, 118221146728197), (162977825214360, 0, 1)] [(2, 1, [(164749562755130, 62282, 534087594057250), (162977825214360, 0, 535006138814358)]), (3, 1, [(164749562755130, 41521, 15755348830496), (162977825214360, 0, 255875287486298)]), (149, 1, [(164749562755130, 836, 329622789882316), (162977825214360, 0, 104433371034733)]), (257, 1, [(164749562755130, 484, 210900029304320), (162977825214360, 0, 501409065994985)]), (2328563701, 1, [(164749562755130, 0, 202700052670019)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact prime_149
    · exact prime_257
    · exact prime_2328563701) (by decide)

private lemma prime_26986333437777017 : Nat.Prime 26986333437777017 :=
  prime_of_lucas 26986333437777017 3 [(22792814746986649, 6283245, 10352069649894250), (20494906005938316, 0, 1)] [(2, 3, [(22792814746986649, 3141622, 4921262186913856), (20494906005938316, 0, 26986333437777016)]), (89, 1, [(22792814746986649, 70598, 12242595124339990), (20494906005938316, 0, 6151290376402370)]), (137, 1, [(22792814746986649, 45863, 15586759313662245), (20494906005938316, 0, 11996161147099161)]), (227, 1, [(22792814746986649, 27679, 10701280661590965), (20494906005938316, 0, 11105363603389095)]), (1218757957, 1, [(22792814746986649, 0, 17575989442244665)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · exact prime_89
    · exact prime_137
    · exact prime_227
    · exact prime_1218757957) (by decide)

private lemma prime_40122362455616221971122353 : Nat.Prime 40122362455616221971122353 :=
  prime_of_lucas 40122362455616221971122353 13 [(2023860357684540592632192, 9341715475454978, 2519018512732035384968626), (37208231912169461763162961, 2175037, 20053328877195278822403811), (32496220062440036742354134, 0, 1)] [(2, 4, [(2023860357684540592632192, 4670857737727489, 11429506511645151146051143), (37208231912169461763162961, 1087518, 37344154159450294869793994), (32496220062440036742354134, 0, 40122362455616221971122352)]), (3, 1, [(2023860357684540592632192, 3113905158484992, 37229887108425136985457772), (37208231912169461763162961, 725012, 16027849842485203137440147), (32496220062440036742354134, 0, 29863571176316070410659987)]), (7, 1, [(2023860357684540592632192, 1334530782207854, 33674681230773848457308482), (37208231912169461763162961, 310719, 14302558345710141232800921), (32496220062440036742354134, 0, 24066873909376971531227605)]), (127, 1, [(2023860357684540592632192, 73556814767362, 23337608564444021681498079), (37208231912169461763162961, 17126, 7259647804153422562078314), (32496220062440036742354134, 0, 1428434022191751180207249)]), (293, 1, [(2023860357684540592632192, 31882987970836, 4226758759406043968605407), (37208231912169461763162961, 7423, 24430429551012543843953717), (32496220062440036742354134, 0, 17179869184)]), (1193, 1, [(2023860357684540592632192, 7830440465595, 22644403510354660879311336), (37208231912169461763162961, 1823, 8166930463006762889986725), (32496220062440036742354134, 0, 27578054828076211969286774)]), (5449, 1, [(2023860357684540592632192, 1714390801147, 21146040285177137049757854), (37208231912169461763162961, 399, 11752209088987336435132505), (32496220062440036742354134, 0, 27415891270802103716720576)]), (493649414941, 1, [(2023860357684540592632192, 18923, 13053527688454019243812649), (37208231912169461763162961, 0, 9684553745317150218424480)])] (by decide) (by decide) (by decide)
    (by
    rintro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact prime_127
    · exact prime_293
    · exact prime_1193
    · exact prime_5449
    · exact prime_493649414941) (by decide)

private lemma le_seven_of_prime_dvd_630 {q : ℕ} (hq : q.Prime) (hd : q ∣ 630) : q ≤ 7 := by
  have h1 : q ∣ 2 * (3 * (3 * (5 * 7))) := hd
  rcases hq.dvd_mul.mp h1 with h | h
  · exact le_trans (Nat.le_of_dvd (by decide) h) (by decide)
  · rcases hq.dvd_mul.mp h with h | h
    · exact le_trans (Nat.le_of_dvd (by decide) h) (by decide)
    · rcases hq.dvd_mul.mp h with h | h
      · exact le_trans (Nat.le_of_dvd (by decide) h) (by decide)
      · rcases hq.dvd_mul.mp h with h | h
        · exact le_trans (Nat.le_of_dvd (by decide) h) (by decide)
        · exact Nat.le_of_dvd (by decide) h

private lemma solve_case (p q r : ℕ) (hp_lo : 150 < p) (hp_le : p ≤ 300)
    (hq : q.Prime) (hr : r.Prime) (hr3 : 3 ≤ r)
    (h2p : 2 ^ p - 1 ≡ 1 [MOD p * q]) (h2q : 2 ^ q - 1 ≡ 1 [MOD p * q])
    (hz1 : (step16 r (2, p, 1)).2.1 = 0)
    (hdiv : (step16 r (2, p, 1)).2.2 % r = 1)
    (hz2 : (step16 (r - 1) (2, p, 1)).2.1 = 0)
    (hgcd : 630 * p % Nat.gcd (r - 1) (((step16 (r - 1) (2, p, 1)).2.2 % (r - 1) + (r - 1) - 2) % (r - 1)) = 0) :
    ∃ r' : ℕ, r'.Prime ∧ (r' ∣ 2 ^ p - 1 ∨ r' ∣ 2 ^ q - 1) ∧ ¬ (r' ≡ 1 [MOD p * q]) := by
  refine ⟨r, hr, Or.inl ?_, ?_⟩
  · rw [powMod16_eq 2 p r hz1] at hdiv
    have h2p_ge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hmod : 2 ^ p ≡ 1 [MOD r] := by
      rw [Nat.ModEq, hdiv, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (2 ^ p - 1) + 1 ≡ 0 + 1 [MOD r] := by
      simpa [Nat.sub_add_cancel h2p_ge] using hmod
    have hmod0 : 2 ^ p - 1 ≡ 0 [MOD r] := Nat.ModEq.add_right_cancel' 1 hmod2
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod0)
  · intro hr_mod
    have hr_dvd : p * q ∣ r - 1 := by
      have h1 : (r - 1) + 1 ≡ 0 + 1 [MOD p * q] := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hr_mod
      have h0 : r - 1 ≡ 0 [MOD p * q] := Nat.ModEq.add_right_cancel' 1 h1
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0)
    have h2p_ge2 : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have h2p_dvd : p * q ∣ 2 ^ p - 2 := by
      have h1 : (2 ^ p - 2) + 1 ≡ 0 + 1 [MOD p * q] := by
        have : (2 ^ p - 2) + 1 = 2 ^ p - 1 := by omega
        simpa [this] using h2p
      have h0 : 2 ^ p - 2 ≡ 0 [MOD p * q] := Nat.ModEq.add_right_cancel' 1 h1
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0)
    set m := r - 1
    set a := (step16 m (2, p, 1)).2.2 % m
    set b := (a + m - 2) % m
    have hm2 : 2 ≤ m := by omega
    have ha_eq : a = 2 ^ p % m := powMod16_eq 2 p m hz2
    have hb_mod : 2 ^ p - 2 ≡ b [MOD m] := by
      have h1 : b + 2 ≡ (a + m - 2) + 2 [MOD m] :=
        Nat.ModEq.add_right 2 (Nat.mod_modEq (a + m - 2) m)
      have h2 : (a + m - 2) + 2 = a + m := by omega
      have h3 : a + m ≡ a [MOD m] := by
        rw [Nat.ModEq, Nat.add_mod_right]
      have h4 : a ≡ 2 ^ p [MOD m] := by
        rw [ha_eq]
        exact Nat.mod_modEq (2 ^ p) m
      have h5 : b + 2 ≡ (2 ^ p - 2) + 2 [MOD m] := by
        have htr := h1.trans (h2 ▸ h3.trans h4)
        rwa [Nat.sub_add_cancel h2p_ge2]
      exact (Nat.ModEq.add_right_cancel' 2 h5).symm
    have hb_mod_pq : 2 ^ p - 2 ≡ b [MOD p * q] := Nat.ModEq.of_dvd hr_dvd hb_mod
    have hb_dvd : p * q ∣ b := by
      have h0 : 0 ≡ 2 ^ p - 2 [MOD p * q] := by
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_zero_of_dvd h2p_dvd]
      have h0b : 0 ≡ b [MOD p * q] := h0.trans hb_mod_pq
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h0b.symm)
    have hgcd_dvd : p * q ∣ Nat.gcd m b := Nat.dvd_gcd hr_dvd hb_dvd
    have hgcd_630 : Nat.gcd m b ∣ 630 * p := Nat.dvd_of_mod_eq_zero hgcd
    have hpq_630 : p * q ∣ 630 * p := dvd_trans hgcd_dvd hgcd_630
    have hq_630 : q ∣ 630 := by
      have h' : p * q ∣ p * 630 := by rwa [mul_comm 630 p] at hpq_630
      exact (mul_dvd_mul_iff_left (by omega : p ≠ 0)).mp h'
    have hq7 : q ≤ 7 := le_seven_of_prime_dvd_630 hq hq_630
    have h2q_le : 2 ^ q - 1 ≤ 127 := by
      have : 2 ^ q ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hq7
      omega
    have h2q_ge : 2 ≤ 2 ^ q - 1 := by
      have hq2 : 2 ≤ q := hq.two_le
      have : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
      omega
    have hpq_gt : 127 < p * q := by
      have : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2q
    omega

private def primes151 : List ℕ := [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def checkBlock (lo : ℕ) : Bool :=
  (List.range 16).all fun i =>
    let q := lo + i
    q ∈ primes151 || [2, 3, 5, 7, 11, 13, 17].any (fun d => q % d == 0)

private lemma mem_primes_of_block (lo q : ℕ)
    (hblk : checkBlock lo = true) (hlo : lo ≤ q) (hhi : q < lo + 16)
    (hq : q.Prime) (hq17 : 17 < q) : q ∈ primes151 := by
  have hmem : q - lo ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hblk (q - lo) hmem
  have hqeq : lo + (q - lo) = q := by omega
  simp only [hqeq, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h | h
  · exact h
  · rw [List.any_eq_true] at h
    obtain ⟨d, hdmem, hdmod⟩ := h
    simp only [beq_iff_eq] at hdmod
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

private lemma prime_mem_list {p : ℕ} (hlo : 150 < p) (hle : p ≤ 300) (hp : p.Prime) :
    p ∈ primes151 := by
  by_cases h0 : p < 167
  · exact mem_primes_of_block 151 p (by decide) (by omega) h0 hp (by omega)
  by_cases h1 : p < 183
  · exact mem_primes_of_block 167 p (by decide) (by omega) h1 hp (by omega)
  by_cases h2 : p < 199
  · exact mem_primes_of_block 183 p (by decide) (by omega) h2 hp (by omega)
  by_cases h3 : p < 215
  · exact mem_primes_of_block 199 p (by decide) (by omega) h3 hp (by omega)
  by_cases h4 : p < 231
  · exact mem_primes_of_block 215 p (by decide) (by omega) h4 hp (by omega)
  by_cases h5 : p < 247
  · exact mem_primes_of_block 231 p (by decide) (by omega) h5 hp (by omega)
  by_cases h6 : p < 263
  · exact mem_primes_of_block 247 p (by decide) (by omega) h6 hp (by omega)
  by_cases h7 : p < 279
  · exact mem_primes_of_block 263 p (by decide) (by omega) h7 hp (by omega)
  by_cases h8 : p < 295
  · exact mem_primes_of_block 279 p (by decide) (by omega) h8 hp (by omega)
  exact mem_primes_of_block 285 p (by decide) (by omega) (by omega) hp (by omega)

theorem OMA.solution : OMA.R_oeis_a321576_R3_H2_R1_H1_R1.H2 := by
  intro p q hp_lo hp_le hp hq _ h2p h2q
  have hmem : p ∈ primes151 := prime_mem_list hp_lo hp_le hp
  simp only [primes151, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_case 151 q 18121 hp_lo hp_le hq prime_18121 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 157 q 852133201 hp_lo hp_le hq prime_852133201 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 163 q 150287 hp_lo hp_le hq prime_150287 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 167 q 2349023 hp_lo hp_le hq prime_2349023 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 173 q 730753 hp_lo hp_le hq prime_730753 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 179 q 359 hp_lo hp_le hq prime_359 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 181 q 43441 hp_lo hp_le hq prime_43441 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 191 q 383 hp_lo hp_le hq prime_383 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 193 q 13821503 hp_lo hp_le hq prime_13821503 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 197 q 7487 hp_lo hp_le hq prime_7487 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 199 q 164504919713 hp_lo hp_le hq prime_164504919713 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 211 q 15193 hp_lo hp_le hq prime_15193 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 223 q 18287 hp_lo hp_le hq prime_18287 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 227 q 26986333437777017 hp_lo hp_le hq prime_26986333437777017 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 229 q 1504073 hp_lo hp_le hq prime_1504073 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 233 q 1399 hp_lo hp_le hq prime_1399 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 239 q 479 hp_lo hp_le hq prime_479 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 241 q 22000409 hp_lo hp_le hq prime_22000409 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 251 q 503 hp_lo hp_le hq prime_503 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 257 q 535006138814359 hp_lo hp_le hq prime_535006138814359 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 263 q 23671 hp_lo hp_le hq prime_23671 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 269 q 13822297 hp_lo hp_le hq prime_13822297 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 271 q 15242475217 hp_lo hp_le hq prime_15242475217 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 277 q 1121297 hp_lo hp_le hq prime_1121297 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 281 q 80929 hp_lo hp_le hq prime_80929 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 283 q 9623 hp_lo hp_le hq prime_9623 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
  · exact solve_case 293 q 40122362455616221971122353 hp_lo hp_le hq prime_40122362455616221971122353 (by decide) h2p h2q (by decide) (by decide) (by decide) (by decide)
