import OMAReductions.R_oeis_a236306_R1_H2_R1

/-
Direct proof of `oeis-a236306.R1.H2.R1.H1`:
for each of the 46 non-Fermat, non-safe primes `7 < q ≤ 300`, exhibits a prime `p < q`
such that both `p` and `p!` are primitive roots modulo `q`, verified via `factMod`,
`modPowAux`, and `decide +kernel`.
-/

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 2) fuel

private theorem noDivFrom_sound (n : ℕ) : ∀ (fuel d : ℕ),
    noDivFrom n d fuel = true → 2 ≤ d → d % 2 = 1 → n < (d + 2 * fuel) ^ 2 →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → m % 2 = 1 → ¬ m ∣ n
  | 0, d, _, _, _, hbd, m, hdm, hmsq, _ => by nlinarith
  | fuel + 1, d, h, hd2, hdodd, hbd, m, hdm, hmsq, hmodd => by
    unfold noDivFrom at h
    split_ifs at h with h1 h2
    · nlinarith
    · by_cases heq : m = d
      · subst heq
        intro hdvd
        have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp only [beq_iff_eq] at h2
        exact h2 hmod
      · exact noDivFrom_sound n fuel (d + 2) h (by omega) (by omega)
          (by
            have h' : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rw [h']
            exact hbd)
          m (by omega) hmsq hmodd

private theorem noDivFrom_complete (n : ℕ) (hn : n.Prime) : ∀ (fuel d : ℕ),
    2 ≤ d → noDivFrom n d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd2 => by
    unfold noDivFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      simp only [beq_iff_eq] at h2
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      rcases hn.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact noDivFrom_complete n hn fuel (d + 2) (by omega)

private def isPrime300 (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivFrom n 3 12

private theorem isPrime300_iff {n : ℕ} (hn : n ≤ 400) : isPrime300 n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrime300 at h
    split_ifs at h with hlt h2 hev
    · simp only [beq_iff_eq] at h2; subst h2; decide
    · have hne1 : n ≠ 1 := by omega
      have hodd : n % 2 = 1 := by simp only [beq_iff_eq] at hev; omega
      by_contra hnp
      have hmf := Nat.minFac_prime hne1
      have hdvd := Nat.minFac_dvd n
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_ne2 : n.minFac ≠ 2 := by intro heq; rw [heq] at hdvd; omega
      have hmf_ge3 : 3 ≤ n.minFac := by have := hmf.two_le; omega
      have hmf_odd : n.minFac % 2 = 1 := by
        rcases hmf.eq_two_or_odd with h2' | hodd'
        · exact False.elim (hmf_ne2 h2')
        · exact hodd'
      exact noDivFrom_sound n 12 3 h (by omega) (by omega) (by omega)
        n.minFac hmf_ge3 (by simpa [sq] using hsq) hmf_odd hdvd
  · intro hnP
    unfold isPrime300
    split_ifs with hlt h2 hev
    · have := hnP.two_le; omega
    · rfl
    · exfalso
      simp only [beq_iff_eq] at h2 hev
      rcases hnP.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hev) with h | h
      · omega
      · exact h2 h.symm
    · exact noDivFrom_complete n hnP 12 3 (by omega)

private def modPowAux (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % N
  | fuel + 1, b, e, acc =>
    if e == 0 then acc % N
    else
      let acc' := if e % 2 == 1 then (acc * b) % N else acc
      modPowAux N fuel ((b * b) % N) (e / 2) acc'

private theorem modPowAux_eq (N : ℕ) : ∀ (fuel b e acc : ℕ),
    e < 2 ^ fuel → modPowAux N fuel b e acc = (acc * b ^ e) % N
  | 0, b, e, acc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [modPowAux]
  | fuel + 1, b, e, acc, he => by
    unfold modPowAux
    split_ifs with he0 hodd
    · simp only [beq_iff_eq] at he0; subst he0; simp
    · simp only [beq_iff_eq] at hodd
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [modPowAux_eq N fuel _ _ _ hdiv]
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_one, pow_mul]
      have h1 : (acc * b % N) * (b * b % N) ^ (e / 2) ≡ (acc * b) * (b * b) ^ (e / 2) [MOD N] :=
        (Nat.mod_modEq (acc * b) N).mul ((Nat.mod_modEq (b * b) N).pow (e / 2))
      have h2 : (acc * b) * (b * b) ^ (e / 2) = acc * ((b ^ 2) ^ (e / 2) * b) := by ring
      rw [h2] at h1
      exact h1
    · simp only [beq_iff_eq] at hodd
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [modPowAux_eq N fuel _ _ _ hdiv]
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq, pow_mul]
      have h1 : acc * (b * b % N) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD N] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq (b * b) N).pow (e / 2))
      have h2 : acc * (b * b) ^ (e / 2) = acc * (b ^ 2) ^ (e / 2) := by ring
      rw [h2] at h1
      exact h1

private def factMod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | k + 1 => ((k + 1) * factMod q k) % q

private theorem factMod_eq (q : ℕ) : ∀ k : ℕ, factMod q k = k.factorial % q
  | 0 => rfl
  | k + 1 => by
    rw [factMod, factMod_eq q k, Nat.factorial_succ]
    exact Nat.ModEq.mul_left (k + 1) (Nat.mod_modEq k.factorial q)

private def checkDivs (q x : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    (if isPrime300 (d + 1) && (q - 1) % (d + 1) == 0 then
      modPowAux q 10 x ((q - 1) / (d + 1)) 1 != 1
     else true) &&
    checkDivs q x d

private theorem checkDivs_sound (q x : ℕ) (hq : q ≤ 300) (hq2 : 2 ≤ q) : ∀ (D d : ℕ),
    checkDivs q x D = true → d ≤ D → d.Prime → d ∣ q - 1 →
    ((x : ℕ) : ZMod q) ^ ((q - 1) / d) ≠ 1
  | 0, d, _, hd, hdP, _ => by have := hdP.two_le; omega
  | D + 1, d, h, hd, hdP, hdvd => by
    simp only [checkDivs, Bool.and_eq_true] at h
    by_cases hEq : d = D + 1
    · rw [hEq] at hdP hdvd ⊢
      have h1 := h.1
      have hP : isPrime300 (D + 1) = true := (isPrime300_iff (by
        have := Nat.le_of_dvd (by omega) hdvd; omega)).mpr hdP
      have hmod : (q - 1) % (D + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hP, hmod, beq_self_eq_true, and_self, if_true, bne_iff_ne, ne_eq] at h1
      have hlt : (q - 1) / (D + 1) < 2 ^ 10 := by
        have := Nat.div_le_self (q - 1) (D + 1)
        omega
      rw [modPowAux_eq q 10 x ((q - 1) / (D + 1)) 1 hlt, one_mul] at h1
      intro heq1
      have hcast : ((x ^ ((q - 1) / (D + 1)) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        simpa [Nat.cast_pow] using heq1
      have hme := (ZMod.natCast_eq_natCast_iff _ _ q).mp hcast
      have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
      exact h1 (by change x ^ ((q - 1) / (D + 1)) % q = 1 % q at hme; rwa [h1mod] at hme)
    · exact checkDivs_sound q x hq hq2 D d h.2 (by omega) hdP hdvd

private def witForQ : ℕ → ℕ
  | 13 => 2
  | 19 => 2
  | 29 => 2
  | 31 => 11
  | 37 => 2
  | 41 => 17
  | 43 => 5
  | 53 => 2
  | 61 => 2
  | 67 => 2
  | 71 => 13
  | 73 => 5
  | 79 => 3
  | 89 => 3
  | 97 => 5
  | 101 => 2
  | 103 => 11
  | 109 => 67
  | 113 => 3
  | 127 => 3
  | 131 => 2
  | 137 => 3
  | 139 => 2
  | 149 => 2
  | 151 => 13
  | 157 => 53
  | 163 => 2
  | 173 => 2
  | 181 => 2
  | 191 => 47
  | 193 => 5
  | 197 => 2
  | 199 => 3
  | 211 => 2
  | 223 => 3
  | 229 => 29
  | 233 => 3
  | 239 => 7
  | 241 => 137
  | 251 => 11
  | 269 => 2
  | 271 => 59
  | 277 => 31
  | 281 => 13
  | 283 => 17
  | 293 => 2
  | _ => 0

private def checkQ (q : ℕ) : Bool :=
  if 7 < q && isPrime300 q && !([17, 257].elem q) && !isPrime300 ((q - 1) / 2) then
    let p := witForQ q
    let fp := factMod q p
    isPrime300 p && decide (p < q) && decide (p % q ≠ 0) &&
    checkDivs q p q && decide (fp ≠ 0) && checkDivs q fp q
  else true

private def checkAllQ : ℕ → Bool
  | 0 => true
  | n + 1 => checkQ n && checkAllQ n

private theorem checkAllQ_sound : ∀ (N q : ℕ), checkAllQ N = true → q < N → checkQ q = true
  | 0, _, _, hlt => by omega
  | N + 1, q, h, hlt => by
    simp only [checkAllQ, Bool.and_eq_true] at h
    by_cases hEq : q = N
    · subst hEq; exact h.1
    · exact checkAllQ_sound N q h.2 (by omega)

private theorem okAll301 : checkAllQ 301 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a236306_R1_H2_R1.H1 := by
  intro q hle hqP hq7 hnf hns
  have hcq : checkQ q = true := checkAllQ_sound 301 q okAll301 (by omega)
  have hP : isPrime300 q = true := (isPrime300_iff (by omega)).mpr hqP
  have hne17 : q ≠ 17 := fun h => hnf 4 (by omega)
  have hne257 : q ≠ 257 := fun h => hnf 8 (by omega)
  have hnel : ([17, 257].elem q) = false := by
    cases hb : ([17, 257].elem q)
    · rfl
    · rw [List.elem_iff] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact False.elim (hne17 rfl)
      · exact False.elim (hne257 rfl)
  have hnsB : isPrime300 ((q - 1) / 2) = false := by
    cases hb : isPrime300 ((q - 1) / 2)
    · rfl
    · exact False.elim (hns ((isPrime300_iff (by omega)).mp hb))
  unfold checkQ at hcq
  simp only [hq7, decide_true, hP, hnel, Bool.not_false, hnsB, Bool.and_self, if_true,
    Bool.and_eq_true, decide_eq_true_eq] at hcq
  rcases hcq with ⟨⟨⟨⟨⟨hpP, hpq⟩, hpmod⟩, hdivp⟩, hfpne0⟩, hdivfp⟩
  set p := witForQ q
  refine ⟨p, (isPrime300_iff (by omega)).mp hpP, hpq, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
    exact hpmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro d hdP hdvd
    have hdle : d ≤ q := by have := Nat.le_of_dvd (by omega) hdvd; omega
    exact checkDivs_sound q p hle (by omega) q d hdivp hdle hdP hdvd
  · intro h0
    have hdvd : q ∣ p.factorial := (ZMod.natCast_eq_zero_iff p.factorial q).mp h0
    have hmod0 : p.factorial % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [factMod_eq q p] at hfpne0
    exact hfpne0 hmod0
  · intro d hdP hdvd
    have hdle : d ≤ q := by have := Nat.le_of_dvd (by omega) hdvd; omega
    have hcast : ((p.factorial : ℕ) : ZMod q) = ((factMod q p : ℕ) : ZMod q) := by
      rw [factMod_eq q p, ZMod.natCast_eq_natCast_iff]
      exact (Nat.mod_modEq p.factorial q).symm
    rw [hcast]
    exact checkDivs_sound q (factMod q p) hle (by omega) q d hdivfp hdle hdP hdvd
