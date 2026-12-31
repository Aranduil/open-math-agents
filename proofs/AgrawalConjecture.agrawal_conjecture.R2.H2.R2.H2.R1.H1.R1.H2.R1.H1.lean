import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 0 then half else (a * half) % m

private theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing a e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with h0 h2
    · subst h0
      simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ih ((a * a) % m) (e / 2) hlt, ← Nat.pow_mod, ← sq, ← pow_mul]
      have : 2 * (e / 2) = e := by omega
      rw [this]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [ih ((a * a) % m) (e / 2) hlt, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← sq, ← pow_mul, ← pow_succ']
      have : 2 * (e / 2) + 1 = e := by omega
      rw [this]

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

private def hasSmallDiv (p : ℕ) : Bool :=
  smallDivs.any (fun d => p % d == 0)

private theorem not_prime_of_hasSmallDiv (p : ℕ) (hp : 300 < p) (h : hasSmallDiv p = true) :
    ¬ p.Prime := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  rcases h with ⟨d, hd_mem, hd_mod⟩
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd_mod)
  have hd_gt : 1 < d ∧ d < p := by
    simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd d hd_dvd with h1 | h2 <;> omega

private def checkOne (p : ℕ) : Bool :=
  hasSmallDiv p || (powModFuel 10 2 (p - 1) (p * p) != 1)

private theorem checkMod1 :
    (List.range 37).all (fun k => checkOne (8 * (38 + k) + 1)) = true := by
  decide +kernel

private theorem checkMod7 :
    (List.range 38).all (fun k => checkOne (8 * (37 + k) + 7)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hpr hmod hw
  exfalso
  have hchk : checkOne p = true := by
    rcases hmod with h1 | h7
    · have hk : p / 8 - 38 ∈ List.range 37 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp checkMod1 (p / 8 - 38) hk
      rwa [show 8 * (38 + (p / 8 - 38)) + 1 = p by omega] at h
    · have hk : p / 8 - 37 ∈ List.range 38 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp checkMod7 (p / 8 - 37) hk
      rwa [show 8 * (37 + (p / 8 - 37)) + 7 = p by omega] at h
  unfold checkOne at hchk
  simp only [Bool.or_eq_true, bne_iff_ne] at hchk
  rcases hchk with hdiv | hpow
  · exact not_prime_of_hasSmallDiv p hlo hdiv hpr
  · have hlt : p - 1 < 2 ^ 10 := by omega
    rw [powModFuel_eq 10 2 (p - 1) (p * p) hlt] at hpow
    have hmod_eq : 2 ^ (p - 1) % (p * p) = 1 := by
      have hw' : 2 ^ (p - 1) % (p ^ 2) = 1 % (p ^ 2) := hw
      rw [sq] at hw'
      rw [hw', Nat.mod_eq_of_lt (by nlinarith)]
    exact hpow hmod_eq
