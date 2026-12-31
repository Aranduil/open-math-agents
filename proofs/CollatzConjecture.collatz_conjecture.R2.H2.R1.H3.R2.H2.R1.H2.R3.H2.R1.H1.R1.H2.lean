import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H1_R1

namespace OMA.P_Collatz_R1_H2

open Function CollatzConjecture

private def strip2 : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % 2 == 0 then
      let r := strip2 fuel (n / 2)
      (r.1 + 1, r.2)
    else (0, n)

private theorem strip2_eq : ∀ k fuel n u, k ≤ fuel → n = 2 ^ k * u → u % 2 = 1 →
    strip2 fuel n = (k, u)
  | 0, 0, n, u, _, hn, _ => by
    simp only [strip2, pow_zero, one_mul] at hn ⊢
    exact Prod.ext rfl hn
  | 0, fuel + 1, n, u, _, hn, hu => by
    simp only [pow_zero, one_mul] at hn
    have hodd : (n % 2 == 0) = false := beq_false_of_ne (by omega)
    simp only [strip2, hodd, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl hn
  | k + 1, 0, _, _, hk, _, _ => by omega
  | k + 1, fuel + 1, n, u, hk, hn, hu => by
    have hn2 : n = 2 * (2 ^ k * u) := by rw [hn, pow_succ]; ring
    have hev : n % 2 = 0 := by omega
    have hdiv : n / 2 = 2 ^ k * u := by omega
    simp only [strip2, hev, beq_self_eq_true, ↓reduceIte]
    rw [strip2_eq k fuel (n / 2) u (by omega) hdiv hu]

private theorem strip2_eq_of_lt (fuel n k u : ℕ) (hlt : n < 2 ^ fuel)
    (hn : n = 2 ^ k * u) (hu : u % 2 = 1) : strip2 fuel n = (k, u) := by
  have hu1 : 1 ≤ u := by omega
  have hpow : 2 ^ k < 2 ^ fuel := by
    calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * u := Nat.mul_le_mul_left _ hu1
      _ = n := hn.symm
      _ < 2 ^ fuel := hlt
  have hk : k < fuel := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  exact strip2_eq k fuel n u (le_of_lt hk) hn hu

private def cstep (n : ℕ) : ℕ :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

private theorem cstep_eq (n : ℕ) : cstep n = collatzStep n := by
  unfold cstep collatzStep
  by_cases h : n % 2 = 0
  · have hev : Even n := Nat.even_iff.mpr h
    simp [h, hev]
  · have hnev : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hbeq : (n % 2 == 0) = false := beq_false_of_ne h
    simp [hbeq, hnev]

private def step1 (k e : ℕ) : Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)
  | none => none
  | some (m, evens, cur) =>
    if 27 * m + 39 + 10 * k ≤ 44 * evens + 17 * e then none
    else some (m + 1, (if cur % 2 == 0 then evens + 1 else evens), cstep cur)

private def stepPow (k e : ℕ) : ℕ → Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)
  | 0, st => step1 k e st
  | d + 1, st =>
    match stepPow k e d st with
    | none => none
    | some st' => stepPow k e d (some st')

private def ValidState (k e v : ℕ) : Option (ℕ × ℕ × ℕ) → Prop
  | none =>
    ∃ m' : ℕ, 27 * m' + 39 + 10 * k ≤
      44 * ((Finset.range m').filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e
  | some (m, evens, cur) =>
    cur = collatzStep^[m] v ∧
      evens = ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card

private theorem step1_valid (k e v : ℕ) (st : Option (ℕ × ℕ × ℕ)) (hv : ValidState k e v st) :
    ValidState k e v (step1 k e st) := by
  cases st with
  | none => exact hv
  | some s =>
    rcases s with ⟨m, evens, cur⟩
    rcases hv with ⟨hcur, hevens⟩
    simp only [step1]
    split
    · rename_i hle
      exact ⟨m, by rw [← hevens]; exact hle⟩
    · refine ⟨?_, ?_⟩
      · rw [hcur, cstep_eq, Function.iterate_succ_apply']
      · rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hmod : cur % 2 = 0
        · have hmod' : collatzStep^[m] v % 2 = 0 := by rw [← hcur]; exact hmod
          simp only [hmod, beq_self_eq_true, ↓reduceIte, hmod']
          rw [Finset.card_insert_of_notMem (by simp), hevens]
        · have hmod' : collatzStep^[m] v % 2 ≠ 0 := by rw [← hcur]; exact hmod
          have hbeq : (cur % 2 == 0) = false := beq_false_of_ne hmod
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hmod', hevens]

private theorem stepPow_valid (k e v : ℕ) : ∀ d st, ValidState k e v st →
    ValidState k e v (stepPow k e d st)
  | 0, st, hv => step1_valid k e v st hv
  | d + 1, st, hv => by
    simp only [stepPow]
    have h1 := stepPow_valid k e v d st hv
    cases hst : stepPow k e d st with
    | none =>
      rw [hst] at h1
      exact h1
    | some st' =>
      rw [hst] at h1
      exact stepPow_valid k e v d (some st') h1

private def checkQ (hi q : ℕ) : Bool :=
  if q > hi || q % 3 == 2 then true
  else if q % 16 == 4 || q % 16 == 5 || q % 16 == 9 || q % 16 == 11 || q % 16 == 13 then true
  else
    let ku := strip2 25 (138 + 19683 * q)
    let k := ku.1
    let u := ku.2
    let lhs := 3 ^ k * u
    if !(decide (lhs < 2 ^ 40)) then false
    else
      let ev := strip2 40 (lhs - 1)
      let e := ev.1
      let v := ev.2
      if !(decide (17 * e < 39 + 10 * k)) then true
      else (stepPow k e 7 (some (0, 0, v))).isNone

private theorem checkQ_sound (hi q k u e v : ℕ) (hqhi : q ≤ hi) (hq300 : q ≤ 300)
    (hq3 : q % 3 ≠ 2) (hq16 : q % 16 ∉ ([4, 5, 9, 11, 13] : List ℕ))
    (hku : 138 + 19683 * q = 2 ^ k * u) (hu : u % 2 = 1)
    (hev : 3 ^ k * u = 2 ^ e * v + 1) (hv : v % 2 = 1)
    (hlt : 17 * e < 39 + 10 * k) (hchk : checkQ hi q = true) :
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e := by
  unfold checkQ at hchk
  have hnotgt : ¬ q > hi := by omega
  have h3b : (q % 3 == 2) = false := beq_false_of_ne hq3
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq16
  rcases hq16 with ⟨h4, h5, h9, h11, h13⟩
  have h16b : (q % 16 == 4 || q % 16 == 5 || q % 16 == 9 || q % 16 == 11 || q % 16 == 13) = false := by
    simp [beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h9,
      beq_false_of_ne h11, beq_false_of_ne h13]
  simp only [hnotgt, decide_false, h3b, Bool.or_false, h16b, Bool.false_eq_true, ↓reduceIte] at hchk
  have hku_lt : 138 + 19683 * q < 2 ^ 25 := by omega
  have hstrip1 : strip2 25 (138 + 19683 * q) = (k, u) :=
    strip2_eq_of_lt 25 (138 + 19683 * q) k u hku_lt hku hu
  rw [hstrip1] at hchk
  dsimp only at hchk
  by_cases hlhs : 3 ^ k * u < 2 ^ 40
  · simp only [hlhs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hstrip2 : strip2 40 (3 ^ k * u - 1) = (e, v) :=
      strip2_eq_of_lt 40 (3 ^ k * u - 1) e v (by omega) (by omega) hv
    rw [hstrip2] at hchk
    dsimp only at hchk
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hvalid := stepPow_valid k e v 7 (some (0, 0, v)) ⟨rfl, by simp⟩
    cases hres : stepPow k e 7 (some (0, 0, v)) with
    | none =>
      rw [hres] at hvalid
      exact hvalid
    | some _ =>
      rw [hres] at hchk
      simp at hchk
  · simp only [hlhs, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk

private def checkTree (hi lo : ℕ) : ℕ → Bool
  | 0 => checkQ hi lo
  | d + 1 => checkTree hi lo d && checkTree hi (lo + 2 ^ d) d

private theorem checkTree_sound (hi : ℕ) : ∀ d lo, checkTree hi lo d = true →
    ∀ q, lo ≤ q → q < lo + 2 ^ d → checkQ hi q = true
  | 0, lo, h, q, hlo, hhi => by
    have : q = lo := by omega
    subst this
    exact h
  | d + 1, lo, h, q, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkTree_sound hi d lo h.1 q hlo hlt
    · exact checkTree_sound hi d (lo + 2 ^ d) h.2 q (by omega) (by rw [pow_succ] at hhi; omega)

private theorem h_check : checkTree 300 151 8 = true := by decide

end OMA.P_Collatz_R1_H2

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro q k u e v hlo hhi _ hq3 hq16 hku hu hev hv hlt
  exact OMA.P_Collatz_R1_H2.checkQ_sound 300 q k u e v hhi (by omega) hq3 hq16 hku hu hev hv hlt
    (OMA.P_Collatz_R1_H2.checkTree_sound 300 8 151 OMA.P_Collatz_R1_H2.h_check q
      (by omega) (by omega))
