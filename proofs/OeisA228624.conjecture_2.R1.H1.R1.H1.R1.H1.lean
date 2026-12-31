import OMAReductions.R_OeisA228624_conjecture_2_R1_H1_R1_H1_R1

/-!
For `176 < n ≤ 326`, `n.log2 ≥ 7` (and `≥ 8` for `n ≥ 256`), so `2 * n.log2 ≥ 14` on
`[177, 255]` and `2 * n.log2 ≥ 16` on `[256, 326]`. Ten leading orders
`k ∈ {177, 192, 207, 220, 235, 249, 263, 279, 294, 310}` cover the entire interval `[177, 326]`.

For each `k`, let `S(x) = x^6 + x^25 + x^62 + x^123 + x^214 + x^341 + x^510` encode the cubes in
`[2, 632]` shifted by `2`. A Padé–Bézout certificate `(q, b, u, v)` over `GF(2)[x]` with
`deg q < k`, `deg b = k - 1`, `q * S ≡ b (mod x^{2k-1})`, and `u * q + v * b = 1` proves that the
`k × k` Hankel matrix `H_k` over `ZMod 2` is nonsingular: any kernel vector `w` yields polynomials
`V` (`deg V < k`) and `W` (`deg W < k - 1`) with `V * S ≡ W (mod x^{2k-1})`, so `q * W = V * b` by
degree bounds; coprimality implies `b ∣ W`, forcing `W = 0` and thus `V = 0`.

Polynomial identities over `ℕ[X]` are checked via Kronecker substitution at base `β = 1024`,
with digit bounds verified by binary-tree splitting (`checkDigits`, recursion depth `≤ 10`).
-/

namespace OMA.A228624H1

open Matrix Polynomial

private def β : ℕ := 1024

private def sTerms : List ℕ := [6, 25, 62, 123, 214, 341, 510]

private noncomputable def sPoly : Polynomial ℕ :=
  (sTerms.map (fun t => (X : Polynomial ℕ) ^ t)).sum

private def sVal : ℕ :=
  (sTerms.map (fun t => β ^ t)).sum

private lemma eval_sum_X_pow (L : List ℕ) (x : ℕ) :
    ((L.map (fun t => (X : Polynomial ℕ) ^ t)).sum).eval x = (L.map (fun t => x ^ t)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [eval_add, eval_pow, eval_X, ih]

private lemma coeff_sum_X_pow (L : List ℕ) (t : ℕ) :
    ((L.map (fun k => (X : Polynomial ℕ) ^ k)).sum).coeff t = L.count t := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, coeff_add, coeff_X_pow, ih, List.count_cons,
      beq_iff_eq]
    by_cases h : t = a
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

private lemma isCube_iff_mem (s : ℕ) (h2 : 2 ≤ s) (hhi : s ≤ 632) :
    (∃ m ≤ s, m ^ 3 = s) ↔ s ∈ [8, 27, 64, 125, 216, 343, 512] := by
  constructor
  · rintro ⟨m, -, rfl⟩
    have hm2 : 2 ≤ m := by
      by_contra h
      have hm1 : m ≤ 1 := by omega
      have hpow : m ^ 3 ≤ 1 := by simpa using Nat.pow_le_pow_left hm1 3
      linarith
    have hm8 : m ≤ 8 := by
      by_contra h
      have hm9 : 9 ≤ m := by omega
      have hpow : 729 ≤ m ^ 3 := by
        calc 729 = 9 ^ 3 := by norm_num
          _ ≤ m ^ 3 := Nat.pow_le_pow_left hm9 3
      linarith
    interval_cases m <;> decide
  · intro hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨2, by norm_num, by norm_num⟩, ⟨3, by norm_num, by norm_num⟩,
      ⟨4, by norm_num, by norm_num⟩, ⟨5, by norm_num, by norm_num⟩,
      ⟨6, by norm_num, by norm_num⟩, ⟨7, by norm_num, by norm_num⟩,
      ⟨8, by norm_num, by norm_num⟩]

private lemma sPoly_coeff (t : ℕ) :
    sPoly.coeff t = if t ∈ sTerms then 1 else 0 := by
  rw [sPoly, coeff_sum_X_pow]
  by_cases h : t ∈ sTerms
  · rw [if_pos h, List.count_eq_one_of_mem (by decide : sTerms.Nodup) h]
  · rw [if_neg h, List.count_eq_zero_of_not_mem h]

private lemma sPoly_coeff_le_one (t : ℕ) : sPoly.coeff t ≤ 1 := by
  rw [sPoly_coeff]
  split <;> omega

private lemma sPoly_eval : sPoly.eval β = sVal := eval_sum_X_pow sTerms β

private lemma cube_eq_sPoly_coeff (t : ℕ) (ht : t ≤ 630) :
    (if ∃ m ≤ t + 2, m ^ 3 = t + 2 then (1 : ZMod 2) else 0) =
      (sPoly.map (Nat.castRingHom (ZMod 2))).coeff t := by
  rw [coeff_map, sPoly_coeff]
  have h1 := isCube_iff_mem (t + 2) (by omega) (by omega)
  have h2 : t + 2 ∈ [8, 27, 64, 125, 216, 343, 512] ↔ t ∈ sTerms := by
    simp only [sTerms, List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [h1, h2]
  split <;> simp

private def checkDigits (b bound : ℕ) : ℕ → ℕ → Bool
  | 0, n => n < bound
  | h + 1, n =>
    n == 0 ||
    (let half := b ^ (2 ^ h)
     checkDigits b bound h (n % half) && checkDigits b bound h (n / half))

private lemma checkDigits_spec {b bound : ℕ} (hb : 1 < b) (hbnd : 0 < bound) (hle : bound ≤ b) :
    ∀ h n, checkDigits b bound h n = true →
      n < b ^ (2 ^ h) ∧ ∀ i, (n / b ^ i) % b < bound := by
  intro h
  induction h with
  | zero =>
    intro n hn
    simp only [checkDigits, decide_eq_true_eq] at hn
    refine ⟨lt_of_lt_of_le hn (by simpa using hle), fun i => ?_⟩
    cases i with
    | zero =>
      simp [Nat.mod_eq_of_lt (lt_of_lt_of_le hn hle), hn]
    | succ j =>
      have hlt : n < b ^ (j + 1) := by
        calc n < b := lt_of_lt_of_le hn hle
          _ = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp [Nat.div_eq_of_lt hlt, hbnd]
  | succ h ih =>
    intro n hn
    simp only [checkDigits, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hn
    rcases hn with rfl | ⟨hlo, hhi⟩
    · refine ⟨by positivity, fun i => by simpa using hbnd⟩
    · set half := b ^ (2 ^ h) with hhalf_def
      have hhalf_pos : 0 < half := by positivity
      obtain ⟨hlo_lt, hlo_d⟩ := ih (n % half) hlo
      obtain ⟨hhi_lt, hhi_d⟩ := ih (n / half) hhi
      have hpow : b ^ (2 ^ (h + 1)) = half * half := by
        rw [hhalf_def, pow_succ', two_mul, pow_add]
      have hn_eq : n = n % half + half * (n / half) := (Nat.mod_add_div n half).symm
      refine ⟨?_, fun i => ?_⟩
      · rw [hpow]
        calc n = n % half + half * (n / half) := hn_eq
          _ < half + half * (n / half) := by omega
          _ = half * (n / half + 1) := by ring
          _ ≤ half * half := Nat.mul_le_mul_left _ hhi_lt
      · by_cases hi : i < 2 ^ h
        · have hdiff : half = b ^ i * b ^ (2 ^ h - i) := by
            rw [hhalf_def, ← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
          have hpos_i : 0 < b ^ i := by positivity
          have hdiv_eq : n / b ^ i = (n % half) / b ^ i + b ^ (2 ^ h - i) * (n / half) := by
            calc n / b ^ i = (n % half + half * (n / half)) / b ^ i := by rw [← hn_eq]
              _ = (n % half + b ^ i * (b ^ (2 ^ h - i) * (n / half))) / b ^ i := by
                    rw [hdiff, mul_assoc]
              _ = (n % half) / b ^ i + b ^ (2 ^ h - i) * (n / half) :=
                    Nat.add_mul_div_left _ _ hpos_i
          have hdvd : b ∣ b ^ (2 ^ h - i) := dvd_pow_self b (by omega)
          obtain ⟨c, hc⟩ := hdvd
          rw [hdiv_eq, hc, mul_assoc, Nat.add_mul_mod_self_left]
          exact hlo_d i
        · push Not at hi
          have hpow_i : b ^ i = half * b ^ (i - 2 ^ h) := by
            rw [hhalf_def, ← pow_add, Nat.add_sub_of_le hi]
          rw [hpow_i, ← Nat.div_div_eq_div_mul]
          exact hhi_d (i - 2 ^ h)

private noncomputable def toPoly (n : ℕ) : Polynomial ℕ :=
  if h : n = 0 then 0
  else C (n % β) + X * toPoly (n / β)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private lemma toPoly_eval (n : ℕ) : (toPoly n).eval β = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold toPoly
    split_ifs with h
    · simp [h]
    · have hlt : n / β < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      simp [eval_add, eval_mul, eval_X, ih _ hlt, Nat.mod_add_div]

private lemma toPoly_coeff (n i : ℕ) : (toPoly n).coeff i = (n / β ^ i) % β := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    unfold toPoly
    split_ifs with h
    · simp [h]
    · have hlt : n / β < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      cases i with
      | zero => simp
      | succ j =>
        rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih _ hlt j]
        rw [pow_succ', ← Nat.div_div_eq_div_mul]

private lemma toPoly_coeff_zero_of_lt {n k : ℕ} (hn : n < β ^ k) {i : ℕ} (hi : k ≤ i) :
    (toPoly n).coeff i = 0 := by
  rw [toPoly_coeff]
  have hlt : n < β ^ i := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hi)
  simp [Nat.div_eq_of_lt hlt]

private lemma poly_eq_of_eval_eq {p q : Polynomial ℕ}
    (hp : ∀ i, p.coeff i < β) (hq : ∀ i, q.coeff i < β)
    (he : p.eval β = q.eval β) : p = q := by
  have hβ_pos : 0 < β := by decide
  have aux : ∀ m : ℕ, ∀ p q : Polynomial ℕ,
      p.eval β = m → (∀ i, p.coeff i < β) → (∀ i, q.coeff i < β) →
      p.eval β = q.eval β → p = q := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p q hm hp hq he
      have hpe : p.eval β = p.coeff 0 + β * p.divX.eval β := by
        conv_lhs => rw [← X_mul_divX_add p]
        simp [eval_add, eval_mul, eval_X, add_comm]
      have hqe : q.eval β = q.coeff 0 + β * q.divX.eval β := by
        conv_lhs => rw [← X_mul_divX_add q]
        simp [eval_add, eval_mul, eval_X, add_comm]
      have hc0 : p.coeff 0 = q.coeff 0 := by
        have h1 : (p.eval β) % β = p.coeff 0 := by
          rw [hpe, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp 0)]
        have h2 : (q.eval β) % β = q.coeff 0 := by
          rw [hqe, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hq 0)]
        rw [← h1, ← h2, he]
      have hdiv_eval : p.divX.eval β = q.divX.eval β := by
        have h1 : (p.eval β) / β = p.divX.eval β := by
          rw [hpe, Nat.add_mul_div_left _ _ hβ_pos, Nat.div_eq_of_lt (hp 0), zero_add]
        have h2 : (q.eval β) / β = q.divX.eval β := by
          rw [hqe, Nat.add_mul_div_left _ _ hβ_pos, Nat.div_eq_of_lt (hq 0), zero_add]
        rw [← h1, ← h2, he]
      by_cases hpd : p.divX.eval β = 0
      · have hqd : q.divX.eval β = 0 := by omega
        have hp_zero : p.divX = 0 := by
          ext i
          by_contra hne
          have hpos : 1 ≤ p.divX.coeff i := Nat.pos_of_ne_zero hne
          have : β ^ i ≤ p.divX.eval β := by
            rw [eval_eq_sum_range]
            have hi : i < p.divX.natDegree + 1 := by
              have := Polynomial.le_natDegree_of_ne_zero hne
              omega
            calc β ^ i = 1 * β ^ i := (one_mul _).symm
              _ ≤ p.divX.coeff i * β ^ i := Nat.mul_le_mul_right _ hpos
              _ ≤ ∑ j ∈ Finset.range (p.divX.natDegree + 1), p.divX.coeff j * β ^ j :=
                Finset.single_le_sum (f := fun j => p.divX.coeff j * β ^ j)
                  (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
          have : 0 < β ^ i := by positivity
          omega
        have hq_zero : q.divX = 0 := by
          ext i
          by_contra hne
          have hpos : 1 ≤ q.divX.coeff i := Nat.pos_of_ne_zero hne
          have : β ^ i ≤ q.divX.eval β := by
            rw [eval_eq_sum_range]
            have hi : i < q.divX.natDegree + 1 := by
              have := Polynomial.le_natDegree_of_ne_zero hne
              omega
            calc β ^ i = 1 * β ^ i := (one_mul _).symm
              _ ≤ q.divX.coeff i * β ^ i := Nat.mul_le_mul_right _ hpos
              _ ≤ ∑ j ∈ Finset.range (q.divX.natDegree + 1), q.divX.coeff j * β ^ j :=
                Finset.single_le_sum (f := fun j => q.divX.coeff j * β ^ j)
                  (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
          have : 0 < β ^ i := by positivity
          omega
        rw [← X_mul_divX_add p, ← X_mul_divX_add q, hp_zero, hq_zero, hc0]
      · have hlt : p.divX.eval β < m := by
          have hpos : 0 < p.divX.eval β := Nat.pos_of_ne_zero hpd
          have hβ2 : 1 < β := by decide
          nlinarith
        have hdx : p.divX = q.divX := ih (p.divX.eval β) hlt p.divX q.divX rfl
          (fun i => by rw [coeff_divX]; exact hp (i + 1))
          (fun i => by rw [coeff_divX]; exact hq (i + 1))
          hdiv_eval
        rw [← X_mul_divX_add p, ← X_mul_divX_add q, hdx, hc0]
  exact aux (p.eval β) p q rfl hp hq he

private lemma coeff_mul_le_of_bin {p q : Polynomial ℕ} {k : ℕ}
    (hp : ∀ i, p.coeff i ≤ 1) (hq : ∀ i, q.coeff i ≤ 1)
    (hpd : ∀ i, k ≤ i → p.coeff i = 0) (i : ℕ) : (p * q).coeff i ≤ k := by
  rw [coeff_mul]
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, p.coeff x.1 * q.coeff x.2
      ≤ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 < k), 1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hx
        · simpa using Nat.mul_le_mul (hp x.1) (hq x.2)
        · rw [hpd x.1 (by omega), zero_mul]
    _ = ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 < k)).card := by simp
    _ ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, Finset.mem_range]
          exact hx.2
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
          exact Prod.ext hxy (by omega)
    _ = k := Finset.card_range k

private lemma coeff_mul_zero_of_bound {R : Type*} [Semiring R] {p q : Polynomial R} {a b : ℕ}
    (hp : ∀ i, a ≤ i → p.coeff i = 0) (hq : ∀ j, b ≤ j → q.coeff j = 0)
    {m : ℕ} (hm : a + b - 1 ≤ m) (ha : 0 < a) (hb : 0 < b) : (p * q).coeff m = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : a ≤ x.1
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

private theorem cert_hankel (k qn bn un vn wn w2n hin : ℕ)
    (hq_d : checkDigits β 2 9 qn = true)
    (hb_d : checkDigits β 2 9 bn = true)
    (hu_d : checkDigits β 2 9 un = true)
    (hv_d : checkDigits β 2 9 vn = true)
    (hw_d : checkDigits β 512 10 wn = true)
    (hw2_d : checkDigits β 8 10 w2n = true)
    (hhi_d : checkDigits β 8 9 hin = true)
    (hk_pos : 2 ≤ k) (hk_le : k ≤ 316)
    (hq_lt : qn < β ^ k) (hb_lt : bn < β ^ k)
    (hu_lt : un < β ^ k) (hv_lt : vn < β ^ k)
    (hb_lead : bn / β ^ (k - 1) = 1)
    (hbez : un * qn + vn * bn = 1 + 2 * wn)
    (hpade : qn * sVal = bn + 2 * w2n + β ^ (2 * k - 1) * hin) :
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 := by
  have hβ1 : 1 < β := by decide
  have hq_bin : ∀ i, (toPoly qn).coeff i ≤ 1 := fun i => by
    have := (checkDigits_spec hβ1 (by decide) (by decide) 9 qn hq_d).2 i
    rw [toPoly_coeff]; omega
  have hb_bin : ∀ i, (toPoly bn).coeff i ≤ 1 := fun i => by
    have := (checkDigits_spec hβ1 (by decide) (by decide) 9 bn hb_d).2 i
    rw [toPoly_coeff]; omega
  have hu_bin : ∀ i, (toPoly un).coeff i ≤ 1 := fun i => by
    have := (checkDigits_spec hβ1 (by decide) (by decide) 9 un hu_d).2 i
    rw [toPoly_coeff]; omega
  have hv_bin : ∀ i, (toPoly vn).coeff i ≤ 1 := fun i => by
    have := (checkDigits_spec hβ1 (by decide) (by decide) 9 vn hv_d).2 i
    rw [toPoly_coeff]; omega
  have hw_lt : ∀ i, (toPoly wn).coeff i < 512 := fun i => by
    rw [toPoly_coeff]
    exact (checkDigits_spec hβ1 (by decide) (by decide) 10 wn hw_d).2 i
  have hw2_lt : ∀ i, (toPoly w2n).coeff i < 8 := fun i => by
    rw [toPoly_coeff]
    exact (checkDigits_spec hβ1 (by decide) (by decide) 10 w2n hw2_d).2 i
  have hhi_lt : ∀ i, (toPoly hin).coeff i < 8 := fun i => by
    rw [toPoly_coeff]
    exact (checkDigits_spec hβ1 (by decide) (by decide) 9 hin hhi_d).2 i
  have hbezP : toPoly un * toPoly qn + toPoly vn * toPoly bn = 1 + C 2 * toPoly wn := by
    apply poly_eq_of_eval_eq
    · intro i
      rw [coeff_add]
      have h1 := coeff_mul_le_of_bin hu_bin hq_bin (fun j hj => toPoly_coeff_zero_of_lt hu_lt hj) i
      have h2 := coeff_mul_le_of_bin hv_bin hb_bin (fun j hj => toPoly_coeff_zero_of_lt hv_lt hj) i
      change _ < 1024; omega
    · intro i
      rw [coeff_add, coeff_one, coeff_C_mul]
      have := hw_lt i
      split_ifs <;> (change _ < 1024; omega)
    · simp only [eval_add, eval_mul, eval_one, eval_C, toPoly_eval, hbez]
  have hpadeP : toPoly qn * sPoly = toPoly bn + C 2 * toPoly w2n + X ^ (2 * k - 1) * toPoly hin := by
    apply poly_eq_of_eval_eq
    · intro i
      have h1 := coeff_mul_le_of_bin hq_bin sPoly_coeff_le_one
        (fun j hj => toPoly_coeff_zero_of_lt hq_lt hj) i
      change _ < 1024; omega
    · intro i
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow_mul']
      have h1 := hb_bin i
      have h2 := hw2_lt i
      have h3 : (if 2 * k - 1 ≤ i then (toPoly hin).coeff (i - (2 * k - 1)) else 0) < 8 := by
        split_ifs
        · exact hhi_lt _
        · omega
      change _ < 1024; omega
    · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, toPoly_eval, sPoly_eval, hpade]
  let φ : ℕ →+* ZMod 2 := Nat.castRingHom (ZMod 2)
  let qZ := (toPoly qn).map φ
  let bZ := (toPoly bn).map φ
  let uZ := (toPoly un).map φ
  let vZ := (toPoly vn).map φ
  let hiZ := (toPoly hin).map φ
  let sZ := sPoly.map φ
  have h2Z : φ 2 = 0 := by decide
  have hbezZ : uZ * qZ + vZ * bZ = 1 := by
    have h := congrArg (Polynomial.map φ) hbezP
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, map_C, h2Z,
      map_zero, zero_mul, add_zero] at h
    exact h
  have hpadeZ : qZ * sZ - bZ = X ^ (2 * k - 1) * hiZ := by
    have h := congrArg (Polynomial.map φ) hpadeP
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, h2Z,
      map_zero, zero_mul, add_zero] at h
    linear_combination h
  have hqZ_deg : ∀ i, k ≤ i → qZ.coeff i = 0 := fun i hi => by
    rw [coeff_map, toPoly_coeff_zero_of_lt hq_lt hi, map_zero]
  have hbZ_deg : ∀ i, k ≤ i → bZ.coeff i = 0 := fun i hi => by
    rw [coeff_map, toPoly_coeff_zero_of_lt hb_lt hi, map_zero]
  have hbZ_lead : bZ.coeff (k - 1) = 1 := by
    rw [coeff_map, toPoly_coeff, hb_lead]
    decide
  have hbZ_ne : bZ ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff (k - 1)) h0
    rw [hbZ_lead, coeff_zero] at this
    exact one_ne_zero this
  have hbZ_natDeg : bZ.natDegree = k - 1 := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact hbZ_deg N (by omega)
    · exact le_natDegree_of_ne_zero (by rw [hbZ_lead]; exact one_ne_zero)
  let M : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j =>
    if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2 then 1 else 0
  have hM_eq : ∀ i j : Fin k, M i j = sZ.coeff (i.val + j.val) := fun i j =>
    cube_eq_sPoly_coeff (i.val + j.val) (by omega)
  change M.det ≠ 0
  by_contra hdet
  obtain ⟨w, hw_ne, hMw⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  let V : Polynomial (ZMod 2) := ∑ j : Fin k, C (w j) * X ^ (k - 1 - j.val)
  have hV_deg : ∀ i, k ≤ i → V.coeff i = 0 := fun i hi => by
    simp only [V, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : i ≠ k - 1 - j.val := by omega
    simp [this]
  have hV_coeff : ∀ j : Fin k, V.coeff (k - 1 - j.val) = w j := fun j => by
    simp only [V, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      have : k - 1 - j.val ≠ k - 1 - l.val := by
        intro heq
        exact hl (Fin.ext (by omega))
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hVS_zero : ∀ i : Fin k, (V * sZ).coeff (k - 1 + i.val) = 0 := fun i => by
    have hmul_eq : (V * sZ).coeff (k - 1 + i.val) = ∑ j : Fin k, w j * sZ.coeff (i.val + j.val) := by
      simp only [V, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : k - 1 - j.val ≤ k - 1 + i.val := by omega
      have hsub : k - 1 + i.val - (k - 1 - j.val) = i.val + j.val := by omega
      simp [hle, hsub]
    rw [hmul_eq]
    have hi := congrFun hMw i
    simp only [mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM_eq i j, mul_comm]
  let W : Polynomial (ZMod 2) := ∑ m ∈ Finset.range (k - 1), C ((V * sZ).coeff m) * X ^ m
  have hW_deg : ∀ i, k - 1 ≤ i → W.coeff i = 0 := fun i hi => by
    simp only [W, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun m hm => ?_
    have : i ≠ m := by have := Finset.mem_range.mp hm; omega
    simp [this]
  have hW_eq : ∀ m, m < k - 1 → W.coeff m = (V * sZ).coeff m := fun m hm => by
    simp only [W, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro l _ hl; simp [hl.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  have hVSW_dvd : X ^ (2 * k - 1) ∣ (V * sZ - W) := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub]
    by_cases hlt : d < k - 1
    · rw [hW_eq d hlt, sub_self]
    · rw [hW_deg d (by omega), sub_zero]
      have hd_eq : d = k - 1 + (d - (k - 1)) := by omega
      rw [hd_eq]
      exact hVS_zero ⟨d - (k - 1), by omega⟩
  have hqSb_dvd : X ^ (2 * k - 1) ∣ (qZ * sZ - bZ) := ⟨hiZ, hpadeZ⟩
  have hD_eq : qZ * W - V * bZ = 0 := by
    ext m
    rw [coeff_zero]
    by_cases hm : m < 2 * k - 1
    · have hD_id : qZ * W - V * bZ = V * (qZ * sZ - bZ) - qZ * (V * sZ - W) := by ring
      have hD_dvd : X ^ (2 * k - 1) ∣ (qZ * W - V * bZ) := by
        rw [hD_id]
        exact dvd_sub (dvd_mul_of_dvd_right hqSb_dvd V) (dvd_mul_of_dvd_right hVSW_dvd qZ)
      exact (X_pow_dvd_iff.mp hD_dvd) m hm
    · rw [coeff_sub]
      have h1 : (qZ * W).coeff m = 0 := by
        by_cases hk1 : k = 1
        · have hW0 : W = 0 := by simp [W, hk1]
          simp [hW0]
        · exact coeff_mul_zero_of_bound hqZ_deg hW_deg (by omega) (by omega) (by omega)
      have h2 : (V * bZ).coeff m = 0 :=
        coeff_mul_zero_of_bound hV_deg hbZ_deg (by omega) (by omega) (by omega)
      rw [h1, h2, sub_self]
  have hqW : qZ * W = V * bZ := sub_eq_zero.mp hD_eq
  have hb_dvd_W : bZ ∣ W := by
    refine ⟨uZ * V + vZ * W, ?_⟩
    calc W = W * (uZ * qZ + vZ * bZ) := by rw [hbezZ, mul_one]
      _ = uZ * (qZ * W) + vZ * W * bZ := by ring
      _ = uZ * (V * bZ) + vZ * W * bZ := by rw [hqW]
      _ = bZ * (uZ * V + vZ * W) := by ring
  have hW_zero : W = 0 := by
    by_contra hW_ne
    have hle : bZ.natDegree ≤ W.natDegree := natDegree_le_of_dvd hb_dvd_W hW_ne
    have hW_nd : W.natDegree ≤ k - 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact hW_deg N (by omega)
    rw [hbZ_natDeg] at hle
    omega
  have hV_zero : V = 0 := by
    have hVb : V * bZ = 0 := by rw [← hqW, hW_zero, mul_zero]
    exact (mul_eq_zero.mp hVb).resolve_right hbZ_ne
  apply hw_ne
  ext j
  rw [← hV_coeff j, hV_zero, coeff_zero]
  rfl

private theorem det_177 :
    Matrix.det (fun i j : Fin 177 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 177
    0x400004000000100000000000000100400004000040000001000010000100000000000000000400004000000100001000010000100000004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000000400000000000000401000010000100000004000040000400000000000000001000010000000400004000040000400000010000100001000000000000000000000000000000004000040000001000000000000001004000040000400000010000100001
    0x100400000010000100400004010000000001000010000100001000010000100400004000000100001000010000100000004000040000400000000000000000000000000000000000000000100001000000040000000000000040100001000010000000400004000040000000000000000100000004000000100001004010000100401000010000100401004010040100401000010000000400004000040000401000000000100401000000000000401000010000100000000000000000401000000000000001004000040000400000010000100001000000000000000
    0x401004010040000401000000000000000004000040000001000010040000001000000000100001000000040100401000010000000400000010000000000000000000000000000010040000000004000040100000000000000000000004010000000400004010040100400000000040000001004010000000001000000040000001000000040000000004000040000001004010000000000000000000000400004000000100001000010000100000004010000000401000010000000001000000000100001000010000100001000010000100000000000000100001
    0x1000000000100401000010040000000004010000000401004010000000401004010000000001000000000000001000000000000401000010040100001000010040000401000010000000400004010040000400004000040000000000010040000000004010000100000004000040100001004010000100401004010000000401004010040000400004010000000000004010040000000004010000000001004000000000401004000040100401000010000100400004000040100001000000040100400000000040100401000010040100401000010040000401
    0x10040100402008030080200c020080300c050100400c060140501405018070180601c0501408018060200701c0902007024080240902009028090240b0200b0280902009024080240901c0c01c0a020090200c0200a02c09024080240902c0b0280b02c0d030080380a0380b02c0b0340a02c0c0300e0380e0400d03c0b0381003c12040110401103c13040140481204c16050140501105c1605815050170641805c150581805c1505c16060160601706018048180581806415060140681905c180541c06c1c0681a06817078190781a07c1d0781e0701f064200801c0841d07019070180641d0641d0681e064190601806c1b0641b060190501a0541a06c1506c1606c17060160541705c180501305012064130541204014044150441304c15054120540f0541504c1803c15044140541205413058130601204811044170481404413044120500d05412048140441404413040100440f0440f0400f038100300e0380b0380a03c0a034090240b0240d0240a0240a0300703007024090200a018090140701c070200501805014060140501005014040180401404014050100500c040080400803008020080100401000010000100000
    0x10000100001000000040000400004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100000004000000000000004010000100001000000040000400004000000000000000010000100000004000040000400004000000100001000010000000000000000000000000000000040000400000010000000000000010040000400004000000100001000010000000000000000040000400000010000100001000010040000400004000040100001000010000000400004000040000000000000000100001000000040000400004000040000000000000000000000000000000100001000000040000000000000040100001000010000000400004000040000000000000000000000000000000000400004000000000000000000000100000000000000000001000010000000400000000000000400000000000100000004000040000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000004000040000000000000000000000000000000000000000000000000000000000000000000
    0x100001000000040000000000000040100001000010000000400004000040000000000000000100001000000040000400004000040000001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400004000000100000000000000100400004000040000001000010000100000000000000000400004000000100001000010000100000004000040000400000000000000000000000000000001000010000000400000000000000401000010000100400008000040100400000000000100400004000040000001000010000100000000000000000400004000000100001000010000100000004000040000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000000400000000000000401000010000100000004000040000400000000000000001000010000000401004010040000800000010000100402000010000100000004000040000400004000040000002000010000000401
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_192 :
    Matrix.det (fun i j : Fin 192 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 192
    0x4000040100400004010040000000004000000100401004010000100401000000040000001000010040100000000010000000401004010040000401004000000100000004010040000001000010040100400000000000000000000000000000000000000000000000000000000000000000010000100401000010040100000000010000000401004010040000401004000000100000004000040100400000000040000001004010040100001004010000000400000010040100000004000000100000004000040100400000000040000001004010040100001004010000000400000010040100000004000040100401
    0x4000000000401000010000000000004010040100400004000040100001004010000000000000010040000001000000000100401004000000100000004010040000001000010040100401000010040100001004010000000001000000040100401004000040100400000010000000400000000000100401004010000100401000000040100401004000040000000000000000000401000000000000400000000040000000004000040100400000000040100401000010040100401000000040000400004010000000000004000000000401004010000000400000010040100000004000040100401000000000000000
    0x10000100000000000000100400004010000100000000010000100001000000000100400000010000000000000010000000001004010000000401004010040100400004010040000400000010000100001004010040100000000000000100400004010040000401004000000100001000000040000001004010040100001000000000100400004010000100401000010040000400004000040000000004010040000400004010040000400000000000000001004000000000000004000000100400004010040000000004010040000001000010040000000000010040000401004000040000401000010000000401
    0x10000000401000000040100401004010040100001000000040000000000000040100000000000000100001004010040000400000000040000401000000040000001004000040100000004010000000000000010040100400004000040000401000010000000401000010000000400000000000000400000010000000001004000040000001004010040000400000000040100400004000000000000000000040000401000010000000401000000040000401004000040000400000010040000000004000000000000004010000000001004010000100400000010000100001004000040100400004010040000001
    0x40000401008010040200c02008030100301405018050180501806014070200702407020080240802408024080180801c0a024090280b02c0a028090380f0340e038100300f03c120401204010040110481105015050140501404c150581304c1305011050170581605c170541605c160581a05417064160601a0601806c1b060180681a0681d0841c0781e0781d07c1e0781f0701f074210701f0741b0781d0702007422080210841f07c210782009020094240902208823098250a02409025098270a0250a42c09c29094240a025094270a42609c280a82a0b42d0a42b0b4280b02e0b82d0b02e0c82c0c02e0b8310c02c0c02e0ac2d0a42b0b8300ac2e0a42b0ac2a0b02a0b82b0b0270a4280b02b0ac260a82b0a0280b429090290a42709024098250842a09c2509424088240902608422080200882308c200801f0701f07c1c0681b0701c0681e07c1d06c1c0681c0641b06c190641e0681c0701a0601b0601c06c1d074190641905c190581605416058140541505014058140400f0401304412044120481304811048120401103c11044110440f0380f03c0a03c0d0300d0300d0300c02c0c0200802c0c02c0a0280a028090280a028090240702008020080180601806018060140601004010030100200802004010040100400
    0x10000000400000010000100401000000000100000004010040100400004010040000001000000040100400000010000100401004000000000000000000000000000000000000000000000000000000000000000000100001004010000100401000000000100000004010040100400004010040000001000000040000401004000000000400000010040100401000010040100000004000000100401000000040000401004010040000401004000000000400000010040100401000010040100000004000000100401004010040000402004010040100401004010040100401000010040100401008000040200401004020040000000004000040100401004000000100401000010000000401000000040100001004010000100401008020040000001000000040100401004000040100400000010000000400004000000000000004000040100400004010000000000000000000000001004010000100401000010040000000000010040000000004010000000401004010000100401004000040100000004010040000001004010040100001000010000000000000010000000000004000000000000004000000100000000000040000001000010040100000000000000000000000000000000000000000000000000000000000000000
    0x1000010040100001004010000000001000000040100401004000040100400000010000000400004010040000000004000000100401004010000100401000000040000001004010000000400004010040100000000000000000000000000000000000000000000000000000000000000000004000040100400004010040000000004000000100401004010000100401000000040000001000010040100000000010000000401004010040000401004000000100000004010040000001000000040000001000010040100000000010000000401008010080100801008010040100000008010040100402004020040200801000000040000001000010040100000000010000000401004010040000401004000000100000004010040000001000010040100400000000000000000000000000000000000000000000000000000000000000000010000100401000010040100000000010000000401004010040000401004000000100000004000040100400000010040100402004020080200001004020000000801004020080100401
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_207 :
    Matrix.det (fun i j : Fin 207 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 207
    0x4010000100000004010040000400004000000000001004010000100001000000000000401000010040100400000010000000400004010040000400004000000000001004010000100001000010040000001000000000000401000000000000400000000000000000000000000000000000010040000400000010040100001000010000000000004010040000400004000000000001004000040100401000000040000001000010040100001000010000000000004010040000400004000000000001004000040100401000000040000001000010040100001000010000000000004010040000400004000040100000004000000000001004000000000001
    0x100400004000000000001000010040000400004010000000400004010000000001000000040000000000010040100000000000000100000004000040100401004010000000001000010040000000004000040000400004010000100401000000000000401004000040000400000000000100001000010040000000004010000000400000000040100001004000040100400000000040100001000010000100400004000040100000000000040000000004000040100000000010040000401000000040100400004010040100000000000000100000000010000000401004010040000000004000040100000004000000000001004000000000001000000000000000
    0x4000000000000004000040100400004010040000400000010000100400004000040000000004010040000401000010000000400000010000100000004000000100401000000040100401000000000000000000010040100401004000040000000004000000000400004010000000000000000000100001000000040000400004010040100400004000000000400004000040100001004010000000000000000000000400004010000000401000010040000401000010000000401000000040000001004000000000401000000000000001004010040000401004000000100001004010000100400000010000000000000000000000000004000000000001
    0x100000000000000000001000000000000401000010040100001000010040100001000000000100000000000000100000000010000000401000000040000400000010000100401004000000000400004010040000000004000040000401004010000000401000000000000401000010000100000000010040100400000000040100401000010000000400004010000100400000000000000000004000000000000000010040100400004010000100400000000000100000000010040000401004000040100001004000040000000004010040000000000010040100400004010040100401004010000000001000000000100001004010000000001
    0x100400004000000100402008020080200c0300c05010040140401405014060140601c0502006020070200801c0702408020090200a02c0902408024090280a0280d0300a0340c02c0e0380c0280e0380f0480f0380f0400f0441003c130441204411044110400f0400f050120441204c1305012040100481304811054130541405c120641505c1404c1805c19064190601a05815058170641d0681d060190681b0641a0701a078190701b07c1d0781c0641b08022078220702008c1f07c1f074230881f0841e0942408421080220982209c27098250981f09c2809c29098270a42b0a42909c280a0270a02709c280a82a0a82a0b42c09c2b094290b82c0bc2d0a82a0a8290a0260a02a0a4280ac2a0b0270882208827098260902808c270a0270a424090230801f08825090260902209020084230801e07c1f08c2207c1f0801d074210781d0681f078220781d0701c06c1a074190781d07c1a064180701e06c1a06017060180701a0641b0681d05c180641705c160541806014064170501805c1605815050140441405014048140401104411044110481004c110480f0480f0441003c0f0440f0380f0380e03c0f02c0902c0c02c0c0300c0300b0280c0240b028090240801c0701c070240701c0601c0701c0401404014050100300c0300c030080200801008020040100001008010000000001004000000000000
    0x40100400004000040000000000010040100001000010000000000004010000100401004000000100000004000040100400004000040000000000010040100001000010000100400000010000000000004010000000000004000000000000000000000000000000000000100400004000000100401000010000100000000000040100400004000040000000000010040000401004010000000400000010000100401000010000100000000000040100400004000040000401000010040000401004010040000400000010000100401000010000100000000000040100401004010040000402004000080000401004010040100401000010000100401004010040100001004010040100400004000040100001004000040100001000000000100401000010000100401004000040000401008020040000401000000000000401004000040100400000000000100401000010000100001004000000100000004010040100000000000000000001004010040000400000000000100401000010040100000004010000000400004010000000001004000000000401004000040000001000010000000401000010000100400000010000000400004000000000000004000000000001000000000000001000010040000001000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000
    0x1004000040000001004010000100001000000000000401004000040000400000000000100400004010040100000004000000100001004010000100001000000000000401004000040000400004010000000400000000000100400000000000100000000000000000000000000000000000004010000100000004010040000400004000000000001004010000100001000000000000401000010040100400000010000000400004010040000400004000000000001004010000100001000000000000401000010040100400000010000000400008020040100400008010040000401008010000100002004020040100002000000000000802000010040100800000010000000400004010040000400004000000000001004010000100001000010040000001000000000000401000000000000400000000000000000000000000000000000010040000400000010040100001000010000000000004010040000400004000000000001004000040100401000010080000401
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_220 :
    Matrix.det (fun i j : Fin 220 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 220
    0x40100000004000000100001000010000000400004010000000000000010000000001004000000000000000000040100000004000000100001000010000000400004010000000000000010000100401004010000000400004000000100001004010040100001000010040000400000000000000000000010000000400004000040000001000010040000000000000040000000004010000000000000000000100400000010000000400004000040000001000010040000000000000040000000004010000000000000000000100400000010000000400004000040000001000010040000000000000040000401004010040000001000010000000400004010040100400004000040100001000000000000401
    0x40000001000010040000400004000040000401004000000100001004000040100000004000040000401000000000000000004000000000000000000040100400000000000100001000000000100401004000000000401000010040000000004010040000400004000000100001000000040000000000010000000001000000040100001004000000100401000000000100401000010000100400004000040100000004000040100000000010040100401000010000100401000010000100400004010040000400000000000100001000010040000401004010040100001004010000100400004000000000401000010000100000004010040100400004000040100001000000000000401000000000000000
    0x100000000010040000000000010000000001000000040100400004010040000000004000000100000004000040000001000000000100400004000040000001000000040000401004010000100001004010040100000000010040100400000000040100401004010040000000004000040100401004010000000400000000040000401004000000100401004010040100400004000040100001004000040000401000010040100400004010000100400000000000100000004010000000400000010000100001000010040100400000000000100401000010040000001000010000100400004010040100400004000040000001000000040000400000010000100400004000000100401004010040100401
    0x100400004010040000400004010000100001000000000000400000000040100000004010040100400000000000100001000010000000000004000040000001000010040100001000000040100401004000000000400004000040100400004010040100400000000040000000004000040100000004010000100401000000040000400004010040100000004000000000001004010040100000000010000100400004000000000400004010040100001004010040000000000010000100000000010040100000004000040100000000000000100001000010000100001004000000000401000010000100001004010040000400000000040100000000000040000401000000040100000000010000000001
    0x4010000100802008020080300c0300c030100500c0501006010050180501805018060200601808018090200701c0801c0701c070200702408020080180802c08028090280a0240c0280d02c0c0380b0400a03c0e034100380f040110381103811050110501404c15044140501504c110501405415054160481504c160641505816054170601606c1b05c190581705c190681c0741c0681b0741d0741d07c1c0781d07c1f07c210781d0801e08022090260802008022088210942208c24084210882a09425098230902409c21098270942609c2609c250a0280a8290a02c0b0270a4290ac290bc2b0ac2c0b42d0a82f0b82d0b42a0cc2e0d42e0c8320a4320ac340cc2e0d4340cc320d0310cc2f0c4340c4330c0310d8310c8320b8350c02c0cc300bc330bc310b42f0c02d0b02f0b42e0c02f0cc2b0b42c0bc2d0c02f0b82a0ac2f0bc2f0b42f0a82b0b82a0c02f0b02c0a02b0a0290a8300a8260b0240ac290a82b08428090280902908c280a0210a4220902308026090220841f078220781f0901e080200802108022078200741f0741d0781e07c1e0681c070190741b0641e0541c068170641806c170601705c150581605c1805415058140541504c130541304c1703c120441204c10048100400f044110441003c100381003c1203c0d03c0c0400e03c0f0300f0280c0340b02c0b0200a02008034090240a01c0a01c070240501806014070180601c04014050140500c0300c020080200802004010040100400
    0x401000000040000001000010000100000004000040100000000000000100000000010040000000000000000000401000000040000001000010000100000004000040100000000000000100001004010040100000004000040000001000010040100401000010000100400004000000000001004000000100000004000040000400000010000100400000000000000400000000040100000000000000000001004000000100000004000040000400000010000100400000000000000400004010040100400000010000100001004000040100401004000040000401000010000100400000000000000400004020040100401000010040100401004000040100402004000040100401004010000100401004010000000400000020000100001000010040000401004000000000001000000000100000004000040100401004010000100401004010000000001004010040000801004010000000000000010040100001004000040100401000010000100401004010000000000004010000000401004000040000000000010040000000000000040000000004010000000000004000000000000000010000000401004000000000001000000040000000004000040000000004010000000000000000000100000000010000000400004000000000000000000000000000000000040000001000010040000000000000000000400000000000000000000000000000000000000000000000000000000000000
    0x100400000010000000400004000040000001000010040000000000000040000000004010000000000000000000100400000010000000400004000040000001000010040000000000000040000401004010040000001000010000000400004010040100400004000040100001000000000000000000000040000001000010000100000004000040100000000000000100000000010040000000000000000000401000000040000001000010000100000004000040100000000000000100000000010040000000000000000000401000000040000402000010040100001004010040200000004000040200001004010040200000004010080000001000010040100802000010040100401004010000100001008000040100000000000000100001004010040100000004000040000001000010040100401000010000100400004000000000000000000000100000004000040000400000010000100400000000000000400000000040100000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_235 :
    Matrix.det (fun i j : Fin 235 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 235
    0x1000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000100000000000000000000000000000000000004000000000000000000000000401000000000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000400000000000000000000000000000000000010000000000000000000000001004000000000000000000000000400000000000000000000010000000000000000040000001
    0x1004000000000400000000000100000000000040100000000000000000000000010040000000000000000000001000000000000000000000000000000000000000100400000010000000000004000040000000000000000000401000000000000000004000000000000000000000000000000010000000000000010000000400000000000000400000000040000000000000040100000000000000000000004000000000001000000000000400000000000100401000000000000000000000040100000000000000000001004000000000000000000000100400000000000000401000000000000000000010000100000000000000000001000000000000000000010000000000000000000000000000010000000000000000040000001000000000000000
    0x4000040000401000000000000000000010000100000004000040000001004010000100400004000040100401000000000100401004010040000400000010040000401004000000100000004000040100001004010000100001000000000100400000010040100000004000000100000000010040000400000000040100401000000000000001004010000000401004010000000001004000040100400004010040100001004000040000400004010000100401004000040000401004000040100001004010040100400000010000000001004010040000000004010040100000004010000000400004000040000400000000040100401004000000000001004010040000000000010040100001004010040000000004000000100400000000040000001
    0x4010000000401000000000100001000010000000400000000040000001004010000000401000010000000001000010000100400000000040000000004000040100401000010040100400000000040100400004010000100401004000040000401000000040000001004010040100000000000040100000004010000000000000010000100000000000040000000004000000000400000010000000400004010000000001004010040100000000010000000401004000000100400000010040100401000010000000401004010000100401000000040100000004010000100000000000040100400000000040100000000010040100000004010040100001004010040100001004000000000400004000000000001004010040100401
    0x4010040000402004000000100801004010080200801004010080200002008030080200c0200c02008020080300c0200c03014030080200c0300802004040100401004010030140400c0301005010060140501806010040100601c0501405024070100701807014040200701c07018060180602006014060200601c060200702409014060180801c0601c0a0240701c0801c050200801c080240b020070200a020090200802c080200702c0b024080240a03009024090240a0380a024090280b0240d0240b0340b028090340d0280a0300e0340c0340b0280c02c0c02c0e0340c0340d0300c03c0d0280e0380e03c0c0300f0400e0340e0400f0340d0301404c0e0440d0340d0441103012048100440d03c1003c0f0401104012048120401204c100400d0400e0400f0400f044120480d0280f0400c038110441003c100340e03c0e040110340f03c0d03c0e03c0d0400e0300c03c0b0341103c0f0400c0380b0340c0300f0380e0300c030090280d0380e0300f02c0b0280c030080340d0300c028090240d030080300c0300b0200a0280c0280b02c0c0280b024060280b0340c01c070240c0280802c0b0300b020090200a0240a0240a0240a024080200b02009020090200801c060200b02809018060200701806020070240801c06014070180801c05020070100401007018080140401006010040180501805014030080300c040140501404010020080200c0401004010030080200c030080400c0200c0200401004020080200802008010040100401008020040100401000000040000000
    0x10000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000040000000000000000000000004010000000000000000000000001000000000000000000000040000000000000000100000004000000000000000000000000000000000000000000000000000000000000000040000000000000000000000004000000000000000000000000000000000000100000000000000000000000010040000000000000000000000004000000000000000000000000000000000000100400000000000000000000010040000000000000000000000000000000000000000000000100000000000000000400000010000000000000000000000000000000000000000000000000000001000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000040100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000400000000000000000000000000000000000000000000000000000000000000
    0x4000000000000000000000000400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000400000000000000000000000000000000000010000000000000000000000001004000000000000000000000000400000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000010000000001000000000000001000000000000000000000040000000000000000000000004010000000000000010000000001000000000000001000000040000000000000000100000004000040000000000000000000000004010000000000000000000000001000000000000000000000000000000000000000100000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_249 :
    Matrix.det (fun i j : Fin 249 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 249
    0x100401004010000000000000010040100401000000000000400000000000000001004010040100000000000000100401004010000000000000010040100401000000000000400000000000000400000000000100000000000040000000000010000000001000010040100401004010040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401004010040000000000000040100401004000000000001000000000000000004010040100400000000000000401004010040000000000000040100401004000000000001000000000000001000000000000400000000000100000000000040000000004000040100401004010040100401004010040100000000000000100401004010000000000004000000000000000010040100401
    0x100000000010000100401004000040100000004000000100000004010040100001004010000000401004010000100000000000040000000000010000000401000010040100000004010000000401004010000100401004000000000001000000000000000004010040100001004010040100000000000000100401004000040000000004000040100400004000000100001000000000100400000000000100001004010040000401004010000100400000010000000400000010040100400004010040100400000000040000400000010000100000004000040000401000010000000001004000000000001004010040000401004010000000000004000000000000000010040100400004010040100000004010040000001004010000000000004000000000000000010040100401000000000000000
    0x400004000000000400004000000000001000000000100001004010040100401000000040100400004010040000400000000000100401004010040000000004000040000401000010000100400004000000000401000010040100001004000040000000004010000000401000010040000000004000040000400004010000000000000010040000000004010000000400000010000000401004000040000400000010000100000004010000100401000010000000401000010040100401004000040100000004010000000001000000000100401000000040100001004000040100400004000040100001004010000100000004000000100400004010000100401000000040000400004010040000401004000000100400000000040100000000000040000400000010040000400004000000000401
    0x401000000040000401004000000100001000000040100401004000040100001004000040000401004010000000400004010000000400000010000000401000000000100400004010000100400004010000000000004010040100400004010040000400000000040100000004010040100400000010040100001004010000100401000000040100401000000000000001004010000100001004000040100400004010040100000004000000000400004010000100400000010040100001000000040000000000010040100001004010000100000004000000100001004010040100001000010040000001000000040000000000010000100001000000000100401000000040000000000010000000400000010000000001000000040100001000000000000000004000000000000000000040000401
    0x40100401008010080200c0200c030100400c0401004010060140501c0701c0802008024090240a0300a0340b02c0b02c0b0300a0300c0340d0380e0340e0340c0340f0440e0401203c1004810040120400f0441004c160501605811054120441104c13060160601705c160581505c18068170581706819060190601b06818068190601c07c1d06c1f0741a0741a0701d0741d06c19078200741c07c1d0741c07c1d07c1f0781e0802108022078220881e084210801f0882408426094260a42608c270ac270a8290a42b09c2509c2708c29098290b02c0a8290b02c0b02c09c2c0a02d0c0310c02e0b4320c02d0c02e0ac2c0b4310c8310d0330b0310b82b0c0330c4320d0330cc350c4330d0350d4370c8300cc330d0350dc360e03e0e0350d83b0d8380dc380e43e0e03b0d8370d8350ec390d0390e0380f03c0e4360d0330c4360e0350d4350dc340e4370c4310c4350cc310d0330cc2e0cc340c4310c82d0b82f0bc2f0b0330bc2d0b82c0b42b0b02b0ac2f0b82b09c2a0b02c0b42609c260a82a0a4270ac2c0ac2a0a02a09c2309021090210982509425090240882209c240902308821080200842209023084200701e0741e07c1f0801f0882207c200841c074200741b0741f07c1f07c1d0741c0701b06c1b0681a06c1c070180641805c1a0681805819058190641505c1705816060160581705015054120441204012044100441004c130441203c140480f0400f0400f0340c0380f0380b0340c0340f0300d02c0b02c0a02c0a02c0c0240b0240a02408020080240902009024070200701c060180601806018050100400c0200c030080300c02004010080200c0300c0200801004010040100400
    0x1004010040100000000000000100401004010000000000004000000000000000010040100401000000000000001004010040100000000000000100401004010000000000004000000000000004000000000001000000000000400000000000100000000010000100401004010040100401004010040100400000000000000401004010040000000000010000000000000000040100401004000000000000004010040100400000000000000401004010040000000000010000000000000010040100401004000000000001004010040100400000000040000401004010040100401004010000000000000010040100401004000000000001004010040100400000000040100401004010040000401004020080100401000000000000402004010040100001004010080100400000000000200401004010000000000000010040100401000000000000000004000000000400000000040100000000000080000000000010000000000004010040100401000000000100000000000000000401004010040000000000000000100401004010000000000000010040100400000000000000401004010040000000000000040100000000000000000001004000000000000004010040100401000000000000401004010000000000000000040100401000000000000000000000000000001000010040100400000000000100000000000040000000000000040100401004000000000001000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000
    0x40100401004000000000000004010040100400000000000100000000000000000401004010040000000000000040100401004000000000000004010040100400000000000100000000000000100000000000040000000000010000000000004000000000400004010040100401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100401004010000000000000010040100401000000000000400000000000000001004010040100000000000000100401004010000100401004020040100401000010040100801000000000000800000000000100001004010080100000000010000100402004020040100401004020080200802004010040000400000000040100801004000000100001000000040000000004020040100401000010040100401004010040100000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_263 :
    Matrix.det (fun i j : Fin 263 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 263
    0x40000000004010040000000000000000100401004010000100000000000000100400004000040100000000000000000001004010040100000000000000100401004010000100000000000000000400004010000000000000000000000400000000000100400000000000100000004000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010040100000000000000000401004010040000400000000000000401000010000100400000000000000000004010040100400000000000000401004010040000400000000000000001000010040000000000000000000001000000000000401000000000000400000010000000401000000040100400000000000000001004010040100001000000000000001004000040000401000000000000400000010000000001
    0x10040000400000000040100401004010040100401004000000100400004010000000001004000000000001004010040000001000000000100000000010000000000000010000000001004000040000001000010040100000004010000100400000000000000401000010000000400000010040100401000000000000001004010040000401000000040100401004000000000000000010000100001000000000100401000010040100001004010000100401004010000000401000010040000000004010040000000000000000100000004010000100000000000040100000000000000000001004010000000000004000040100400000010040000401000000000000001004000040000001000000040100001000010000100401004010040000001004000000000401004000040000401000000000000400000010000000001000000000000000
    0x40100401004000000100001004000040100000000000040100001004010040000400000000000000400004000000000000004010000000001004000000000400004000040000401000010000000000000000040000400000010040000400000010000000000000010000000400004000000000000004000000100001004000000000000000010040000001000010040100001000010040000000004000000100401004000000000001004010040000000004010000100001000000000000000000010040000000000000040100000000000000100001000010040000401004010040100400000000040100400004010040100000000000000100401004010000100000000010040000001000000000100401004000000100401004010040100401004010000000401000000040000401004000040100001004000000000401000010000000001
    0x100001004010000000000004000040000001000010000000001000010000100000004000000100400000010000100001000010000000400004000000000400000000040000401004010040000000000000000100400000010040000001004010000000001004010040100001004000000100000000000000000401004000040000000000010000100000000000040000001004010000100000000010000100000000010000000400004000000000401004000000100000004000040100400000000040100400004010040000401000000000000400004010040100001004010000000401000010000100400004010040000000004000040100401000010040000000004010040000000000010000000400004000000000000004000040100001000010040000000000000040000400000000040000401000010040000401004000000100001
    0x100401008020080200c0200c0300c04010050140601c0601805014050200701c080200801c0702009018080200702c0b0280b0240702c0a0280a0240a0280c0340c02c0c0280c02c0c0340d02c0e0300e0380e0340e0300e0400f038110400e0380e02c0d03c1004811040100481103c1104811048120481204c130480f0441304812048110481004411058110481704812048110481404c1104417054130541304c1704c140681805018058160581906c1c06419068190681b0681e0741b06c1c0681e06c1f0741f0701f064210701c084220742007c2007c1d07420090240982108c1e0782408c240a0250902309828098230942108c290a4280902409026094230a42909c2a09c26094280a0260a42c0a0270a02a0ac2a0ac2c0a82a0ac2d0c42b0ac2a0b8290a42d0a42e0d0330c0310b02e0ac310a8310c4310c8330c4350c8300b4300d42f0cc2e0d0320d0350cc2e0b42e0c0300c42c0b42c0a82b0bc2c0c82d0a8260a82a0bc280ac2a0a4290a42709c290a02a09c260902609c2909c290a4230a827084290a020090230b42808c220902109424080210881f098260802508c1e07c1f0801f084250802008c210782007c210801d0782007c1e0942208420084200781c07c1b080200882107c1e07c1c07c1c0781e0741d0782007c1f0741c0702007c1a06c1d0781c0741d06c1e06c1d0701b0641906019058190681906418058150641705c14054150501506017068150501404012048120481504c15040110480f048100400f038110440f0400f03c100380d0380f0300d0380b0380e0300c0300d0300c0300a0300b0300c0280b0300a02c0c02409020090200901c0801c0701c070180601004018050100301002014040080200c0100802008010000100401000010000000000
    0x401000000000000400000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000040100400000000000000001004010040100001000000000000001004000040000401000000000000000000010040100401000000000000001004010040100001000000000000000004000040100000000000000000000004000000000001004000000000001000000040000001004000000100401000000000000000004010040100400004000000000000004010000100001004000000000001000000040100401004000000000000004010040100400004000000000000004010000100401004000000000000000010040100401004010000000000004010040100400004010000000000000010000100401004010000000000000010040100401004010040000000004000040100001004010000000401004000000000000000020080100401000010040100400000010080000400004010000100000004000000100401004010000100000000000040100400000010000000000000000000000401000000000000000000000040100000004000040000000000000000000000000010040000000000000000000000004010040000000000000040100401004000040100000000010040100000004000000000400000000040000000000000040100000000000000100401000000000100000004010040000400000000000000401004010000000400000000000100400000000040100000000000000000001000000000100000000000000000400000010000000400000000000000400000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000
    0x1000000000100401000000000000000004010040100400004000000000000004010000100001004000000000000000000040100401004000000000000004010040100400004000000000000000010000100400000000000000000000010000000000004010000000000004000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000401004000000000000000010040100401000010000000000000010040000400004010000000000000000000100401008010000000401004010040100401000020040100401000010040000401000010040000400004010040000000000010040100401004020000000400000020080100402004020000000000000000080100802004000040000000000000080100001
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_279 :
    Matrix.det (fun i j : Fin 279 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 279
    0x400000010040000001004010040000400000010040000400004000000100001000010040100401004000040100401004000000000400004000000100000000010000000400000010040000000000010000000401000010000000400004000040100401004010000100400004010040100001004000040100401000000000100000000010040100400000000000000000000000000000000000000000000001000000040100000004010040100001000000040100001000010000000400004000040100401004010000100401004010000000001000010000000400000000040000001000000040100000000000040000001004000040000001000010000100401004010040000401000010040100400000010000000001004010040100000004000040000001004000040000001000010000100401004010040000401000010040100400004010000100401004000000000400000000040100401
    0x100001004000000100001004010000100401004010040100000004010040100000004010040100001004000040100400000010040000400004000040000000004000040100400000010000100000004010040100000000000040100401000000000000000000000040000401004010040100400000000040000001000000040100000004010040000001004010040100401004010000100001004000000100400000010040100401004010000000001000010000000401004010000100401004000000100000004000040100400004010000000401004010040100001000000000100400004000000000000004010040000000000000040100401000010040100000000000000100001004010040100401000010000000401000010040100401000010000100000004010040000000004010040100401000000000000000004010000100401004000000000400000000040100401000000000000000
    0x401000000040000400000000040000401004010000000401000000040000401000000040000000000000040100400004010040000401000000040000400000010000100400004000040000400004000000100000000010040000000000010000000401000010000000000004010000000001000010000000401000000040000400000000040100401000010000100000004010000100000000010000000000004010040000000004000040000400000010000000000004000000000000000010000000000004000040000001000010040000001000010000000000004010000000401004010000000400004010000000001004010000000400000010000000400000000040100001000010040100400004000000000400004010040000001004000000000001000010000000000000000040100400000000000000401000000040000000004000040000000000010000100001004010000000401
    0x1004010040100400004000040100401004010040100401000000040100000004000000100000004010040000400004000000000400000000000100001000010000100401004010040100400000010040100001000000040100400004010040100400000000000000400004010000100401004010000100001000010040000001000010000100401004000040100401004010040100001000000000100000000000000100400000000000000000004010040000000004000000100000000010040000401000010000100401000010000000000004010040100000004000040000401000000000000400004000040000400000010000000001000010040100400000010000000000004010000000000000010040100001004000000100001000010000000401000000000000400004000040100401000010040000401004000040100000000010000000000004000000100400004010000000401
    0x100401008030080200c03010050100501c0601c0802009024080240b0240b02c0a02c0d02c0c0380c0340e0380c03c0f0380f03810044100401104011040120401003c13048120441504012048130501405416050160601605418060150581b0581a05c1705c1905c160701b06c1c0681d0781b0741b0701c0741e0781e07c1f0701f080230841e0841e088220802208427094240942a08c260a42308c2709c2509c2509c2609026098270a0250a0250a0270a82a0a8260a82c0ac2409c240a82909c260a4290a4290b02b0b42e0b42c0b02b0b4300b82e0c4300c8310c4310b0320cc2e0d0310d8300c8340c4310c0320d8330c0340dc330cc350d4350f03a0e8350dc360dc300d8390e0390e83a0ec3d0e03c0e43c0e0410fc3c0f03c0fc3f0e83e0f03e0f8410e0400f83b0f83f10c41108411183e11441104431044211841104451184c1204811844130491144310c471304b120491284a124460fc4912043118441184412047120421044a1043f0ec410f03c0e84110c3f10c3f0f83e0f83a0ec3c0fc3d0f83c0e43c0f03a0ec390e83c0e8390d8330d0370dc370e4390d43c0d8390b4350c8340d4330e0340d8320bc2d0b8320cc320c8340bc300c82f0c8320cc2d0c42d0b42e0b42f0a82d0ac2f0b42e0a02e0a82a0b8250982d0a8290a8260b0250a8230a0260902409024074230a0240982409824080230902408c21088210782408c230902508c1d08c1f088220801f07c1f0802207c1f074200741f06c1e0681f0801a06c180741e0641906c1b06418050180501b06419068170641605c1405c16060160581706418058130581404c170501304c1405011048110481304812044130380f03c0c0300e0440e0380d0380c0300a0280b02c0b0280b0280b0280a024090240a024080200701c0701c06018070140601405010050180300c030100300c020080300c02004010040100400
    0x40000001004000040000001000010000100401004010040000401000010040100400004010000100401004000000000400000000040100401000000000000000000000000000000000000000000000004000000100400000010040100400004000000100400004000040000001000010000100401004010040000401004010040000000004000040000001000000000100000004000000100400000000000100000004010000100000004000040000401004010040100001004000040100401000010040000401004010040100401000010000100401004010000100000004000040000401004010040100001004010040100401000010040100401004010000000401000010000100401004000040000401004010040100401004010040100001004010040100400004010000100401004010040100401004010040100400004010040000801004020000100001004010040100401004010040000401004010080100401000010080100801004000040100402000010080000801004010000200401008020040100400008010000200401004010040100401000020040000001004000040000402004010000000401004010040100401004010040100400008020040200001000000040000401004010000100400000010040100801000000000100001000000040000000000000040000400004010040100001004010040100401004000040200401004010040100400004000040100001004020040000401000010000000001000010000000400000000000000400004000040100001000010040100401004000040100001004010000000401004010040000401000010040000400000010000000000004000040100000004000000000000004000040000001000000000100401000000000000000000010040100400000000000000000000000000000000000000000000000000000000000000
    0x100000004010000000401004010000100000004010000100001000000040000400004010040100401000010040100401000000000100001000000040000000004000000100000004010000000000004000000100400004000000100001000010040100401004000040100001004010040000401000010040100400000000040000000004010040100000000000000000000000000000000000000000000000400000010040000001004010040000400000010040000400004000000100001000010040100401004000040100401004000000000800004010040100001004020040000800000020080000400004010000100402000020040100801008000080200802008010000100800008010040200000004010000000801004020080000001
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_294 :
    Matrix.det (fun i j : Fin 294 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 294
    0x401004000040000401000000040100000004000040100400004000000100000004010040000400004010000000401004010040100000000000040000400000010000100400004010040000400000010040000000004010040000001004000040000401000010040000000000000040000401004000000000401000010040100000000000040100401004000040000401004010000100400000000000000001004010000100001004000000100400000010000100401000010000000400000010040100001000010040000001004010040100400000000000100001000000040000401000010040100001000000040100000000010040100000004010000100001004000040100000000000000100001000000040000401000010040100001000000040100000000010040100000004010000100001004000040100000000000000100001004010000000001004000040100400000000000100401004010000100001004010040000401
    0x4010040000400000000000100400004010000100000000010000000000004010000000401004000040100400004010000100001000000000100001004010000100401004010000000001000000040000400004010040100001000000000100400004000040100401004000000100000000010040100001004000040100000004010000000000000010000000001000000040100001004000000100000000000040000000000000040100001004010040000001004010000100001000010000100401004000000100001000000000100400004010000000001000000000000401000000000100001000000000000400004000000100400004010000100000000010000000000004000000100001004000040100001004000000000001004010040000000000010000100401000010000100400004010000000000000000040000400000010040000400000010040000000000000000100401004010000100001004010040000401000000000000000
    0x401000000040000000004000000000400000010040000401004000040000401000000000100000004010000000400000010040000001004010040000401000010040000000000000000100001000000040000400004000040000001000000000000001004000040000401004000000100400000010040100400004010040100001004010000100000000000000100401000000000000401004000000000000004000000100000000000000000401004000040100000004010000100001000000000100400000010040000001000010000100401000000040000001004010000100401000010000000001004000040000400004010000100400004010000000001004010000000001004010000000401000010000000400000000000000400000010000000001000010000000001004010000000001004010040100001000010000100000000000040100400004000040100400004010000100001000000000000001004000000100401
    0x40100000004000040100001004010000000400004010000100000004010040100401004010000000400000010000000400000000040000400004010040100001004000040000000004000000100001000000040000000004000000000000004000040100400004010040100000004000000000400004000000100000004010000000001000010000100000000010040000401004000000100001000000040100401004000000000401004000040000401004010000100001000000040000401000000000100000004000000100000004000000100401004000040100001000000040100001000010040100000000010000100401000000040000001004000000100401004000000000401000010040100401000000000100001004010000000401000000000100000000010000000401000000040100401000000000000000000000000000400000000000100400000000000000001004010040100400000000040100001
    0x100802004020080200803008040100300c04010050100601c06014060180701c0a0180802808020090240a0280c0240c0300c02c0c02c0b0300d0380f0340f03c110400f044120401104810048120481004412038130401304c1404c11050170501605417054180541605c170581605c17064180641905c1b070190681f0641c074190681d0781a07c1d0641e0781c07c1f0801f07c1f08420070200801e0842008024088200881f0801f0882209021090270842509c260982409c2309c250a42909426094290a02d0ac290b4250ac2b0b4290b42a0a42e0a4290c02f0b82d0cc2b0c0310c82b0c42e0bc2b0c82c0b4300c42e0d8370cc300d8320cc350c8350e0330d8330d4330dc330e0350cc390ec340e83b0e0360f4350e033100390ec3a0d83b0e43b0dc390f43a108350f4370f03f1003d0f8441003b1083c1003e1003b104400f43e1043f0fc3f1044310c42114440fc3c114411184a1044012c4410c4511c4612846118491244910c3f1184811844118431044311c3f10845104481084310c461103d108400fc380ec3e0f839108410f83d100410f4400fc3d0ec3b0dc370e43c0d0390d83b0d83b0dc3a0ec360e0360c4360dc340c8340d4370d0350d4380d0360dc370e8350c4320d0350c8320c82f0c0320a8320c4310c8340ac330c42d0a42f0a42e0b42d09c2a09c2f0b02b09c2c0ac2a0b42b08c280a42909c2808c280a0270a82b0a82508c280982a08824098280942908c230942508826078220902208421074200842408c1f078220741d07c1e0801e074200741f0641e0701b0641f0641a0701b0641c05c1a06c190601805c1a05c160601605416054150501605c1604c180501405813044120401304c1204412044100400f03c0f03c1203c100300f0340c034100380e0340b0380e02c0b0300c0300d0280c0240a0200a02808024080200701c06024090240802009020070180701c0801c0601805010050100400c0300c0200803008010040100400
    0x100001000000040000401000010040100001000000040100000000010040100000004010000100001004000040100000000000000100001004010000000001004000040100400000000000100401004010000100001004010040000401000000000000000004010040000400004010000000401000000040000401004000040000001000000040100400004000040100000004010040100401000000000000400004000000100001004000040100400004000000100400000000040100400000010040000400004010000100400000000000000400004010040100001004010040100401004000000100401004010040100400004010040100401004010000100400000010040100401004010040000001004010000100401004010000100401004010040100801004010040200401004010040100401004010040000401000010000000401004010040100401000010040100802004010000100401004010080100002000020080100802004000040000002004010040100401008000040200801008010040100401004010040100400004010040100402004010080100401004010040000401004020040100400004010080100801004020040000001004010040100402004010040100801004020040000000000010080100402004000000000401004010040100001000000040100802008000080000401004010000100400004000040100401008010000200001008010000000400004010000100801000010040100400004010040000000000020040100400008010080100401000010040100000004010040000001004010040000401000010040100000000010040000000000010000100401004000040100400000010040000000000010040000401000010040100401000000040100000000000040000000004000000000001000000040100000000000000100001004000000000001004000000100400000000000000000000000000000000000000000000000000000000000000
    0x100401000010000100400000010040000001000010040100001000000040000001004010000100001004000000100401004010040000000000010000100000004000040100001004010000100000004010000000001004010000000401000010000100400004010000000000000010000100401000000000100400004010040000000000010040100401000010000100401004000040100000000000000000401004000040000401000000040100000004000040100400004000000100000004010040000400004010000000401004010040100401004000080000801000010040200400008010080100800004010040100000008020080000401008010040000802004020080100000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem det_310 :
    Matrix.det (fun i j : Fin 310 => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0 :=
  cert_hankel 310
    0x40100000004010040000401000000040100000004010040000000000000040000001004010040100000000000000100400000000040100401004000040100400004010040000400004000000100401000000040000000000010000000000000000000100400000000040100401004000040000000004000000100401000000000000001000010000100000000010000100000004010040000000000000040100000004000040100401000010000000000000010040100000000000000100000004010040100400000000000000401000000000100401004010000100401000010040100001000010000000401004000000100000000000040000000000000000000401000000000100401004010000100401000010040100001000010000000401004000000100000000000040000000000000000000401000000000100401004010000100000000010000000401004000000000000004000040000400000000040000400000010040100000000000000100001000010040000001000010040000401
    0x40000000000000000100401000010040000400004010000100000004010040100001004010000100400000010040100000000010040100400004010000000001004010040000401000010000100401000000040100001004010000000401000000040100001004010040100400004010000100001000000000000400004000040000401000000040000001004000000100000000000000000001004010000000000000000000000400000010040000000000010040000401000000040000400004010000100001000000000100400000010000000001004010000100400004010040100400004010040100401004010040000001004000040000000004000040100400004010040100001004000000100001004010040100000000010040000401004010000100001000000000000001004000040000400004000000000000000000000100401000010040000000004000000000000004010040000000004000040000400000000000100001000010040000001000010040000401000000000000000
    0x100400000000000100401000010000100400000010040000400000000000100001004010040000000000010000000001000010000100400000000040000400004000040000001000000040100001004010040100401004000000100400004010000000400000010000100000000010040000000004000040100400004010040000401004000000000400004000040100400000000000100000000010000000001000000000000000004010040100400000010000000400000000040000000000000000100400000000040000000000000000100400000000040000400000000040100000004000040100401000000040100001000010000100401004000040000000000000000000001004010040000401000000000000001004010040000401000000040100001004000040100401004000000000400004000000100401004010040000401004000000100000000010000000001000010000000400004000040000401000010000100400000010000000000004010000100400000000000100401
    0x100001000010000100000004000000100400004000000100400000010040100400000010000000001004000040000401004000040000401004010040100401000010040000400000010040000000000000000100001004000000000401004000040100001000000040000001000000040000000000000040000400000000040100401000010040000000000010040000400004000000000000004010040000401004010040000001000010040100401004010000100401004010040100401004000000100001004010000000001000000000100001000000040100000004000040100000000010040000000004010000000401000010000100001000010040000400000000040000001000000000100001000000040000400000000000000001000000040100400000000000100401000010000100000004000000000401004010000100401000010040000001004000040000000000000040000401004000040000401004000000000001004010000100001004010040000400000010040100000
    0x401004000040100802008030080301005010030140501805014050140601c08018060200902009024080240a0240b024090280b0280c0380b0380e0300c03c0e0380f0401304c110401204c120481104c140581305018050160581405417058160581506817058140601905c180601806c1a0641906c1a0681e060180741b0701b0781f0801a0681f0741f07c210801f070200741d07c210741c0802008c210801e0801f0801f07c1c084240802208021080250882208c27090250942309827090240a4270a8290942a09c27098250a8270942909c260a02b09c270a02a09c270b02f0c02d0b8300c0300bc2d0b4350c0330bc310c4320d0350cc320cc320cc320c4320cc310d0320dc320d8330d0380d8380d8390e03e0d43a0e03e0dc3d1043e0f43e0e03c0e83c0dc3c0f8430f4390f43a0fc3c0f03e0e8370f03c104400fc3d0fc3f0f0400f03d0fc450f03f104411043e1103e1084010840118421044112846120451204411c4110c4810c4711445110471084311449118491084b1244711c4611c451384b12c4813447128461184a11c4a1104612c4a118421084311c4411845104471083d1003f100401104110c3e108401103d108380e83e0f83d1003d100390f43a0e8340e83d1043e0dc3e0e4390cc370cc390c8370cc350c4340c8310c4380d02e0cc330d02e0d02a0c4300d02e0b4300b82f0cc330d02e0b42e0c02c0c0310b02c0b82d0a82c0a82b0b02c0ac2a0ac2a0ac290a42b0ac2c0a42a0a4270a4280b4280b0280bc28094260ac28094280902b098270882608c21080250982209c230902409023090220942408c1e08c250842308421084220741f08421074200781f0741c0701c0801a0641a06c1906c1a06819064170601a0601606817064190541605c1605417050180541304c1604c15044130401304412048120500f0480f0501003c0e03c0e0380f02c0e0380d030100380e0300e0380d02c0c02c0d0300a02809020070280802c0702407020070240901c0801c0801c0701c070180501805018070140601403010040080400c03010030080200401004010040100400
    0x401000000000100401004010000100401000010040100001000010000000401004000000100000000000040000000000000000000401000000000100401004010000100000000010000000401004000000000000004000040000400000000040000400000010040100000000000000100401000010040100401004010040000401000000040100400000000000000400000010040100401000000000000001004000000000401004010040000401004000040100400004000040000001004010000000400000000000100000000000000000001004000000000401004010040000401004000040100401004010040000001004010000100401000000000100001000000040100401004000000000401004010040000401004010040100001004010000100401000010000100001004010040100402004000040100400004010000000401008010040100001008010040200402004010000100000004020080000001004010040100800004010040000401008010040100401004020040100402008010040100001004010040100000000010080000402004010040100400004000000100401004010040100401004010040100001004010040100400004010040100401004000080000400004020000000400004000040200401000000000000401004010040000000004010040100801008020040000001000010040100000000020040200400004010040000001004010040100000000000080100401004020040100000004000000100400000000040200000004010040200401000010040000401004010000100402004000040100400000010040000001000000000000401000000040100000000000040100400000010000000401000000000100401000000000000400000010040000000000000000000401004000000100000000000040000000004000000100401000000000100001000010000100000000010000000000004000000000000000000040000400000000000000400000010000100000000000000000000000000000000000000000000000000000000000000000
    0x100400000010040100001004000000100400000010040100000000000000100000004010040100400000000000000401000000000100401004010000100401000010040100001000010000000401004000000100000000000040000000000000000000401000000000100401004010000100000000010000000401004000000000000004000040000400000000040000400000010040100000000000000100400000010000100401004000040000000000000040100400000000000000400000010040100401000000000000001004000000000802004010080100801008010040100801004000080100401004010000000800000010040200401
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem solve_h1 :
    ∀ n : ℕ, 176 < n → n ≤ 326 → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
      Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
        then (1 : ZMod 2) else 0) ≠ 0 := by
  intro n hlo hhi
  have hlg7 : 7 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  by_cases h1 : n ≤ 191
  · exact ⟨177, by omega, by omega, det_177⟩
  by_cases h2 : n ≤ 206
  · exact ⟨192, by omega, by omega, det_192⟩
  by_cases h3 : n ≤ 221
  · exact ⟨207, by omega, by omega, det_207⟩
  by_cases h4 : n ≤ 234
  · exact ⟨220, by omega, by omega, det_220⟩
  by_cases h5 : n ≤ 248
  · exact ⟨235, by omega, by omega, det_235⟩
  by_cases h6 : n ≤ 255
  · exact ⟨249, by omega, by omega, det_249⟩
  have hlg8 : 8 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  by_cases h7 : n ≤ 265
  · exact ⟨249, by omega, by omega, det_249⟩
  by_cases h8 : n ≤ 279
  · exact ⟨263, by omega, by omega, det_263⟩
  by_cases h9 : n ≤ 295
  · exact ⟨279, by omega, by omega, det_279⟩
  by_cases h10 : n ≤ 310
  · exact ⟨294, by omega, by omega, det_294⟩
  · exact ⟨310, by omega, by omega, det_310⟩

end OMA.A228624H1

theorem OMA.solution : OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H1_R1.H1 :=
  OMA.A228624H1.solve_h1
