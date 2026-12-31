import OMAReductions.R_oeis_a402459_R2_H1_R1

-- Reduction oeis-a402459.R2.H1.R1.H2.R1 of step oeis-a402459.R2.H1.R1.H2
-- Credit: @Magicalliuning

/-!
# Long primitive ternary words in OEIS A402459 (`R2.H1.R1.H2`):
# arithmetic primitivity, modular locks, `25 ≤ L` kernel elimination, and sharp 4-block support bound

Source: https://oeis.org/A402459, `oeis-a402459.R2` of @YizhiJiao, and
`oeis-a402459.R2.H1.R1`. This reduces the sole remaining open leaf of the `R2`
branch (`oeis-a402459.R2.H1.R1.H2`: primitive `{0, 1}`-digit ternary words of
length `L > 10` with top digit `1` whose base-3 value and shifted value are
both squares).

We prove unconditionally:
* **Pure Diophantine and arithmetic primitivity conversion**: `x^2 = Nat.ofDigits 3 w`
  and `y^2 = Nat.ofDigits 3 (w.map (· + 1))` satisfy `2 * y^2 + 1 = 2 * x^2 + 3^L`,
  `2 * (y - x) * (y + x) + 1 = 3^L`, `3^(L - 1) ≤ x^2`, `y^2 < 3^L`,
  `∀ i, x^2 / 3^i % 3 ≤ 1`, `∀ j < L, 1 ≤ y^2 / 3^j % 3`, and for every prime
  `p` and `m` with `L = p * m`, no `q` satisfies `(3^m - 1) * x^2 = q * (3^L - 1)`
  (specializing at `p = 2` for even `L = 2 * n` to `¬ (3^n + 1 ∣ x^2)`).
* **Exact modular locks**: `3 ∣ x`, `9 ∣ x^2`, `y^2 % 9 = 4`, and
  `y % 27 ∈ {7, 11, 16, 20}`.
* **Kernel-checked finite-range elimination of `11 ≤ L ≤ 24` (`25 ≤ L`)**:
  four depth-9 3-adic square-lifting trees rooted at `y % 27 ∈ {7, 11, 16, 20}`
  combined with 7 quadratic-residue filters (`mod 5, 7, 11, 13, 16, 17, 19`) on
  `x^2 = y^2 - (3^L - 1) / 2` eliminate every length `11 ≤ L ≤ 24`, more than
  doubling the verified length floor from `L > 10` to `25 ≤ L`.
* **Unbounded-length sharp 4-block root-support law**: for every `L ≥ 25`,
  `14 * L ≤ 13 * (t_y + 1)^2 + 238`, where `t_y` counts nonzero base-3 digits of
  `y` below `(L + 1) / 2` (unconditional, zero ABC).

We split by parity of `L` into `H1` (odd `L = 2 * n + 1 ≥ 25`, `x % 2 ≠ y % 2`)
and `H2` (even `L = 2 * n ≥ 26`, `x % 2 = y % 2`, `4 ∣ (y - x) * (y + x)`,
`¬ (3^n + 1 ∣ x^2)`). Both remain open.
-/

namespace OMA.R_oeis_a402459_R2_H1_R1_H2_R1

/-! ### Base-3 list arithmetic and primitivity translation -/

private lemma ofDigits_lt {w : List ℕ} (hw : ∀ d ∈ w, d < 3) :
    Nat.ofDigits 3 w < 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons d ws ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hd : d < 3 := hw d (by simp)
    have hws : Nat.ofDigits 3 ws < 3 ^ ws.length := ih (fun x hx => hw x (by simp [hx]))
    omega

private lemma ofDigits_le_rep {w : List ℕ} (hw : ∀ d ∈ w, d ≤ 1) :
    2 * Nat.ofDigits 3 w + 1 ≤ 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons d ws ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hd : d ≤ 1 := hw d (by simp)
    have hws : 2 * Nat.ofDigits 3 ws + 1 ≤ 3 ^ ws.length := ih (fun x hx => hw x (by simp [hx]))
    omega

private lemma ofDigits_ge_last {w : List ℕ} (hl : w.getLast? = some 1) :
    3 ^ (w.length - 1) ≤ Nat.ofDigits 3 w := by
  induction w with
  | nil => simp at hl
  | cons d ws ih =>
    cases ws with
    | nil =>
      simp at hl
      subst hl; simp
    | cons d' ws' =>
      have hl' : (d' :: ws').getLast? = some 1 := by simpa using hl
      have hih := ih hl'
      simp only [Nat.ofDigits_cons, List.length_cons, Nat.add_sub_cancel] at hih ⊢
      rw [show ws'.length + 1 = (d' :: ws').length from rfl]
      rw [show (d' :: ws').length = ws'.length + 1 from rfl, pow_succ']
      omega

private lemma ofDigits_map_succ (w : List ℕ) :
    2 * Nat.ofDigits 3 (w.map (· + 1)) + 1 = 2 * Nat.ofDigits 3 w + 3 ^ w.length := by
  induction w with
  | nil => simp
  | cons d ws ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    linarith only [ih]

private lemma ofDigits_trit_le1 {w : List ℕ} (hw : ∀ d ∈ w, d ≤ 1) :
    ∀ i : ℕ, Nat.ofDigits 3 w / 3 ^ i % 3 ≤ 1 := by
  induction w with
  | nil => intro i; simp
  | cons d ws ih =>
    intro i
    have hd : d ≤ 1 := hw d (by simp)
    have hws : ∀ x ∈ ws, x ≤ 1 := fun x hx => hw x (by simp [hx])
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt (by omega : d < 3)]
      exact hd
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.ofDigits_cons,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt (by omega : d < 3), zero_add]
      exact ih hws i

private lemma ofDigits_map_trit_ge1 {w : List ℕ} (hw : ∀ d ∈ w, d ≤ 1) :
    ∀ i < w.length, 1 ≤ Nat.ofDigits 3 (w.map (· + 1)) / 3 ^ i % 3 := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons d ws ih =>
    intro i hi
    have hd : d ≤ 1 := hw d (by simp)
    have hws : ∀ x ∈ ws, x ≤ 1 := fun x hx => hw x (by simp [hx])
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.map_cons, Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt (by omega : d + 1 < 3)]
      omega
    | succ i =>
      simp only [List.length_cons] at hi
      rw [pow_succ', ← Nat.div_div_eq_div_mul, List.map_cons, Nat.ofDigits_cons,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt (by omega : d + 1 < 3), zero_add]
      exact ih hws i (by omega)

private lemma ofDigits_range_digits : ∀ m q : ℕ, q < 3 ^ m →
    Nat.ofDigits 3 ((List.range m).map (fun i => q / 3 ^ i % 3)) = q := by
  intro m
  induction m with
  | zero => intro q hq; simp at hq ⊢; omega
  | succ m ih =>
    intro q hq
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one, Nat.ofDigits_cons]
    have hfun : (fun i => q / 3 ^ i % 3) ∘ Nat.succ = (fun i => (q / 3) / 3 ^ i % 3) := by
      funext i; simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]
    rw [hfun, ih (q / 3) (by rw [pow_succ'] at hq; omega)]
    have := Nat.div_add_mod q 3
    omega

private lemma ofDigits_inj_of_length_eq : ∀ {u v : List ℕ},
    u.length = v.length → (∀ d ∈ u, d < 3) → (∀ d ∈ v, d < 3) →
    Nat.ofDigits 3 u = Nat.ofDigits 3 v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hlen _ _ _
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a us ih =>
    intro v hlen hu hv heq
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      simp only [Nat.ofDigits_cons] at heq
      have ha : a < 3 := hu a (by simp)
      have hb : b < 3 := hv b (by simp)
      have hab : a = b := by omega
      have htail : Nat.ofDigits 3 us = Nat.ofDigits 3 vs := by omega
      rw [hab, ih (by simpa using hlen) (fun x hx => hu x (by simp [hx]))
        (fun x hx => hv x (by simp [hx])) htail]

private lemma geom_sum_mul_pred (b p : ℕ) (hb : 1 ≤ b) :
    (b - 1) * (∑ i ∈ Finset.range p, b ^ i) = b ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hbp : 1 ≤ b ^ p := Nat.one_le_pow p b (by omega)
    have hbp1 : 1 ≤ b ^ (p + 1) := Nat.one_le_pow (p + 1) b (by omega)
    zify [hb, hbp, hbp1]
    rw [pow_succ]; ring

private lemma prim_not_repunit {w : List ℕ} (h10 : 10 < w.length)
    (hw : ∀ d ∈ w, d ≤ 1)
    (hprim : ∀ (p : ℕ) (v : List ℕ), p.Prime → w ≠ (List.replicate p v).flatten)
    {p m q : ℕ} (hp : p.Prime) (hlen : w.length = p * m)
    (heq : (3 ^ m - 1) * Nat.ofDigits 3 w = q * (3 ^ w.length - 1)) : False := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hlen; omega
  have h3m_ge : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm_pos
  have hrep_w := ofDigits_le_rep hw
  have hq_lt : q < 3 ^ m := by
    have h1 : 2 * Nat.ofDigits 3 w ≤ 3 ^ w.length - 1 := by omega
    have h2 : (3 ^ m - 1) * (2 * Nat.ofDigits 3 w) ≤ (3 ^ m - 1) * (3 ^ w.length - 1) :=
      Nat.mul_le_mul_left _ h1
    have h3 : (3 ^ m - 1) * (2 * Nat.ofDigits 3 w) = (2 * q) * (3 ^ w.length - 1) := by
      calc (3 ^ m - 1) * (2 * Nat.ofDigits 3 w)
          = 2 * ((3 ^ m - 1) * Nat.ofDigits 3 w) := by ring
        _ = 2 * (q * (3 ^ w.length - 1)) := by rw [heq]
        _ = (2 * q) * (3 ^ w.length - 1) := by ring
    have hL_ge : 2 ≤ 3 ^ w.length := by
      calc 2 ≤ 3 ^ 1 := by decide
        _ ≤ 3 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 3 ^ w.length - 1 := by omega
    have h2q : 2 * q ≤ 3 ^ m - 1 := Nat.le_of_mul_le_mul_right (h3 ▸ h2) hpos
    omega
  let v : List ℕ := (List.range m).map (fun i => q / 3 ^ i % 3)
  have hv_len : v.length = m := by simp [v]
  have hv_dig : ∀ d ∈ v, d < 3 := by
    intro d hd
    simp only [v, List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩
    exact Nat.mod_lt _ (by decide)
  have hv_val : Nat.ofDigits 3 v = q := ofDigits_range_digits m q hq_lt
  let rep := (List.replicate p v).flatten
  have hrep_len : rep.length = w.length := by
    have hrl : ∀ k, (List.replicate k v).flatten.length = k * v.length := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    rw [hrl p, hv_len, hlen]
  have hrep_dig : ∀ d ∈ rep, d < 3 := by
    intro d hd
    simp only [rep, List.mem_flatten, List.mem_replicate] at hd
    rcases hd with ⟨l, ⟨_, rfl⟩, hdl⟩
    exact hv_dig d hdl
  have hrep_val : (3 ^ m - 1) * Nat.ofDigits 3 rep = q * (3 ^ w.length - 1) := by
    have hrv := OMA.R_oeis_a402459_R2.repeated_value v p
    rw [hv_len, hv_val] at hrv
    change (3 ^ m - 1) * Nat.ofDigits 3 (List.replicate p v).flatten = _
    rw [hrv, ← mul_assoc, geom_sum_mul_pred (3 ^ m) p (by omega), ← pow_mul, mul_comm m p, ← hlen]
    ring
  have hof_eq : Nat.ofDigits 3 w = Nat.ofDigits 3 rep :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 ^ m - 1) (heq.trans hrep_val.symm)
  have hw_eq : w = rep := ofDigits_inj_of_length_eq hrep_len.symm
    (fun d hd => by have := hw d hd; omega) hrep_dig hof_eq
  exact hprim p v hp hw_eq

/-! ### Exact modular locks (`3 ∣ x`, `9 ∣ x^2`, `y^2 % 9 = 4`, `y % 27 ∈ {7, 11, 16, 20}`) -/

private lemma mod_locks {L x y : ℕ} (hL3 : 3 ≤ L)
    (heq : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 ^ L)
    (hx_dig : ∀ i : ℕ, x ^ 2 / 3 ^ i % 3 ≤ 1) :
    3 ∣ x ∧ 9 ∣ x ^ 2 ∧ y ^ 2 % 9 = 4 ∧
    (y % 27 = 7 ∨ y % 27 = 11 ∨ y % 27 = 16 ∨ y % 27 = 20) := by
  have hdvd27 : 27 ∣ 3 ^ L := pow_dvd_pow 3 hL3
  obtain ⟨q, hq⟩ := hdvd27
  have h27_eq : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 27 * q := by rw [heq, hq]
  have hx0 : x ^ 2 % 3 ≤ 1 := by simpa using hx_dig 0
  have hx_mod3 : x ^ 2 % 3 = 0 := by
    have hsq3 : ∀ r ∈ List.range 3, r ^ 2 % 3 ≠ 2 := by decide
    have hy3 : y ^ 2 % 3 ≠ 2 := by
      rw [Nat.pow_mod]; exact hsq3 (y % 3) (List.mem_range.mpr (Nat.mod_lt y (by decide)))
    omega
  have hx3 : 3 ∣ x := by
    have h3 : 3 ∣ x ^ 2 := Nat.dvd_of_mod_eq_zero hx_mod3
    exact Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3
  have hx9 : 9 ∣ x ^ 2 := by
    obtain ⟨t, ht⟩ := hx3
    exact ⟨t ^ 2, by rw [ht]; ring⟩
  have hy9 : y ^ 2 % 9 = 4 := by
    obtain ⟨s, hs⟩ := hx9
    rw [hs] at h27_eq
    omega
  have hx2 : x ^ 2 / 9 % 3 ≤ 1 := by
    have := hx_dig 2
    simpa [show (3 ^ 2 : ℕ) = 9 by decide] using this
  have hx27_val : x ^ 2 % 27 = 0 ∨ x ^ 2 % 27 = 9 := by
    have hdiv : x ^ 2 % 27 / 9 = x ^ 2 / 9 % 3 := by
      rw [show (27 : ℕ) = 9 * 3 by decide, Nat.mod_mul_right_div_self]
    have hrem : x ^ 2 % 27 % 9 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)]
      exact Nat.mod_eq_zero_of_dvd hx9
    omega
  have hy27_sq : y ^ 2 % 27 = 13 ∨ y ^ 2 % 27 = 22 := by omega
  have hy27 : y % 27 = 7 ∨ y % 27 = 11 ∨ y % 27 = 16 ∨ y % 27 = 20 := by
    rw [Nat.pow_mod] at hy27_sq
    have hchk : ∀ r ∈ List.range 27, (r ^ 2 % 27 = 13 ∨ r ^ 2 % 27 = 22) →
        r = 7 ∨ r = 11 ∨ r = 16 ∨ r = 20 := by decide
    exact hchk (y % 27) (List.mem_range.mpr (Nat.mod_lt y (by decide))) hy27_sq
  exact ⟨hx3, hx9, hy9, hy27⟩

/-! ### Kernel-checked finite-range elimination (`11 ≤ L ≤ 24` → `25 ≤ L`) -/

private lemma ok_sq_mod5 (x : ℕ) :
    let r := (x ^ 2) % 5
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4) = true := by
  have h : ∀ a ∈ List.range 5,
      let r := a ^ 2 % 5
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4) = true := by decide
  simpa [Nat.pow_mod x 2 5] using h (x % 5) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok_sq_mod7 (x : ℕ) :
    let r := (x ^ 2) % 7
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4) = true := by
  have h : ∀ a ∈ List.range 7,
      let r := a ^ 2 % 7
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4) = true := by decide
  simpa [Nat.pow_mod x 2 7] using h (x % 7) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok_sq_mod11 (x : ℕ) :
    let r := (x ^ 2) % 11
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 5 || Nat.beq r 9) = true := by
  have h : ∀ a ∈ List.range 11,
      let r := a ^ 2 % 11
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 5 || Nat.beq r 9) = true := by
    decide
  simpa [Nat.pow_mod x 2 11] using h (x % 11) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok_sq_mod13 (x : ℕ) :
    let r := (x ^ 2) % 13
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 9 || Nat.beq r 10 ||
     Nat.beq r 12) = true := by
  have h : ∀ a ∈ List.range 13,
      let r := a ^ 2 % 13
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 9 || Nat.beq r 10 ||
       Nat.beq r 12) = true := by decide
  simpa [Nat.pow_mod x 2 13] using h (x % 13) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok_sq_mod16 (x : ℕ) :
    let r := (x ^ 2) % 16
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 9) = true := by
  have h : ∀ a ∈ List.range 16,
      let r := a ^ 2 % 16
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 9) = true := by decide
  simpa [Nat.pow_mod x 2 16] using h (x % 16) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok_sq_mod17 (x : ℕ) :
    let r := (x ^ 2) % 17
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4 || Nat.beq r 8 || Nat.beq r 9 ||
     Nat.beq r 13 || Nat.beq r 15 || Nat.beq r 16) = true := by
  have h : ∀ a ∈ List.range 17,
      let r := a ^ 2 % 17
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4 || Nat.beq r 8 || Nat.beq r 9 ||
       Nat.beq r 13 || Nat.beq r 15 || Nat.beq r 16) = true := by decide
  simpa [Nat.pow_mod x 2 17] using h (x % 17) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok_sq_mod19 (x : ℕ) :
    let r := (x ^ 2) % 19
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 5 || Nat.beq r 6 || Nat.beq r 7 ||
     Nat.beq r 9 || Nat.beq r 11 || Nat.beq r 16 || Nat.beq r 17) = true := by
  have h : ∀ a ∈ List.range 19,
      let r := a ^ 2 % 19
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 5 || Nat.beq r 6 || Nat.beq r 7 ||
       Nat.beq r 9 || Nat.beq r 11 || Nat.beq r 16 || Nat.beq r 17) = true := by decide
  simpa [Nat.pow_mod x 2 19] using h (x % 19) (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma child_mod (x d : ℕ) (hd : 0 < d) :
    x % (3 * d) = x % d ∨ x % (3 * d) = x % d + d ∨ x % (3 * d) = x % d + 2 * d := by
  have hdiv : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
  have hmod3 : x / d = 3 * (x / d / 3) + x / d % 3 := (Nat.div_add_mod (x / d) 3).symm
  have hcomb : x = (x % d + d * (x / d % 3)) + (3 * d) * (x / d / 3) := by
    nlinarith only [hdiv, hmod3]
  have hlt1 : x % d < d := Nat.mod_lt x hd
  have hlt2 : x / d % 3 < 3 := Nat.mod_lt _ (by decide)
  have hlt3 : x % d + d * (x / d % 3) < 3 * d := by nlinarith only [hlt1, hlt2]
  have h1 : x % (3 * d) = x % d + d * (x / d % 3) := by
    conv_lhs => rw [hcomb]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3]
  rcases (show x / d % 3 = 0 ∨ x / d % 3 = 1 ∨ x / d % 3 = 2 by omega) with h | h | h
  · left; rw [h1, h]; ring
  · right; left; rw [h1, h]; ring
  · right; right; rw [h1, h]; ring

private lemma noZero_sound {k z : ℕ} (hz : ∀ j < k, 1 ≤ z / 3 ^ j % 3) :
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ g t => !Nat.beq (t % 3) 0 && g (t / 3)) k z) = true := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    change (!Nat.beq (z % 3) 0 &&
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun _ g t => !Nat.beq (t % 3) 0 && g (t / 3)) k (z / 3)) = true
    have h0 : Nat.beq (z % 3) 0 = false := by
      have := hz 0 (by omega); simp at this
      rw [Bool.eq_false_iff]; intro h; rw [Nat.beq_eq] at h; omega
    have hdiv : ∀ j < k, 1 ≤ (z / 3) / 3 ^ j % 3 := by
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hz (j + 1) (by omega)
    rw [h0]; simpa using ih hdiv

private lemma walk_y_sound {depth L x y r0 : ℕ}
    (hL11 : 11 ≤ L) (hL_hi : L ≤ 2 * (depth + 3))
    (heq : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 ^ L)
    (hx_lo : 3 ^ (L - 1) ≤ x ^ 2) (hy_lt : y ^ 2 < 3 ^ L)
    (hy_dense : ∀ j < L, 1 ≤ y ^ 2 / 3 ^ j % 3)
    (hr0 : y % 27 = r0)
    (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let okSq : ℕ → Bool := fun z =>
        let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
        let r16 := z % 16; let r17 := z % 17; let r19 := z % 19
        (Nat.beq r5 0 || Nat.beq r5 1 || Nat.beq r5 4) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 4 ||
         Nat.beq r11 5 || Nat.beq r11 9) &&
        (Nat.beq r13 0 || Nat.beq r13 1 || Nat.beq r13 3 || Nat.beq r13 4 ||
         Nat.beq r13 9 || Nat.beq r13 10 || Nat.beq r13 12) &&
        (Nat.beq r16 0 || Nat.beq r16 1 || Nat.beq r16 4 || Nat.beq r16 9) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 1 || Nat.beq r19 4 || Nat.beq r19 5 ||
         Nat.beq r19 6 || Nat.beq r19 7 || Nat.beq r19 9 || Nat.beq r19 11 ||
         Nat.beq r19 16 || Nat.beq r19 17)
      let noZero : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g t => !Nat.beq (t % 3) 0 && g (t / 3))
      let checkOne : ℕ → ℕ → ℕ → Bool := fun L0 T0 z =>
        let y2 := z * z
        let half := (T0 - 1) / 2
        Nat.ble T0 y2 || Nat.blt y2 (half + T0 / 3) || !noZero L0 y2 || !okSq (y2 - half)
      let checkPair : ℕ → ℕ → ℕ → Bool := fun h e z =>
        Nat.blt h 6 || (checkOne (2 * h - 1) (e * e / 3) z && checkOne (2 * h) (e * e) z)
      let walk : ℕ → ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
          (fun _ g h d s =>
            let e := 3 * d
            let h1 := h + 1
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkPair h1 e z && g h1 e z)
            br s && br (s + d) && br (s + 2 * d))
      walk d0 3 27 r)
    (hpass : F depth r0 = true) : False := by
  subst hF
  let okSq : ℕ → Bool := fun z =>
    let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
    let r16 := z % 16; let r17 := z % 17; let r19 := z % 19
    (Nat.beq r5 0 || Nat.beq r5 1 || Nat.beq r5 4) &&
    (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
    (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 4 ||
     Nat.beq r11 5 || Nat.beq r11 9) &&
    (Nat.beq r13 0 || Nat.beq r13 1 || Nat.beq r13 3 || Nat.beq r13 4 ||
     Nat.beq r13 9 || Nat.beq r13 10 || Nat.beq r13 12) &&
    (Nat.beq r16 0 || Nat.beq r16 1 || Nat.beq r16 4 || Nat.beq r16 9) &&
    (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
     Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
     Nat.beq r17 16) &&
    (Nat.beq r19 0 || Nat.beq r19 1 || Nat.beq r19 4 || Nat.beq r19 5 ||
     Nat.beq r19 6 || Nat.beq r19 7 || Nat.beq r19 9 || Nat.beq r19 11 ||
     Nat.beq r19 16 || Nat.beq r19 17)
  let noZero : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ g t => !Nat.beq (t % 3) 0 && g (t / 3))
  let checkOne : ℕ → ℕ → ℕ → Bool := fun L0 T0 z =>
    let y2 := z * z
    let half := (T0 - 1) / 2
    Nat.ble T0 y2 || Nat.blt y2 (half + T0 / 3) || !noZero L0 y2 || !okSq (y2 - half)
  let checkPair : ℕ → ℕ → ℕ → Bool := fun h e z =>
    Nat.blt h 6 || (checkOne (2 * h - 1) (e * e / 3) z && checkOne (2 * h) (e * e) z)
  let walk : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
      (fun _ g h d s =>
        let e := 3 * d
        let h1 := h + 1
        let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkPair h1 e z && g h1 e z)
        br s && br (s + d) && br (s + 2 * d))
  let H := (L + 1) / 2
  have hH6 : 6 ≤ H := by dsimp [H]; omega
  have hH_le : H ≤ depth + 3 := by dsimp [H]; omega
  have hL_le_2H : L ≤ 2 * H := by dsimp [H]; omega
  have hy_lt_H : y < 3 ^ H := by
    by_contra hge
    have hsq : 3 ^ (2 * H) ≤ y ^ 2 := by
      have := Nat.pow_le_pow_left (show 3 ^ H ≤ y by omega) 2
      rwa [← pow_mul, mul_comm H 2] at this
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hL_le_2H
    omega
  have hcheckOne_false : checkOne L (3 ^ L) y = false := by
    dsimp only [checkOne]
    rw [show y * y = y ^ 2 by ring]
    have h1 : Nat.ble (3 ^ L) (y ^ 2) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; omega
    have h3L_odd : 3 ^ L % 2 = 1 := by
      have hpow2 : ∀ k, 3 ^ k % 2 = 1 := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      exact hpow2 L
    have hhalf : 2 * ((3 ^ L - 1) / 2) = 3 ^ L - 1 := by
      have hge1 : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
      omega
    have hdiv3 : 3 ^ L / 3 = 3 ^ (L - 1) := by
      have hL1 : 3 ^ L = 3 ^ (L - 1) * 3 := by rw [← pow_succ, show L - 1 + 1 = L by omega]
      rw [hL1, Nat.mul_div_cancel _ (by decide : 0 < 3)]
    have hsub_x2 : y ^ 2 - (3 ^ L - 1) / 2 = x ^ 2 := by
      have hge1 : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
      omega
    have h2 : Nat.blt (y ^ 2) ((3 ^ L - 1) / 2 + 3 ^ L / 3) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h
      rw [hdiv3] at h; omega
    have h3 : noZero L (y ^ 2) = true := noZero_sound hy_dense
    have h4 : okSq (y ^ 2 - (3 ^ L - 1) / 2) = true := by
      rw [hsub_x2]
      dsimp only [okSq]
      rw [ok_sq_mod5 x, ok_sq_mod7 x, ok_sq_mod11 x, ok_sq_mod13 x, ok_sq_mod16 x,
        ok_sq_mod17 x, ok_sq_mod19 x]
      rfl
    simp [h1, h2, h3, h4]
  have hcheckPair_false : checkPair H (3 ^ H) y = false := by
    dsimp only [checkPair]
    have hlt6 : Nat.blt H 6 = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; omega
    rw [hlt6, Bool.false_or]
    have hsqH : 3 ^ H * 3 ^ H = 3 ^ (2 * H) := by rw [← pow_add, two_mul]
    rw [hsqH]
    rcases (show L = 2 * H - 1 ∨ L = 2 * H by dsimp [H]; omega) with hL_eq | hL_eq
    · have hdiv3 : 3 ^ (2 * H) / 3 = 3 ^ L := by
        rw [show 2 * H = L + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 3)]
      rw [← hL_eq, hdiv3, hcheckOne_false, Bool.false_and]
    · rw [← hL_eq, hcheckOne_false, Bool.and_false]
  have hwalk : ∀ steps h, h < H → H ≤ h + steps →
      walk steps h (3 ^ h) (y % 3 ^ h) = true → checkPair H (3 ^ H) y = true := by
    intro steps
    induction steps with
    | zero => intro h hh hle _; omega
    | succ steps ih =>
      intro h hh hle hw
      let d := 3 ^ h
      let e := 3 * d
      let s := y % e
      change ((Nat.beq ((y % d) * (y % d) / d % 3) 0 || (checkPair (h + 1) e (y % d) && walk steps (h + 1) e (y % d))) &&
              (Nat.beq ((y % d + d) * (y % d + d) / d % 3) 0 || (checkPair (h + 1) e (y % d + d) && walk steps (h + 1) e (y % d + d))) &&
              (Nat.beq ((y % d + 2 * d) * (y % d + 2 * d) / d % 3) 0 || (checkPair (h + 1) e (y % d + 2 * d) && walk steps (h + 1) e (y % d + 2 * d)))) = true at hw
      rw [Bool.and_eq_true, Bool.and_eq_true] at hw
      have hs : (Nat.beq (s * s / d % 3) 0 || (checkPair (h + 1) e s && walk steps (h + 1) e s)) = true := by
        rcases child_mod y d (by dsimp [d]; positivity) with hc | hc | hc
        · dsimp only [s, e]; rw [hc]; exact hw.1.1
        · dsimp only [s, e]; rw [hc]; exact hw.1.2
        · dsimp only [s, e]; rw [hc]; exact hw.2
      rw [Bool.or_eq_true] at hs
      have hss_nz : s * s / d % 3 ≠ 0 := by
        have hmod_eq : s * s % e = y ^ 2 % e := by
          rw [sq]; exact (Nat.mod_modEq y e).mul (Nat.mod_modEq y e)
        have h1 : s * s / d % 3 = s * s % e / d := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        have h2 : y ^ 2 % e / d = y ^ 2 / d % 3 := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        rw [h1, hmod_eq, h2]
        have hdn := hy_dense h (by omega)
        dsimp only [d]; omega
      have hnext : (checkPair (h + 1) e s && walk steps (h + 1) e s) = true := hs.resolve_left (by
        intro h0; rw [Nat.beq_eq] at h0; exact hss_nz h0)
      rw [Bool.and_eq_true] at hnext
      have he_pow : e = 3 ^ (h + 1) := (pow_succ' 3 h).symm
      by_cases hhit : h + 1 = H
      · have hs_eq : s = y := by
          dsimp only [s]; rw [he_pow, hhit]; exact Nat.mod_eq_of_lt hy_lt_H
        rw [hhit, he_pow, hhit, hs_eq] at hnext
        exact hnext.1
      · have hw_next : walk steps (h + 1) (3 ^ (h + 1)) (y % 3 ^ (h + 1)) = true := by
          dsimp only [s] at hnext; rw [he_pow] at hnext; exact hnext.2
        exact ih (h + 1) (by omega) (by omega) hw_next
  change walk depth 3 27 r0 = true at hpass
  have hstart : walk depth 3 (3 ^ 3) (y % 3 ^ 3) = true := by
    rw [show (3 ^ 3 : ℕ) = 27 by decide, hr0]; exact hpass
  have htrue := hwalk depth 3 (by omega) (by omega) hstart
  rw [hcheckPair_false] at htrue
  exact Bool.false_ne_true htrue

private theorem kernel_r2_small (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let okSq : ℕ → Bool := fun z =>
        let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
        let r16 := z % 16; let r17 := z % 17; let r19 := z % 19
        (Nat.beq r5 0 || Nat.beq r5 1 || Nat.beq r5 4) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 4 ||
         Nat.beq r11 5 || Nat.beq r11 9) &&
        (Nat.beq r13 0 || Nat.beq r13 1 || Nat.beq r13 3 || Nat.beq r13 4 ||
         Nat.beq r13 9 || Nat.beq r13 10 || Nat.beq r13 12) &&
        (Nat.beq r16 0 || Nat.beq r16 1 || Nat.beq r16 4 || Nat.beq r16 9) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 1 || Nat.beq r19 4 || Nat.beq r19 5 ||
         Nat.beq r19 6 || Nat.beq r19 7 || Nat.beq r19 9 || Nat.beq r19 11 ||
         Nat.beq r19 16 || Nat.beq r19 17)
      let noZero : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g t => !Nat.beq (t % 3) 0 && g (t / 3))
      let checkOne : ℕ → ℕ → ℕ → Bool := fun L0 T0 z =>
        let y2 := z * z
        let half := (T0 - 1) / 2
        Nat.ble T0 y2 || Nat.blt y2 (half + T0 / 3) || !noZero L0 y2 || !okSq (y2 - half)
      let checkPair : ℕ → ℕ → ℕ → Bool := fun h e z =>
        Nat.blt h 6 || (checkOne (2 * h - 1) (e * e / 3) z && checkOne (2 * h) (e * e) z)
      let walk : ℕ → ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
          (fun _ g h d s =>
            let e := 3 * d
            let h1 := h + 1
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkPair h1 e z && g h1 e z)
            br s && br (s + d) && br (s + 2 * d))
      walk d0 3 27 r) :
    F 9 7 = true ∧ F 9 11 = true ∧ F 9 16 = true ∧ F 9 20 = true := by
  subst hF; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Unbounded-length sharp 4-block root-support law (`14 * L ≤ 13 * (t_y + 1)^2 + 238`) -/

private lemma card_wt_zero (x : ℕ) :
    ((Finset.range 0).filter fun i => x / 3 ^ i % 3 ≠ 0).card = 0 := by simp

private lemma card_wt_succ (n x : ℕ) :
    ((Finset.range (n + 1)).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
      (if x % 3 = 0 then 0 else 1) +
        ((Finset.range n).filter fun i => (x / 3) / 3 ^ i % 3 ≠ 0).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
  by_cases h0 : x % 3 = 0
  · simp [h0]
  · simp [h0, add_comm]

private lemma wt_zero_val (n : ℕ) :
    ((Finset.range n).filter fun i => 0 / 3 ^ i % 3 ≠ 0).card = 0 := by simp

private lemma wt_le_len (n x : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

private lemma wt_add (n a b : ℕ) :
    ((Finset.range n).filter fun i => (a + b) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => a / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range n).filter fun i => b / 3 ^ i % 3 ≠ 0).card := by
  have hcarry : ∀ m a b c, c ≤ 1 →
      ((Finset.range m).filter fun i => (a + b + c) / 3 ^ i % 3 ≠ 0).card ≤
        ((Finset.range m).filter fun i => a / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range m).filter fun i => b / 3 ^ i % 3 ≠ 0).card + c := by
    intro m
    induction m with
    | zero => intro a b c _; simp
    | succ m ih =>
      intro a b c hc
      rw [card_wt_succ, card_wt_succ, card_wt_succ]
      have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
      have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
      have hdiv : (a + b + c) / 3 = a / 3 + b / 3 + (a % 3 + b % 3 + c) / 3 := by omega
      have hmod : (a + b + c) % 3 = (a % 3 + b % 3 + c) % 3 := by omega
      have hc' : (a % 3 + b % 3 + c) / 3 ≤ 1 := by omega
      have hstep := ih (a / 3) (b / 3) ((a % 3 + b % 3 + c) / 3) hc'
      rw [hdiv, hmod]
      have hbit : (if (a % 3 + b % 3 + c) % 3 = 0 then 0 else 1) +
          (a % 3 + b % 3 + c) / 3 ≤
          (if a % 3 = 0 then 0 else 1) + (if b % 3 = 0 then 0 else 1) + c := by
        split_ifs <;> omega
      omega
  simpa using hcarry n a b 0 (Nat.zero_le 1)

private lemma wt_split (k n x : ℕ) :
    ((Finset.range (k + n)).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range n).filter fun i => (x / 3 ^ k) / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, card_wt_succ, card_wt_succ, ih (x / 3), Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

private lemma wt_mono {k n : ℕ} (h : k ≤ n) (x : ℕ) :
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wt_split]; exact Nat.le_add_right _ _

private lemma wt_cap {x k : ℕ} (hx : x < 3 ^ k) (n : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤ k := by
  rcases le_total n k with h | h
  · exact (wt_le_len n x).trans h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [wt_split, Nat.div_eq_of_lt hx, wt_zero_val, add_zero]
    exact wt_le_len k x

private lemma wt_shift (k n x : ℕ) :
    ((Finset.range (k + n)).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, card_wt_succ, pow_succ', mul_assoc, Nat.mul_mod_right, if_pos rfl, zero_add,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact ih

private lemma wt_move (k n x : ℕ) :
    ((Finset.range n).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  calc ((Finset.range n).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card
      ≤ ((Finset.range (k + n)).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card :=
        wt_mono (Nat.le_add_left n k) _
    _ = ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := wt_shift k n x

private lemma wt_smallmul {u : ℕ} (hu : u ≤ 4) (n k z : ℕ) (hz : z < 3 ^ k) :
    ((Finset.range n).filter fun i => (u * z) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card := by
  have h1 : ((Finset.range n).filter fun i => z / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card := by
    rcases le_total n k with h | h
    · exact wt_mono h z
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [wt_split, Nat.div_eq_of_lt hz, wt_zero_val, add_zero]
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases hu_cases with rfl | rfl | rfl | rfl | rfl
  · simp
  · simpa using h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  · rw [show 2 * z = z + z by ring]
    exact (wt_add n z z).trans (by omega)
  · have hm := wt_move 1 n z
    have h2 : ((Finset.range n).filter fun i => z / 3 ^ i % 3 ≠ 0).card ≤
        2 * ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card :=
      h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    simpa [pow_one] using hm.trans h2
  · rw [show 4 * z = 3 ^ 1 * z + z by ring]
    have ha := wt_add n (3 ^ 1 * z) z
    have hm := wt_move 1 n z
    omega

private lemma wt_cross (n k l x y : ℕ) (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    ((Finset.range n).filter fun i => (2 * x * y) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
        ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; exact hx
    subst hx0; simp
  | succ k ih =>
    let d := x % 3
    let z := x / 3
    have hx_dec : x = d + 3 * z := by dsimp [d, z]; omega
    have hz : z < 3 ^ k := by dsimp [z]; rw [pow_succ'] at hx; omega
    have hm := ih z hz
    have he : 2 * x * y = (2 * d) * y + 3 ^ 1 * (2 * z * y) := by rw [hx_dec]; ring
    have ha := wt_add n ((2 * d) * y) (3 ^ 1 * (2 * z * y))
    have hshift := wt_move 1 n (2 * z * y)
    rw [he, card_wt_succ]
    change ((Finset.range n).filter fun i => ((2 * d) * y + 3 ^ 1 * (2 * z * y)) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) *
        ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card
    by_cases hd0 : d = 0
    · simp only [hd0, mul_zero, zero_mul, zero_add, ↓reduceIte] at ha ⊢
      exact hshift.trans hm
    · have hsm := wt_smallmul (show 2 * d ≤ 4 by dsimp [d]; omega) n l y hy
      simp only [hd0, ↓reduceIte]
      nlinarith only [ha, hshift, hsm, hm]

private lemma wt_sq (n k x : ℕ) (hx : x < 3 ^ k) :
    ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
        (((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card + 1) := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; exact hx
    subst hx0; simp
  | succ k ih =>
    let d := x % 3
    let z := x / 3
    have hx_dec : x = d + 3 * z := by dsimp [d, z]; omega
    have hz : z < 3 ^ k := by dsimp [z]; rw [pow_succ'] at hx; omega
    have hm := ih z hz
    change ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card *
        (((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1) at hm
    have he : x ^ 2 = d ^ 2 + (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2) := by rw [hx_dec]; ring
    have ha1 := wt_add n (d ^ 2) (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2)
    have ha2 := wt_add n (3 ^ 1 * (2 * d * z)) (3 ^ 2 * z ^ 2)
    have hmv1 := wt_move 1 n (2 * d * z)
    have hmv2 := wt_move 2 n (z ^ 2)
    have hstep : ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        ((Finset.range n).filter fun i => (d ^ 2) / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range n).filter fun i => (2 * d * z) / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card := by
      rw [he]; omega
    rw [card_wt_succ]
    change ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) *
        (((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) + 1)
    by_cases hd0 : d = 0
    · simp only [hd0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, wt_zero_val, zero_add,
        ↓reduceIte] at hstep ⊢
      omega
    · have hd2 : d ^ 2 < 3 ^ 2 := by
        dsimp [d]; have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
        interval_cases (x % 3) <;> decide
      have hcap := wt_cap hd2 n
      have hsm := wt_smallmul (show 2 * d ≤ 4 by dsimp [d]; omega) n k z hz
      simp only [hd0, ↓reduceIte]
      nlinarith only [hstep, hcap, hsm, hm]

private lemma cat_wt {k l x y : ℕ} (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    x + 3 ^ k * y < 3 ^ (k + l) ∧
    ((Finset.range (k + l)).filter fun i => (x + 3 ^ k * y) / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  constructor
  · rw [pow_add]
    calc x + 3 ^ k * y < 3 ^ k + 3 ^ k * y := by omega
      _ = 3 ^ k * (y + 1) := by ring
      _ ≤ 3 ^ k * 3 ^ l := Nat.mul_le_mul_left _ hy
  · rw [wt_split, Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ k), Nat.div_eq_of_lt hx, zero_add]
    congr 1
    have hfilt : (Finset.range k).filter (fun i => (x + 3 ^ k * y) / 3 ^ i % 3 ≠ 0) =
        (Finset.range k).filter (fun i => x / 3 ^ i % 3 ≠ 0) := by
      refine Finset.filter_congr fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have h3k : 3 ^ k = 3 ^ i * (3 * 3 ^ (k - i - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [h3k, mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ i),
        mul_assoc, Nat.add_mul_mod_self_left]
    rw [hfilt]

private lemma cut_wt {k l z : ℕ} (hz : z < 3 ^ (k + l)) :
    ∃ x y, x < 3 ^ k ∧ y < 3 ^ l ∧ z = x + 3 ^ k * y ∧
      ((Finset.range (k + l)).filter fun i => z / 3 ^ i % 3 ≠ 0).card =
        ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  let x := z % 3 ^ k
  let y := z / 3 ^ k
  have hx : x < 3 ^ k := Nat.mod_lt z (by positivity)
  have hy : y < 3 ^ l := by
    dsimp [y]
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ k), ← pow_add, add_comm]
    exact hz
  have heq : z = x + 3 ^ k * y := (Nat.mod_add_div z (3 ^ k)).symm
  exact ⟨x, y, hx, hy, heq, by rw [heq]; exact (cat_wt hx hy).2⟩

private lemma core_opt_sharp {wA wB wC wD t m : ℕ}
    (ht : t = wA + wB + wC + wD)
    (hl_m : m ≤ wA * (wA + 1) + 2 * wA * wB)
    (hr_m : m ≤ wD * (wD + 1) + 2 * wD * wC)
    (hm_m : 3 * m + 2 * wA * wD + 2 * wB * wC ≤ t * (t + 1)) :
    56 * m ≤ 13 * (t + 1) ^ 2 := by
  by_cases hm0 : m = 0
  · rw [hm0]; omega
  · have hopt : 12 * (m : ℤ) * ((t : ℤ) + 1) ^ 2 + 4 * (m : ℤ) ^ 2 ≤
        3 * (((t : ℤ) + 1) ^ 2) ^ 2 := by
      let aZ : ℤ := 2 * wA + 1
      let bZ : ℤ := 2 * wB
      let cZ : ℤ := 2 * wC
      let dZ : ℤ := 2 * wD + 1
      let SZ : ℤ := 2 * (t + 1)
      let MZ : ℤ := 4 * m
      have hSZ : SZ = aZ + bZ + cZ + dZ := by dsimp [SZ, aZ, bZ, cZ, dZ]; omega
      have hlZ : MZ ≤ aZ * (aZ + 2 * bZ) := by
        have : (m : ℤ) ≤ wA * (wA + 1) + 2 * wA * wB := by exact_mod_cast hl_m
        dsimp [MZ, aZ, bZ]; nlinarith
      have hrZ : MZ ≤ dZ * (dZ + 2 * cZ) := by
        have : (m : ℤ) ≤ wD * (wD + 1) + 2 * wD * wC := by exact_mod_cast hr_m
        dsimp [MZ, dZ, cZ]; nlinarith
      have hmZ : 3 * MZ + 2 * aZ * dZ + 2 * bZ * cZ ≤ SZ ^ 2 := by
        have : 3 * (m : ℤ) + 2 * wA * wD + 2 * wB * wC ≤ t * (t + 1) := by exact_mod_cast hm_m
        have hle : (wA : ℤ) + wD ≤ t := by exact_mod_cast (show wA + wD ≤ t by omega)
        dsimp [MZ, SZ, aZ, bZ, cZ, dZ]; nlinarith
      have hprod : MZ ^ 2 ≤ aZ * dZ * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by
        have ha0 : 0 ≤ aZ := by dsimp [aZ]; omega
        have hb0 : 0 ≤ bZ := by dsimp [bZ]; omega
        have hM0 : 0 ≤ MZ := by dsimp [MZ]; omega
        calc MZ ^ 2 = MZ * MZ := sq MZ
          _ ≤ (aZ * (aZ + 2 * bZ)) * (dZ * (dZ + 2 * cZ)) :=
              mul_le_mul hlZ hrZ hM0 (by positivity)
          _ = aZ * dZ * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by ring
      have hamgm : 4 * (6 * aZ * dZ) * (2 * (aZ + 2 * bZ) * (dZ + 2 * cZ)) ≤
          (6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ)) ^ 2 := by
        nlinarith only [sq_nonneg (6 * aZ * dZ - 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ))]
      have hsum : 6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ) ≤
          SZ ^ 2 + 4 * aZ * dZ + 4 * bZ * cZ := by
        rw [hSZ]; nlinarith only [sq_nonneg (aZ + bZ - cZ - dZ)]
      have htop : SZ ^ 2 + 4 * aZ * dZ + 4 * bZ * cZ ≤ 3 * SZ ^ 2 - 6 * MZ := by linarith only [hmZ]
      have hchain : 0 ≤ 6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by
        dsimp [aZ, bZ, cZ, dZ]; positivity
      have hsq := pow_le_pow_left₀ hchain (hsum.trans htop) 2
      have hf : 48 * MZ ^ 2 ≤ (3 * SZ ^ 2 - 6 * MZ) ^ 2 := by nlinarith only [hprod, hamgm, hsq]
      dsimp [MZ, SZ] at hf; nlinarith only [hf]
    by_contra hlt
    have hltZ : (13 * ((t + 1) ^ 2 : ℕ) : ℤ) < 56 * (m : ℤ) := by
      exact_mod_cast (show 13 * (t + 1) ^ 2 < 56 * m by omega)
    have huZ : ((t : ℤ) + 1) ^ 2 = (((t + 1) ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [← huZ] at hltZ
    have hpos : (0 : ℤ) < 13 * ((t : ℤ) + 1) ^ 2 + 4 * m := by positivity
    have hneg : 3 * (13 * ((t : ℤ) + 1) ^ 2 - 56 * m) * (13 * ((t : ℤ) + 1) ^ 2 + 4 * m) < 0 := by
      nlinarith only [hltZ, hpos]
    have hid : 169 * (3 * (((t : ℤ) + 1) ^ 2) ^ 2 - 12 * m * ((t : ℤ) + 1) ^ 2 - 4 * m ^ 2) +
        4 * m ^ 2 =
        3 * (13 * ((t : ℤ) + 1) ^ 2 - 56 * m) * (13 * ((t : ℤ) + 1) ^ 2 + 4 * m) := by ring
    nlinarith only [hopt, hneg, hid, sq_nonneg (m : ℤ)]

private lemma dense_four_sharp {L y : ℕ} (hy : y ^ 2 < 3 ^ L)
    (hw : ∀ j < L, 1 ≤ y ^ 2 / 3 ^ j % 3) :
    14 * L ≤ 13 * (((Finset.range ((L + 1) / 2)).filter fun i => y / 3 ^ i % 3 ≠ 0).card + 1) ^ 2 + 238 := by
  have hwt_y2 : ((Finset.range L).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card = L := by
    have hfilt : (Finset.range L).filter (fun i => y ^ 2 / 3 ^ i % 3 ≠ 0) = Finset.range L := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi; have := hw i hi; omega
    rw [hfilt, Finset.card_range]
  let H := (L + 1) / 2
  let k := H / 4
  have hl : L ≤ 2 * H := by omega
  have hb : y < 3 ^ H := by
    by_contra hh
    have hs := Nat.pow_le_pow_left (show 3 ^ H ≤ y by omega) 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl
    omega
  let l := H - 3 * k
  have hkl : k ≤ l := by omega
  have hh : H = (k + k + l) + k := by omega
  obtain ⟨R, D, hR, hD, eR, wR⟩ := cut_wt (k := k + k + l) (l := k) (z := y) (by rwa [← hh])
  obtain ⟨U, C, hU, hC, eU, wU⟩ := cut_wt hR
  obtain ⟨A, B, hA, hB, eV, wV⟩ := cut_wt hU
  let wA := ((Finset.range k).filter fun i => A / 3 ^ i % 3 ≠ 0).card
  let wB := ((Finset.range k).filter fun i => B / 3 ^ i % 3 ≠ 0).card
  let wC := ((Finset.range l).filter fun i => C / 3 ^ i % 3 ≠ 0).card
  let wD := ((Finset.range k).filter fun i => D / 3 ^ i % 3 ≠ 0).card
  let t := ((Finset.range H).filter fun i => y / 3 ^ i % 3 ≠ 0).card
  have ht_eq : t = wA + wB + wC + wD := by
    dsimp only [t, wA, wB, wC, wD]; rw [hh, wR, wU, wV]
  have hW : L ≤ ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card := by
    rw [← hwt_y2]; exact wt_mono hl (y ^ 2)
  have hlower :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card + 2 * k ≤
      2 * H + wA * (wA + 1) + 2 * wA * wB := by
    let z := C + 3 ^ l * D
    let v := B ^ 2 + 2 * (A + 3 ^ k * B) * z + 3 ^ (2 * k) * z ^ 2
    have hy_eq : y = A + 3 ^ k * B + 3 ^ (2 * k) * z := by
      dsimp only [z]; rw [eR, eU, eV, show 2 * k = k + k by omega, pow_add (3 : ℕ) (k + k) l]; ring
    have eq : y ^ 2 = A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * v := by
      rw [hy_eq]; dsimp only [v]; rw [mul_comm 2 k, pow_mul]; ring
    have hu : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * v) / 3 ^ i % 3 ≠ 0).card ≤
        2 * H - 2 * k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ 2 * H by omega)
      rw [hm, wt_shift, Nat.add_sub_cancel_left]; exact wt_le_len _ _
    rw [eq]
    have h1 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * v)
    have h2 := wt_add (2 * H) (A ^ 2) (3 ^ k * (2 * A * B))
    have h3 : ((Finset.range (2 * H)).filter fun i => (A ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wA * (wA + 1) := wt_sq (2 * H) k A hA
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ k * (2 * A * B)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wA * wB := (wt_move k (2 * H) _).trans (wt_cross (2 * H) k k A B hA hB)
    omega
  have hupper :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card + 2 * k ≤
      2 * H + 1 + wD * (wD + 1) + 2 * wD * wC := by
    let s := 2 * k + l
    have hU2 : U < 3 ^ (2 * k) := by rwa [two_mul]
    have hr : U + 3 ^ (2 * k) * C < 3 ^ s := (cat_wt hU2 hC).1
    have hud : D * U < 3 ^ s := by
      have h1 := Nat.mul_lt_mul_of_lt_of_lt hD hU2
      rw [← pow_add] at h1
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega))
    let z := (U + 3 ^ (2 * k) * C) ^ 2 + 2 * 3 ^ s * (D * U)
    have hz : z < 3 ^ (2 * s + 1) := by
      rw [pow_succ, mul_comm 2 s, pow_mul]
      dsimp only [z]
      nlinarith only [Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0),
        Nat.mul_lt_mul_of_pos_left hud (show 0 < 3 ^ s by positivity)]
    have hy_eq : y = U + 3 ^ (2 * k) * C + 3 ^ s * D := by
      dsimp only [s]; rw [eR, eU, two_mul]
    have eq : y ^ 2 = z + (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C)) := by
      rw [hy_eq, pow_add, mul_comm 2 s, pow_mul (3 : ℕ) s 2]; dsimp only [z]; ring
    rw [eq]
    have h1 := wt_add (2 * H) z (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C))
    have h2 := wt_add (2 * H) (3 ^ (2 * s) * D ^ 2) (3 ^ (s + 2 * k) * (2 * D * C))
    have h3 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wD * (wD + 1) := (wt_move (2 * s) (2 * H) _).trans (wt_sq (2 * H) k D hD)
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + 2 * k) * (2 * D * C)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wD * wC := (wt_move (s + 2 * k) (2 * H) _).trans (wt_cross (2 * H) k l D C hD hC)
    have h5 := wt_cap hz (2 * H)
    dsimp only [s] at h5; omega
  have hmid :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card +
        2 * wA * wD + 2 * wB * wC ≤
      2 * k + (l - k) + 2 + t * (t + 1) := by
    let r := l - k
    let s := 2 * k + l
    have hs : s = 3 * k + r := by dsimp [s, r]; omega
    let mid := 3 ^ r * (2 * A * D) + 2 * B * C
    have hmid_lt : mid < 3 ^ (2 * k + r + 2) := by
      have h1 : A * D < 3 ^ (2 * k) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hA hD
      have h2 : B * C < 3 ^ (2 * k + r) := by
        rw [show 2 * k + r = k + l by dsimp [r]; omega, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hB hC
      have h3 : 3 ^ r * (2 * A * D) < 2 * 3 ^ (2 * k + r) := by
        have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 2))
          (by positivity : 0 < 3 ^ r)
        rw [show 3 ^ r * (2 * (A * D)) = 3 ^ r * (2 * A * D) by ring,
          show 3 ^ r * (2 * 3 ^ (2 * k)) = 2 * 3 ^ (2 * k + r) by rw [pow_add]; ring] at this
        exact this
      have h4 : 3 ^ (2 * k + r + 2) = 9 * 3 ^ (2 * k + r) := by rw [pow_add]; ring
      have hp0 : 0 < 3 ^ (2 * k + r) := by positivity
      dsimp only [mid]; linarith only [h2, h3, h4, hp0]
    have hy_eq : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ s * D := by
      dsimp only [s]; rw [eR, eU, eV, two_mul]
    have hpow1 : 3 ^ s = 3 ^ (3 * k) * 3 ^ r := by rw [hs, pow_add]
    have hpow2 : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
    have hpow3 : 3 ^ (3 * k) = 3 ^ k * 3 ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have hpow4 : 3 ^ (2 * k + 2 * k) = 3 ^ (2 * k) * 3 ^ (2 * k) := pow_add 3 (2 * k) (2 * k)
    have hpow5 : 3 ^ (s + k) = 3 ^ s * 3 ^ k := pow_add 3 s k
    have hpow6 : 3 ^ (s + 2 * k) = 3 ^ s * 3 ^ (2 * k) := pow_add 3 s (2 * k)
    have hpow7 : 3 ^ (2 * s) = 3 ^ s * 3 ^ s := by rw [two_mul, pow_add]
    have eq : y ^ 2 =
        A ^ 2 + 3 ^ k * (2 * A * B) +
        3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) +
        3 ^ (3 * k) * mid +
        3 ^ (2 * k + 2 * k) * C ^ 2 +
        3 ^ (s + k) * (2 * B * D) +
        3 ^ (s + 2 * k) * (2 * C * D) +
        3 ^ (2 * s) * D ^ 2 := by
      rw [hy_eq]; dsimp only [mid]
      rw [hpow7, hpow6, hpow5, hpow4, hpow1, hpow3, hpow2]; ring
    rw [eq]
    have ha1 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2 + 3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D)) (3 ^ (2 * s) * D ^ 2)
    have ha2 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2 + 3 ^ (s + k) * (2 * B * D)) (3 ^ (s + 2 * k) * (2 * C * D))
    have ha3 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2) (3 ^ (s + k) * (2 * B * D))
    have ha4 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid) (3 ^ (2 * k + 2 * k) * C ^ 2)
    have ha5 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C)) (3 ^ (3 * k) * mid)
    have ha6 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2) (3 ^ (2 * k) * (2 * A * C))
    have ha7 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * B ^ 2)
    have ha8 := wt_add (2 * H) (A ^ 2) (3 ^ k * (2 * A * B))
    have h1 : ((Finset.range (2 * H)).filter fun i => (A ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wA * (wA + 1) :=
      wt_sq (2 * H) k A hA
    have h2 : ((Finset.range (2 * H)).filter fun i => (3 ^ k * (2 * A * B)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wA * wB :=
      (wt_move k (2 * H) _).trans (wt_cross (2 * H) k k A B hA hB)
    have h3 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * B ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wB * (wB + 1) :=
      (wt_move (2 * k) (2 * H) _).trans (wt_sq (2 * H) k B hB)
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * (2 * A * C)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wA * wC :=
      (wt_move (2 * k) (2 * H) _).trans (wt_cross (2 * H) k l A C hA hC)
    have h5 : ((Finset.range (2 * H)).filter fun i => (3 ^ (3 * k) * mid) / 3 ^ i % 3 ≠ 0).card ≤ 2 * k + r + 2 :=
      (wt_move (3 * k) (2 * H) _).trans (wt_cap hmid_lt (2 * H))
    have h6 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k + 2 * k) * C ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wC * (wC + 1) :=
      (wt_move (2 * k + 2 * k) (2 * H) _).trans (wt_sq (2 * H) l C hC)
    have h7 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + k) * (2 * B * D)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wB * wD :=
      (wt_move (s + k) (2 * H) _).trans (wt_cross (2 * H) k k B D hB hD)
    have h8 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + 2 * k) * (2 * C * D)) / 3 ^ i % 3 ≠ 0).card ≤ 2 * wC * wD :=
      (wt_move (s + 2 * k) (2 * H) _).trans (wt_cross (2 * H) l k C D hC hD)
    have h9 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤ wD * (wD + 1) :=
      (wt_move (2 * s) (2 * H) _).trans (wt_sq (2 * H) k D hD)
    have hident : wA * (wA + 1) + 2 * wA * wB + wB * (wB + 1) + 2 * wA * wC +
        wC * (wC + 1) + 2 * wB * wD + 2 * wC * wD + wD * (wD + 1) +
        (2 * wA * wD + 2 * wB * wC) = t * (t + 1) := by
      rw [ht_eq]; ring
    have hsum_all : ((Finset.range (2 * H)).filter fun i => (A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * B ^ 2 + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (3 * k) * mid + 3 ^ (2 * k + 2 * k) * C ^ 2 + 3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D) + 3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wA * (wA + 1) + 2 * wA * wB + wB * (wB + 1) + 2 * wA * wC + (2 * k + r + 2) +
        wC * (wC + 1) + 2 * wB * wD + 2 * wC * wD + wD * (wD + 1) := by
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    dsimp only [r] at hsum_all
    linarith only [hsum_all, hident]
  let m := L + 2 * k - (2 * H + 2)
  have hcore : 56 * m ≤ 13 * (t + 1) ^ 2 := by
    by_cases hm0 : m = 0
    · rw [hm0]; omega
    · exact core_opt_sharp ht_eq (by omega) (by omega) (by omega)
  have hd : L ≤ 4 * m + 17 := by dsimp only [m, k, H]; omega
  dsimp only [t, H] at hcore
  nlinarith only [hcore, hd]

/-! ### Target hypotheses and main reduction theorem -/

/-- Odd-length long primitive branch (`L = 2 * n + 1 ≥ 25`, `12 ≤ n`):
exact Diophantine identity, modular locks `3 ∣ x` and `y % 27 ∈ {7, 11, 16, 20}`,
opposite parity `x % 2 ≠ y % 2`, arithmetic primitivity, and sharp 4-block support bound. -/
def H1 : Prop :=
  ∀ n x y : ℕ,
    let L := 2 * n + 1
    let T := 3 ^ L
    let t := ((Finset.range (n + 1)).filter fun i => y / 3 ^ i % 3 ≠ 0).card
    12 ≤ n → 25 ≤ L →
    2 * y ^ 2 + 1 = 2 * x ^ 2 + T →
    2 * (y - x) * (y + x) + 1 = T → x < y →
    3 ^ (L - 1) ≤ x ^ 2 → 2 * x ^ 2 + 1 ≤ T → y ^ 2 < T →
    (∀ i : ℕ, x ^ 2 / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, j < L → 1 ≤ y ^ 2 / 3 ^ j % 3) →
    3 ∣ x → 9 ∣ x ^ 2 → y ^ 2 % 9 = 4 → x % 2 ≠ y % 2 →
    (y % 27 = 7 ∨ y % 27 = 11 ∨ y % 27 = 16 ∨ y % 27 = 20) →
    (∀ p m q : ℕ, p.Prime → L = p * m → (3 ^ m - 1) * x ^ 2 = q * (T - 1) → False) →
    14 * L ≤ 13 * (t + 1) ^ 2 + 238 →
    False

/-- Even-length long primitive branch (`L = 2 * n ≥ 26`, `13 ≤ n`):
exact Diophantine identity, modular locks `3 ∣ x` and `y % 27 ∈ {7, 11, 16, 20}`,
matching parity `x % 2 = y % 2` with `4 ∣ (y - x) * (y + x)`, arithmetic primitivity
including `¬ (3^n + 1 ∣ x^2)`, and sharp 4-block support bound. -/
def H2 : Prop :=
  ∀ n x y : ℕ,
    let L := 2 * n
    let T := 3 ^ L
    let t := ((Finset.range n).filter fun i => y / 3 ^ i % 3 ≠ 0).card
    13 ≤ n → 26 ≤ L →
    2 * y ^ 2 + 1 = 2 * x ^ 2 + T →
    2 * (y - x) * (y + x) + 1 = T → x < y →
    3 ^ (L - 1) ≤ x ^ 2 → 2 * x ^ 2 + 1 ≤ T → y ^ 2 < T →
    (∀ i : ℕ, x ^ 2 / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, j < L → 1 ≤ y ^ 2 / 3 ^ j % 3) →
    3 ∣ x → 9 ∣ x ^ 2 → y ^ 2 % 9 = 4 → x % 2 = y % 2 → 4 ∣ (y - x) * (y + x) →
    (y % 27 = 7 ∨ y % 27 = 11 ∨ y % 27 = 16 ∨ y % 27 = 20) →
    ¬ (3 ^ n + 1 ∣ x ^ 2) →
    (∀ p m q : ℕ, p.Prime → L = p * m → (3 ^ m - 1) * x ^ 2 = q * (T - 1) → False) →
    14 * L ≤ 13 * (t + 1) ^ 2 + 238 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a402459_R2_H1_R1.H2 := by
  intro h1 h2 w h10 hlast hdig hprim hx_sq hy_sq
  rcases hx_sq with ⟨x, hx_eq⟩
  rcases hy_sq with ⟨y, hy_eq⟩
  have hx2 : Nat.ofDigits 3 w = x ^ 2 := by rw [hx_eq, sq]
  have hy2 : Nat.ofDigits 3 (w.map (· + 1)) = y ^ 2 := by rw [hy_eq, sq]
  set L := w.length
  have hshift : 2 * y ^ 2 + 1 = 2 * x ^ 2 + 3 ^ L := by
    rw [← hx2, ← hy2]; exact ofDigits_map_succ w
  have hx_lt_y : x < y := by
    have hT_ge : 2 ≤ 3 ^ L := by
      calc 2 ≤ 3 ^ 1 := by decide
        _ ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith only [hshift, hT_ge]
  have hfac : 2 * (y - x) * (y + x) + 1 = 3 ^ L := by
    have hdiff : (y - x) * (y + x) + x ^ 2 = y ^ 2 := by zify [show x ≤ y by omega]; ring
    nlinarith only [hshift, hdiff]
  have hx_lo : 3 ^ (L - 1) ≤ x ^ 2 := by rw [← hx2]; exact ofDigits_ge_last hlast
  have hx_hi : 2 * x ^ 2 + 1 ≤ 3 ^ L := by rw [← hx2]; exact ofDigits_le_rep hdig
  have hy_lt : y ^ 2 < 3 ^ L := by
    rw [← hy2]
    have hmap_len : (w.map (· + 1)).length = L := List.length_map _
    rw [← hmap_len]
    exact ofDigits_lt (fun d hd => by
      simp only [List.mem_map] at hd
      rcases hd with ⟨a, ha, rfl⟩
      have := hdig a ha; omega)
  have hx_trit : ∀ i : ℕ, x ^ 2 / 3 ^ i % 3 ≤ 1 := by rw [← hx2]; exact ofDigits_trit_le1 hdig
  have hy_dense : ∀ j < L, 1 ≤ y ^ 2 / 3 ^ j % 3 := by rw [← hy2]; exact ofDigits_map_trit_ge1 hdig
  obtain ⟨hx3, hx9, hy9, hy27⟩ := mod_locks (by omega) hshift hx_trit
  have hL25 : 25 ≤ L := by
    by_contra hlt
    have hrun : ∀ F : ℕ → ℕ → Bool,
        (F = fun d0 r =>
          let okSq : ℕ → Bool := fun z =>
            let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
            let r16 := z % 16; let r17 := z % 17; let r19 := z % 19
            (Nat.beq r5 0 || Nat.beq r5 1 || Nat.beq r5 4) &&
            (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
            (Nat.beq r11 0 || Nat.beq r11 1 || Nat.beq r11 3 || Nat.beq r11 4 ||
             Nat.beq r11 5 || Nat.beq r11 9) &&
            (Nat.beq r13 0 || Nat.beq r13 1 || Nat.beq r13 3 || Nat.beq r13 4 ||
             Nat.beq r13 9 || Nat.beq r13 10 || Nat.beq r13 12) &&
            (Nat.beq r16 0 || Nat.beq r16 1 || Nat.beq r16 4 || Nat.beq r16 9) &&
            (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
             Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
             Nat.beq r17 16) &&
            (Nat.beq r19 0 || Nat.beq r19 1 || Nat.beq r19 4 || Nat.beq r19 5 ||
             Nat.beq r19 6 || Nat.beq r19 7 || Nat.beq r19 9 || Nat.beq r19 11 ||
             Nat.beq r19 16 || Nat.beq r19 17)
          let noZero : ℕ → ℕ → Bool :=
            Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
              (fun _ g t => !Nat.beq (t % 3) 0 && g (t / 3))
          let checkOne : ℕ → ℕ → ℕ → Bool := fun L0 T0 z =>
            let y2 := z * z
            let half := (T0 - 1) / 2
            Nat.ble T0 y2 || Nat.blt y2 (half + T0 / 3) || !noZero L0 y2 || !okSq (y2 - half)
          let checkPair : ℕ → ℕ → ℕ → Bool := fun h e z =>
            Nat.blt h 6 || (checkOne (2 * h - 1) (e * e / 3) z && checkOne (2 * h) (e * e) z)
          let walk : ℕ → ℕ → ℕ → ℕ → Bool :=
            Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
              (fun _ g h d s =>
                let e := 3 * d
                let h1 := h + 1
                let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkPair h1 e z && g h1 e z)
                br s && br (s + d) && br (s + 2 * d))
          walk d0 3 27 r) →
        False := by
      intro F hF
      have hk := kernel_r2_small F hF
      rcases hy27 with hr | hr | hr | hr
      · exact walk_y_sound (depth := 9) (by omega) (by omega) hshift hx_lo hy_lt hy_dense hr F hF hk.1
      · exact walk_y_sound (depth := 9) (by omega) (by omega) hshift hx_lo hy_lt hy_dense hr F hF hk.2.1
      · exact walk_y_sound (depth := 9) (by omega) (by omega) hshift hx_lo hy_lt hy_dense hr F hF hk.2.2.1
      · exact walk_y_sound (depth := 9) (by omega) (by omega) hshift hx_lo hy_lt hy_dense hr F hF hk.2.2.2
    exact hrun _ rfl
  have hprim_arith : ∀ p m q : ℕ, p.Prime → L = p * m →
      (3 ^ m - 1) * x ^ 2 = q * (3 ^ L - 1) → False := by
    intro p m q hp hlen hrep
    rw [← hx2] at hrep
    exact prim_not_repunit h10 hdig hprim hp hlen hrep
  have hfour := dense_four_sharp hy_lt hy_dense
  rcases Nat.even_or_odd L with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hL_eq : L = 2 * n := by omega
    have hT8 : 3 ^ L % 8 = 1 := by
      rw [hL_eq, pow_mul, Nat.pow_mod]
      have : (3 ^ 2) % 8 = 1 := by decide
      rw [this, one_pow]; decide
    have hfac' : 2 * ((y - x) * (y + x)) + 1 = 3 ^ L := by linarith only [hfac]
    have h4prod : 4 ∣ (y - x) * (y + x) := by omega
    have hpar : x % 2 = y % 2 := by
      have : ((y - x) * (y + x)) % 2 = 0 := by omega
      have hsub : (y - x) % 2 = (y + x) % 2 := by omega
      by_contra hne
      have ho1 : (y - x) % 2 = 1 := by omega
      have ho2 : (y + x) % 2 = 1 := by omega
      have hmul : ((y - x) * (y + x)) % 2 = 1 := by rw [Nat.mul_mod, ho1, ho2]
      omega
    have hndvd : ¬ (3 ^ n + 1 ∣ x ^ 2) := by
      rintro ⟨q, hq⟩
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      have h2 : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
      have hdiff : (3 ^ n - 1) * (3 ^ n + 1) = 3 ^ L - 1 := by
        zify [h1, h2]
        rw [hL_eq, show (3 : ℤ) ^ (2 * n) = (3 : ℤ) ^ n * (3 : ℤ) ^ n by rw [two_mul, pow_add]]
        ring
      have hrep : (3 ^ n - 1) * x ^ 2 = q * (3 ^ L - 1) := by
        rw [hq, ← hdiff]; ring
      exact hprim_arith 2 n q (by decide) hL_eq hrep
    have hH_eq : (L + 1) / 2 = n := by omega
    rw [hH_eq] at hfour
    exact h2 n x y (by omega) (by omega) (hL_eq ▸ hshift) (hL_eq ▸ hfac) hx_lt_y
      (hL_eq ▸ hx_lo) (hL_eq ▸ hx_hi) (hL_eq ▸ hy_lt) hx_trit (hL_eq ▸ hy_dense)
      hx3 hx9 hy9 hpar h4prod hy27 hndvd (hL_eq ▸ hprim_arith) (hL_eq ▸ hfour)
  · have hT4 : 3 ^ L % 4 = 3 := by
      rw [hn, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      have : (3 ^ 2) % 4 = 1 := by decide
      rw [this, one_pow]; decide
    have hpar : x % 2 ≠ y % 2 := by
      intro hsame
      have h2 : 2 ∣ y - x := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨k, hk⟩ := h2
      rw [hk, show 2 * (2 * k) * (y + x) + 1 = 4 * (k * (y + x)) + 1 by ring] at hfac
      omega
    have hH_eq : (L + 1) / 2 = n + 1 := by omega
    rw [hH_eq] at hfour
    exact h1 n x y (by omega) (by omega) (hn ▸ hshift) (hn ▸ hfac) hx_lt_y
      (hn ▸ hx_lo) (hn ▸ hx_hi) (hn ▸ hy_lt) hx_trit (hn ▸ hy_dense)
      hx3 hx9 hy9 hpar hy27 (hn ▸ hprim_arith) (hn ▸ hfour)

end OMA.R_oeis_a402459_R2_H1_R1_H2_R1
