import OMAReductions.R_oeis_a360822_R2

/-!
# Certification of A360822 Terms up to One Billion

We certify that every positive integer `n ≤ 10^9` whose square has at most two
decimal digits below `8` belongs to the 72-element table.

For `31623 ≤ n < 10^9` (`n^2 ≥ 10^9`), splitting the decimal digits of `n^2` at `10^9`
gives `smallCount (n^2) = lowSmall 9 (n^2) + smallCount (n^2 / 10^9) ≤ 2`. By
pigeonhole, either:
- `lowSmall 9 (n^2) ≤ 1`, restricting `n < 10^9` to an incremental suffix tree of
  `18,432` leaves certified across small mod-10 / mod-100 / mod-1000 branches, or
- `smallCount (n^2 / 10^9) = 0`, so every decimal digit of `P = n^2 / 10^9` is `8`
  or `9` (`1,022` prefixes across lengths `1..9`), whose integer square-root brackets
  `[lo, hi]` (`lo^2 ≤ P·10^9`, `(P+1)·10^9 ≤ hi^2`) are checked directly without
  invoking `Nat.sqrt` in the kernel.

The range `1000 ≤ n < 31623` uses the same split at `10^5`, and `1 ≤ n < 1000` is
checked directly.
-/

namespace OeisA360822H1

open OMA.S_oeis_a360822

private def listed : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 22, 23, 27, 28, 29, 30, 31, 33,
   43, 53, 63, 67, 77, 83, 91, 93, 94, 97, 99, 141, 167, 173, 197, 283, 293,
   297, 298, 303, 313, 314, 316, 447, 583, 707, 767, 833, 836, 917, 943, 947,
   1378, 2917, 2983, 3033, 5467, 9417, 9433, 29983, 31367, 94863, 141067,
   298327, 299833, 314641, 316053, 3160583, 3162083, 9427083, 29983327, 940206833]

private def smallCountFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m =>
    if m = 0 then 0
    else (if m % 10 < 8 then 1 else 0) + smallCountFuel f (m / 10)

private def hasAtMost : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | b, f + 1, m =>
    match Nat.beq m 0 with
    | true => true
    | false =>
      match Nat.blt (m % 10) 8 with
      | true =>
        match b with
        | 0 => false
        | b' + 1 => hasAtMost b' f (m / 10)
      | false => hasAtMost b f (m / 10)

private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private lemma hasAtMost_eq :
    ∀ (f b m : ℕ), hasAtMost b f m = decide (smallCountFuel f m ≤ b) := by
  intro f
  induction f with
  | zero =>
    intro b m
    simp [hasAtMost, smallCountFuel]
  | succ f ih =>
    intro b m
    unfold hasAtMost smallCountFuel
    by_cases hm : m = 0
    · subst hm; simp
    · have hbeq : Nat.beq m 0 = false := nat_beq_false hm
      simp only [hbeq, hm, ↓reduceIte]
      by_cases hd : m % 10 < 8
      · have hblt : Nat.blt (m % 10) 8 = true := Nat.blt_eq.mpr hd
        simp only [hblt, hd, ↓reduceIte]
        cases b with
        | zero => simp
        | succ b' =>
          simp only [ih b' (m / 10), decide_eq_decide]
          omega
      · have hblt : Nat.blt (m % 10) 8 = false := by
          cases h : Nat.blt (m % 10) 8
          · rfl
          · exact False.elim (hd (Nat.blt_eq.mp h))
        simp only [hblt, hd, ↓reduceIte, zero_add, ih b (m / 10)]

private def lowSmall : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (if m % 10 < 8 then 1 else 0) + lowSmall k (m / 10)

private lemma smallCountFuel_eq :
    ∀ (f m : ℕ), m < 10 ^ f →
      smallCountFuel f m = ((Nat.digits 10 m).filter (fun d => d < 8)).length := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [smallCountFuel]
  | succ f ih =>
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simp [smallCountFuel]
    · have hpos : 0 < m := by omega
      have hdiv_lt : m / 10 < 10 ^ f := by
        rw [pow_succ'] at hm
        omega
      rw [smallCountFuel, if_neg hm0, Nat.digits_def' (by decide : 1 < 10) hpos,
        List.filter_cons, ih (m / 10) hdiv_lt]
      by_cases hd : m % 10 < 8
      · simp [hd]; omega
      · simp [hd]

private lemma lowSmall_succ_right :
    ∀ (k m : ℕ), lowSmall (k + 1) m = lowSmall k m + (if (m / 10 ^ k) % 10 < 8 then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro m
    simp [lowSmall]
  | succ k ih =>
    intro m
    rw [lowSmall, ih (m / 10), lowSmall, Nat.div_div_eq_div_mul, ← pow_succ']
    omega

private lemma lowSmall_mod : ∀ (k m : ℕ), lowSmall k (m % 10 ^ k) = lowSmall k m := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := pow_succ' 10 k
    have hm1 : (m % 10 ^ (k + 1)) % 10 = m % 10 := by
      rw [hpow]
      exact Nat.mod_mul_right_mod m 10 (10 ^ k)
    have hm2 : (m % 10 ^ (k + 1)) / 10 = (m / 10) % 10 ^ k := by
      rw [hpow]
      have h1 := Nat.div_add_mod m (10 * 10 ^ k)
      have h2 := Nat.div_add_mod (m / 10) (10 ^ k)
      have h3 := Nat.div_add_mod m 10
      have h4 := Nat.div_add_mod (m % (10 * 10 ^ k)) 10
      have hm1' : (m % (10 * 10 ^ k)) % 10 = m % 10 := Nat.mod_mul_right_mod m 10 (10 ^ k)
      have hdiv : m / (10 * 10 ^ k) = (m / 10) / 10 ^ k := by
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv] at h1
      rw [hm1'] at h4
      nlinarith
    simp only [lowSmall, hm1, hm2, ih (m / 10)]

private lemma lowSmall_mono_step (k m : ℕ) : lowSmall k m ≤ lowSmall (k + 1) m := by
  rw [lowSmall_succ_right]; omega

private lemma lowSmall_mono {k j : ℕ} (hkj : k ≤ j) (m : ℕ) : lowSmall k m ≤ lowSmall j m := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega)) (lowSmall_mono_step j m)

private lemma smallCount_split :
    ∀ (k f m : ℕ), 10 ^ k ≤ m → m < 10 ^ (k + f) →
      smallCountFuel (k + f) m = lowSmall k m + smallCountFuel f (m / 10 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro f m _ _
    simp [lowSmall]
  | succ k ih =>
    intro f m hlo hhi
    have hpow_pos : 0 < 10 ^ (k + 1) := by positivity
    have hm0 : m ≠ 0 := by omega
    have hlo' : 10 ^ k ≤ m / 10 := by
      rw [pow_succ'] at hlo
      omega
    have hhi' : m / 10 < 10 ^ (k + f) := by
      have : 10 ^ (k + 1 + f) = 10 * 10 ^ (k + f) := by
        rw [show k + 1 + f = (k + f) + 1 by omega, pow_succ']
      rw [this] at hhi
      omega
    have hstep : smallCountFuel (k + 1 + f) m =
        (if m % 10 < 8 then 1 else 0) + smallCountFuel (k + f) (m / 10) := by
      rw [show k + 1 + f = (k + f) + 1 by omega, smallCountFuel, if_neg hm0]
    rw [hstep, ih f (m / 10) hlo' hhi', lowSmall, Nat.div_div_eq_div_mul, ← pow_succ']
    omega

private def inListed (n : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if Nat.beq n x then true else inListed n xs

private lemma mem_of_inListed : ∀ (L : List ℕ) (n : ℕ), inListed n L = true → n ∈ L
  | [], _, h => by simp [inListed] at h
  | x :: xs, n, h => by
    unfold inListed at h
    by_cases hnx : n = x
    · subst hnx; exact List.mem_cons_self ..
    · have hbf : Nat.beq n x = false := nat_beq_false hnx
      simp only [hbf] at h
      exact List.mem_cons_of_mem x (mem_of_inListed xs n h)

private def checkCand (n : ℕ) : Bool :=
  match hasAtMost 2 19 (n * n) with
  | false => true
  | true =>
    match Nat.beq n 0 with
    | true => true
    | false => inListed n listed

private lemma mem_listed_of_checkCand {n : ℕ} (hn_pos : 0 < n) (hn_hi : n < 1000000000)
    (hterm : IsTerm n) (hchk : checkCand n = true) : n ∈ listed := by
  have hsq_lt : n * n < 10 ^ 19 := by
    have : n * n < 1000000000 * 1000000000 := Nat.mul_lt_mul'' hn_hi hn_hi
    omega
  have hsc : smallCountFuel 19 (n * n) ≤ 2 := by
    rw [smallCountFuel_eq 19 (n * n) hsq_lt, ← sq]
    exact hterm.2
  have hhas : hasAtMost 2 19 (n * n) = true := by
    rw [hasAtMost_eq, decide_eq_true_eq]
    exact hsc
  have hn0 : Nat.beq n 0 = false := nat_beq_false (by omega)
  unfold checkCand at hchk
  simp only [hhas, hn0] at hchk
  exact mem_of_inListed listed n hchk

private def checkSufFast (b p10 r : ℕ) : ℕ → Bool
  | 0 => checkCand r
  | fuel + 1 =>
    let p10' := p10 * 10
    let go (d : ℕ) : Bool :=
      let x := r + d * p10
      match Nat.blt (((x * x) / p10) % 10) 8 with
      | true =>
        match b with
        | 0 => true
        | b' + 1 => checkSufFast b' p10' x fuel
      | false => checkSufFast b p10' x fuel
    go 0 && go 1 && go 2 && go 3 && go 4 && go 5 && go 6 && go 7 && go 8 && go 9

private lemma div_pow_mod10_of_mod {k a b : ℕ} (hmod : a % 10 ^ (k + 1) = b % 10 ^ (k + 1)) :
    (a / 10 ^ k) % 10 = (b / 10 ^ k) % 10 := by
  have hpow : 10 ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
  have hdiv (m : ℕ) : (m % (10 ^ k * 10)) / 10 ^ k = (m / 10 ^ k) % 10 := by
    have h1 := Nat.div_add_mod m (10 ^ k * 10)
    have h2 := Nat.div_add_mod (m / 10 ^ k) 10
    have h3 := Nat.div_add_mod m (10 ^ k)
    have h4 := Nat.div_add_mod (m % (10 ^ k * 10)) (10 ^ k)
    have hlt3 : m % 10 ^ k < 10 ^ k := Nat.mod_lt m (by positivity)
    have hlt4 : (m % (10 ^ k * 10)) % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
    have hd : m / (10 ^ k * 10) = (m / 10 ^ k) / 10 := (Nat.div_div_eq_div_mul m (10 ^ k) 10).symm
    rw [hd] at h1
    have hm : (m % (10 ^ k * 10)) % 10 ^ k = m % 10 ^ k := Nat.mod_mul_right_mod m (10 ^ k) 10
    rw [hm] at h4
    have hpos : 0 < 10 ^ k := by positivity
    nlinarith
  rw [hpow] at hmod
  rw [← hdiv a, hmod, hdiv b]

private lemma checkSufFast_digit (b p10 r fuel d : ℕ) :
    checkSufFast b p10 r (fuel + 1) = true → d < 10 →
    (match Nat.blt ((((r + d * p10) * (r + d * p10)) / p10) % 10) 8 with
    | true =>
      match b with
      | 0 => true
      | b' + 1 => checkSufFast b' (p10 * 10) (r + d * p10) fuel
    | false => checkSufFast b (p10 * 10) (r + d * p10) fuel) = true := by
  intro hchk hd
  simp only [checkSufFast, Bool.and_eq_true] at hchk
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hchk.1.1.1.1.1.1.1.1.1
  · exact hchk.1.1.1.1.1.1.1.1.2
  · exact hchk.1.1.1.1.1.1.1.2
  · exact hchk.1.1.1.1.1.1.2
  · exact hchk.1.1.1.1.1.2
  · exact hchk.1.1.1.1.2
  · exact hchk.1.1.1.2
  · exact hchk.1.1.2
  · exact hchk.1.2
  · exact hchk.2

private lemma checkSufFast_spec (fuel : ℕ) :
    ∀ (k b r : ℕ), checkSufFast b (10 ^ k) r fuel = true →
      ∀ n : ℕ, n < 10 ^ (k + fuel) → n % 10 ^ k = r →
        lowSmall (k + fuel) (n * n) ≤ lowSmall k (n * n) + b →
        checkCand n = true := by
  induction fuel with
  | zero =>
    intro k b r hchk n hn hr _
    simp only [Nat.add_zero] at hn
    have hnr : n = r := by rw [← hr, Nat.mod_eq_of_lt hn]
    subst hnr
    exact hchk
  | succ fuel ih =>
    intro k b r hchk n hn hr hlow
    let d := (n / 10 ^ k) % 10
    have hd_lt : d < 10 := Nat.mod_lt _ (by decide)
    let x := r + d * 10 ^ k
    have hstep := checkSufFast_digit b (10 ^ k) r fuel d hchk hd_lt
    change (match Nat.blt (((x * x) / 10 ^ k) % 10) 8 with
      | true =>
        match (generalizing := false) b with
        | 0 => true
        | b' + 1 => checkSufFast b' (10 ^ k * 10) x fuel
      | false => checkSufFast b (10 ^ k * 10) x fuel) = true at hstep
    have hx_eq : n % 10 ^ (k + 1) = x := by
      have h1 : 10 ^ k * (n / 10 ^ k) + r = n := by rw [← hr]; exact Nat.div_add_mod n (10 ^ k)
      have h2 : 10 * ((n / 10 ^ k) / 10) + d = n / 10 ^ k := Nat.div_add_mod (n / 10 ^ k) 10
      have hpow : 10 ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
      have h3 : (10 ^ k * 10) * ((n / 10 ^ k) / 10) + n % (10 ^ k * 10) = n := by
        rw [Nat.div_div_eq_div_mul]; exact Nat.div_add_mod n (10 ^ k * 10)
      have h4 : (10 ^ k * 10) * ((n / 10 ^ k) / 10) + x = n := by
        calc (10 ^ k * 10) * ((n / 10 ^ k) / 10) + (r + d * 10 ^ k)
            = 10 ^ k * (10 * ((n / 10 ^ k) / 10) + d) + r := by ring
          _ = 10 ^ k * (n / 10 ^ k) + r := by rw [h2]
          _ = n := h1
      rw [hpow]
      omega
    have hsq_mod : (x * x) % 10 ^ (k + 1) = (n * n) % 10 ^ (k + 1) := by
      rw [← hx_eq]
      simp only [Nat.mul_mod, Nat.mod_mod]
    have hdig_eq : ((x * x) / 10 ^ k) % 10 = ((n * n) / 10 ^ k) % 10 :=
      div_pow_mod10_of_mod hsq_mod
    have hlow_step : lowSmall (k + 1) (n * n) ≤ lowSmall (k + (fuel + 1)) (n * n) :=
      lowSmall_mono (by omega) (n * n)
    have hlow_k1 := lowSmall_succ_right k (n * n)
    by_cases hlt8 : ((n * n) / 10 ^ k) % 10 < 8
    · have hblt : Nat.blt (((x * x) / 10 ^ k) % 10) 8 = true := by
        rw [hdig_eq]; exact Nat.blt_eq.mpr hlt8
      simp only [hblt] at hstep
      cases b with
      | zero =>
        simp [hlt8] at hlow_k1
        omega
      | succ b' =>
        dsimp only at hstep
        rw [← pow_succ] at hstep
        simp [hlt8] at hlow_k1
        exact ih (k + 1) b' x hstep n (by rw [show k + 1 + fuel = k + (fuel + 1) by omega]; exact hn)
          hx_eq (by rw [show k + 1 + fuel = k + (fuel + 1) by omega]; omega)
    · have hblt : Nat.blt (((x * x) / 10 ^ k) % 10) 8 = false := by
        rw [hdig_eq]
        cases h : Nat.blt (((n * n) / 10 ^ k) % 10) 8
        · rfl
        · exact False.elim (hlt8 (Nat.blt_eq.mp h))
      simp only [hblt, ← pow_succ] at hstep
      simp [hlt8] at hlow_k1
      exact ih (k + 1) b x hstep n (by rw [show k + 1 + fuel = k + (fuel + 1) by omega]; exact hn)
        hx_eq (by rw [show k + 1 + fuel = k + (fuel + 1) by omega]; omega)

private def all89Exact : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (all89Exact k).flatMap (fun q => [q * 10 + 8, q * 10 + 9])

private lemma mem_all89Exact :
    ∀ (len P : ℕ), 0 < P → P < 10 ^ len → smallCountFuel len P = 0 →
      ∃ k, 1 ≤ k ∧ k ≤ len ∧ P ∈ all89Exact k := by
  intro len
  induction len with
  | zero =>
    intro P hP hlt _
    simp at hlt
    omega
  | succ len ih =>
    intro P hP hlt hsc
    have hP0 : P ≠ 0 := by omega
    rw [smallCountFuel, if_neg hP0] at hsc
    have hd_ge : 8 ≤ P % 10 := by
      by_contra hlt8
      push Not at hlt8
      simp [hlt8] at hsc
    have hd_cases : P % 10 = 8 ∨ P % 10 = 9 := by
      have := Nat.mod_lt P (by decide : 0 < 10)
      omega
    have hsc_div : smallCountFuel len (P / 10) = 0 := by
      have : ¬ P % 10 < 8 := by omega
      simp [this] at hsc
      exact hsc
    have hdiv_lt : P / 10 < 10 ^ len := by
      rw [pow_succ'] at hlt
      omega
    by_cases hq0 : P / 10 = 0
    · refine ⟨1, by omega, by omega, ?_⟩
      have hP_val : P = 8 ∨ P = 9 := by omega
      rcases hP_val with rfl | rfl <;> decide
    · obtain ⟨k, hk1, hk2, hmem⟩ := ih (P / 10) (by omega) hdiv_lt hsc_div
      refine ⟨k + 1, by omega, by omega, ?_⟩
      simp only [all89Exact, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨P / 10, hmem, ?_⟩
      rcases hd_cases with h8 | h9
      · left; omega
      · right; omega

private def checkRangeAux : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, cnt + 1 => checkCand lo && checkRangeAux (lo + 1) cnt

private lemma checkRangeAux_spec :
    ∀ (cnt lo n : ℕ), checkRangeAux lo cnt = true →
      lo ≤ n → n < lo + cnt → checkCand n = true := by
  intro cnt
  induction cnt with
  | zero => intro lo n _ h1 h2; omega
  | succ cnt ih =>
    intro lo n hchk h1 h2
    simp only [checkRangeAux, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact hchk.1
    · exact ih (lo + 1) n hchk.2 (by omega) (by omega)

private def checkBracket (pow10K : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (P, lo, hi) := t
  Nat.ble (lo * lo) (P * pow10K) &&
  Nat.ble ((P + 1) * pow10K) (hi * hi) &&
  checkRangeAux lo (hi + 1 - lo)

private lemma checkBracket_spec {pow10K P lo hi n : ℕ} (hpow : 0 < pow10K)
    (hchk : checkBracket pow10K (P, lo, hi) = true) (hdiv : n * n / pow10K = P) :
    checkCand n = true := by
  simp only [checkBracket, Bool.and_eq_true, Nat.ble_eq] at hchk
  rcases hchk with ⟨⟨hlo_sq, hhi_sq⟩, hrng⟩
  have h1 := Nat.div_add_mod (n * n) pow10K
  have h2 := Nat.mod_lt (n * n) hpow
  rw [hdiv] at h1
  have hlo_le : lo * lo ≤ n * n := by
    have hmul : P * pow10K = pow10K * P := Nat.mul_comm P pow10K
    omega
  have hhi_le : n * n ≤ hi * hi := by
    have hmul : (P + 1) * pow10K = pow10K * P + pow10K := by ring
    omega
  have hlo : lo ≤ n := by
    by_contra hlt
    have : n * n < lo * lo := Nat.mul_lt_mul'' (by omega) (by omega)
    omega
  have hhi : n ≤ hi := by
    by_contra hlt
    have : hi * hi < n * n := Nat.mul_lt_mul'' (by omega) (by omega)
    omega
  exact checkRangeAux_spec (hi + 1 - lo) lo n hrng hlo (by omega)

private lemma checkBracketList_spec {pow10K P n : ℕ} {bs : List (ℕ × ℕ × ℕ)} (hpow : 0 < pow10K)
    (hchk : bs.all (checkBracket pow10K) = true)
    (hcov : P ∈ bs.map Prod.fst) (hdiv : n * n / pow10K = P) :
    checkCand n = true := by
  rw [List.mem_map] at hcov
  obtain ⟨⟨P', lo, hi⟩, hmem, hEq⟩ := hcov
  simp only at hEq
  subst hEq
  exact checkBracket_spec hpow (List.all_eq_true.mp hchk (P', lo, hi) hmem) hdiv

-- Small range: 1 ≤ n < 1000
private theorem small_ok : checkRangeAux 1 999 = true := by
  decide +kernel

-- Medium range: 1000 ≤ n < 31623 (split at 10^5)
private theorem med_suf_ok : checkSufFast 1 1 0 5 = true := by
  decide +kernel

private def medBrackets : List (ℕ × ℕ × ℕ) :=
  [
    (8, 894, 949), (9, 948, 1000), (88, 2966, 2984), (89, 2983, 3000),
    (98, 3130, 3147), (99, 3146, 3163), (888, 9423, 9429), (889, 9428, 9434),
    (898, 9476, 9482), (899, 9481, 9487), (988, 9939, 9945), (989, 9944, 9950),
    (998, 9989, 9995), (999, 9994, 10000), (8888, 29812, 29815), (8889, 29814, 29817),
    (8898, 29829, 29832), (8899, 29831, 29833), (8988, 29979, 29982), (8989, 29981, 29984),
    (8998, 29996, 29999), (8999, 29998, 30000), (9888, 31445, 31447), (9889, 31446, 31449),
    (9898, 31461, 31463), (9899, 31462, 31465), (9988, 31603, 31606), (9989, 31605, 31607),
    (9998, 31619, 31622), (9999, 31621, 31623)
  ]

private theorem med_brackets_ok : medBrackets.all (checkBracket 100000) = true := by
  decide +kernel

private theorem med_brackets_cov :
    medBrackets.map Prod.fst = all89Exact 1 ++ all89Exact 2 ++ all89Exact 3 ++ all89Exact 4 := by
  decide +kernel

-- Large range: 31623 ≤ n < 10^9 (split at 10^9)
-- Case A: lowSmall 9 (n * n) ≤ 1
-- Digits d ∈ {0,1,2,4,5,6,8,9} already use 1 small digit at k=1 -> remaining budget b=0!
private theorem suf9_d0 : checkSufFast 0 10 0 8 = true := by decide +kernel
private theorem suf9_d1 : checkSufFast 0 10 1 8 = true := by decide +kernel
private theorem suf9_d2 : checkSufFast 0 10 2 8 = true := by decide +kernel
private theorem suf9_d4 : checkSufFast 0 10 4 8 = true := by decide +kernel
private theorem suf9_d5 : checkSufFast 0 10 5 8 = true := by decide +kernel
private theorem suf9_d6 : checkSufFast 0 10 6 8 = true := by decide +kernel
private theorem suf9_d8 : checkSufFast 0 10 8 8 = true := by decide +kernel
private theorem suf9_d9 : checkSufFast 0 10 9 8 = true := by decide +kernel
private theorem suf9_r3 : checkSufFast 0 100 3 7 = true := by decide +kernel
private theorem suf9_r13 : checkSufFast 0 100 13 7 = true := by decide +kernel
private theorem suf9_r23 : checkSufFast 0 100 23 7 = true := by decide +kernel
private theorem suf9_r33 : checkSufFast 0 1000 33 6 = true := by decide +kernel
private theorem suf9_r133 : checkSufFast 0 1000 133 6 = true := by decide +kernel
private theorem suf9_r233 : checkSufFast 0 1000 233 6 = true := by decide +kernel
private theorem suf9_r333 : checkSufFast 1 1000 333 6 = true := by decide +kernel
private theorem suf9_r433 : checkSufFast 0 1000 433 6 = true := by decide +kernel
private theorem suf9_r533 : checkSufFast 0 1000 533 6 = true := by decide +kernel
private theorem suf9_r633 : checkSufFast 0 1000 633 6 = true := by decide +kernel
private theorem suf9_r733 : checkSufFast 0 1000 733 6 = true := by decide +kernel
private theorem suf9_r833 : checkSufFast 1 1000 833 6 = true := by decide +kernel
private theorem suf9_r933 : checkSufFast 0 1000 933 6 = true := by decide +kernel
private theorem suf9_r43 : checkSufFast 0 100 43 7 = true := by decide +kernel
private theorem suf9_r53 : checkSufFast 0 100 53 7 = true := by decide +kernel
private theorem suf9_r63 : checkSufFast 0 100 63 7 = true := by decide +kernel
private theorem suf9_r73 : checkSufFast 0 100 73 7 = true := by decide +kernel
private theorem suf9_r83 : checkSufFast 1 1000 83 6 = true := by decide +kernel
private theorem suf9_r183 : checkSufFast 0 1000 183 6 = true := by decide +kernel
private theorem suf9_r283 : checkSufFast 0 1000 283 6 = true := by decide +kernel
private theorem suf9_r383 : checkSufFast 0 1000 383 6 = true := by decide +kernel
private theorem suf9_r483 : checkSufFast 0 1000 483 6 = true := by decide +kernel
private theorem suf9_r583 : checkSufFast 1 1000 583 6 = true := by decide +kernel
private theorem suf9_r683 : checkSufFast 0 1000 683 6 = true := by decide +kernel
private theorem suf9_r783 : checkSufFast 0 1000 783 6 = true := by decide +kernel
private theorem suf9_r883 : checkSufFast 0 1000 883 6 = true := by decide +kernel
private theorem suf9_r983 : checkSufFast 0 1000 983 6 = true := by decide +kernel
private theorem suf9_r93 : checkSufFast 0 100 93 7 = true := by decide +kernel
private theorem suf9_r7 : checkSufFast 0 100 7 7 = true := by decide +kernel
private theorem suf9_r17 : checkSufFast 0 1000 17 6 = true := by decide +kernel
private theorem suf9_r117 : checkSufFast 0 1000 117 6 = true := by decide +kernel
private theorem suf9_r217 : checkSufFast 0 1000 217 6 = true := by decide +kernel
private theorem suf9_r317 : checkSufFast 0 1000 317 6 = true := by decide +kernel
private theorem suf9_r417 : checkSufFast 1 1000 417 6 = true := by decide +kernel
private theorem suf9_r517 : checkSufFast 0 1000 517 6 = true := by decide +kernel
private theorem suf9_r617 : checkSufFast 0 1000 617 6 = true := by decide +kernel
private theorem suf9_r717 : checkSufFast 0 1000 717 6 = true := by decide +kernel
private theorem suf9_r817 : checkSufFast 0 1000 817 6 = true := by decide +kernel
private theorem suf9_r917 : checkSufFast 1 1000 917 6 = true := by decide +kernel
private theorem suf9_r27 : checkSufFast 0 100 27 7 = true := by decide +kernel
private theorem suf9_r37 : checkSufFast 0 100 37 7 = true := by decide +kernel
private theorem suf9_r47 : checkSufFast 0 100 47 7 = true := by decide +kernel
private theorem suf9_r57 : checkSufFast 0 100 57 7 = true := by decide +kernel
private theorem suf9_r67 : checkSufFast 0 1000 67 6 = true := by decide +kernel
private theorem suf9_r167 : checkSufFast 1 1000 167 6 = true := by decide +kernel
private theorem suf9_r267 : checkSufFast 0 1000 267 6 = true := by decide +kernel
private theorem suf9_r367 : checkSufFast 0 1000 367 6 = true := by decide +kernel
private theorem suf9_r467 : checkSufFast 0 1000 467 6 = true := by decide +kernel
private theorem suf9_r567 : checkSufFast 0 1000 567 6 = true := by decide +kernel
private theorem suf9_r667 : checkSufFast 1 1000 667 6 = true := by decide +kernel
private theorem suf9_r767 : checkSufFast 0 1000 767 6 = true := by decide +kernel
private theorem suf9_r867 : checkSufFast 0 1000 867 6 = true := by decide +kernel
private theorem suf9_r967 : checkSufFast 0 1000 967 6 = true := by decide +kernel
private theorem suf9_r77 : checkSufFast 0 100 77 7 = true := by decide +kernel
private theorem suf9_r87 : checkSufFast 0 100 87 7 = true := by decide +kernel
private theorem suf9_r97 : checkSufFast 0 100 97 7 = true := by decide +kernel

private lemma lowSmall_eq_of_mod {k n r : ℕ} (hr : n % 10 ^ k = r) :
    lowSmall k (n * n) = lowSmall k (r * r) := by
  rw [← lowSmall_mod k (n * n), ← lowSmall_mod k (r * r)]
  congr 1
  rw [← hr]
  simp only [Nat.mul_mod, Nat.mod_mod]

private lemma large_suf_ok {n : ℕ} (hn : n < 10 ^ 9) (hlow : lowSmall 9 (n * n) ≤ 1) :
    checkCand n = true := by
  have hd : n % 10 < 10 := Nat.mod_lt n (by decide)
  rcases (show n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
      n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 by omega) with
    h | h | h | h | h | h | h | h | h | h
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 0 suf9_d0 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 1 suf9_d1 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 2 suf9_d2 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have h2 : n % 100 = 3 ∨ n % 100 = 13 ∨ n % 100 = 23 ∨ n % 100 = 33 ∨ n % 100 = 43 ∨ n % 100 = 53 ∨ n % 100 = 63 ∨ n % 100 = 73 ∨ n % 100 = 83 ∨ n % 100 = 93 := by omega
    rcases h2 with h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 3 suf9_r3 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 13 suf9_r13 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 23 suf9_r23 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have h3 : n % 1000 = 33 ∨ n % 1000 = 133 ∨ n % 1000 = 233 ∨ n % 1000 = 333 ∨ n % 1000 = 433 ∨ n % 1000 = 533 ∨ n % 1000 = 633 ∨ n % 1000 = 733 ∨ n % 1000 = 833 ∨ n % 1000 = 933 := by omega
      rcases h3 with h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h''
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 33 suf9_r33 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 133 suf9_r133 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 233 suf9_r233 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 333 suf9_r333 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 433 suf9_r433 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 533 suf9_r533 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 633 suf9_r633 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 733 suf9_r733 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 833 suf9_r833 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 933 suf9_r933 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 43 suf9_r43 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 53 suf9_r53 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 63 suf9_r63 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 73 suf9_r73 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have h3 : n % 1000 = 83 ∨ n % 1000 = 183 ∨ n % 1000 = 283 ∨ n % 1000 = 383 ∨ n % 1000 = 483 ∨ n % 1000 = 583 ∨ n % 1000 = 683 ∨ n % 1000 = 783 ∨ n % 1000 = 883 ∨ n % 1000 = 983 := by omega
      rcases h3 with h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h''
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 83 suf9_r83 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 183 suf9_r183 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 283 suf9_r283 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 383 suf9_r383 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 483 suf9_r483 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 583 suf9_r583 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 683 suf9_r683 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 783 suf9_r783 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 883 suf9_r883 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 983 suf9_r983 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 93 suf9_r93 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 4 suf9_d4 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 5 suf9_d5 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 6 suf9_d6 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have h2 : n % 100 = 7 ∨ n % 100 = 17 ∨ n % 100 = 27 ∨ n % 100 = 37 ∨ n % 100 = 47 ∨ n % 100 = 57 ∨ n % 100 = 67 ∨ n % 100 = 77 ∨ n % 100 = 87 ∨ n % 100 = 97 := by omega
    rcases h2 with h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 7 suf9_r7 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have h3 : n % 1000 = 17 ∨ n % 1000 = 117 ∨ n % 1000 = 217 ∨ n % 1000 = 317 ∨ n % 1000 = 417 ∨ n % 1000 = 517 ∨ n % 1000 = 617 ∨ n % 1000 = 717 ∨ n % 1000 = 817 ∨ n % 1000 = 917 := by omega
      rcases h3 with h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h''
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 17 suf9_r17 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 117 suf9_r117 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 217 suf9_r217 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 317 suf9_r317 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 417 suf9_r417 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 517 suf9_r517 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 617 suf9_r617 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 717 suf9_r717 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 817 suf9_r817 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 917 suf9_r917 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 27 suf9_r27 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 37 suf9_r37 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 47 suf9_r47 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 57 suf9_r57 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have h3 : n % 1000 = 67 ∨ n % 1000 = 167 ∨ n % 1000 = 267 ∨ n % 1000 = 367 ∨ n % 1000 = 467 ∨ n % 1000 = 567 ∨ n % 1000 = 667 ∨ n % 1000 = 767 ∨ n % 1000 = 867 ∨ n % 1000 = 967 := by omega
      rcases h3 with h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h''
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 67 suf9_r67 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 167 suf9_r167 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 267 suf9_r267 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 367 suf9_r367 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 467 suf9_r467 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 567 suf9_r567 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 0 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 1 667 suf9_r667 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 1; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 767 suf9_r767 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 867 suf9_r867 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
      · have hls : lowSmall 3 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 3) h'']; decide
        exact checkSufFast_spec 6 3 0 967 suf9_r967 n hn h'' (by change lowSmall 9 (n * n) ≤ lowSmall 3 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 77 suf9_r77 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 87 suf9_r87 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
    · have hls : lowSmall 2 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 2) h']; decide
      exact checkSufFast_spec 7 2 0 97 suf9_r97 n hn h' (by change lowSmall 9 (n * n) ≤ lowSmall 2 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 8 suf9_d8 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)
  · have hls : lowSmall 1 (n * n) = 1 := by rw [lowSmall_eq_of_mod (k := 1) h]; decide
    exact checkSufFast_spec 8 1 0 9 suf9_d9 n hn h (by change lowSmall 9 (n * n) ≤ lowSmall 1 (n * n) + 0; omega)

-- Case B: smallCountFuel 9 (n * n / 10^9) = 0 (brackets without Nat.sqrt)
private theorem big_k1_8_0 : checkRangeAux 89442 1000 = true := by decide +kernel
private theorem big_k1_8_1 : checkRangeAux 90442 1000 = true := by decide +kernel
private theorem big_k1_8_2 : checkRangeAux 91442 1000 = true := by decide +kernel
private theorem big_k1_8_3 : checkRangeAux 92442 1000 = true := by decide +kernel
private theorem big_k1_8_4 : checkRangeAux 93442 1000 = true := by decide +kernel
private theorem big_k1_8_5 : checkRangeAux 94442 428 = true := by decide +kernel
private theorem big_k1_9_0 : checkRangeAux 94868 1000 = true := by decide +kernel
private theorem big_k1_9_1 : checkRangeAux 95868 1000 = true := by decide +kernel
private theorem big_k1_9_2 : checkRangeAux 96868 1000 = true := by decide +kernel
private theorem big_k1_9_3 : checkRangeAux 97868 1000 = true := by decide +kernel
private theorem big_k1_9_4 : checkRangeAux 98868 1000 = true := by decide +kernel
private theorem big_k1_9_5 : checkRangeAux 99868 133 = true := by decide +kernel

private lemma big_k1_ok {P n : ℕ} (hP : P ∈ all89Exact 1) (hdiv : n * n / 1000000000 = P) :
    checkCand n = true := by
  have h1 := Nat.div_add_mod (n * n) 1000000000
  have h2 := Nat.mod_lt (n * n) (by decide : 0 < 1000000000)
  rw [hdiv] at h1
  have hcases : P = 8 ∨ P = 9 := by simpa [all89Exact] using hP
  rcases hcases with rfl | rfl
  · have hlo : 89442 ≤ n := by
      by_contra h
      have : n * n ≤ 89441 * 89441 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hhi : n ≤ 94869 := by nlinarith
    by_cases h0 : n < 90442
    · exact checkRangeAux_spec 1000 89442 n big_k1_8_0 (by omega) h0
    by_cases h1 : n < 91442
    · exact checkRangeAux_spec 1000 90442 n big_k1_8_1 (by omega) h1
    by_cases h2 : n < 92442
    · exact checkRangeAux_spec 1000 91442 n big_k1_8_2 (by omega) h2
    by_cases h3 : n < 93442
    · exact checkRangeAux_spec 1000 92442 n big_k1_8_3 (by omega) h3
    by_cases h4 : n < 94442
    · exact checkRangeAux_spec 1000 93442 n big_k1_8_4 (by omega) h4
    exact checkRangeAux_spec 428 94442 n big_k1_8_5 (by omega) (by omega)
  · have hlo : 94868 ≤ n := by
      by_contra h
      have : n * n ≤ 94867 * 94867 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hhi : n ≤ 100000 := by nlinarith
    by_cases h0 : n < 95868
    · exact checkRangeAux_spec 1000 94868 n big_k1_9_0 (by omega) h0
    by_cases h1 : n < 96868
    · exact checkRangeAux_spec 1000 95868 n big_k1_9_1 (by omega) h1
    by_cases h2 : n < 97868
    · exact checkRangeAux_spec 1000 96868 n big_k1_9_2 (by omega) h2
    by_cases h3 : n < 98868
    · exact checkRangeAux_spec 1000 97868 n big_k1_9_3 (by omega) h3
    by_cases h4 : n < 99868
    · exact checkRangeAux_spec 1000 98868 n big_k1_9_4 (by omega) h4
    exact checkRangeAux_spec 133 99868 n big_k1_9_5 (by omega) (by omega)

private def bigBrackets2 : List (ℕ × ℕ × ℕ) :=
  [
    (88, 296647, 298329), (89, 298328, 300000), (98, 313049, 314643), (99, 314642, 316228)
  ]

private theorem bigBrackets2_cov : bigBrackets2.map Prod.fst = all89Exact 2 := by
  decide +kernel
private theorem bigBrackets2_ok : bigBrackets2.all (checkBracket 1000000000) = true := by
  have h0 : checkBracket 1000000000 (88, 296647, 298329) = true := by decide +kernel
  have h1 : checkBracket 1000000000 (89, 298328, 300000) = true := by decide +kernel
  have h2 : checkBracket 1000000000 (98, 313049, 314643) = true := by decide +kernel
  have h3 : checkBracket 1000000000 (99, 314642, 316228) = true := by decide +kernel
  simp [bigBrackets2, h0, h1, h2, h3]

private def bigBrackets3 : List (ℕ × ℕ × ℕ) :=
  [
    (888, 942337, 942868), (889, 942867, 943399), (898, 947628, 948157), (899, 948156, 948684),
    (988, 993981, 994485), (989, 994484, 994988), (998, 998999, 999500), (999, 999499, 1000000)
  ]

private theorem bigBrackets3_cov : bigBrackets3.map Prod.fst = all89Exact 3 := by
  decide +kernel
private theorem bigBrackets3_ok : bigBrackets3.all (checkBracket 1000000000) = true := by
  have h1 : (bigBrackets3.take 4).all (checkBracket 1000000000) = true := by decide +kernel
  have h2 : (bigBrackets3.drop 4).all (checkBracket 1000000000) = true := by decide +kernel
  rw [← List.take_append_drop 4 bigBrackets3, List.all_append, h1, h2]; rfl

private def bigBrackets4 : List (ℕ × ℕ × ℕ) :=
  [
    (8888, 2981274, 2981443), (8889, 2981442, 2981611), (8898, 2982951, 2983120), (8899, 2983119, 2983287),
    (8988, 2997999, 2998167), (8989, 2998166, 2998333), (8998, 2999666, 2999834), (8999, 2999833, 3000000),
    (9888, 3144519, 3144679), (9889, 3144678, 3144838), (9898, 3146108, 3146268), (9899, 3146267, 3146427),
    (9988, 3160379, 3160538), (9989, 3160537, 3160697), (9998, 3161961, 3162120), (9999, 3162119, 3162278)
  ]

private theorem bigBrackets4_cov : bigBrackets4.map Prod.fst = all89Exact 4 := by
  decide +kernel

private theorem bigBrackets4_ok : bigBrackets4.all (checkBracket 1000000000) = true := by
  decide +kernel

private def bigBrackets5 : List (ℕ × ℕ × ℕ) :=
  [
    (88888, 9428043, 9428097), (88889, 9428096, 9428150), (88898, 9428573, 9428627), (88899, 9428626, 9428680),
    (88988, 9433345, 9433399), (88989, 9433398, 9433452), (88998, 9433875, 9433929), (88999, 9433928, 9433982),
    (89888, 9480928, 9480981), (89889, 9480980, 9481034), (89898, 9481455, 9481509), (89899, 9481508, 9481562),
    (89988, 9486200, 9486254), (89989, 9486253, 9486306), (89998, 9486727, 9486781), (89999, 9486780, 9486833),
    (98888, 9944244, 9944295), (98889, 9944294, 9944346), (98898, 9944747, 9944798), (98899, 9944797, 9944848),
    (98988, 9949271, 9949322), (98989, 9949321, 9949372), (98998, 9949773, 9949825), (98999, 9949824, 9949875),
    (99888, 9994398, 9994449), (99889, 9994448, 9994499), (99898, 9994898, 9994949), (99899, 9994948, 9994999),
    (99988, 9999399, 9999450), (99989, 9999449, 9999500), (99998, 9999899, 9999950), (99999, 9999949, 10000000)
  ]

private theorem bigBrackets5_cov : bigBrackets5.map Prod.fst = all89Exact 5 := by
  decide +kernel

private theorem bigBrackets5_ok : bigBrackets5.all (checkBracket 1000000000) = true := by
  decide +kernel

private def bigBrackets6 : List (ℕ × ℕ × ℕ) :=
  [
    (888888, 29814224, 29814242), (888889, 29814241, 29814259), (888898, 29814392, 29814410), (888899, 29814409, 29814427),
    (888988, 29815901, 29815919), (888989, 29815918, 29815936), (888998, 29816069, 29816087), (888999, 29816086, 29816104),
    (889888, 29830990, 29831008), (889889, 29831007, 29831025), (889898, 29831158, 29831175), (889899, 29831174, 29831192),
    (889988, 29832666, 29832684), (889989, 29832683, 29832701), (889998, 29832834, 29832852), (889999, 29832851, 29832868),
    (898888, 29981460, 29981478), (898889, 29981477, 29981495), (898898, 29981627, 29981645), (898899, 29981644, 29981662),
    (898988, 29983128, 29983146), (898989, 29983145, 29983162), (898998, 29983295, 29983313), (898999, 29983312, 29983329),
    (899888, 29998133, 29998150), (899889, 29998149, 29998167), (899898, 29998299, 29998317), (899899, 29998316, 29998334),
    (899988, 29999799, 29999817), (899989, 29999816, 29999834), (899998, 29999966, 29999984), (899999, 29999983, 30000000),
    (988888, 31446589, 31446606), (988889, 31446605, 31446622), (988898, 31446748, 31446765), (988899, 31446764, 31446781),
    (988988, 31448179, 31448196), (988989, 31448195, 31448212), (988998, 31448338, 31448355), (988999, 31448354, 31448371),
    (989888, 31462485, 31462502), (989889, 31462501, 31462518), (989898, 31462644, 31462661), (989899, 31462660, 31462677),
    (989988, 31464074, 31464091), (989989, 31464090, 31464107), (989998, 31464233, 31464250), (989999, 31464249, 31464266),
    (998888, 31605189, 31605206), (998889, 31605205, 31605222), (998898, 31605347, 31605364), (998899, 31605363, 31605380),
    (998988, 31606771, 31606788), (998989, 31606787, 31606804), (998998, 31606929, 31606946), (998999, 31606945, 31606962),
    (999888, 31621005, 31621022), (999889, 31621021, 31621038), (999898, 31621163, 31621180), (999899, 31621179, 31621196),
    (999988, 31622586, 31622603), (999989, 31622602, 31622619), (999998, 31622744, 31622761), (999999, 31622760, 31622777)
  ]

private theorem bigBrackets6_cov : bigBrackets6.map Prod.fst = all89Exact 6 := by
  decide +kernel

private theorem bigBrackets6_ok : bigBrackets6.all (checkBracket 1000000000) = true := by
  decide +kernel

private def bigBrackets7 : List (ℕ × ℕ × ℕ) :=
  [
    (8888888, 94280899, 94280905), (8888889, 94280904, 94280911), (8888898, 94280952, 94280958), (8888899, 94280957, 94280964),
    (8888988, 94281429, 94281436), (8888989, 94281435, 94281441), (8888998, 94281482, 94281489), (8888999, 94281488, 94281494),
    (8889888, 94286202, 94286208), (8889889, 94286207, 94286214), (8889898, 94286255, 94286261), (8889899, 94286260, 94286267),
    (8889988, 94286732, 94286739), (8889989, 94286738, 94286744), (8889998, 94286785, 94286792), (8889999, 94286791, 94286797),
    (8898888, 94333917, 94333923), (8898889, 94333922, 94333929), (8898898, 94333970, 94333976), (8898899, 94333975, 94333982),
    (8898988, 94334447, 94334453), (8898989, 94334452, 94334459), (8898998, 94334500, 94334506), (8898999, 94334505, 94334512),
    (8899888, 94339217, 94339224), (8899889, 94339223, 94339229), (8899898, 94339270, 94339277), (8899899, 94339276, 94339282),
    (8899988, 94339747, 94339754), (8899989, 94339753, 94339759), (8899998, 94339800, 94339807), (8899999, 94339806, 94339812),
    (8988888, 94809746, 94809752), (8988889, 94809751, 94809757), (8988898, 94809799, 94809805), (8988899, 94809804, 94809810),
    (8988988, 94810273, 94810279), (8988989, 94810278, 94810285), (8988998, 94810326, 94810332), (8988999, 94810331, 94810337),
    (8989888, 94815019, 94815026), (8989889, 94815025, 94815031), (8989898, 94815072, 94815078), (8989899, 94815077, 94815084),
    (8989988, 94815547, 94815553), (8989989, 94815552, 94815558), (8989998, 94815599, 94815606), (8989999, 94815605, 94815611),
    (8998888, 94862468, 94862475), (8998889, 94862474, 94862480), (8998898, 94862521, 94862527), (8998899, 94862526, 94862533),
    (8998988, 94862995, 94863002), (8998989, 94863001, 94863007), (8998998, 94863048, 94863054), (8998999, 94863053, 94863060),
    (8999888, 94867739, 94867745), (8999889, 94867744, 94867751), (8999898, 94867792, 94867798), (8999899, 94867797, 94867803),
    (8999988, 94868266, 94868272), (8999989, 94868271, 94868278), (8999998, 94868319, 94868325), (8999999, 94868324, 94868330),
    (9888888, 99442888, 99442894), (9888889, 99442893, 99442899), (9888898, 99442938, 99442944), (9888899, 99442943, 99442949),
    (9888988, 99443390, 99443396), (9888989, 99443395, 99443401), (9888998, 99443441, 99443447), (9888999, 99443446, 99443452),
    (9889888, 99447916, 99447922), (9889889, 99447921, 99447927), (9889898, 99447966, 99447972), (9889899, 99447971, 99447977),
    (9889988, 99448418, 99448424), (9889989, 99448423, 99448429), (9889998, 99448469, 99448475), (9889999, 99448474, 99448480),
    (9898888, 99493155, 99493161), (9898889, 99493160, 99493166), (9898898, 99493205, 99493211), (9898899, 99493210, 99493216),
    (9898988, 99493658, 99493664), (9898989, 99493663, 99493669), (9898998, 99493708, 99493714), (9898999, 99493713, 99493719),
    (9899888, 99498180, 99498186), (9899889, 99498185, 99498191), (9899898, 99498231, 99498237), (9899899, 99498236, 99498242),
    (9899988, 99498683, 99498689), (9899989, 99498688, 99498694), (9899998, 99498733, 99498739), (9899999, 99498738, 99498744),
    (9988888, 99944424, 99944430), (9988889, 99944429, 99944435), (9988898, 99944474, 99944480), (9988899, 99944479, 99944485),
    (9988988, 99944924, 99944930), (9988989, 99944929, 99944935), (9988998, 99944974, 99944980), (9988999, 99944979, 99944985),
    (9989888, 99949427, 99949433), (9989889, 99949432, 99949438), (9989898, 99949477, 99949483), (9989899, 99949482, 99949488),
    (9989988, 99949927, 99949933), (9989989, 99949932, 99949938), (9989998, 99949977, 99949983), (9989999, 99949982, 99949988),
    (9998888, 99994439, 99994445), (9998889, 99994444, 99994450), (9998898, 99994489, 99994495), (9998899, 99994494, 99994500),
    (9998988, 99994939, 99994945), (9998989, 99994944, 99994950), (9998998, 99994989, 99994995), (9998999, 99994994, 99995000),
    (9999888, 99999439, 99999445), (9999889, 99999444, 99999450), (9999898, 99999489, 99999495), (9999899, 99999494, 99999500),
    (9999988, 99999939, 99999945), (9999989, 99999944, 99999950), (9999998, 99999989, 99999995), (9999999, 99999994, 100000000)
  ]

private theorem bigBrackets7_cov : bigBrackets7.map Prod.fst = all89Exact 7 := by
  decide +kernel

private theorem bigBrackets7_ok : bigBrackets7.all (checkBracket 1000000000) = true := by
  decide +kernel

private def bigBrackets8 : List (ℕ × ℕ × ℕ) :=
  [
    (88888888, 298142395, 298142398), (88888889, 298142397, 298142399), (88888898, 298142412, 298142414), (88888899, 298142413, 298142416),
    (88888988, 298142563, 298142565), (88888989, 298142564, 298142567), (88888998, 298142579, 298142582), (88888999, 298142581, 298142584),
    (88889888, 298144072, 298144075), (88889889, 298144074, 298144076), (88889898, 298144089, 298144092), (88889899, 298144091, 298144093),
    (88889988, 298144240, 298144242), (88889989, 298144241, 298144244), (88889998, 298144257, 298144259), (88889999, 298144258, 298144261),
    (88898888, 298159165, 298159168), (88898889, 298159167, 298159169), (88898898, 298159182, 298159184), (88898899, 298159183, 298159186),
    (88898988, 298159333, 298159335), (88898989, 298159334, 298159337), (88898998, 298159350, 298159352), (88898999, 298159351, 298159354),
    (88899888, 298160842, 298160845), (88899889, 298160844, 298160846), (88899898, 298160859, 298160861), (88899899, 298160860, 298160863),
    (88899988, 298161010, 298161012), (88899989, 298161011, 298161014), (88899998, 298161026, 298161029), (88899999, 298161028, 298161031),
    (88988888, 298310053, 298310056), (88988889, 298310055, 298310057), (88988898, 298310070, 298310072), (88988899, 298310071, 298310074),
    (88988988, 298310221, 298310223), (88988989, 298310222, 298310225), (88988998, 298310237, 298310240), (88988999, 298310239, 298310242),
    (88989888, 298311729, 298311732), (88989889, 298311731, 298311733), (88989898, 298311746, 298311749), (88989899, 298311748, 298311750),
    (88989988, 298311897, 298311899), (88989989, 298311898, 298311901), (88989998, 298311913, 298311916), (88989999, 298311915, 298311918),
    (88998888, 298326814, 298326816), (88998889, 298326815, 298326818), (88998898, 298326830, 298326833), (88998899, 298326832, 298326835),
    (88998988, 298326981, 298326984), (88998989, 298326983, 298326986), (88998998, 298326998, 298327001), (88998999, 298327000, 298327002),
    (88999888, 298328490, 298328492), (88999889, 298328491, 298328494), (88999898, 298328506, 298328509), (88999899, 298328508, 298328511),
    (88999988, 298328657, 298328660), (88999989, 298328659, 298328662), (88999998, 298328674, 298328677), (88999999, 298328676, 298328678),
    (89888888, 299814756, 299814758), (89888889, 299814757, 299814760), (89888898, 299814772, 299814775), (89888899, 299814774, 299814777),
    (89888988, 299814922, 299814925), (89888989, 299814924, 299814927), (89888998, 299814939, 299814942), (89888999, 299814941, 299814943),
    (89889888, 299816423, 299816426), (89889889, 299816425, 299816428), (89889898, 299816440, 299816443), (89889899, 299816442, 299816444),
    (89889988, 299816590, 299816593), (89889989, 299816592, 299816594), (89889998, 299816607, 299816609), (89889999, 299816608, 299816611),
    (89898888, 299831432, 299831435), (89898889, 299831434, 299831436), (89898898, 299831449, 299831451), (89898899, 299831450, 299831453),
    (89898988, 299831599, 299831602), (89898989, 299831601, 299831603), (89898998, 299831616, 299831618), (89898999, 299831617, 299831620),
    (89899888, 299833100, 299833102), (89899889, 299833101, 299833104), (89899898, 299833116, 299833119), (89899899, 299833118, 299833121),
    (89899988, 299833267, 299833269), (89899989, 299833268, 299833271), (89899998, 299833283, 299833286), (89899999, 299833285, 299833288),
    (89988888, 299981479, 299981482), (89988889, 299981481, 299981483), (89988898, 299981496, 299981498), (89988899, 299981497, 299981500),
    (89988988, 299981646, 299981648), (89988989, 299981647, 299981650), (89988998, 299981662, 299981665), (89988999, 299981664, 299981667),
    (89989888, 299983146, 299983148), (89989889, 299983147, 299983150), (89989898, 299983162, 299983165), (89989899, 299983164, 299983167),
    (89989988, 299983312, 299983315), (89989989, 299983314, 299983317), (89989998, 299983329, 299983332), (89989999, 299983331, 299983333),
    (89998888, 299998146, 299998149), (89998889, 299998148, 299998150), (89998898, 299998163, 299998165), (89998899, 299998164, 299998167),
    (89998988, 299998313, 299998315), (89998989, 299998314, 299998317), (89998998, 299998329, 299998332), (89998999, 299998331, 299998334),
    (89999888, 299999813, 299999815), (89999889, 299999814, 299999817), (89999898, 299999829, 299999832), (89999899, 299999831, 299999834),
    (89999988, 299999979, 299999982), (89999989, 299999981, 299999984), (89999998, 299999996, 299999999), (89999999, 299999998, 300000000),
    (98888888, 314466036, 314466038), (98888889, 314466037, 314466040), (98888898, 314466052, 314466054), (98888899, 314466053, 314466056),
    (98888988, 314466195, 314466197), (98888989, 314466196, 314466199), (98888998, 314466211, 314466213), (98888999, 314466212, 314466215),
    (98889888, 314467626, 314467628), (98889889, 314467627, 314467630), (98889898, 314467642, 314467644), (98889899, 314467643, 314467646),
    (98889988, 314467785, 314467787), (98889989, 314467786, 314467789), (98889998, 314467801, 314467803), (98889999, 314467802, 314467805),
    (98898888, 314481935, 314481938), (98898889, 314481937, 314481940), (98898898, 314481951, 314481954), (98898899, 314481953, 314481955),
    (98898988, 314482094, 314482097), (98898989, 314482096, 314482099), (98898998, 314482110, 314482113), (98898999, 314482112, 314482114),
    (98899888, 314483525, 314483528), (98899889, 314483527, 314483529), (98899898, 314483541, 314483544), (98899899, 314483543, 314483545),
    (98899988, 314483684, 314483687), (98899989, 314483686, 314483688), (98899998, 314483700, 314483703), (98899999, 314483702, 314483704),
    (98988888, 314624995, 314624998), (98988889, 314624997, 314625000), (98988898, 314625011, 314625014), (98988899, 314625013, 314625015),
    (98988988, 314625154, 314625157), (98988989, 314625156, 314625158), (98988998, 314625170, 314625173), (98988999, 314625172, 314625174),
    (98989888, 314626585, 314626587), (98989889, 314626586, 314626589), (98989898, 314626600, 314626603), (98989899, 314626602, 314626605),
    (98989988, 314626743, 314626746), (98989989, 314626745, 314626748), (98989998, 314626759, 314626762), (98989999, 314626761, 314626764),
    (98998888, 314640887, 314640889), (98998889, 314640888, 314640891), (98998898, 314640903, 314640905), (98998899, 314640904, 314640907),
    (98998988, 314641046, 314641048), (98998989, 314641047, 314641050), (98998998, 314641062, 314641064), (98998999, 314641063, 314641066),
    (98999888, 314642476, 314642479), (98999889, 314642478, 314642480), (98999898, 314642492, 314642494), (98999899, 314642493, 314642496),
    (98999988, 314642635, 314642637), (98999989, 314642636, 314642639), (98999998, 314642651, 314642653), (98999999, 314642652, 314642655),
    (99888888, 316052033, 316052036), (99888889, 316052035, 316052037), (99888898, 316052049, 316052052), (99888899, 316052051, 316052053),
    (99888988, 316052191, 316052194), (99888989, 316052193, 316052196), (99888998, 316052207, 316052210), (99888999, 316052209, 316052211),
    (99889888, 316053615, 316053618), (99889889, 316053617, 316053619), (99889898, 316053631, 316053634), (99889899, 316053633, 316053635),
    (99889988, 316053773, 316053776), (99889989, 316053775, 316053778), (99889998, 316053789, 316053792), (99889999, 316053791, 316053793),
    (99898888, 316067853, 316067856), (99898889, 316067855, 316067857), (99898898, 316067869, 316067871), (99898899, 316067870, 316067873),
    (99898988, 316068011, 316068014), (99898989, 316068013, 316068015), (99898998, 316068027, 316068030), (99898999, 316068029, 316068031),
    (99899888, 316069435, 316069437), (99899889, 316069436, 316069439), (99899898, 316069451, 316069453), (99899899, 316069452, 316069455),
    (99899988, 316069593, 316069596), (99899989, 316069595, 316069597), (99899998, 316069609, 316069612), (99899999, 316069611, 316069613),
    (99988888, 316210195, 316210198), (99988889, 316210197, 316210200), (99988898, 316210211, 316210214), (99988899, 316210213, 316210215),
    (99988988, 316210354, 316210356), (99988989, 316210355, 316210358), (99988998, 316210369, 316210372), (99988999, 316210371, 316210374),
    (99989888, 316211777, 316211779), (99989889, 316211778, 316211781), (99989898, 316211792, 316211795), (99989899, 316211794, 316211797),
    (99989988, 316211935, 316211937), (99989989, 316211936, 316211939), (99989998, 316211951, 316211953), (99989999, 316211952, 316211955),
    (99998888, 316226007, 316226010), (99998889, 316226009, 316226011), (99998898, 316226023, 316226026), (99998899, 316226025, 316226027),
    (99998988, 316226165, 316226168), (99998989, 316226167, 316226170), (99998998, 316226181, 316226184), (99998999, 316226183, 316226185),
    (99999888, 316227588, 316227591), (99999889, 316227590, 316227593), (99999898, 316227604, 316227607), (99999899, 316227606, 316227608),
    (99999988, 316227747, 316227749), (99999989, 316227748, 316227751), (99999998, 316227762, 316227765), (99999999, 316227764, 316227767)
  ]

private theorem bigBrackets8_cov : bigBrackets8.map Prod.fst = all89Exact 8 := by
  decide +kernel

private theorem bigBrackets8_ok : bigBrackets8.all (checkBracket 1000000000) = true := by
  decide +kernel

private def bigBrackets9 : List (ℕ × ℕ × ℕ) :=
  [
    (888888888, 942809041, 942809042), (888888889, 942809041, 942809043), (888888898, 942809046, 942809047), (888888899, 942809046, 942809048),
    (888888988, 942809094, 942809095), (888888989, 942809094, 942809096), (888888998, 942809099, 942809100), (888888999, 942809099, 942809101),
    (888889888, 942809571, 942809572), (888889889, 942809571, 942809573), (888889898, 942809576, 942809578), (888889899, 942809577, 942809578),
    (888889988, 942809624, 942809626), (888889989, 942809625, 942809626), (888889998, 942809629, 942809631), (888889999, 942809630, 942809631),
    (888898888, 942814344, 942814345), (888898889, 942814344, 942814346), (888898898, 942814349, 942814351), (888898899, 942814350, 942814351),
    (888898988, 942814397, 942814398), (888898989, 942814397, 942814399), (888898998, 942814402, 942814404), (888898999, 942814403, 942814404),
    (888899888, 942814874, 942814876), (888899889, 942814875, 942814876), (888899898, 942814880, 942814881), (888899899, 942814880, 942814882),
    (888899988, 942814927, 942814929), (888899989, 942814928, 942814929), (888899998, 942814933, 942814934), (888899999, 942814933, 942814935),
    (888988888, 942862072, 942862074), (888988889, 942862073, 942862074), (888988898, 942862077, 942862079), (888988899, 942862078, 942862079),
    (888988988, 942862125, 942862127), (888988989, 942862126, 942862127), (888988998, 942862130, 942862132), (888988999, 942862131, 942862133),
    (888989888, 942862602, 942862604), (888989889, 942862603, 942862604), (888989898, 942862608, 942862609), (888989899, 942862608, 942862610),
    (888989988, 942862655, 942862657), (888989989, 942862656, 942862658), (888989998, 942862661, 942862662), (888989999, 942862661, 942862663),
    (888998888, 942867375, 942867377), (888998889, 942867376, 942867377), (888998898, 942867380, 942867382), (888998899, 942867381, 942867382),
    (888998988, 942867428, 942867430), (888998989, 942867429, 942867430), (888998998, 942867433, 942867435), (888998999, 942867434, 942867436),
    (888999888, 942867905, 942867907), (888999889, 942867906, 942867907), (888999898, 942867911, 942867912), (888999899, 942867911, 942867913),
    (888999988, 942867958, 942867960), (888999989, 942867959, 942867961), (888999998, 942867964, 942867965), (888999999, 942867964, 942867966),
    (889888888, 943339222, 943339223), (889888889, 943339222, 943339224), (889888898, 943339227, 943339228), (889888899, 943339227, 943339229),
    (889888988, 943339275, 943339276), (889888989, 943339275, 943339277), (889888998, 943339280, 943339281), (889888999, 943339280, 943339282),
    (889889888, 943339752, 943339753), (889889889, 943339752, 943339754), (889889898, 943339757, 943339758), (889889899, 943339757, 943339759),
    (889889988, 943339805, 943339806), (889889989, 943339805, 943339807), (889889998, 943339810, 943339811), (889889999, 943339810, 943339812),
    (889898888, 943344522, 943344523), (889898889, 943344522, 943344524), (889898898, 943344527, 943344529), (889898899, 943344528, 943344529),
    (889898988, 943344575, 943344576), (889898989, 943344575, 943344577), (889898998, 943344580, 943344582), (889898999, 943344581, 943344582),
    (889899888, 943345052, 943345053), (889899889, 943345052, 943345054), (889899898, 943345057, 943345059), (889899899, 943345058, 943345059),
    (889899988, 943345105, 943345106), (889899989, 943345105, 943345107), (889899998, 943345110, 943345112), (889899999, 943345111, 943345112),
    (889988888, 943392223, 943392225), (889988889, 943392224, 943392225), (889988898, 943392229, 943392230), (889988899, 943392229, 943392231),
    (889988988, 943392276, 943392278), (889988989, 943392277, 943392278), (889988998, 943392282, 943392283), (889988999, 943392282, 943392284),
    (889989888, 943392753, 943392755), (889989889, 943392754, 943392755), (889989898, 943392759, 943392760), (889989899, 943392759, 943392761),
    (889989988, 943392806, 943392808), (889989989, 943392807, 943392808), (889989998, 943392812, 943392813), (889989999, 943392812, 943392814),
    (889998888, 943397523, 943397525), (889998889, 943397524, 943397525), (889998898, 943397529, 943397530), (889998899, 943397529, 943397531),
    (889998988, 943397576, 943397578), (889998989, 943397577, 943397578), (889998998, 943397582, 943397583), (889998999, 943397582, 943397584),
    (889999888, 943398053, 943398055), (889999889, 943398054, 943398055), (889999898, 943398059, 943398060), (889999899, 943398059, 943398061),
    (889999988, 943398106, 943398108), (889999989, 943398107, 943398108), (889999998, 943398112, 943398113), (889999999, 943398112, 943398114),
    (898888888, 948097509, 948097511), (898888889, 948097510, 948097511), (898888898, 948097515, 948097516), (898888899, 948097515, 948097517),
    (898888988, 948097562, 948097564), (898888989, 948097563, 948097564), (898888998, 948097567, 948097569), (898888999, 948097568, 948097569),
    (898889888, 948098037, 948098038), (898889889, 948098037, 948098039), (898889898, 948098042, 948098043), (898889899, 948098042, 948098044),
    (898889988, 948098089, 948098091), (898889989, 948098090, 948098091), (898889998, 948098095, 948098096), (898889999, 948098095, 948098097),
    (898898888, 948102783, 948102784), (898898889, 948102783, 948102785), (898898898, 948102788, 948102790), (898898899, 948102789, 948102790),
    (898898988, 948102836, 948102837), (898898989, 948102836, 948102838), (898898998, 948102841, 948102842), (898898999, 948102841, 948102843),
    (898899888, 948103310, 948103312), (898899889, 948103311, 948103312), (898899898, 948103316, 948103317), (898899899, 948103316, 948103318),
    (898899988, 948103363, 948103365), (898899989, 948103364, 948103365), (898899998, 948103368, 948103370), (898899999, 948103369, 948103370),
    (898988888, 948150245, 948150247), (898988889, 948150246, 948150247), (898988898, 948150250, 948150252), (898988899, 948150251, 948150252),
    (898988988, 948150298, 948150299), (898988989, 948150298, 948150300), (898988998, 948150303, 948150305), (898988999, 948150304, 948150305),
    (898989888, 948150772, 948150774), (898989889, 948150773, 948150774), (898989898, 948150778, 948150779), (898989899, 948150778, 948150780),
    (898989988, 948150825, 948150827), (898989989, 948150826, 948150827), (898989998, 948150830, 948150832), (898989999, 948150831, 948150832),
    (898998888, 948155518, 948155520), (898998889, 948155519, 948155520), (898998898, 948155524, 948155525), (898998899, 948155524, 948155526),
    (898998988, 948155571, 948155573), (898998989, 948155572, 948155573), (898998998, 948155576, 948155578), (898998999, 948155577, 948155578),
    (898999888, 948156046, 948156047), (898999889, 948156046, 948156048), (898999898, 948156051, 948156053), (898999899, 948156052, 948156053),
    (898999988, 948156098, 948156100), (898999989, 948156099, 948156101), (898999998, 948156104, 948156105), (898999999, 948156104, 948156106),
    (899888888, 948624735, 948624736), (899888889, 948624735, 948624737), (899888898, 948624740, 948624741), (899888899, 948624740, 948624742),
    (899888988, 948624787, 948624789), (899888989, 948624788, 948624789), (899888998, 948624793, 948624794), (899888999, 948624793, 948624795),
    (899889888, 948625262, 948625263), (899889889, 948625262, 948625264), (899889898, 948625267, 948625268), (899889899, 948625267, 948625269),
    (899889988, 948625314, 948625316), (899889989, 948625315, 948625316), (899889998, 948625320, 948625321), (899889999, 948625320, 948625322),
    (899898888, 948630005, 948630007), (899898889, 948630006, 948630007), (899898898, 948630011, 948630012), (899898899, 948630011, 948630013),
    (899898988, 948630058, 948630060), (899898989, 948630059, 948630060), (899898998, 948630063, 948630065), (899898999, 948630064, 948630065),
    (899899888, 948630532, 948630534), (899899889, 948630533, 948630534), (899899898, 948630538, 948630539), (899899899, 948630538, 948630540),
    (899899988, 948630585, 948630587), (899899989, 948630586, 948630587), (899899998, 948630590, 948630592), (899899999, 948630591, 948630592),
    (899988888, 948677441, 948677443), (899988889, 948677442, 948677443), (899988898, 948677446, 948677448), (899988899, 948677447, 948677448),
    (899988988, 948677494, 948677495), (899988989, 948677494, 948677496), (899988998, 948677499, 948677500), (899988999, 948677499, 948677501),
    (899989888, 948677968, 948677970), (899989889, 948677969, 948677970), (899989898, 948677973, 948677975), (899989899, 948677974, 948677975),
    (899989988, 948678021, 948678022), (899989989, 948678021, 948678023), (899989998, 948678026, 948678028), (899989999, 948678027, 948678028),
    (899998888, 948682711, 948682713), (899998889, 948682712, 948682714), (899998898, 948682717, 948682718), (899998899, 948682717, 948682719),
    (899998988, 948682764, 948682766), (899998989, 948682765, 948682766), (899998998, 948682769, 948682771), (899998999, 948682770, 948682772),
    (899999888, 948683239, 948683240), (899999889, 948683239, 948683241), (899999898, 948683244, 948683245), (899999899, 948683244, 948683246),
    (899999988, 948683291, 948683293), (899999989, 948683292, 948683293), (899999998, 948683296, 948683298), (899999999, 948683297, 948683299),
    (988888888, 994428925, 994428927), (988888889, 994428926, 994428927), (988888898, 994428930, 994428932), (988888899, 994428931, 994428932),
    (988888988, 994428975, 994428977), (988888989, 994428976, 994428977), (988888998, 994428980, 994428982), (988888999, 994428981, 994428982),
    (988889888, 994429428, 994429429), (988889889, 994429428, 994429430), (988889898, 994429433, 994429434), (988889899, 994429433, 994429435),
    (988889988, 994429478, 994429480), (988889989, 994429479, 994429480), (988889998, 994429483, 994429485), (988889999, 994429484, 994429485),
    (988898888, 994433953, 994433955), (988898889, 994433954, 994433955), (988898898, 994433958, 994433960), (988898899, 994433959, 994433960),
    (988898988, 994434003, 994434005), (988898989, 994434004, 994434005), (988898998, 994434008, 994434010), (988898999, 994434009, 994434010),
    (988899888, 994434456, 994434457), (988899889, 994434456, 994434458), (988899898, 994434461, 994434462), (988899899, 994434461, 994434463),
    (988899988, 994434506, 994434508), (988899989, 994434507, 994434508), (988899998, 994434511, 994434513), (988899999, 994434512, 994434513),
    (988988888, 994479204, 994479205), (988988889, 994479204, 994479206), (988988898, 994479209, 994479210), (988988899, 994479209, 994479211),
    (988988988, 994479254, 994479256), (988988989, 994479255, 994479256), (988988998, 994479259, 994479261), (988988999, 994479260, 994479261),
    (988989888, 994479707, 994479708), (988989889, 994479707, 994479709), (988989898, 994479712, 994479713), (988989899, 994479712, 994479714),
    (988989988, 994479757, 994479758), (988989989, 994479757, 994479759), (988989998, 994479762, 994479763), (988989999, 994479762, 994479764),
    (988998888, 994484232, 994484233), (988998889, 994484232, 994484234), (988998898, 994484237, 994484238), (988998899, 994484237, 994484239),
    (988998988, 994484282, 994484283), (988998989, 994484282, 994484284), (988998998, 994484287, 994484288), (988998999, 994484287, 994484289),
    (988999888, 994484734, 994484736), (988999889, 994484735, 994484736), (988999898, 994484739, 994484741), (988999899, 994484740, 994484741),
    (988999988, 994484785, 994484786), (988999989, 994484785, 994484787), (988999998, 994484790, 994484791), (988999999, 994484790, 994484792),
    (989888888, 994931599, 994931601), (989888889, 994931600, 994931601), (989888898, 994931604, 994931606), (989888899, 994931605, 994931606),
    (989888988, 994931649, 994931651), (989888989, 994931650, 994931651), (989888998, 994931654, 994931656), (989888999, 994931655, 994931656),
    (989889888, 994932102, 994932103), (989889889, 994932102, 994932104), (989889898, 994932107, 994932108), (989889899, 994932107, 994932109),
    (989889988, 994932152, 994932153), (989889989, 994932152, 994932154), (989889998, 994932157, 994932158), (989889999, 994932157, 994932159),
    (989898888, 994936625, 994936626), (989898889, 994936625, 994936627), (989898898, 994936630, 994936631), (989898899, 994936630, 994936632),
    (989898988, 994936675, 994936676), (989898989, 994936675, 994936677), (989898998, 994936680, 994936681), (989898999, 994936680, 994936682),
    (989899888, 994937127, 994937129), (989899889, 994937128, 994937129), (989899898, 994937132, 994937134), (989899899, 994937133, 994937134),
    (989899988, 994937177, 994937179), (989899989, 994937178, 994937179), (989899998, 994937182, 994937184), (989899999, 994937183, 994937184),
    (989988888, 994981853, 994981854), (989988889, 994981853, 994981855), (989988898, 994981858, 994981859), (989988899, 994981858, 994981860),
    (989988988, 994981903, 994981904), (989988989, 994981903, 994981905), (989988998, 994981908, 994981909), (989988999, 994981908, 994981910),
    (989989888, 994982355, 994982357), (989989889, 994982356, 994982357), (989989898, 994982360, 994982362), (989989899, 994982361, 994982362),
    (989989988, 994982405, 994982407), (989989989, 994982406, 994982407), (989989998, 994982410, 994982412), (989989999, 994982411, 994982412),
    (989998888, 994986878, 994986879), (989998889, 994986878, 994986880), (989998898, 994986883, 994986884), (989998899, 994986883, 994986885),
    (989998988, 994986928, 994986930), (989998989, 994986929, 994986930), (989998998, 994986933, 994986935), (989998999, 994986934, 994986935),
    (989999888, 994987380, 994987382), (989999889, 994987381, 994987382), (989999898, 994987385, 994987387), (989999899, 994987386, 994987387),
    (989999988, 994987431, 994987432), (989999989, 994987431, 994987433), (989999998, 994987436, 994987437), (989999999, 994987436, 994987438),
    (998888888, 999444289, 999444291), (998888889, 999444290, 999444291), (998888898, 999444294, 999444296), (998888899, 999444295, 999444296),
    (998888988, 999444339, 999444341), (998888989, 999444340, 999444341), (998888998, 999444344, 999444346), (998888999, 999444345, 999444346),
    (998889888, 999444789, 999444791), (998889889, 999444790, 999444791), (998889898, 999444794, 999444796), (998889899, 999444795, 999444796),
    (998889988, 999444839, 999444841), (998889989, 999444840, 999444841), (998889998, 999444844, 999444846), (998889999, 999444845, 999444846),
    (998898888, 999449292, 999449293), (998898889, 999449292, 999449294), (998898898, 999449297, 999449298), (998898899, 999449297, 999449299),
    (998898988, 999449342, 999449343), (998898989, 999449342, 999449344), (998898998, 999449347, 999449348), (998898999, 999449347, 999449349),
    (998899888, 999449792, 999449794), (998899889, 999449793, 999449794), (998899898, 999449797, 999449799), (998899899, 999449798, 999449799),
    (998899988, 999449842, 999449844), (998899989, 999449843, 999449844), (998899998, 999449847, 999449849), (998899999, 999449848, 999449849),
    (998988888, 999494316, 999494317), (998988889, 999494316, 999494318), (998988898, 999494321, 999494322), (998988899, 999494321, 999494323),
    (998988988, 999494366, 999494367), (998988989, 999494366, 999494368), (998988998, 999494371, 999494372), (998988999, 999494371, 999494373),
    (998989888, 999494816, 999494817), (998989889, 999494816, 999494818), (998989898, 999494821, 999494822), (998989899, 999494821, 999494823),
    (998989988, 999494866, 999494867), (998989989, 999494866, 999494868), (998989998, 999494871, 999494872), (998989999, 999494871, 999494873),
    (998998888, 999499318, 999499320), (998998889, 999499319, 999499320), (998998898, 999499323, 999499325), (998998899, 999499324, 999499325),
    (998998988, 999499368, 999499370), (998998989, 999499369, 999499370), (998998998, 999499373, 999499375), (998998999, 999499374, 999499375),
    (998999888, 999499818, 999499820), (998999889, 999499819, 999499820), (998999898, 999499823, 999499825), (998999899, 999499824, 999499825),
    (998999988, 999499868, 999499870), (998999989, 999499869, 999499870), (998999998, 999499873, 999499875), (998999999, 999499874, 999499875),
    (999888888, 999944442, 999944443), (999888889, 999944442, 999944444), (999888898, 999944447, 999944448), (999888899, 999944447, 999944449),
    (999888988, 999944492, 999944493), (999888989, 999944492, 999944494), (999888998, 999944497, 999944498), (999888999, 999944497, 999944499),
    (999889888, 999944942, 999944943), (999889889, 999944942, 999944944), (999889898, 999944947, 999944948), (999889899, 999944947, 999944949),
    (999889988, 999944992, 999944993), (999889989, 999944992, 999944994), (999889998, 999944997, 999944998), (999889999, 999944997, 999944999),
    (999898888, 999949442, 999949444), (999898889, 999949443, 999949444), (999898898, 999949447, 999949449), (999898899, 999949448, 999949449),
    (999898988, 999949492, 999949494), (999898989, 999949493, 999949494), (999898998, 999949497, 999949499), (999898999, 999949498, 999949499),
    (999899888, 999949942, 999949944), (999899889, 999949943, 999949944), (999899898, 999949947, 999949949), (999899899, 999949948, 999949949),
    (999899988, 999949992, 999949994), (999899989, 999949993, 999949994), (999899998, 999949997, 999949999), (999899999, 999949998, 999949999),
    (999988888, 999994443, 999994445), (999988889, 999994444, 999994445), (999988898, 999994448, 999994450), (999988899, 999994449, 999994450),
    (999988988, 999994493, 999994495), (999988989, 999994494, 999994495), (999988998, 999994498, 999994500), (999988999, 999994499, 999994500),
    (999989888, 999994943, 999994945), (999989889, 999994944, 999994945), (999989898, 999994948, 999994950), (999989899, 999994949, 999994950),
    (999989988, 999994993, 999994995), (999989989, 999994994, 999994995), (999989998, 999994998, 999995000), (999989999, 999994999, 999995000),
    (999998888, 999999443, 999999445), (999998889, 999999444, 999999445), (999998898, 999999448, 999999450), (999998899, 999999449, 999999450),
    (999998988, 999999493, 999999495), (999998989, 999999494, 999999495), (999998998, 999999498, 999999500), (999998999, 999999499, 999999500),
    (999999888, 999999943, 999999945), (999999889, 999999944, 999999945), (999999898, 999999948, 999999950), (999999899, 999999949, 999999950),
    (999999988, 999999993, 999999995), (999999989, 999999994, 999999995), (999999998, 999999998, 1000000000), (999999999, 999999999, 1000000000)
  ]

private theorem bigBrackets9_cov : bigBrackets9.map Prod.fst = all89Exact 9 := by
  decide +kernel
private theorem bigBrackets9_ok : bigBrackets9.all (checkBracket 1000000000) = true := by
  have h1 : (bigBrackets9.take 256).all (checkBracket 1000000000) = true := by decide +kernel
  have h2 : (bigBrackets9.drop 256).all (checkBracket 1000000000) = true := by decide +kernel
  rw [← List.take_append_drop 256 bigBrackets9, List.all_append, h1, h2]; rfl

private lemma large_pref_ok {k P n : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 9)
    (hP : P ∈ all89Exact k) (hdiv : n * n / 1000000000 = P) :
    checkCand n = true := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact big_k1_ok hP hdiv
  · exact checkBracketList_spec (by decide) bigBrackets2_ok (by rw [bigBrackets2_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets3_ok (by rw [bigBrackets3_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets4_ok (by rw [bigBrackets4_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets5_ok (by rw [bigBrackets5_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets6_ok (by rw [bigBrackets6_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets7_ok (by rw [bigBrackets7_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets8_ok (by rw [bigBrackets8_cov]; exact hP) hdiv
  · exact checkBracketList_spec (by decide) bigBrackets9_ok (by rw [bigBrackets9_cov]; exact hP) hdiv

private theorem not_term_billion : ¬ IsTerm 1000000000 := by
  intro h
  have hbad : ¬ ((Nat.digits 10 (1000000000 ^ 2)).filter (fun d => d < 8)).length ≤ 2 := by
    decide +kernel
  exact hbad h.2

private lemma solve_all (n : ℕ) (hle : n ≤ 1000000000) (hterm : IsTerm n) : n ∈ listed := by
  have hpos : 0 < n := hterm.1
  by_cases hbil : n = 1000000000
  · subst hbil
    exact False.elim (not_term_billion hterm)
  have hlt_bil : n < 1000000000 := by omega
  suffices hchk : checkCand n = true from mem_listed_of_checkCand hpos hlt_bil hterm hchk
  by_cases hsmall : n < 1000
  · exact checkRangeAux_spec 999 1 n small_ok (by omega) (by omega)
  by_cases hmed : n < 31623
  · have hsq_lo : 10 ^ 5 ≤ n * n := by nlinarith
    have hsq_hi : n * n < 10 ^ (5 + 4) := by
      have : n * n ≤ 31622 * 31622 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hsc : smallCountFuel (5 + 4) (n * n) ≤ 2 := by
      rw [smallCountFuel_eq 9 (n * n) hsq_hi, ← sq]
      exact hterm.2
    rw [smallCount_split 5 4 (n * n) hsq_lo hsq_hi] at hsc
    by_cases hlow : lowSmall 5 (n * n) ≤ 1
    · exact checkSufFast_spec 5 0 1 0 med_suf_ok n (by omega) (by rw [pow_zero]; exact Nat.mod_one n)
        (by change lowSmall 5 (n * n) ≤ 0 + 1; omega)
    · have hpref0 : smallCountFuel 4 (n * n / 10 ^ 5) = 0 := by omega
      have hP_pos : 0 < n * n / 10 ^ 5 := by omega
      have hP_lt : n * n / 10 ^ 5 < 10 ^ 4 := by omega
      obtain ⟨k, hk1, hk2, hmem⟩ := mem_all89Exact 4 (n * n / 10 ^ 5) hP_pos hP_lt hpref0
      change n * n / 100000 ∈ all89Exact k at hmem
      have hcov : n * n / 100000 ∈ medBrackets.map Prod.fst := by
        rw [med_brackets_cov]
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
        · simp [hmem]
        · simp [hmem]
        · simp [hmem]
        · simp [hmem]
      exact checkBracketList_spec (by decide) med_brackets_ok hcov rfl
  · have hsq_lo : 10 ^ 9 ≤ n * n := by
      have : 31623 * 31623 ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hsq_hi : n * n < 10 ^ (9 + 9) := by
      have : n * n < 1000000000 * 1000000000 := Nat.mul_lt_mul'' hlt_bil hlt_bil
      omega
    have hsc : smallCountFuel (9 + 9) (n * n) ≤ 2 := by
      rw [smallCountFuel_eq 18 (n * n) hsq_hi, ← sq]
      exact hterm.2
    rw [smallCount_split 9 9 (n * n) hsq_lo hsq_hi] at hsc
    by_cases hlow : lowSmall 9 (n * n) ≤ 1
    · exact large_suf_ok hlt_bil hlow
    · have hpref0 : smallCountFuel 9 (n * n / 10 ^ 9) = 0 := by omega
      have hP_pos : 0 < n * n / 10 ^ 9 := by omega
      have hP_lt : n * n / 10 ^ 9 < 10 ^ 9 := by omega
      obtain ⟨k, hk1, hk2, hmem⟩ := mem_all89Exact 9 (n * n / 10 ^ 9) hP_pos hP_lt hpref0
      exact large_pref_ok hk1 hk2 hmem rfl

end OeisA360822H1

theorem OMA.solution : OMA.R_oeis_a360822_R2.H1 :=
  OeisA360822H1.solve_all
