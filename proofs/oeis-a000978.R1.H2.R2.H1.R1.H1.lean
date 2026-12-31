import OMAReductions.R_oeis_a000978_R1_H2_R2_H1_R1

/-!
Proof of oeis-a000978.R1.H2.R2.H1.R1.H1.
For every prime p with 3 < p <= 300, either W p is certified prime (directly if W p < 500
or via a Pratt certificate table for p in 11..199) or W p fails the Vrba-Reix test directly.
-/

namespace OeisA000978R2H1Proof

open OMA.S_oeis_a000978

private lemma three_dvd_two_pow_add_one : ∀ {p : ℕ}, Odd p → 3 ∣ 2 ^ p + 1 := by
  rintro p ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) + 1 = 4 * (2 ^ (2 * k + 1) + 1) - 3 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hpow]
    rcases ih with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      have hpos : 1 ≤ 2 ^ (2 * k + 1) + 1 := Nat.succ_pos _
      rw [hm] at hpos
      omega
    refine ⟨4 * m - 1, ?_⟩
    rw [hm]
    omega

private lemma three_mul_W {p : ℕ} (hp : Odd p) : 3 * W p = 2 ^ p + 1 :=
  Nat.mul_div_cancel' (three_dvd_two_pow_add_one hp)

private lemma W_odd_and_ge {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    Odd (W p) ∧ 11 ≤ W p := by
  have hodd : Odd p := (hp.eq_two_or_odd).resolve_left (by omega) |> Nat.odd_iff.mpr
  have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
  have hpow32 : 32 ≤ 2 ^ p := by
    have h5 : 5 ≤ p := by omega
    exact le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h5)
  have h3W := three_mul_W hodd
  have h8 : 8 ∣ 2 ^ p := by
    rw [show p = (p - 3) + 3 by omega, pow_add]
    exact ⟨2 ^ (p - 3), by ring⟩
  rcases h8 with ⟨k, hk⟩
  have hodd_rhs : (2 ^ p + 1) % 2 = 1 := by rw [hk]; omega
  have hWodd : Odd (W p) := by
    rw [Nat.odd_iff]
    omega
  exact ⟨hWodd, by omega⟩

private lemma S_val_eq_nat (m : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∀ i : ℕ, (S m i).val =
      ((fun s => (s * s + (m - 2)) % m)^[i] ((3 * ((m + 1) / 2)) % m)) := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hinv2 : (2 : ZMod m)⁻¹ = (((m + 1) / 2 : ℕ) : ZMod m) := by
    have hgcd : Nat.gcd (2 : ZMod m).val m = 1 := by
      rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
      exact Nat.coprime_two_left.mpr hm_odd
    have hmul_inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
      simpa [hgcd] using ZMod.mul_inv_eq_gcd (2 : ZMod m)
    have h2 : 2 * ((m + 1) / 2) = m + 1 := by
      rcases hm_odd with ⟨k, rfl⟩
      omega
    have hmul_nat : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
      calc (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m)
        _ = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by push_cast; rfl
        _ = ((m + 1 : ℕ) : ZMod m) := by rw [h2]
        _ = 1 := by push_cast; simp
    calc (2 : ZMod m)⁻¹ = 1 * (2 : ZMod m)⁻¹ := (one_mul _).symm
      _ = (((m + 1) / 2 : ℕ) : ZMod m) * (2 : ZMod m) * (2 : ZMod m)⁻¹ := by
        rw [mul_comm (((m + 1) / 2 : ℕ) : ZMod m) 2, hmul_nat]
      _ = (((m + 1) / 2 : ℕ) : ZMod m) * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := mul_assoc _ _ _
      _ = (((m + 1) / 2 : ℕ) : ZMod m) := by rw [hmul_inv, mul_one]
  intro i
  induction i with
  | zero =>
    simp only [S, Function.iterate_zero, id_eq, hinv2]
    rw [show (3 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = ((3 * ((m + 1) / 2) : ℕ) : ZMod m) from by
      push_cast; rfl]
    exact ZMod.val_natCast m (3 * ((m + 1) / 2))
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hsub : S m (i + 1) = S m i * S m i + ((m - 2 : ℕ) : ZMod m) := by
      simp only [S, sq]
      have hm2 : ((m - 2 : ℕ) : ZMod m) = (-2 : ZMod m) := by
        have h1 : (m - 2) + 2 = m := by omega
        have h2 : (((m - 2) + 2 : ℕ) : ZMod m) = 0 := by rw [h1]; simp
        push_cast at h2
        exact eq_neg_of_add_eq_zero_left h2
      rw [hm2, sub_eq_add_neg]
    rw [hsub]
    have hnat : S m i * S m i + ((m - 2 : ℕ) : ZMod m) =
        (((S m i).val * (S m i).val + (m - 2) : ℕ) : ZMod m) := by
      push_cast
      simp
    rw [hnat, ZMod.val_natCast, ih]

private def vrFail (p : ℕ) : Bool :=
  let m := W p
  let s0 := (3 * ((m + 1) / 2)) % m
  decide (((fun s => (s * s + (m - 2)) % m)^[p - 1] s0) ≠ s0)

private lemma S_ne_of_vrFail {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (h : vrFail p = true) :
    S (W p) (p - 1) ≠ S (W p) 0 := by
  obtain ⟨hodd, hge⟩ := W_odd_and_ge hp h3
  intro heq
  have hval := congrArg ZMod.val heq
  rw [S_val_eq_nat (W p) hodd (by omega) (p - 1), S_val_eq_nat (W p) hodd (by omega) 0] at hval
  exact of_decide_eq_true h hval

private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | k + 1, acc, e, b, m =>
    if e = 0 then acc
    else modPowFuel k (if e % 2 = 1 then acc * b % m else acc) (e / 2) (b * b % m) m

private lemma modPowFuel_eq : ∀ (k acc e b m : ℕ), 1 < m → e < 2 ^ k → acc < m →
    modPowFuel k acc e b m = (acc * b ^ e) % m
  | 0, acc, e, b, m, _, he, hacc => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa [modPowFuel] using (Nat.mod_eq_of_lt hacc).symm
  | k + 1, acc, e, b, m, hm, he, hacc => by
    by_cases he0 : e = 0
    · subst he0
      simp [modPowFuel, Nat.mod_eq_of_lt hacc]
    · rw [modPowFuel, if_neg he0]
      have he2 : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      have hacc' : (if e % 2 = 1 then acc * b % m else acc) < m := by
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact hacc
      rw [modPowFuel_eq k _ (e / 2) (b * b % m) m hm he2 hacc']
      have hpow : (b * b % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
        rw [Nat.pow_mod, show b * b = b ^ 2 by ring, Nat.mod_mod, ← Nat.pow_mod]
      split_ifs with hparity
      · calc ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
          _ = ((acc * b % m) * ((b * b % m) ^ (e / 2) % m)) % m := by
            rw [Nat.mul_mod (acc * b % m), Nat.mod_mod]
          _ = ((acc * b % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
          _ = ((acc * b) * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ (2 * (e / 2) + 1)) % m := by rw [← pow_mul, pow_succ', mul_assoc]
          _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) + 1 = e by omega]
      · calc (acc * (b * b % m) ^ (e / 2)) % m
          _ = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod acc]
          _ = (acc % m * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
          _ = (acc * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← pow_mul]
          _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) = e by omega]

private def isSmallPrime (q : ℕ) : Bool :=
  decide (q < 500 ∧ q.Prime)

private def checkEntry (proven : List ℕ) (n a : ℕ) (ps dqs : List ℕ) : Bool :=
  decide (1 < n) &&
  decide (n < 2 ^ 205) &&
  decide (ps.prod = n - 1) &&
  ps.all (fun q => decide (q ∈ dqs)) &&
  dqs.all (fun q => isSmallPrime q || decide (q ∈ proven)) &&
  decide (modPowFuel 205 1 (n - 1) (a % n) n = 1) &&
  dqs.all (fun q => decide (modPowFuel 205 1 ((n - 1) / q) (a % n) n ≠ 1))

private lemma checkEntry_sound (proven : List ℕ) (n a : ℕ) (ps dqs : List ℕ)
    (hprov : ∀ x ∈ proven, x.Prime) (hchk : checkEntry proven n a ps dqs = true) :
    n.Prime := by
  simp only [checkEntry, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hn1_b, hnb_b⟩, hprod_b⟩, hps_sub⟩, hdqs_pr⟩, hpow1_b⟩, hpowq_b⟩
  have hn1 : 1 < n := of_decide_eq_true hn1_b
  have hnb : n < 2 ^ 205 := of_decide_eq_true hnb_b
  have hprod : ps.prod = n - 1 := of_decide_eq_true hprod_b
  have hpow1 : modPowFuel 205 1 (n - 1) (a % n) n = 1 := of_decide_eq_true hpow1_b
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have hpow_zmod : ∀ e : ℕ, e < 2 ^ 205 →
      ((a : ZMod n) ^ e).val = modPowFuel 205 1 e (a % n) n := by
    intro e he
    rw [modPowFuel_eq 205 1 e (a % n) n hn1 he hn1, one_mul, ← Nat.pow_mod,
      ← ZMod.val_natCast, Nat.cast_pow]
  have ha1 : (a : ZMod n) ^ (n - 1) = 1 := by
    apply ZMod.val_injective
    rw [hpow_zmod (n - 1) (by omega), hpow1, ZMod.val_one]
  refine lucas_primality n (a : ZMod n) ha1 ?_
  intro q hq hqdvd
  have hqdvd_prod : q ∣ ps.prod := hprod ▸ hqdvd
  have hmem : ∃ r ∈ ps, q ∣ r := by
    clear hprod hprod_b hpowq_b ha1 hps_sub hdqs_pr hpow1 hpow1_b
    induction ps with
    | nil =>
      simp only [List.prod_nil] at hqdvd_prod
      exact absurd (Nat.dvd_one.mp hqdvd_prod) hq.ne_one
    | cons r rs ih =>
      rw [List.prod_cons] at hqdvd_prod
      rcases hq.dvd_mul.mp hqdvd_prod with hr | hrs
      · exact ⟨r, List.mem_cons_self, hr⟩
      · rcases ih hrs with ⟨x, hx, hqx⟩
        exact ⟨x, List.mem_cons_of_mem r hx, hqx⟩
  rcases hmem with ⟨r, hr_ps, hqr⟩
  have hr_dqs : r ∈ dqs := of_decide_eq_true (List.all_eq_true.mp hps_sub r hr_ps)
  have hr_prime : r.Prime := by
    have hdisj := List.all_eq_true.mp hdqs_pr r hr_dqs
    rcases Bool.or_eq_true_iff.mp hdisj with hsm | hpr
    · exact (of_decide_eq_true hsm).2
    · exact hprov r (of_decide_eq_true hpr)
  have hqr_eq : q = r := ((hr_prime.dvd_iff_eq hq.ne_one).mp hqr).symm
  subst hqr_eq
  have hne1 : modPowFuel 205 1 ((n - 1) / q) (a % n) n ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp hpowq_b q hr_dqs)
  intro heq
  apply hne1
  rw [← hpow_zmod ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega), heq, ZMod.val_one]

private def checkPratt (proven : List ℕ) : List (ℕ × ℕ × List ℕ × List ℕ) → Bool
  | [] => true
  | (n, a, ps, dqs) :: rest => checkEntry proven n a ps dqs && checkPratt (n :: proven) rest

private lemma checkPratt_sound :
    ∀ (table : List (ℕ × ℕ × List ℕ × List ℕ)) (proven : List ℕ),
      (∀ x ∈ proven, x.Prime) → checkPratt proven table = true →
      ∀ e ∈ table, e.1.Prime
  | [], _, _, _, _, he => nomatch he
  | (n, a, ps, dqs) :: rest, proven, hprov, hchk, e, he => by
    simp only [checkPratt, Bool.and_eq_true] at hchk
    have hn : n.Prime := checkEntry_sound proven n a ps dqs hprov hchk.1
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hn
    · exact checkPratt_sound rest (n :: proven) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hn
        · exact hprov x hx') hchk.2 e hrest

private lemma prime_of_mem_table (table : List (ℕ × ℕ × List ℕ × List ℕ))
    (hchk : checkPratt [] table = true) (n : ℕ)
    (hmem : n ∈ table.map Prod.fst) : n.Prime := by
  rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
  exact checkPratt_sound table [] (fun _ h => nomatch h) hchk e he

private def prattTable : List (ℕ × ℕ × List ℕ × List ℕ) :=
[
  (683, 5, [2, 11, 31], [2, 11, 31]),
  (2731, 3, [2, 3, 5, 7, 13], [2, 3, 5, 7, 13]),
  (43691, 6, [2, 5, 17, 257], [2, 5, 17, 257]),
  (174763, 17, [2, 3, 3, 7, 19, 73], [2, 3, 7, 19, 73]),
  (2796203, 5, [2, 23, 89, 683], [2, 23, 89, 683]),
  (715827883, 5, [2, 3, 7, 11, 31, 151, 331], [2, 3, 7, 11, 31, 151, 331]),
  (5419, 3, [2, 3, 3, 7, 43], [2, 3, 7, 43]),
  (2932031007403, 3, [2, 3, 7, 7, 43, 127, 337, 5419], [2, 3, 7, 43, 127, 337, 5419]),
  (1321, 13, [2, 2, 2, 3, 5, 11], [2, 3, 5, 11]),
  (768614336404564651, 3, [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321], [2, 3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]),
  (8191, 17, [2, 3, 3, 5, 7, 13], [2, 3, 5, 7, 13]),
  (121369, 7, [2, 2, 2, 3, 13, 389], [2, 3, 13, 389]),
  (22366891, 3, [2, 3, 3, 5, 7, 13, 2731], [2, 3, 5, 7, 13, 2731]),
  (201487636602438195784363, 3, [2, 3, 7, 79, 2731, 8191, 121369, 22366891], [2, 3, 7, 79, 2731, 8191, 121369, 22366891]),
  (601, 7, [2, 2, 2, 3, 5, 5], [2, 3, 5]),
  (1801, 11, [2, 2, 2, 3, 3, 5, 5], [2, 3, 5]),
  (4051, 10, [2, 3, 3, 3, 3, 5, 5], [2, 3, 5]),
  (8101, 6, [2, 2, 3, 3, 3, 3, 5, 5], [2, 3, 5]),
  (268501, 6, [2, 2, 3, 5, 5, 5, 179], [2, 3, 5, 179]),
  (845100400152152934331135470251, 6, [2, 5, 5, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501], [2, 5, 11, 31, 41, 101, 251, 601, 1801, 4051, 8101, 268501]),
  (92737, 5, [2, 2, 2, 2, 2, 2, 3, 3, 7, 23], [2, 3, 7, 23]),
  (1289, 6, [2, 2, 2, 7, 23], [2, 7, 23]),
  (649657, 5, [2, 2, 2, 3, 3, 7, 1289], [2, 3, 7, 1289]),
  (699053, 2, [2, 2, 174763], [2, 174763]),
  (77158673929, 11, [2, 2, 2, 3, 3, 3, 7, 73, 699053], [2, 3, 7, 73, 699053]),
  (56713727820156410577229101238628035243, 3, [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929], [2, 3, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]),
  (1163, 5, [2, 7, 83], [2, 7, 83]),
  (2657, 3, [2, 2, 2, 2, 2, 83], [2, 83]),
  (155377, 5, [2, 2, 2, 2, 3, 3, 13, 83], [2, 3, 13, 83]),
  (2711, 7, [2, 5, 271], [2, 5, 271]),
  (623531, 2, [2, 5, 23, 2711], [2, 5, 23, 2711]),
  (1247063, 5, [2, 623531], [2, 623531]),
  (13455809771, 6, [2, 5, 13, 83, 1247063], [2, 5, 13, 83, 1247063]),
  (4049, 3, [2, 2, 2, 2, 11, 23], [2, 11, 23]),
  (4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7], [2, 5, 7]),
  (8963, 2, [2, 4481], [2, 4481]),
  (19628971, 2, [2, 3, 5, 73, 8963], [2, 3, 5, 73, 8963]),
  (2812085643403, 3, [2, 3, 3, 3, 7, 379, 19628971], [2, 3, 7, 379, 19628971]),
  (11248342573613, 2, [2, 2, 2812085643403], [2, 2812085643403]),
  (57912614113275649087721, 6, [2, 2, 2, 5, 83, 383, 4049, 11248342573613], [2, 5, 83, 383, 4049, 11248342573613]),
  (62357403192785191176690552862561408838653121833643, 5, [2, 167, 499, 1163, 2657, 155377, 13455809771, 57912614113275649087721], [2, 167, 499, 1163, 2657, 155377, 13455809771, 57912614113275649087721]),
  (2281, 7, [2, 2, 2, 3, 5, 19], [2, 3, 5, 19]),
  (524287, 3, [2, 3, 3, 3, 7, 19, 73], [2, 3, 7, 19, 73]),
  (2531, 2, [2, 5, 11, 23], [2, 5, 11, 23]),
  (420778751, 7, [2, 5, 5, 5, 5, 7, 19, 2531], [2, 5, 7, 19, 2531]),
  (2216897, 3, [2, 2, 2, 2, 2, 2, 11, 47, 67], [2, 11, 47, 67]),
  (17735177, 3, [2, 2, 2, 2216897], [2, 2216897]),
  (30327152671, 3, [2, 3, 3, 5, 19, 17735177], [2, 3, 5, 19, 17735177]),
  (1153, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3], [2, 3]),
  (59957, 2, [2, 2, 13, 1153], [2, 13, 1153]),
  (983, 5, [2, 491], [2, 491]),
  (414991, 6, [2, 3, 3, 3, 5, 29, 53], [2, 3, 5, 29, 53]),
  (2489947, 3, [2, 3, 414991], [2, 3, 414991]),
  (88114244437, 2, [2, 2, 3, 3, 983, 2489947], [2, 3, 983, 2489947]),
  (3011347479614249131, 11, [2, 3, 5, 19, 59957, 88114244437], [2, 3, 5, 19, 59957, 88114244437]),
  (1046183622564446793972631570534611069350392574077339085483, 5, [2, 11, 31, 191, 2281, 174763, 524287, 420778751, 30327152671, 3011347479614249131], [2, 11, 31, 191, 2281, 174763, 524287, 420778751, 30327152671, 3011347479614249131]),
  (5347, 3, [2, 3, 3, 3, 3, 3, 11], [2, 3, 11]),
  (20857, 10, [2, 2, 2, 3, 11, 79], [2, 3, 11, 79]),
  (153649, 7, [2, 2, 2, 2, 3, 3, 11, 97], [2, 3, 11, 97]),
  (599479, 6, [2, 3, 11, 31, 293], [2, 3, 11, 31, 293]),
  (757, 2, [2, 2, 3, 3, 3, 7], [2, 3, 7]),
  (1451, 2, [2, 5, 5, 29], [2, 5, 29]),
  (220553, 3, [2, 2, 2, 19, 1451], [2, 19, 1451]),
  (33057806959, 3, [2, 3, 3, 11, 757, 220553], [2, 3, 11, 757, 220553]),
  (29527, 3, [2, 3, 7, 19, 37], [2, 3, 7, 19, 37]),
  (81197, 2, [2, 2, 53, 383], [2, 53, 383]),
  (71925114571, 2, [2, 3, 5, 29527, 81197], [2, 3, 5, 29527, 81197]),
  (242099935645987, 3, [2, 3, 3, 11, 17, 71925114571], [2, 3, 11, 17, 71925114571]),
  (267823007376498379256993682056860433753700498963798805883563, 3, [2, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987], [2, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987])
]

private def prattPrimes : List ℕ := prattTable.map Prod.fst

private lemma prattTable_ok : checkPratt [] prattTable = true := by
  decide +kernel

theorem verify_le_300 (p : ℕ) (hhi : p ≤ 300) (hp : p.Prime) (h3 : 3 < p)
    (hvr : S (W p) (p - 1) = S (W p) 0) : (W p).Prime := by
  have hall : (List.range 301).all (fun n =>
      !(decide (3 < n) && decide n.Prime) ||
        ((isSmallPrime (W n) || decide (W n ∈ prattPrimes)) || vrFail n)) = true := by
    decide +kernel
  have hmem : p ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hp_ok := List.all_eq_true.mp hall p hmem
  have hcond : (decide (3 < p) && decide p.Prime) = true := by
    simp [h3, hp]
  rw [hcond] at hp_ok
  have hres : ((isSmallPrime (W p) || decide (W p ∈ prattPrimes)) || vrFail p) = true := by
    simpa using hp_ok
  rcases Bool.or_eq_true_iff.mp hres with hpr | hfail
  · rcases Bool.or_eq_true_iff.mp hpr with hsm | htab
    · exact (of_decide_eq_true hsm).2
    · exact prime_of_mem_table prattTable prattTable_ok (W p) (of_decide_eq_true htab)
  · exact absurd hvr (S_ne_of_vrFail hp h3 hfail)

end OeisA000978R2H1Proof

theorem OMA.solution : OMA.R_oeis_a000978_R1_H2_R2_H1_R1.H1 := by
  intro p hhi hp h3 hvr
  exact OeisA000978R2H1Proof.verify_le_300 p hhi hp h3 hvr
