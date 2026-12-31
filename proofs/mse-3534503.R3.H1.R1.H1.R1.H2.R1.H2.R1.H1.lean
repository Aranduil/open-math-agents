import OMAReductions.R_mse_3534503_R3_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.P_mse_3534503_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1

open Finset

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    match e with
    | 0 => acc % m
    | _ =>
      let acc' := match e % 2 with
        | 1 => (acc * b) % m
        | _ => acc
      powModAux fuel ((b * b) % m) (e / 2) m acc'

private lemma powModAux_eq (fuel b e m acc : ℕ) (he : e < 2 ^ fuel) :
    powModAux fuel b e m acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    cases e with
    | zero => simp [powModAux]
    | succ e' =>
      have hhalf : (e' + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      simp only [powModAux]
      cases hmod : (e' + 1) % 2 with
      | zero =>
        rw [ih _ _ _ hhalf]
        have he_eq : e' + 1 = 2 * ((e' + 1) / 2) := by omega
        conv_rhs => rw [he_eq, pow_mul]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1; rw [← sq]; rfl
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        change powModAux fuel (b * b % m) ((e' + 1) / 2) m (acc * b % m) = _
        rw [ih _ _ _ hhalf]
        have he_eq : e' + 1 = 2 * ((e' + 1) / 2) + 1 := by omega
        conv_rhs => rw [he_eq, pow_add, pow_one, pow_mul]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1; rw [← sq]; ring

private def powMod (b e m : ℕ) : ℕ := powModAux 10 b e m 1

private lemma powMod_eq (b e m : ℕ) (he : e < 1024) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq 10 b e m 1 (by simpa using he), one_mul]

private lemma geom_sum_mul_sub (p r : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ range r, p ^ i) = p ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
    have h2 : p ^ r ≤ p * p ^ r := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (p - 1) * p ^ r + p ^ r = p * p ^ r := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel h2]
    rw [pow_succ']
    omega

private def oddPrimes600 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private def oddPrimes600_1200 : List ℕ :=
  [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
   691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
   809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
   907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
   1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
   1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
   1181, 1187, 1193]

private def oddPrimes1200 : List ℕ := oddPrimes600 ++ oddPrimes600_1200

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private lemma mem_oddPrimes1200_aux :
    (List.range 61).all (fun a =>
      (List.range 20).all (fun b =>
        let n := 20 * a + b
        Nat.ble n 2 || Nat.blt 1200 n || oddPrimes1200.contains n ||
          smallDivs.any (fun d => Nat.blt d n && (n % d == 0)))) = true := by
  decide +kernel

private lemma mem_oddPrimes1200 {n : ℕ} (hn3 : 2 < n) (hn1200 : n ≤ 1200) (hp : n.Prime) :
    n ∈ oddPrimes1200 := by
  have ha : n / 20 ∈ List.range 61 := List.mem_range.mpr (by omega)
  have hb : n % 20 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp mem_oddPrimes1200_aux (n / 20) ha
  have h := List.all_eq_true.mp h1 (n % 20) hb
  have hdiv : 20 * (n / 20) + n % 20 = n := by omega
  dsimp only at h
  rw [hdiv] at h
  simp only [Bool.or_eq_true, Nat.ble_eq, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  rcases h with ((hle | hgt) | hin) | ⟨d, hd_mem, hd_lt, hd_mod⟩
  · omega
  · omega
  · exact hin
  · have hd2 : 2 ≤ d := smallDivs_ge2 d hd_mem
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd_mod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma mem_oddPrimes600 {n : ℕ} (hn3 : 2 < n) (hn600 : n ≤ 600) (hp : n.Prime) :
    n ∈ oddPrimes600 := by
  have h := mem_oddPrimes1200 hn3 (by omega) hp
  rw [oddPrimes1200, List.mem_append] at h
  rcases h with h1 | h2
  · exact h1
  · have : ∀ x ∈ oddPrimes600_1200, 600 < x := by decide
    have := this n h2
    omega

private lemma mem_oddPrimes600_1200 {n : ℕ} (hn600 : 600 < n) (hn1200 : n ≤ 1200) (hp : n.Prime) :
    n ∈ oddPrimes600_1200 := by
  have h := mem_oddPrimes1200 (by omega) hn1200 hp
  rw [oddPrimes1200, List.mem_append] at h
  rcases h with h1 | h2
  · have : ∀ x ∈ oddPrimes600, x ≤ 600 := by decide
    have := this n h1
    omega
  · exact h2

private def tripleOk (p q r : ℕ) : Bool :=
  !(Nat.blt q p && ((p - 1) % r != 0)) ||
    (powMod p r q != 1) || (powMod p r (q * q) != 1) || (powMod p r (q * q * q) != 1)

set_option maxRecDepth 8192 in
private lemma check_all_triples :
    oddPrimes1200.all (fun q =>
      oddPrimes600.all (fun r =>
        !(Nat.blt r q && ((q - 1) % r == 0)) ||
          oddPrimes600_1200.all (fun p => tripleOk p q r))) = true := by
  decide +kernel

private theorem main_proof : OMA.R_mse_3534503_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p q r a hp600 hp1200 hp hq hr hr2 hrq hqp hrq1 hrp1 hra _hgcd heq
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hr_odd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hr600 : r ≤ 600 := by
    have h2dvd : 2 ∣ q - 1 := by omega
    have hcop : Nat.Coprime 2 r := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hr_odd)
    have h2rdvd : 2 * r ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hrq1
    have hle : 2 * r ≤ q - 1 := Nat.le_of_dvd (by omega) h2rdvd
    omega
  have hp_mem : p ∈ oddPrimes600_1200 := mem_oddPrimes600_1200 hp600 hp1200 hp
  have hq_mem : q ∈ oddPrimes1200 := mem_oddPrimes1200 (by omega) (by omega) hq
  have hr_mem : r ∈ oddPrimes600 := mem_oddPrimes600 hr2 hr600 hr
  have hq1m : (q - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hrq1
  have hp1m : (p - 1) % r ≠ 0 := fun h => hrp1 (Nat.dvd_of_mod_eq_zero h)
  have h1 := List.all_eq_true.mp check_all_triples q hq_mem
  have h2 := List.all_eq_true.mp h1 r hr_mem
  have hqr_b : (Nat.blt r q && ((q - 1) % r == 0)) = true := by
    simp [Nat.blt_eq, hrq, hq1m]
  rw [hqr_b] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 p hp_mem
  unfold tripleOk at h3
  have hqp_b : (Nat.blt q p && ((p - 1) % r != 0)) = true := by
    simp [Nat.blt_eq, hqp, hp1m]
  rw [hqp_b] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq] at h3
  have ha3 : 3 ≤ a := by omega
  have hq3_dvd_pr : q ^ 3 ∣ p ^ r - 1 := by
    have hq3_dvd_sum : q ^ 3 ∣ ∑ i ∈ range r, p ^ i := by
      rw [heq]; exact pow_dvd_pow q ha3
    rw [← geom_sum_mul_sub p r (by omega)]
    exact dvd_mul_of_dvd_right hq3_dvd_sum (p - 1)
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hmod_one : ∀ m : ℕ, 1 < m → m ∣ p ^ r - 1 → p ^ r % m = 1 := by
    intro m hm hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hpr_eq : p ^ r = m * k + 1 := by omega
    rw [hpr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hq2 : 2 ≤ q := hq.two_le
  have hm1 : p ^ r % q = 1 :=
    hmod_one q (by omega) (dvd_trans ⟨q ^ 2, by ring⟩ hq3_dvd_pr)
  have hm2 : p ^ r % (q * q) = 1 :=
    hmod_one (q * q) (by nlinarith) (dvd_trans ⟨q, by ring⟩ hq3_dvd_pr)
  have hm3 : p ^ r % (q * q * q) = 1 :=
    hmod_one (q * q * q) (by nlinarith) (by convert hq3_dvd_pr using 1; ring)
  rw [powMod_eq p r q (by omega), powMod_eq p r (q * q) (by omega),
      powMod_eq p r (q * q * q) (by omega)] at h3
  rcases h3 with (h | h) | h
  · exact h hm1
  · exact h hm2
  · exact h hm3

end OMA.P_mse_3534503_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R3_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mse_3534503_R3_H1_R1_H1_R1_H2_R1_H2_R1_H1.main_proof
