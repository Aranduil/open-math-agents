import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

namespace OMA_Mersenne_H1

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n fuel (d + 1)

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else noDivFrom n n 2

private lemma noDivFrom_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d : ℕ, 2 ≤ d → noDivFrom p fuel d = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    unfold noDivFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      have hsq : d * d ≤ p := Nat.le_of_not_lt h1
      have hlt : d < p := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    · exact noDivFrom_of_prime hp fuel (d + 1) (by omega)

private lemma isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  unfold isPrimeBool
  have h2 := hp.two_le
  rw [if_neg (by omega)]
  exact noDivFrom_of_prime hp p 2 (by omega)

private lemma noDivFrom_sound (n : ℕ) :
    ∀ fuel d : ℕ, 2 ≤ d → noDivFrom n fuel d = true → n ≤ d + fuel →
      ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, hd, _, hfuel, k, hdk, hksq => by
    intro _
    nlinarith
  | fuel + 1, d, hd, h, hfuel, k, hdk, hksq => by
    unfold noDivFrom at h
    by_cases h1 : d * d > n
    · rw [if_pos h1] at h
      intro _
      nlinarith
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h
        exact absurd h (by decide)
      · rw [if_neg h2] at h
        intro hdvd
        by_cases heq : k = d
        · subst heq
          exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact noDivFrom_sound n fuel (d + 1) (by omega) h (by omega) k (by omega) hksq hdvd

private lemma prime_of_isPrimeBool {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hlt : n < 2
  · rw [if_pos hlt] at h
    exact absurd h (by decide)
  · rw [if_neg hlt] at h
    have hnd := noDivFrom_sound n n 2 (by omega) h (by omega)
    by_contra hnp
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    exact hnd n.minFac hmf_p.two_le hmf_sq hmf_dvd

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux a m fuel (e / 2)
      let h2 := (h * h) % m
      if e % 2 = 0 then h2 else (h2 * a) % m

private lemma powModAux_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → powModAux a m fuel e = a ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | fuel + 1, e, he => by
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0
      simp
    · rw [if_neg he0]
      have hlt : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_eq a m fuel (e / 2) hlt]
      by_cases hmod : e % 2 = 0
      · rw [if_pos hmod]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · rw [if_neg hmod]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private lemma not_prime_of_fermat3 {n fuel : ℕ} (h3 : 3 < n) (he : n - 1 < 2 ^ fuel)
    (hf : powModAux 3 n fuel (n - 1) ≠ 1) : ¬ n.Prime := by
  intro hn
  have : Fact n.Prime := ⟨hn⟩
  have h30 : ((3 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hflt := ZMod.pow_card_sub_one_eq_one h30
  have h1 : ((3 ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    simpa [Nat.cast_pow] using hflt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < n)] at h1
  exact hf (by rw [powModAux_eq 3 n fuel (n - 1) he]; exact h1)

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, q ∣ l.prod → ∃ x ∈ l, q ∣ x
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hq.two_le; omega)
  | x :: xs, h => by
    simp only [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hx | hxs
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨y, hy, hdy⟩ := prime_dvd_list_prod hq xs hxs
      exact ⟨y, List.mem_cons_of_mem _ hy, hdy⟩

private lemma prime_of_lucas_list {n a fuel : ℕ} (hn : 1 < n) (hf : n - 1 < 2 ^ fuel)
    (qs : List (ℕ × ℕ))
    (hprod : (qs.map (fun p => p.1 ^ p.2)).prod = n - 1)
    (hprimes : ∀ p ∈ qs, p.1.Prime)
    (hfull : powModAux a n fuel (n - 1) = 1)
    (hsub : qs.all (fun p => powModAux a n fuel ((n - 1) / p.1) != 1) = true) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · have h1 : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn, ← powModAux_eq a n fuel (n - 1) hf]
      exact hfull
    simpa [Nat.cast_pow] using h1
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨x, hx_mem, hq_dvd⟩ := prime_dvd_list_prod hq _ hdvd
    rw [List.mem_map] at hx_mem
    obtain ⟨p, hp_mem, rfl⟩ := hx_mem
    have hqp : q = p.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hprimes p hp_mem)).mp (hq.dvd_of_dvd_pow hq_dvd)
    rw [hqp]
    intro h1
    have h1' : ((a ^ ((n - 1) / p.1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa [Nat.cast_pow] using h1
    have hdivlt : (n - 1) / p.1 < 2 ^ fuel :=
      lt_of_le_of_lt (Nat.div_le_self (n - 1) p.1) hf
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn,
      ← powModAux_eq a n fuel ((n - 1) / p.1) hdivlt] at h1'
    have hne := List.all_eq_true.mp hsub p hp_mem
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne h1'

private lemma prime_of_lucas_small {n a fuel : ℕ} (hn : 1 < n) (hf : n - 1 < 2 ^ fuel)
    (qs : List (ℕ × ℕ))
    (hprod : (qs.map (fun p => p.1 ^ p.2)).prod = n - 1)
    (hprimes : qs.all (fun p => isPrimeBool p.1) = true)
    (hfull : powModAux a n fuel (n - 1) = 1)
    (hsub : qs.all (fun p => powModAux a n fuel ((n - 1) / p.1) != 1) = true) : n.Prime :=
  prime_of_lucas_list hn hf qs hprod
    (fun p hp => prime_of_isPrimeBool (List.all_eq_true.mp hprimes p hp)) hfull hsub

private lemma prime_M31 : (mersenne 31).Prime :=
  prime_of_lucas_small (n := mersenne 31) (a := 7) (fuel := 32) (by decide) (by decide)
    [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_W31 : ((2 ^ 31 + 1) / 3).Prime :=
  prime_of_lucas_small (n := (2 ^ 31 + 1) / 3) (a := 5) (fuel := 32) (by decide) (by decide)
    [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_M61 : (mersenne 61).Prime :=
  prime_of_lucas_small (n := mersenne 61) (a := 37) (fuel := 62) (by decide) (by decide)
    [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_W61 : ((2 ^ 61 + 1) / 3).Prime :=
  prime_of_lucas_small (n := (2 ^ 61 + 1) / 3) (a := 3) (fuel := 62) (by decide) (by decide)
    [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_77158673929 : (77158673929 : ℕ).Prime :=
  prime_of_lucas_small (n := 77158673929) (a := 11) (fuel := 40) (by decide) (by decide)
    [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_M127 : (mersenne 127).Prime := by
  refine prime_of_lucas_list (n := mersenne 127) (a := 43) (fuel := 128) (by decide) (by decide)
    [(2, 1), (3, 3), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1),
     (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_77158673929

private lemma prime_W127 : ((2 ^ 127 + 1) / 3).Prime := by
  refine prime_of_lucas_list (n := (2 ^ 127 + 1) / 3) (a := 3) (fuel := 128) (by decide) (by decide)
    [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1),
     (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_of_isPrimeBool (by decide +kernel)
  · exact prime_77158673929

private def checkOtherRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 =>
    (if isPrimeBool p && (p != 31) && (p != 61) && (p != 67) && (p != 127) then
      let m := 2 ^ p - 1
      let w := (2 ^ p + 1) / 3
      (powModAux 3 m 155 (m - 1) != 1) || (powModAux 3 w 155 (w - 1) != 1)
    else true) && checkOtherRange (p + 1) k

private lemma checkOtherRange_spec :
    ∀ (k lo p : ℕ), checkOtherRange lo k = true → lo ≤ p → p < lo + k →
      isPrimeBool p = true → p ≠ 31 → p ≠ 61 → p ≠ 67 → p ≠ 127 →
      powModAux 3 (mersenne p) 155 (mersenne p - 1) ≠ 1 ∨
      powModAux 3 ((2 ^ p + 1) / 3) 155 ((2 ^ p + 1) / 3 - 1) ≠ 1
  | 0, _, _, _, hlo, hhi, _, _, _, _, _ => by omega
  | k + 1, lo, p, hchk, hlo, hhi, hp, h31, h61, h67, h127 => by
    simp only [checkOtherRange, Bool.and_eq_true] at hchk
    by_cases heq : p = lo
    · subst heq
      have h1 := hchk.1
      have c31 : (p != 31) = true := bne_iff_ne.mpr h31
      have c61 : (p != 61) = true := bne_iff_ne.mpr h61
      have c67 : (p != 67) = true := bne_iff_ne.mpr h67
      have c127 : (p != 127) = true := bne_iff_ne.mpr h127
      simp only [hp, c31, c61, c67, c127, Bool.true_and, ↓reduceIte, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at h1
      simpa [mersenne] using h1
    · exact checkOtherRange_spec k (lo + 1) p hchk.2 (by omega) (by omega) hp h31 h61 h67 h127

private lemma check_other_24_150 : checkOtherRange 24 127 = true := by decide +kernel

private lemma check_M67 : powModAux 3 (mersenne 67) 70 (mersenne 67 - 1) ≠ 1 := by decide +kernel
private lemma check_W67 :
    powModAux 3 ((2 ^ 67 + 1) / 3) 70 ((2 ^ 67 + 1) / 3 - 1) ≠ 1 := by decide +kernel

private lemma not_special_24_150 {p : ℕ} (hp : p.Prime) (hlo : 23 < p) (hhi : p ≤ 150)
    (h31 : p ≠ 31) (h61 : p ≠ 61) (h67 : p ≠ 67) (h127 : p ≠ 127) :
    ¬ Mersenne.Nat.IsSpecialForm p := by
  rintro ⟨k, hk⟩
  have hk8 : k < 8 := by
    by_contra h
    have hge : 8 ≤ k := Nat.le_of_not_lt h
    have h2 : (2 : ℕ) ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    have h4 : (4 : ℕ) ^ 8 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hge
    norm_num at h2 h4
    rcases hk with hEq | hEq | hEq | hEq <;> omega
  interval_cases k <;> norm_num at hk
  all_goals
    rcases hk with rfl | rfl | rfl | rfl <;> try omega
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

end OMA_Mersenne_H1

theorem OMA.solution :
    OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H1_R1.H1 := by
  intro p hhi hp hodd hlo htwo
  by_cases h31 : p = 31
  · subst h31
    exact ⟨OMA_Mersenne_H1.prime_M31, ⟨hodd, OMA_Mersenne_H1.prime_W31⟩,
      ⟨5, Or.inr (Or.inl rfl)⟩⟩
  by_cases h61 : p = 61
  · subst h61
    exact ⟨OMA_Mersenne_H1.prime_M61, ⟨hodd, OMA_Mersenne_H1.prime_W61⟩,
      ⟨3, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  by_cases h127 : p = 127
  · subst h127
    exact ⟨OMA_Mersenne_H1.prime_M127, ⟨hodd, OMA_Mersenne_H1.prime_W127⟩,
      ⟨7, Or.inr (Or.inl rfl)⟩⟩
  by_cases h67 : p = 67
  · subst h67
    have hMnp : ¬ (mersenne 67).Prime :=
      OMA_Mersenne_H1.not_prime_of_fermat3 (by decide) (by decide) OMA_Mersenne_H1.check_M67
    have hWnp : ¬ Mersenne.Nat.GivesWagstaffPrime 67 := by
      rintro ⟨_, hw⟩
      exact OMA_Mersenne_H1.not_prime_of_fermat3 (by decide) (by decide) OMA_Mersenne_H1.check_W67 hw
    rcases htwo with ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hW, _⟩
    · exact absurd hM hMnp
    · exact absurd hM hMnp
    · exact absurd hW hWnp
  have hns := OMA_Mersenne_H1.not_special_24_150 hp hlo hhi h31 h61 h67 h127
  have hM3 : 3 < mersenne p := by
    have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    unfold mersenne
    omega
  have hMlt : mersenne p - 1 < 2 ^ 155 := by
    have hle : 2 ^ p ≤ 2 ^ 155 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ p := Nat.pos_of_ne_zero (by positivity)
    unfold mersenne
    omega
  have hW3 : 3 < (2 ^ p + 1) / 3 := by
    have h16 : 2 ^ 4 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hWlt : (2 ^ p + 1) / 3 - 1 < 2 ^ 155 := by
    have hle : 2 ^ p ≤ 2 ^ 155 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hor := OMA_Mersenne_H1.checkOtherRange_spec 127 24 p OMA_Mersenne_H1.check_other_24_150
    (by omega) (by omega) (OMA_Mersenne_H1.isPrimeBool_of_prime hp) h31 h61 h67 h127
  rcases htwo with ⟨hM, hW⟩ | ⟨_, hS⟩ | ⟨_, hS⟩
  · rcases hor with hfM | hfW
    · exact absurd hM (OMA_Mersenne_H1.not_prime_of_fermat3 hM3 hMlt hfM)
    · exact absurd hW.2 (OMA_Mersenne_H1.not_prime_of_fermat3 hW3 hWlt hfW)
  · exact absurd hS hns
  · exact absurd hS hns
