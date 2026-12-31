import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-!
# Even order for non-abelian finite simple groups of order at most 100

Proves `OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1`:
every non-abelian finite simple group `S` with `Nat.card S ≤ 100` has even order.

Every odd integer `n ≤ 100` is either `1` (giving a trivial commutative group),
a prime power `p ^ k` with `k ≥ 1` (contradicting simplicity since a nontrivial finite
`p`-group has nontrivial center), or divisible by a prime power `p ^ k ‖ n` with
`1 ≤ k`, `p ^ k < n`, and no divisor `d > 1` of `n / p ^ k` congruent to `1 (mod p)`,
forcing a unique normal proper nontrivial Sylow `p`-subgroup by Sylow's theorem.
-/

namespace OddSimple100

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

private lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun m hm1 hm2 hdvd => ?_⟩
  have h1 := h.2 m hm2
  rcases h1 with hlt | hrem
  · omega
  · exact hrem (Nat.mod_eq_zero_of_dvd hdvd)

private def isPP (n : ℕ) : ℕ × ℕ :=
  match n with
  | 3 => (3, 1) | 5 => (5, 1) | 7 => (7, 1) | 9 => (3, 2) | 11 => (11, 1)
  | 13 => (13, 1) | 17 => (17, 1) | 19 => (19, 1) | 23 => (23, 1) | 25 => (5, 2)
  | 27 => (3, 3) | 29 => (29, 1) | 31 => (31, 1) | 37 => (37, 1) | 41 => (41, 1)
  | 43 => (43, 1) | 47 => (47, 1) | 49 => (7, 2) | 53 => (53, 1) | 59 => (59, 1)
  | 61 => (61, 1) | 67 => (67, 1) | 71 => (71, 1) | 73 => (73, 1) | 79 => (79, 1)
  | 81 => (3, 4) | 83 => (83, 1) | 89 => (89, 1) | 97 => (97, 1)
  | _ => (0, 0)

private def sylWit (n : ℕ) : ℕ × ℕ :=
  match n with
  | 15 => (5, 1) | 21 => (7, 1) | 33 => (11, 1) | 35 => (7, 1) | 39 => (13, 1)
  | 45 => (5, 1) | 51 => (17, 1) | 55 => (11, 1) | 57 => (19, 1) | 63 => (7, 1)
  | 65 => (13, 1) | 69 => (23, 1) | 75 => (5, 2) | 77 => (11, 1) | 85 => (17, 1)
  | 87 => (29, 1) | 91 => (13, 1) | 93 => (31, 1) | 95 => (19, 1) | 99 => (11, 1)
  | _ => (0, 0)

private def checkOdd (n : ℕ) : Bool :=
  if n % 2 != 1 then true
  else if n ≤ 1 then true
  else
    let (p, k) := isPP n
    if p != 0 then
      isPrimeB p && 1 ≤ k && n == p ^ k
    else
      let (q, j) := sylWit n
      let qj := q ^ j
      let m := n / qj
      isPrimeB q && 1 ≤ j && n % qj == 0 && n % (qj * q) != 0 && qj < n &&
        (List.range (m + 1)).all (fun d => d == 0 || m % d != 0 || d % q != 1 || d == 1)

private lemma checkOdd_all : (List.range 101).all checkOdd = true := by decide

private lemma odd_le_100_cases (n : ℕ) (hn : n ≤ 100) (hodd : n % 2 = 1) :
    n ≤ 1 ∨
    (∃ p k, p.Prime ∧ 1 ≤ k ∧ n = p ^ k) ∨
    (∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ ¬ (p ^ (k + 1) ∣ n) ∧ p ^ k < n ∧
      ∀ d, d ∣ (n / p ^ k) → d % p = 1 → d = 1) := by
  have hc : checkOdd n = true :=
    List.all_eq_true.mp checkOdd_all n (List.mem_range.mpr (by omega))
  unfold checkOdd at hc
  have hmod1 : (n % 2 != 1) = false := by simp [hodd]
  rw [hmod1] at hc
  simp only [Bool.false_eq_true, ↓reduceIte] at hc
  by_cases h1 : n ≤ 1
  · exact Or.inl h1
  · simp only [h1, ↓reduceIte] at hc
    by_cases hpp : (isPP n).1 = 0
    · right; right
      have heq0 : ((isPP n).1 != 0) = false := by simp [hpp]
      rw [heq0] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hc
      refine ⟨(sylWit n).1, (sylWit n).2, prime_of_isPrimeB hc.1.1.1.1.1, hc.1.1.1.1.2,
        Nat.dvd_of_mod_eq_zero hc.1.1.1.2, ?_, hc.1.2, ?_⟩
      · intro hd
        rw [pow_succ] at hd
        exact hc.1.1.2 (Nat.mod_eq_zero_of_dvd hd)
      · intro d hdvd hdm
        have hpos : 0 < n / (sylWit n).1 ^ (sylWit n).2 :=
          Nat.div_pos hc.1.2.le (pow_pos (prime_of_isPrimeB hc.1.1.1.1.1).pos _)
        have hd_le : d ≤ n / (sylWit n).1 ^ (sylWit n).2 := Nat.le_of_dvd hpos hdvd
        have hd_ne0 : d ≠ 0 := fun h0 => hpos.ne' (zero_dvd_iff.mp (h0 ▸ hdvd))
        have hall := hc.2 d (by omega)
        rcases hall with ((h0 | hnd) | hnm) | h1'
        · exact absurd h0 hd_ne0
        · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hnd
        · exact absurd hdm hnm
        · exact h1'
    · right; left
      have hne : ((isPP n).1 != 0) = true := by simp [hpp]
      rw [hne] at hc
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨(isPP n).1, (isPP n).2, prime_of_isPrimeB hc.1.1, hc.1.2, hc.2⟩

private lemma not_comm_of_card_le_one (S : Type) [Group S] [Finite S]
    (h1 : Nat.card S ≤ 1) (hnc : ¬ IsMulCommutative S) : False := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at h1
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp h1
  exact hnc ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

private lemma not_simple_of_prime_pow (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hcard : Nat.card S = p ^ k)
    (hnc : ¬ IsMulCommutative S) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p S := IsPGroup.of_card hcard
  have hgt1 : 1 < Nat.card S := by
    rw [hcard]
    exact one_lt_pow₀ hp.one_lt (by omega)
  let _ : Fintype S := Fintype.ofFinite S
  have : Nontrivial S := by
    rw [Nat.card_eq_fintype_card] at hgt1
    exact Fintype.one_lt_card_iff_nontrivial.mp hgt1
  have : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
  have hne_bot : Subgroup.center S ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := exists_pair_ne (Subgroup.center S)
    rw [hbot, Subgroup.mem_bot] at hx hy
    exact hxy (Subtype.ext (hx.trans hy.symm))
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left hne_bot
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have ha : a ∈ Subgroup.center S := by rw [htop]; trivial
  exact ((Subgroup.mem_center_iff.mp ha) b).symm

private lemma not_simple_of_unique_sylow (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ Nat.card S) (hndvd : ¬ p ^ (k + 1) ∣ Nat.card S)
    (hlt : p ^ k < Nat.card S)
    (huniq : ∀ d, d ∣ (Nat.card S / p ^ k) → d % p = 1 → d = 1) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hfac : (Nat.card S).factorization p = k := by
    have hge : k ≤ (Nat.card S).factorization p :=
      (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd
    have hlt' : ¬ (k + 1 ≤ (Nat.card S).factorization p) := by
      intro h
      exact hndvd ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr h)
    omega
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hPcard : Nat.card (P : Subgroup S) = p ^ k := by
    rw [Sylow.card_eq_multiplicity P, hfac]
  have hidx : (P : Subgroup S).index = Nat.card S / p ^ k := by
    have hlag := Subgroup.card_mul_index (P : Subgroup S)
    rw [hPcard] at hlag
    have hp_pos : 0 < p ^ k := pow_pos hp.pos k
    exact Nat.eq_div_of_mul_eq_right hp_pos.ne' hlag
  have hsdvd : Nat.card (Sylow p S) ∣ Nat.card S / p ^ k := by
    rw [← hidx]
    exact Sylow.card_dvd_index P
  have hsmod : Nat.card (Sylow p S) % p = 1 := by
    have hm := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hm
    exact hm
  have hs1 : Nat.card (Sylow p S) = 1 := huniq _ hsdvd hsmod
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  have : Subsingleton (Sylow p S) := by
    rw [Nat.card_eq_fintype_card] at hs1
    exact Fintype.card_le_one_iff_subsingleton.mp hs1.le
  have hnorm : (P : Subgroup S).Normal := Sylow.normal_of_subsingleton P
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup S) hnorm with hbot | htop
  · have h1 : Nat.card (P : Subgroup S) = 1 := by
      rw [hbot]
      exact Subgroup.card_bot
    rw [hPcard] at h1
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    omega
  · have htop_card : Nat.card (P : Subgroup S) = Nat.card S := by
      rw [htop]
      exact Subgroup.card_top
    omega

end OddSimple100

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro S _ _ _ hle hnc
  by_contra hneven
  have hodd : Nat.card S % 2 = 1 := by
    rw [Nat.even_iff] at hneven
    omega
  rcases OddSimple100.odd_le_100_cases (Nat.card S) hle hodd with h1 | hpp | hsyl
  · exact OddSimple100.not_comm_of_card_le_one S h1 hnc
  · rcases hpp with ⟨p, k, hp, hk, hcard⟩
    exact OddSimple100.not_simple_of_prime_pow S p k hp hk hcard hnc
  · rcases hsyl with ⟨p, k, hp, hk, hdvd, hndvd, hlt, huniq⟩
    exact OddSimple100.not_simple_of_unique_sylow S p k hp hk hdvd hndvd hlt huniq
