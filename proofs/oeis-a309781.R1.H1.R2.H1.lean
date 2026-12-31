import OMAReductions.R_oeis_a309781_R1_H1_R2
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `oeis-a309781.R1.H1.R2.H1` by single-prime swaps modulo 3, 5, and 7.
When all odd prime divisors of squarefree even `B` lie in one residue class `r = (2 * B) % 3`,
either some small prime `q ≡ r (mod 3)` is missing from `oddPF B` (giving `t = 2 * (B / p) * q < 2 * B`),
or `oddPF B` contains a complete set of nonzero residues modulo 5 (for `r = 1`) or modulo 7
(for `r = 2`, with the unique small case `B = 1870` handled by `t = 3230`), allowing a single swap
`t = (B / p) * q < 2 * B` with `q = 11` or `q = 13`.
-/

namespace OMA.P_oeis_a309781_R1_H1_R2_H1

open OMA.S_oeis_a309781 Finset

private lemma mem_oddPF_iff {m p : ℕ} (hm : m ≠ 0) :
    p ∈ oddPF m ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  unfold oddPF
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
  tauto

private lemma good_of_mod_eq {m p d : ℕ} (hd2 : 2 ≤ d) (hdp : d < p) (hmod : m % d = p % d) :
    Good m p := by
  refine ⟨p - d, by omega, by omega, ?_⟩
  have hsub : (p : ℤ) - ((p - d : ℕ) : ℤ) = (d : ℤ) := by omega
  rw [hsub]
  have hm_int : (m : ℤ) % (d : ℤ) = (p : ℤ) % (d : ℤ) := by
    exact_mod_cast hmod
  have hdiff : ((d : ℤ)) ∣ ((m : ℤ) - (p : ℤ)) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hm_int, sub_self, Int.zero_emod]
  obtain ⟨c, hc⟩ := hdiff
  refine ⟨c + 1, ?_⟩
  have hsub2 : (m : ℤ) - ((p - d : ℕ) : ℤ) = (m : ℤ) - (p : ℤ) + (d : ℤ) := by omega
  rw [hsub2, hc]
  ring

private lemma squarefree_div_prime {B p : ℕ} (_hBpos : 0 < B) (hsq : Squarefree B)
    (hp : p.Prime) (hdvd : p ∣ B) : ¬ p ∣ B / p := by
  intro hdiv
  have hmul : p * (B / p) = B := Nat.mul_div_cancel' hdvd
  have hp2 : p * p ∣ B := by
    obtain ⟨c, hc⟩ := hdiv
    exact ⟨c, by rw [← hmul, hc]; ring⟩
  exact hp.not_isUnit (hsq p hp2)

private lemma oddPF_swap_single {B p q : ℕ} (hBpos : 0 < B) (_heven : Even B) (hsq : Squarefree B)
    (hp_mem : p ∈ oddPF B) (hq : q.Prime) (hq2 : q ≠ 2) (hq_not : q ∉ oddPF B) :
    oddPF ((B / p) * q) = insert q ((oddPF B).erase p) := by
  have hp_info := (mem_oddPF_iff hBpos.ne').mp hp_mem
  have hmul : p * (B / p) = B := Nat.mul_div_cancel' hp_info.2.2
  have hBp_pos : 0 < B / p := Nat.div_pos (Nat.le_of_dvd hBpos hp_info.2.2) hp_info.1.pos
  have hnp_Bp : ¬ p ∣ B / p := squarefree_div_prime hBpos hsq hp_info.1 hp_info.2.2
  have hnq_B : ¬ q ∣ B := fun h => hq_not ((mem_oddPF_iff hBpos.ne').mpr ⟨hq, hq2, h⟩)
  have ht_pos : 0 < (B / p) * q := Nat.mul_pos hBp_pos hq.pos
  ext r
  rw [mem_oddPF_iff ht_pos.ne', Finset.mem_insert, Finset.mem_erase, mem_oddPF_iff hBpos.ne']
  constructor
  · rintro ⟨hr_pr, hr2, hr_dvd⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h2
    · right
      have hr_dvd_B : r ∣ B := dvd_trans h1 ⟨p, by linarith⟩
      refine ⟨?_, hr_pr, hr2, hr_dvd_B⟩
      rintro rfl
      exact hnp_Bp h1
    · left
      rcases hq.eq_one_or_self_of_dvd r h2 with hr1 | rfl
      · exact (hr_pr.ne_one hr1).elim
      · rfl
  · rintro (rfl | ⟨hrp, hr_pr, hr2, hr_dvd_B⟩)
    · exact ⟨hq, hq2, dvd_mul_left r _⟩
    · refine ⟨hr_pr, hr2, dvd_mul_of_dvd_left ?_ q⟩
      rw [← hmul] at hr_dvd_B
      rcases hr_pr.dvd_mul.mp hr_dvd_B with h1 | h2
      · rcases hp_info.1.eq_one_or_self_of_dvd r h1 with hr1 | rfl
        · exact (hr_pr.ne_one hr1).elim
        · exact (hrp rfl).elim
      · exact h2

private lemma oddPF_mul_two {m : ℕ} (hm : m ≠ 0) : oddPF (2 * m) = oddPF m := by
  ext r
  rw [mem_oddPF_iff (by omega), mem_oddPF_iff hm]
  constructor
  · rintro ⟨hr_pr, hr2, hr_dvd⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h2
    · rcases Nat.prime_two.eq_one_or_self_of_dvd r h1 with h | h
      · exact (hr_pr.ne_one h).elim
      · exact (hr2 h).elim
    · exact ⟨hr_pr, hr2, h2⟩
  · rintro ⟨hr_pr, hr2, hr_dvd⟩
    exact ⟨hr_pr, hr2, dvd_mul_of_dvd_right hr_dvd 2⟩

private lemma even_div_odd_prime {B p : ℕ} (heven : Even B) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ B) : Even (B / p) := by
  have h2B : 2 ∣ B := even_iff_two_dvd.mp heven
  have hmul : p * (B / p) = B := Nat.mul_div_cancel' hdvd
  rw [← hmul] at h2B
  rcases Nat.prime_two.dvd_mul.mp h2B with h1 | h2
  · rcases hp.eq_one_or_self_of_dvd 2 h1 with h | h
    · omega
    · exact (hp2 h.symm).elim
  · exact even_iff_two_dvd.mpr h2

private lemma swap_double {B p q : ℕ} (hBpos : 0 < B) (heven : Even B) (hsq : Squarefree B)
    (hB3 : ¬ 3 ∣ B) (hunif : ∀ r ∈ oddPF B, r % 3 = (2 * B) % 3)
    (hp_mem : p ∈ oddPF B) (hq : q.Prime) (hq3 : 3 < q) (hq_mod : q % 3 = (2 * B) % 3)
    (hq_not : q ∉ oddPF B) (hqp : q < p) :
    ∃ t : ℕ, t < 2 * B ∧ Even t ∧ (oddPF t).card = (oddPF B).card ∧
      ∀ r ∈ oddPF t, Good t r := by
  have hp_info := (mem_oddPF_iff hBpos.ne').mp hp_mem
  have hmul : p * (B / p) = B := Nat.mul_div_cancel' hp_info.2.2
  have hBp_pos : 0 < B / p := Nat.div_pos (Nat.le_of_dvd hBpos hp_info.2.2) hp_info.1.pos
  let t := 2 * ((B / p) * q)
  have ht_lt : t < 2 * B := by
    calc
      t = 2 * (B / p) * q := by ring
      _ < 2 * (B / p) * p := Nat.mul_lt_mul_of_pos_left hqp (by omega)
      _ = 2 * (p * (B / p)) := by ring
      _ = 2 * B := by rw [hmul]
  have ht_even : Even t := ⟨(B / p) * q, by ring⟩
  have hodd : oddPF t = insert q ((oddPF B).erase p) := by
    rw [oddPF_mul_two (Nat.mul_pos hBp_pos hq.pos).ne']
    exact oddPF_swap_single hBpos heven hsq hp_mem hq (by omega) hq_not
  have hcard : (oddPF t).card = (oddPF B).card := by
    rw [hodd, Finset.card_insert_of_notMem (by
      intro h; exact hq_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hp_mem]
    have hpos_c : 0 < (oddPF B).card := Finset.card_pos.mpr ⟨p, hp_mem⟩
    omega
  have hp_mod : p % 3 = (2 * B) % 3 := hunif p hp_mem
  have ht_mod3 : t % 3 = (2 * B) % 3 := by
    have h1 : (2 * ((B / p) * q)) % 3 = (2 * ((B / p) * p)) % 3 := by
      rw [Nat.mul_mod, Nat.mul_mod (B / p) q 3, hq_mod, ← hp_mod,
        ← Nat.mul_mod (B / p) p 3, ← Nat.mul_mod]
    have h2 : (B / p) * p = B := by rw [mul_comm, hmul]
    rw [h1, h2]
  refine ⟨t, ht_lt, ht_even, hcard, fun r hr => ?_⟩
  rw [hodd] at hr
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact good_of_mod_eq (d := 3) (by omega) hq3 (by rw [ht_mod3, hq_mod])
  · have hr_mem : r ∈ oddPF B := Finset.mem_of_mem_erase hr'
    have hr_info := (mem_oddPF_iff hBpos.ne').mp hr_mem
    have hr_mod : r % 3 = (2 * B) % 3 := hunif r hr_mem
    have hr3 : 3 < r := by
      have : r ≠ 3 := fun heq => hB3 (heq ▸ hr_info.2.2)
      have := hr_info.1.two_le
      omega
    exact good_of_mod_eq (d := 3) (by omega) hr3 (by rw [ht_mod3, hr_mod])

private lemma swap_single {B p q d : ℕ} (hBpos : 0 < B) (heven : Even B) (hsq : Squarefree B)
    (hB3 : ¬ 3 ∣ B) (hunif : ∀ r ∈ oddPF B, r % 3 = (2 * B) % 3)
    (hp_mem : p ∈ oddPF B) (hq : q.Prime) (hq2 : q ≠ 2) (hq_mod3 : q % 3 = B % 3)
    (hq_not : q ∉ oddPF B) (hq_lt : q < 2 * p)
    (hd_pr : d.Prime) (hdq : d < q) (hd_nB : ¬ d ∣ B) (hBp_mod : B % d = p % d) :
    ∃ t : ℕ, t < 2 * B ∧ Even t ∧ (oddPF t).card = (oddPF B).card ∧
      ∀ r ∈ oddPF t, Good t r := by
  have hp_info := (mem_oddPF_iff hBpos.ne').mp hp_mem
  have hmul : p * (B / p) = B := Nat.mul_div_cancel' hp_info.2.2
  have hBp_pos : 0 < B / p := Nat.div_pos (Nat.le_of_dvd hBpos hp_info.2.2) hp_info.1.pos
  let t := (B / p) * q
  have ht_lt : t < 2 * B := by
    calc
      t = (B / p) * q := rfl
      _ < (B / p) * (2 * p) := Nat.mul_lt_mul_of_pos_left hq_lt hBp_pos
      _ = 2 * (p * (B / p)) := by ring
      _ = 2 * B := by rw [hmul]
  have ht_even : Even t := (even_div_odd_prime heven hp_info.1 hp_info.2.1 hp_info.2.2).mul_right q
  have hodd : oddPF t = insert q ((oddPF B).erase p) :=
    oddPF_swap_single hBpos heven hsq hp_mem hq hq2 hq_not
  have hcard : (oddPF t).card = (oddPF B).card := by
    rw [hodd, Finset.card_insert_of_notMem (by
      intro h; exact hq_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hp_mem]
    have hpos_c : 0 < (oddPF B).card := Finset.card_pos.mpr ⟨p, hp_mem⟩
    omega
  have hp_mod3 : p % 3 = (2 * B) % 3 := hunif p hp_mem
  have ht_mod3 : t % 3 = (2 * B) % 3 := by
    have hB3_ne : B % 3 ≠ 0 := fun h => hB3 (Nat.dvd_of_mod_eq_zero h)
    have hmul_mod : (p * (B / p)) % 3 = B % 3 := by rw [hmul]
    rw [Nat.mul_mod] at hmul_mod
    have hBp3 : (B / p) % 3 = 2 := by
      have hB12 : B % 3 = 1 ∨ B % 3 = 2 := by omega
      rcases hB12 with hB1 | hB2
      · have hp2 : p % 3 = 2 := by omega
        rw [hp2, hB1] at hmul_mod
        omega
      · have hp1 : p % 3 = 1 := by omega
        rw [hp1, hB2] at hmul_mod
        omega
    change ((B / p) * q) % 3 = (2 * B) % 3
    rw [Nat.mul_mod, hBp3, hq_mod3]
    omega
  have ht_modd : t % d = q % d := by
    have h1 : d ∣ (p * (B / p) - p) := by
      rw [hmul]
      have hge : p ≤ B := Nat.le_of_dvd hBpos hp_info.2.2
      have : (B - p) % d = 0 := by
        have hB_eq := (Nat.div_add_mod B d).symm
        have hp_eq := (Nat.div_add_mod p d).symm
        have hdiv_le : p / d ≤ B / d := Nat.div_le_div_right hge
        have : B - p = d * (B / d - p / d) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [this, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero this
    have h2 : p * (B / p) - p = p * (B / p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [h2] at h1
    have hndp : ¬ d ∣ p := fun h => hd_nB (dvd_trans h hp_info.2.2)
    have hdiv_sub : d ∣ B / p - 1 := by
      rcases hd_pr.dvd_mul.mp h1 with hdp | hsub
      · exact (hndp hdp).elim
      · exact hsub
    have hBp_mod1 : (B / p) % d = 1 := by
      obtain ⟨c, hc⟩ := hdiv_sub
      have hBp_eq : B / p = d * c + 1 := by omega
      rw [hBp_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hd_pr.one_lt]
    change ((B / p) * q) % d = q % d
    rw [Nat.mul_mod, hBp_mod1, one_mul, Nat.mod_mod]
  refine ⟨t, ht_lt, ht_even, hcard, fun r hr => ?_⟩
  rw [hodd] at hr
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact good_of_mod_eq hd_pr.two_le hdq ht_modd
  · have hr_mem : r ∈ oddPF B := Finset.mem_of_mem_erase hr'
    have hr_info := (mem_oddPF_iff hBpos.ne').mp hr_mem
    have hr_mod : r % 3 = (2 * B) % 3 := hunif r hr_mem
    have hr3 : 3 < r := by
      have : r ≠ 3 := fun heq => hB3 (heq ▸ hr_info.2.2)
      have := hr_info.1.two_le
      omega
    exact good_of_mod_eq (d := 3) (by omega) hr3 (by rw [ht_mod3, hr_mod])

private lemma exists_gt_of_subset_bound {S T : Finset ℕ} (hcard : T.card < S.card)
    (hsub : ∀ p ∈ S, p ≤ q → p ∈ T) : ∃ p ∈ S, q < p := by
  by_contra h
  push Not at h
  have hST : S ⊆ T := fun p hp => hsub p hp (h p hp)
  exact absurd (Finset.card_le_card hST) (by omega)

private lemma eq_two_mul_prod_oddPF {B : ℕ} (hBpos : 0 < B) (heven : Even B) (hsq : Squarefree B) :
    B = 2 * ∏ p ∈ oddPF B, p := by
  have hprod_pf : ∏ p ∈ B.primeFactors, p = B := by
    have hrad : ∀ n : ℕ, Squarefree n → ∏ p ∈ n.primeFactors, p = n := by
      intro n hn
      have hn0 : n ≠ 0 := hn.ne_zero
      have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
        have h := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact h
      calc
        ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          have hpos : 1 ≤ n.factorization p := hpr.dvd_iff_one_le_factorization hn0 |>.mp hdvd
          have hle : n.factorization p ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ n.factorization p := by omega
            have hsqp : p * p ∣ n := by
              rw [← sq]
              exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
            exact hpr.not_isUnit (hn p hsqp)
          have heq1 : n.factorization p = 1 := by omega
          rw [heq1, pow_one]
        _ = n := hfac
    exact hrad B hsq
  have h2mem : 2 ∈ B.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hBpos.ne'⟩
  have hpart : B.primeFactors = insert 2 (oddPF B) := by
    ext p
    simp only [oddPF, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hp, h2⟩
    · rintro (rfl | ⟨hp, _⟩)
      · exact h2mem
      · exact hp
  have h2not : 2 ∉ oddPF B := by simp [oddPF]
  calc
    B = ∏ p ∈ B.primeFactors, p := hprod_pf.symm
    _ = ∏ p ∈ insert 2 (oddPF B), p := by rw [hpart]
    _ = 2 * ∏ p ∈ oddPF B, p := Finset.prod_insert h2not

private lemma odd_card_of_mod3_two {B : ℕ} (hBpos : 0 < B) (heven : Even B) (hsq : Squarefree B)
    (hB3 : B % 3 = 1) (hunif : ∀ p ∈ oddPF B, p % 3 = 2) : (oddPF B).card % 2 = 1 := by
  have hBeq := eq_two_mul_prod_oddPF hBpos heven hsq
  have hprod_mod : (∏ p ∈ oddPF B, p) % 3 = (2 ^ (oddPF B).card) % 3 := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p % 3 = 2) → (∏ p ∈ S, p) % 3 = (2 ^ S.card) % 3 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
          Nat.mul_mod, hs a (Finset.mem_insert_self a s),
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
        simp [Nat.mul_mod]
    exact haux (oddPF B) hunif
  have h1 : (2 * 2 ^ (oddPF B).card) % 3 = 1 := by
    calc
      (2 * 2 ^ (oddPF B).card) % 3 = (2 * ((2 ^ (oddPF B).card) % 3)) % 3 := by
        simp [Nat.mul_mod]
      _ = (2 * ((∏ p ∈ oddPF B, p) % 3)) % 3 := by rw [← hprod_mod]
      _ = (2 * ∏ p ∈ oddPF B, p) % 3 := by simp [Nat.mul_mod]
      _ = B % 3 := by rw [← hBeq]
      _ = 1 := hB3
  have hpow : ∀ n : ℕ, (2 * 2 ^ n) % 3 = if n % 2 = 0 then 2 else 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have hmul : 2 * 2 ^ (n + 1) = 2 * (2 * 2 ^ n) := by ring
      rw [hmul, Nat.mul_mod, ih]
      split_ifs <;> omega
  rw [hpow] at h1
  split_ifs at h1 with h
  · omega
  · omega

private lemma witness_1870 :
    3230 < 2 * 1870 ∧ Even 3230 ∧ (oddPF 3230).card = 3 ∧ ∀ r ∈ oddPF 3230, Good 3230 r := by
  have hodd : oddPF 3230 = {5, 17, 19} := by
    have hfac : (3230 : ℕ) = 2 * 5 * 17 * 19 := by norm_num
    ext r
    rw [mem_oddPF_iff (by norm_num)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hr2, hdvd⟩
      rw [hfac] at hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | h19
      · rcases hr.dvd_mul.mp h1 with h2 | h17
        · rcases hr.dvd_mul.mp h2 with h3 | h5
          · rcases Nat.prime_two.eq_one_or_self_of_dvd r h3 with h | h
            · exact (hr.ne_one h).elim
            · exact (hr2 h).elim
          · rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd r h5 with h | h
            · exact (hr.ne_one h).elim
            · exact Or.inl h
        · rcases (by decide : Nat.Prime 17).eq_one_or_self_of_dvd r h17 with h | h
          · exact (hr.ne_one h).elim
          · exact Or.inr (Or.inl h)
      · rcases (by decide : Nat.Prime 19).eq_one_or_self_of_dvd r h19 with h | h
        · exact (hr.ne_one h).elim
        · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl) <;> refine ⟨by decide, by decide, by omega⟩
  refine ⟨by norm_num, ⟨1615, by norm_num⟩, by rw [hodd]; decide, fun r hr => ?_⟩
  rw [hodd] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact good_of_mod_eq (d := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact good_of_mod_eq (d := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact good_of_mod_eq (d := 13) (by norm_num) (by norm_num) (by norm_num)

private lemma prime_mod3_eq1_le {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    (p ≤ 7 → p ∈ ({} : Finset ℕ) ∨ p = 7) ∧
    (p ≤ 13 → p ∈ ({7} : Finset ℕ) ∨ p = 13) ∧
    (p ≤ 19 → p ∈ ({7, 13} : Finset ℕ) ∨ p = 19) ∧
    (p ≤ 31 → p ∈ ({7, 13, 19} : Finset ℕ) ∨ p = 31) := by
  have h : ∀ n : Fin 32, n.val.Prime → n.val % 3 = 1 →
      (n.val ≤ 7 → n.val = 7) ∧ (n.val ≤ 13 → n.val = 7 ∨ n.val = 13) ∧
      (n.val ≤ 19 → n.val = 7 ∨ n.val = 13 ∨ n.val = 19) ∧
      (n.val ≤ 31 → n.val = 7 ∨ n.val = 13 ∨ n.val = 19 ∨ n.val = 31) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle; right; exact (h ⟨p, by omega⟩ hp hmod).1 hle
  · intro hle; rcases (h ⟨p, by omega⟩ hp hmod).2.1 hle with h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hmod).2.2.1 hle with h1 | h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hmod).2.2.2 hle with h1 | h1 | h1 | h1 <;> (dsimp at h1; simp [h1])

private lemma prime_mod3_eq2_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 3 = 2) :
    (p ≤ 5 → p = 5) ∧
    (p ≤ 11 → p ∈ ({5} : Finset ℕ) ∨ p = 11) ∧
    (p ≤ 17 → p ∈ ({5, 11} : Finset ℕ) ∨ p = 17) ∧
    (p ≤ 23 → p ∈ ({5, 11, 17} : Finset ℕ) ∨ p = 23) ∧
    (p ≤ 29 → p ∈ ({5, 11, 17, 23} : Finset ℕ) ∨ p = 29) ∧
    (p ≤ 41 → p ∈ ({5, 11, 17, 23, 29} : Finset ℕ) ∨ p = 41) ∧
    (p ≤ 47 → p ∈ ({5, 11, 17, 23, 29, 41} : Finset ℕ) ∨ p = 47) := by
  have h : ∀ n : Fin 48, n.val.Prime → n.val ≠ 2 → n.val % 3 = 2 →
      (n.val ≤ 5 → n.val = 5) ∧
      (n.val ≤ 11 → n.val = 5 ∨ n.val = 11) ∧
      (n.val ≤ 17 → n.val = 5 ∨ n.val = 11 ∨ n.val = 17) ∧
      (n.val ≤ 23 → n.val = 5 ∨ n.val = 11 ∨ n.val = 17 ∨ n.val = 23) ∧
      (n.val ≤ 29 → n.val = 5 ∨ n.val = 11 ∨ n.val = 17 ∨ n.val = 23 ∨ n.val = 29) ∧
      (n.val ≤ 41 → n.val = 5 ∨ n.val = 11 ∨ n.val = 17 ∨ n.val = 23 ∨ n.val = 29 ∨ n.val = 41) ∧
      (n.val ≤ 47 → n.val = 5 ∨ n.val = 11 ∨ n.val = 17 ∨ n.val = 23 ∨ n.val = 29 ∨ n.val = 41 ∨ n.val = 47) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hle; exact (h ⟨p, by omega⟩ hp hp2 hmod).1 hle
  · intro hle; rcases (h ⟨p, by omega⟩ hp hp2 hmod).2.1 hle with h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hp2 hmod).2.2.1 hle with h1 | h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hp2 hmod).2.2.2.1 hle with h1 | h1 | h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hp2 hmod).2.2.2.2.1 hle with h1 | h1 | h1 | h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hp2 hmod).2.2.2.2.2.1 hle with h1 | h1 | h1 | h1 | h1 | h1 <;> (dsimp at h1; simp [h1])
  · intro hle; rcases (h ⟨p, by omega⟩ hp hp2 hmod).2.2.2.2.2.2 hle with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> (dsimp at h1; simp [h1])

private lemma h1_proof :
    ∀ B : ℕ, 0 < B → Even B → Squarefree B → ¬ 3 ∣ B → 3 ≤ (oddPF B).card →
      (∀ p ∈ oddPF B, p % 3 = (2 * B) % 3) → (∃ p ∈ oddPF B, ¬ Good B p) →
      ∃ t : ℕ, t < 2 * B ∧ Even t ∧ (oddPF t).card = (oddPF B).card ∧
        ∀ p ∈ oddPF t, Good t p := by
  intro B hBpos heven hsq hB3 hcard hunif _
  have hB3_ne : B % 3 ≠ 0 := fun h => hB3 (Nat.dvd_of_mod_eq_zero h)
  rcases (show B % 3 = 1 ∨ B % 3 = 2 by omega) with hB1 | hB2
  · -- Case 1: B % 3 = 1, all p ∈ oddPF B have p % 3 = 2
    have h2B3 : (2 * B) % 3 = 2 := by omega
    have hunif2 : ∀ p ∈ oddPF B, p % 3 = 2 := fun p hp => by rw [hunif p hp, h2B3]
    have hodd_c : (oddPF B).card % 2 = 1 := odd_card_of_mod3_two hBpos heven hsq hB1 hunif2
    have h7not : ¬ 7 ∣ B := by
      intro h7
      have h7mem : 7 ∈ oddPF B := (mem_oddPF_iff hBpos.ne').mpr ⟨by decide, by decide, h7⟩
      have := hunif2 7 h7mem
      norm_num at this
    have h13not : 13 ∉ oddPF B := fun h => by
      have := hunif2 13 h; norm_num at this
    by_cases h5 : 5 ∈ oddPF B
    · by_cases h11 : 11 ∈ oddPF B
      · by_cases h17 : 17 ∈ oddPF B
        · by_cases hc3 : (oddPF B).card = 3
          · have hSeq : oddPF B = {5, 11, 17} := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc3]; decide) |>.symm
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hBeq : B = 1870 := by
              rw [eq_two_mul_prod_oddPF hBpos heven hsq, hSeq]
              decide
            obtain ⟨hlt, hev, hct, hgt⟩ := witness_1870
            exact ⟨3230, by omega, hev, by omega, hgt⟩
          · have hc5 : 5 ≤ (oddPF B).card := by omega
            by_cases h23 : 23 ∈ oddPF B
            · by_cases h29 : 29 ∈ oddPF B
              · have hB7_ne : B % 7 ≠ 0 := fun h => h7not (Nat.dvd_of_mod_eq_zero h)
                have hB7_cases : B % 7 = 1 ∨ B % 7 = 2 ∨ B % 7 = 3 ∨ B % 7 = 4 ∨
                    B % 7 = 5 ∨ B % 7 = 6 := by omega
                rcases hB7_cases with hb | hb | hb | hb | hb | hb
                · exact swap_single hBpos heven hsq hB3 hunif h29 (by decide) (by decide)
                    (by omega) h13not (by norm_num) (by decide) (by norm_num) h7not (by omega)
                · exact swap_single hBpos heven hsq hB3 hunif h23 (by decide) (by decide)
                    (by omega) h13not (by norm_num) (by decide) (by norm_num) h7not (by omega)
                · exact swap_single hBpos heven hsq hB3 hunif h17 (by decide) (by decide)
                    (by omega) h13not (by norm_num) (by decide) (by norm_num) h7not (by omega)
                · exact swap_single hBpos heven hsq hB3 hunif h11 (by decide) (by decide)
                    (by omega) h13not (by norm_num) (by decide) (by norm_num) h7not (by omega)
                · have hc7 : 7 ≤ (oddPF B).card := by
                    have hne5 : (oddPF B).card ≠ 5 := by
                      intro hc5eq
                      have hSeq : oddPF B = {5, 11, 17, 23, 29} := by
                        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc5eq]; decide) |>.symm
                        intro x hx
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
                      have hBeq : B = 1247290 := by
                        rw [eq_two_mul_prod_oddPF hBpos heven hsq, hSeq]
                        decide
                      omega
                    omega
                  by_cases h41 : 41 ∈ oddPF B
                  · by_cases h47 : 47 ∈ oddPF B
                    · exact swap_single hBpos heven hsq hB3 hunif h47 (by decide) (by decide)
                        (by omega) h13not (by norm_num) (by decide) (by norm_num) h7not (by omega)
                    · obtain ⟨p, hp_mem, h47p⟩ := exists_gt_of_subset_bound
                        (S := oddPF B) (T := {5, 11, 17, 23, 29, 41}) (q := 47)
                        (by rw [show ({5, 11, 17, 23, 29, 41} : Finset ℕ).card = 6 by decide]; omega)
                        (fun p hp hle => by
                          have hpi := (mem_oddPF_iff hBpos.ne').mp hp
                          rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.2.2.2.2.2 hle with h | rfl
                          · exact h
                          · exact (h47 hp).elim)
                      exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
                        (by omega) h47 h47p
                  · obtain ⟨p, hp_mem, h41p⟩ := exists_gt_of_subset_bound
                      (S := oddPF B) (T := {5, 11, 17, 23, 29}) (q := 41)
                      (by rw [show ({5, 11, 17, 23, 29} : Finset ℕ).card = 5 by decide]; omega)
                      (fun p hp hle => by
                        have hpi := (mem_oddPF_iff hBpos.ne').mp hp
                        rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.2.2.2.2.1 hle with h | rfl
                        · exact h
                        · exact (h41 hp).elim)
                    exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
                      (by omega) h41 h41p
                · have hc7 : 7 ≤ (oddPF B).card := by
                    have hne5 : (oddPF B).card ≠ 5 := by
                      intro hc5eq
                      have hSeq : oddPF B = {5, 11, 17, 23, 29} := by
                        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc5eq]; decide) |>.symm
                        intro x hx
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
                      have hBeq : B = 1247290 := by
                        rw [eq_two_mul_prod_oddPF hBpos heven hsq, hSeq]
                        decide
                      omega
                    omega
                  by_cases h41 : 41 ∈ oddPF B
                  · exact swap_single hBpos heven hsq hB3 hunif h41 (by decide) (by decide)
                      (by omega) h13not (by norm_num) (by decide) (by norm_num) h7not (by omega)
                  · obtain ⟨p, hp_mem, h41p⟩ := exists_gt_of_subset_bound
                      (S := oddPF B) (T := {5, 11, 17, 23, 29}) (q := 41)
                      (by rw [show ({5, 11, 17, 23, 29} : Finset ℕ).card = 5 by decide]; omega)
                      (fun p hp hle => by
                        have hpi := (mem_oddPF_iff hBpos.ne').mp hp
                        rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.2.2.2.2.1 hle with h | rfl
                        · exact h
                        · exact (h41 hp).elim)
                    exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
                      (by omega) h41 h41p
              · obtain ⟨p, hp_mem, h29p⟩ := exists_gt_of_subset_bound
                  (S := oddPF B) (T := {5, 11, 17, 23}) (q := 29)
                  (by rw [show ({5, 11, 17, 23} : Finset ℕ).card = 4 by decide]; omega)
                  (fun p hp hle => by
                    have hpi := (mem_oddPF_iff hBpos.ne').mp hp
                    rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.2.2.2.1 hle with h | rfl
                    · exact h
                    · exact (h29 hp).elim)
                exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
                  (by omega) h29 h29p
            · obtain ⟨p, hp_mem, h23p⟩ := exists_gt_of_subset_bound
                (S := oddPF B) (T := {5, 11, 17}) (q := 23)
                (by rw [show ({5, 11, 17} : Finset ℕ).card = 3 by decide]; omega)
                (fun p hp hle => by
                  have hpi := (mem_oddPF_iff hBpos.ne').mp hp
                  rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.2.2.1 hle with h | rfl
                  · exact h
                  · exact (h23 hp).elim)
              exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
                (by omega) h23 h23p
        · obtain ⟨p, hp_mem, h17p⟩ := exists_gt_of_subset_bound
            (S := oddPF B) (T := {5, 11}) (q := 17)
            (by rw [show ({5, 11} : Finset ℕ).card = 2 by decide]; omega)
            (fun p hp hle => by
              have hpi := (mem_oddPF_iff hBpos.ne').mp hp
              rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.2.1 hle with h | rfl
              · exact h
              · exact (h17 hp).elim)
          exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
            (by omega) h17 h17p
      · obtain ⟨p, hp_mem, h11p⟩ := exists_gt_of_subset_bound
          (S := oddPF B) (T := {5}) (q := 11)
          (by simp only [Finset.card_singleton]; omega)
          (fun p hp hle => by
            have hpi := (mem_oddPF_iff hBpos.ne').mp hp
            rcases (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp)).2.1 hle with h | rfl
            · exact h
            · exact (h11 hp).elim)
        exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
          (by omega) h11 h11p
    · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < (oddPF B).card)
      have hpi := (mem_oddPF_iff hBpos.ne').mp hp_mem
      have h5p : 5 < p := by
        by_contra hle
        have heq := (prime_mod3_eq2_le hpi.1 hpi.2.1 (hunif2 p hp_mem)).1 (by omega)
        subst heq
        exact h5 hp_mem
      exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
        (by omega) h5 h5p
  · -- Case 2: B % 3 = 2, all p ∈ oddPF B have p % 3 = 1
    have h2B3 : (2 * B) % 3 = 1 := by omega
    have hunif1 : ∀ p ∈ oddPF B, p % 3 = 1 := fun p hp => by rw [hunif p hp, h2B3]
    have h5not : ¬ 5 ∣ B := by
      intro h5
      have h5mem : 5 ∈ oddPF B := (mem_oddPF_iff hBpos.ne').mpr ⟨by decide, by decide, h5⟩
      have := hunif1 5 h5mem
      norm_num at this
    have h11not : 11 ∉ oddPF B := fun h => by
      have := hunif1 11 h; norm_num at this
    by_cases h7 : 7 ∈ oddPF B
    · by_cases h13 : 13 ∈ oddPF B
      · by_cases h19 : 19 ∈ oddPF B
        · have hB5_ne : B % 5 ≠ 0 := fun h => h5not (Nat.dvd_of_mod_eq_zero h)
          have hB5_cases : B % 5 = 1 ∨ B % 5 = 2 ∨ B % 5 = 3 ∨ B % 5 = 4 := by omega
          rcases hB5_cases with hb | hb | hb | hb
          · have hc4 : 4 ≤ (oddPF B).card := by
              have hne3 : (oddPF B).card ≠ 3 := by
                intro hc3eq
                have hSeq : oddPF B = {7, 13, 19} := by
                  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc3eq]; decide) |>.symm
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                have hBeq : B = 3458 := by
                  rw [eq_two_mul_prod_oddPF hBpos heven hsq, hSeq]
                  decide
                omega
              omega
            by_cases h31 : 31 ∈ oddPF B
            · exact swap_single hBpos heven hsq hB3 hunif h31 (by decide) (by decide)
                (by omega) h11not (by norm_num) (by decide) (by norm_num) h5not (by omega)
            · obtain ⟨p, hp_mem, h31p⟩ := exists_gt_of_subset_bound
                (S := oddPF B) (T := {7, 13, 19}) (q := 31)
                (by rw [show ({7, 13, 19} : Finset ℕ).card = 3 by decide]; omega)
                (fun p hp hle => by
                  have hpi := (mem_oddPF_iff hBpos.ne').mp hp
                  rcases (prime_mod3_eq1_le hpi.1 (hunif1 p hp)).2.2.2 hle with h | rfl
                  · exact h
                  · exact (h31 hp).elim)
              exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
                (by omega) h31 h31p
          · exact swap_single hBpos heven hsq hB3 hunif h7 (by decide) (by decide)
              (by omega) h11not (by norm_num) (by decide) (by norm_num) h5not (by omega)
          · exact swap_single hBpos heven hsq hB3 hunif h13 (by decide) (by decide)
              (by omega) h11not (by norm_num) (by decide) (by norm_num) h5not (by omega)
          · exact swap_single hBpos heven hsq hB3 hunif h19 (by decide) (by decide)
              (by omega) h11not (by norm_num) (by decide) (by norm_num) h5not (by omega)
        · obtain ⟨p, hp_mem, h19p⟩ := exists_gt_of_subset_bound
            (S := oddPF B) (T := {7, 13}) (q := 19)
            (by rw [show ({7, 13} : Finset ℕ).card = 2 by decide]; omega)
            (fun p hp hle => by
              have hpi := (mem_oddPF_iff hBpos.ne').mp hp
              rcases (prime_mod3_eq1_le hpi.1 (hunif1 p hp)).2.2.1 hle with h | rfl
              · exact h
              · exact (h19 hp).elim)
          exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
            (by omega) h19 h19p
      · obtain ⟨p, hp_mem, h13p⟩ := exists_gt_of_subset_bound
          (S := oddPF B) (T := {7}) (q := 13)
          (by simp only [Finset.card_singleton]; omega)
          (fun p hp hle => by
            have hpi := (mem_oddPF_iff hBpos.ne').mp hp
            rcases (prime_mod3_eq1_le hpi.1 (hunif1 p hp)).2.1 hle with h | rfl
            · exact h
            · exact (h13 hp).elim)
        exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
          (by omega) h13 h13p
    · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < (oddPF B).card)
      have hpi := (mem_oddPF_iff hBpos.ne').mp hp_mem
      have h7p : 7 < p := by
        by_contra hle
        rcases (prime_mod3_eq1_le hpi.1 (hunif1 p hp_mem)).1 (by omega) with h | heq
        · exact (Finset.notMem_empty p h).elim
        · subst heq
          exact h7 hp_mem
      exact swap_double hBpos heven hsq hB3 hunif hp_mem (by decide) (by norm_num)
        (by omega) h7 h7p

end OMA.P_oeis_a309781_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a309781_R1_H1_R2.H1 :=
  OMA.P_oeis_a309781_R1_H1_R2_H1.h1_proof
