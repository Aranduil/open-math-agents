import OMAStatements.S_arxiv_2610_34808_c2

/-!
Proof of arxiv-2610.34808-c2.

The lemmas `other_preimage` (part 4), `three_preimages` (part 5), `part2` and
`not_prime_cover` (the residue class) and their helpers, from `tot_dvd` to `strip`, are copied
from the merged proof of the parent statement as it stands in the upstream repository
(proofs/arxiv-2610.34808.lean): the original is by @caa1982 (pull request 8449), and the text
copied is @kernl's shortened version of it (pull request 276041). The parent's inductive description of the fibre is not used: the explicit
formula (`odd_rep`, `formula`), the uniqueness of the representation (`rep_unique`), the count
(`count_eq`), the emptiness criterion (`nonempty_iff`) and the empty fibres of the residue class
(`cover_empty`) are proved directly below.
-/

namespace OMA.P_arxiv_2610_34808_c2

open OMA.S_arxiv_2610_34808_c2

theorem tot_dvd {p m : ℕ} (hp : p.Prime) (h : p ∣ m) : (p * m).totient = p * m.totient :=
  Nat.totient_mul_of_prime_of_dvd hp h

theorem tot_ndvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) :
    (p * m).totient = (p - 1) * m.totient := by
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hp).2 h), Nat.totient_prime hp]

theorem dvd_form {q u v d : ℕ} (hq : q.Prime) (h : d ∣ 2^u * q^v) :
    ∃ a ≤ u, ∃ b ≤ v, d = 2^a * q^b := by
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).mp h2
  exact ⟨a, ha, b, hb, rfl⟩

theorem prime_dvd_form {q u v p : ℕ} (hq : q.Prime) (hp : p.Prime) (h : p ∣ 2^u * q^v) :
    p = 2 ∨ p = q := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
  · right; exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem odd_of_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : ¬ 2 ∣ q := by
  intro h
  exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm

theorem cover_check : ∀ c < 36, ∃ p ∈ [3, 5, 7, 13, 19, 37, 73], p ∣ 2^c * 420381167 + 1 := by
  decide

theorem not_prime_cover {q : ℕ} (hq : q % 560403480 = 420381167) (a : ℕ) :
    ¬ (2^a * q + 1).Prime := by
  have hL : q ≡ 420381167 [MOD 70050435] := by
    unfold Nat.ModEq
    omega
  have h36 : 2^36 ≡ 1 [MOD 70050435] := by tauto
  have hpow : 2^a ≡ 2^(a%36) [MOD 70050435] := by
    have := (h36.pow (a/36)).mul_right (2^(a%36))
    rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
    omega
  have key : 2^a * q + 1 ≡ 2^(a%36) * 420381167 + 1 [MOD 70050435] :=
    (hpow.mul hL).add_right 1
  obtain ⟨p, hpP, hpd⟩ := cover_check (a%36) (Nat.mod_lt _ (by norm_num))
  have hpL : p ∣ 70050435 ∧ 2 ≤ p ∧ p ≤ 73 := by aesop
  have hd := (key.dvd_iff hpL.1).mpr hpd
  have : q ≤ 2^a * q := Nat.le_mul_of_pos_left _ (by positivity)
  exact Nat.not_prime_of_dvd_of_lt hd hpL.2.1 (by omega)

theorem mod8 {q : ℕ} (hq : q % 560403480 = 420381167) : q % 8 = 7 := by omega

theorem ne_fermat {q : ℕ} (hq : q % 560403480 = 420381167) (a : ℕ) : q ≠ 2^a + 1 := by
  have h8 := mod8 hq
  rintro rfl
  rcases a with _|_|_|a
  · norm_num at h8
  · norm_num at h8
  · norm_num at h8
  · omega

theorem part2 : {q : ℕ | q.Prime ∧ q % 560403480 = 420381167}.Infinite := by
  refine (Nat.infinite_setOfPred_prime_and_modEq (q := 560403480) (a := 420381167)
    (by norm_num) (by decide)).mono ?_
  intro p hp
  exact ⟨hp.1, hp.2⟩

theorem nd {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact ha h
  · exact hb h

theorem dv {p a b : ℕ} (hp : p.Prime) (h : p ∣ a * b) (ha : ¬ p ∣ a) : p ∣ b := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact absurd h ha
  · exact h

theorem three_ndvd_pow (s : ℕ) : ¬ 3 ∣ 2^s := fun h => by
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega

theorem ne_zero_of_tot {n h q : ℕ} (hq : q.Prime) (hn : n.totient = 2^h * q) : n ≠ 0 := by aesop

theorem other_preimage {q : ℕ} (hq : q.Prime) {s n : ℕ} (hn : n.totient = 2^s * q) :
    ∃ m : ℕ, m ≠ n ∧ m.totient = n.totient := by
  by_cases e1 : 2 ∣ n
  · obtain ⟨n1, rfl⟩ := e1
    by_cases e2 : 2 ∣ n1
    · by_cases e3 : 3 ∣ n1
      · obtain ⟨n2, rfl⟩ := e3
        have e2' : 2 ∣ n2 := dv Nat.prime_two e2 (by norm_num)
        by_cases e4 : 3 ∣ n2
        · obtain ⟨n3, rfl⟩ := e4
          have e2'' : 2 ∣ n3 := dv Nat.prime_two e2' (by norm_num)
          have hA : (2 * (3 * (3 * n3))).totient = 3 * (2 * (3 * n3)).totient := by
            rw [show 2 * (3 * (3 * n3)) = 3 * (2 * (3 * n3)) by ring]
            exact tot_dvd Nat.prime_three ⟨2 * n3, by ring⟩
          have h3d : 3 ∣ 2^s * q^1 := by grind
          have hq3 : q = 3 := by
            rcases prime_dvd_form hq Nat.prime_three h3d with h | h
            · omega
            · exact h.symm
          subst hq3
          have hB : (2 * (3 * n3)).totient = 2^s := by omega
          have e5 : ¬ 3 ∣ n3 := by
            intro h
            have := tot_dvd Nat.prime_three (dvd_mul_of_dvd_right h 2)
            rw [show 3 * (2 * n3) = 2 * (3 * n3) by ring, hB] at this
            exact three_ndvd_pow s ⟨_, this⟩
          have e5' : ¬ 3 ∣ 2 * n3 := nd Nat.prime_three (by norm_num) e5
          have hC : (2 * (3 * n3)).totient = 4 * n3.totient := by
            rw [show 2 * (3 * n3) = 3 * (2 * n3) by ring, tot_ndvd Nat.prime_three e5',
              tot_dvd Nat.prime_two e2'']
            ring
          have e6 : ¬ 7 ∣ n3 := by
            intro h
            have h7 := Nat.totient_dvd_of_dvd h
            rw [Nat.totient_prime (by norm_num)] at h7
            have : 3 ∣ 2^s := by omega
            exact three_ndvd_pow s this
          refine ⟨7 * (2 * n3), by omega, ?_⟩
          rw [tot_ndvd (by norm_num) (nd (by norm_num) (by norm_num) e6), hA, hC,
            tot_dvd Nat.prime_two e2'']
          ring
        · have e4' : ¬ 3 ∣ 2 * n2 := nd Nat.prime_three (by norm_num) e4
          refine ⟨2 * (2 * n2), by omega, ?_⟩
          rw [tot_dvd Nat.prime_two (dvd_mul_right 2 n2),
            show 2 * (3 * n2) = 3 * (2 * n2) by ring, tot_ndvd Nat.prime_three e4']
      · refine ⟨3 * n1, by omega, ?_⟩
        rw [tot_ndvd Nat.prime_three e3, tot_dvd Nat.prime_two e2]
    · refine ⟨n1, by omega, ?_⟩
      rw [tot_ndvd Nat.prime_two e2]; simp
  · refine ⟨2 * n, by omega, ?_⟩
    rw [tot_ndvd Nat.prime_two e1]; simp

theorem form_of_mul {q h c X : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (e : 2^c * X = 2^h * q) :
    ∃ h', X = 2^h' * q := by
  have hX : X ∣ 2^h * q^1 := ⟨2^c, by rw [pow_one, ← e]; ring⟩
  obtain ⟨a, -, b, hb, rfl⟩ := dvd_form hq hX
  rcases Nat.lt_or_ge b 1 with hb0 | hb1
  · have : b = 0 := by omega
    subst this
    have hqd : q ∣ 2^(c+a) := ⟨2^h, by rw [pow_add, pow_zero, mul_one] at *; rw [e]; ring⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow hqd)) h2
  · have : b = 1 := by omega
    subst this
    exact ⟨a, by rw [pow_one]⟩

theorem sq_eq_q {q p N h : ℕ} (hq : q.Prime) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p * p ∣ N)
    (hN : N.totient = 2^h * q) : p = q := by
  have h1 := Nat.totient_dvd_of_dvd hd
  rw [tot_dvd hp dvd_rfl, hN] at h1
  have : p ∣ 2^h * q^1 := by rw [pow_one]; exact (dvd_mul_right p _).trans h1
  rcases prime_dvd_form hq hp this with h | h
  · exact absurd h hp2
  · exact h

theorem strip {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) {p c : ℕ} (hp : p.Prime) (hc : p - 1 = 2^c)
    (hp2 : p ≠ 2) {N h : ℕ} (hN2 : 2 ∣ N) (hφ : N.totient = 2^h * q) (hsq : ¬ p * p ∣ N) :
    ∃ A h', A ∣ N ∧ 2 ∣ A ∧ ¬ p ∣ A ∧ A.totient = 2^h' * q := by
  by_cases hd : p ∣ N
  · obtain ⟨A, rfl⟩ := hd
    have hpA : ¬ p ∣ A := fun h' => hsq (mul_dvd_mul_left p h')
    have h2A : 2 ∣ A := dv Nat.prime_two hN2 (odd_of_prime hp hp2)
    rw [tot_ndvd hp hpA, hc] at hφ
    obtain ⟨h', e⟩ := form_of_mul hq h2 hφ
    exact ⟨A, h', dvd_mul_left A p, h2A, hpA, e⟩
  · tauto

theorem three_preimages {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) {s n : ℕ}
    (hn : n.totient = 2^s * q) : ∃ t ≥ 3, ∃ x y z : ℕ,
      x < y ∧ y < z ∧ x.totient = 2^t * q ∧ y.totient = 2^t * q ∧ z.totient = 2^t * q := by
  obtain ⟨h0, hN⟩ : ∃ h0, (2 * n).totient = 2^h0 * q := by
    by_cases e : 2 ∣ n
    · exact ⟨s + 1, by rw [tot_dvd Nat.prime_two e, hn]; ring⟩
    · exact ⟨s, by rw [tot_ndvd Nat.prime_two e, hn]; simp⟩
  by_cases h9 : 3 * 3 ∣ 2 * n
  · have := sq_eq_q hq Nat.prime_three (by norm_num) h9 hN
    subst this
    exact ⟨3, le_rfl, 35, 39, 45, by norm_num, by norm_num, by decide, by decide, by decide⟩
  by_cases h25 : 5 * 5 ∣ 2 * n
  · have := sq_eq_q hq (by norm_num : Nat.Prime 5) (by norm_num) h25 hN
    subst this
    exact ⟨3, le_rfl, 41, 55, 75, by norm_num, by norm_num, by decide, by decide, by decide⟩
  obtain ⟨N1, h1, hN1d, hN12, hN15, hN1φ⟩ := strip hq h2 (p := 5) (c := 2) (by norm_num)
    (by norm_num) (by norm_num) (dvd_mul_right 2 n) hN h25
  have h9' : ¬ 3 * 3 ∣ N1 := fun h => h9 (h.trans hN1d)
  obtain ⟨A, h', hAd, hA2, hA3, hAφ⟩ := strip hq h2 (p := 3) (c := 1) Nat.prime_three
    (by norm_num) (by norm_num) hN12 hN1φ h9'
  have hA5 : ¬ 5 ∣ A := fun h => hN15 (h.trans hAd)
  refine ⟨h' + 3, by omega, 8 * A, 10 * A, 12 * A, by omega, by omega, ?_, ?_, ?_⟩
  · rw [show 8 * A = 2 * (2 * (2 * A)) by ring, tot_dvd Nat.prime_two (dvd_mul_right 2 _),
      tot_dvd Nat.prime_two (dvd_mul_right 2 _), tot_dvd Nat.prime_two hA2, hAφ]
    ring
  · rw [show 10 * A = 5 * (2 * A) by ring,
      tot_ndvd (by norm_num) (nd (by norm_num) (by norm_num) hA5),
      tot_dvd Nat.prime_two hA2, hAφ]
    ring
  · rw [show 12 * A = 3 * (2 * (2 * A)) by ring,
      tot_ndvd Nat.prime_three (nd Nat.prime_three (by norm_num)
        (nd Nat.prime_three (by norm_num) hA3)),
      tot_dvd Nat.prime_two (dvd_mul_right 2 _), tot_dvd Nat.prime_two hA2, hAφ]
    ring

/-! ## The explicit formula, proved directly -/

/-- Product of the numbers `2^a + 1` over `a ∈ T`. -/
abbrev P (T : Finset ℕ) : ℕ := ∏ a ∈ T, (2 ^ a + 1)

/-- Every member of `T` gives a prime `2^a + 1` with `1 ≤ a`. -/
def Good (T : Finset ℕ) : Prop := ∀ a ∈ T, 1 ≤ a ∧ (2 ^ a + 1).Prime

theorem good_insert {a : ℕ} {T : Finset ℕ} (h1 : 1 ≤ a) (hp : (2 ^ a + 1).Prime) (hT : Good T) :
    Good (insert a T) := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact ⟨h1, hp⟩
  · exact hT b hb

theorem two_pow_add_one_odd {a : ℕ} (h : 1 ≤ a) : ¬ 2 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ]; omega

theorem P_odd {T : Finset ℕ} (hT : Good T) : ¬ 2 ∣ P T := by
  intro h
  obtain ⟨a, ha, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
  exact two_pow_add_one_odd (hT a ha).1 hd

theorem prime_dvd_P {T : Finset ℕ} (hT : Good T) {p : ℕ} (hp : p.Prime) (h : p ∣ P T) :
    ∃ a ∈ T, p = 2 ^ a + 1 := by
  obtain ⟨a, ha, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  exact ⟨a, ha, (Nat.prime_dvd_prime_iff_eq hp (hT a ha).2).mp hd⟩

theorem pow_add_one_inj {a b : ℕ} (h : 2 ^ a + 1 = 2 ^ b + 1) : a = b :=
  Nat.pow_right_injective le_rfl (by simpa using h)

theorem not_dvd_P {T : Finset ℕ} (hT : Good T) {a : ℕ} (ha : a ∉ T) (hp : (2 ^ a + 1).Prime) :
    ¬ (2 ^ a + 1) ∣ P T := by
  intro h
  obtain ⟨b, hb, e⟩ := prime_dvd_P hT hp h
  exact ha (pow_add_one_inj e ▸ hb)

theorem P_insert {T : Finset ℕ} {a : ℕ} (ha : a ∉ T) : P (insert a T) = (2 ^ a + 1) * P T :=
  Finset.prod_insert ha

theorem tot_P {T : Finset ℕ} (hT : Good T) : (P T).totient = 2 ^ (∑ a ∈ T, a) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hT' : Good T := fun b hb => hT b (Finset.mem_insert_of_mem hb)
    have hpa := (hT a (Finset.mem_insert_self a T)).2
    rw [P_insert ha, tot_ndvd hpa (not_dvd_P hT' ha hpa), ih hT', Finset.sum_insert ha,
      Nat.add_sub_cancel, pow_add]

theorem sum_le_of_good {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) : a ≤ ∑ b ∈ T, b :=
  Finset.single_le_sum (f := fun b => b) (fun _ _ => Nat.zero_le _) ha


/-- Odd numbers with totient `2^t`. -/
def R0 (t m : ℕ) : Prop := ∃ T, Good T ∧ (∑ a ∈ T, a) = t ∧ m = P T

/-- Odd numbers with totient `2^t q`. -/
def R1 (q t m : ℕ) : Prop := ∃ T, Good T ∧
  ((∃ e, 1 ≤ e ∧ (2 ^ e * q + 1).Prime ∧ (∑ a ∈ T, a) + e = t ∧ m = P T * (2 ^ e * q + 1)) ∨
   ((∃ c ∈ T, q = 2 ^ c + 1) ∧ (∑ a ∈ T, a) = t ∧ m = P T * q))

theorem pow_two_eq_one {t : ℕ} (h : 2 ^ t = 1) : t = 0 := by
  rcases t with _ | t
  · rfl
  · rw [pow_succ] at h; omega

theorem odd_rep {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    ∀ m : ℕ, ¬ 2 ∣ m → ∀ t : ℕ,
      (m.totient = 2 ^ t → R0 t m) ∧ (m.totient = 2 ^ t * q → R1 q t m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm2 t
  have hq1 := hq.one_lt
  have hqodd := odd_of_prime hq h2
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · interval_cases m
    · exact absurd (dvd_zero 2) hm2
    · refine ⟨fun h => ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), ?_, rfl⟩, fun h => ?_⟩
      · simp only [Nat.totient_one] at h
        simp [pow_two_eq_one h.symm]
      · simp only [Nat.totient_one] at h
        have : q ∣ 1 := ⟨2 ^ t, by rw [h]; ring⟩
        exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  · set p := m.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m', hm⟩ : p ∣ m := Nat.minFac_dvd m
    have hp2 : p ≠ 2 := by
      intro h; exact hm2 (h ▸ (⟨m', hm⟩ : p ∣ m))
    have hpodd := odd_of_prime hp hp2
    have hm'2 : ¬ 2 ∣ m' := fun h => hm2 (hm ▸ Dvd.dvd.mul_left h p)
    have hm'pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
    have hmn : m' < m := by rw [hm]; have := hp.two_le; nlinarith
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hpm : p ∣ m'
    · have ht : m.totient = p * m'.totient := by rw [hm]; exact tot_dvd hp hpm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : p ∣ 2 ^ t := by rw [← h, ht]; exact dvd_mul_right _ _
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))
          hp2
      · have hpd : p ∣ 2 ^ t * q ^ 1 := by rw [pow_one, ← h, ht]; exact dvd_mul_right _ _
        have hpq : p = q := (prime_dvd_form hq hp hpd).resolve_left hp2
        have hm't : m'.totient = 2 ^ t := by
          have : q * m'.totient = q * 2 ^ t := by rw [← hpq, ← ht, h, hpq]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        obtain ⟨T, hT, hs, rfl⟩ := ((ih m' hmn hm'2 t).1 hm't)
        obtain ⟨c, hc, hcq⟩ := prime_dvd_P hT hq (hpq ▸ hpm)
        exact ⟨T, hT, Or.inr ⟨⟨c, hc, hcq⟩, hs, by rw [hm, hpq, mul_comm]⟩⟩
    · have ht : m.totient = (p - 1) * m'.totient := by rw [hm]; exact tot_ndvd hp hpm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hpd : p - 1 ∣ 2 ^ t * q ^ 0 := by
          rw [pow_zero, mul_one, ← h, ht]; exact dvd_mul_right _ _
        obtain ⟨a, ha, b, hb, hab⟩ := dvd_form hq hpd
        have hb0 : b = 0 := by omega
        subst hb0
        rw [pow_zero, mul_one] at hab
        have ha1 : 1 ≤ a := by
          rcases a with _ | a
          · simp at hab; omega
          · omega
        have hpa : p = 2 ^ a + 1 := by omega
        have hm't : m'.totient = 2 ^ (t - a) := by
          have : 2 ^ a * m'.totient = 2 ^ a * 2 ^ (t - a) := by
            rw [← pow_add, Nat.add_sub_cancel' ha, ← h, ht, hab]
          exact Nat.eq_of_mul_eq_mul_left (by positivity) this
        obtain ⟨T, hT, hs, hm'e⟩ := (ih m' hmn hm'2 (t - a)).1 hm't
        have haT : a ∉ T := fun haT =>
          hpm (hm'e ▸ hpa ▸ Finset.dvd_prod_of_mem (fun b => 2 ^ b + 1) haT)
        refine ⟨insert a T, good_insert ha1 (hpa ▸ hp) hT, ?_, ?_⟩
        · rw [Finset.sum_insert haT, hs]; omega
        · rw [P_insert haT, ← hpa, ← hm'e, hm]
      · have hpd : p - 1 ∣ 2 ^ t * q ^ 1 := by
          rw [pow_one, ← h, ht]; exact dvd_mul_right _ _
        obtain ⟨a, ha, b, hb, hab⟩ := dvd_form hq hpd
        rcases Nat.lt_or_ge b 1 with hb0 | hb1
        · have hb0 : b = 0 := by omega
          subst hb0
          rw [pow_zero, mul_one] at hab
          have ha1 : 1 ≤ a := by
            rcases a with _ | a
            · simp at hab; omega
            · omega
          have hpa : p = 2 ^ a + 1 := by omega
          have hm't : m'.totient = 2 ^ (t - a) * q := by
            have : 2 ^ a * m'.totient = 2 ^ a * (2 ^ (t - a) * q) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ha, ← h, ht, hab]
            exact Nat.eq_of_mul_eq_mul_left (by positivity) this
          obtain ⟨T, hT, hrest⟩ := (ih m' hmn hm'2 (t - a)).2 hm't
          have hm'P : P T ∣ m' := by
            rcases hrest with ⟨e, -, -, -, he⟩ | ⟨-, -, he⟩ <;> exact he ▸ dvd_mul_right _ _
          have haT : a ∉ T := fun haT =>
            hpm (hpa ▸ (Finset.dvd_prod_of_mem (fun b => 2 ^ b + 1) haT).trans hm'P)
          refine ⟨insert a T, good_insert ha1 (hpa ▸ hp) hT, ?_⟩
          rcases hrest with ⟨e, he1, hep, hes, he⟩ | ⟨⟨c, hc, hcq⟩, hs, he⟩
          · refine Or.inl ⟨e, he1, hep, ?_, ?_⟩
            · rw [Finset.sum_insert haT]; omega
            · rw [P_insert haT, hm, he, ← hpa]; ring
          · refine Or.inr ⟨⟨c, Finset.mem_insert_of_mem hc, hcq⟩, ?_, ?_⟩
            · rw [Finset.sum_insert haT]; omega
            · rw [P_insert haT, hm, he, ← hpa]; ring
        · have hb1 : b = 1 := by omega
          subst hb1
          rw [pow_one] at hab
          have hpa : p = 2 ^ a * q + 1 := by omega
          have ha1 : 1 ≤ a := by
            rcases a with _ | a
            · simp at hpa
              exact absurd ⟨q / 2 + 1, by omega⟩ hpodd
            · omega
          have hm't : m'.totient = 2 ^ (t - a) := by
            have : (2 ^ a * q) * m'.totient = (2 ^ a * q) * 2 ^ (t - a) := by
              calc (2 ^ a * q) * m'.totient = m.totient := by rw [ht, hab]
                _ = 2 ^ a * 2 ^ (t - a) * q := by rw [h, ← pow_add, Nat.add_sub_cancel' ha]
                _ = (2 ^ a * q) * 2 ^ (t - a) := by ring
            exact Nat.eq_of_mul_eq_mul_left (by positivity) this
          obtain ⟨T, hT, hs, hm'e⟩ := (ih m' hmn hm'2 (t - a)).1 hm't
          exact ⟨T, hT, Or.inl ⟨a, ha1, hpa ▸ hp, by omega, by rw [hm, hm'e, hpa, mul_comm]⟩⟩


theorem tot_two_pow (u : ℕ) : (2 ^ u).totient = 2 ^ (u - 1) := by
  rcases u with _ | u
  · simp
  · rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp

theorem tot_two_pow_mul {u X : ℕ} (hX : ¬ 2 ∣ X) :
    (2 ^ u * X).totient = 2 ^ (u - 1) * X.totient := by
  rw [Nat.totient_mul (Nat.Coprime.pow_left u ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hX)),
    tot_two_pow]

theorem good_of_subset {s : ℕ} {T : Finset ℕ} (h : T ⊆ fermatExps s) : Good T := by
  intro a ha
  have := h ha
  simp only [fermatExps, Finset.mem_filter, Finset.mem_Icc] at this
  exact ⟨this.1.1, this.2⟩

theorem subset_of_good {s : ℕ} {T : Finset ℕ} (hT : Good T) (hs : (∑ a ∈ T, a) ≤ s) :
    T ⊆ fermatExps s := by
  intro a ha
  simp only [fermatExps, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨(hT a ha).1, (sum_le_of_good ha).trans hs⟩, (hT a ha).2⟩

theorem r_not_dvd_P {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) {T : Finset ℕ} (hT : Good T) {e : ℕ}
    (hr : (2 ^ e * q + 1).Prime) : ¬ (2 ^ e * q + 1) ∣ P T := by
  intro h
  obtain ⟨a, -, ha⟩ := prime_dvd_P hT hr h
  have : q ∣ 2 ^ a := ⟨2 ^ e, by rw [mul_comm]; omega⟩
  exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow this))

theorem r_odd {q e : ℕ} (he : 1 ≤ e) : ¬ 2 ∣ 2 ^ e * q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]
  intro h
  have : 2 ∣ 2 ^ k * 2 * q := ⟨2 ^ k * q, by ring⟩
  omega

theorem formula {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s n : ℕ) :
    n.totient = 2 ^ s * q ↔
      ∃ u : ℕ, ∃ T ⊆ fermatExps s,
        (∃ e, 1 ≤ e ∧ (2 ^ e * q + 1).Prime ∧ (u - 1) + (∑ a ∈ T, a) + e = s ∧
          n = 2 ^ u * (∏ a ∈ T, (2 ^ a + 1)) * (2 ^ e * q + 1)) ∨
        ((∃ c ∈ T, q = 2 ^ c + 1) ∧ (u - 1) + (∑ a ∈ T, a) = s ∧
          n = 2 ^ u * (∏ a ∈ T, (2 ^ a + 1)) * q) := by
  have hqodd := odd_of_prime hq h2
  constructor
  · intro hn
    have hn0 : n ≠ 0 := ne_zero_of_tot hq hn
    obtain ⟨u, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    have hm2 : ¬ 2 ∣ m := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hmo
    rw [tot_two_pow_mul hm2] at hn
    obtain ⟨t, ht⟩ := form_of_mul hq h2 hn
    have hst : (u - 1) + t = s := by
      rw [ht, ← mul_assoc, ← pow_add] at hn
      exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hq.pos hn)
    obtain ⟨T, hT, hrest⟩ := (odd_rep hq h2 m hm2 t).2 ht
    rcases hrest with ⟨e, he1, hep, hes, he⟩ | ⟨hc, hs, he⟩
    · refine ⟨u, T, subset_of_good hT (by omega), Or.inl ⟨e, he1, hep, by omega, ?_⟩⟩
      rw [he, mul_assoc]
    · refine ⟨u, T, subset_of_good hT (by omega), Or.inr ⟨hc, by omega, ?_⟩⟩
      rw [he, mul_assoc]
  · rintro ⟨u, T, hTs, h | h⟩
    · obtain ⟨e, he1, hep, hes, rfl⟩ := h
      have hT := good_of_subset hTs
      have hX : ¬ 2 ∣ P T * (2 ^ e * q + 1) :=
        nd Nat.prime_two (P_odd hT) (r_odd he1)
      rw [mul_assoc, tot_two_pow_mul hX, mul_comm (P T), tot_ndvd hep (r_not_dvd_P hq h2 hT hep),
        tot_P hT, Nat.add_sub_cancel, ← hes]
      rw [pow_add, pow_add]; ring
    · obtain ⟨⟨c, hc, hcq⟩, hs, rfl⟩ := h
      have hT := good_of_subset hTs
      have hX : ¬ 2 ∣ P T * q := nd Nat.prime_two (P_odd hT) hqodd
      have hqP : q ∣ P T := hcq ▸ Finset.dvd_prod_of_mem (fun b => 2 ^ b + 1) hc
      rw [mul_assoc, tot_two_pow_mul hX, mul_comm (P T), tot_dvd hq hqP, tot_P hT, ← hs,
        pow_add]
      ring


/-! ## Uniqueness of the representation and the count -/

theorem two_adic {u v a b : ℕ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) (h : 2 ^ u * a = 2 ^ v * b) :
    u = v ∧ a = b := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · exfalso
    have : 2 ^ u * a = 2 ^ u * (2 ^ (v - u) * b) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' huv.le]
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    apply ha
    rw [this]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exfalso
    have : 2 ^ v * b = 2 ^ v * (2 ^ (u - v) * a) := by
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' huv.le]
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    apply hb
    rw [this]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _

/-- The last factor of a representation: `2^e q + 1` with `e ≥ 1` prime, or `q` itself when
`q = 2^c + 1` with `c ∈ T`. -/
def LastOk (q : ℕ) (T : Finset ℕ) (Q : ℕ) : Prop :=
  (∃ e, 1 ≤ e ∧ (2 ^ e * q + 1).Prime ∧ Q = 2 ^ e * q + 1) ∨
  (Q = q ∧ ∃ c ∈ T, q = 2 ^ c + 1)

theorem lastOk_odd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) {T : Finset ℕ} {Q : ℕ}
    (h : LastOk q T Q) : ¬ 2 ∣ Q := by
  rcases h with ⟨e, he, -, rfl⟩ | ⟨rfl, -⟩
  · exact r_odd he
  · exact odd_of_prime hq h2

theorem mem_iff_dvd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) {T : Finset ℕ} (hT : Good T) {Q : ℕ}
    (hQ : LastOk q T Q) {a : ℕ} (hpa : (2 ^ a + 1).Prime) :
    a ∈ T ↔ (2 ^ a + 1) ∣ P T * Q := by
  constructor
  · intro ha
    exact (Finset.dvd_prod_of_mem (fun b => 2 ^ b + 1) ha).mul_right Q
  · intro hd
    rcases (Nat.Prime.dvd_mul hpa).mp hd with hd | hd
    · obtain ⟨b, hb, e⟩ := prime_dvd_P hT hpa hd
      exact pow_add_one_inj e ▸ hb
    · rcases hQ with ⟨e, -, hep, rfl⟩ | ⟨rfl, c, hc, hcq⟩
      · have he := (Nat.prime_dvd_prime_iff_eq hpa hep).mp hd
        have : q ∣ 2 ^ a := ⟨2 ^ e, by rw [mul_comm]; omega⟩
        exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow this)) h2
      · have he := (Nat.prime_dvd_prime_iff_eq hpa hq).mp hd
        rw [hcq] at he
        exact pow_add_one_inj he ▸ hc

theorem rep_unique {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) {T T' : Finset ℕ} (hT : Good T)
    (hT' : Good T') {Q Q' u u' : ℕ} (hQ : LastOk q T Q) (hQ' : LastOk q T' Q')
    (h : 2 ^ u * P T * Q = 2 ^ u' * P T' * Q') : u = u' ∧ T = T' ∧ Q = Q' := by
  rw [mul_assoc, mul_assoc] at h
  obtain ⟨rfl, h0⟩ := two_adic (nd Nat.prime_two (P_odd hT) (lastOk_odd hq h2 hQ))
    (nd Nat.prime_two (P_odd hT') (lastOk_odd hq h2 hQ')) h
  clear h
  have h := h0
  have hTT : T = T' := by
    ext a
    constructor
    · intro ha
      have hpa := (hT a ha).2
      rw [mem_iff_dvd hq h2 hT' hQ' hpa, ← h]
      exact (mem_iff_dvd hq h2 hT hQ hpa).mp ha
    · intro ha
      have hpa := (hT' a ha).2
      rw [mem_iff_dvd hq h2 hT hQ hpa, h]
      exact (mem_iff_dvd hq h2 hT' hQ' hpa).mp ha
  subst hTT
  have hP : 0 < P T := Finset.prod_pos fun a _ => by positivity
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hP h⟩


/-- Data `(e, T, u)` of the first kind of representation. -/
def D1 (s q : ℕ) : Finset (ℕ × Finset ℕ × ℕ) :=
  (((Finset.Icc 1 s).filter (fun e => (2 ^ e * q + 1).Prime)) ×ˢ
      ((fermatExps s).powerset ×ˢ Finset.range (s + 2))).filter
    (fun x => (x.2.2 - 1) + (∑ a ∈ x.2.1, a) + x.1 = s)

/-- Data `(T, u)` of the second kind of representation. -/
def D2 (s q : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((fermatExps s).powerset ×ˢ Finset.range (s + 2)).filter
    (fun x => (∃ c ∈ x.1, q = 2 ^ c + 1) ∧ (x.2 - 1) + (∑ a ∈ x.1, a) = s)

def f1 (q : ℕ) (x : ℕ × Finset ℕ × ℕ) : ℕ := 2 ^ x.2.2 * P x.2.1 * (2 ^ x.1 * q + 1)

def f2 (q : ℕ) (x : Finset ℕ × ℕ) : ℕ := 2 ^ x.2 * P x.1 * q

theorem mem_D1 {s q : ℕ} {x : ℕ × Finset ℕ × ℕ} :
    x ∈ D1 s q ↔ (1 ≤ x.1 ∧ (2 ^ x.1 * q + 1).Prime) ∧ x.2.1 ⊆ fermatExps s ∧
      (x.2.2 - 1) + (∑ a ∈ x.2.1, a) + x.1 = s := by
  simp only [D1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_powerset,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨h1, -⟩, hp⟩, hT, -⟩, he⟩
    exact ⟨⟨h1, hp⟩, hT, he⟩
  · rintro ⟨⟨h1, hp⟩, hT, he⟩
    exact ⟨⟨⟨⟨h1, by omega⟩, hp⟩, hT, by omega⟩, he⟩

theorem mem_D2 {s q : ℕ} {x : Finset ℕ × ℕ} :
    x ∈ D2 s q ↔ x.1 ⊆ fermatExps s ∧ (∃ c ∈ x.1, q = 2 ^ c + 1) ∧
      (x.2 - 1) + (∑ a ∈ x.1, a) = s := by
  simp only [D2, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
  constructor
  · rintro ⟨⟨hT, -⟩, hc, he⟩
    exact ⟨hT, hc, he⟩
  · rintro ⟨hT, hc, he⟩
    exact ⟨⟨hT, by omega⟩, hc, he⟩

theorem fiber_eq {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s : ℕ) :
    {n : ℕ | n.totient = 2 ^ s * q} = ↑((D1 s q).image (f1 q) ∪ (D2 s q).image (f2 q)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_image, Set.mem_union,
    Set.mem_image, Finset.mem_coe]
  rw [formula hq h2]
  constructor
  · rintro ⟨u, T, hT, ⟨e, he1, hep, hes, rfl⟩ | ⟨hc, hs, rfl⟩⟩
    · exact Or.inl ⟨(e, T, u), mem_D1.mpr ⟨⟨he1, hep⟩, hT, hes⟩, rfl⟩
    · exact Or.inr ⟨(T, u), mem_D2.mpr ⟨hT, hc, hs⟩, rfl⟩
  · rintro (⟨⟨e, T, u⟩, hx, rfl⟩ | ⟨⟨T, u⟩, hx, rfl⟩)
    · obtain ⟨⟨he1, hep⟩, hT, hes⟩ := mem_D1.mp hx
      exact ⟨u, T, hT, Or.inl ⟨e, he1, hep, hes, rfl⟩⟩
    · obtain ⟨hT, hc, hs⟩ := mem_D2.mp hx
      exact ⟨u, T, hT, Or.inr ⟨hc, hs, rfl⟩⟩

theorem lastOk1 {q s : ℕ} {x : ℕ × Finset ℕ × ℕ} (hx : x ∈ D1 s q) :
    Good x.2.1 ∧ LastOk q x.2.1 (2 ^ x.1 * q + 1) := by
  obtain ⟨⟨he1, hep⟩, hT, -⟩ := mem_D1.mp hx
  exact ⟨good_of_subset hT, Or.inl ⟨x.1, he1, hep, rfl⟩⟩

theorem lastOk2 {q s : ℕ} {x : Finset ℕ × ℕ} (hx : x ∈ D2 s q) :
    Good x.1 ∧ LastOk q x.1 q := by
  obtain ⟨hT, hc, -⟩ := mem_D2.mp hx
  exact ⟨good_of_subset hT, Or.inr ⟨rfl, hc⟩⟩

theorem inj1 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s : ℕ) : Set.InjOn (f1 q) ↑(D1 s q) := by
  rintro ⟨e, T, u⟩ hx ⟨e', T', u'⟩ hy hxy
  obtain ⟨hT, hQ⟩ := lastOk1 hx
  obtain ⟨hT', hQ'⟩ := lastOk1 hy
  obtain ⟨rfl, rfl, hr⟩ := rep_unique hq h2 hT hT' hQ hQ' hxy
  have : 2 ^ e = 2 ^ e' := Nat.eq_of_mul_eq_mul_right hq.pos (by simpa using hr)
  rw [Nat.pow_right_injective le_rfl this]

theorem inj2 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s : ℕ) : Set.InjOn (f2 q) ↑(D2 s q) := by
  rintro ⟨T, u⟩ hx ⟨T', u'⟩ hy hxy
  obtain ⟨hT, hQ⟩ := lastOk2 hx
  obtain ⟨hT', hQ'⟩ := lastOk2 hy
  obtain ⟨rfl, rfl, -⟩ := rep_unique hq h2 hT hT' hQ hQ' hxy
  rfl

theorem disj12 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s : ℕ) :
    Disjoint ((D1 s q).image (f1 q)) ((D2 s q).image (f2 q)) := by
  rw [Finset.disjoint_left]
  rintro n hn1 hn2
  obtain ⟨⟨e, T, u⟩, hx, rfl⟩ := Finset.mem_image.mp hn1
  obtain ⟨⟨T', u'⟩, hy, hxy⟩ := Finset.mem_image.mp hn2
  obtain ⟨hT, hQ⟩ := lastOk1 hx
  obtain ⟨hT', hQ'⟩ := lastOk2 hy
  obtain ⟨-, -, hr⟩ := rep_unique hq h2 hT' hT hQ' hQ hxy
  simp only at hr
  have : q ≤ 2 ^ e * q := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem cntU (k s : ℕ) :
    ∑ u ∈ Finset.range (s + 2), (if (u - 1) + k = s then 1 else 0) =
      if k ≤ s then w (s - k) else 0 := by
  rw [← Finset.card_filter]
  split_ifs with hk
  · unfold w
    split_ifs with h0
    · have : (Finset.range (s + 2)).filter (fun u => (u - 1) + k = s) = {0, 1} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [this]; rfl
    · have : (Finset.range (s + 2)).filter (fun u => (u - 1) + k = s) = {s - k + 1} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
      rw [this]; rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; omega

theorem card_D1 (s q : ℕ) : (D1 s q).card =
    ∑ e ∈ (Finset.Icc 1 s).filter (fun e => (2 ^ e * q + 1).Prime),
      ∑ T ∈ (fermatExps s).powerset.filter (fun T => (∑ a ∈ T, a) + e ≤ s),
        w (s - e - ∑ a ∈ T, a) := by
  rw [D1, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := cntU ((∑ a ∈ T, a) + e) s
  simp only [← add_assoc] at this
  rw [this]
  split_ifs <;> first | rfl | (congr 1; omega)

theorem card_D2 (s q : ℕ) : (D2 s q).card =
    ∑ T ∈ (fermatExps s).powerset.filter
      (fun T => (∃ c ∈ T, q = 2 ^ c + 1) ∧ (∑ a ∈ T, a) ≤ s), w (s - ∑ a ∈ T, a) := by
  rw [D2, Finset.card_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hc : ∃ c ∈ T, q = 2 ^ c + 1
  · simp only [hc, true_and]
    rw [cntU]
  · simp [hc]

theorem count_eq {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s : ℕ) :
    Nat.card {n : ℕ // n.totient = 2 ^ s * q} = count s q := by
  have h := fiber_eq hq h2 s
  have : Nat.card {n : ℕ // n.totient = 2 ^ s * q} =
      Nat.card (↑((D1 s q).image (f1 q) ∪ (D2 s q).image (f2 q)) : Set ℕ) := by
    rw [← h]; rfl
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint
    (disj12 hq h2 s), Finset.card_image_of_injOn (inj1 hq h2 s),
    Finset.card_image_of_injOn (inj2 hq h2 s), card_D1, card_D2, count]


theorem nonempty_iff {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (s : ℕ) :
    (∃ n : ℕ, n.totient = 2 ^ s * q) ↔
      (∃ e, 1 ≤ e ∧ e ≤ s ∧ (2 ^ e * q + 1).Prime) ∨ (∃ c, 1 ≤ c ∧ c ≤ s ∧ q = 2 ^ c + 1) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨u, T, hT, ⟨e, he1, hep, hes, -⟩ | ⟨⟨c, hc, hcq⟩, -, -⟩⟩ := (formula hq h2 s n).mp hn
    · exact Or.inl ⟨e, he1, by omega, hep⟩
    · have := hT hc
      simp only [fermatExps, Finset.mem_filter, Finset.mem_Icc] at this
      exact Or.inr ⟨c, this.1.1, this.1.2, hcq⟩
  · rintro (⟨e, he1, hes, hep⟩ | ⟨c, hc1, hcs, hcq⟩)
    · refine ⟨2 ^ (s - e + 1) * P ∅ * (2 ^ e * q + 1), (formula hq h2 s _).mpr
        ⟨s - e + 1, ∅, Finset.empty_subset _, Or.inl ⟨e, he1, hep, ?_, rfl⟩⟩⟩
      simp; omega
    · have hcT : {c} ⊆ fermatExps s := by
        intro a ha
        rw [Finset.mem_singleton] at ha
        subst ha
        simp only [fermatExps, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hc1, hcs⟩, hcq ▸ hq⟩
      refine ⟨2 ^ (s - c + 1) * P {c} * q, (formula hq h2 s _).mpr
        ⟨s - c + 1, {c}, hcT, Or.inr ⟨⟨c, Finset.mem_singleton_self c, hcq⟩, ?_, rfl⟩⟩⟩
      simp; omega

theorem cover_empty {q : ℕ} (hq : q.Prime) (hM : q % 560403480 = 420381167) (s n : ℕ) :
    n.totient ≠ 2 ^ s * q := by
  intro hn
  have h2 : q ≠ 2 := by have := mod8 hM; omega
  obtain ⟨u, T, -, ⟨e, -, hep, -, -⟩ | ⟨⟨c, -, hcq⟩, -, -⟩⟩ := (formula hq h2 s n).mp hn
  · exact not_prime_cover hM e hep
  · exact ne_fermat hM c hcq

end OMA.P_arxiv_2610_34808_c2

open OMA.P_arxiv_2610_34808_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34808_c2.main := by
  refine ⟨fun q hq h2 => ⟨formula hq h2, count_eq hq h2, nonempty_iff hq h2,
    fun s n hn => ?_, fun ⟨s, n, hn⟩ => three_preimages hq h2 hn⟩,
    part2, fun q hq hM s n => cover_empty hq hM s n⟩
  obtain ⟨m, hm, hmt⟩ := other_preimage hq hn
  exact ⟨m, hm, hmt.trans hn⟩
