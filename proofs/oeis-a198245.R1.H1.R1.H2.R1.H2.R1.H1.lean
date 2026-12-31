import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a198245
open scoped BigOperators

private def pascalAux (p prev : ℕ) : List ℕ → List ℕ
  | [] => [prev % p]
  | x :: xs => (prev + x) % p :: pascalAux p x xs

private def pascalNext (p : ℕ) (r : List ℕ) : List ℕ :=
  pascalAux p 0 r

private lemma pascalAux_getD (p : ℕ) : ∀ (r : List ℕ) (prev j : ℕ),
    (pascalAux p prev r).getD j 0 =
      ((if j = 0 then prev else r.getD (j - 1) 0) + r.getD j 0) % p
  | [], prev, 0 => by simp [pascalAux]
  | [], prev, j + 1 => by simp [pascalAux]
  | x :: xs, prev, 0 => by simp [pascalAux]
  | x :: xs, prev, 1 => by
    simp only [pascalAux, List.getD_cons_succ]
    exact pascalAux_getD p xs x 0
  | x :: xs, prev, j + 2 => by
    simp only [pascalAux, List.getD_cons_succ]
    simpa using pascalAux_getD p xs x (j + 1)

private lemma pascalNext_choose (p n : ℕ) (r : List ℕ)
    (hr : ∀ j, r.getD j 0 = Nat.choose n j % p) :
    ∀ j, (pascalNext p r).getD j 0 = Nat.choose (n + 1) j % p := by
  intro j
  unfold pascalNext
  rw [pascalAux_getD]
  cases j with
  | zero =>
    simp only [↓reduceIte, zero_add, hr 0, Nat.choose_zero_right, Nat.mod_mod]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr m, hr (m + 1)]
    rw [← Nat.add_mod, Nat.choose_succ_succ]

private def dotEven (p : ℕ) : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | [], _ => 0
  | c :: cs, e :: es => (c * e + dotEven p cs.tail es) % p

private lemma getD_tail_two (c : ℕ) (cs : List ℕ) (j : ℕ) :
    cs.tail.getD (2 * j) 0 = (c :: cs).getD (2 * (j + 1)) 0 := by
  cases cs with
  | nil => simp
  | cons c1 cs' =>
    simp [Nat.mul_add]

private lemma dotEven_eq (p : ℕ) : ∀ (es cs : List ℕ),
    (dotEven p cs es : ZMod p) =
      ∑ j ∈ Finset.range es.length,
        ((cs.getD (2 * j) 0 : ℕ) : ZMod p) * ((es.getD j 0 : ℕ) : ZMod p)
  | [], _ => by simp [dotEven]
  | e :: es, [] => by simp [dotEven]
  | e :: es, c :: cs => by
    simp only [dotEven, List.length_cons, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Finset.sum_range_succ']
    rw [dotEven_eq p es cs.tail, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [getD_tail_two c cs j]
    simp

private lemma getD_append_singleton {α : Type*} (l : List α) (x d : α) (j : ℕ) :
    (l ++ [x]).getD j d = if j < l.length then l.getD j d else if j = l.length then x else d := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => simp
    | succ m => simp
  | cons a as ih =>
    cases j with
    | zero => simp
    | succ m =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right,
        Nat.add_right_cancel_iff]
      exact ih m

private def eulerTableMod (p : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([1 % p], [1 % p])
  | k + 1 =>
    let st := eulerTableMod p k
    let r := pascalNext p (pascalNext p st.2)
    let s := dotEven p r st.1
    (st.1 ++ [(p - s % p) % p], r)

private lemma eulerTableMod_spec (p : ℕ) (hp : 0 < p) : ∀ k : ℕ,
    (eulerTableMod p k).1.length = k + 1 ∧
    (eulerTable k).length = k + 1 ∧
    (∀ j, (eulerTableMod p k).2.getD j 0 = Nat.choose (2 * k) j % p) ∧
    (∀ j, (((eulerTableMod p k).1.getD j 0 : ℕ) : ZMod p) = ((eulerTable k).getD j 0 : ZMod p))
  | 0 => by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro j
      cases j with
      | zero => simp [eulerTableMod]
      | succ m => simp [eulerTableMod]
    · intro j
      cases j with
      | zero => simp [eulerTableMod, eulerTable, ZMod.natCast_mod]
      | succ m => simp [eulerTableMod, eulerTable]
  | k + 1 => by
    obtain ⟨hlenM, hlenE, hr, htab⟩ := eulerTableMod_spec p hp k
    set st := eulerTableMod p k
    set r := pascalNext p (pascalNext p st.2)
    have hr1 : ∀ j, (pascalNext p st.2).getD j 0 = Nat.choose (2 * k + 1) j % p :=
      pascalNext_choose p (2 * k) st.2 hr
    have hr2 : ∀ j, r.getD j 0 = Nat.choose (2 * (k + 1)) j % p := by
      simpa [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using
        pascalNext_choose p (2 * k + 1) (pascalNext p st.2) hr1
    have hdot : (dotEven p r st.1 : ZMod p) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (2 * (k + 1)) (2 * j) : ℕ) : ZMod p) * ((eulerTable k).getD j 0 : ZMod p) := by
      rw [dotEven_eq p st.1 r, hlenM]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hr2 (2 * j), ZMod.natCast_mod, htab j]
    refine ⟨?_, ?_, hr2, ?_⟩
    · simp [eulerTableMod, st, hlenM]
    · simp [eulerTable, hlenE]
    · intro j
      simp only [eulerTableMod, eulerTable]
      rw [getD_append_singleton, getD_append_singleton, hlenM, hlenE]
      split_ifs with hlt heq
      · exact htab j
      · rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ hp)),
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod, hdot]
        push_cast
        rfl
      · simp

private lemma dvd_eulerE_of_mod_zero (p k : ℕ) (hp : 0 < p)
    (h : (eulerTableMod p k).1.getD k 0 % p = 0) : (p : ℤ) ∣ eulerE k := by
  have hspec := (eulerTableMod_spec p hp k).2.2.2 k
  unfold eulerE
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hspec, ← ZMod.natCast_mod, h, Nat.cast_zero]

private lemma euler_149 : (eulerTableMod 149 73).1.getD 73 0 % 149 = 0 := by decide +kernel
private lemma euler_241 : (eulerTableMod 241 119).1.getD 119 0 % 241 = 0 := by decide +kernel

private lemma dvd_149 : (149 : ℤ) ∣ eulerE ((149 - 3) / 2) :=
  dvd_eulerE_of_mod_zero 149 73 (by omega) euler_149

private lemma dvd_241 : (241 : ℤ) ∣ eulerE ((241 - 3) / 2) :=
  dvd_eulerE_of_mod_zero 241 119 (by omega) euler_241

private lemma prime_149 : Nat.Prime 149 := by norm_num
private lemma prime_241 : Nat.Prime 241 := by norm_num

private def fracMod (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let z := fracMod n k
    if (k + 1).gcd n = 1 then
      let c := ((k + 1) * (k + 1)) % n
      ((z.1 * c + z.2) % n, (z.2 * c) % n)
    else z

private theorem clear (n k : ℕ) :
    ((fracMod n k).1 : ZMod n) = (fracMod n k).2 *
      ∑ j ∈ (Finset.Icc 1 k).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹) ^ 2 := by
  simp only [Finset.sum_filter]
  induction k with
  | zero => simp [fracMod]
  | succ k ih =>
    have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp)]
    by_cases h : (k + 1).Coprime n
    · have hi := ZMod.coe_mul_inv_eq_one (k + 1) h
      simp only [fracMod, if_pos h, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, ih]
      push_cast at hi
      have hsq : (((k : ZMod n) + 1) * ((k : ZMod n) + 1)) = ((k : ZMod n) + 1) ^ 2 := by ring
      rw [hsq, mul_add, mul_assoc _ _ (((k : ZMod n) + 1)⁻¹ ^ 2), ← mul_pow, hi, one_pow, mul_one]
      ring
    · simp only [fracMod, if_neg h, zero_add, ih]

private def okOdd (n : ℕ) : Bool :=
  n % 149 == 0 || n % 241 == 0 || (fracMod n (n / 4)).1 % n != 0

private def checkOdds (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okOdd n && checkOdds (n + 2) k

private lemma checkOdds_ok : ∀ (k n i : ℕ), checkOdds n k = true → i < k →
    okOdd (n + 2 * i) = true
  | 0, _, _, _, hi => by omega
  | k + 1, n, 0, hc, _ => by
    unfold checkOdds at hc
    simp only [Bool.and_eq_true] at hc
    simpa using hc.1
  | k + 1, n, i + 1, hc, hi => by
    unfold checkOdds at hc
    simp only [Bool.and_eq_true] at hc
    have := checkOdds_ok k (n + 2) i hc.2 (by omega)
    rwa [show n + 2 + 2 * i = n + 2 * (i + 1) by omega] at this

private lemma q0 : checkOdds 691 45 = true := by decide +kernel
private lemma q1 : checkOdds 781 45 = true := by decide +kernel
private lemma q2 : checkOdds 871 45 = true := by decide +kernel
private lemma q3 : checkOdds 961 45 = true := by decide +kernel
private lemma q4 : checkOdds 1051 45 = true := by decide +kernel
private lemma q5 : checkOdds 1141 45 = true := by decide +kernel
private lemma q6 : checkOdds 1231 45 = true := by decide +kernel
private lemma q7 : checkOdds 1321 30 = true := by decide +kernel

private lemma all_odds_ok (n : ℕ) (hlo : 690 < n) (hhi : n ≤ 1380) (hodd : Odd n) :
    okOdd n = true := by
  obtain ⟨m, hm⟩ := hodd
  let i := m - 345
  have hi : i < 345 := by dsimp [i]; omega
  have hn : 691 + 2 * i = n := by dsimp [i]; omega
  have hdiv : i / 45 < 8 := by omega
  have hrem : i % 45 < 45 := Nat.mod_lt _ (by omega)
  interval_cases hq : i / 45
  · have h := checkOdds_ok 45 691 (i % 45) q0 hrem
    rwa [show 691 + 2 * (i % 45) = n by omega] at h
  · have h := checkOdds_ok 45 781 (i % 45) q1 hrem
    rwa [show 781 + 2 * (i % 45) = n by omega] at h
  · have h := checkOdds_ok 45 871 (i % 45) q2 hrem
    rwa [show 871 + 2 * (i % 45) = n by omega] at h
  · have h := checkOdds_ok 45 961 (i % 45) q3 hrem
    rwa [show 961 + 2 * (i % 45) = n by omega] at h
  · have h := checkOdds_ok 45 1051 (i % 45) q4 hrem
    rwa [show 1051 + 2 * (i % 45) = n by omega] at h
  · have h := checkOdds_ok 45 1141 (i % 45) q5 hrem
    rwa [show 1141 + 2 * (i % 45) = n by omega] at h
  · have h := checkOdds_ok 45 1231 (i % 45) q6 hrem
    rwa [show 1231 + 2 * (i % 45) = n by omega] at h
  · have hrem7 : i % 45 < 30 := by omega
    have h := checkOdds_ok 30 1321 (i % 45) q7 hrem7
    rwa [show 1321 + 2 * (i % 45) = n by omega] at h

end OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hzero
  have hok := OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.all_odds_ok n hlo hhi hodd
  unfold OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.okOdd at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  rcases hok with (h149 | h241) | hne
  · exact ⟨149, OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.prime_149, by omega,
      Nat.dvd_of_mod_eq_zero h149, OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.dvd_149⟩
  · exact ⟨241, OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.prime_241, by omega,
      Nat.dvd_of_mod_eq_zero h241, OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.dvd_241⟩
  · exfalso
    have hz := OMA.P_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H1.clear n (n / 4)
    rw [hzero, mul_zero, ZMod.natCast_eq_zero_iff] at hz
    exact hne (Nat.mod_eq_zero_of_dvd hz)
