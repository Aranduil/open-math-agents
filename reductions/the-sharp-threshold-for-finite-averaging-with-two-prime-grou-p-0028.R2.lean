import OMAStatements.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028
import Mathlib
-- Credit: @Qwert-ly

/- This reduction proves the sharp lower bound and the entire interval
   2p < n ≤ 3p. The remaining questions are H1 and H2 at the end.

   The main intermediate results are
   * lower_bound, using an integral lift and modular obstructions
   * Outside.near_threshold, reducing short dimensions to three values
   * Line.AffineLaw.reverse and Line.Ready.descent, giving a reversible
     arithmetic descent for two blocks of equal entries
   * between_two_and_three and at_three_p, including both endpoints
     2p+1 and 3p by separate constructions
   * Runs.critical_schedule, requiring at least eight effective moves
     and specific runs on the centred input with entries 1 repeated
     31 times, -31 and 0
   * packed_obstruction and remove_one, used for induction beyond 3p
   * near_iff and large_iff, identifying H1 with the interval M to 2p
     and H2 with GoodFrom at 2p+1, uniformly in the two primes.

   Local lets in the statements name the arithmetic operations and the
   predicates that describe intermediate states. -/

open OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028
open Finset

namespace FiniteAverage

variable {n p q r : ℕ}

/- We do the arithmetic on integral, centred states. Each step includes
   clearing its own denominator. -/
lemma toEnds (hp : 0 < p) (hq : 0 < q) {x : Fin n → ℚ}
    (h : Relation.ReflTransGen (Step p q) x (fun _ => 0)) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (v : Fin n → ℤ) (c : ℚ), c ≠ 0 → (∀ i, x i = c * v i) → Ends p q v := by
  intro act live Ends
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro v c hc hv
    have hv0 : v = (fun _ => 0) := by
      ext i
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hv i).symm).resolve_left hc)
    rw [hv0]
  | @head x y step _ ih =>
    intro v c hc hv
    obtain ⟨s, hs, hy⟩ := step
    have hpos : 0 < s.card := by omega
    have hn : (s.card : ℚ) ≠ 0 := by positivity
    by_cases hl : live s v
    · refine Relation.ReflTransGen.head ⟨s, hs, hl, rfl⟩ ?_
      apply ih _ (c / s.card) (div_ne_zero hc hn)
      intro i
      rw [hy, actEq]
      split
      · simp only [hv, ← Finset.mul_sum, Int.cast_sum]
        ring
      · rw [hv, Int.cast_mul, Int.cast_natCast]
        field_simp
    · unfold live at hl
      push Not at hl
      apply ih v c hc
      intro i
      rw [hy]
      split
      · next hi =>
          rw [sum_eq_card_nsmul (b := c * (v i : ℚ))
            (fun j hj => by rw [hv, hl j hj i hi]), nsmul_eq_mul]
          field_simp
      · exact hv i

lemma mean_zero {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    mean (fun i => (v i : ℚ)) = 0 := by
  rw [mean, ← Int.cast_sum, hv, Int.cast_zero, zero_div]

lemma ends_of_mix (hp : 0 < p) (hq : 0 < q) {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    (hm : Mixable p q (fun i => (v i : ℚ))) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    Ends p q v := by
  intro act live Ends
  unfold Mixable at hm
  rw [mean_zero hv] at hm
  exact toEnds hp hq hm v 1 one_ne_zero fun _ => (one_mul _).symm

lemma act_sum (s : Finset (Fin n)) {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    ∑ i, act s v i = 0 := by
  intro act
  have he := s.sum_compl_add_sum v
  rw [hv] at he
  rw [← s.sum_compl_add_sum]
  have h1 : ∑ i ∈ sᶜ, act s v i = (s.card : ℤ) * ∑ i ∈ sᶜ, v i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  rw [h1, sum_eq_card_nsmul (fun i hi => show act s v i = ∑ j ∈ s, v j from if_pos hi),
    nsmul_eq_mul, ← mul_add, he, mul_zero]

lemma act_smul (s : Finset (Fin n)) (v : Fin n → ℤ) (a : ℤ) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    act s (fun i => a * v i) = fun i => a * act s v i := by
  intro act
  ext i
  simp only [act, ← Finset.mul_sum]
  split <;> ring

lemma EndLaws.cancel {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q v),
    ∀ (a : ℤ) (w : Fin n → ℤ), a ≠ 0 → (∀ i, v i = a * w i) → Ends p q w := by
  intro act live Ends e
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro a w ha h
    have he : w = fun _ => 0 := funext fun i =>
      (mul_eq_zero.mp (h i).symm).resolve_left ha
    rw [he]
  | @head v u step _ ih =>
    obtain ⟨s, hs, hl, rfl⟩ := step
    intro a w ha h
    refine Relation.ReflTransGen.head ⟨s, hs, ?_, rfl⟩ ?_
    · exact fun hc => hl fun i hi j hj => by rw [h, h, hc i hi j hj]
    · apply ih a _ ha
      rw [show v = _ from funext h]
      exact congrFun (act_smul s w a)

lemma EndLaws.residue (hn : 0 < n) (hr : r.Prime) (hp : ¬r ∣ p) (hq : ¬r ∣ q)
    {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q v),
    ∀ b : ZMod r, b ≠ 0 → (∀ i, (v i : ZMod r) = b) → False := by
  intro act live Ends e
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  let : Fact r.Prime := ⟨hr⟩
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro b hb h
    exact hb (by simpa using (h ⟨0, hn⟩).symm)
  | @head v u step _ ih =>
    obtain ⟨s, hs, _, rfl⟩ := step
    intro b hb h
    have hne : (s.card : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      rcases hs with hs | hs
      · exact hs ▸ hp
      · exact hs ▸ hq
    apply ih _ (mul_ne_zero hne hb)
    intro i
    rw [actEq]
    split
    · simp [h, nsmul_eq_mul]
    · simp [h]

lemma EndLaws.odd (hn : 0 < n) (hp : Odd p) (hq : Odd q) {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q v) (a : ℤ) (_ha : a ≠ 0) (w : Fin n → ℤ) (_hv : ∀ i, v i = a * w i) (_hw : ∀ i, Odd (w i)),
    False := by
  intro act live Ends e a ha w hv hw
  apply EndLaws.residue hn Nat.prime_two hp.not_two_dvd_nat
    hq.not_two_dvd_nat (EndLaws.cancel e a w ha hv) 1 one_ne_zero
  intro i
  obtain ⟨k, hk⟩ := hw i
  rw [hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

lemma adm_of_separates {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    (ht : ∃ i, v i = 1)
    (hd : ∀ r : ℕ, r.Prime → ∃ i j, (v i : ZMod r) ≠ v j) :
    Admissible p q (fun i => (v i : ℚ)) := by
  right
  intro w hw r hr hG
  exfalso
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨t, he⟩ := ht
  obtain ⟨hg, c, hc, hw⟩ := hw
  simp only [mean_zero hv, sub_zero] at hw
  have hmul (i : Fin n) : w i = w t * v i := by
    have hu : c * w t = (1 : ℚ) := by rw [← hw, he, Int.cast_one]
    have hm : (w i : ℚ) = (w t : ℚ) * v i := by
      apply mul_left_cancel₀ hc.ne'
      rw [← mul_assoc, hu, one_mul, ← hw]
    exact_mod_cast hm
  have hu : (w t : ZMod r) ≠ 0 := by
    intro hh
    have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    apply hr.not_dvd_one
    rw [← hg]
    apply Finset.dvd_gcd
    intro i _
    rw [← Int.natCast_dvd, hmul]
    exact dvd_mul_of_dvd_left hdv _
  obtain ⟨i, j, hij⟩ := hd r hr
  have hdv : r ∣ (w i - w j).natAbs := hG.trans (Finset.gcd_dvd (mem_univ (i,j)))
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdv)
  rw [Int.cast_sub, hmul i, hmul j, Int.cast_mul, Int.cast_mul, ← mul_sub] at hz
  exact hij (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu))

lemma EndLaws.large (hn : 0 < n) (hp : Odd p) (hq : Odd q)
    {v : Fin n → ℤ} (hz : ∑ i, v i = 0) (hv : ∀ i, v i ≠ 0)
    {s : Finset (Fin n)} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q (act s v)) (_hs : s.card = q) (_hnq : n ≤ q + 1) (_hne : n ≠ q),
    False := by
  intro act live Ends e hs hnq hne
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  have hle := s.card_le_univ
  rw [Fintype.card_fin] at hle
  have hc : (sᶜ).card = 1 := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨t, ht⟩ := card_eq_one.mp hc
  have hsum := s.sum_compl_add_sum v
  rw [ht, sum_singleton, hz] at hsum
  refine EndLaws.odd hn hp hq e (v t) (hv t) (fun i => if i ∈ s then -1 else (q : ℤ)) ?_ ?_
  · intro i
    rw [actEq]
    split
    · linarith
    · next hi =>
        have hti : i = t := by
          apply mem_singleton.mp
          rw [← ht]
          exact mem_compl.mpr hi
        rw [hti, hs, mul_comm]
  · intro i
    split
    · exact ⟨-1, by norm_num⟩
    · obtain ⟨k, hk⟩ := hq
      exact ⟨k, by exact_mod_cast hk⟩

lemma EndLaws.half (hn : 0 < n) (hp : Odd p) (hq : Odd q)
    {v : Fin n → ℤ} {s : Finset (Fin n)} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q (act s v)) (_hs : s.card = p) (a : ℤ) (_ha : a ≠ 0) (_hv : ∀ i ∉ s, v i = a) (_hsm : ∑ i ∈ s, v i = -(p : ℤ) * a),
    False := by
  intro act live Ends e hs a ha hv hsm
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  apply EndLaws.odd hn hp hq e ((p : ℤ) * a) (mul_ne_zero (by
    have hz : p ≠ 0 := by rintro rfl; exact hp.not_two_dvd_nat (dvd_zero _)
    exact_mod_cast hz) ha) (fun i => if i ∈ s then -1 else 1)
  · intro i
    rw [actEq]
    split
    · rw [hsm]
      ring
    · next hi => rw [hv i hi, hs, mul_one]
  · intro i
    split
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩

lemma locked_act {v : Fin n → ℤ} {s : Finset (Fin n)} (hs : s.card = p)
    (hp : 0 < p) (hz : ∑ i, v i = 0) (hv : ∀ i, v i ≠ 0)
    (hsum : (↑(∑ i ∈ s, v i) : ZMod p) ≠ 0) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Locked {n : ℕ} (p : ℕ) (v : Fin n → ℤ) : Prop :=
      (∑ i, v i = 0) ∧ (∀ i, v i ≠ 0) ∧
        ∃ (u : Finset (Fin n)) (a : ℤ), u.card = p ∧ (a : ZMod p) ≠ 0 ∧
          (∀ i ∈ u, v i = a) ∧ ∀ i ∉ u, (v i : ZMod p) = 0
    Locked p (act s v) := by
  intro act Locked
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  refine ⟨act_sum s hz, ?_, s, ∑ i ∈ s, v i, hs, hsum, fun _ hi => if_pos hi, ?_⟩
  · intro i
    rw [actEq]
    split
    · exact fun h => hsum (by rw [h, Int.cast_zero])
    · rw [hs]
      exact mul_ne_zero (by positivity) (hv i)
  · intro i hi
    rw [actEq, if_neg hi, hs, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

lemma EndLaws.locked (hp : p.Prime) (op : Odd p) (oq : Odd q)
    (hn : 0 < n) (hnp : n ≤ 2*p) (hnq : n ≤ q + 1) (hne : n ≠ q)
    {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let Locked {n : ℕ} (p : ℕ) (v : Fin n → ℤ) : Prop :=
      (∑ i, v i = 0) ∧ (∀ i, v i ≠ 0) ∧
        ∃ (u : Finset (Fin n)) (a : ℤ), u.card = p ∧ (a : ZMod p) ≠ 0 ∧
          (∀ i ∈ u, v i = a) ∧ ∀ i ∉ u, (v i : ZMod p) = 0
    ∀ (_e : Ends p q v),
    Locked p v → False := by
  intro act live Ends Locked e
  let : Fact p.Prime := ⟨hp⟩
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun h => h.2.1 ⟨0, hn⟩ rfl
  | @head v u step e ih =>
    obtain ⟨s, hs, hl, rfl⟩ := step
    rintro ⟨hz, hv, u, a, hu, ha, hu1, hu0⟩
    rcases hs with hs | hs
    · have hlt : (s ∩ u).card < p := by
        by_contra! hg
        have he := eq_of_subset_of_card_le (inter_subset_left (s₁ := s) (s₂ := u))
          (hs.le.trans hg)
        have hsu : s ⊆ u := he ▸ inter_subset_right
        exact hl fun i hi j hj => (hu1 i (hsu hi)).trans (hu1 j (hsu hj)).symm
      by_cases h0 : (s ∩ u).card = 0
      · have he : u = sᶜ := by
          apply eq_of_subset_of_card_le
          · intro i hi
            rw [mem_compl]
            intro hsi
            exact (card_ne_zero_of_mem (mem_inter.mpr ⟨hsi, hi⟩)) h0
          · rw [card_compl, Fintype.card_fin, hs, hu]
            omega
        have hsm := s.sum_compl_add_sum v
        rw [← he, sum_eq_card_nsmul hu1, nsmul_eq_mul, hu, hz] at hsm
        exact EndLaws.half hn op oq e hs a (fun h => ha (by rw [h, Int.cast_zero]))
          (fun i hi => hu1 i (by rw [he]; exact mem_compl.mpr hi)) (by linarith)
      · apply ih
        apply locked_act hs hp.pos hz hv
        have eqs : (↑(∑ i ∈ s, v i) : ZMod p) = ((s ∩ u).card : ZMod p) * a := by
          rw [Int.cast_sum]
          calc
            _ = ∑ i ∈ s, if i ∈ u then (a : ZMod p) else 0 := by
              apply sum_congr rfl
              intro i _
              split
              · next hi => rw [hu1 i hi]
              · next hi => exact hu0 i hi
            _ = _ := by rw [sum_ite_mem, sum_const, nsmul_eq_mul]
        rw [eqs]
        apply mul_ne_zero _ ha
        intro hd
        exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
          ((ZMod.natCast_eq_zero_iff _ _).mp hd))
    · exact EndLaws.large hn op oq hz hv e hs hnq hne

lemma EndLaws.first {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q v) (_hi : ∃ i, v i ≠ 0),
    ∃ s, (s.card = p ∨ s.card = q) ∧ live s v ∧ Ends p q (act s v) := by
  intro act live Ends e hi
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hi.elim fun _ h => h rfl)
  | head step e _ =>
    obtain ⟨s, hs, hl, rfl⟩ := step
    exact ⟨s, hs, hl, e⟩

lemma between (h1 : p < n) (h2 : n < 3*p) (h3 : n ≠ 2*p) : ¬p ∣ n := by
  rintro ⟨k, rfl⟩
  have hl : 1 < k := by nlinarith
  have hu : k < 3 := by nlinarith
  rw [show k = 2 by omega, mul_comm] at h3
  exact h3 rfl

lemma seed_sum (a b : Fin n) (s : Finset (Fin n)) :
    let seed {n : ℕ} (a b : Fin n) (i : Fin n) : ℤ :=
      1 + (if i = a then 1 else 0) - (if i = b then ((n : ℤ)+1) else 0)
    ∑ i ∈ s, seed a b i =
        (s.card : ℤ) + (if a ∈ s then 1 else 0) - (if b ∈ s then ((n : ℤ)+1) else 0) := by
  intro seed
  simp only [seed, sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_const,
    nsmul_eq_mul, mul_one]

lemma seed_first (hp : p.Prime) (op : Odd p) (oq : Odd q)
    (hn : p < n) (hnp : n ≤ 2*p) (hpar : n + 1 ≠ 2*p)
    (a b : Fin n) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let Locked {n : ℕ} (p : ℕ) (v : Fin n → ℤ) : Prop :=
      (∑ i, v i = 0) ∧ (∀ i, v i ≠ 0) ∧
        ∃ (u : Finset (Fin n)) (a : ℤ), u.card = p ∧ (a : ZMod p) ≠ 0 ∧
          (∀ i ∈ u, v i = a) ∧ ∀ i ∉ u, (v i : ZMod p) = 0
    let seed {n : ℕ} (a b : Fin n) (i : Fin n) : ℤ :=
      1 + (if i = a then 1 else 0) - (if i = b then ((n : ℤ)+1) else 0)
    ∀ (_hz : ∑ i, seed a b i = 0) (_hv : ∀ i, seed a b i ≠ 0) {s : Finset (Fin n)} (_hs : s.card = p) (_hl : live s (seed a b)) (_e : Ends p q (act s (seed a b))),
    Locked p (act s (seed a b)) := by
  intro act live Ends Locked seed hz hv s hs hl e
  let : Fact p.Prime := ⟨hp⟩
  have hs' := seed_sum a b s
  rw [hs] at hs'
  by_cases both : a ∈ s ∧ b ∈ s ∧ n = 2*p
  · obtain ⟨ha, hb, hn2⟩ := both
    exfalso
    apply EndLaws.half (by omega) op oq e hs 1 one_ne_zero
    · intro i hi
      have hia : i ≠ a := fun h => hi (h.symm ▸ ha)
      have hib : i ≠ b := fun h => hi (h.symm ▸ hb)
      simp [seed, hia, hib]
    · rw [hs', if_pos ha, if_pos hb]
      omega
  apply locked_act hs hp.pos hz hv
  rw [hs']
  by_cases ha : a ∈ s
  · rw [if_pos ha]
    by_cases hb : b ∈ s
    · have hd := between hn (by omega) (fun h => both ⟨ha, hb, h⟩)
      rw [if_pos hb, add_sub_add_right_eq_sub, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast, ZMod.natCast_self, zero_sub, neg_ne_zero, Ne,
        ZMod.natCast_eq_zero_iff]
      exact hd
    · rw [if_neg hb, sub_zero, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
        Int.cast_one, zero_add]
      exact one_ne_zero
  · have hb : b ∈ s := by
      by_contra hb
      have hh : ∀ i ∈ s, seed a b i = 1 := by
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        have hib : i ≠ b := fun h => hb (h ▸ hi)
        simp [seed, hia, hib]
      exact hl fun i hi j hj => (hh i hi).trans (hh j hj).symm
    have hpp := hp.two_le
    have hd := between (p := p) (by omega : p < n+1) (by omega) hpar
    rw [if_neg ha, if_pos hb, add_zero, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_self, zero_sub, neg_ne_zero, ← Nat.cast_add_one, Int.cast_natCast,
      Ne, ZMod.natCast_eq_zero_iff]
    exact hd

lemma low_bad (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (hn : p < n) (hnp : n ≤ 2*p) (hnq : n ≤ q+1) (hne : n ≠ q) (hpar : n+1 ≠ 2*p) :
    ¬ GoodFrom p q n := by
  let seed {n : ℕ} (a b : Fin n) (i : Fin n) : ℤ :=
    1 + (if i = a then 1 else 0) - (if i = b then ((n : ℤ)+1) else 0)
  have seedEq (a b : Fin n) (i : Fin n) : seed a b i =
      1 + (if i = a then 1 else 0) - (if i = b then ((n : ℤ)+1) else 0) := rfl
  have h2 := hp.two_le
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let t : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hta : t ≠ a := by simp [t, a, Fin.ext_iff]
  have htb : t ≠ b := by simp [t, b, Fin.ext_iff]
  have hz : ∑ i, seed a b i = 0 := by
    have hh : ∑ i ∈ univ, seed a b i = _ := seed_sum a b univ
    simpa using hh
  have hv (i : Fin n) : seed a b i ≠ 0 := by
    unfold seed
    split_ifs <;> omega
  have ht : seed a b t = 1 := by simp [seed, hta, htb]
  have hadm : Admissible p q (fun i => (seed a b i : ℚ)) := by
    apply adm_of_separates hz ⟨t, ht⟩
    intro r hr
    let : Fact r.Prime := ⟨hr⟩
    refine ⟨a, t, ?_⟩
    rw [ht, show seed a b a = 1 + 1 by simp [seedEq, hab], Int.cast_add, Int.cast_one]
    exact ne_of_apply_ne (fun x : ZMod r => x - 1) (by simp)
  intro h
  have e := ends_of_mix hp.pos hq.pos hz (h n le_rfl _ hadm)
  obtain ⟨s, hs, hl, es⟩ := EndLaws.first e ⟨t, hv t⟩
  rcases hs with hs | hs
  · exact EndLaws.locked hp op oq (by omega) hnp hnq hne es
      (seed_first hp op oq hn hnp hpar a b hz hv hs hl es)
  · exact EndLaws.large (by omega) op oq hz hv es hs hnq hne

lemma room (hn : 0 < n) (hk : 3 ≤ n.primeFactors.card) :
    2 * (n.primeFactors.card + 1) ≤ n := by
  have hb (k : ℕ) (h : 3 ≤ k) : 2 * (k + 1) ≤ 2^k := by
    induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  exact (hb _ hk).trans ((pow_card_le_prod n.primeFactors id 2
    (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
      (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))

lemma factor_ne :
    let Index (n : ℕ) := ↥n.primeFactors
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    ∀ (a : Index n),
    (factor a : ZMod a.val) ≠ 0 := by
  intro Index factor a
  have factorEq (a : Index n) : factor a =
      ∏ t ∈ n.primeFactors.erase a.val, t := rfl
  have ha := Nat.prime_of_mem_primeFactors a.property
  let : Fact a.val.Prime := ⟨ha⟩
  rw [factorEq, Nat.cast_prod, prod_ne_zero_iff]
  intro i hi
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  rw [Ne, ZMod.natCast_eq_zero_iff, (Nat.prime_of_mem_primeFactors hi).dvd_iff_eq ha.ne_one]
  exact hne

lemma factor_other :
    let Index (n : ℕ) := ↥n.primeFactors
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    ∀ (a b : Index n) (_h : b ≠ a),
    (factor b : ZMod a.val) = 0 := by
  intro Index factor a b h
  rw [ZMod.natCast_eq_zero_iff]
  exact dvd_prod_of_mem id (mem_erase.mpr
    ⟨fun he => h (Subtype.ext he.symm), a.property⟩ : a.val ∈ n.primeFactors.erase b.val)

lemma paired_sum :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n),
    ∑ i, paired f i = 0 := by
  intro Index Slots factor bump paired f
  simp only [paired, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self, zero_add]
  rw [sum_comm]
  simp [bump, sum_sub_distrib]

lemma paired_unit :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n),
    paired f (f (none, true)) = 1 := by
  intro Index Slots factor bump paired f
  simp [paired, bump, f.injective.eq_iff]

lemma paired_tag :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n),
    paired f (f (none, false)) = 1 - (n : ℤ) := by
  intro Index Slots factor bump paired f
  simp [paired, bump, f.injective.eq_iff]

lemma paired_mark :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n) (a : Index n),
    paired f (f (some a, false)) = 1 + (factor a : ℤ) := by
  intro Index Slots factor bump paired f a
  unfold paired
  rw [sum_eq_single a]
  · simp [bump, f.injective.eq_iff]
  · intro b _ h
    simp [bump, f.injective.eq_iff, Ne.symm h]
  · simp

lemma paired_off :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n) (a : Index n) {i : Fin n} (_h1 : i ≠ f (some a, false)) (_h2 : i ≠ f (some a, true)),
    (paired f i : ZMod a.val) = 1 := by
  intro Index Slots factor bump paired f a i h1 h2
  have hd := (ZMod.natCast_eq_zero_iff n a.val).mpr (Nat.dvd_of_mem_primeFactors a.property)
  have hb : ∀ b : Index n, (bump f b i : ZMod a.val) = 0 := by
    intro b
    by_cases h : b = a
    · subst b
      simp [bump, h1, h2]
    · have hzero : (factor b : ZMod a.val) = 0 := factor_other a b h
      simp [bump, hzero, Int.cast_ite]
  simp [paired, Int.cast_ite, hd, hb]

lemma paired_admissible (hn : 0 < n) :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n),
    Admissible p q (fun i => (paired f i : ℚ)) := by
  intro Index Slots factor bump paired f
  apply adm_of_separates (paired_sum f) ⟨_, paired_unit f⟩
  intro r hr
  by_cases hd : r ∣ n
  · let a : Index n := ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd, hn.ne'⟩⟩
    refine ⟨f (some a, false), f (none, true), ?_⟩
    rw [paired_mark, paired_unit, Int.cast_add, Int.cast_natCast]
    intro he
    exact factor_ne a (add_left_cancel (he.trans (add_zero _).symm))
  · refine ⟨f (none, false), f (none, true), ?_⟩
    rw [paired_tag, paired_unit, Int.cast_sub, Int.cast_natCast]
    intro he
    exact hd ((ZMod.natCast_eq_zero_iff _ _).mp (sub_eq_self.mp he))

lemma covered :
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    ∀ (f : Slots n) (s : Finset (Fin n)) (_hk : n - s.card < n.primeFactors.card),
    ∃ a : Index n, f (some a, false) ∈ s ∧ f (some a, true) ∈ s := by
  intro Index Slots f s hk
  by_contra! hh
  have hb : ∀ a : Index n, ∃ b : Bool, f (some a, b) ∈ sᶜ := by
    intro a
    by_cases h : f (some a, false) ∈ s
    · exact ⟨true, mem_compl.mpr (hh a h)⟩
    · exact ⟨false, mem_compl.mpr h⟩
  choose b hb using hb
  let g : Index n → ↥(sᶜ) := fun a => ⟨f (some a, b a), hb a⟩
  have inj : Function.Injective g := by
    intro i j h
    have he : (some i, b i) = (some j, b j) := f.injective (congrArg Subtype.val h)
    exact Option.some.inj (congrArg Prod.fst he)
  have he := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin] at he
  exact hk.not_ge he

lemma paired_trap (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : p + 2 ≤ n) (hnp : n ≤ 2*p) (hk : n - p < n.primeFactors.card) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let Index (n : ℕ) := ↥n.primeFactors
    let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
    let factor {n : ℕ} (a : Index n) := ∏ t ∈ n.primeFactors.erase a.val, t
    let bump {n : ℕ} (f : Slots n) (a : Index n) (i : Fin n) : ℤ :=
      (if i = f (some a, false) then (factor a : ℤ) else 0) -
      (if i = f (some a, true) then (factor a : ℤ) else 0)
    let paired {n : ℕ} (f : Slots n) (i : Fin n) : ℤ :=
      1 - (if i = f (none, false) then (n : ℤ) else 0) + ∑ a : Index n, bump f a i
    ∀ (f : Slots n) (s : Finset (Fin n)) (_hs : s.card = p ∨ s.card = q) (_e : Ends p q (act s (paired f))),
    False := by
  intro act live Ends Index Slots factor bump paired f s hs e
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  have hk3 : 3 ≤ n.primeFactors.card := by omega
  have hroom := room (by omega : 0 < n) hk3
  obtain ⟨a, h1, h2⟩ := covered f s (by omega)
  have hr := Nat.prime_of_mem_primeFactors a.property
  have hd := Nat.dvd_of_mem_primeFactors a.property
  let : Fact a.val.Prime := ⟨hr⟩
  have hp' : ¬a.val ∣ p := by
    intro h
    rw [← (hp.dvd_iff_eq hr.ne_one).mp h] at hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) hd (by omega)
    omega
  have hq' : ¬a.val ∣ q := by
    intro h
    rw [← (hq.dvd_iff_eq hr.ne_one).mp h] at hd
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) hd (by omega)
    rw [he, hq.primeFactors, card_singleton] at hk3
    omega
  have hnz : (s.card : ZMod a.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rcases hs with hs | hs
    · exact hs ▸ hp'
    · exact hs ▸ hq'
  have hoff (i : Fin n) (hi : i ∉ s) : (paired f i : ZMod a.val) = 1 :=
    paired_off f a (fun he => hi (he.symm ▸ h1)) (fun he => hi (he.symm ▸ h2))
  apply EndLaws.residue (by omega) hr hp' hq' e _ hnz
  intro i
  rw [actEq]
  split
  · have hs0 := congrArg (Int.cast : ℤ → ZMod a.val) (s.sum_compl_add_sum (paired f))
    rw [paired_sum, Int.cast_zero, Int.cast_add, Int.cast_sum,
      sum_eq_card_nsmul (fun j hj => hoff j (mem_compl.mp hj)), nsmul_eq_mul, mul_one] at hs0
    have hc : ((sᶜ).card : ZMod a.val) + s.card = 0 := by
      rw [← Nat.cast_add, card_compl, Fintype.card_fin,
        Nat.sub_add_cancel (by simpa using s.card_le_univ), ZMod.natCast_eq_zero_iff]
      exact hd
    exact add_left_cancel (hs0.trans hc.symm)
  · next hi => rw [Int.cast_mul, Int.cast_natCast, hoff i hi, mul_one]

lemma capacity_bad (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : p + 2 ≤ n) (hnp : n ≤ 2*p) (hk : n - p < n.primeFactors.card) :
    ¬GoodFrom p q n := by
  let Index (n : ℕ) := ↥n.primeFactors
  let Slots (n : ℕ) := (Option (Index n) × Bool) ↪ Fin n
  have hn0 : 0 < n := by omega
  have hroom := room hn0 (by omega : 3 ≤ n.primeFactors.card)
  have hf : Nonempty (Slots n) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Index, Fintype.card_coe]
    omega
  obtain ⟨f⟩ := hf
  intro hg
  have e := ends_of_mix hp.pos hq.pos (paired_sum f) (hg n le_rfl _ (paired_admissible hn0 f))
  obtain ⟨s, hs, _, he⟩ := EndLaws.first e ⟨_, (paired_unit f).trans_ne one_ne_zero⟩
  exact paired_trap hp hq hpq hn hnp hk f s hs he

theorem lower_bound (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (hpq : p < q) :
    ¬GoodFrom p q (M p q - 1) := by
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp oq
  unfold M
  rcases le_total (C p) (min (q+2) (2*p+1)) with h | h
  · rw [max_eq_right h]
    exact low_bad hp hq op oq (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [max_eq_left h]
    let f := (Icc (p+2) (2*p)).filter (fun m => m - p < m.primeFactors.card)
    obtain ⟨m, hm, he⟩ := (insert p f).exists_mem_eq_sup (by simp) id
    have hcm : C p = 1 + m := congrArg (1 + ·) he
    rw [hcm] at h ⊢
    rw [show 1 + m - 1 = m by omega]
    rcases mem_insert.mp hm with hm | hm
    · omega
    · obtain ⟨hm, hk⟩ := mem_filter.mp hm
      obtain ⟨h1, h2⟩ := mem_Icc.mp hm
      exact capacity_bad hp hq hpq h1 h2 hk

/- Integer coordinates for the two full blocks at length 2p+1.
   S+D and S-D are the two values, up to a common factor. -/
namespace Rules

variable {W : ℤ → ℤ → Prop} (R :
    (∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y) ∧
    (∀ x y, W (-x) y → W x y) ∧
    (∀ u : ℕ, u ≤ p → Odd u → ∀ x y, W (p*x) (u*y) → W x y) ∧
    (∀ t : ℕ, 0 < t → t ≤ p → ∀ x y,
    W (-(x+y)) ((2*(p : ℤ)+1)*(x+y) - 4*t*y) → W x y) ∧
    (∀ y, W 0 y))

include R

lemma grow_neg {t : ℤ} :
    let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, W (t*x) y → W x y
    ∀ (_h : Grow W t),
    Grow W (-t) := by
  intro Grow h x y hxy
  rw [neg_mul] at hxy
  exact h x y (R.2.1 _ _ hxy)

/- The matrix of the two steps has trace zero, so its square is scalar. -/
lemma reverse {t : ℕ} (ht : 0 < t) (htp : t ≤ p) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, W (t*x) y → W x y
    ∀ (_h : Grow W (2*p+1-4*(t : ℤ))) (_h0 : 2*p+1-4*(t : ℤ) ≠ 0),
    Back p W t ∧ ∀ x y, W x y → W ((2*p+1-4*(t : ℤ))*x) y := by
  intro Back Grow h h0
  let u : ℤ := 2*p + 1 - 4*(t : ℤ)
  let n : ℤ := 2*p + 1
  have hs : 4*(t : ℤ)*u ≠ 0 := mul_ne_zero (by positivity) h0
  have f (x y : ℤ) (hw : W x y) :
      W (u*(-(x+y))) (n*(x+y)-4*t*y) := by
    apply R.2.2.2.1 t ht htp
    apply h
    convert (R.1 (neg_ne_zero.mpr hs) x y).mpr hw using 1 <;> dsimp [n,u] <;> ring
  constructor
  · intro x y hw
    exact h _ _ (f x y hw)
  · intro x y hw
    apply R.2.2.2.1 t ht htp
    apply h
    apply R.2.2.2.1 t ht htp
    convert (R.1 (neg_ne_zero.mpr hs) x y).mpr hw using 1 <;> dsimp [u] <;> ring

lemma back_of_grow {u j : ℕ} (_hu : 0 < u) (hj : 0 < j) (hj' : j ≤ p)
    (he : 2*p+1 = 4*j+u ∨ 2*p+1+u = 4*j) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, W (t*x) y → W x y
    ∀ (_hg : Grow W u),
    Back p W j ∧ ∀ x y, W x y → W (u*x) y := by
  intro Back Grow hg
  rcases he with he | he
  · have heq : 2*p+1-4*(j : ℤ) = (u : ℤ) := by omega
    have h := Rules.reverse R hj hj' (heq.symm ▸ hg) (by omega)
    rw [heq] at h
    exact h
  · have heq : 2*p+1-4*(j : ℤ) = -(u : ℤ) := by omega
    have h := Rules.reverse R hj hj' (heq.symm ▸ Rules.grow_neg R hg) (by omega)
    rw [heq] at h
    refine ⟨h.1, fun x y hw => R.2.1 _ _ ?_⟩
    rw [← neg_mul]
    exact h.2 x y hw

lemma scaled {j t : ℕ} (hj : 0 < j) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    ∀ (_hb : Back p W j) (_ht : 0 < t) (_htp : t ≤ p) (x y : ℤ) (_h : W (j*x+((j:ℤ)-t)*y) (t*y)),
    W x y := by
  intro Back hb ht htp x y h
  apply R.2.2.2.1 t ht htp
  apply (R.1 (show (j:ℤ) ≠ 0 from by positivity) _ _).mp
  convert hb _ _ h using 1 <;> ring

lemma extend {j : ℕ} (hj : 0 < j) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    ∀ (_hb : Back p W j) (_hjp : j ≤ p) (x y : ℤ) (_h : W (j*x+((j:ℤ)-1)*y) y),
    W x y := by
  intro Back hb hjp x y h
  apply Rules.scaled R hj hb (t := 1) (by decide) (by omega)
  simpa using h

lemma grow_p (op : Odd p) :
    let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, W (t*x) y → W x y
    Grow W p := by
  intro Grow x y hw
  apply R.2.2.1 1 (by obtain ⟨k,hk⟩ := op; omega) (by exact ⟨0, rfl⟩)
  simpa using hw

lemma back_p (op : Odd p) (hp : 3 ≤ p) :
    ∀ x y, W x y → W (p*x) y := by
  by_cases h : p % 4 = 1
  · exact (Rules.back_of_grow R (u := p) (j := (3*p+1)/4)
      (by omega) (by omega) (by omega) (by omega) (Rules.grow_p R op)).2
  · have := Nat.odd_iff.mp op
    exact (Rules.back_of_grow R (u := p) (j := (p+1)/4)
      (by omega) (by omega) (by omega) (by omega) (Rules.grow_p R op)).2

lemma shrink (op : Odd p) (hp : 3 ≤ p) {u : ℕ} (hu : Odd u) (hup : u ≤ p)
    (x y : ℤ) (h : W x (u*y)) : W x y :=
  R.2.2.1 u hup hu _ _ (Rules.back_p R op hp _ _ h)

lemma grow_of_back (op : Odd p) (hp : 3 ≤ p) {j : ℕ} (hj : 0 < j) (hjp : j ≤ p)
    (hjo : Odd j) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, W (t*x) y → W x y
    ∀ (_hb : Back p W j),
    Grow W j := by
  intro Back Grow hb
  have add (x y : ℤ) (h : W (x+((j:ℤ)-1)*y) y) : W x y := by
    apply Rules.shrink R op hp hjo hjp
    apply Rules.extend R hj hb hjp
    convert (R.1 (show (j:ℤ) ≠ 0 from by positivity) _ _).mpr h using 1
    ring
  intro x y h
  apply Rules.extend R hj hb hjp
  apply R.2.1
  apply add
  apply R.2.1
  convert h using 1
  ring

lemma next_index (hp : 3 ≤ p) {u : ℕ} (hu : Odd u) (hup : u ≤ p) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, W (t*x) y → W x y
    ∀ (_hg : Grow W u),
    ∃ j : ℕ, 0 < j ∧ j ≤ p ∧ Back p W j ∧
        (2*p+1 = 4*j+u ∨ 2*p+1+u = 4*j) := by
  intro Back Grow hg
  have := Nat.odd_iff.mp hu
  by_cases h : (2*p+1-u) % 4 = 0
  · let j := (2*p+1-u)/4
    have hj : 0 < j := by unfold j; omega
    have hjp : j ≤ p := by unfold j; omega
    have he : 2*p+1 = 4*j+u ∨ 2*p+1+u = 4*j := by unfold j; omega
    exact ⟨j, hj, hjp, (Rules.back_of_grow R (by omega) hj hjp he hg).1, he⟩
  · let j := (2*p+1+u)/4
    have hj : 0 < j := by unfold j; omega
    have hjp : j ≤ p := by unfold j; omega
    have he : 2*p+1 = 4*j+u ∨ 2*p+1+u = 4*j := by unfold j; omega
    exact ⟨j, hj, hjp, (Rules.back_of_grow R (by omega) hj hjp he hg).1, he⟩

/- An even reversible index must occur. Otherwise the next-index map
   would permute a finite collection of odd indices, missing 1. -/
lemma even_back (op : Odd p) (hp : 3 ≤ p) :
    let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
      ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
    ∃ j : ℕ, 0 < j ∧ j ≤ p ∧ Back p W j ∧ Even j := by
  intro Back
  let Grow (W : ℤ → ℤ → Prop) (t : ℤ) :=
    ∀ x y, W (t*x) y → W x y
  classical
  have hg : Grow W 1 := by intro x y h; simpa using h
  have h1 : Grow W (↑(1 : ℕ) : ℤ) := by simpa using hg
  have o1 : Odd (1 : ℕ) := ⟨0, rfl⟩
  by_cases h3 : p = 3
  · refine ⟨2, by decide, by omega, ?_, ⟨1, rfl⟩⟩
    exact (Rules.back_of_grow R (u := 1) (j := 2) (by decide) (by decide)
      (by omega) (by omega) h1).1
  by_contra hn0
  have hn (j : ℕ) (hj : 0 < j) (hjp : j ≤ p) (hb : Back p W j) : ¬Even j :=
    fun hjj => hn0 ⟨j,hj,hjp,hb,hjj⟩
  let T := (Icc 1 p).filter fun (u : ℕ) => Odd u ∧ Grow W u
  have he (u : ↥T) : 1 ≤ u.val ∧ u.val ≤ p ∧ Odd u.val ∧ Grow W u.val := by
    have hm := mem_filter.mp u.property
    exact ⟨(mem_Icc.mp hm.1).1, (mem_Icc.mp hm.1).2, hm.2⟩
  have nf : ∀ u : ↥T, ∃ j : ↥T, 2*p+1 = 4*j.val+u.val ∨ 2*p+1+u.val = 4*j.val := by
    intro u
    obtain ⟨_, hup, hu, hug⟩ := he u
    obtain ⟨j, hj, hjp, hb, ht⟩ := Rules.next_index R hp hu hup hug
    have ho : Odd j := by
      have hjn := hn j hj hjp hb
      exact Nat.not_even_iff_odd.mp hjn
    have hjm : j ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hjp⟩,ho,
      Rules.grow_of_back R op hp hj hjp ho hb⟩
    exact ⟨⟨j,hjm⟩, ht⟩
  choose f hf using nf
  have hinj : Function.Injective f := by
    intro u w h
    have hu := hf u
    have hw := hf w
    rw [h] at hu
    have := (he u).1
    have := (he w).1
    apply Subtype.ext
    omega
  have hm : 1 ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, o1, h1⟩
  obtain ⟨u, hu⟩ := (Finite.surjective_of_injective hinj) ⟨1,hm⟩
  have hfu := hf u
  rw [hu] at hfu
  have := (he u).2.1
  change 2*p+1 = 4*1+u.val ∨ 2*p+1+u.val = 4*1 at hfu
  omega

lemma twice (op : Odd p) (hp : 3 ≤ p) (x y : ℤ) (h : W (2*x+y) y) : W x y := by
  obtain ⟨j, hj, hjp, hb, k, hk⟩ := Rules.even_back R op hp
  have he : (j : ℤ) = 2*(k : ℤ) := by omega
  apply Rules.scaled R hj hb (t := k) (by omega) (by omega)
  convert (R.1 (show (k:ℤ) ≠ 0 from by omega) _ _).mpr h using 1
  rw [he]
  ring

lemma half (op : Odd p) (hp : 3 ≤ p) (x y : ℤ) (h : W (x-y) (2*y)) : W x y := by
  let Back (p : ℕ) (W : ℤ → ℤ → Prop) (t : ℕ) :=
    ∀ x y, W x y → W (-(x+y)) ((2*(p : ℤ)+1)*(x+y)-4*t*y)
  have ho := Nat.odd_iff.mp op
  let m := (p+1)/2
  have hm : 0 < m := by unfold m; omega
  have hmp : m ≤ p := by unfold m; omega
  have hb : Back p W m := (Rules.back_of_grow R (u := 1) (by decide) hm hmp
    (by unfold m; omega) (by intro a b h; simpa using h)).1
  by_cases hh : Odd m
  · have add (a b : ℤ) (hw : W (a+((m:ℤ)-1)*b) b) : W a b := by
      apply Rules.shrink R op hp hh hmp
      apply Rules.extend R hm hb hmp
      convert (R.1 (show (m:ℤ) ≠ 0 from by positivity) _ _).mpr hw using 1
      ring
    apply Rules.scaled R hm hb (t := 2) (by decide) (by omega)
    apply R.2.1
    apply add
    apply R.2.1
    apply Rules.shrink R op hp hh hmp
    convert (R.1 (show (m:ℤ) ≠ 0 from by positivity) _ _).mpr h using 1 <;> push_cast <;> ring
  · let j := (p+1)/4
    have he : m = 2*j := by rw [Nat.odd_iff] at hh; unfold m at hh ⊢; unfold j; omega
    have hj : 0 < j := by omega
    have hjp : j ≤ p := by omega
    have hb' := (Rules.back_of_grow R (u := p) (by omega) hj hjp
      (by unfold m at he; omega) (Rules.grow_p R op)).1
    apply Rules.scaled R hj hb' hm hmp
    convert (R.1 (show (j:ℤ) ≠ 0 from by positivity) _ _).mpr h using 1 <;>
      rw [he] <;> push_cast <;> ring

lemma plus_two (op : Odd p) (hp : 3 ≤ p) (x y : ℤ) (h : W (x+2*y) y) : W x y := by
  apply R.2.1
  apply Rules.half R op hp
  apply R.2.1
  apply Rules.twice R op hp
  convert (R.1 (show (2:ℤ) ≠ 0 from by decide) _ _).mpr h using 1
  ring

lemma translate (op : Odd p) (hp : 3 ≤ p) (x y k : ℤ)
    (h : W (x+2*k*y) y) : W x y := by
  have f (a : ℤ) (t : ℕ) (hw : W (a+2*t*y) y) : W a y := by
    induction t with
    | zero => simpa using hw
    | succ t ih =>
      apply ih
      apply Rules.plus_two R op hp
      convert hw using 1
      push_cast
      ring
  by_cases hk : 0 ≤ k
  · exact f x k.toNat (by rwa [Int.toNat_of_nonneg hk])
  · apply R.2.1
    apply f _ (-k).toNat
    apply R.2.1
    rw [Int.toNat_of_nonneg (by omega)]
    convert h using 1
    ring

lemma slide (op : Odd p) (hp : 3 ≤ p) (a d k : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_h : RatWin W (a+k*d) d),
    RatWin W a d := by
  intro RatWin h
  unfold RatWin at *
  apply Rules.translate R op hp _ _ k
  convert h using 1
  ring

lemma reflect (a d : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_h : RatWin W (d-a) d),
    RatWin W a d := by
  intro RatWin h
  unfold RatWin at *
  apply R.2.1
  convert h using 1
  ring

lemma left_neg (op : Odd p) (hp : 3 ≤ p) (a d : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_h : RatWin W (-a) d),
    RatWin W a d := by
  intro RatWin h
  apply Rules.reflect R
  apply Rules.slide R op hp _ _ (-1)
  convert h using 1
  ring

lemma divide (op : Odd p) (hp : 3 ≤ p) {u : ℕ} (hu : Odd u) (hup : u ≤ p)
    (a d : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_h : RatWin W a (u*d)),
    RatWin W a d := by
  intro RatWin h
  obtain ⟨k, hk⟩ := hu
  unfold RatWin at *
  apply Rules.translate R op hp _ _ (-(k:ℤ))
  apply Rules.shrink R op hp (show Odd u from ⟨k,hk⟩) hup
  convert h using 1
  rw [hk]
  push_cast
  ring

lemma divide_exact (op : Odd p) (hp : 3 ≤ p) {u : ℕ} (hu : Odd u) (hup : u ≤ p)
    (a d : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_h : RatWin W a d),
    RatWin W (u*a) d := by
  intro RatWin h
  apply Rules.divide R op hp hu hup
  have hpos : 0 < u := by obtain ⟨k,hk⟩ := hu; omega
  unfold RatWin at *
  convert (R.1 (show (u:ℤ) ≠ 0 from by positivity) _ _).mpr h using 1
  ring

lemma win_zero (op : Odd p) (hp : 3 ≤ p) (d : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    RatWin W 0 d := by
  intro RatWin
  apply Rules.reflect R
  apply Rules.half R op hp
  rw [show 2*(d-0)-d-d = 0 by ring]
  exact R.2.2.2.2 _

lemma euclid {t : ℕ} (ht : 0 < t) (htp : t ≤ p) (a d : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_h : RatWin W (p*a-t*d) ((2*p+1)*a-2*t*d)),
    RatWin W a d := by
  intro RatWin h
  unfold RatWin at *
  apply R.2.2.2.1 t ht htp
  convert (R.1 (show (2:ℤ) ≠ 0 from by decide) _ _).mpr h using 1 <;> ring

lemma normalize_sign (a b : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_hw : ∀ x : ℤ, RatWin W x b.natAbs),
    RatWin W a b := by
  intro RatWin hw
  by_cases hb : 0 ≤ b
  · simpa [Int.natCast_natAbs, abs_of_nonneg hb] using hw a
  · have h := hw (-a)
    rw [Int.natCast_natAbs, abs_of_neg (by omega)] at h
    unfold RatWin at *
    apply (R.1 (show (-1:ℤ) ≠ 0 from by decide) _ _).mp
    convert h using 1 <;> ring

omit R in
lemma centered_residue (a : ℤ) {d r : ℕ} (hcop : Nat.Coprime d r) (hro : Odd r) :
    ∃ i b : ℤ, -(r:ℤ) < 2*i ∧ 2*i < r ∧ a + 2*i*d = (r:ℤ)*b := by
  have hc : IsCoprime (↑(2*d) : ℤ) (r:ℤ) := Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_two_left.mpr hro).mul_left hcop)
  obtain ⟨u,v,hc⟩ := hc
  push_cast at hc
  obtain ⟨k,hk⟩ := hro
  have hr : 0 < (r : ℤ) := by omega
  let w := -u*a + k
  let i := w % r - k
  have h1 := Int.emod_nonneg w hr.ne'
  have h2 := Int.emod_lt_of_pos w hr
  refine ⟨i, v*a - (w/r)*(2*d), by dsimp [i]; omega, by dsimp [i]; omega, ?_⟩
  have ei : i = -u*a - w/r*r := by
    have hh := Int.emod_add_ediv_mul w r
    unfold i
    unfold w at *
    omega
  rw [ei]
  linear_combination -a * hc

omit R in
lemma nearest (hp : 3 ≤ p) {d : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime d (2*p+1)) (a : ℤ) (ha : (d:ℤ) < 2*a) (ha' : a < d) :
    ∃ t : ℕ, 0 < t ∧ t ≤ p ∧ ((2*p+1)*a-2*(t:ℤ)*d).natAbs < d := by
  let v := (2*(p:ℤ)+1)*a + d
  let u := v / (2*(d:ℤ))
  have hdp : 0 < (2*(d:ℤ)) := by omega
  have h1 : 1 ≤ u := by
    unfold u
    rw [Int.le_ediv_iff_mul_le hdp]
    unfold v
    nlinarith
  have h2 : u < p+1 := by
    unfold u
    rw [Int.ediv_lt_iff_lt_mul hdp]
    unfold v
    nlinarith
  have hn : ¬ (d:ℤ) ∣ (2*p+1)*a := by
    intro hh
    have hi := Nat.isCoprime_iff_coprime.mpr hc
    push_cast at hi
    have hda := hi.dvd_of_dvd_mul_left hh
    have hw := Int.le_of_dvd (by omega : 0 < a) hda
    omega
  have hz : v % (2*(d:ℤ)) ≠ 0 := by
    intro hh
    have hv := Int.dvd_iff_emod_eq_zero.mpr hh
    have hvd : (d:ℤ) ∣ v := dvd_trans (dvd_mul_left _ _) hv
    apply hn
    exact (dvd_add_left (dvd_refl (d:ℤ))).mp hvd
  have hl := Int.emod_nonneg v hdp.ne'
  have hu := Int.emod_lt_of_pos v hdp
  have he : (2*p+1)*a-2*(u.toNat:ℤ)*d = v % (2*(d:ℤ)) - d := by
    rw [Int.toNat_of_nonneg (by omega)]
    have hh := Int.emod_add_ediv_mul v (2*(d:ℤ))
    change v % (2*(d:ℤ)) + u * (2*d) = v at hh
    dsimp [v] at hh ⊢
    linarith
  exact ⟨u.toNat, by omega, by omega, by rw [he]; omega⟩

omit R in
lemma correct_index {d t r : ℕ} (hd : Nat.Coprime d (2*p+1))
    (ht : 0 < t) (htp : t ≤ p)
    (hrt : r ∣ t) (hrn : r ∣ 2*p+1) (a : ℤ) :
    ∃ i b s : ℤ, a+2*i*d = (r:ℤ)*b ∧ (t:ℤ)+(2*p+1)*i = (r:ℤ)*s ∧
      0 < s.natAbs ∧ s.natAbs ≤ p := by
  have hro : Odd r := (show Odd (2*p+1) from ⟨p,rfl⟩).of_dvd_nat hrn
  obtain ⟨i, b, hl, hu, he⟩ := centered_residue a (hd.of_dvd_right hrn) hro
  have hdn := Int.natCast_dvd_natCast.mpr hrn
  push_cast at hdn
  obtain ⟨s, hs⟩ := dvd_add (Int.natCast_dvd_natCast.mpr hrt) (dvd_mul_of_dvd_left hdn i)
  have hr : 0 < (r:ℤ) := by obtain ⟨k,hk⟩ := hro; omega
  have hn : 0 < 2*(p:ℤ)+1 := by omega
  have hsl : -(2*(p:ℤ)+1) < 2*s := by
    apply lt_of_mul_lt_mul_left _ hr.le
    nlinarith [mul_lt_mul_of_pos_left hl hn]
  have hsu : 2*s < 2*(p:ℤ)+1 := by
    apply lt_of_mul_lt_mul_left _ hr.le
    nlinarith [mul_le_mul_of_nonneg_left (show 2*i+1 ≤ (r:ℤ) by omega) hn.le]
  have hs0 : s ≠ 0 := by
    rintro rfl
    rcases le_or_gt 0 i with h | h
    · nlinarith [mul_nonneg hn.le h]
    · nlinarith [mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) hn.le]
  exact ⟨i,b,s,he,hs,Int.natAbs_pos.mpr hs0,by omega⟩

omit R in
lemma coprime_remainder {d t : ℕ} (hd : Nat.Coprime d (2*p+1))
    (ht : Nat.Coprime t (2*p+1)) (a : ℤ) :
    Nat.Coprime ((2*p+1)*a-2*(t:ℤ)*d).natAbs (2*p+1) := by
  have h := ((Nat.coprime_two_left.mpr (show Odd (2*p+1) from ⟨p,rfl⟩)).mul_left ht).mul_left hd
  rw [← Nat.isCoprime_iff_coprime] at h
  push_cast at h
  have hz : IsCoprime ((2*p+1)*a-2*(t:ℤ)*d) (↑(2*p+1) : ℤ) := by
    push_cast
    obtain ⟨u,v,he⟩ := h
    refine ⟨-u, v+u*a, ?_⟩
    linear_combination he
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] at hz
  exact hz

lemma repair (op : Odd p) (hp : 3 ≤ p) {d t : ℕ} (hd : Nat.Coprime d (2*p+1))
    (ht : 0 < t) (htp : t ≤ p) (a : ℤ) (hbad : ¬Nat.Coprime t (2*p+1)) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∃ (b : ℤ) (u : ℕ), 0 < u ∧ u ≤ p ∧
        ((2*p+1)*b-2*(u:ℤ)*d).natAbs < ((2*p+1)*a-2*(t:ℤ)*d).natAbs ∧
        (RatWin W b d → RatWin W a d) := by
  intro RatWin
  obtain ⟨r, hr, hrt, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hr2 := hr.two_le
  have hro : Odd r := (show Odd (2*p+1) from ⟨p,rfl⟩).of_dvd_nat hrn
  have hrp := (Nat.le_of_dvd ht hrt).trans htp
  obtain ⟨i,b,s,ha,hs,h0,h1⟩ := correct_index hd ht htp hrt hrn a
  have he : (2*p+1)*a-2*(t:ℤ)*d = r*((2*p+1)*b-2*s*d) := by
    linear_combination (2*(p:ℤ)+1) * ha - 2*(d:ℤ)*hs
  have hw : RatWin W b d → RatWin W a d := by
    intro h
    apply Rules.slide R op hp _ _ (2*i)
    rw [ha]
    exact Rules.divide_exact R op hp hro hrp _ _ h
  have hn : (2*p+1)*b-2*s*d ≠ 0 := by
    intro hz
    have hdn : (↑(2*p+1) : ℤ) ∣ 2*s*d := by
      refine ⟨b, ?_⟩
      push_cast
      linarith
    have hh := hd.symm.dvd_of_dvd_mul_right (show 2*p+1 ∣ (2*s).natAbs * d by
      rwa [← Int.natAbs_natCast d, ← Int.natAbs_mul, ← Int.natCast_dvd])
    rw [Int.natAbs_mul] at hh
    norm_num at hh
    have := Nat.le_of_dvd (by omega) hh
    omega
  have hl : ((2*p+1)*b-2*s*d).natAbs < ((2*p+1)*a-2*(t:ℤ)*d).natAbs := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn) hr.one_lt
  by_cases hsign : 0 ≤ s
  · refine ⟨b,s.natAbs,h0,h1,?_,hw⟩
    rwa [Int.natAbs_of_nonneg hsign]
  · refine ⟨-b,s.natAbs,h0,h1,?_,fun h => hw (Rules.left_neg R op hp _ _ h)⟩
    rw [Int.natCast_natAbs, abs_of_neg (by omega : s < 0),
      show (2*p+1)*(-b)-2*(-s)*d = -((2*p+1)*b-2*s*d) by ring, Int.natAbs_neg]
    exact hl

lemma shorten (op : Odd p) (hp : 3 ≤ p) {d : ℕ} (hd : Nat.Coprime d (2*p+1)) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    ∀ (_ih : ∀ e < d, Nat.Coprime e (2*p+1) → ∀ x : ℤ, RatWin W x e) (a : ℤ) {t : ℕ} (_ht : 0 < t) (_htp : t ≤ p) (_h : ((2*p+1)*a-2*(t:ℤ)*d).natAbs < d),
    RatWin W a d := by
  intro RatWin ih a t ht htp h
  generalize he : ((2*p+1)*a-2*(t:ℤ)*d).natAbs = k at h
  induction k using Nat.strong_induction_on generalizing a t with
  | h k hk =>
    by_cases hc : Nat.Coprime t (2*p+1)
    · apply Rules.euclid R ht htp
      apply Rules.normalize_sign R
      exact ih _ (he.trans_lt h) (coprime_remainder hd hc a)
    · obtain ⟨b,u,hu,hup,hl,hw⟩ := Rules.repair R op hp hd ht htp a hc
      rw [he] at hl
      apply hw
      exact hk _ hl b hu hup rfl (hl.trans h)

lemma descent (op : Odd p) (hp : 3 ≤ p) (d : ℕ) (hd : Nat.Coprime d (2*p+1))
    (x : ℤ) :
    let RatWin (W : ℤ → ℤ → Prop) (a d : ℤ) := W (2*a-d) d
    RatWin W x d := by
  intro RatWin
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    have hd0 : 0 < d := by
      by_contra! h
      rw [show d = 0 by omega, Nat.coprime_zero_left] at hd
      omega
    have solve (a : ℤ) (ha : (d:ℤ) < 2*a) (ha' : a < d) : RatWin W a d := by
      obtain ⟨t,ht,htp,h⟩ := nearest hp hd0 hd a ha ha'
      exact Rules.shorten R op hp hd ih a ht htp h
    apply Rules.slide R op hp _ _ (-(x/d))
    rw [show x + -(x/d)*d = x % d by linarith [Int.emod_add_ediv_mul x d]]
    have h1 := Int.emod_nonneg x (by omega : (d:ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0:ℤ) < d)
    rcases lt_trichotomy (d:ℤ) (2*(x%d)) with h | h | h
    · exact solve _ h h2
    · rw [show 2*(x%d)-d = 0 by omega]
      exact R.2.2.2.2 _
    · by_cases h0 : x % d = 0
      · rw [h0]
        exact Rules.win_zero R op hp _
      · apply Rules.reflect R
        exact solve _ (by omega) (by omega)

end Rules

/- Moves used to implement the two by two transformations. -/
lemma can_step {x : Fin n → ℚ} {s : Finset (Fin n)} (hs : s.card = p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
    ∀ (_h : Can p q (avg s x)),
    Can p q x := by
  intro Can avg h
  exact Relation.ReflTransGen.head ⟨s, Or.inl hs, fun _ => rfl⟩ h

lemma avg_sum {x : Fin n → ℚ} {s : Finset (Fin n)} (hs : 0 < s.card) :
    let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
    ∑ i, avg s x i = ∑ i, x i := by
  intro avg
  have h1 : ∑ i ∈ sᶜ, avg s x i = ∑ i ∈ sᶜ, x i :=
    sum_congr rfl fun _ hi => if_neg (mem_compl.mp hi)
  have h2 : ∑ i ∈ s, avg s x i = ∑ i ∈ s, x i := by
    rw [sum_eq_card_nsmul (b := (∑ j ∈ s, x j)/(s.card : ℚ))
      (fun i hi => show avg s x i = _ from if_pos hi), nsmul_eq_mul]
    have hne : (s.card : ℚ) ≠ 0 := by positivity
    field_simp
  rw [← s.sum_compl_add_sum, h1, h2, s.sum_compl_add_sum]

lemma take_out (hn : n = 2*p+1) {A B : Finset (Fin n)}
    (ha : A.card = p) (hb : B.card = p) (hab : Disjoint A B) :
    ∃ i, i ∉ A ∧ i ∉ B ∧ (A ∪ B)ᶜ = {i} := by
  have hc : ((A ∪ B)ᶜ).card = 1 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hab, ha, hb]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  have h : i ∉ A ∪ B := mem_compl.mp (hi.symm ▸ mem_singleton_self i)
  exact ⟨i,fun h' => h (mem_union_left _ h'), fun h' => h (mem_union_right _ h'),hi⟩

lemma two_moves (hn : n = 2*p+1) (hp : 0 < p) {v : Fin n → ℚ}
    (hv : ∑ i, v i = 0) (A : Finset (Fin n)) (ha : A.card = p)
    (z : Fin n) (hz : z ∉ A) (x y : ℚ)
    (ha' : ∑ i ∈ A, v i = x) (hz' : v z = -(x+y)) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    ∀ (_h : ∀ (u : Fin n → ℚ) (B : Finset (Fin n)), (∑ i, u i = 0) →
        B.card = p → Disjoint A B →
        (∀ i ∈ A, u i = x / p) → (∀ i ∈ B, u i = y / p) → Can p q u),
    Can p q v := by
  intro Can h
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  let B := (insert z A)ᶜ
  have hb : B.card = p := by
    unfold B
    rw [card_compl, Fintype.card_fin,
      card_insert_of_notMem hz, ha]
    omega
  have hab : Disjoint A B :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp hj) (mem_insert_of_mem hi)
  have hb' : ∑ i ∈ B, v i = y := by
    have e := (insert z A).sum_compl_add_sum v
    rw [sum_insert hz, ha', hz', hv] at e
    unfold B
    linarith
  have he : ∑ i ∈ B, avg A v i = y :=
    (sum_congr rfl fun _ hi => if_neg (disjoint_left.mp hab.symm hi)).trans hb'
  apply can_step ha
  apply can_step hb
  apply h (avg B (avg A v)) B _ hb hab
  · intro i hi
    rw [avgEq, if_neg (disjoint_left.mp hab hi), avgEq, if_pos hi, ha', ha]
  · intro i hi
    rw [avgEq, if_pos hi, he, hb]
  · rw [avg_sum (by omega : 0 < B.card), avg_sum (by omega : 0 < A.card), hv]

lemma enter (hn : n = 2*p+1) (hp : 0 < p) {v : Fin n → ℚ}
    (hv : ∑ i, v i = 0) (A : Finset (Fin n)) (ha : A.card = p)
    (z : Fin n) (hz : z ∉ A) {S D : ℤ} :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Blocks (n p q : ℕ) (S D : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((S : ℚ) + D)) →
        (∀ i ∈ B, v i = c * ((S : ℚ) - D)) → Can p q v
    ∀ (_h : Blocks n p q S D) (c : ℚ) (_ha' : ∑ i ∈ A, v i = c*((S:ℚ)+D)) (_hz' : v z = -2*c*S),
    Can p q v := by
  intro Can Blocks h c ha' hz'
  apply two_moves hn hp hv A ha z hz _ (c*((S:ℚ)-D)) ha' (by rw [hz']; ring)
  intro u B hu hb hab hu1 hu2
  apply h u (c/p) A B hu ha hb hab
  · intro i hi
    rw [hu1 i hi]
    ring
  · intro i hi
    rw [hu2 i hi]
    ring

lemma variable_sum {v : Fin n → ℚ} {A B : Finset (Fin n)}
    (ha : A.card = p) (hb : B.card = p) (hab : Disjoint A B)
    {x y : ℚ} (hx : ∀ i ∈ A, v i = x) (hy : ∀ i ∈ B, v i = y)
    {t : ℕ} (ht : t ≤ p) :
    ∃ s : Finset (Fin n), s.card = p ∧ s ⊆ A ∪ B ∧
      ∑ i ∈ s, v i = ((p:ℚ)-t)*x + t*y ∧ (0 < t → ∃ i ∈ A, i ∉ s) := by
  obtain ⟨u,hu,hcu⟩ := exists_subset_card_eq (s := A) (show p-t ≤ A.card by omega)
  obtain ⟨w,hw,hcw⟩ := exists_subset_card_eq (s := B) (show t ≤ B.card by omega)
  have hd := Disjoint.mono hu hw hab
  refine ⟨u ∪ w, ?_, union_subset_union hu hw, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hcu, hcw]
    omega
  · rw [sum_union hd, sum_eq_card_nsmul (fun i hi => hx i (hu hi)),
      sum_eq_card_nsmul (fun i hi => hy i (hw hi)), nsmul_eq_mul, nsmul_eq_mul, hcu, hcw,
      Nat.cast_sub ht]
  · intro ht'
    by_contra! h
    have hsub : A ⊆ u := by
      intro i hi
      exact (mem_union.mp (h i hi)).resolve_right fun hh => disjoint_left.mp hab hi (hw hh)
    have := card_le_card hsub
    omega

lemma blocks_zero (hn : n = 2*p+1) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Blocks (n p q : ℕ) (S D : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((S : ℚ) + D)) →
        (∀ i ∈ B, v i = c * ((S : ℚ) - D)) → Can p q v
    Blocks n p q 0 0 := by
  intro Can Blocks v c A B hv ha hb hab hx hy
  simp only [Int.cast_zero, add_zero, sub_zero, mul_zero] at hx hy
  have h : ∀ i ∈ A ∪ B, v i = 0 := by
    intro i hi
    exact (mem_union.mp hi).elim (hx i) (hy i)
  obtain ⟨z, _, _, he⟩ := take_out hn ha hb hab
  have hz := (A ∪ B).sum_compl_add_sum v
  rw [he, sum_singleton, sum_eq_zero h, hv, add_zero] at hz
  have heq : v = fun _ => 0 := by
    ext i
    by_cases hi : i ∈ A ∪ B
    · exact h i hi
    · have hi' := mem_compl.mpr hi
      rw [he, mem_singleton] at hi'
      exact hi' ▸ hz
  rw [heq]

lemma matching_set {v : Fin n → ℚ} {A B : Finset (Fin n)}
    (hab : Disjoint A B) {x : ℚ}
    (hx : ∀ i ∈ A, v i = x) (hy : ∀ i ∈ B, v i = -x)
    (z : Fin n) (hz : z ∉ A ∪ B) (hvz : v z = 0)
    (hcard : A.card = B.card) :
    (insert z (A ∪ B)).card = 2*A.card+1 ∧ ∑ i ∈ insert z (A ∪ B), v i = 0 := by
  constructor
  · rw [card_insert_of_notMem hz, card_union_of_disjoint hab]
    omega
  · rw [sum_insert hz, hvz, sum_union hab, sum_eq_card_nsmul hx,
      sum_eq_card_nsmul hy, hcard, nsmul_eq_mul, nsmul_eq_mul, mul_neg, add_neg_cancel, add_zero]

lemma blocks_done (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p) (D : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Blocks (n p q : ℕ) (S D : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((S : ℚ) + D)) →
        (∀ i ∈ B, v i = c * ((S : ℚ) - D)) → Can p q v
    Blocks n p q 0 D := by
  intro Can Blocks
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  intro v c A B hv ha hb hab hx hy
  simp only [Int.cast_zero, zero_add, zero_sub, mul_neg] at hx hy
  obtain ⟨z, hza, hzb, he⟩ := take_out hn ha hb hab
  have hz := (A ∪ B).sum_compl_add_sum v
  rw [he, sum_singleton, sum_union hab, sum_eq_card_nsmul hx,
    sum_eq_card_nsmul hy, ha, hb, nsmul_eq_mul, nsmul_eq_mul, mul_neg, add_neg_cancel, hv, add_zero] at hz
  obtain ⟨k,hk⟩ := op
  obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq (s := A) (show k ≤ A.card by omega)
  obtain ⟨V,hw,hcw⟩ := exists_subset_card_eq (s := B) (show k ≤ B.card by omega)
  have hzn : z ∉ U ∪ V := by
    intro hh
    exact (mem_union.mp hh).elim (fun h => hza (hu h)) (fun h => hzb (hw h))
  let s := insert z (U ∪ V)
  obtain ⟨hcs, hvs⟩ := matching_set (Disjoint.mono hu hw hab)
    (fun i hi => hx i (hu hi)) (fun i hi => hy i (hw hi)) z hzn hz (by omega)
  have hs : s.card = p := by rw [hcs, hcu, hk]
  have h0 (i : Fin n) (hi : i ∈ s) : avg s v i = 0 := by
    rw [avgEq, if_pos hi, show ∑ j ∈ s, v j = 0 from hvs, zero_div]
  have hu' : A \ U ⊆ A := sdiff_subset
  have hw' : B \ V ⊆ B := sdiff_subset
  have hdis : Disjoint s ((A \ U) ∪ (B \ V)) := by
    rw [disjoint_left]
    intro i hi hi'
    rcases mem_insert.mp hi with rfl | hh
    · exact (mem_union.mp hi').elim (fun h => hza (hu' h)) (fun h => hzb (hw' h))
    rcases mem_union.mp hh with h | h <;> rcases mem_union.mp hi' with h' | h'
    · exact (mem_sdiff.mp h').2 h
    · exact disjoint_left.mp hab (hu h) (hw' h')
    · exact disjoint_left.mp hab (hu' h') (hw h)
    · exact (mem_sdiff.mp h').2 h
  have hA : (A \ U).card = p-k := by rw [card_sdiff_of_subset hu, ha, hcu]
  have hB : (B \ V).card = p-k := by rw [card_sdiff_of_subset hw, hb, hcw]
  obtain ⟨U',hu2,hcu2⟩ := exists_subset_card_eq (s := A \ U)
    (show k ≤ (A \ U).card by omega)
  obtain ⟨V',hw2,hcw2⟩ := exists_subset_card_eq (s := B \ V)
    (show k ≤ (B \ V).card by omega)
  have hd := Disjoint.mono (Subset.refl s) (union_subset_union hu2 hw2) hdis
  have hx' (i : Fin n) (hi : i ∈ U') : avg s v i = c * D :=
    (if_neg (disjoint_left.mp hd.symm (mem_union_left _ hi))).trans (hx i (hu' (hu2 hi)))
  have hy' (i : Fin n) (hi : i ∈ V') : avg s v i = -(c * D) :=
    (if_neg (disjoint_left.mp hd.symm (mem_union_right _ hi))).trans (hy i (hw' (hw2 hi)))
  have hzs : z ∈ s := mem_insert_self _ _
  obtain ⟨hcs', hvs'⟩ := matching_set
    (Disjoint.mono (Subset.trans hu2 hu') (Subset.trans hw2 hw') hab)
    hx' hy' z (disjoint_left.mp hd hzs) (h0 z hzs) (by omega)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have his : i ∈ s := mem_insert_of_mem (mem_union_left _ hi)
  have hi' : i ∉ insert z (U' ∪ V') := by
    intro hh
    rcases mem_insert.mp hh with h | h
    · exact hza (h ▸ hu hi)
    · exact disjoint_left.mp hd his h
  apply can_step hs
  apply enter hn (by omega) (by rw [avg_sum (by omega : 0 < s.card), hv])
    (insert z (U' ∪ V')) (by omega) i hi' (blocks_zero hn) 0
  · simpa using hvs'
  · simpa using h0 i his

lemma rules_blocks (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p) :
    let Rules (p : ℕ) (W : ℤ → ℤ → Prop) : Prop :=
      (∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y) ∧
        (∀ x y, W (-x) y → W x y) ∧
        (∀ u : ℕ, u ≤ p → Odd u → ∀ x y, W (p*x) (u*y) → W x y) ∧
        (∀ t : ℕ, 0 < t → t ≤ p → ∀ x y,
        W (-(x+y)) ((2*(p : ℤ)+1)*(x+y) - 4*t*y) → W x y) ∧
        (∀ y, W 0 y)
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Blocks (n p q : ℕ) (S D : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((S : ℚ) + D)) →
        (∀ i ∈ B, v i = c * ((S : ℚ) - D)) → Can p q v
    Rules p (Blocks n p q) := by
  intro Rules Can Blocks
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha x y
    have hq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    constructor
    · intro h v c A B hv ha' hb hab hx hy
      apply h v (c/a) A B hv ha' hb hab
      · intro i hi
        rw [hx i hi]
        push_cast
        field_simp
      · intro i hi
        rw [hy i hi]
        push_cast
        field_simp
    · intro h v c A B hv ha' hb hab hx hy
      apply h v (c*a) A B hv ha' hb hab
      · intro i hi
        rw [hx i hi]
        push_cast
        ring
      · intro i hi
        rw [hy i hi]
        push_cast
        ring
  · intro x y h v c A B hv ha hb hab hx hy
    apply h v (-c) B A hv hb ha hab.symm
    · intro i hi
      rw [hy i hi, Int.cast_neg]
      ring
    · intro i hi
      rw [hx i hi, Int.cast_neg]
      ring
  · intro u hup uo x y h v c A B hv ha hb hab hx hy
    let t := (p-u)/2
    have he : p = 2*t+u := by
      have := Nat.odd_iff.mp uo
      have := Nat.odd_iff.mp op
      unfold t
      omega
    obtain ⟨s,hs,hsu,hsm,_⟩ := variable_sum ha hb hab hx hy (show t ≤ p by omega)
    obtain ⟨z,hza,hzb,hz⟩ := take_out hn ha hb hab
    have hzs : z ∉ s := fun hz' => (mem_union.mp (hsu hz')).elim hza hzb
    have hsum := (A ∪ B).sum_compl_add_sum v
    rw [hz, sum_singleton, sum_union hab, sum_eq_card_nsmul hx,
      sum_eq_card_nsmul hy, ha, hb, nsmul_eq_mul, nsmul_eq_mul, hv] at hsum
    apply enter hn (by omega) hv s hs z hzs h c
    · rw [hsm, he]
      push_cast
      ring
    · push_cast
      linarith
  · intro t ht htp x y h v c A B hv ha hb hab hx hy
    obtain ⟨s,hs,_,hsm,he⟩ := variable_sum ha hb hab hx hy htp
    obtain ⟨z,hza,hzs⟩ := he ht
    apply enter hn (by omega) hv s hs z hzs h (c/2)
    · rw [hsm]
      push_cast
      ring
    · rw [hx z hza]
      push_cast
      ring
  · exact blocks_done hn op hp

lemma blocks_win (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p)
    (a d : ℤ) (hd : Nat.Coprime d.natAbs n) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Blocks (n p q : ℕ) (S D : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((S : ℚ) + D)) →
        (∀ i ∈ B, v i = c * ((S : ℚ) - D)) → Can p q v
    Blocks n p q (2*a-d) d := by
  intro Can Blocks
  rw [hn] at hd
  have r := rules_blocks (q := q) hn op hp
  exact Rules.normalize_sign (W := Blocks n p q) r a d (Rules.descent (W := Blocks n p q) r op hp d.natAbs hd)

lemma finish_pair (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0) {A : Finset (Fin n)} (ha : A.card = p)
    (z : Fin n) (hz : z ∉ A) (hd : Nat.Coprime (2 * ∑ i ∈ A, v i + v z).natAbs n) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    Can p q (fun i => (v i : ℚ)) := by
  intro Can
  let a := ∑ i ∈ A, v i
  let d := 2*a + v z
  apply enter hn (by omega) (v := fun i => (v i : ℚ)) _ A ha z hz
    (blocks_win hn op hp a d hd) (1/2)
  · rw [← Int.cast_sum]
    unfold d a
    push_cast
    ring
  · unfold d
    push_cast
    ring
  · rw [← Int.cast_sum, hv, Int.cast_zero]

/- Preparing a coprime difference between the two blocks. -/
lemma oddf (hn : n = 2*p+1) (hr : r ∈ n.primeFactors) : 3 ≤ r := by
  have h := Nat.prime_of_mem_primeFactors hr
  have ho : Odd n := ⟨p,hn⟩
  have h1 := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr))
  have h2 := h.two_le
  omega

lemma p_unit (hn : n = 2*p+1) (hr : r ∈ n.primeFactors) : (p : ZMod r) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hh
  have hs := Nat.dvd_of_mem_primeFactors hr
  rw [hn] at hs
  have h1 := Nat.dvd_sub hs (dvd_mul_of_dvd_right hh 2)
  exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one (by simpa using h1)

lemma weight_card (hn : n = 2*p+1) {T : Finset ℕ} (ht : T ⊆ n.primeFactors) :
    let weight (T : Finset ℕ) := ∏ r ∈ T, r
    3^T.card ≤ weight T ∧ 2*T.card + 1 ≤ weight T := by
  intro weight
  have h0 (k : ℕ) : 2*k+1 ≤ 3^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have h1 : 3^T.card ≤ weight T := pow_card_le_prod T id 3 fun _ h => oddf hn (ht h)
  exact ⟨h1,(h0 _).trans h1⟩

lemma slots_count (hn : n = 2*p+1) : 2*n.primeFactors.card ≤ p+1 := by
  have aux (k : ℕ) : 4*k ≤ 3^k+1 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have h : 1 ≤ 3^k := Nat.one_le_pow k 3 (by omega)
      omega
  have hle : 3^n.primeFactors.card ≤ n :=
    (weight_card hn (Subset.refl _)).1.trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _))
  have := aux n.primeFactors.card
  omega

lemma weight_ineq {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (h : (2*k+1)*a ≤ b) :
    3*a+2*k ≤ b+2 := by
  nlinarith

lemma room_for_step (hn : n = 2*p+1) {T : Finset ℕ} (ht : T ⊆ n.primeFactors)
    (hm : T.card < n.primeFactors.card) {c : ℕ} :
    let weight (T : Finset ℕ) := ∏ r ∈ T, r
    ∀ (_hc : n + 2*T.card ≤ 2*c + weight T + 2*n.primeFactors.card),
    weight T ≤ c+1 := by
  intro weight hc
  have h := (weight_card hn (sdiff_subset (s := n.primeFactors) (t := T))).2
  rw [card_sdiff_of_subset ht] at h
  have h1 : 2*T.card+1 ≤ weight T := (weight_card hn ht).2
  have hw : weight (n.primeFactors \ T) * weight T ≤ n := by
    unfold weight
    rw [prod_sdiff ht]
    exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  let k := n.primeFactors.card - T.card
  have h2 : (2*k+1) * weight T ≤ n := (Nat.mul_le_mul_right _ h).trans hw
  have h4 : 1 ≤ k := by dsimp [k]; omega
  have h5 := weight_ineq h4 (show 1 ≤ weight T by omega) h2
  dsimp [k] at h5
  omega

lemma room_after_step (hn : n = 2*p+1) {T U : Finset ℕ} (ht : T ⊆ U)
    (hu : U ⊆ n.primeFactors) (hm : T.card < U.card) {c t : ℕ} :
    let weight (T : Finset ℕ) := ∏ r ∈ T, r
    ∀ (_hc : n + 2*T.card ≤ 2*c + weight T + 2*n.primeFactors.card) (_hs : c < t + weight T),
    n + 2*U.card ≤ 2*(min (t+1) (p-1)) + weight U + 2*n.primeFactors.card ∨
        U = n.primeFactors := by
  intro weight hc hs
  by_cases he : U = n.primeFactors
  · exact Or.inr he
  left
  have hu' := lt_of_le_of_ne (card_le_card hu) (fun h => he (eq_of_subset_of_card_le hu h.ge))
  have h1 : 2*T.card+1 ≤ weight T := (weight_card hn (Subset.trans ht hu)).2
  have h2 : 2*U.card+1 ≤ weight U := (weight_card hn hu).2
  have h3 := (weight_card hn (Subset.trans sdiff_subset hu : U \ T ⊆ _)).2
  rw [card_sdiff_of_subset ht] at h3
  have heq : weight (U \ T) * weight T = weight U := prod_sdiff ht
  have h4 : 3*weight T + 2*(U.card - T.card) ≤ weight U + 2 := by
    exact weight_ineq (by omega) (by omega) ((Nat.mul_le_mul_right _ h3).trans heq.le)
  omega

lemma choose_count (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime) (b x y : ℤ)
    (hx : ∀ r ∈ T, (x : ZMod r) ≠ b) {c : ℕ} :
    let weight (T : Finset ℕ) := ∏ r ∈ T, r
    ∀ (_hc : weight T ≤ c+1),
    ∃ t : ℕ, t ≤ c ∧ c < t+weight T ∧
        ∀ r ∈ T, (t : ZMod r) * ((x:ZMod r)-b) + (y-b) ≠ 0 := by
  intro weight hc
  let a (r : ℕ) := if (y:ZMod r) = b then c+r-1 else c
  have hp : Set.Pairwise (T : Set ℕ) (fun i j => Nat.Coprime (id i) (id j)) := by
    intro i hi j hj h
    rw [id, id, (hT i hi).coprime_iff_not_dvd, (hT j hj).dvd_iff_eq (hT i hi).ne_one]
    exact Ne.symm h
  have hz : ∀ i ∈ T, id i ≠ 0 := fun i hi => (hT i hi).ne_zero
  let z := Nat.chineseRemainderOfFinset a id T hz hp
  let k := z.val
  have hk := z.property
  have hl : k < weight T := by
    have h := Nat.chineseRemainderOfFinset_lt_prod a id (t := T) hz hp
    exact h
  refine ⟨c-k, by omega, by omega, ?_⟩
  intro r hr
  have hr2 := (hT r hr).two_le
  have he : (k : ZMod r) = a r := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk r hr)
  rw [Nat.cast_sub (show k ≤ c by omega), he]
  by_cases hy : (y:ZMod r) = b
  · rw [show a r = c+r-1 by simp [a,hy], Nat.cast_sub (by omega : 1 ≤ c+r),
      Nat.cast_add, ZMod.natCast_self, Nat.cast_one, hy, sub_self]
    convert sub_ne_zero.mpr (hx r hr) using 1
    ring
  · rw [show a r = c by simp [a,hy], sub_self, zero_mul, zero_add]
    exact sub_ne_zero.mpr hy

lemma lift_affine {v : Fin n → ℚ} (hp : 0 < p) (hq : 0 < q)
    (c d : ℚ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    ∀ (_h : Can p q v),
    Relation.ReflTransGen (Step p q) (fun i => d + c*v i) (fun _ => d) := by
  intro Can h
  let f (x : Fin n → ℚ) := fun i => d + c*x i
  have hl : Step p q ≤ Function.onFun (Step p q) f := by
    intro x y hxy
    obtain ⟨s,hs,he⟩ := hxy
    refine ⟨s,hs,?_⟩
    intro i
    dsimp [f]
    rw [he]
    split
    · have hne : (s.card : ℚ) ≠ 0 := by
        have : 0 < s.card := by omega
        positivity
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
    · rfl
  have hh : Relation.ReflTransGen (Step p q) (f v) (f (fun _ => 0)) :=
    Relation.ReflTransGen.lift f hl v (fun _ => 0) h
  simpa [f] using hh

lemma scale_can {v : Fin n → ℚ} (c : ℚ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    ∀ (_h : Can p q v),
    Can p q (fun i => c*v i) := by
  intro Can h
  let f (x : Fin n → ℚ) := fun i => c*x i
  have hl : Step p q ≤ Function.onFun (Step p q) f := by
    intro x y hxy
    obtain ⟨s,hs,he⟩ := hxy
    refine ⟨s,hs,?_⟩
    intro i
    dsimp [f]
    rw [he]
    split
    · rw [← Finset.mul_sum, mul_div_assoc]
    · rfl
  have hh : Relation.ReflTransGen (Step p q) (f v) (f (fun _ => 0)) :=
    Relation.ReflTransGen.lift f hl v (fun _ => 0) h
  simpa [Can, f] using hh

lemma act_can (hp : 0 < p) {v : Fin n → ℤ} {s : Finset (Fin n)} (hs : s.card = p) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_he : ICan p q (act s v)),
    ICan p q v := by
  intro act Can ICan he
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  have hn : (p : ℚ) ≠ 0 := by positivity
  unfold ICan at *
  apply can_step hs
  convert scale_can (1/(p : ℚ)) he using 1
  ext i
  change avg s (fun j => (v j : ℚ)) i = _
  rw [avgEq, actEq, hs]
  split
  · rw [Int.cast_sum]
    ring
  · rw [Int.cast_mul, Int.cast_natCast]
    field_simp

lemma diverse_act {v : Fin n → ℤ} {s : Finset (Fin n)}
    (hn : n = 2*p+1) (hs : s.card = p)
    (h : ∀ r ∈ n.primeFactors, ∃ i ∉ s, ∃ j ∉ s, (v i : ZMod r) ≠ v j) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    Diverse (act s v) := by
  intro act Diverse
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  intro r hr
  let : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
  obtain ⟨i,hi,j,hj,hij⟩ := h r hr
  refine ⟨i,j,?_⟩
  rw [actEq, if_neg hi, actEq, if_neg hj, hs, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast]
  exact fun he => hij (mul_left_cancel₀ (p_unit hn hr) he)

lemma from_clear (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    {A : Finset (Fin n)} (ha : A.card = p) (b : ℤ) (hb : ∀ i ∈ A, v i = b)
    (z : Fin n) (hz : z ∉ A) (he : ∀ r ∈ n.primeFactors, (v z : ZMod r) ≠ b) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ICan p q v := by
  intro Can ICan
  apply finish_pair hn op hp hv ha z hz
  by_contra h
  obtain ⟨r,hr,hr1,hr2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have h0 : n ≠ 0 := by omega
  have hne := he r (Nat.mem_primeFactors.mpr ⟨hr,hr2,h0⟩)
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hr1)
  rw [sum_eq_card_nsmul hb, ha, nsmul_eq_mul] at hh
  have hc : (2*(p:ZMod r)+1) = 0 := by
    have hh' := (ZMod.natCast_eq_zero_iff n r).mpr hr2
    rw [hn] at hh'
    push_cast at hh'
    exact hh'
  push_cast at hh
  apply hne
  apply sub_eq_zero.mp
  linear_combination hh - b * hc

lemma different {v : Fin n → ℤ} :
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    ∀ (_hv : Diverse v) (b : ℤ) (_hr : r ∈ n.primeFactors),
    ∃ i, (v i : ZMod r) ≠ b := by
  intro Diverse hv b hr
  by_contra! h
  obtain ⟨i,j,hij⟩ := hv r hr
  exact hij ((h i).trans (h j).symm)

lemma gain_visible {b x y z : ℤ} {t : ℕ}
    (he : z - p*b = t*(x-b)+(y-b)) :
    let visible (n : ℕ) (b x : ℤ) :=
      n.primeFactors.filter fun r => (x : ZMod r) ≠ b
    ∀ (_ht : ∀ r ∈ visible n b x, (t:ZMod r) * ((x:ZMod r)-b) + (y-b) ≠ 0),
    visible n b x ⊆ visible n z (p*b) ∧
      ∀ r ∈ n.primeFactors, r ∉ visible n z (p*b) →
        (x:ZMod r) = b ∧ (y:ZMod r) = b := by
  intro visible ht
  have help {r : ℕ} (hr : r ∈ n.primeFactors) (h : r ∉ visible n z (p*b)) :
      (t:ZMod r)*((x:ZMod r)-b) + (y-b) = 0 := by
    have hz : ((p*b:ℤ) : ZMod r) = z := by
      by_contra hne
      exact h (mem_filter.mpr ⟨hr,hne⟩)
    have e := congrArg (Int.cast : ℤ → ZMod r) he
    rw [Int.cast_sub,hz, sub_self] at e
    push_cast at e
    exact e.symm
  have hsub : visible n b x ⊆ visible n z (p*b) := by
    intro r hr
    by_contra h
    exact ht r hr (help (mem_filter.mp hr).1 h)
  refine ⟨hsub,?_⟩
  intro r hr hh
  have hx : (x:ZMod r) = b := by
    by_contra hne
    exact hh (hsub (mem_filter.mpr ⟨hr,hne⟩))
  have h := help hr hh
  rw [hx, sub_self, mul_zero, zero_add] at h
  exact ⟨hx,sub_eq_zero.mp h⟩

lemma diverse_merge {v : Fin n → ℤ} (hn : n = 2*p+1) (hp : 3 ≤ p) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let visible (n : ℕ) (b x : ℤ) :=
      n.primeFactors.filter fun r => (x : ZMod r) ≠ b
    ∀ (_hv : Diverse v) {s : Finset (Fin n)} (_hs : s.card = p) (b : ℤ) (_ho : ∃ i ∉ s, v i = b) (_he : ∀ r ∈ n.primeFactors, r ∉ visible n (∑ i ∈ s, v i) (p*b) →
        ∀ i ∈ s, (v i : ZMod r) = b),
    Diverse (act s v) := by
  intro act Diverse visible hv s hs b ho he
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  obtain ⟨i,hi,hib⟩ := ho
  intro r hr
  by_cases h : r ∈ visible n (∑ i ∈ s, v i) (p*b)
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
    refine ⟨i,j,?_⟩
    rw [actEq, if_neg hi, actEq, if_pos hj, hs, hib]
    exact (mem_filter.mp h).2
  · let : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
    obtain ⟨j,hj⟩ := different hv b hr
    have hjs : j ∉ s := fun h' => hj (he r hr h j h')
    refine ⟨j,i,?_⟩
    rw [actEq, if_neg hjs, actEq, if_neg hi, hs, hib, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast]
    exact fun he => hj (mul_left_cancel₀ (p_unit hn hr) he)

lemma push_move {v : Fin n → ℤ} {A X : Finset (Fin n)}
    (ha : A.card = p) (hd : Disjoint A X) {b x : ℤ}
    (hb : ∀ i ∈ A, v i = b) (hx : ∀ i ∈ X, v i = x)
    {j : Fin n} (hja : j ∉ A) (hjx : j ∉ X) {t : ℕ} (ht : t ≤ X.card) (htp : t < p) :
    ∃ s L : Finset (Fin n), s.card = p ∧ L.card = t+1 ∧ L ⊆ A ∧ Disjoint s L ∧
      (∑ i ∈ s, v i) - p*b = t*(x-b) + (v j-b) ∧
      ∀ i ∈ s, v i = b ∨ v i = x ∨ v i = v j := by
  obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq (s := A) (show p-(t+1) ≤ A.card by omega)
  obtain ⟨V,hw,hcw⟩ := exists_subset_card_eq ht
  have hj : j ∉ U ∪ V := fun h => (mem_union.mp h).elim
    (fun h' => hja (hu h')) (fun h' => hjx (hw h'))
  have huv := Disjoint.mono hu hw hd
  refine ⟨insert j (U ∪ V), A \ U, ?_, ?_, sdiff_subset, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hj, card_union_of_disjoint huv]
    omega
  · rw [card_sdiff_of_subset hu]
    omega
  · rw [disjoint_left]
    intro i hi hi'
    obtain ⟨ha',hu'⟩ := mem_sdiff.mp hi'
    rcases mem_insert.mp hi with rfl | h
    · exact hja ha'
    exact (mem_union.mp h).elim hu' (fun hv' => disjoint_left.mp hd ha' (hw hv'))
  · rw [sum_insert hj, sum_union huv, sum_eq_card_nsmul (fun i hi => hb i (hu hi)),
      sum_eq_card_nsmul (fun i hi => hx i (hw hi)), hcu, hcw, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub (by omega : t+1 ≤ p)]
    push_cast
    ring
  · intro i hi
    rcases mem_insert.mp hi with h | h
    · exact Or.inr (Or.inr (congrArg v h))
    rcases mem_union.mp h with h' | h'
    · exact Or.inl (hb i (hu h'))
    · exact Or.inr (Or.inl (hx i (hw h')))

lemma failure_grows (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p)
    {T : Finset ℕ} :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let visible (n : ℕ) (b x : ℤ) :=
      n.primeFactors.filter fun r => (x : ZMod r) ≠ b
    let weight (T : Finset ℕ) := ∏ r ∈ T, r
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Failure (n p q : ℕ) (T : Finset ℕ) : Prop :=
      ∃ (v : Fin n → ℤ) (A X : Finset (Fin n)) (b x : ℤ),
        (∑ i, v i = 0) ∧ Diverse v ∧ ¬ICan p q v ∧
        A.card = p ∧ Disjoint A X ∧ (∀ i ∈ A, v i = b) ∧ (∀ i ∈ X, v i = x) ∧
        0 < X.card ∧ X.card < p ∧ T = visible n b x ∧
        (n + 2*T.card ≤ 2*X.card + weight T + 2*n.primeFactors.card ∨ T = n.primeFactors)
    ∀ (_hf : Failure n p q T),
    ∃ U : Finset ℕ, T.card < U.card ∧ Failure n p q U := by
  intro Can Diverse visible weight ICan Failure hf
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  obtain ⟨v,A,X,b,x,hz,hv,hbad,ha,hd,hb,hx,hxp,hxl,rfl,hroom⟩ := hf
  let T := visible n b x
  have ht : T ⊆ n.primeFactors := filter_subset _ _
  have hne : T ≠ n.primeFactors := by
    intro he
    obtain ⟨i,hi⟩ := card_pos.mp hxp
    apply hbad
    apply from_clear hn op hp hz ha b hb i (disjoint_left.mp hd.symm hi)
    intro r hr
    rw [hx i hi]
    exact (mem_filter.mp (show r ∈ T by rw [he]; exact hr)).2
  have hlt : T.card < n.primeFactors.card := lt_of_le_of_ne (card_le_card ht)
    (fun he => hne (eq_of_subset_of_card_le ht he.ge))
  have hc := hroom.resolve_right hne
  obtain ⟨r,hr,hrn⟩ := Set.not_subset.mp (show ¬(↑n.primeFactors : Set ℕ) ⊆ ↑T from
    fun h => hne (Subset.antisymm ht h))
  have hr' : r ∈ n.primeFactors := hr
  have hxb : (x:ZMod r) = b := by
    by_contra h
    exact hrn (mem_filter.mpr ⟨hr',h⟩)
  obtain ⟨j,hj⟩ := different hv b hr'
  have hja : j ∉ A := fun h => hj (by rw [hb j h])
  have hjx : j ∉ X := fun h => hj (by rw [hx j h, hxb])
  obtain ⟨t,htx,ht',htc⟩ := choose_count T
    (fun _ h => Nat.prime_of_mem_primeFactors (ht h)) b x (v j)
    (fun _ h => (mem_filter.mp h).2) (room_for_step hn ht hlt hc)
  obtain ⟨s,L,hs,hL,hLA,hdis,hval,hvals⟩ := push_move ha hd hb hx hja hjx htx (by omega)
  let z := ∑ i ∈ s, v i
  let U := visible n z (p*b)
  have hu : U ⊆ n.primeFactors := filter_subset _ _
  obtain ⟨hsub,hoff⟩ := gain_visible hval htc
  have hru : r ∈ U := by
    by_contra he
    exact hj (hoff r hr' he).2
  have hsu : T.card < U.card := lt_of_le_of_ne (card_le_card hsub)
    (fun h => hrn (show r ∈ visible n b x by exact (eq_of_subset_of_card_le hsub h.ge).symm.subset hru))
  obtain ⟨X',hx',hcx'⟩ := exists_subset_card_eq (s := L) (show min (t+1) (p-1) ≤ L.card by omega)
  refine ⟨U,hsu,act s v,s,X',z,p*b,act_sum s hz,?_,fun h => hbad (act_can (by omega) hs h),
    hs,Disjoint.mono (Subset.refl s) hx' hdis,fun _ hi => if_pos hi,?_,by omega,by omega,rfl,?_⟩
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
    apply diverse_merge hn hp hv hs b ⟨i,disjoint_left.mp hdis.symm hi,hb i (hLA hi)⟩
    intro l hl ho i hi
    obtain ⟨hh1,hh2⟩ := hoff l hl ho
    rcases hvals i hi with h | h | h
    · rw [h]
    · rw [h,hh1]
    · rw [h,hh2]
  · intro i hi
    rw [actEq, if_neg (disjoint_left.mp hdis.symm (hx' hi)), hs, hb i (hLA (hx' hi))]
  · rw [hcx']
    exact room_after_step hn hsub hu hsu hc ht'

lemma no_failure (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p)
    {T : Finset ℕ} :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let visible (n : ℕ) (b x : ℤ) :=
      n.primeFactors.filter fun r => (x : ZMod r) ≠ b
    let weight (T : Finset ℕ) := ∏ r ∈ T, r
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Failure (n p q : ℕ) (T : Finset ℕ) : Prop :=
      ∃ (v : Fin n → ℤ) (A X : Finset (Fin n)) (b x : ℤ),
        (∑ i, v i = 0) ∧ Diverse v ∧ ¬ICan p q v ∧
        A.card = p ∧ Disjoint A X ∧ (∀ i ∈ A, v i = b) ∧ (∀ i ∈ X, v i = x) ∧
        0 < X.card ∧ X.card < p ∧ T = visible n b x ∧
        (n + 2*T.card ≤ 2*X.card + weight T + 2*n.primeFactors.card ∨ T = n.primeFactors)
    ∀ (_hf : Failure n p q T),
    False := by
  intro Can Diverse visible weight ICan Failure hf
  have high (k : ℕ) : ∃ U : Finset ℕ, k ≤ U.card ∧ Failure n p q U := by
    induction k with
    | zero => exact ⟨T,Nat.zero_le _,hf⟩
    | succ k ih =>
      obtain ⟨U,hu,h⟩ := ih
      obtain ⟨V,hv,h'⟩ := failure_grows hn op hp h
      exact ⟨V,by omega,h'⟩
  obtain ⟨U,hu,h⟩ := high (n.primeFactors.card+1)
  obtain ⟨v,A,X,b,x,_,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  have hl : (visible n b x).card ≤ n.primeFactors.card := card_le_card (filter_subset _ _)
  omega

lemma first_group (hn : n = 2*p+1) {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    ∀ (_hv : Diverse v),
    ∃ s : Finset (Fin n), s.card = p ∧ Diverse (act s v) := by
  intro act Diverse hv
  let Index (n : ℕ) := ↥n.primeFactors
  have h : ∀ r : Index n, ∃ i j, (v i : ZMod r.val) ≠ v j := fun r => hv r.val r.property
  choose i j hij using h
  let A := (univ.image i) ∪ (univ.image j)
  have hc : p ≤ (Aᶜ).card := by
    have hi : (univ.image i).card ≤ n.primeFactors.card := by
      simpa [Index] using (card_image_le (f := i) (s := univ))
    have hj : (univ.image j).card ≤ n.primeFactors.card := by
      simpa [Index] using (card_image_le (f := j) (s := univ))
    have hcu : A.card ≤ (univ.image i).card + (univ.image j).card := card_union_le _ _
    have hh := slots_count hn
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨s,hs,hcs⟩ := exists_subset_card_eq hc
  refine ⟨s,hcs,diverse_act hn hcs ?_⟩
  intro r hr
  let a : Index n := ⟨r,hr⟩
  exact ⟨i a,fun he => mem_compl.mp (hs he) (mem_union_left _ (mem_image_of_mem i (mem_univ a))),
    j a,fun he => mem_compl.mp (hs he) (mem_union_right _ (mem_image_of_mem j (mem_univ a))),
    hij a⟩

lemma second_group (hn : n = 2*p+1) (hp : 3 ≤ p) {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    ∀ (_hv : Diverse v) {A : Finset (Fin n)} (_ha : A.card = p) (b : ℤ) (_hb : ∀ i ∈ A, v i = b),
    ∃ s X : Finset (Fin n), s.card = p ∧ Diverse (act s v) ∧ X ⊆ A ∧ Disjoint s X ∧
        0 < X.card ∧ X.card < p ∧ p+1 ≤ X.card+n.primeFactors.card+1 := by
  intro act Diverse hv A ha b hb
  let Index (n : ℕ) := ↥n.primeFactors
  have h : ∀ r : Index n, ∃ i, (v i : ZMod r.val) ≠ b :=
    fun r => different hv b r.property
  choose i hi using h
  let J := univ.image i
  have hJ : J.card ≤ n.primeFactors.card := by
    simpa [Index,J] using (card_image_le (f := i) (s := univ))
  have hJA : Disjoint A J := by
    rw [disjoint_left]
    intro k hk hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    exact hi r (by rw [hb _ hk])
  have hJ0 : 0 < J.card := by
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    let a : Index n := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩
    exact card_pos.mpr ⟨i a,mem_image_of_mem i (mem_univ a)⟩
  have hlim := slots_count hn
  obtain ⟨L,hl,hcl⟩ := exists_subset_card_eq (s := A) (show p+1-J.card ≤ A.card by omega)
  have hd := Disjoint.mono hl (Subset.refl _) hJA
  let s := (L ∪ J)ᶜ
  have hs : s.card = p := by
    unfold s
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd]
    omega
  have hls (j : Fin n) (hj : j ∈ L) : j ∉ s := fun h => mem_compl.mp h (mem_union_left _ hj)
  obtain ⟨X,hx,hcx⟩ := exists_subset_card_eq (s := L) (show min L.card (p-1) ≤ L.card by omega)
  refine ⟨s,X,hs,?_,Subset.trans hx hl,disjoint_left.mpr (fun _ h h' => hls _ (hx h') h),
    by omega,by omega,by omega⟩
  apply diverse_act hn hs
  intro r hr
  let a : Index n := ⟨r,hr⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < L.card by omega)
  refine ⟨i a,fun h => mem_compl.mp h (mem_union_right _ (mem_image_of_mem i (mem_univ a))),
    k,hls k hk,?_⟩
  rw [hb k (hl hk)]
  exact hi a

lemma integral_two_blocks (hn : n = 2*p+1) (op : Odd p) (hp : 3 ≤ p)
    {v : Fin n → ℤ} (hz : ∑ i, v i = 0) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_hv : Diverse v),
    ICan p q v := by
  intro Can Diverse ICan hv
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  let visible (n : ℕ) (b x : ℤ) :=
    n.primeFactors.filter fun r => (x : ZMod r) ≠ b
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  obtain ⟨s,hs,hd⟩ := first_group hn hv
  let b := ∑ i ∈ s, v i
  obtain ⟨u,X,hu,hU,hx,hdis,hx0,hxp,hroom⟩ := second_group hn hp hd hs b
    (fun _ hi => if_pos hi)
  apply act_can (by omega) hs
  apply act_can (by omega) hu
  by_contra h
  let z := ∑ i ∈ u, act s v i
  let T := visible n z (p*b)
  have ht : T ⊆ n.primeFactors := filter_subset _ _
  have hle := (weight_card hn ht).2
  apply no_failure (q := q) (T := T) hn op hp
  refine ⟨act u (act s v),u,X,z,p*b,act_sum u (act_sum s hz),hU,h,hu,hdis,
    fun _ hi => if_pos hi,?_,hx0,hxp,rfl,Or.inl ?_⟩
  · intro i hi
    rw [actEq,if_neg (disjoint_left.mp hdis.symm hi),hu,actEq,if_pos (hx hi)]
  · omega

/- From the admissibility condition of the question to integral inputs. -/
lemma centered_sum (hn : 0 < n) (x : Fin n → ℚ) : ∑ i, (x i - mean x) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  have hnq : (n:ℚ) ≠ 0 := by positivity
  field_simp
  ring

lemma shape_exists (x : Fin n → ℚ) (hx : ¬∀ i j, x i = x j) :
    ∃ v, IsPrimitiveShape x v := by
  let y (i : Fin n) := x i - mean x
  let D := ∏ i, (y i).den
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (y i).den_nz
  have hDq : (0:ℚ) < D := by positivity
  have hz : ∀ i, ∃ z : ℤ, (D:ℚ)*y i = z := by
    intro i
    obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun j => (y j).den) (mem_univ i)
    refine ⟨(k:ℤ)*(y i).num, ?_⟩
    change D = _ at hk
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm ((y i).den : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
  choose w hw using hz
  have hne : ∃ i ∈ univ, (w i).natAbs ≠ 0 := by
    by_contra! h
    have he (i : Fin n) : x i = mean x := by
      have hw0 : w i = 0 := by have := h i (mem_univ i); omega
      have hi := hw i
      rw [hw0, Int.cast_zero] at hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hDq.ne')
    exact hx fun i j => (he i).trans (he j).symm
  let g := univ.gcd fun i => (w i).natAbs
  have hg : g ≠ 0 := by
    intro h0
    obtain ⟨i,hi,hwi⟩ := hne
    exact hwi ((Finset.gcd_eq_zero_iff.mp h0) i hi)
  have hv : ∀ i, ∃ v : ℤ, w i = g*v := fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (w j).natAbs) (mem_univ i))
  choose v hv using hv
  refine ⟨v,?_,(g:ℚ)/D,by positivity,?_⟩
  · apply Finset.extract_gcd' (fun i => (w i).natAbs) _ hne
    intro i _
    rw [hv i, Int.natAbs_mul, Int.natAbs_natCast]
  · intro i
    have hi := hw i
    rw [hv i, Int.cast_mul, Int.cast_natCast] at hi
    change y i = _
    field_simp
    linarith

lemma shape_sum (hn : 0 < n) {x : Fin n → ℚ} {v : Fin n → ℤ}
    (hv : IsPrimitiveShape x v) : ∑ i, v i = 0 := by
  obtain ⟨_,c,hc,hv⟩ := hv
  have h := centered_sum hn x
  simp_rw [hv] at h
  rw [← Finset.mul_sum, ← Int.cast_sum] at h
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')

lemma diverse_of_adm (hp : ¬p ∣ n) (hq : ¬q ∣ n)
    {x : Fin n → ℚ} {v : Fin n → ℤ} (hv : IsPrimitiveShape x v)
    (ha : ∀ w, IsPrimitiveShape x w → ∀ r : ℕ, r.Prime → r ∣ G w → r = p ∨ r = q) :
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    Diverse v := by
  intro Diverse r hr
  by_contra! h
  have hd : r ∣ G v := by
    apply Finset.dvd_gcd
    intro ij _
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h ij.1 ij.2, sub_self]
  have hdv := Nat.dvd_of_mem_primeFactors hr
  rcases ha v hv r (Nat.prime_of_mem_primeFactors hr) hd with rfl | rfl
  · exact hp hdv
  · exact hq hdv

lemma mix_shape (hp : 0 < p) (hq : 0 < q) {x : Fin n → ℚ} {v : Fin n → ℤ}
    (hv : IsPrimitiveShape x v) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_hc : ICan p q v),
    Mixable p q x := by
  intro Can ICan hc
  obtain ⟨_,c,_,hv⟩ := hv
  have h := lift_affine hp hq c (mean x) hc
  have he : (fun i => mean x+c*(v i:ℚ)) = x := by
    ext i
    rw [← hv]
    ring
  rw [he] at h
  exact h

lemma mix_constant (hn : 0 < n) {x : Fin n → ℚ} (hx : ∀ i j, x i = x j) :
    Mixable p q x := by
  have h : x = fun _ => mean x := by
    ext i
    rw [mean, sum_eq_card_nsmul (fun j _ => hx j i), card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hq : (n:ℚ) ≠ 0 := by positivity
    field_simp
  unfold Mixable
  conv => lhs; rw [h]

lemma mix_arity {x : Fin n → ℚ} (h : n = p ∨ n = q) : Mixable p q x := by
  apply Relation.ReflTransGen.single
  refine ⟨univ, by simpa using h, fun i => ?_⟩
  simp [mean]

theorem at_two_p_add_one (hn : n = 2*p+1) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (hpq : p < q) (x : Fin n → ℚ) (hx : Admissible p q x) :
    Mixable p q x := by
  by_cases hq' : n = q
  · exact mix_arity (Or.inr hq')
  have hn0 : 0 < n := by omega
  by_cases hconst : ∀ i j, x i = x j
  · exact mix_constant hn0 hconst
  obtain ⟨v,hv⟩ := shape_exists x hconst
  have hd : ¬p ∣ n := by
    intro hh
    exact p_unit hn (Nat.mem_primeFactors.mpr ⟨hp,hh,hn0.ne'⟩)
      (ZMod.natCast_self p)
  have hdq : ¬q ∣ n := fun d => hq' (Nat.eq_of_dvd_of_lt_two_mul hn0.ne' d (by omega))
  have h3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  apply mix_shape hp.pos hq.pos hv
  exact integral_two_blocks hn op h3 (shape_sum hn0 hv)
    (diverse_of_adm hd hdq hv (hx.resolve_left hconst))

namespace Outside

variable {k : ℕ} {F : Finset ℕ}

/- We label the k positions outside an averaged p-set. A profile gives
   their residues up to one nonzero common factor in each field. -/
lemma in_rest {e : Fin k ↪ Fin n} {a : Fin n} :
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    a ∈ Rest e ↔ ∀ i, e i ≠ a := by
  intro Rest
  simp [Rest]

lemma not_rest (e : Fin k ↪ Fin n) (i : Fin k) :
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    e i ∉ Rest e := by
  intro Rest
  exact fun h => in_rest.mp h i rfl

lemma card_rest (hn : n = p+k) (e : Fin k ↪ Fin n) :
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    (Rest e).card = p := by
  intro Rest
  have RestEq (e : Fin k ↪ Fin n) : Rest e =
      (univ.image e)ᶜ := rfl
  rw [RestEq, card_compl, card_image_of_injective _ e.injective, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

lemma rest_sum (hn : n = p+k) {v : Fin n → ℤ} {e : Fin k ↪ Fin n}
    (hz : ∑ i, v i = 0) {b : ℤ} :
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    ∀ (_hb : ∀ i ∈ Rest e, v i = b),
    p*b + ∑ i, v (e i) = 0 := by
  intro Rest hb
  have h := (univ.image e).sum_compl_add_sum v
  rw [hz, sum_image e.injective.injOn] at h
  change ∑ i ∈ Rest e, v i + ∑ i, v (e i) = 0 at h
  rw [sum_eq_card_nsmul hb, card_rest hn, nsmul_eq_mul] at h
  exact h

lemma relabel (hn : n = p+k) (e : Fin k ↪ Fin n)
    {s : Finset (Fin k)} (hs : s.card ≤ p) :
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    ∃ f : Fin k ↪ Fin n, (∀ i ∈ s, f i ∈ Rest e) ∧ ∀ i ∉ s, f i = e i := by
  intro Rest
  obtain ⟨t, ht, hct⟩ := exists_subset_card_eq (s := Rest e) (show s.card ≤ (Rest e).card by
    rwa [card_rest hn])
  let g := Finset.equivOfCardEq hct.symm
  let w (i : Fin k) := if hi : i ∈ s then (g ⟨i,hi⟩).val else e i
  have h1 (i : Fin k) (hi : i ∈ s) : w i ∈ Rest e := by
    unfold w
    rw [dif_pos hi]
    exact ht (g ⟨i,hi⟩).property
  have h2 (i : Fin k) (hi : i ∉ s) : w i = e i := dif_neg hi
  have hw : Function.Injective w := by
    intro i j h
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · unfold w at h
        rw [dif_pos hi, dif_pos hj] at h
        exact congrArg Subtype.val (g.injective (Subtype.ext h))
      · have hh := h1 i hi
        rw [h, h2 j hj] at hh
        exact False.elim (not_rest e j hh)
    · by_cases hj : j ∈ s
      · have hh := h1 j hj
        rw [← h, h2 i hi] at hh
        exact False.elim (not_rest e i hh)
      · rw [h2 i hi, h2 j hj] at h
        exact e.injective h
  exact ⟨⟨w,hw⟩,h1,h2⟩

lemma Obstruction.perm :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    ∀ {z : Profile k F} (_h : Stuck n p q z) (σ : Equiv.Perm (Fin k)),
    Stuck n p q (z ∘ σ) := by
  intro Can ICan Row Profile Rest Stuck z h σ
  obtain ⟨v,e,b,hz,hw,hb,hc⟩ := h
  let f := σ.toEmbedding.trans e
  refine ⟨v,f,b,hz,hw,?_,?_⟩
  · intro i hi
    apply hb
    apply in_rest.mpr
    replace hi := in_rest.mp hi
    intro j
    simpa [f] using hi (σ.symm j)
  · intro r
    obtain ⟨c,hc,he⟩ := hc r
    exact ⟨c,hc,fun i => he (σ i)⟩

variable [∀ r : ↥F, Fact r.val.Prime]

lemma read_base (hn : n = p+k) :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ (_hp : Regular p F) {v : Fin n → ℤ} {e : Fin k ↪ Fin n} {b : ℤ} (_hz : ∑ i, v i = 0) (_hb : ∀ i ∈ Rest e, v i = b) {z : Profile k F} {r : ↥F} {c : ZMod r.val} (_hc : ∀ i, (v (e i) : ZMod r.val) = c * z i r),
    (b : ZMod r.val) = c * base p z r := by
  intro Row Profile base Rest Regular hp v e b hz hb z r c hc
  have h := congrArg (Int.cast : ℤ → ZMod r.val) (rest_sum hn hz hb)
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_zero] at h
  simp_rw [hc] at h
  rw [← Finset.mul_sum] at h
  unfold base
  field_simp [hp r]
  linear_combination h

lemma Obstruction.reset :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
      fun i => if i ∈ s then base p z else z i
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ {z : Profile k F} (_h : Stuck n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) {s : Finset (Fin k)} (_hs : s.card ≤ p),
    Stuck n p q (reset p s z) := by
  intro Can ICan Row Profile base reset Rest Stuck Regular z h hn hp hr s hs
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  have resetEq (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : reset p s z =
      fun i => if i ∈ s then base p z else z i := rfl
  obtain ⟨v,e,b,hz,hw,hb,hc⟩ := h
  obtain ⟨f,hf,hf'⟩ := relabel hn e hs
  have hA := card_rest hn f
  refine ⟨act (Rest f) v,f,∑ i ∈ Rest f, v i,act_sum _ hz,fun he => hw (act_can hp hA he),
    fun _ hi => if_pos hi,?_⟩
  intro r
  obtain ⟨c,hc,ho⟩ := hc r
  refine ⟨p*c,mul_ne_zero (hr r) hc,?_⟩
  intro i
  rw [actEq,if_neg (not_rest f i),hA,Int.cast_mul,Int.cast_natCast,resetEq,mul_assoc]
  dsimp only
  split
  · next hi => rw [hb _ (hf i hi), read_base hn hr hz hb ho]
  · next hi => rw [hf' i hi,ho]

lemma Obstruction.hit :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (base p z)
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ {z : Profile k F} (_h : Stuck n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) (i : Fin k),
    Stuck n p q (Hit p i z) := by
  intro Can ICan Row Profile base Hit Rest Stuck Regular z h hn hp hr i
  let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
    fun i => if i ∈ s then base p z else z i
  have hrst : Stuck n p q (reset p {i} z) :=
    Obstruction.reset h hn hp hr (s := {i}) (by rw [card_singleton]; omega)
  convert hrst using 1
  ext j
  by_cases he : j = i
  · simp [he,Hit,reset]
  · simp [Hit,reset,he]

lemma update_sum :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    ∀ (z : Profile k F) (i : Fin k) (a : Row F) (r : ↥F),
    ∑ j, Function.update z i a j r = (∑ j, z j r) + (a r-z i r) := by
  intro Row Profile z i a r
  calc
    _ = ∑ j, (z j r + if j = i then a r - z i r else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j = i
        · simp [h]
        · simp [h]
    _ = _ := by rw [sum_add_distrib]; simp

lemma back_hit :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (base p z)
    let Back {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r)
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ (_hr : Regular p F) (z : Profile k F) (i : Fin k),
    Back p i (Hit p i z) = z := by
  intro Row Profile base Hit Back Regular hr z i
  have baseEq (p : ℕ) (z : Profile k F) : base p z =
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹ := rfl
  funext j r
  by_cases h : j = i
  · subst j
    unfold Back Hit
    rw [Function.update_self, Function.update_self, update_sum, baseEq]
    field_simp [hr r]
    ring
  · simp [Back, Hit, h]

lemma hit_back_base :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Back {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r)
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ (_hr : Regular p F) (z : Profile k F) (i : Fin k),
    base p (Back p i z) = z i := by
  intro Row Profile base Back Regular hr z i
  funext r
  unfold Back base
  rw [update_sum]
  field_simp [hr r]
  ring

lemma Obstruction.back :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Back {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r)
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ {z : Profile k F} (_h : Stuck n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) (i : Fin k),
    Stuck n p q (Back p i z) := by
  intro Can ICan Row Profile Back Rest Stuck Regular z h hn hp hr i
  let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
    fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
  let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (base p z)
  have hback (u : Profile k F) : Back p i (Hit p i u) = u := back_hit hr u i
  let E := {w : Profile k F // Stuck n p q w}
  let f : E → E := fun w => ⟨Hit p i w.val, Obstruction.hit w.property hn hp hr i⟩
  have hi : Function.Injective f := by
    intro v w hf
    have he : Hit p i v.val = Hit p i w.val := congrArg Subtype.val hf
    apply Subtype.ext
    simpa only [hback] using congrArg (Back p i) he
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hi ⟨z,h⟩
  have he : Hit p i v.val = z := congrArg Subtype.val hv
  rw [← he,hback]
  exact v.property

lemma Obstruction.reflect :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rflct {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (fun r => (1-(p:ZMod r.val)) * z j r - ∑ l, z l r)
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ {z : Profile k F} (_h : Stuck n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) {i j : Fin k} (_hij : i ≠ j),
    Stuck n p q (Rflct p i j z) := by
  intro Can ICan Row Profile Rflct Rest Stuck Regular z h hn hp hr i j hij
  let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
    fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
  let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (base p z)
  let Back {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r)
  have HitEq (p : ℕ) (i : Fin k) (z : Profile k F) : Hit p i z =
      Function.update z i (base p z) := rfl
  have BackEq (p : ℕ) (i : Fin k) (z : Profile k F) : Back p i z =
      Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r) := rfl
  have RflctEq (p : ℕ) (i j : Fin k) (z : Profile k F) : Rflct p i j z =
      Function.update z i (fun r => (1-(p:ZMod r.val)) * z j r - ∑ l, z l r) := rfl
  let σ := Equiv.swap i j
  have hh : Stuck n p q (Hit p j (Back p i (z ∘ σ))) :=
    Obstruction.hit (Obstruction.back (Obstruction.perm h σ) hn hp hr i) hn hp hr j
  convert hh using 1
  funext l r
  have hbu : base p (Back p i (z ∘ σ)) = (z ∘ σ) i := hit_back_base hr _ _
  rw [HitEq,hbu]
  by_cases hl : l = i
  · subst l
    rw [Function.update_of_ne hij, RflctEq, Function.update_self, BackEq, Function.update_self]
    have hsum : ∑ s, (z ∘ σ) s r = ∑ s, z s r := Equiv.sum_comp σ (fun s => z s r)
    rw [hsum, Function.comp_apply, show σ i = j by simp [σ]]
    ring
  by_cases hl' : l = j
  · subst l
    simp [Rflct, Ne.symm hij, σ]
  · simp [Back,Rflct,hl,hl',σ,Equiv.swap_apply_of_ne_of_ne hl hl']

lemma Obstruction.shear :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Shear {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j l : Fin k) (m : ℕ) (z : Profile k F) : Profile k F :=
      Function.update z i (fun r => z i r + (m:ZMod r.val) * ((p:ZMod r.val)-1) * (z j r - z l r))
    ∀ {z : Profile k F} (_h : Stuck n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) {i j l : Fin k} (_hij : i ≠ j) (_hil : i ≠ l) (m : ℕ),
    Stuck n p q (Shear p i j l m z) := by
  intro Can ICan Row Profile Rest Stuck Regular Shear z h hn hp hr i j l hij hil m
  let Rflct {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (fun r => (1-(p:ZMod r.val)) * z j r - ∑ l, z l r)
  induction m with
  | zero =>
    convert h using 1
    funext a r
    by_cases he : a = i <;> simp [Shear,he]
  | succ m ih =>
    have he : Stuck n p q (Rflct p i l (Rflct p i j (Shear p i j l m z))) :=
      Obstruction.reflect (Obstruction.reflect ih hn hp hr hij) hn hp hr hil
    convert he using 1
    funext a r
    by_cases ha : a = i
    · subst a
      unfold Rflct Shear
      rw [Function.update_self,Function.update_self,update_sum,Function.update_of_ne hil.symm,
        Function.update_of_ne hil.symm,Function.update_of_ne hij.symm,update_sum,Function.update_self]
      push_cast
      ring
    · simp [Rflct,Shear,ha]

lemma except_digit (r : ↥F) :
    ∃ m : ℕ, (m : ZMod r.val) ≠ 0 ∧ ∀ s : ↥F, s ≠ r → (m : ZMod s.val) = 0 := by
  refine ⟨∏ i ∈ F.erase r.val, i,?_,?_⟩
  · rw [Nat.cast_prod,prod_ne_zero_iff]
    intro i hi
    obtain ⟨he,hi⟩ := mem_erase.mp hi
    have hri : i.Prime := (inferInstance : Fact ((⟨i,hi⟩ : ↥F).val.Prime)).out
    have hr : r.val.Prime := Fact.out
    rw [Ne,ZMod.natCast_eq_zero_iff,hri.dvd_iff_eq hr.ne_one]
    exact he
  · intro s hs
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_prod_of_mem id (mem_erase.mpr
      ⟨fun he => hs (Subtype.ext he), s.property⟩ : s.val ∈ F.erase r.val)

lemma Play.set_good :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    ∀ {z : Profile k F} (_h : Plays n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) {i j : Fin k} (_hij : i ≠ j),
    ∃ w : Profile k F, Stuck n p q w ∧
        (∀ r : ↥F, (p:ZMod r.val) ≠ 1 → w i r ≠ w j r) ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ l, w l r = z l r := by
  intro Can ICan Row Profile Rest Stuck Regular Spread Plays z h hn hp hr i j hij
  let Shear {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j l : Fin k) (m : ℕ) (z : Profile k F) : Profile k F :=
    Function.update z i (fun r => z i r + (m:ZMod r.val) * ((p:ZMod r.val)-1) * (z j r - z l r))
  classical
  suffices h0 : ∀ u : Finset ↥F, ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
      (∀ r ∈ u, (p:ZMod r.val) ≠ 1 → w i r ≠ w j r) ∧
      ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ l, w l r = z l r by
    obtain ⟨w,hw,_,h1,h2⟩ := h0 univ
    exact ⟨w,hw,fun r => h1 r (mem_univ r),h2⟩
  intro u
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨w,hw,hs,he⟩ := h
    exact ⟨w,hw,hs,by simp,he⟩
  | @insert r u hru ih =>
    obtain ⟨w,hw,hs,hij',he⟩ := ih
    by_cases hcrit : (p:ZMod r.val) ≠ 1 ∧ w i r = w j r
    · obtain ⟨hr1,heq⟩ := hcrit
      obtain ⟨l,hl⟩ : ∃ l, w l r ≠ w j r := by
        by_contra! hall
        obtain ⟨a,b,ha⟩ := hs r hr1
        exact ha ((hall a).trans (hall b).symm)
      have hil : i ≠ l := fun h => hl (h ▸ heq)
      obtain ⟨m,hm,h0⟩ := except_digit r
      let v := Shear p i j l m w
      have hnew : v i r ≠ v j r := by
        have hne := mul_ne_zero (mul_ne_zero hm (sub_ne_zero.mpr hr1))
          (sub_ne_zero.mpr (Ne.symm hl))
        simp only [v, Shear, Function.update_self, Function.update_of_ne hij.symm, heq]
        exact fun hh => hne (add_left_cancel (hh.trans (add_zero _).symm))
      have hoff (s : ↥F) (h : s ≠ r) (a : Fin k) : v a s = w a s := by
        by_cases ha : a = i
        · simp [v,Shear,ha,h0 s h]
        · simp [v,Shear,ha]
      refine ⟨v,Obstruction.shear hw hn hp hr hij hil m,?_,?_,?_⟩
      · intro s hps
        by_cases hsr : s = r
        · subst s
          exact ⟨i,j,hnew⟩
        obtain ⟨a,b,hab⟩ := hs s hps
        exact ⟨a,b,by rw [hoff s hsr,hoff s hsr]; exact hab⟩
      · intro s hsu hps
        rcases mem_insert.mp hsu with hh | hh
        · subst s
          exact hnew
        have hsr : s ≠ r := fun e => hru (e ▸ hh)
        rw [hoff s hsr,hoff s hsr]
        exact hij' s hh hps
      · intro s hps a
        have hsr : s ≠ r := by rintro rfl; exact hr1 hps
        exact (hoff s hsr a).trans (he s hps a)
    · refine ⟨w,hw,hs,?_,he⟩
      intro s hsu hps
      rcases mem_insert.mp hsu with hh | hh
      · subst s
        exact fun e => hcrit ⟨hps,e⟩
      · exact hij' s hh hps

lemma Play.replace :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
      fun i => if i ∈ s then base p z else z i
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    ∀ {z : Profile k F} (_h : Plays n p q z) (_hn : n = p+k) (_hp : 0 < p) (_hr : Regular p F) (_hk : 4 ≤ k) {s : Finset (Fin k)} (_hs : s.card ≤ 2) (_hs' : s.card ≤ p),
    Plays n p q (reset p s z) := by
  intro Can ICan Row Profile base reset Rest Stuck Regular Spread Plays z h hn hp hr hk s hs hs'
  have hc : 1 < (sᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hc
  obtain ⟨w,hw,h1,h2⟩ := Play.set_good h hn hp hr hij
  refine ⟨reset p s w,Obstruction.reset hw hn hp hr hs',?_,?_⟩
  · intro r hpr
    refine ⟨i,j,?_⟩
    simpa only [reset,if_neg (mem_compl.mp hi),if_neg (mem_compl.mp hj)] using h1 r hpr
  · intro r hpr l
    unfold reset
    split
    · simp only [base,h2 r hpr]
    · exact h2 r hpr l

lemma Play.agree :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    ∀ {z w : Profile k F} (_h : Plays n p q z) (_he : ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, z i r = w i r),
    Plays n p q w := by
  intro Can ICan Row Profile Rest Stuck Spread Plays z w h he
  obtain ⟨u,hs,hu,hw⟩ := h
  exact ⟨u,hs,hu,fun r hr i => (hw r hr i).trans (he r hr i)⟩

lemma Play.hit :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (base p z)
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    ∀ {z : Profile k F} (_h : Plays n p q z) (_hn : n = p+k) (_hp : 2 ≤ p) (_hr : Regular p F) (_hk : 4 ≤ k) (i : Fin k),
    Plays n p q (Hit p i z) := by
  intro Can ICan Row Profile base Hit Rest Stuck Regular Spread Plays z h hn hp hr hk i
  let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
    fun i => if i ∈ s then base p z else z i
  have hup : Plays n p q (reset p {i} z) :=
    Play.replace h hn (by omega) hr hk (s := {i}) (by simp) (by simp; omega)
  apply Play.agree hup
  intro r _ j
  by_cases he : j = i <;> simp [Hit,reset,he]

lemma base_hit :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (base p z)
    ∀ (z : Profile k F) (i : Fin k) (r : ↥F) (_hpr : (p:ZMod r.val) = 1),
    base p (Hit p i z) r = z i r := by
  intro Row Profile base Hit z i r hpr
  have baseEq (p : ℕ) (z : Profile k F) : base p z =
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹ := rfl
  unfold base Hit
  rw [update_sum,baseEq]
  dsimp only
  rw [hpr,inv_one]
  ring

lemma transfer_base :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Transfer {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j : Fin k) (z : Profile k F) : Profile k F :=
      Function.update (Function.update z i (base p z)) j
        (fun r => z i r + z j r - base p z r)
    ∀ (z : Profile k F) {i j : Fin k} (_hij : i ≠ j),
    base p (Transfer p i j z) = base p z := by
  intro Row Profile base Transfer z i j hij
  funext r
  simp only [Transfer,base,update_sum, Function.update_of_ne hij.symm]
  ring

lemma Play.transfer :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    let Transfer {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j : Fin k) (z : Profile k F) : Profile k F :=
      Function.update (Function.update z i (base p z)) j
        (fun r => z i r + z j r - base p z r)
    ∀ {z : Profile k F} (_h : Plays n p q z) (_hn : n = p+k) (_hp : 2 ≤ p) (_hr : Regular p F) (_hk : 4 ≤ k) {i j : Fin k} (_hij : i ≠ j),
    Plays n p q (Transfer p i j z) := by
  intro Can ICan Row Profile base Rest Stuck Regular Spread Plays Transfer z h hn hp hr hk i j hij
  let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
    fun i => if i ∈ s then base p z else z i
  let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (base p z)
  have baseEq (p : ℕ) (z : Profile k F) : base p z =
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹ := rfl
  have HitEq (p : ℕ) (i : Fin k) (z : Profile k F) : Hit p i z =
      Function.update z i (base p z) := rfl
  have TransferEq (p : ℕ) (i j : Fin k) (z : Profile k F) : Transfer p i j z =
      Function.update (Function.update z i (base p z)) j
      (fun r => z i r + z j r - base p z r) := rfl
  have hc : ({i,j} : Finset (Fin k)).card ≤ 2 := by simp [hij]
  have hh := Play.replace h hn (by omega) hr hk hc (hc.trans hp)
  have hpj : Plays n p q (Hit p j (reset p {i,j} z)) := Play.hit hh hn hp hr hk j
  apply Play.agree hpj
  intro r hpr l
  have hreset : reset p {i,j} z =
      Function.update (Function.update z i (base p z)) j (base p z) := by
    funext a
    by_cases h1 : a = j
    · simp [reset,h1]
    by_cases h2 : a = i <;> simp [reset,h1,h2,hij]
  rw [hreset]
  by_cases hl : l = j
  · subst l
    rw [HitEq,TransferEq,Function.update_self,Function.update_self,baseEq]
    dsimp only
    rw [update_sum,update_sum,Function.update_of_ne hij.symm,baseEq]
    dsimp only
    rw [hpr,inv_one]
    ring
  · simp [Hit,Transfer,hl]

lemma change_pair :
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
      Function.update z i (base p z)
    let Transfer {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j : Fin k) (z : Profile k F) : Profile k F :=
      Function.update (Function.update z i (base p z)) j
        (fun r => z i r + z j r - base p z r)
    let MovePair {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j t w : Fin k) (z : Profile k F) : Profile k F :=
      Transfer p i w (Hit p j (Transfer p i t (Hit p j z)))
    ∀ {z : Profile k F} {i j t w : Fin k} (_hij : i ≠ j) (_hit : i ≠ t) (_hiw : i ≠ w) (_hjt : j ≠ t) (_hjw : j ≠ w) (_htw : t ≠ w) (r : ↥F) (_hpr : (p:ZMod r.val) = 1) (_hz : z i r = base p z r),
    base p (MovePair p i j t w z) r = base p z r ∧
      MovePair p i j t w z t r = z t r + (z i r - z j r) ∧
      MovePair p i j t w z w r = z w r - (z i r - z j r) ∧
      ∀ a, a ≠ t → a ≠ w → MovePair p i j t w z a r = z a r := by
  intro Row Profile base Hit Transfer MovePair z i j t w hij hit hiw hjt hjw htw r hpr hz
  have HitEq (p : ℕ) (i : Fin k) (z : Profile k F) : Hit p i z =
      Function.update z i (base p z) := rfl
  have TransferEq (p : ℕ) (i j : Fin k) (z : Profile k F) : Transfer p i j z =
      Function.update (Function.update z i (base p z)) j
      (fun r => z i r + z j r - base p z r) := rfl
  have htr (v : Profile k F) {a : Fin k} (hne : i ≠ a) :
      base p (Transfer p i a v) = base p v := transfer_base v hne
  have hb : base p (Hit p j (Transfer p i t (Hit p j z))) r = base p z r := by
    have hhit (v : Profile k F) : base p (Hit p j v) r = v j r := base_hit v j r hpr
    rw [hhit]
    simp [Transfer,hjt,hij.symm,Hit]
  have hf : base p (Hit p j z) r = z j r := base_hit _ _ _ hpr
  unfold MovePair
  rw [htr _ hiw]
  refine ⟨hb,?_,?_,?_⟩
  · rw [TransferEq,Function.update_of_ne htw,Function.update_of_ne hit.symm,
      HitEq,Function.update_of_ne hjt.symm,TransferEq,Function.update_self,hf]
    simp only [Hit,Function.update_of_ne hij,Function.update_of_ne hjt.symm]
    ring
  · rw [TransferEq,Function.update_self,hb,HitEq,Function.update_of_ne hij,
      Function.update_of_ne hjw.symm, TransferEq, Function.update_of_ne hit,
      Function.update_self,Function.update_of_ne htw.symm,Function.update_of_ne hiw.symm,hf]
    rw [HitEq, Function.update_of_ne hjw.symm,hz]
    ring
  · intro a hat haw
    rw [TransferEq,Function.update_of_ne haw]
    by_cases hai : a = i
    · subst a
      rw [Function.update_self,hb, hz]
    rw [Function.update_of_ne hai,HitEq]
    by_cases haj : a = j
    · subst a
      rw [Function.update_self,htr _ hit,hf]
    rw [Function.update_of_ne haj,TransferEq,Function.update_of_ne hat,
      Function.update_of_ne hai,HitEq,Function.update_of_ne haj]

lemma Play.walk :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    let Twin {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) (i : Fin k) :=
      ∀ r : ↥F, (p:ZMod r.val) = 1 → z i r = base p z r
    ∀ {z : Profile k F} (_h : Plays n p q z) (_hn : n = p+k) (_hp : 2 ≤ p) (_hr : Regular p F) (_hk : 4 ≤ k) {i j t w : Fin k} (_hij : i ≠ j) (_hit : i ≠ t) (_hiw : i ≠ w) (_hjt : j ≠ t) (_hjw : j ≠ w) (_htw : t ≠ w) (_hz : Twin p z i) (m : ℕ),
    ∃ u : Profile k F, Plays n p q u ∧ Twin p u i ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 →
        u t r = z t r + m*(z i r-z j r) ∧
        u w r = z w r - m*(z i r-z j r) ∧
        ∀ a, a ≠ t → a ≠ w → u a r = z a r := by
  intro Can ICan Row Profile base Rest Stuck Regular Spread Plays Twin z h hn hp hr hk i j t w hij hit hiw hjt hjw htw hz m
  let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (base p z)
  let Transfer {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j : Fin k) (z : Profile k F) : Profile k F :=
    Function.update (Function.update z i (base p z)) j
      (fun r => z i r + z j r - base p z r)
  let MovePair {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j t w : Fin k) (z : Profile k F) : Profile k F :=
    Transfer p i w (Hit p j (Transfer p i t (Hit p j z)))
  induction m with
  | zero => exact ⟨z,h,hz,by simp⟩
  | succ m ih =>
    obtain ⟨u,hu,ht,he⟩ := ih
    have hl := Play.transfer (Play.hit (Play.transfer (Play.hit hu hn hp hr hk j)
      hn hp hr hk hit) hn hp hr hk j) hn hp hr hk hiw
    refine ⟨MovePair p i j t w u,hl,?_,?_⟩
    · intro r hpr
      obtain ⟨hb,_,_,ho⟩ := change_pair hij hit hiw hjt hjw htw r hpr (ht r hpr)
      exact (ho i hit hiw).trans ((ht r hpr).trans hb.symm)
    · intro r hpr
      obtain ⟨_,h1,h2,h3⟩ := change_pair hij hit hiw hjt hjw htw r hpr (ht r hpr)
      obtain ⟨h4,h5,h6⟩ := he r hpr
      refine ⟨?_,?_,fun a ha hb => (h3 a ha hb).trans (h6 a ha hb)⟩
      · refine h1.trans ?_
        rw [h4,h6 i hit hiw,h6 j hjt hjw,Nat.cast_succ]
        ring
      · refine h2.trans ?_
        rw [h5,h6 i hit hiw,h6 j hjt hjw,Nat.cast_succ]
        ring

lemma Play.set_all :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
      ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
    let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
        ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
    let Twin {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) (i : Fin k) :=
      ∀ r : ↥F, (p:ZMod r.val) = 1 → z i r = base p z r
    let OpenRow {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) (i : Fin k) :=
      ∀ r : ↥F, (p:ZMod r.val) = 1 → ∃ j, z i r ≠ z j r
    ∀ {z : Profile k F} (_h : Plays n p q z) (_hn : n = p+k) (_hp : 2 ≤ p) (_hr : Regular p F) (_hk : 4 ≤ k) {i t : Fin k} (_hit : i ≠ t) (_hz : Twin p z i) (_ho : OpenRow p z i),
    ∃ u : Profile k F, Stuck n p q u ∧ ∀ r : ↥F, u i r ≠ u t r := by
  intro Can ICan Row Profile base Rest Stuck Regular Spread Plays Twin OpenRow z h hn hp hr hk i t hit hz ho
  classical
  suffices h0 : ∀ s : Finset ↥F, ∃ u : Profile k F, Plays n p q u ∧ Twin p u i ∧
      OpenRow p u i ∧ ∀ r ∈ s, (p:ZMod r.val) = 1 → u i r ≠ u t r by
    obtain ⟨u,hu,_,_,he⟩ := h0 univ
    obtain ⟨w,hw,ha,hb⟩ := Play.set_good hu hn (by omega) hr hit
    refine ⟨w,hw,?_⟩
    intro r
    by_cases hpr : (p:ZMod r.val) = 1
    · rw [hb r hpr,hb r hpr]
      exact he r (mem_univ r) hpr
    · exact ha r hpr
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨z,h,hz,ho,by simp⟩
  | @insert r s hrs ih =>
    obtain ⟨u,hu,ht,hv,he⟩ := ih
    by_cases hh : (p:ZMod r.val) = 1 ∧ u i r = u t r
    · obtain ⟨hpr,hu0⟩ := hh
      obtain ⟨j,hj⟩ := hv r hpr
      have hij : i ≠ j := fun e => hj (by rw [e])
      have hjt : j ≠ t := fun e => hj (by rw [e]; exact hu0)
      have hc : ({i,j,t} : Finset (Fin k)).card < (univ : Finset (Fin k)).card := by
        simp [hij,hit,hjt]
        omega
      obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card hc
      simp only [mem_insert,mem_singleton,not_or] at hw
      have hiw := Ne.symm hw.1
      have hjw := Ne.symm hw.2.1
      have htw := Ne.symm hw.2.2
      obtain ⟨m,hm,hms⟩ := except_digit r
      obtain ⟨v,hv',ht',hc⟩ := Play.walk hu hn hp hr hk hij hit hiw hjt hjw htw ht m
      obtain ⟨h1,_,h3⟩ := hc r hpr
      have hnew : v i r ≠ v t r := by
        rw [h3 i hit hiw,h1,← hu0]
        exact fun eq => mul_ne_zero hm (sub_ne_zero.mpr hj)
          (add_left_cancel ((add_zero _).trans eq)).symm
      have hsame (l : ↥F) (hl : l ≠ r) (hlp : (p:ZMod l.val) = 1) (a : Fin k) :
          v a l = u a l := by
        obtain ⟨ht0,hw0,ha⟩ := hc l hlp
        by_cases e : a = t
        · rw [e,ht0,hms l hl,zero_mul,add_zero]
        by_cases e' : a = w
        · rw [e',hw0,hms l hl,zero_mul,sub_zero]
        exact ha a e e'
      refine ⟨v,hv',ht',?_,?_⟩
      · intro l hlp
        by_cases e : l = r
        · subst l
          exact ⟨t,hnew⟩
        obtain ⟨a,ha⟩ := hv l hlp
        exact ⟨a,by rw [hsame l e hlp,hsame l e hlp]; exact ha⟩
      · intro l hl hlp
        rcases mem_insert.mp hl with e | e
        · subst l
          exact hnew
        have hne : l ≠ r := fun e' => hrs (e' ▸ e)
        rw [hsame l hne hlp,hsame l hne hlp]
        exact he l e hlp
    · refine ⟨u,hu,ht,hv,?_⟩
      intro l hl hlp
      rcases mem_insert.mp hl with e | e
      · subst l
        exact fun h' => hh ⟨hlp,h'⟩
      · exact he l e hlp

lemma small_exceptional (hn : n = p+k) (_hp : 2 ≤ p) (hk : 4 ≤ k)
    (hf : F ⊆ n.primeFactors) :
    (univ.filter (fun r : ↥F => (p : ZMod r.val) = 1)).card + 2 ≤ k := by
  let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
  let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
  let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
    fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
  let T := univ.filter (fun r : ↥F => (p : ZMod r.val) = 1)
  have hT : T.card ≤ (k+1).primeFactors.card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro r h
    have h1 := (mem_filter.mp h).2
    have h2 := hf r.property
    have hd : r.val ∣ k+1 := by
      have he := (ZMod.natCast_eq_zero_iff n r.val).mpr (Nat.dvd_of_mem_primeFactors h2)
      rw [hn,Nat.cast_add,h1,add_comm] at he
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
      exact he
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h2, hd, by omega⟩
  have hw : 2^(k+1).primeFactors.card ≤ k+1 := by
    apply le_trans (pow_card_le_prod (k+1).primeFactors id 2
      fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)
    exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  have hbound (t : ℕ) (ht : 3 ≤ t) : t+2 < 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht _ => rw [pow_succ]; omega
  change T.card + 2 ≤ k
  by_contra! hbig
  have := hbound (k+1).primeFactors.card (by omega)
  omega

lemma ready_pair :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ {z : Profile k F} (_h : Stuck n p q z) (_hn : n = p+k) (_hp : 2 ≤ p) (_hk : 4 ≤ k) (_hr : Regular p F) (_hf : F ⊆ n.primeFactors) (_hclear : ∀ r : ↥F, ∃ i j, z i r ≠ z j r),
    ∃ (w : Profile k F) (i t : Fin k), Stuck n p q w ∧ i ≠ t ∧
        ∀ r : ↥F, w i r ≠ w t r := by
  intro Can ICan Row Profile Rest Stuck Regular z h hn hp hk hr hf hclear
  let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
    fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
  let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
    fun i => if i ∈ s then base p z else z i
  let Hit {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (base p z)
  let Spread {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Prop :=
    ∀ r : ↥F, (p:ZMod r.val) ≠ 1 → ∃ i j, z i r ≠ z j r
  let Plays {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
    ∃ w : Profile k F, Stuck n p q w ∧ Spread p w ∧
      ∀ r : ↥F, (p:ZMod r.val) = 1 → ∀ i, w i r = z i r
  let Twin {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) (i : Fin k) :=
    ∀ r : ↥F, (p:ZMod r.val) = 1 → z i r = base p z r
  let OpenRow {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) (i : Fin k) :=
    ∀ r : ↥F, (p:ZMod r.val) = 1 → ∃ j, z i r ≠ z j r
  have HitEq (p : ℕ) (i : Fin k) (z : Profile k F) : Hit p i z =
      Function.update z i (base p z) := rfl
  have hy : ∀ r : ↥F, ∃ j, base p z r ≠ z j r := by
    intro r
    by_contra! he
    obtain ⟨i,j,hij⟩ := hclear r
    exact hij ((he i).symm.trans (he j))
  choose f hy using hy
  let T := univ.filter (fun r : ↥F => (p : ZMod r.val) = 1)
  have hl : 1 < ((T.image f)ᶜ).card := by
    have h1 : T.card + 2 ≤ k := small_exceptional hn hp hk hf
    have h2 : (T.image f).card ≤ T.card := card_image_le
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨i,hi,t,ht,hit⟩ := one_lt_card.mp hl
  have hlift : Plays n p q z := ⟨z,h,fun r _ => hclear r,fun _ _ _ => rfl⟩
  have hc : ({i,t} : Finset (Fin k)).card ≤ 2 := by simp [hit]
  let u := reset p {i,t} z
  have hu : Plays n p q u := Play.replace hlift hn (by omega) hr hk hc (hc.trans hp)
  have hw := Play.hit hu hn hp hr hk t
  have htwin : Twin p (Hit p t u) i := by
    intro r hpr
    have hh : base p (Hit p t u) r = u t r := base_hit u t r hpr
    rw [hh,HitEq,Function.update_of_ne hit]
    simp [u,reset]
  have hopen : OpenRow p (Hit p t u) i := by
    intro r hpr
    have he : f r ∈ T.image f := mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hpr⟩)
    have hfi : f r ≠ i := fun h => mem_compl.mp hi (h ▸ he)
    have hft : f r ≠ t := fun h => mem_compl.mp ht (h ▸ he)
    refine ⟨f r,?_⟩
    simpa [Hit,hit,u,reset,hfi,hft] using hy r
  obtain ⟨w,h1,h2⟩ := Play.set_all hw hn hp hr hk hit htwin hopen
  exact ⟨w,i,t,h1,hit,h2⟩

lemma small_separating {v : Fin n → ℤ} :
    let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
      ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
    ∀ (_h : Separates F v univ),
    ∃ s : Finset (Fin n), Separates F v s ∧ s.card ≤ max 2 F.card := by
  intro Separates h
  classical
  let C := univ.filter (Separates F v)
  obtain ⟨s,hs,hm⟩ := C.exists_min_image card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hv := (mem_filter.mp hs).2
  refine ⟨s,hv,?_⟩
  by_cases hsmall : s.card ≤ 2
  · exact le_max_of_le_left hsmall
  have critical : ∀ i : ↥s, ∃ r : ↥F, ∀ a ∈ s.erase i.val, ∀ b ∈ s.erase i.val,
      (v a : ZMod r.val) = v b := by
    intro i
    have hi : ¬Separates F v (s.erase i.val) := by
      intro hi
      exact (not_le_of_gt (card_erase_lt_of_mem i.property))
        (hm _ (mem_filter.mpr ⟨mem_univ _,hi⟩))
    unfold Separates at hi
    push Not at hi
    exact hi
  choose f hf using critical
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hn : i.val ≠ j.val := fun e => hne (Subtype.ext e)
    have hc : 0 < ((s.erase i.val).erase j.val).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hn,j.property⟩),
        card_erase_of_mem i.property]
      omega
    obtain ⟨b,hb⟩ := card_pos.mp hc
    obtain ⟨hbj,hbi⟩ := mem_erase.mp hb
    have he (a : Fin n) (ha : a ∈ s) : (v a : ZMod (f i).val) = v b := by
      by_cases h : a = i.val
      · rw [hij]
        exact hf j a (mem_erase.mpr ⟨h ▸ hn,ha⟩) b
          (mem_erase.mpr ⟨hbj,mem_of_mem_erase hbi⟩)
      · exact hf i a (mem_erase.mpr ⟨h,ha⟩) b hbi
    obtain ⟨a,ha,c,hc,hac⟩ := hv (f i)
    exact hac ((he a ha).trans (he c hc).symm)
  apply le_max_of_le_right
  simpa using Fintype.card_le_of_injective f hinj

lemma start {v : Fin n → ℤ} (hn : n = p+k) (hp : 0 < p) (hk : 2 ≤ k)
    (hf : F.card ≤ k) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
      ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
    ∀ (_hr : Regular p F) (_hz : ∑ i, v i = 0) (_hs : Separates F v univ) (_hw : ¬ICan p q v),
    ∃ z : Profile k F, Stuck n p q z ∧ ∀ r : ↥F, ∃ i j, z i r ≠ z j r := by
  intro Can ICan Row Profile Rest Stuck Regular Separates hr hz hs hw
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  obtain ⟨s,hs,hc⟩ := small_separating hs
  obtain ⟨A,hA,hcA⟩ := exists_subset_card_eq (s := sᶜ) (show p ≤ (sᶜ).card by
    rw [card_compl,Fintype.card_fin]
    omega)
  let f : Fin k ≃ ↥(Aᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin]; omega)
  let e : Fin k ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hA' (i : Fin k) : e i ∉ A := mem_compl.mp (f i).property
  have he (i : Fin n) (hi : i ∉ A) : ∃ j, e j = i := by
    obtain ⟨j,hj⟩ := f.surjective ⟨i,mem_compl.mpr hi⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  let z : Profile k F := fun i r => v (e i)
  refine ⟨z,⟨act A v,e,∑ a ∈ A, v a,act_sum _ hz,fun h => hw (act_can hp hcA h),?_,?_⟩,?_⟩
  · intro i hi
    apply if_pos
    by_contra h
    obtain ⟨j,hj⟩ := he i h
    exact in_rest.mp hi j hj
  · intro r
    refine ⟨p,hr r,fun i => ?_⟩
    rw [actEq,if_neg (hA' i),hcA,Int.cast_mul,Int.cast_natCast]
  · intro r
    obtain ⟨a,ha,b,hb,hab⟩ := hs r
    obtain ⟨i,rfl⟩ := he a (fun h => mem_compl.mp (hA h) ha)
    obtain ⟨j,rfl⟩ := he b (fun h => mem_compl.mp (hA h) hb)
    exact ⟨i,j,hab⟩

lemma alone {v : Fin n → ℤ} (hn : n = p+k) (hp : 2 ≤ p) (hk : 4 ≤ k)
    (hf : F.card ≤ k) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
      ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
    ∀ (_hr : Regular p F) (_hF : F ⊆ n.primeFactors) (_hz : ∑ i, v i = 0) (_hs : Separates F v univ) (_hw : ¬ICan p q v),
    ∃ (w : Fin n → ℤ) (A : Finset (Fin n)) (b : ℤ) (z : Fin n),
      (∑ i, w i = 0) ∧ ¬ICan p q w ∧ A.card = p ∧ (∀ i ∈ A, w i = b) ∧ z ∉ A ∧
      ∀ r : ↥F, (w z : ZMod r.val) ≠ b := by
  intro Can ICan Regular Separates hr hF hz hs hw
  let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
  let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
  let Back {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r)
  let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
  have BackEq (p : ℕ) (i : Fin k) (z : Profile k F) : Back p i z =
      Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r) := rfl
  obtain ⟨z,hz,hc⟩ := start hn (by omega) (by omega) hf hr hz hs hw
  obtain ⟨u,i,t,hu,hit,hut⟩ := ready_pair hz hn hp hk hr hF hc
  obtain ⟨w,e,b,hz,hw,hb,he⟩ := Obstruction.back hu hn (by omega) hr i
  refine ⟨w,Rest e,b,e t,hz,hw,card_rest hn e,hb,not_rest e t,?_⟩
  intro r h
  obtain ⟨c,hc,hm⟩ := he r
  rw [hm,read_base hn hr hz hb hm,hit_back_base hr] at h
  change c * Back p i u t r = c * u i r at h
  rw [BackEq,Function.update_of_ne hit.symm] at h
  exact hut r (mul_left_cancel₀ hc h.symm)

lemma act_can_q (hq : 0 < q) {v : Fin n → ℤ} {s : Finset (Fin n)} (hs : s.card = q) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_he : ICan p q (act s v)),
    ICan p q v := by
  intro act Can ICan he
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  have hn : (q : ℚ) ≠ 0 := by positivity
  unfold ICan at *
  apply Relation.ReflTransGen.head (b := avg s (fun i => (v i : ℚ)))
    (show Step p q _ _ from ⟨s, Or.inr hs, fun _ => rfl⟩)
  change Can p q (avg s (fun i => (v i : ℚ)))
  convert scale_can (1/(q : ℚ)) he using 1
  ext i
  change avg s (fun j => (v j : ℚ)) i = _
  rw [avgEq, actEq, hs]
  split
  · rw [Int.cast_sum]
    ring
  · rw [Int.cast_mul, Int.cast_natCast]
    field_simp

lemma from_pair {v : Fin n → ℤ} (hn : n = p+k) (hp : 2 ≤ p) (hk : 4 ≤ k)
    (hqp : p < q) (hqn : q+2 ≤ n) (hkn : k ≤ p)
    (hf : F.card ≤ k) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
      ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
    let PairCase (n p q : ℕ) (F : Finset ℕ) : Prop :=
      ∀ (v : Fin n → ℤ) (A : Finset (Fin n)) (i : Fin n) (b y : ℤ),
        (∑ j, v j = 0) → A.card = q → i ∉ A → (∀ j ∈ A, v j = b) →
        (∀ j ∉ A, j ≠ i → v j = y) → (∀ r : ↥F, (v i : ZMod r.val) ≠ y) → ICan p q v
    ∀ (_hr : Regular p F) (_hrq : Regular q F) (_hF : F ⊆ n.primeFactors) (_hz : ∑ i, v i = 0) (_hs : Separates F v univ) (_hpair : PairCase n p q F),
    ICan p q v := by
  intro Can ICan Regular Separates PairCase hr hrq hF hz hs hpair
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  by_contra hw
  obtain ⟨w,A,b,z,hz,hw,ha,hb,hzA,he⟩ := alone hn hp hk hf hr hF hz hs hw
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (s := A) (show n-q-1 ≤ A.card by omega)
  let s := (insert z B)ᶜ
  have hs : s.card = q := by
    unfold s
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (fun h => hzA (hB h))]
    omega
  have hzs : z ∉ s := fun h => mem_compl.mp h (mem_insert_self _ _)
  apply hw
  apply act_can_q (by omega) hs
  apply hpair (act s w) s z (∑ j ∈ s, w j) (q*b) (act_sum _ hz) hs hzs (fun _ h => if_pos h)
  · intro j hj hjz
    have hjB := (mem_insert.mp (notMem_compl.mp hj)).resolve_left hjz
    rw [actEq,if_neg hj,hs,hb j (hB hjB)]
  · intro r h
    rw [actEq,if_neg hzs,hs,Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast] at h
    exact he r (mul_left_cancel₀ (hrq r) h)

lemma near_threshold (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (hpq : p < q) (hM : M p q ≤ n) (hn : n ≤ 2*p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let PairCase (n p q : ℕ) (F : Finset ℕ) : Prop :=
      ∀ (v : Fin n → ℤ) (A : Finset (Fin n)) (i : Fin n) (b y : ℤ),
        (∑ j, v j = 0) → A.card = q → i ∉ A → (∀ j ∈ A, v j = b) →
        (∀ j ∉ A, j ≠ i → v j = y) → (∀ r : ↥F, (v i : ZMod r.val) ≠ y) → ICan p q v
    ∀ (_hc : PairCase n p q (n.primeFactors.erase p)) (x : Fin n → ℚ) (_hx : Admissible p q x),
    Mixable p q x := by
  intro Can ICan PairCase hc x hx
  let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
  let F := n.primeFactors.erase p
  have hf : F ⊆ n.primeFactors := erase_subset _ _
  have hp2 := hp.two_le
  have hdiff : p+2 ≤ q := by have := Nat.odd_iff.mp op; have := Nat.odd_iff.mp oq; omega
  have hqn : q+2 ≤ n := by unfold M at hM; omega
  have hq' : ¬ q ∣ n := by
    intro d
    have := Nat.eq_of_dvd_of_lt_two_mul (show n ≠ 0 by omega) d (by omega)
    omega
  have ht : F.card ≤ n-p := by
    apply le_trans (card_le_card hf)
    by_contra! h
    have hh : n ∈ insert p ((Icc (p+2) (2*p)).filter fun m => m-p < m.primeFactors.card) :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hn⟩,h⟩)
    have hh' := Finset.le_sup (f := id) hh
    simp only [id_eq] at hh'
    unfold M C at hM
    omega
  have hreg : Regular p F := by
    intro r
    have hr := (mem_erase.mp r.property).1
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_iff_eq (Nat.prime_of_mem_primeFactors (hf r.property)).ne_one]
    exact Ne.symm hr
  have hreg' : Regular q F := by
    intro r
    rw [Ne,ZMod.natCast_eq_zero_iff,hq.dvd_iff_eq (Nat.prime_of_mem_primeFactors (hf r.property)).ne_one]
    exact fun h => hq' (h.symm ▸ Nat.dvd_of_mem_primeFactors (hf r.property))
  by_cases hconst : ∀ i j, x i = x j
  · exact mix_constant (by omega) hconst
  obtain ⟨v,hv⟩ := shape_exists x hconst
  let : ∀ r : ↥F, Fact r.val.Prime := fun r => ⟨Nat.prime_of_mem_primeFactors (hf r.property)⟩
  apply mix_shape hp.pos hq.pos hv
  apply from_pair (by omega) hp2 (by omega) hpq hqn (by omega) ht hreg hreg' hf
    (shape_sum (by omega) hv) _ hc
  intro r
  by_contra! h
  have hd : r.val ∣ G v := by
    apply Finset.dvd_gcd
    intro ij _
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      h ij.1 (mem_univ _) ij.2 (mem_univ _), sub_self]
  rcases (hx.resolve_left hconst) v hv r.val (Nat.prime_of_mem_primeFactors
      (hf r.property)) hd with he | he
  · exact (mem_erase.mp r.property).1 he
  · exact hq' (he ▸ Nat.dvd_of_mem_primeFactors (hf r.property))

end Outside

/- With a pair left over, block values can be written as
   a+d, a-d and -p*a. A move holding out two copies of a+d
   and including exactly one old leftover gives the affine rule. -/
namespace DoubleRules

variable {W : ℤ → ℤ → Prop} (R :
    (∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y) ∧
    (∀ x y, W (-x) y → W x y) ∧
    (∀ u : ℕ, u+2 ≤ p → Odd u → ∀ x y, W (x+y) (u*y) → W x y) ∧
    (∀ t : ℕ, 2 ≤ t → t ≤ p → ∀ x y,
    W (-x) (((p:ℤ)+1)*x - t*y) → W (2*x-y) y) ∧
    (∀ y, W 0 y))

include R

lemma shift (hp : 3 ≤ p) (x y k : ℤ) (h : W (x+k*y) y) : W x y := by
  have f (a : ℤ) (t : ℕ) (hw : W (a+t*y) y) : W a y := by
    induction t with
    | zero => simpa using hw
    | succ t ih =>
      apply ih
      apply R.2.2.1 1 hp (by decide)
      convert hw using 1 <;> push_cast <;> ring
  by_cases hk : 0 ≤ k
  · exact f x k.toNat (by rwa [Int.toNat_of_nonneg hk])
  · apply R.2.1
    apply f _ (-k).toNat
    apply R.2.1
    rw [Int.toNat_of_nonneg (by omega)]
    convert h using 1
    ring

lemma divide (hp : 3 ≤ p) {r : ℕ} (hr : Odd r) (hrp : r+2 ≤ p)
    (x y : ℤ) (h : W x y) : W (r*x) y := by
  apply DoubleRules.shift R hp _ _ (-1)
  apply R.2.2.1 r hrp hr
  have : 0 < r := by have := Nat.odd_iff.mp hr; omega
  convert (R.1 (show (r:ℤ) ≠ 0 from by omega) _ _).mpr h using 1
  ring

lemma norm (x y : ℤ) (h : ∀ a : ℤ, W a y.natAbs) : W x y := by
  have hw := h x
  rw [Int.natCast_natAbs] at hw
  rcases le_total 0 y with he | he
  · rwa [abs_of_nonneg he] at hw
  · apply (R.1 (show (-1:ℤ) ≠ 0 from by decide) _ _).mp
    rw [neg_one_mul,neg_one_mul]
    apply R.2.1
    simpa [abs_of_nonpos he] using hw

omit R in
lemma nearest (op : Odd p) (hp : 3 ≤ p) {d : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime d (p+1)) (a : ℤ) (ha : 0 < a) (hb : a < d) :
    ∃ t : ℕ, Odd t ∧ 0 < t ∧ t ≤ p ∧ (((p:ℤ)+1)*a-(t:ℤ)*d).natAbs < d := by
  let v := ((p:ℤ)+1)*a
  let u := v / (2*(d:ℤ))
  have hdp : 0 < (2*(d:ℤ)) := by omega
  have h1 : 0 ≤ u := by
    unfold u
    rw [Int.le_ediv_iff_mul_le hdp]
    unfold v
    nlinarith
  obtain ⟨k,hk⟩ := op
  have h2 : u < (k:ℤ)+1 := by
    unfold u
    rw [Int.ediv_lt_iff_lt_mul hdp]
    unfold v
    rw [hk]
    push_cast
    nlinarith
  have hz : v % (2*(d:ℤ)) ≠ 0 := by
    intro hh
    have hv := Int.dvd_iff_emod_eq_zero.mpr hh
    have hvd : (d:ℤ) ∣ v := dvd_trans (dvd_mul_left _ _) hv
    have hi := Nat.isCoprime_iff_coprime.mpr hc
    push_cast at hi
    have : (d:ℤ) ≤ a := Int.le_of_dvd ha (hi.dvd_of_dvd_mul_left hvd)
    omega
  have hl := Int.emod_nonneg v hdp.ne'
  have hu := Int.emod_lt_of_pos v hdp
  refine ⟨2*u.toNat+1,⟨u.toNat,rfl⟩,by omega,by omega,?_⟩
  have he : ((p:ℤ)+1)*a-((2*u.toNat+1:ℕ):ℤ)*d = v % (2*(d:ℤ)) - d := by
    push_cast
    rw [Int.toNat_of_nonneg h1]
    have hh := Int.emod_add_ediv_mul v (2*(d:ℤ))
    change v % (2*(d:ℤ)) + u * (2*d) = v at hh
    dsimp [v] at hh ⊢
    linarith
  rw [he]
  omega

omit R in
lemma correct {d t r : ℕ} (_op : Odd p) (hd : Nat.Coprime d (p+1))
    (ht : Odd t) (htp : t ≤ p) (hrt : r ∣ t) (hrn : r ∣ p+1) (a : ℤ) :
    ∃ i b s : ℤ, a+2*i*d = (r:ℤ)*b ∧ (t:ℤ)+2*((p:ℤ)+1)*i = (r:ℤ)*s ∧
      Odd s.natAbs ∧ s.natAbs ≤ p := by
  have hro := ht.of_dvd_nat hrt
  obtain ⟨i, b, hl, hu, he⟩ := Rules.centered_residue a (hd.of_dvd_right hrn) hro
  have hdn := Int.natCast_dvd_natCast.mpr hrn
  push_cast at hdn
  obtain ⟨s, hs⟩ := dvd_add (Int.natCast_dvd_natCast.mpr hrt)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdn (2:ℤ)) i)
  have hr : 0 < (r:ℤ) := by have := Nat.odd_iff.mp hro; omega
  have hn : 0 < (p:ℤ)+1 := by omega
  have hsl : -((p:ℤ)+1) < s := by
    apply lt_of_mul_lt_mul_left _ hr.le
    nlinarith [mul_lt_mul_of_pos_left hl hn]
  have hsu : s < (p:ℤ)+1 := by
    apply lt_of_mul_lt_mul_left _ hr.le
    nlinarith [mul_le_mul_of_nonneg_left (show 2*i+1 ≤ (r:ℤ) by omega) hn.le]
  have ho : Odd s.natAbs := by
    have hs2 : Odd ((r:ℤ)*s) := by
      rw [← hs]
      exact (show Odd (t:ℤ) by exact_mod_cast ht).add_even
        ⟨((p:ℤ)+1)*i, by ring⟩
    have hso := (Int.odd_mul.mp hs2).2
    rw [Int.odd_iff] at hso
    rw [Nat.odd_iff]
    omega
  exact ⟨i,b,s,he,hs,ho,by omega⟩

omit R in
lemma coprime {d t : ℕ} (hd : Nat.Coprime d (p+1))
    (ht : Nat.Coprime t (p+1)) (a : ℤ) :
    Nat.Coprime (((p:ℤ)+1)*a-(t:ℤ)*d).natAbs (p+1) := by
  have h := Nat.isCoprime_iff_coprime.mpr (ht.mul_left hd)
  push_cast at h
  have hz : IsCoprime (((p:ℤ)+1)*a-(t:ℤ)*d) (↑(p+1) : ℤ) := by
    push_cast
    obtain ⟨u,v,he⟩ := h
    refine ⟨-u, v+u*a, ?_⟩
    linear_combination he
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] at hz
  exact hz

lemma repair (op : Odd p) (hp : 3 ≤ p) {d t : ℕ} (hd : Nat.Coprime d (p+1))
    (ht : Odd t) (htp : t ≤ p) (a : ℤ) (hbad : ¬Nat.Coprime t (p+1)) :
    ∃ (b : ℤ) (u : ℕ), Odd u ∧ u ≤ p ∧
      (((p:ℤ)+1)*b-(u:ℤ)*d).natAbs < (((p:ℤ)+1)*a-(t:ℤ)*d).natAbs ∧
      (W (2*b-d) d → W (2*a-d) d) := by
  obtain ⟨r, hr, hrt, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hr2 := hr.two_le
  have hro := ht.of_dvd_nat hrt
  have hrp : r+2 ≤ p := by
    have h1 := (Nat.le_of_dvd (show 0 < t by have := Nat.odd_iff.mp ht; omega) hrt).trans htp
    have h2 : r ≠ p := by
      rintro rfl
      have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hrn
      exact hr.ne_one (Nat.eq_one_of_dvd_one this)
    have := Nat.odd_iff.mp op
    have := Nat.odd_iff.mp hro
    omega
  obtain ⟨i,b,s,ha,hs,h0,h1⟩ := correct op hd ht htp hrt hrn a
  have he : ((p:ℤ)+1)*a-(t:ℤ)*d = r*(((p:ℤ)+1)*b-s*d) := by
    linear_combination ((p:ℤ)+1) * ha - (d:ℤ)*hs
  have hw : W (2*b-d) d → W (2*a-d) d := by
    intro h
    apply DoubleRules.shift R hp _ _ (4*i+1-r)
    convert DoubleRules.divide R hp hro hrp _ _ h using 1
    linarith
  have hn : ((p:ℤ)+1)*b-s*d ≠ 0 := by
    intro hz
    have hdn : (↑(p+1) : ℤ) ∣ s*d := by
      refine ⟨b, ?_⟩
      push_cast
      linarith
    have hh := hd.symm.dvd_of_dvd_mul_right (show p+1 ∣ s.natAbs*d by
      rwa [← Int.natAbs_natCast d, ← Int.natAbs_mul, ← Int.natCast_dvd])
    have := Nat.le_of_dvd (show 0 < s.natAbs by have := Nat.odd_iff.mp h0; omega) hh
    omega
  have hl : (((p:ℤ)+1)*b-s*d).natAbs < (((p:ℤ)+1)*a-(t:ℤ)*d).natAbs := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn) hr.one_lt
  by_cases hsign : 0 ≤ s
  · refine ⟨b,s.natAbs,h0,h1,?_,hw⟩
    rwa [Int.natAbs_of_nonneg hsign]
  · refine ⟨-b,s.natAbs,h0,h1,?_,fun h => hw ?_⟩
    · rw [Int.natCast_natAbs, abs_of_neg (by omega : s < 0),
        show ((p:ℤ)+1)*(-b)-(-s)*d = -(((p:ℤ)+1)*b-s*d) by ring, Int.natAbs_neg]
      exact hl
    · apply R.2.1
      apply DoubleRules.shift R hp _ _ (-2)
      convert h using 1
      ring

lemma shorten (op : Odd p) (hp : 3 ≤ p) {d t : ℕ} (hd : Nat.Coprime d (p+1))
    (ih : ∀ e < d, Nat.Coprime e (p+1) → ∀ x : ℤ, W x e)
    (a : ℤ) (ht : Odd t) (htp : t ≤ p)
    (h : (((p:ℤ)+1)*a-(t:ℤ)*d).natAbs < d) : W (2*a-d) d := by
  generalize he : (((p:ℤ)+1)*a-(t:ℤ)*d).natAbs = k at h
  induction k using Nat.strong_induction_on generalizing a t with
  | h k hk =>
    by_cases hc : Nat.Coprime t (p+1)
    · by_cases hh : 2 ≤ t
      · exact R.2.2.2.1 t hh htp a d (DoubleRules.norm R _ _ (ih _ (he.trans_lt h) (coprime hd hc a)))
      · have ht1 : t = 1 := by have := Nat.odd_iff.mp ht; omega
        have ht' : W (2*((d:ℤ)-a)-d) d := by
          apply R.2.2.2.1 p (by omega) le_rfl
          apply DoubleRules.norm R
          rw [show ((p:ℤ)+1)*(d-a)-(p:ℤ)*d = -(((p:ℤ)+1)*a-(t:ℤ)*d) by rw [ht1]; push_cast; ring,
            Int.natAbs_neg]
          exact ih _ (he.trans_lt h) (coprime hd hc a)
        apply R.2.1
        convert ht' using 1
        ring
    · obtain ⟨b,u,hu,hup,hl,hw⟩ := DoubleRules.repair R op hp hd ht htp a hc
      rw [he] at hl
      apply hw
      exact hk _ hl b hu hup rfl (hl.trans h)

lemma descent (op : Odd p) (hp : 3 ≤ p) (d : ℕ) (hd : Nat.Coprime d (p+1))
    (x : ℤ) : W x d := by
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    have hd0 : 0 < d := by
      by_contra! h
      rw [show d = 0 by omega, Nat.coprime_zero_left] at hd
      omega
    have hdo := Nat.coprime_two_right.mp (hd.of_dvd_right (show 2 ∣ p+1 by
      have := Nat.odd_iff.mp op; omega))
    have hex : ∃ k a : ℤ, x+k*d = 2*a - d := by
      have := Nat.odd_iff.mp hdo
      by_cases hh : x % 2 = 0
      · exact ⟨-1,x/2,by omega⟩
      · exact ⟨0,(x+d)/2,by omega⟩
    obtain ⟨k,a,he⟩ := hex
    apply DoubleRules.shift R hp _ _ (k-2*(a/d))
    rw [show x+(k-2*(a/d))*d = 2*(a%d)-d by linarith [Int.emod_add_ediv_mul a d]]
    have h1 := Int.emod_nonneg a (by omega : (d:ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos a (by omega : (0:ℤ) < d)
    by_cases h0 : a % d = 0
    · rw [h0]
      apply DoubleRules.shift R hp _ _ 1
      simpa using R.2.2.2.2 d
    obtain ⟨t,ht,_,htp,h⟩ := nearest op hp hd0 hd (a%d) (by omega) h2
    exact DoubleRules.shorten R op hp hd ih _ ht htp h

end DoubleRules

namespace PairLeft

lemma enter (hn : n = 2*p+2) (hp : 0 < p) {v : Fin n → ℚ}
    (hv : ∑ i, v i = 0) (A T : Finset (Fin n)) (ha : A.card = p)
    (ht : T.card = 2) (hdis : Disjoint A T)
    {a d : ℤ} :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q : ℕ) (a d : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((a : ℚ) + d)) →
        (∀ i ∈ B, v i = c * ((a : ℚ) - d)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*a)) → Can p q v
    ∀ (_h : Wins n p q a d) (c : ℚ) (_ha' : ∑ i ∈ A, v i = c*((a:ℚ)+d)) (_ht' : ∀ i ∈ T, v i = -(c*a)),
    Can p q v := by
  intro Can Wins h c ha' ht'
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  let B := (A ∪ T)ᶜ
  have hb : B.card = p := by
    unfold B
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdis, ha, ht]
    omega
  have hab : Disjoint A B :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp hj) (mem_union_left _ hi)
  have hb' : ∑ i ∈ B, v i = c*((a:ℚ)-d) := by
    have e := (A ∪ T).sum_compl_add_sum v
    rw [sum_union hdis,ha',sum_eq_card_nsmul ht',ht,nsmul_eq_mul,hv] at e
    push_cast at e
    unfold B
    linarith
  have he : ∑ i ∈ B, avg A v i = c*((a:ℚ)-d) :=
    (sum_congr rfl fun _ hi => if_neg (disjoint_left.mp hab.symm hi)).trans hb'
  apply can_step ha
  apply can_step hb
  apply h (avg B (avg A v)) (c/p) A B _ ha hb hab
  · intro i hi
    rw [avgEq, if_neg (disjoint_left.mp hab hi), avgEq, if_pos hi, ha', ha]
    ring
  · intro i hi
    rw [avgEq, if_pos hi, he, hb]
    ring
  · intro i hi
    have hi1 : i ∉ A := fun hh => hi (mem_union_left _ hh)
    have hi2 : i ∉ B := fun hh => hi (mem_union_right _ hh)
    have hi3 : i ∈ T := (mem_union.mp (notMem_compl.mp hi2)).resolve_left hi1
    have hpq : (p:ℚ) ≠ 0 := by positivity
    rw [avgEq,if_neg hi2,avgEq,if_neg hi1,ht' i hi3]
    field_simp
  · rw [avg_sum (by omega : 0 < B.card), avg_sum (by omega : 0 < A.card), hv]

lemma zero :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q : ℕ) (a d : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((a : ℚ) + d)) →
        (∀ i ∈ B, v i = c * ((a : ℚ) - d)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*a)) → Can p q v
    Wins n p q 0 0 := by
  intro Can Wins v c A B _ _ _ _ hx hy hz
  have he : v = fun _ => 0 := by
    ext i
    by_cases hi : i ∈ A ∪ B
    · rcases mem_union.mp hi with h | h
      · simp [hx i h]
      · simp [hy i h]
    · simp [hz i hi]
  rw [he]

lemma done (hn : n = 2*p+2) (op : Odd p) (hp : 3 ≤ p) (D : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q : ℕ) (a d : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((a : ℚ) + d)) →
        (∀ i ∈ B, v i = c * ((a : ℚ) - d)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*a)) → Can p q v
    Wins n p q 0 D := by
  intro Can Wins
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  intro v c A B hv ha hb hab hx hy hz0
  simp only [Int.cast_zero, zero_add, zero_sub, mul_neg] at hx hy
  have hc : 1 < ((A ∪ B)ᶜ).card := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hab,ha,hb]
    omega
  obtain ⟨z,hz,w,hwc,hzw⟩ := one_lt_card.mp hc
  have hza : z ∉ A := fun h => mem_compl.mp hz (mem_union_left _ h)
  have hzb : z ∉ B := fun h => mem_compl.mp hz (mem_union_right _ h)
  have hz : v z = 0 := by simpa using hz0 z (mem_compl.mp hz)
  obtain ⟨k,hk⟩ := op
  obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq (s := A) (show k ≤ A.card by omega)
  obtain ⟨V,hw,hcw⟩ := exists_subset_card_eq (s := B) (show k ≤ B.card by omega)
  have hzn : z ∉ U ∪ V := by
    intro hh
    exact (mem_union.mp hh).elim (fun h => hza (hu h)) (fun h => hzb (hw h))
  let s := insert z (U ∪ V)
  obtain ⟨hcs, hvs⟩ := matching_set (Disjoint.mono hu hw hab)
    (fun i hi => hx i (hu hi)) (fun i hi => hy i (hw hi)) z hzn hz (by omega)
  have hs : s.card = p := by rw [hcs, hcu, hk]
  have h0 (i : Fin n) (hi : i ∈ s) : avg s v i = 0 := by
    rw [avgEq, if_pos hi, show ∑ j ∈ s, v j = 0 from hvs, zero_div]
  have hu' : A \ U ⊆ A := sdiff_subset
  have hw' : B \ V ⊆ B := sdiff_subset
  have hdis : Disjoint s ((A \ U) ∪ (B \ V)) := by
    rw [disjoint_left]
    intro i hi hi'
    rcases mem_insert.mp hi with rfl | hh
    · exact (mem_union.mp hi').elim (fun h => hza (hu' h)) (fun h => hzb (hw' h))
    rcases mem_union.mp hh with h | h <;> rcases mem_union.mp hi' with h' | h'
    · exact (mem_sdiff.mp h').2 h
    · exact disjoint_left.mp hab (hu h) (hw' h')
    · exact disjoint_left.mp hab (hu' h') (hw h)
    · exact (mem_sdiff.mp h').2 h
  have hA : (A \ U).card = p-k := by rw [card_sdiff_of_subset hu, ha, hcu]
  have hB : (B \ V).card = p-k := by rw [card_sdiff_of_subset hw, hb, hcw]
  obtain ⟨U',hu2,hcu2⟩ := exists_subset_card_eq (s := A \ U)
    (show k ≤ (A \ U).card by omega)
  obtain ⟨V',hw2,hcw2⟩ := exists_subset_card_eq (s := B \ V)
    (show k ≤ (B \ V).card by omega)
  have hd := Disjoint.mono (Subset.refl s) (union_subset_union hu2 hw2) hdis
  have hx' (i : Fin n) (hi : i ∈ U') : avg s v i = c * D :=
    (if_neg (disjoint_left.mp hd.symm (mem_union_left _ hi))).trans (hx i (hu' (hu2 hi)))
  have hy' (i : Fin n) (hi : i ∈ V') : avg s v i = -(c * D) :=
    (if_neg (disjoint_left.mp hd.symm (mem_union_right _ hi))).trans (hy i (hw' (hw2 hi)))
  have hzs : z ∈ s := mem_insert_self _ _
  obtain ⟨hcs', hvs'⟩ := matching_set
    (Disjoint.mono (Subset.trans hu2 hu') (Subset.trans hw2 hw') hab)
    hx' hy' z (disjoint_left.mp hd hzs) (h0 z hzs) (by omega)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have his : i ∈ s := mem_insert_of_mem (mem_union_left _ hi)
  have hi' : i ∉ insert z (U' ∪ V') := by
    intro hh
    rcases mem_insert.mp hh with h | h
    · exact hza (h ▸ hu hi)
    · exact disjoint_left.mp hd his h
  apply can_step hs
  have hws : w ∉ s := by
    intro hh
    rcases mem_insert.mp hh with h | h
    · exact hzw h.symm
    · exact mem_compl.mp hwc ((union_subset_union hu hw) h)
  have hw' : w ∉ insert z (U' ∪ V') := by
    intro hh
    rcases mem_insert.mp hh with h | h
    · exact hzw h.symm
    · exact mem_compl.mp hwc ((union_subset_union (Subset.trans hu2 hu') (Subset.trans hw2 hw')) h)
  have hiw : i ≠ w := fun h => hws (h ▸ his)
  apply enter hn (by omega) (v := avg s v) (by rw [avg_sum (by omega : 0 < s.card), hv])
    (insert z (U' ∪ V')) {i,w} (by omega) (by simp [hiw]) _ zero 0
  · simpa using hvs'
  · intro a h
    rcases mem_insert.mp h with rfl | h
    · simp [h0 _ his]
    · obtain rfl := mem_singleton.mp h
      simp [avg, hws, hz0 _ (mem_compl.mp hwc)]
  · rw [disjoint_right]
    intro a h
    rcases mem_insert.mp h with rfl | h
    · exact hi'
    · obtain rfl := mem_singleton.mp h
      exact hw'

lemma draw3 {v : Fin n → ℚ} {A B E : Finset (Fin n)} (hab : Disjoint A B)
    (hae : Disjoint A E) (hbe : Disjoint B E) {x y z : ℚ}
    (hx : ∀ i ∈ A, v i = x) (hy : ∀ i ∈ B, v i = y) (hz : ∀ i ∈ E, v i = z)
    {l m j : ℕ} (hl : l ≤ A.card) (hm : m ≤ B.card) (hj : j ≤ E.card) :
    ∃ s : Finset (Fin n), s ⊆ (A ∪ B) ∪ E ∧ s.card = l+m+j ∧
    ∑ i ∈ s, v i = l*x + m*y + j*z := by
  obtain ⟨u,hu,hcu⟩ := exists_subset_card_eq hl
  obtain ⟨w,hw,hcw⟩ := exists_subset_card_eq hm
  obtain ⟨t,ht,hct⟩ := exists_subset_card_eq hj
  have hd := Disjoint.mono hu hw hab
  have hd' := Disjoint.mono (union_subset_union hu hw) ht (disjoint_union_left.mpr ⟨hae,hbe⟩)
  refine ⟨(u ∪ w) ∪ t,union_subset_union (union_subset_union hu hw) ht,?_,?_⟩
  · rw [card_union_of_disjoint hd',card_union_of_disjoint hd,hcu,hcw,hct]
  · rw [sum_union hd',sum_union hd,sum_eq_card_nsmul (fun i hi => hx i (hu hi)),
      sum_eq_card_nsmul (fun i hi => hy i (hw hi)),
      sum_eq_card_nsmul (fun i hi => hz i (ht hi)),hcu,hcw,hct,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]

lemma split (hn : n = 2*p+2) (hp : 3 ≤ p) {v : Fin n → ℚ} {A B : Finset (Fin n)}
    (ha : A.card = p) (hb : B.card = p) (hab : Disjoint A B) {x y z : ℚ}
    (hx : ∀ i ∈ A, v i = x) (hy : ∀ i ∈ B, v i = y) (hz : ∀ i ∉ A ∪ B, v i = z)
    (l m j : ℕ) (hl : l+2 ≤ p) (hj : j ≤ 2) (h : l+m+j = p) :
    ∃ s T : Finset (Fin n), s.card = p ∧ T.card = 2 ∧ Disjoint s T ∧
    (∑ i ∈ s, v i = l*x+m*y+j*z) ∧ ∀ i ∈ T, v i = x := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (s := A) (show 2 ≤ A.card by omega)
  have hc' : (A \ T).card = p-2 := by rw [card_sdiff_of_subset hT,hc,ha]
  have he : ((A ∪ B)ᶜ).card = 2 := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hab]
    omega
  have ha' : A \ T ⊆ A := sdiff_subset
  have hd : Disjoint (A \ T ∪ B) (A ∪ B)ᶜ := Disjoint.mono_left
    (union_subset_union ha' (Subset.refl _)) disjoint_compl_right
  obtain ⟨hae,hbe⟩ := disjoint_union_left.mp hd
  obtain ⟨s,hs,hcs,hsum⟩ := draw3 (Disjoint.mono_left ha' hab) hae hbe
    (fun i hi => hx i (ha' hi)) hy (fun i hi => hz i (mem_compl.mp hi))
    (show l ≤ _ by omega) (show m ≤ _ by omega) (show j ≤ _ by omega)
  refine ⟨s,T,hcs.trans h,hc,?_,hsum,fun i hi => hx i (hT hi)⟩
  rw [disjoint_left]
  intro i hi ht
  rcases mem_union.mp (hs hi) with hi | hi
  · rcases mem_union.mp hi with hi | hi
    · exact (mem_sdiff.mp hi).2 ht
    · exact disjoint_left.mp hab (hT ht) hi
  · exact mem_compl.mp hi (mem_union_left _ (hT ht))

lemma rules (hn : n = 2*p+2) (hp : 3 ≤ p) (op : Odd p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let DoubleRules (p : ℕ) (W : ℤ → ℤ → Prop) : Prop :=
      (∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y) ∧
        (∀ x y, W (-x) y → W x y) ∧
        (∀ u : ℕ, u+2 ≤ p → Odd u → ∀ x y, W (x+y) (u*y) → W x y) ∧
        (∀ t : ℕ, 2 ≤ t → t ≤ p → ∀ x y,
        W (-x) (((p:ℤ)+1)*x - t*y) → W (2*x-y) y) ∧
        (∀ y, W 0 y)
    let Wins (n p q : ℕ) (a d : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c * ((a : ℚ) + d)) →
        (∀ i ∈ B, v i = c * ((a : ℚ) - d)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*a)) → Can p q v
    DoubleRules p (Wins n p q) := by
  intro Can DoubleRules Wins
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu a d
    have hq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
    constructor
    · intro h v c A B hv ha hb hab hx hy hz
      apply h v (c/u) A B hv ha hb hab
      · intro i hi
        rw [hx i hi]
        push_cast
        field_simp
      · intro i hi
        rw [hy i hi]
        push_cast
        field_simp
      · intro i hi
        rw [hz i hi]
        push_cast
        field_simp
    · intro h v c A B hv ha hb hab hx hy hz
      apply h v (c*u) A B hv ha hb hab
      · intro i hi
        rw [hx i hi]
        push_cast
        ring
      · intro i hi
        rw [hy i hi]
        push_cast
        ring
      · intro i hi
        rw [hz i hi]
        push_cast
        ring
  · intro a d h v c A B hv ha hb hab hx hy hz
    apply h v (-c) B A hv hb ha hab.symm
    · intro i hi
      rw [hy i hi,Int.cast_neg]
      ring
    · intro i hi
      rw [hx i hi,Int.cast_neg]
      ring
    · intro i hi
      rw [union_comm] at hi
      rw [hz i hi,Int.cast_neg]
      ring
  · intro u hu huo a d h v c A B hv ha hb hab hx hy hz
    let l := (p-u-2)/2
    have he : p = l+l+u+2 := by
      have := Nat.odd_iff.mp op
      have := Nat.odd_iff.mp huo
      unfold l
      omega
    obtain ⟨s,T,hs,ht,hst,hx',ht'⟩ := split hn hp ha hb hab hx hy hz l (l+u+1) 1
      (by omega) (by omega) (by omega)
    apply enter hn (by omega) hv s T hs ht hst h (-c)
    · rw [hx',he]
      push_cast
      ring
    · intro i hi
      rw [ht' i hi]
      push_cast
      ring
  · intro t ht htp a d h v c A B hv ha hb hab hx hy hz
    obtain ⟨s,T,hs,hT,hst,hx',ht'⟩ := split hn hp ha hb hab hx hy hz (p-t) t 0
      (by omega) (by omega) (by omega)
    apply enter hn (by omega) hv s T hs hT hst h (2*c)
    · rw [hx',Nat.cast_sub htp]
      push_cast
      ring
    · intro i hi
      rw [ht' i hi]
      push_cast
      ring
  · exact done hn op hp

open Outside

lemma sum_pair {k : ℕ} {F : Finset ℕ} [∀ r : ↥F, Fact r.val.Prime]
    (hn : n = p+k) (hp : 0 < p) (hk : 4 ≤ k) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
      fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ (_hr : Regular p F) (_hpm : ∀ r : ↥F, (p : ZMod r.val) = -1) {z : Profile k F} (_h : Stuck n p q z) {i j : Fin k} (_hij : i ≠ j) (_hz : ∀ r : ↥F, z i r ≠ z j r),
    ∃ w : Profile k F, Stuck n p q w ∧ ∀ r : ↥F, w i r + w j r ≠ 2 * base p w r := by
  intro Can ICan Row Profile base Rest Stuck Regular hr hpm z h i j hij hz
  let Shear {k : ℕ} {F : Finset ℕ} (p : ℕ) (i j l : Fin k) (m : ℕ) (z : Profile k F) : Profile k F :=
    Function.update z i (fun r => z i r + (m:ZMod r.val) * ((p:ZMod r.val)-1) * (z j r - z l r))
  classical
  have hc : 0 < (({i,j} : Finset (Fin k))ᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    have : ({i,j} : Finset (Fin k)).card = 2 := by simp [hij]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hc
  have hai : a ≠ i := fun e => mem_compl.mp ha (by simp [e])
  have haj : a ≠ j := fun e => mem_compl.mp ha (by simp [e])
  have hbase (w : Profile k F) (r : ↥F) : base p w r = ∑ l, w l r := by
    simp [base,hpm r]
  suffices ∀ T : Finset ↥F, ∃ w : Profile k F, Stuck n p q w ∧
      (∀ r : ↥F, w i r ≠ w j r) ∧ ∀ r ∈ T, w i r + w j r ≠ 2 * base p w r by
    obtain ⟨w,hw,_,he⟩ := this univ
    exact ⟨w,hw,fun r => he r (mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨z,h,hz,by simp⟩
  | @insert r T hnT ih =>
    obtain ⟨w,hw,hd,hs⟩ := ih
    by_cases he : w i r+w j r = 2*base p w r
    · have h2 : (2:ZMod r.val) ≠ 0 := by
        intro h0
        apply hd r
        linear_combination he + (base p w r-w j r)*h0
      obtain ⟨m,hm,h0⟩ := except_digit r
      let v := Shear p a i j m w
      have hei : v i = w i := Function.update_of_ne hai.symm _ _
      have hej : v j = w j := Function.update_of_ne haj.symm _ _
      have hchange (s : ↥F) : base p v s = base p w s +
          (m:ZMod s.val) * ((p:ZMod s.val)-1) * (w i s - w j s) := by
        rw [hbase,hbase]
        unfold v Shear
        rw [update_sum]
        ring
      refine ⟨v,Obstruction.shear hw hn hp hr hai haj m,by rw [hei,hej]; exact hd,?_⟩
      intro s hs'
      rw [hei,hej,hchange]
      rcases mem_insert.mp hs' with e | e
      · subst s
        have hn1 : (p:ZMod r.val)-1 ≠ 0 := by rw [hpm]; exact fun h => h2 (by linear_combination -h)
        intro h'
        apply mul_ne_zero h2 (mul_ne_zero (mul_ne_zero hm hn1) (sub_ne_zero.mpr (hd r)))
        linear_combination he - h'
      · have hne : s ≠ r := fun h => hnT (h ▸ e)
        rw [h0 s hne,zero_mul,zero_mul,add_zero]
        exact hs s e
    · refine ⟨w,hw,hd,fun s hs' => ?_⟩
      rcases mem_insert.mp hs' with e | e
      · subst s
        exact he
      exact hs s e

lemma finish (hn : n = 2*p+2) (hp : 3 ≤ p) (op : Odd p)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0) {A : Finset (Fin n)} (ha : A.card = p)
    {b : ℤ} (hb : ∀ a ∈ A, v a = b) {i j : Fin n}
    (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j)
    (he : ∀ r : ↥(p+1).primeFactors, (v i : ZMod r.val)+v j ≠ 2*b) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ICan p q v := by
  intro Can ICan
  let Wins (n p q : ℕ) (a d : ℤ) : Prop :=
    ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
      A.card = p → B.card = p → Disjoint A B →
      (∀ i ∈ A, v i = c * ((a : ℚ) + d)) →
      (∀ i ∈ B, v i = c * ((a : ℚ) - d)) →
      (∀ i ∉ A ∪ B, v i = -(p*c*a)) → Can p q v
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (s := A) (show 2 ≤ A.card by omega)
  let s := insert i (insert j (A \ T))
  have hsj : j ∉ A \ T := fun h => hj (mem_sdiff.mp h).1
  have hsi : i ∉ insert j (A \ T) := by
    simp [hij,hi]
  have hc : (A \ T).card = p-2 := by rw [card_sdiff_of_subset hT,ha,ht]
  have hs : s.card = p := by
    unfold s
    rw [card_insert_of_notMem hsi,card_insert_of_notMem hsj,hc]
    omega
  have hd : Disjoint s T := by
    rw [disjoint_left]
    intro a h h'
    rcases mem_insert.mp h with rfl | h
    · exact hi (hT h')
    rcases mem_insert.mp h with rfl | h
    · exact hj (hT h')
    exact (mem_sdiff.mp h).2 h'
  let d := v i + v j + ((p:ℤ)-1)*b
  have hcop : Nat.Coprime d.natAbs (p+1) := by
    by_contra hh
    obtain ⟨r,hr,hdv,hrp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have h0 : (d:ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hdv)
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hrp
    apply he ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hrp,by omega⟩⟩
    unfold d at h0
    push_cast at h0 h1
    change (v i : ZMod r)+v j = 2*b
    linear_combination h0 - b*h1
  have R := rules (q := q) hn hp op
  have hw : Wins n p q (-b) d := DoubleRules.norm (W := Wins n p q) R _ _ (DoubleRules.descent (W := Wins n p q) R op hp d.natAbs hcop)
  apply enter hn (by omega) (v := fun i => (v i : ℚ)) _ s T hs ht hd hw 1
  · rw [← Int.cast_sum]
    unfold s d
    rw [sum_insert hsi,sum_insert hsj,sum_eq_card_nsmul (fun a h => hb a (mem_sdiff.mp h).1),
      hc,nsmul_eq_mul,Nat.cast_sub (by omega : 2 ≤ p)]
    push_cast
    ring
  · intro a h
    simp [hb a (hT h)]
  · rw [← Int.cast_sum,hv,Int.cast_zero]

lemma integral (hn : n = 2*p+2) (hp : 3 ≤ p) (op : Odd p)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_hdiv : Diverse v),
    ICan p q v := by
  intro Can Diverse ICan hdiv
  let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
  let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
    ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
  by_contra hno
  let F := (p+1).primeFactors
  have hf : F ⊆ n.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans ⟨2,by omega⟩,by omega⟩
  have hc : F.card ≤ p+2 := by
    rw [← card_range (p+2)]
    apply card_le_card
    intro r hr
    have := Nat.le_of_dvd (by omega : 0 < p+1) (Nat.dvd_of_mem_primeFactors hr)
    rw [mem_range]
    omega
  let : ∀ r : ↥F, Fact r.val.Prime := fun r => ⟨Nat.prime_of_mem_primeFactors r.property⟩
  have hpm (r : ↥F) : (p : ZMod r.val) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p+1) r.val).mpr (Nat.dvd_of_mem_primeFactors r.property)
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hr : Regular p F := fun r => by rw [hpm]; exact neg_ne_zero.mpr one_ne_zero
  have hs : Separates F v univ := by
    intro r
    obtain ⟨i,j,hij⟩ := hdiv r.val (hf r.property)
    exact ⟨i,mem_univ _,j,mem_univ _,hij⟩
  have he : n = p+(p+2) := by omega
  obtain ⟨z,hz,hc⟩ := start he (by omega) (by omega) hc hr hv hs hno
  obtain ⟨u,i,j,hu,hij,hut⟩ := ready_pair hz he (by omega) (by omega) hr hf hc
  obtain ⟨t,ht,hut⟩ := sum_pair he (by omega) (by omega) hr hpm hu hij hut
  obtain ⟨w,e,b,hw,hno,hb,hc⟩ := ht
  apply hno
  apply finish hn hp op hw (card_rest he e) hb (not_rest e i) (not_rest e j)
    (fun h => hij (e.injective h))
  intro r h
  obtain ⟨c,hc,ho⟩ := hc r
  rw [ho,ho,read_base he hr hw hb ho] at h
  apply hut r
  apply mul_left_cancel₀ hc
  linear_combination h

end PairLeft

theorem at_two_p_add_two (hn : n = 2*p+2) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (hpq : p < q) (x : Fin n → ℚ) (hx : Admissible p q x) :
    Mixable p q x := by
  have h3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hq' : p+1 < q := by have := Nat.odd_iff.mp op; have := Nat.odd_iff.mp oq; omega
  have hn0 : 0 < n := by omega
  by_cases hconst : ∀ i j, x i = x j
  · exact mix_constant hn0 hconst
  obtain ⟨v,hv⟩ := shape_exists x hconst
  have hd : ¬p ∣ n := between (by omega) (by omega) (by omega)
  have hdq : ¬q ∣ n := by
    intro hh
    have := Nat.eq_of_dvd_of_lt_two_mul hn0.ne' hh (by omega)
    have := Nat.odd_iff.mp oq
    omega
  apply mix_shape hp.pos hq.pos hv
  exact PairLeft.integral hn h3 op (shape_sum hn0 hv)
    (diverse_of_adm hd hdq hv (hx.resolve_left hconst))

/- Reversing an integer affine operation on a projective line. -/
namespace Line

variable {W : ℤ → ℤ → Prop} {a b c t u K : ℤ}

lemma DownLaw.add :
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    ∀ (_h : Down W t) (_g : Down W u),
    Down W (t+u) := by
  intro Down h g x y
  rw [add_mul,←add_assoc,g,h]

lemma DownLaw.neg :
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    ∀ (_h : Down W t),
    Down W (-t) := by
  intro Down h x y
  simpa using (h x (y+-t*x)).symm

lemma DownLaw.mul :
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    ∀ (_h : Down W t) (i : ℤ),
    Down W (i*t) := by
  intro Down h i
  have f (j : ℕ) : Down W (j*t) := by
    induction j with
    | zero => intro x y; simp
    | succ j ih => simpa [Down,add_mul] using DownLaw.add ih h
  rcases le_total 0 i with hi | hi
  · simpa [Int.toNat_of_nonneg hi] using f i.toNat
  · simpa [Int.toNat_of_nonneg (neg_nonneg.mpr hi)] using DownLaw.neg (f (-i).toNat)

lemma UpLaw.mul :
    let Up (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W (x+t*y) y ↔ W x y
    ∀ (_h : Up W t) (i : ℤ),
    Up W (i*t) := by
  intro Up h i
  let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
    ∀ x y, W x (y+t*x) ↔ W x y
  have h' : Down (fun x y => W y x) t := fun x y => h y x
  exact fun x y => DownLaw.mul (W := fun x y => W y x) h' i y x

lemma periodic {X : Type} [Finite X] {f : X → X} (hi : Function.Injective f)
    (x : X) : ∃ m : ℕ, 0 < m ∧ f^[m] x = x := by
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] x)
  have hh (i j : ℕ) (hl : i < j) (h : f^[i] x = f^[j] x) :
      ∃ m : ℕ, 0 < m ∧ f^[m] x = x := by
    refine ⟨j-i,by omega,hi.iterate i ?_⟩
    rwa [← Function.iterate_add_apply,show i+(j-i) = j by omega,eq_comm]
  exact (lt_or_gt_of_ne hij).elim (fun h => hh i j h he) (fun h => hh j i h he.symm)

lemma coprime_unit {T : ℕ} (h : IsCoprime a (T:ℤ)) : IsUnit (a:ZMod T) := by
  obtain ⟨i,j,he⟩ := h
  have h1 : (i:ZMod T)*a = 1 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod T)) he
  exact ⟨⟨a,i,(mul_comm _ _).trans h1,h1⟩,rfl⟩

lemma AffineLaw.power {T : ℕ} :
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    ∀ (_act : Aff W a b c) (_ht : T ≠ 0) (_ha : IsCoprime a (T:ℤ)) (_hb : IsCoprime b (T:ℤ)),
    ∃ (m : ℕ) (C : ℤ), (T:ℤ) ∣ C ∧
        ∀ x y, W (a^m*x) (b^m*y+C*x) → W (a*x) (b*y+c*x) := by
  intro Aff act ht ha hb
  let : NeZero T := ⟨ht⟩
  let f : ZMod T × ZMod T → ZMod T × ZMod T :=
    fun z => (a*z.1,b*z.2+c*z.1)
  have fi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simp only [f, Prod.mk.injEq] at h
    have hx := (coprime_unit ha).mul_left_cancel h.1
    subst z
    exact Prod.ext rfl ((coprime_unit hb).mul_left_cancel (add_right_cancel h.2))
  obtain ⟨m,hm,he⟩ := periodic fi (1,0)
  have aux (j : ℕ) (hj : 0 < j) :
      ∃ C : ℤ, f^[j] (1,0) = ((a:ZMod T)^j,(C:ZMod T)) ∧
        ∀ x y, W (a^j*x) (b^j*y+C*x) → W (a*x) (b*y+c*x) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hz : j = 0
      · subst j
        exact ⟨c,by simp [f],by simp⟩
      obtain ⟨C,hC,hw⟩ := ih (by omega)
      refine ⟨b*C+c*a^j,?_,?_⟩
      · rw [Function.iterate_succ_apply',hC]
        simp [f,pow_succ',mul_comm]
      · intro x y hxy
        apply hw
        apply act
        convert hxy using 1 <;> ring
  obtain ⟨C,hC,hw⟩ := aux m hm
  refine ⟨m,C,?_,hw⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd C T).mp (congrArg Prod.snd (hC.symm.trans he))

lemma AffineLaw.simple :
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    ∀ (_act : Aff W a b c) (_h : Down W t) (_hc : t ∣ c) (_hab : IsCoprime a b),
    ∀ x y, W (a*x) (b*y) → W x y := by
  intro Down Aff act h hc hab
  obtain ⟨j,hj⟩ := hc
  obtain ⟨k,l,hkl⟩ := hab
  intro x y hw
  apply (DownLaw.mul h (-(j*l)) x y).mp
  apply act
  convert (DownLaw.mul h (j*k) (a*x) (b*y)).mpr hw using 1
  rw [hj]
  linear_combination -t*j*x*hkl

lemma AffineLaw.rev_simple :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    ∀ (_act : Aff W a b c) (_h : Down W t) (_hc : t ∣ c) (_hab : IsCoprime a b) (_ha : a ≠ 0) (_hb : b ≠ 0) (_inv : Inv W K) (_hK : K ≠ 0) (_hom : Hom W),
    ∀ x y, W x y → W (a*x) (b*y+c*x) := by
  intro Hom Down Inv Aff act h hc hab ha hb inv hK hom
  obtain ⟨j,hj⟩ := hc
  obtain ⟨k,l,hkl⟩ := hab
  have diag := AffineLaw.simple act h (show t ∣ c from ⟨j,hj⟩) (show IsCoprime a b from ⟨k,l,hkl⟩)
  have aux (x y : ℤ) (hw : W x y) : W (a*x) (b*y) := by
    apply (inv _ _).mp
    apply diag
    apply (inv _ _).mp
    convert (hom (mul_ne_zero (mul_ne_zero hK ha) hb) x y).mpr hw using 1 <;> ring
  intro x y hw
  convert (DownLaw.mul h (j*k) (a*x) _).mpr (aux x _ ((DownLaw.mul h (j*l) x y).mpr hw)) using 1
  rw [hj]
  linear_combination -t*j*x*hkl

lemma AffineLaw.reverse {T : ℕ} :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    let Equ (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) ↔ W x y
    ∀ (_act : Aff W a b c) (_hom : Hom W) (_inv : Inv W K) (_hK : K ≠ 0) (_h : Down W T) (_ht : T ≠ 0) (_ha : IsCoprime a (T:ℤ)) (_hb : IsCoprime b (T:ℤ)) (_hab : IsCoprime a b) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0),
    Equ W a b c := by
  intro Hom Down Inv Aff Equ act hom inv hK h ht ha hb hab ha0 hb0
  obtain ⟨m,C,hc,hw⟩ := AffineLaw.power act ht ha hb
  have act' : Aff W (a^m) (b^m) C := fun x y hh => act _ _ (hw x y hh)
  exact fun x y => ⟨act _ _, fun hh => hw _ _ (AffineLaw.rev_simple act' h hc hab.pow
    (pow_ne_zero _ ha0) (pow_ne_zero _ hb0) inv hK hom x y hh)⟩

lemma involution :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    ∀ (_hom : Hom W) {A B : ℤ} (_ha : A ≠ 0) (_hb : B ≠ 0) (_act : ∀ x y, W (A*y) (B*x) → W x y),
    ∀ x y, W (A*y) (B*x) ↔ W x y := by
  intro Hom hom A B ha hb act x y
  refine ⟨act _ _,fun hh => act _ _ ?_⟩
  convert (hom (mul_ne_zero ha hb) x y).mpr hh using 1 <;> ring

lemma extract_down {A B H : ℤ} :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    ∀ (_hom : Hom W) (_inv : Inv W K) (_hK : K ≠ 0) (_ha : A ≠ 0) (_hb : B ≠ 0) (_alt : ∀ x y, W (A*y) (B*x) → W x y) (_flip : ∀ x y, W x (-y-H*x) ↔ W x y),
    Down W (H*(B-A*K)) := by
  intro Hom Down Inv hom inv hK ha hb alt flip
  have sw (x y : ℤ) : W (A*K*x) y ↔ W (B*x) y := by
    rw [← hom hb, mul_left_comm B, mul_assoc A K, involution hom ha hb alt,inv]
  have move : Down (fun x y => W (A*K*x) y) (H*(B-A*K)) := by
    intro x y
    change W _ _ ↔ W _ _
    rw [← flip (A*K*x) (y+_),show -(y+H*(B-A*K)*x)-H*(A*K*x) = -y-H*(B*x) by ring,
      sw,flip,sw]
  intro x y
  rw [← hom (mul_ne_zero ha hK),mul_add,mul_left_comm (A*K) (H*(B-A*K)),
    ← mul_assoc (H*(B-A*K)),mul_comm (H*(B-A*K)) (A*K)]
  exact (DownLaw.mul (W := fun x y => W (A*K*x) y) move (A*K) x ((A*K)*y)).trans (hom (mul_ne_zero ha hK) _ _)

lemma increase_down {T : ℕ} :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    ∀ (_hom : Hom W) (_inv : Inv W K) (_hK : K ≠ 0) (_h : Down W T) (_ht : T ≠ 0) (_ha : IsCoprime a (T:ℤ)) (_hb : IsCoprime b (T:ℤ)) (_hab : IsCoprime a b) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0) (_h1 : Aff W a b c) (_h2 : Aff W a b (c+b*t)),
    Down W t := by
  intro Hom Down Inv Aff hom inv hK h ht ha hb hab ha0 hb0 h1 h2
  have eq1 := AffineLaw.reverse h1 hom inv hK h ht ha hb hab ha0 hb0
  have eq2 := AffineLaw.reverse h2 hom inv hK h ht ha hb hab ha0 hb0
  intro x y
  rw [← eq1,show b*(y+t*x)+c*x = b*y+(c+b*t)*x by ring,eq2]

lemma HomLaw.shift :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    ∀ (_h : Hom W) (P : ℤ),
    Hom (Shift W P) := by
  intro Hom Shift h P
  have ShiftEq (W : ℤ → ℤ → Prop) (P x y : ℤ) : Shift W P x y =
      W x (y+P*x) := rfl
  intro a ha x y
  rw [ShiftEq,ShiftEq, mul_left_comm P a,← mul_add,h ha]

lemma DownLaw.shift :
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    ∀ (_h : Down W t) (P : ℤ),
    Down (Shift W P) t := by
  intro Down Shift h P
  have ShiftEq (W : ℤ → ℤ → Prop) (P x y : ℤ) : Shift W P x y =
      W x (y+P*x) := rfl
  intro x y
  rw [ShiftEq,ShiftEq,add_right_comm,h]

lemma reverse_diag {T : ℕ} (P : ℤ) :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    ∀ (_hom : Hom W) (_inv : Inv W K) (_hK : K ≠ 0) (_h : Down W T) (_ht : T ≠ 0) (_ha : IsCoprime a (T:ℤ)) (_hb : IsCoprime b (T:ℤ)) (_hab : IsCoprime a b) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0) (_act : ∀ x y, Shift W P (a*x) (b*y) → Shift W P x y),
    ∀ x y, Shift W P (a*x) (b*y) ↔ Shift W P x y := by
  intro Hom Down Inv Shift hom inv hK h ht ha hb hab ha0 hb0 act
  let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
    ∀ x y, W (a*x) (b*y+c*x) → W x y
  have ShiftEq (W : ℤ → ℤ → Prop) (P x y : ℤ) : Shift W P x y =
      W x (y+P*x) := rfl
  have act' : Aff W a b (P*(a-b)) := by
    intro x y hxy
    have h' := act x (y-P*x)
    rw [ShiftEq,ShiftEq,sub_add_cancel] at h'
    apply h'
    convert hxy using 1
    ring
  intro x y
  rw [ShiftEq,ShiftEq,← AffineLaw.reverse act' hom inv hK h ht ha hb hab ha0 hb0 x (y+_)]
  ring_nf

lemma ScaleLaw.swap :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    ∀ (_h : Scale W a) (_hom : Hom W) (_ha : a ≠ 0) (x y : ℤ),
    W x (a*y) ↔ W x y := by
  intro Hom Scale h hom ha x y
  rw [← h x (a*y), hom ha]

lemma ScaleLaw.of_right :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    ∀ (_hom : Hom W) (_ha : a ≠ 0) (_h : ∀ x y, W x (a*y) ↔ W x y),
    Scale W a := by
  intro Hom Scale hom ha h x y
  rw [← h (a*x) y,hom ha]

lemma ScaleLaw.pow :
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    ∀ (_h : Scale W a) (m : ℕ),
    Scale W (a^m) := by
  intro Scale h m
  induction m with
  | zero => intro x y; simp
  | succ m ih => intro x y; rw [pow_succ,mul_assoc,ih,h]

lemma find_up (P i N : ℤ) :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Up (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W (x+t*y) y ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    ∀ (_hom : Hom W) (_ip : Inv W K) (_hP : P ≠ 0) (_hk0 : K ≠ 0) (_hk : K = P^2-N*i) (_dn : Down (Shift W P) N) (_sP : Scale (Shift W P) P) (_sK : Scale (Shift W P) K) (_neg : ∀ x y, Shift W P x (-y) ↔ Shift W P x y),
    Up (Shift W P) 1 := by
  intro Hom Down Up Inv Shift Scale hom ip hP hk0 hk dn sP sK neg
  have ShiftEq (W : ℤ → ℤ → Prop) (P x y : ℤ) : Shift W P x y =
      W x (y+P*x) := rfl
  have hf : Hom (Shift W P) := HomLaw.shift hom P
  have right := ScaleLaw.swap sP hf hP
  have h1 (x y : ℤ) : Shift W P (K*x+P*y) y ↔ Shift W P x y := by
    rw [← right _ y,← right _ (P*y),← neg _ (P*(P*y))]
    have h : Shift W P (K*x+P*y) (-(P*(P*y))) ↔ Shift W P (P*x) (P*y+-i*N*x) := by
      rw [ShiftEq,ShiftEq,show -(P*(P*y))+P*(K*x+P*y) = K*(P*x) by ring,
        show P*y+-i*N*x+P*(P*x) = K*x+P*y by rw [hk]; ring, ip]
    rw [h,sP,DownLaw.mul dn (-i),right]
  have hp (x y : ℤ) : Shift W P (x+P*y) y ↔ Shift W P x y := by
    rw [← hf hk0, mul_add, mul_left_comm K P, h1, ScaleLaw.swap sK hf hk0]
  intro x y
  rw [one_mul,← hf hP,mul_add,right,hp,sP]

lemma prepare {h : ℕ} (hn : n = 2*p+h) (hp : 1 ≤ p) (hp0 : Nat.Coprime p n) :
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Up (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W (x+t*y) y ↔ W x y
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    let Ready (p n : ℕ) (W : ℤ → ℤ → Prop) : Prop :=
      (Hom W) ∧
        (Down W n) ∧
        (Up W 1) ∧
        (∀ x y, W x (-y) ↔ W x y) ∧
        (∀ y, W 0 y) ∧
        (∀ a : ℕ, Odd a → a ≤ p → ∀ x y, W x (a*y) → W x y) ∧
        (∀ a : ℕ, Odd a → a ≤ p → a.Coprime n → Scale W a) ∧
        (Odd n → ∃ a : ℤ, a ≠ 0 ∧ 2 ∣ a ∧ Scale W a)
    ∀ (_hom : Hom W) (_dn : Down W n) (_flip : ∀ x y, W x (-y-h*x) ↔ W x y) (_hz : ∀ y, W 0 y) {i : ℤ} (_ip : Inv W K) (_hk : K = (p:ℤ)^2-n*i) (_hk0 : K ≠ 0) (_hkp : IsCoprime K (p:ℤ)) (_hkn : IsCoprime K (n:ℤ)) (_hke : Odd n → 2 ∣ K) (_pivot : ∃ c, Aff (Shift W p) K p ((n:ℤ)*c)) (_split : ∀ a : ℕ, Odd a → a ≤ p → ∃ c, Aff (Shift W p) p a ((n:ℤ)*c)),
    Ready p n (Shift W p) := by
  intro Hom Down Up Inv Aff Shift Scale Ready hom dn flip hz i ip hk hk0 hkp hkn hke pivot split
  have ShiftEq (W : ℤ → ℤ → Prop) (P x y : ℤ) : Shift W P x y =
      W x (y+P*x) := rfl
  have hp' : (p:ℤ) ≠ 0 := by omega
  have hn' : n ≠ 0 := by omega
  have hpn : IsCoprime (p:ℤ) (n:ℤ) := Nat.isCoprime_iff_coprime.mpr hp0
  have hom' : Hom (Shift W p) := HomLaw.shift hom p
  have dn' : Down (Shift W p) n := DownLaw.shift dn p
  have sp : Scale (Shift W p) p := by
    obtain ⟨c,hc⟩ := split 1 (by decide) hp
    have h := reverse_diag p hom ip hk0 dn hn' hpn (a := (p:ℤ)) (b := 1)
      ⟨1,0,by simp⟩ ⟨0,1,by simp⟩ hp' one_ne_zero (AffineLaw.simple hc dn' (dvd_mul_right _ _) ⟨0,1,by simp⟩)
    simpa [Scale] using h
  have sk : Scale (Shift W p) K := by
    obtain ⟨c,hc⟩ := pivot
    have h := AffineLaw.simple hc dn' (dvd_mul_right _ _) hkp
    have act (x y : ℤ) (hw : Shift W p (K*x) (1*y)) : Shift W p x y := by
      rw [one_mul] at hw
      exact h _ _ ((ScaleLaw.swap sp hom' hp' _ _).mpr hw)
    simpa [Scale] using reverse_diag p hom ip hk0 dn hn' hkn (b := 1)
      ⟨1,0,by simp⟩ ⟨0,1,by simp⟩ hk0 one_ne_zero act
  have neg (x y : ℤ) : Shift W p x (-y) ↔ Shift W p x y := by
    have he : (n:ℤ) = 2*p+h := by omega
    rw [ShiftEq,ShiftEq,← DownLaw.neg dn x (-y+_),show -y+(p:ℤ)*x+(-(n:ℤ))*x =
      -(y+(p:ℤ)*x)-h*x by rw [he]; ring,flip]
  have push (a : ℕ) (ho : Odd a) (ha : a ≤ p) (x y : ℤ)
      (hw : Shift W p x (a*y)) : Shift W p x y := by
    obtain ⟨c,hc⟩ := split a ho ha
    apply hc
    apply (sp _ _).mpr
    rw [mul_comm (n:ℤ) c,DownLaw.mul (W := Shift W p) dn' c]
    exact hw
  refine ⟨hom',dn',find_up p i n hom ip hp' hk0 hk dn' sp sk neg,neg,?_,push,?_,
    fun ho => ⟨K,hk0,hke ho,sk⟩⟩
  · intro y
    simp [Shift,hz]
  · intro a ho ha hc
    have ha' : (a:ℤ) ≠ 0 := by have := Nat.odd_iff.mp ho; omega
    apply ScaleLaw.of_right hom' ha'
    have h := reverse_diag p hom ip hk0 dn hn' (a := 1) (b := (a:ℤ))
      ⟨1,0,by simp⟩ (Nat.isCoprime_iff_coprime.mpr hc) ⟨1,0,by simp⟩ one_ne_zero ha'
      (by simpa using push a ho ha)
    simpa using h

namespace Ready

variable (R :
    (∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y) ∧
    (∀ x y, W x (y+n*x) ↔ W x y) ∧
    (∀ x y, W (x+(1:ℤ)*y) y ↔ W x y) ∧
    (∀ x y, W x (-y) ↔ W x y) ∧
    (∀ y, W 0 y) ∧
    (∀ a : ℕ, Odd a → a ≤ p → ∀ x y, W x (a*y) → W x y) ∧
    (∀ a : ℕ, Odd a → a ≤ p → a.Coprime n → ∀ x y, W ((a:ℤ)*x) y ↔ W x y) ∧
    (Odd n → ∃ a : ℤ, a ≠ 0 ∧ 2 ∣ a ∧ ∀ x y, W ((a:ℤ)*x) y ↔ W x y))

include R

lemma slide (x y j : ℤ) : W (x+j*y) y ↔ W x y := by simpa using UpLaw.mul R.2.2.1 j x y

lemma reflect (x y : ℤ) : W (-x) y ↔ W x y := by
  simpa only [neg_one_mul,R.2.2.2.1] using R.1 (show (-1:ℤ) ≠ 0 from by decide) x y

lemma full_neg {d : ℤ} :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    ∀ (_h : Full W d),
    Full W (-d) := by
  intro Full h
  exact fun x => (R.2.2.2.1 _ _).mpr (h x)

lemma full_mul {d : ℤ} :
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    ∀ (_h : Full W d) (_sc : Scale W a) (_ha : a ≠ 0),
    Full W (a*d) := by
  intro Scale Full h sc ha
  exact fun x => (ScaleLaw.swap sc R.1 ha _ _).mpr (h x)

lemma full_dvd {d : ℤ} :
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    ∀ (_h : Full W d) (_sc : Scale W a) (_ha : a ≠ 0) (_hb : b ∣ a),
    Full W (b*d) := by
  intro Scale Full h sc ha hb
  obtain ⟨j,hj⟩ := hb
  have hj' : j ≠ 0 := fun he => ha (by rw [hj,he,mul_zero])
  intro x
  apply (R.1 hj' _ _).mp
  rw [← mul_assoc,mul_comm j b,← hj]
  exact Ready.full_mul R h sc ha _

lemma test_neg :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    ∀ (_h : Test n W t),
    Test n W (-t) := by
  intro Full Test h x y hf
  apply (R.2.2.2.1 _ _).mp
  apply h
  rwa [mul_neg,←neg_mul]

lemma test_add :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    ∀ (_h : Test n W t) (j : ℤ),
    Test n W (t+j*n) := by
  intro Full Test h j x y hf
  apply (Ready.slide R _ _ (-j)).mp
  apply h
  convert hf using 1
  ring

lemma test_push :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    ∀ (_h : Test n W t) {j : ℕ} (_ho : Odd j) (_hj : j ≤ p),
    Test n W (t*j) := by
  intro Full Test h j ho hj x y hf
  apply R.2.2.2.2.2.1 _ ho hj
  apply h
  rwa [← mul_assoc]

lemma test_div :
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    ∀ (_h : Test n W (a*t)) (_ha : a ≠ 0) (_sc : Scale W a),
    Test n W t := by
  intro Scale Full Test h ha sc x y hf
  apply (sc _ _).mp
  apply h
  convert Ready.full_mul R hf sc ha using 1
  ring

lemma test_odd {j : ℕ} (ho : Odd j) (hj : j ≤ p) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W j := by
  intro Full Test x y hf
  apply R.2.2.2.2.2.1 _ ho hj
  apply (R.2.2.2.1 _ _).mp
  apply (R.2.1 _ _).mp
  rw [add_comm,← sub_eq_add_neg]
  exact hf _

lemma test_even (hn : Odd n) {j : ℕ} (hj : 0 < j) (hp : j ≤ p) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W j := by
  intro Full Test
  obtain ⟨K,hk,⟨v,hv⟩,sc⟩ := R.2.2.2.2.2.2.2 hn
  have aux (l : ℕ) (hl : 0 < l) (hp : l ≤ p) :
      ∃ m : ℕ, ∀ x y, W x (v^m*(l:ℤ)*y) → W x y := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      rcases Nat.even_or_odd l with he | ho
      · obtain ⟨u,hu⟩ := he
        obtain ⟨m,hh⟩ := ih u (by omega) (by omega) (by omega)
        refine ⟨m+1,fun x y hxy => hh x y ?_⟩
        apply (ScaleLaw.swap sc R.1 hk _ _).mp
        convert hxy using 1
        rw [hu,hv]
        push_cast
        ring
      · exact ⟨0,by simpa using R.2.2.2.2.2.1 _ ho hp⟩
  obtain ⟨m,hm⟩ := aux j hj hp
  intro x y hf
  apply hm
  apply (R.2.2.2.1 _ _).mp
  apply (DownLaw.mul R.2.1 (v^m) _ _).mp
  have hd : v^m ∣ K^m := pow_dvd_pow_of_dvd (by rw [hv]; exact dvd_mul_left _ _) m
  convert Ready.full_dvd R hf (ScaleLaw.pow sc m) (pow_ne_zero m hk) hd x using 1
  ring

lemma test_twice (hn : Odd n) (h : ∀ x y, W x ((2*t-n)*y) → W x y) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W t := by
  intro Full Test
  obtain ⟨K,hk,⟨v,hv⟩,sc⟩ := R.2.2.2.2.2.2.2 hn
  intro x y hf
  apply (sc _ _).mp
  apply (Ready.slide R _ _ (-v)).mp
  apply h
  apply (R.2.2.2.1 _ _).mp
  apply (ScaleLaw.swap sc R.1 hk _ _).mp
  apply (DownLaw.mul R.2.1 2 _ _).mp
  apply (sc _ _).mp
  convert (R.1 (show (2:ℤ) ≠ 0 from by decide) _ _).mpr
    (Ready.full_mul R hf sc hk (v*(K*x+-v*y))) using 1 <;> rw [hv] <;> ring

lemma test_third (hc : 0 < r) (hn : n = 3*r) (hp : r < p) (he : Even r)
    {j : ℕ} (hj : j ≤ p) (ho : Odd j) (ht : ¬3 ∣ j) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W ((j:ℤ)+r) := by
  intro Full Test
  have h1 : (n:ℤ) = 3*r := by omega
  have h2 := Nat.even_iff.mp he
  have hm : (j:ℤ) = 3*((j:ℤ)/3)+1 ∨ (j:ℤ) = 3*(((j:ℤ)/3)+1)-1 := by omega
  rcases hm with hm | hm
  · have h := Ready.test_add R (Ready.test_push R (Ready.test_odd R (j := r+1)
      (Nat.odd_iff.mpr (by omega)) (by omega)) ho hj) (-((j:ℤ)/3))
    convert h using 1
    push_cast
    rw [h1]
    linear_combination -(r:ℤ)*hm
  · have h := Ready.test_add R (Ready.test_push R (Ready.test_neg R (Ready.test_odd R (j := r-1)
      (Nat.odd_iff.mpr (by omega)) (by omega))) ho hj) ((j:ℤ)/3+1)
    convert h using 1
    rw [Nat.cast_sub hc,Nat.cast_one,h1]
    linear_combination (r:ℤ)*hm

lemma test_below (hp : 3 ≤ p) (hn : n < 3*p) (he : Even n)
    (j : ℕ) (ho : Odd j) (hu : 2*j < n) (ht : 3 ∣ n → ¬3 ∣ j) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W j := by
  intro Full Test
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j ≤ p
    · exact Ready.test_odd R ho hj
    have he' := Nat.even_iff.mp he
    have ho' := Nat.odd_iff.mp ho
    by_cases h3 : 3 ∣ n
    · obtain ⟨r,hr⟩ := h3
      have ev : Even r := Nat.even_iff.mpr (by omega)
      have hh : ¬3 ∣ j := ht ⟨r,hr⟩
      by_cases h : 3 ∣ (j-r)
      · have h1 := Ready.test_third R (by omega) hr (by omega) ev
          (j := 2*r-j) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
        convert Ready.test_add R (Ready.test_neg R h1) 1 using 1
        omega
      · convert Ready.test_third R (by omega) hr (by omega) ev
          (j := j-r) (by omega) (Nat.odd_iff.mpr (by omega)) h using 1
        omega
    · have hl : 3*j-n < j := by omega
      have hs := ih _ hl (Nat.odd_iff.mpr (by omega)) (by omega) (fun h => (h3 h).elim)
      have hc : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr h3
      apply Ready.test_div R (a := 3) _ (by decide) (by simpa using R.2.2.2.2.2.2.1 3 (by decide) hp hc)
      convert Ready.test_add R hs 1 using 1
      omega

lemma test_small (hp : 3 ≤ p) (hn : n < 3*p)
    {j : ℕ} (hj : 0 < j) (hu : 2*j < n) (ht : Nat.Coprime j n) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W j := by
  intro Full Test
  rcases Nat.even_or_odd n with he | ho
  · have hjo := Nat.coprime_two_right.mp (ht.of_dvd_right (even_iff_two_dvd.mp he))
    apply Ready.test_below R hp hn he _ hjo hu
    exact fun h3 hd => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨3,Nat.prime_three,hd,h3⟩ ht
  · by_cases hh : j ≤ p
    · exact Ready.test_even R ho hj hh
    have hv := Nat.odd_iff.mp ho
    apply Ready.test_twice R ho
    intro x y hw
    apply R.2.2.2.2.2.1 (n-2*j) (Nat.odd_iff.mpr (by omega)) (by omega)
    apply (R.2.2.2.1 _ _).mp
    rw [←neg_mul,show -(↑(n-2*j) : ℤ) = 2*j-n by omega]
    exact hw

lemma test_all (hp : 3 ≤ p) (hn : n < 3*p) (hn0 : 2 < n)
    {t : ℤ} (ht : Nat.Coprime t.natAbs n) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    let Test (n : ℕ) (W : ℤ → ℤ → Prop) (t : ℤ) :=
      ∀ x y, Full W (n*x-t*y) → W x y
    Test n W t := by
  intro Full Test
  have he := Int.emod_add_ediv_mul t n
  have h1 := Int.emod_nonneg t (by omega : (n:ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos t (by omega : (0:ℤ) < n)
  let j := (t % (n:ℤ)).toNat
  have h3 : (j:ℤ)+t/n*n = t := by unfold j; omega
  have h4 : j < n := by unfold j; omega
  have hz : IsCoprime t (n:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact ht
  have hj : Nat.Coprime j n := by
    apply Nat.isCoprime_iff_coprime.mp
    rw [show (j:ℤ) = t+ -(t/n)*n by linarith]
    exact hz.add_mul_right_left _
  have hj0 : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,Nat.coprime_zero_left] at hj
    omega
  have htest : Test n W j := by
    rcases lt_trichotomy (2*j) n with h | h | h
    · exact Ready.test_small R hp hn hj0 h hj
    · have := hj.eq_one_of_dvd (by rw [←h]; exact dvd_mul_left _ _)
      omega
    · have hc : Nat.Coprime (n-j) n := by
        apply Nat.isCoprime_iff_coprime.mp
        have hcc := (IsCoprime.neg_left_iff _ _).mpr (Nat.isCoprime_iff_coprime.mpr hj)
        rw [show (↑(n-j):ℤ) = -(j:ℤ)+1*n by omega]
        exact hcc.add_mul_right_left _
      convert Ready.test_add R (Ready.test_neg R (Ready.test_small R hp hn (by omega) (by omega) hc)) 1 using 1
      omega
  exact h3 ▸ Ready.test_add R htest (t/n)

omit R in
lemma coprime_rest {d : ℕ} {t : ℤ} (hd : Nat.Coprime d n)
    (ht : Nat.Coprime t.natAbs n) (x : ℤ) :
    Nat.Coprime ((n:ℤ)*x-t*d).natAbs n := by
  have hz : IsCoprime t (n:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact ht
  have h := (IsCoprime.neg_left_iff _ _).mpr (hz.mul_left (Nat.isCoprime_iff_coprime.mpr hd))
  have hw : IsCoprime ((n:ℤ)*x-t*d) (n:ℤ) := by
    rw [show (n:ℤ)*x-t*d = -(t*d)+x*n by ring]
    exact h.add_mul_right_left _
  rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] at hw

lemma shorten (hp : 3 ≤ p) (hn : n < 3*p) (hn0 : 2 < n)
    {d : ℕ} (hd : Nat.Coprime d n) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    ∀ (_ih : ∀ e < d, Nat.Coprime e n → Full W e) (x t : ℤ) (_ht : Odd n ∨ Odd t) (_h : ((n:ℤ)*x-t*d).natAbs < d) (_hr : (n:ℤ)*x-t*d ≠ 0) (_hc : Nat.Coprime t.natAbs n ∨ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p),
    W x d := by
  intro Full ih x t ht h hr hc
  generalize he : ((n:ℤ)*x-t*d).natAbs = k at h
  induction k using Nat.strong_induction_on generalizing x t with
  | h k hk =>
    by_cases hu : Nat.Coprime t.natAbs n
    · apply Ready.test_all R hp hn hn0 hu
      have hw := ih _ (he.trans_lt h) (coprime_rest hd hu x)
      rw [Int.natCast_natAbs] at hw
      rcases le_total 0 ((n:ℤ)*x-t*d) with ha | ha
      · rwa [abs_of_nonneg ha] at hw
      · rw [abs_of_nonpos ha] at hw
        simpa using Ready.full_neg R hw
    obtain ⟨r,pr,hrt,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
    have hrp := hc.resolve_left hu r pr hrn
    have hro : Odd r := by
      rcases ht with ht | ht
      · exact ht.of_dvd_nat hrn
      · exact (Nat.odd_iff.mpr (show t.natAbs % 2 = 1 by rw [Int.odd_iff] at ht; omega)).of_dvd_nat hrt
    have hb := hd.of_dvd_right hrn
    obtain ⟨i,b,_,_,ha⟩ := Rules.centered_residue x hb hro
    have hdn := Int.natCast_dvd_natCast.mpr hrn
    obtain ⟨s,hs⟩ := dvd_add (Int.natCast_dvd.mpr hrt)
      (dvd_mul_of_dvd_right hdn (2*i))
    have es : (n:ℤ)*x-t*d = (r:ℤ)*((n:ℤ)*b-s*d) := by
      linear_combination (n:ℤ)*ha - (d:ℤ)*hs
    have hs0 : (n:ℤ)*b-s*d ≠ 0 := fun hz => hr (by rw [es,hz,mul_zero])
    have hu' : ((n:ℤ)*b-s*d).natAbs < k := by
      rw [← he,es,Int.natAbs_mul,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hs0) pr.one_lt
    have ht' : Odd n ∨ Odd s := by
      rcases ht with ht | ht
      · exact Or.inl ht
      · have h' : Odd ((r:ℤ)*s) := by
          rw [← hs]
          exact ht.add_even ⟨i*n,by ring⟩
        exact Or.inr (Int.odd_mul.mp h').2
    have hw := hk _ hu' b s ht' hs0 (Or.inr (hc.resolve_left hu)) rfl (hu'.trans h)
    apply (Ready.slide R _ _ (2*i)).mp
    rw [ha]
    apply R.2.2.2.2.2.1 r hro hrp
    exact (R.1 (show (r:ℤ) ≠ 0 from by have := pr.pos; omega) _ _).mpr hw

omit R in
lemma nearest {d : ℕ} (hd : Nat.Coprime d n) (x : ℤ) (hx : 0 < x) (hx' : x < d) :
    ∃ t : ℤ, Odd t ∧ ((n:ℤ)*x-t*d).natAbs < d ∧ (n:ℤ)*x-t*d ≠ 0 := by
  let v := (n:ℤ)*x
  have hdp : 0 < 2*(d:ℤ) := by omega
  have hh : ¬(d:ℤ) ∣ v := by
    intro he
    have hu := (Nat.isCoprime_iff_coprime.mpr hd).dvd_of_dvd_mul_left he
    exact (Int.not_lt.mpr (Int.le_of_dvd hx hu)) hx'
  have hz : v % (2*(d:ℤ)) ≠ 0 :=
    fun h => hh (dvd_trans (dvd_mul_left _ _) (Int.dvd_iff_emod_eq_zero.mpr h))
  have h1 := Int.emod_nonneg v hdp.ne'
  have h2 := Int.emod_lt_of_pos v hdp
  let t := 2*(v/(2*d))+1
  have he : (n:ℤ)*x-t*d = v % (2*(d:ℤ)) - d := by
    have h := Int.emod_add_ediv_mul v (2*d)
    dsimp [t,v] at *
    linarith
  refine ⟨t,⟨v/(2*d),rfl⟩,by omega,fun h => hh ⟨t,?_⟩⟩
  dsimp [v]
  linarith

omit R in
lemma large_prime (hn : n < 3*p) (hn0 : 2 < n) (hr : p < r) (hrn : r ∣ n) :
    n = r ∨ n = 2*r := by
  obtain ⟨j,hj⟩ := hrn
  have hj0 : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,mul_zero] at hj
    omega
  have hj1 : j < 3 := by
    by_contra! h
    nlinarith
  rcases (show j = 1 ∨ j = 2 by omega) with h | h <;> simp [hj,h,mul_comm]

lemma small_num (hp : 3 ≤ p) (hn : n < 3*p) (hn0 : 2 < n)
    {d : ℕ} (hd : Nat.Coprime d n) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    ∀ (_ih : ∀ e < d, Nat.Coprime e n → Full W e) (x : ℤ) (_hx : 0 < x) (_hx' : 2*x < d) (_ix : ∀ y : ℤ, y.natAbs < x.natAbs → W y d),
    W x d := by
  intro Full ih x hx hx' ix
  obtain ⟨t,ht,hb,hb'⟩ := nearest hd x hx (by omega)
  by_cases hall : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p
  · exact Ready.shorten R hp hn hn0 hd ih x t (Or.inr ht) hb hb' (Or.inr hall)
  push Not at hall
  obtain ⟨r,pr,hrn,hrp⟩ := hall
  have hcase := large_prime hn hn0 hrp hrn
  have help (j : ℕ) (hj : Odd j) (hj0 : j ≤ p) : Nat.Coprime j n := by
    have hh : Nat.Coprime j r := (pr.coprime_iff_not_dvd.mpr (by
      intro h
      have := Nat.le_of_dvd (show 0 < j by have := Nat.odd_iff.mp hj; omega) h
      omega)).symm
    rcases hcase with h | h
    · rwa [h]
    · rw [h]
      exact (Nat.coprime_two_right.mpr hj).mul_right hh
  by_cases h : 4*x ≤ d
  · have h1 : t*d < ((p:ℤ)+1)*d := by
      have h2 : (n:ℤ)*x < (p:ℤ)*d := by
        nlinarith [mul_lt_mul_of_pos_right (show (n:ℤ) < 3*p by omega) hx,
          mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ p by omega)]
      have h3 : (n:ℤ)*x-t*d > -(d:ℤ) := by omega
      linarith
    have hl : t < (p:ℤ)+1 := lt_of_mul_lt_mul_right h1 (by omega : (0:ℤ) ≤ d)
    have h2 : t*d > -(d:ℤ) := by
      have : 0 < (n:ℤ)*x := by positivity
      omega
    have h3 : -1 < t := lt_of_mul_lt_mul_right (by linarith : -1*(d:ℤ) < t*d)
      (by omega : (0:ℤ) ≤ d)
    have ho : Odd t.natAbs := by rw [Nat.odd_iff]; rw [Int.odd_iff] at ht; omega
    exact Ready.shorten R hp hn hn0 hd ih x t (Or.inr ht) hb hb' (Or.inl (help _ ho (by omega)))
  · have sc := R.2.2.2.2.2.2.1 3 (by decide) hp (help 3 (by decide) hp)
    apply (sc _ _).mp
    apply (Ready.slide R _ _ (-1)).mp
    apply ix
    norm_num
    omega

lemma descent (hp : 3 ≤ p) (hn : n < 3*p) (hn0 : 2 < n)
    (d : ℕ) (hd : Nat.Coprime d n) :
    let Full (W : ℤ → ℤ → Prop) (d : ℤ) := ∀ x, W x d
    Full W d := by
  intro Full
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd0 : 0 < d := by
      by_contra! h
      rw [show d = 0 by omega,Nat.coprime_zero_left] at hd
      omega
    rcases Nat.even_or_odd d with he | ho
    · have hn' := Nat.coprime_two_left.mp (hd.of_dvd_left (even_iff_two_dvd.mp he))
      obtain ⟨K,hk,hk',sc⟩ := R.2.2.2.2.2.2.2 hn'
      have h1 : d/2 ∣ d := ⟨2,by have := Nat.even_iff.mp he; omega⟩
      have f := Ready.full_dvd R (ih _ (show d/2 < d by omega) (hd.of_dvd_left h1)) sc hk hk'
      rwa [show (2:ℤ)*↑(d/2) = d by have := Nat.even_iff.mp he; omega] at f
    · intro x
      have ho' := Nat.odd_iff.mp ho
      generalize he : x.natAbs = j
      induction j using Nat.strong_induction_on generalizing x with
      | h j hj =>
        have help (a : ℤ) (ha : 0 ≤ a) (he : a.natAbs = j) : W a d := by
          by_cases ha0 : a = 0
          · rw [ha0]
            exact R.2.2.2.2.1 _
          by_cases hu : 2*a < d
          · apply Ready.small_num R hp hn hn0 hd ih _ (by omega) hu
            exact fun y hy => hj _ (hy.trans_eq he) y rfl
          · apply (Ready.slide R _ _ (-1)).mp
            exact hj _ (by norm_num; omega) _ rfl
        rcases le_total 0 x with h | h
        · exact help x h he
        · exact (Ready.reflect R _ _).mp (help (-x) (by omega) (by rw [Int.natAbs_neg,he]))

end Ready

/- Two blocks of p equal entries with h equal entries in reserve. -/
variable {h : ℕ}

lemma enter (hn : n = 2*p+h) (hp : 0 < p) {v : Fin n → ℚ}
    (hv : ∑ i, v i = 0) (A T : Finset (Fin n)) (ha : A.card = p)
    (ht : T.card = h) (hdis : Disjoint A T)
    {a d : ℤ} :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    ∀ (_hw : Wins n p q h a d) (c : ℚ) (_ha' : ∑ i ∈ A, v i = -(c*d)) (_ht' : ∀ i ∈ T, v i = -(c*a)),
    Can p q v := by
  intro Can Wins hw c ha' ht'
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  let B := (A ∪ T)ᶜ
  have hb : B.card = p := by
    unfold B
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdis, ha, ht]
    omega
  have hab : Disjoint A B :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp hj) (mem_union_left _ hi)
  have hb' : ∑ i ∈ B, v i = c*((d:ℚ)+h*a) := by
    have e := (A ∪ T).sum_compl_add_sum v
    rw [sum_union hdis,ha',sum_eq_card_nsmul ht',ht,nsmul_eq_mul,hv] at e
    unfold B
    linarith
  have he : ∑ i ∈ B, avg A v i = c*((d:ℚ)+h*a) :=
    (sum_congr rfl fun _ hi => if_neg (disjoint_left.mp hab.symm hi)).trans hb'
  apply can_step ha
  apply can_step hb
  apply hw (avg B (avg A v)) (c/p) A B _ ha hb hab
  · intro i hi
    rw [avgEq, if_neg (disjoint_left.mp hab hi), avgEq, if_pos hi, ha', ha]
    ring
  · intro i hi
    rw [avgEq, if_pos hi, he, hb]
    ring
  · intro i hi
    have hi1 : i ∉ A := fun hh => hi (mem_union_left _ hh)
    have hi2 : i ∉ B := fun hh => hi (mem_union_right _ hh)
    have hi3 : i ∈ T := (mem_union.mp (notMem_compl.mp hi2)).resolve_left hi1
    have hpq : (p:ℚ) ≠ 0 := by positivity
    rw [avgEq,if_neg hi2,avgEq,if_neg hi1,ht' i hi3]
    field_simp
  · rw [avg_sum (by omega : 0 < B.card), avg_sum (by omega : 0 < A.card), hv]

lemma zero :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    Wins n p q h 0 0 := by
  intro Can Wins v c A B _ _ _ _ hx hy hz
  have he : v = fun _ => 0 := by
    ext i
    by_cases hi : i ∈ A ∪ B
    · rcases mem_union.mp hi with h | h
      · simp [hx i h]
      · simp [hy i h]
    · simp [hz i hi]
  rw [he]

lemma win_hom :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    Hom (Wins n p q h) := by
  intro Can Hom Wins a ha x z
  have hq : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  constructor
  · intro w v c A B hv ha hb hd hx hy hz
    apply w v (c/a) A B hv ha hb hd
    · intro i hi
      rw [hx i hi]
      push_cast
      field_simp
    · intro i hi
      rw [hy i hi]
      push_cast
      field_simp
    · intro i hi
      rw [hz i hi]
      push_cast
      field_simp
  · intro w v c A B hv ha hb hd hx hy hz
    apply w v (c*a) A B hv ha hb hd
    · intro i hi
      rw [hx i hi]
      push_cast
      ring
    · intro i hi
      rw [hy i hi]
      push_cast
      ring
    · intro i hi
      rw [hz i hi]
      push_cast
      ring

lemma win_flip (x z : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    Wins n p q h x (-z-h*x) ↔ Wins n p q h x z := by
  intro Can Wins
  have act (x z : ℤ) (w : Wins n p q h x (-z-h*x)) : Wins n p q h x z := by
    intro v c A B hv ha hb hd hx hy hz
    apply w v c B A hv hb ha hd.symm
    · intro i hi
      rw [hy i hi]
      push_cast
      ring
    · intro i hi
      rw [hx i hi]
      push_cast
      ring
    · rw [union_comm]
      exact hz
  exact ⟨act _ _,fun hw => act _ _ (by rwa [show -(-z-h*x)-h*x = z by ring])⟩

lemma done (hn : n = 2*p+h) (hh : 2 ≤ h) (hhp : h < p) (op : Odd p) (hp : 3 ≤ p) (D : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    Wins n p q h 0 D := by
  intro Can Wins
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  intro v c B A hv hb ha hba hy hx hz0
  have hab := hba.symm
  simp only [Int.cast_zero, mul_zero, add_zero] at hx
  rw [union_comm] at hz0
  have hc : 1 < ((A ∪ B)ᶜ).card := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hab,ha,hb]
    omega
  obtain ⟨z,hz,_,_,_⟩ := one_lt_card.mp hc
  have hza : z ∉ A := fun h => mem_compl.mp hz (mem_union_left _ h)
  have hzb : z ∉ B := fun h => mem_compl.mp hz (mem_union_right _ h)
  have hz : v z = 0 := by simpa using hz0 z (mem_compl.mp hz)
  obtain ⟨k,hk⟩ := op
  obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq (s := A) (show k ≤ A.card by omega)
  obtain ⟨V,hw,hcw⟩ := exists_subset_card_eq (s := B) (show k ≤ B.card by omega)
  have hzn : z ∉ U ∪ V := by
    intro hh
    exact (mem_union.mp hh).elim (fun h => hza (hu h)) (fun h => hzb (hw h))
  let s := insert z (U ∪ V)
  obtain ⟨hcs, hvs⟩ := matching_set (Disjoint.mono hu hw hab)
    (fun i hi => hx i (hu hi)) (fun i hi => hy i (hw hi)) z hzn hz (by omega)
  have hs : s.card = p := by rw [hcs, hcu, hk]
  have h0 (i : Fin n) (hi : i ∈ s) : avg s v i = 0 := by
    rw [avgEq, if_pos hi, show ∑ j ∈ s, v j = 0 from hvs, zero_div]
  have hu' : A \ U ⊆ A := sdiff_subset
  have hw' : B \ V ⊆ B := sdiff_subset
  have hdis : Disjoint s ((A \ U) ∪ (B \ V)) := by
    rw [disjoint_left]
    intro i hi hi'
    rcases mem_insert.mp hi with rfl | hh
    · exact (mem_union.mp hi').elim (fun h => hza (hu' h)) (fun h => hzb (hw' h))
    rcases mem_union.mp hh with h | h <;> rcases mem_union.mp hi' with h' | h'
    · exact (mem_sdiff.mp h').2 h
    · exact disjoint_left.mp hab (hu h) (hw' h')
    · exact disjoint_left.mp hab (hu' h') (hw h)
    · exact (mem_sdiff.mp h').2 h
  have hA : (A \ U).card = p-k := by rw [card_sdiff_of_subset hu, ha, hcu]
  have hB : (B \ V).card = p-k := by rw [card_sdiff_of_subset hw, hb, hcw]
  obtain ⟨U',hu2,hcu2⟩ := exists_subset_card_eq (s := A \ U)
    (show k ≤ (A \ U).card by omega)
  obtain ⟨V',hw2,hcw2⟩ := exists_subset_card_eq (s := B \ V)
    (show k ≤ (B \ V).card by omega)
  have hd := Disjoint.mono (Subset.refl s) (union_subset_union hu2 hw2) hdis
  have hx' (i : Fin n) (hi : i ∈ U') : avg s v i = c * D :=
    (if_neg (disjoint_left.mp hd.symm (mem_union_left _ hi))).trans (hx i (hu' (hu2 hi)))
  have hy' (i : Fin n) (hi : i ∈ V') : avg s v i = -(c * D) :=
    (if_neg (disjoint_left.mp hd.symm (mem_union_right _ hi))).trans (hy i (hw' (hw2 hi)))
  have hzs : z ∈ s := mem_insert_self _ _
  obtain ⟨hcs', hvs'⟩ := matching_set
    (Disjoint.mono (Subset.trans hu2 hu') (Subset.trans hw2 hw') hab)
    hx' hy' z (disjoint_left.mp hd hzs) (h0 z hzs) (by omega)
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq (s := s.erase z) (show h ≤ _ by
    rw [card_erase_of_mem hzs]; omega)
  apply can_step hs
  apply enter hn (by omega) (v := avg s v) (by rw [avg_sum (by omega : 0 < s.card), hv])
    (insert z (U' ∪ V')) T (by omega) hcT _ zero 0
  · simpa using hvs'
  · intro a ha
    simpa using h0 a (mem_erase.mp (hT ha)).2
  · rw [disjoint_right]
    intro a ha hb
    obtain ⟨hne,hmem⟩ := mem_erase.mp (hT ha)
    exact disjoint_left.mp hd hmem ((mem_insert.mp hb).resolve_left hne)

lemma win_split (hn : n = 2*p+h) (op : Odd p) (hp : 0 < p)
    (a : ℕ) (ho : Odd a) (ha : a ≤ p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    ∃ c : ℤ, Aff (Shift (Wins n p q h) p) p a (n*c) := by
  intro Can Aff Shift Wins
  let t := (p-a)/2
  have he : p = 2*t+a := by
    have := Nat.odd_iff.mp ho
    have := Nat.odd_iff.mp op
    unfold t
    omega
  refine ⟨-(t:ℤ),?_⟩
  intro x d w v c A B hv hA hB hd hx hy hz
  obtain ⟨s,hs,hsu,hsum,_⟩ := variable_sum hA hB hd hx hy (show t ≤ p by omega)
  have hT : ((A ∪ B)ᶜ).card = h := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,hA,hB]
    omega
  apply enter hn hp hv s (A ∪ B)ᶜ hs hT (Disjoint.mono_left hsu disjoint_compl_right) w c
  · rw [hsum,hn,he]
    push_cast
    ring
  · intro i hi
    rw [hz _ (mem_compl.mp hi)]
    push_cast
    ring

lemma take_three {v : Fin n → ℚ} {A B E : Finset (Fin n)}
    (hab : Disjoint A B) (hae : Disjoint A E) (hbe : Disjoint B E)
    {x y z : ℚ} (hx : ∀ i ∈ A, v i = x) (hy : ∀ i ∈ B, v i = y)
    (hz : ∀ i ∈ E, v i = z)
    {i j k : ℕ} (hi : i ≤ A.card) (hj : j ≤ B.card) (hk : k ≤ E.card) :
    ∃ s A' B' E' : Finset (Fin n), s.card = i+j+k ∧
      (∑ l ∈ s, v l) = i*x+j*y+k*z ∧ Disjoint s (A' ∪ B' ∪ E') ∧
      A' ⊆ A ∧ B' ⊆ B ∧ E' ⊆ E ∧ A'.card = A.card-i ∧
      B'.card = B.card-j ∧ E'.card = E.card-k := by
  obtain ⟨u,hu,hcu⟩ := exists_subset_card_eq hi
  obtain ⟨w,hw,hcw⟩ := exists_subset_card_eq hj
  obtain ⟨t,ht,hct⟩ := exists_subset_card_eq hk
  have hd := Disjoint.mono hu hw hab
  have hd' := Disjoint.mono (union_subset_union hu hw) ht (disjoint_union_left.mpr ⟨hae,hbe⟩)
  refine ⟨u ∪ w ∪ t,A \ u,B \ w,E \ t,?_,?_,?_,sdiff_subset,sdiff_subset,sdiff_subset,
    by rw [card_sdiff_of_subset hu,hcu],by rw [card_sdiff_of_subset hw,hcw],
    by rw [card_sdiff_of_subset ht,hct]⟩
  · rw [card_union_of_disjoint hd',card_union_of_disjoint hd,hcu,hcw,hct]
  · rw [sum_union hd',sum_union hd,sum_eq_card_nsmul (fun l hl => hx l (hu hl)),
      sum_eq_card_nsmul (fun l hl => hy l (hw hl)),sum_eq_card_nsmul (fun l hl => hz l (ht hl)),
      hcu,hcw,hct,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  · rw [disjoint_union_left,disjoint_union_left]
    simp only [disjoint_union_right]
    exact ⟨⟨⟨⟨disjoint_sdiff_self_right,Disjoint.mono hu sdiff_subset hab⟩,Disjoint.mono hu sdiff_subset hae⟩,
      ⟨⟨Disjoint.mono hw sdiff_subset hab.symm,disjoint_sdiff_self_right⟩,Disjoint.mono hw sdiff_subset hbe⟩⟩,
      ⟨⟨Disjoint.mono ht sdiff_subset hae.symm,Disjoint.mono ht sdiff_subset hbe.symm⟩,
       disjoint_sdiff_self_right⟩⟩

variable {i j k l : ℕ}

lemma first_block (hn : n = 2*p+h) (hi : 2*i+k = p) (hk : k ≤ h)
    {v : Fin n → ℚ} {A B : Finset (Fin n)} (hA : A.card = p)
    (hB : B.card = p) (hd : Disjoint A B) {c : ℚ} {x z : ℤ}
    (hx : ∀ a ∈ A, v a = -(c*z)) (hy : ∀ a ∈ B, v a = c*((z:ℚ)+h*x))
    (hz : ∀ a ∉ A ∪ B, v a = -(p*c*x)) :
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    ∃ s A' B' E' : Finset (Fin n), s.card = p ∧
        (∑ a ∈ s, v a) = -(c*(key p h i k)*x) ∧ Disjoint s (A' ∪ B' ∪ E') ∧
        A' ⊆ A ∧ B' ⊆ B ∧ E' ⊆ (A ∪ B)ᶜ ∧ A'.card = p-i ∧
        B'.card = p-i ∧ E'.card = h-k := by
  intro key
  have keyEq (p h i k : ℕ) : key p h i k =
      (p:ℤ)*k-h*i := rfl
  have hc : ((A ∪ B)ᶜ).card = h := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,hA,hB]
    omega
  obtain ⟨he1,he2⟩ := disjoint_union_left.mp (show Disjoint (A ∪ B) (A ∪ B)ᶜ from disjoint_compl_right)
  obtain ⟨s,T,U,V,hs,he,hd',ha,hb,he',h1,h2,h3⟩ :=
    take_three hd he1 he2 hx hy (fun a ha => hz a (mem_compl.mp ha))
      (show i ≤ A.card by omega) (show i ≤ B.card by omega) (show k ≤ _ by omega)
  refine ⟨s,T,U,V,by omega,?_,hd',ha,hb,he',by omega,by omega,by omega⟩
  rw [he,keyEq]
  push_cast
  ring

lemma cross (hn : n = 2*p+h) (hp : 0 < p)
    (hi : 2*i+k = p) (hk : k ≤ h) (hu : i+h ≤ p) (x z : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    ∀ (_w : Wins n p q h z (key p h i k*x)),
    Wins n p q h x z := by
  intro Can Wins key w v c A B hv hA hB hd hx hy hz
  obtain ⟨s,U,V,D,hs,he,hd',ha,_,_,hc,_⟩ := first_block hn hi hk hA hB hd hx hy hz
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq (s := U) (show h ≤ U.card by omega)
  have ht : T ⊆ U ∪ V ∪ D := fun _ hi => mem_union_left _ (mem_union_left _ (hT hi))
  apply enter hn hp hv s T hs hcT (Disjoint.mono_right ht hd') w c
  · rw [he,Int.cast_mul,mul_assoc]
  · exact fun a ha' => hx a (ha (hT ha'))

lemma cross_more (hn : n = 2*p+h) (hp : 0 < p)
    (hi : 2*i+k = p) (hk : k < h) (hu : i+h ≤ p) (x z : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    ∀ (_w : Wins n p q h (p*z) ((((p:ℤ)-1)*key p h i k+(p:ℤ)^2)*x)),
    Wins n p q h x z := by
  intro Can Wins key w
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  intro v c A B hv hA hB hd hx hy hz
  obtain ⟨s,U,V,D,hs,he,hd',ha,_,he',hc,_,hc'⟩ :=
    first_block hn hi hk.le hA hB hd hx hy hz
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq (s := U) (show h ≤ U.card by omega)
  have ht : T ⊆ U ∪ V ∪ D := fun _ hi => mem_union_left _ (mem_union_left _ (hT hi))
  have hst := Disjoint.mono_right ht hd'
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < D.card by omega)
  have ha0 := mem_compl.mp (he' ha')
  have has : a ∉ s := disjoint_right.mp hd' (mem_union_right _ ha')
  obtain ⟨s',hs',hc''⟩ := exists_subset_card_eq (s := s) (show p-1 ≤ s.card by omega)
  have has' : a ∉ s' := fun hh => has (hs' hh)
  have hdis : Disjoint (insert a s') T := by
    rw [disjoint_insert_left]
    exact ⟨fun h => ha0 (mem_union_left _ (ha (hT h))),Disjoint.mono_left hs' hst⟩
  have hp' : (p:ℚ) ≠ 0 := by positivity
  apply can_step hs
  apply enter hn hp (v := avg s v) (by rw [avg_sum (by omega : 0 < s.card),hv]) (insert a s') T
    (by rw [card_insert_of_notMem has'];omega) hcT hdis w (c/p)
  · rw [sum_insert has',sum_eq_card_nsmul (fun b hb =>
      show avg s v b = (∑ j ∈ s, v j)/(s.card:ℚ) from if_pos (hs' hb)),
      nsmul_eq_mul,hc'',he,avgEq,if_neg has,hz a ha0,hs,Nat.cast_sub hp]
    unfold key
    push_cast
    field_simp
    ring
  · intro b hb
    rw [avgEq,if_neg (disjoint_right.mp hst hb),hx b (ha (hT hb))]
    push_cast
    field_simp

lemma win_aff (hn : n = 2*p+h) (hp : 0 < p) (h0 : h ≤ p)
    (hi : 2*i+k = p) (hk : k ≤ h) (hj : 2*j+1+l = p) (hl : k+l ≤ h) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    Aff (Wins n p q h) (key p h i k) p ((p:ℤ)^2*l-(p:ℤ)*h*j) := by
  intro Can Aff Wins key
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  intro x z w v c A B hv hA hB hd hx hy hz
  obtain ⟨s,U,V,D,hs,he,hd',ha,hb,he',hc,hc',hc''⟩ :=
    first_block hn hi hk hA hB hd hx hy hz
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq (s := s) (show h ≤ s.card by omega)
  have ht := Disjoint.mono_left hT hd'
  obtain ⟨he1,he2⟩ := disjoint_union_left.mp
    (show Disjoint (A ∪ B) (A ∪ B)ᶜ from disjoint_compl_right)
  obtain ⟨t,ht',hct,hsum⟩ := PairLeft.draw3 (Disjoint.mono ha hb hd) (Disjoint.mono ha he' he1)
    (Disjoint.mono hb he' he2) (fun a ha' => hx a (ha ha')) (fun a hb' => hy a (hb hb'))
    (fun a he'' => hz a (mem_compl.mp (he' he'')))
    (show j+1 ≤ U.card by omega) (show j ≤ V.card by omega) (show l ≤ D.card by omega)
  have hp' : (p:ℚ) ≠ 0 := by positivity
  apply can_step hs
  apply enter hn hp (v := avg s v) (by rw [avg_sum (by omega : 0 < s.card),hv]) t T
    (by omega) hcT (Disjoint.mono_left ht' ht.symm) w (c/p)
  · rw [sum_congr (s₁ := t) (s₂ := t) (f := avg s v) (g := v) rfl
      (fun a ha => if_neg (disjoint_right.mp hd' (ht' ha))),hsum]
    push_cast
    rw [show (p:ℚ) = 2*j+1+l by exact_mod_cast hj.symm]
    have hp'' : (2:ℚ)*j+1+l ≠ 0 := by positivity
    field_simp
    ring
  · intro a ha
    rw [avgEq,if_pos (hT ha),hs,he,Int.cast_mul]
    ring

lemma key_eq (hn : n = 2*p+h) (hi : 2*i+k = p) :
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    key p h i k = (p:ℤ)^2-n*i := by
  intro key
  have keyEq (p h i k : ℕ) : key p h i k =
      (p:ℤ)*k-h*i := rfl
  rw [keyEq,hn,← hi]
  push_cast
  ring

lemma pivot (hn : n = 2*p+h) (hp : 0 < p) (h0 : h ≤ p)
    (hi : 2*i+k = p) (hk : k ≤ h) (hj : 2*j+1 = p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Aff (W : ℤ → ℤ → Prop) (a b c : ℤ) : Prop :=
      ∀ x y, W (a*x) (b*y+c*x) → W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    ∃ c, Aff (Shift (Wins n p q h) p) (key p h i k) p ((n:ℤ)*c) := by
  intro Can Aff Shift Wins key
  refine ⟨(p:ℤ)*(i-j),?_⟩
  intro x y w
  apply win_aff hn hp h0 hi hk (l := 0) (j := j) (by omega) (by omega)
  unfold Shift at w
  convert w using 1
  rw [show key p h i k = (p:ℤ)^2-n*i from key_eq hn hi,hn,← hj]
  push_cast
  ring

lemma key_cop (hp : p.Prime) (hh : 0 < h) (hhp : h < p)
    (hi : 0 < i) (hip : i < p) :
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    IsCoprime (key p h i k) (p:ℤ) := by
  intro key
  have keyEq (p h i k : ℕ) : key p h i k =
      (p:ℤ)*k-h*i := rfl
  have hc : Nat.Coprime h p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hhp)).symm
  have hd : Nat.Coprime i p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hip)).symm
  have hc' := Nat.isCoprime_iff_coprime.mpr (hc.mul_left hd)
  rw [Nat.cast_mul] at hc'
  rw [keyEq,show (p:ℤ)*k-h*i = -(h*(i:ℤ))+k*p by ring]
  exact ((IsCoprime.neg_left_iff _ _).mpr hc').add_mul_right_left _

lemma key_ne (hp : p.Prime) (hc : IsCoprime K (p:ℤ)) : K ≠ 0 := by
  intro h
  rw [h,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_zero,Nat.coprime_zero_left] at hc
  exact hp.ne_one hc

lemma key_cop_n (hn : n = 2*p+h) (hi : 2*i+k = p)
    (hpn : Nat.Coprime p n) :
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    IsCoprime (key p h i k) (n:ℤ) := by
  intro key
  rw [show key p h i k = (p:ℤ)^2-n*i from key_eq hn hi,show (p:ℤ)^2-n*i = (p:ℤ)^2+ -(i:ℤ)*n by ring]
  exact (Nat.isCoprime_iff_coprime.mpr hpn).pow_left.add_mul_right_left _

lemma cross_inv (hn : n = 2*p+h) (hp : 0 < p)
    (hi : 2*i+k = p) (hk : k ≤ h) (hu : i+h ≤ p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Inv (W : ℤ → ℤ → Prop) (K : ℤ) : Prop :=
      ∀ x y, W y (K*x) ↔ W x y
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    ∀ (_hc : key p h i k ≠ 0),
    Inv (Wins n p q h) (key p h i k) := by
  intro Can Inv Wins key hc
  have w := involution (W := Wins n p q h) win_hom one_ne_zero hc
    (by intro x y w; rw [one_mul] at w; exact cross hn hp hi hk hu x y w)
  intro x y
  simpa only [one_mul] using w x y

lemma first_down (hn : n = 2*p+h) (hp : p.Prime) (op : Odd p)
    (hh : 3 ≤ h) (hhp : h < p) (hpn : p.Coprime n) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
    Down (Wins n p q h) ↑(h*n) ∧
        ∃ i k, 2*i+k = p ∧ k ≤ h ∧ i+h ≤ p ∧ (Odd n → 2 ∣ key p h i k) := by
  intro Can Down Wins key
  have hop := Nat.odd_iff.mp op
  let i := (p-h+1)/2
  let k := p-2*i
  have hi : 2*i+k = p := by unfold k i; omega
  have hk : k ≤ h := by unfold k i; omega
  have hu : i+h ≤ p := by unfold i; omega
  have h0 : key p h i k ≠ 0 := key_ne hp (key_cop (i := i) (k := k) hp (by omega : 0 < h) hhp
    (by unfold i; omega) (by omega))
  have h1 := cross_inv (q := q) hn hp.pos hi hk hu h0
  by_cases he : h+1 = p
  · have hi' : i = 1 := by unfold i; omega
    have hke : k < h := by omega
    let B := ((p:ℤ)-1)*key p h i k + (p:ℤ)^2
    have hb : B = p*key p h i k+n := by
      unfold B
      rw [show key p h i k = (p:ℤ)^2-n*i from key_eq hn hi,hi']
      ring
    have hb0 : B ≠ 0 := by
      apply key_ne hp
      rw [hb,add_comm,mul_comm (p:ℤ)]
      exact (Nat.isCoprime_iff_coprime.mpr hpn.symm).add_mul_right_left _
    have hf := extract_down (W := Wins n p q h) (H := h) (K := key p h i k) win_hom h1 h0 (by omega : (p:ℤ) ≠ 0) hb0
      (cross_more hn hp.pos hi hke hu) (win_flip (h := h))
    refine ⟨?_,i,k,hi,hk,hu,fun ho => ?_⟩
    · rw [hb,add_sub_cancel_left] at hf
      rwa [Nat.cast_mul]
    · have := Nat.odd_iff.mp ho
      omega
  · have h2 : 2*(i+1)+(k-2) = p := by unfold k i; omega
    have hu2 : i+1+h ≤ p := by unfold i; omega
    have h20 : key p h (i+1) (k-2) ≠ 0 := key_ne hp (key_cop (i := i+1) (k := k-2) hp (by omega : 0 < h) hhp
      (by omega) (by omega))
    have hdiff : key p h (i+1) (k-2) = key p h i k-n := by
      rw [show key p h i k = (p:ℤ)^2-n*i from key_eq hn hi,
        show key p h (i+1) (k-2) = (p:ℤ)^2-n*(↑(i+1:ℕ)) from key_eq hn h2]
      push_cast
      ring
    have hf := extract_down (W := Wins n p q h) (H := h) (K := key p h i k) win_hom h1 h0 one_ne_zero h20
      (by intro x y w; rw [one_mul] at w; exact cross hn hp.pos h2 (by omega) hu2 x y w) (win_flip (h := h))
    constructor
    · convert DownLaw.neg (W := Wins n p q h) hf using 1
      rw [Nat.cast_mul,hdiff]
      ring
    · by_cases ho : 2 ∣ key p h i k
      · exact ⟨i,k,hi,hk,hu,fun _ => ho⟩
      · refine ⟨i+1,k-2,h2,by omega,hu2,fun ho' => ?_⟩
        have := Nat.odd_iff.mp ho'
        omega

lemma to_ready (hn : n = 2*p+h) (hp : p.Prime) (op : Odd p)
    (hh : 3 ≤ h) (hhp : h < p) (hpn : p.Coprime n) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Hom (W : ℤ → ℤ → Prop) : Prop :=
      ∀ {a : ℤ}, a ≠ 0 → ∀ x y, W (a*x) (a*y) ↔ W x y
    let Down (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W x (y+t*x) ↔ W x y
    let Up (W : ℤ → ℤ → Prop) (t : ℤ) : Prop :=
      ∀ x y, W (x+t*y) y ↔ W x y
    let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
    let Scale (W : ℤ → ℤ → Prop) (a : ℤ) := ∀ x y, W (a*x) y ↔ W x y
    let Ready (p n : ℕ) (W : ℤ → ℤ → Prop) : Prop :=
      (Hom W) ∧
        (Down W n) ∧
        (Up W 1) ∧
        (∀ x y, W x (-y) ↔ W x y) ∧
        (∀ y, W 0 y) ∧
        (∀ a : ℕ, Odd a → a ≤ p → ∀ x y, W x (a*y) → W x y) ∧
        (∀ a : ℕ, Odd a → a ≤ p → a.Coprime n → Scale W a) ∧
        (Odd n → ∃ a : ℤ, a ≠ 0 ∧ 2 ∣ a ∧ Scale W a)
    let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = -(c*z)) →
        (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
        (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
    Ready p n (Shift (Wins n p q h) p) := by
  intro Can Hom Down Up Shift Scale Ready Wins
  let key (p h i k : ℕ) : ℤ := (p:ℤ)*k-h*i
  have keyEq (p h i k : ℕ) : key p h i k =
      (p:ℤ)*k-h*i := rfl
  have hph : p.Coprime h := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hhp)
  have hpn' := Nat.isCoprime_iff_coprime.mpr (hph.mul_right hpn)
  have hp0 : (p:ℤ) ≠ 0 := by omega
  obtain ⟨hd,i,k,hi,hk,hu,hodd⟩ := first_down (q := q) hn hp op hh hhp hpn
  have hi' : 0 < i := by omega
  have hc := key_cop (k := k) hp (by omega : 0 < h) hhp hi' (by omega)
  have h0 := key_ne hp hc
  have hv := cross_inv (q := q) hn hp.pos hi hk hu h0
  have h3 : 3 ≤ p := by omega
  apply prepare (W := Wins n p q h) (K := key p h i k) hn (by omega) hpn win_hom _ win_flip (done hn (by omega) hhp op h3)
    hv (key_eq hn hi) h0 hc (key_cop_n hn hi hpn) hodd _ (win_split hn op hp.pos)
  · obtain ⟨j,hj⟩ := op
    have hj' : 2*j+1 = p := hj.symm
    have hc' := key_cop (k := 1) hp (by omega : 0 < h) hhp (by omega : 0 < j) (by omega)
    have hs : IsCoprime (key p h j 1) (↑(h*n):ℤ) := by
      rw [Nat.cast_mul]
      refine IsCoprime.mul_right ?_ (key_cop_n hn hj' hpn)
      rw [keyEq,Nat.cast_one,mul_one,show (p:ℤ)-h*j = p+ -(j:ℤ)*h by ring]
      exact (Nat.isCoprime_iff_coprime.mpr hph).add_mul_right_left _
    have h11 := win_aff (q := q) hn hp.pos hhp.le hj' (by omega)
      (j := j) (l := 0) (by omega) (by omega)
    have h12 := win_aff (q := q) hn hp.pos hhp.le hj' (by omega)
      (j := j-1) (l := 2) (by omega) (by omega)
    apply increase_down (W := Wins n p q h) (T := h*n) (t := n) win_hom hv h0 hd (mul_ne_zero (by omega) (by omega))
      hs hpn' hc' (key_ne hp hc') hp0 h11
    intro x y hw
    apply h12 x y
    have he : (p:ℤ)^2*↑(2:ℕ) - (p:ℤ)*h*↑(j-1:ℕ) =
        (p:ℤ)^2*↑(0:ℕ) - (p:ℤ)*h*j + (p:ℤ)*n := by
      rw [Nat.cast_sub (show 1 ≤ j by omega),hn]
      push_cast
      ring
    rw [he]
    exact hw
  · obtain ⟨j,hj⟩ := op
    exact pivot hn hp.pos hhp.le hi hk hj.symm

open Outside

lemma from_profile {F : Finset ℕ} [∀ r : ↥F, Fact r.val.Prime]
    (hn : n = p+k) (hp : 0 < p) (hk : p ≤ k-1) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Row (F : Finset ℕ) := (r : ↥F) → ZMod r.val
    let Profile (k : ℕ) (F : Finset ℕ) := Fin k → Row F
    let Rest {n : ℕ} {k : ℕ} (e : Fin k ↪ Fin n) := (univ.image e)ᶜ
    let Stuck {k : ℕ} {F : Finset ℕ} (n p q : ℕ) (z : Profile k F) : Prop :=
      ∃ (v : Fin n → ℤ) (e : Fin k ↪ Fin n) (b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧ (∀ i ∈ Rest e, v i = b) ∧
        ∀ r : ↥F, ∃ c : ZMod r.val, c ≠ 0 ∧ ∀ i, (v (e i) : ZMod r.val) = c * z i r
    let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
    ∀ (_hr : Regular p F) {z : Profile k F} (_hw : Stuck n p q z) {i j : Fin k} (_hij : i ≠ j) (_he : ∀ r : ↥F, z i r ≠ z j r),
    ∃ (v : Fin n → ℤ) (A B : Finset (Fin n)) (b : ℤ), (∑ i, v i = 0) ∧ ¬ICan p q v ∧
        A.card = p ∧ B.card = p ∧ Disjoint A B ∧ (∀ a ∈ A, v a = b) ∧
        ∀ r : ↥F, (↑(∑ a ∈ B, v a) : ZMod r.val) ≠ p*(b:ZMod r.val) := by
  intro Can ICan Row Profile Rest Stuck Regular hr z hw i j hij he
  let base {k : ℕ} {F : Finset ℕ} (p : ℕ) (z : Profile k F) : Row F :=
    fun r => -(∑ i, z i r) * (p : ZMod r.val)⁻¹
  let reset {k : ℕ} {F : Finset ℕ} (p : ℕ) (s : Finset (Fin k)) (z : Profile k F) : Profile k F :=
    fun i => if i ∈ s then base p z else z i
  let Back {k : ℕ} {F : Finset ℕ} (p : ℕ) (i : Fin k) (z : Profile k F) : Profile k F :=
    Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r)
  have BackEq (p : ℕ) (i : Fin k) (z : Profile k F) : Back p i z =
      Function.update z i (fun r => z i r - ∑ j, z j r - (p : ZMod r.val) * z i r) := rfl
  obtain ⟨s,hs,hcs⟩ := exists_subset_card_eq (s := ({j} : Finset (Fin k))ᶜ)
    (show p ≤ _ by rw [card_compl,Fintype.card_fin,card_singleton];exact hk)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < s.card by omega)
  have hj : j ∉ s := fun h => mem_compl.mp (hs h) (mem_singleton_self _)
  have hjl : j ≠ l := by rintro rfl; contradiction
  have hs' : Stuck n p q (Back p l (reset p s (Back p i z))) :=
    Obstruction.back (Obstruction.reset (Obstruction.back hw hn hp hr i) hn hp hr hcs.le) hn hp hr l
  obtain ⟨v,e,b,hv,hno,hb,hc⟩ := hs'
  let E := (s.erase l).image e
  have hE : E.card = p-1 := by
    unfold E
    rw [card_image_of_injective _ e.injective,card_erase_of_mem hl,hcs]
  have hje : e j ∉ E := by
    intro hh
    obtain ⟨a,ha,heq⟩ := mem_image.mp hh
    exact hj (e.injective heq ▸ (mem_erase.mp ha).2)
  have hdis : Disjoint (Rest e) (insert (e j) E) := by
    apply disjoint_right.mpr
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact not_rest e j
    · obtain ⟨t,_,rfl⟩ := mem_image.mp ha
      exact not_rest e t
  refine ⟨v,Rest e,insert (e j) E,b,hv,hno,card_rest hn e,
    by rw [card_insert_of_notMem hje];omega,hdis,hb,?_⟩
  intro r h
  obtain ⟨c,hc,hv'⟩ := hc r
  have hb' : (b:ZMod r.val) = c*z i r := by
    have heq : (b:ZMod r.val) = c * base p (Back p l (reset p s (Back p i z))) r :=
      read_base hn hr hv hb hv'
    have hb0 (x : Profile k F) (a : Fin k) : base p (Back p a x) = x a := hit_back_base hr x a
    rw [heq, hb0]
    simp only [reset,if_pos hl,hb0]
  have hvj : (v (e j):ZMod r.val) = c*z j r := by
    rw [hv',BackEq,Function.update_of_ne hjl]
    simp only [reset,if_neg hj,Back,Function.update_of_ne hij.symm]
  have hE' (a) (ha : a ∈ E) : (v a:ZMod r.val) = b := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨htl,ht⟩ := mem_erase.mp ht
    have hb0 : base p (Back p i z) = z i := hit_back_base hr _ _
    rw [hv',BackEq,Function.update_of_ne htl]
    simp only [reset,if_pos ht,hb0,hb']
  rw [sum_insert hje,Int.cast_add,Int.cast_sum,sum_eq_card_nsmul hE',hE,nsmul_eq_mul,
    Nat.cast_sub hp,Nat.cast_one,hvj,hb'] at h
  apply he r
  apply mul_left_cancel₀ hc
  linear_combination -h

lemma integral (hn : n = 2*p+h) (hp : p.Prime) (op : Odd p)
    (hh : 3 ≤ h) (hhp : h < p) {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_hd : Diverse v),
    ICan p q v := by
  intro Can Diverse ICan hd
  let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
  let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
    ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
  let Shift (W : ℤ → ℤ → Prop) (P x y : ℤ) : Prop := W x (y+P*x)
  let Wins (n p q h : ℕ) (x z : ℤ) : Prop :=
    ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
      A.card = p → B.card = p → Disjoint A B →
      (∀ i ∈ A, v i = -(c*z)) →
      (∀ i ∈ B, v i = c*((z:ℚ)+h*x)) →
      (∀ i ∉ A ∪ B, v i = -(p*c*x)) → Can p q v
  have h3 : 3 ≤ p := by omega
  have hp' : ¬p ∣ n := between (by omega) (by omega) (by omega)
  have hpn := hp.coprime_iff_not_dvd.mpr hp'
  have he : n = p+(p+h) := by omega
  have hf : n.primeFactors.card ≤ p+h := by
    by_cases h : 3 ≤ n.primeFactors.card
    · have := room (by omega : 0 < n) h
      omega
    · omega
  have hr : Regular p n.primeFactors := by
    intro r
    have hpr := Nat.prime_of_mem_primeFactors r.property
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_iff_eq hpr.ne_one]
    exact fun h => hp' (h.symm ▸ Nat.dvd_of_mem_primeFactors r.property)
  have hs : Separates n.primeFactors v univ := by
    intro r
    obtain ⟨a,b,ha⟩ := hd r.val r.property
    exact ⟨a,mem_univ _,b,mem_univ _,ha⟩
  let : ∀ r : ↥n.primeFactors, Fact r.val.Prime :=
    fun r => ⟨Nat.prime_of_mem_primeFactors r.property⟩
  by_contra hno
  obtain ⟨z,hz,hc⟩ := start he hp.pos (by omega) hf hr hv hs hno
  obtain ⟨w,i,j,hw,hij,hg⟩ := ready_pair hz he hp.two_le (by omega) hr (Subset.refl _) hc
  obtain ⟨u,A,B,b,hu,hnu,ha,hb,hab,ha',hB⟩ := from_profile he hp.pos (by omega) hr hw hij hg
  let d := (p:ℤ)*b-∑ a ∈ B, u a
  have hcop : Nat.Coprime d.natAbs n := by
    by_contra hh'
    obtain ⟨r,pr,hd',hr'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    have h0 : (d:ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hd')
    unfold d at h0
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at h0
    exact hB ⟨r,Nat.mem_primeFactors.mpr ⟨pr,hr',by omega⟩⟩ (sub_eq_zero.mp h0).symm
  have R := to_ready (q := q) hn hp op hh hhp hpn
  have hsolve := Ready.descent (W := Shift (Wins n p q h) p) R h3 (by omega) (by omega) d.natAbs hcop
  rw [Int.natCast_natAbs] at hsolve
  have hh' : Shift (Wins n p q h) p (-b) d := by
    rcases le_total 0 d with hh' | hh'
    · rw [abs_of_nonneg hh'] at hsolve
      exact hsolve _
    · rw [abs_of_nonpos hh'] at hsolve
      exact (R.2.2.2.1 _ _).mp (hsolve _)
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq (s := A) (show h ≤ A.card by omega)
  apply hnu
  apply enter hn hp.pos (v := fun i => (u i:ℚ)) _ B T hb hcT
    (Disjoint.mono_right hT hab.symm) hh' 1
  · rw [← Int.cast_sum]
    unfold d
    push_cast
    ring
  · intro a ha
    simp [ha' _ (hT ha)]
  · rw [← Int.cast_sum,hu,Int.cast_zero]

end Line

/- When n = 2q a preliminary q-move may be necessary. -/
lemma balanced (hn : n = 2*q) (hq : 2 ≤ q) {v : Fin n → ℤ}
    (hv : ∑ i, v i = 0) :
    let Both {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n)) :=
      ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod 2) ≠ v j
    ∀ (_h : Both v univ),
    ∃ s : Finset (Fin n), s.card = q ∧ Both v s ∧ Both v sᶜ := by
  intro Both h
  obtain ⟨a,_,b,_,hab⟩ := h
  have hne : a ≠ b := fun e => hab (by rw [e])
  let E := ({a,b} : Finset (Fin n))ᶜ
  have hc : E.card = n-2 := by unfold E; rw [card_compl,Fintype.card_fin]; simp [hne]
  have he : Both v E := by
    by_contra h
    unfold Both at h
    push Not at h
    obtain ⟨c,hc'⟩ := card_pos.mp (by omega : 0 < E.card)
    have hs : ∑ i ∈ E, (v i:ZMod 2) = 0 := by
      rw [sum_eq_card_nsmul (fun i hi => h i hi c hc'),nsmul_eq_mul,
        (ZMod.natCast_eq_zero_iff E.card 2).mpr (by omega),zero_mul]
    have h1 := congrArg (Int.cast : ℤ → ZMod 2)
      ((({a,b} : Finset (Fin n)).sum_compl_add_sum v).trans hv)
    rw [Int.cast_add,Int.cast_zero,Int.cast_sum,hs,zero_add,sum_pair hne,Int.cast_add] at h1
    apply hab
    have h2 : (2:ZMod 2) = 0 := by decide
    linear_combination h1 - (v b:ZMod 2)*h2
  obtain ⟨c,hc1,d,hd,hcd⟩ := he
  have hne' : c ≠ d := fun h => hcd (by rw [h])
  have hsub : ({c,d} : Finset (Fin n)) ⊆ E :=
    insert_subset hc1 (singleton_subset_iff.mpr hd)
  obtain ⟨s,hs,hs',hcs⟩ := exists_subsuperset_card_eq hsub
    (show ({c,d} : Finset (Fin n)).card ≤ q by simp [hne',hq]) (by omega)
  refine ⟨s,hcs,⟨c,hs (by simp),d,hs (by simp),hcd⟩,a,?_,b,?_,hab⟩
  · exact mem_compl.mpr fun ha => mem_compl.mp (hs' ha) (by simp)
  · exact mem_compl.mpr fun hb => mem_compl.mp (hs' hb) (by simp)

lemma half_sum (hn : n = 2*q) (hq : q.Prime) {v : Fin n → ℤ}
    (hv : ∑ i, v i = 0) {b : ZMod q} (hb : ∀ i, (v i:ZMod q) = b) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Both {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n)) :=
      ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod 2) ≠ v j
    ∀ (_win : ∀ w : Fin n → ℤ, (∑ i, w i = 0) → Diverse w → ICan p q w) (_hno : ¬ICan p q v) {s : Finset (Fin n)} (_hs : s.card = q) (_hs' : Both v sᶜ),
    ∃ u : ℤ, (∑ i ∈ s, v i) = q*u ∧ (u:ZMod q) = b := by
  intro Can Diverse ICan Both win hno s hs hs'
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  have hsum : (q:ℤ) ∣ ∑ i ∈ s, v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum,
      sum_eq_card_nsmul (fun i _ => hb i),nsmul_eq_mul,hs,ZMod.natCast_self,zero_mul]
  obtain ⟨u,hu⟩ := hsum
  refine ⟨u,hu,?_⟩
  by_contra hne
  let w := fun i => if i ∈ s then u else v i
  have he : act s v = fun i => q*w i := by
    ext i
    rw [actEq,hu,hs]
    simp [w,mul_ite]
  have hw : ∑ i, w i = 0 := by
    have h : ∑ i, act s v i = 0 := act_sum s hv
    rw [he,← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (by have := hq.pos; omega)
  have hd : Diverse w := by
    obtain ⟨a,ha,c,hc,hac⟩ := hs'
    intro r hr
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hh := Nat.dvd_of_mem_primeFactors hr
    rw [hn,hpr.dvd_mul] at hh
    rcases hh with h | h
    · obtain rfl := (Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hpr.ne_one
      exact ⟨a,c,by simpa [w,mem_compl.mp ha,mem_compl.mp hc] using hac⟩
    · obtain rfl := (Nat.dvd_prime hq).mp h |>.resolve_left hpr.ne_one
      obtain ⟨i,hi⟩ := card_pos.mp (hs.symm ▸ hq.pos : 0 < s.card)
      refine ⟨i,a,?_⟩
      simpa [w,hi,mem_compl.mp ha,hb a] using hne
  apply hno
  apply Outside.act_can_q hq.pos hs
  change ICan p q (act s v)
  rw [he]
  simpa [ICan] using scale_can (q:ℚ) (win w hw hd)

lemma full_double (hn : n = 2*q) (hq : q.Prime) (oq : Odd q)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    (hprim : univ.gcd (fun i => (v i).natAbs) = 1) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
      ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Both {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n)) :=
      ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod 2) ≠ v j
    ∀ (_h2 : Both v univ) (_win : ∀ w : Fin n → ℤ, (∑ i, w i = 0) → Diverse w → ICan p q w),
    ICan p q v := by
  intro Can Diverse ICan Both h2 win
  have hq2 := hq.two_le
  let : Fact q.Prime := ⟨hq⟩
  by_contra hno
  have hh : ¬ Diverse v := fun h => hno (win v hv h)
  unfold Diverse at hh
  push Not at hh
  obtain ⟨r,hr,h⟩ := hh
  have hpr := Nat.prime_of_mem_primeFactors hr
  have hd := Nat.dvd_of_mem_primeFactors hr
  have hrq : r = q := by
    apply Or.resolve_left ((Nat.dvd_prime hq).mp ?_) hpr.ne_one
    rw [hn,hpr.dvd_mul] at hd
    rcases hd with hd | hd
    · have he := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hpr.ne_one
      subst r
      obtain ⟨a,_,b,_,ha⟩ := h2
      exact (ha (h a b)).elim
    · exact hd
  subst r
  let o : Fin n := ⟨0,by omega⟩
  let b : ZMod q := v o
  have hb : ∀ i, (v i : ZMod q) = b := fun i => h i o
  have hb' : b ≠ 0 := by
    intro h0
    apply hq.not_dvd_one
    rw [← hprim]
    apply Finset.dvd_gcd
    intro i _
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,hb,h0]
  obtain ⟨s,hs,hs1,hs2⟩ := balanced hn hq2 hv h2
  have hc : sᶜ.card = q := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨u,hu,hu'⟩ := half_sum hn hq hv hb win hno hs hs2
  obtain ⟨w,hw,hw'⟩ := half_sum hn hq hv hb win hno hc (by rwa [compl_compl])
  have hs' := s.sum_compl_add_sum v
  rw [hu,hw,hv,← mul_add] at hs'
  have he := congrArg (Int.cast : ℤ → ZMod q)
    ((mul_eq_zero.mp hs').resolve_left (by omega))
  rw [Int.cast_add,hw',hu',Int.cast_zero,←two_mul] at he
  have h20 : (2:ZMod q) ≠ 0 := by
    have hq3 := Nat.odd_iff.mp oq
    have hh := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q)
    simpa using (show ((2:ℕ):ZMod q) ≠ 0 from mt (ZMod.natCast_eq_zero_iff 2 q).mp hh)
  exact mul_ne_zero h20 hb' he

theorem between_two_and_three (hn : 2*p < n) (hu : n < 3*p)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (hpq : p < q) (x : Fin n → ℚ) (hx : Admissible p q x) : Mixable p q x := by
  let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
    Relation.ReflTransGen (Step p q) x (fun _ => 0)
  let Diverse {n : ℕ} (v : Fin n → ℤ) : Prop :=
    ∀ r ∈ n.primeFactors, ∃ i j, (v i : ZMod r) ≠ v j
  let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
  let Both {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n)) :=
    ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod 2) ≠ v j
  by_cases h1 : n = 2*p+1
  · exact at_two_p_add_one h1 hp hq op hpq x hx
  by_cases h2 : n = 2*p+2
  · exact at_two_p_add_two h2 hp hq op oq hpq x hx
  by_cases hq' : n = q
  · exact mix_arity (Or.inr hq')
  have hn0 : 0 < n := by omega
  by_cases hconst : ∀ i j, x i = x j
  · exact mix_constant hn0 hconst
  obtain ⟨v,hv⟩ := shape_exists x hconst
  have win (w : Fin n → ℤ) (hw : ∑ i, w i = 0) (hd : Diverse w) : ICan p q w :=
    Line.integral (h := n-2*p) (by omega) hp op (by omega) (by omega) hw hd
  have hvz := shape_sum hn0 hv
  apply mix_shape hp.pos hq.pos hv
  by_cases he : n = 2*q
  · apply full_double he hq oq hvz hv.1 _ win
    by_contra! hh
    have h0 : 2 ∣ G v := by
      apply Finset.dvd_gcd
      intro ij _
      rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      exact sub_eq_zero.mpr (hh ij.1 (mem_univ _) ij.2 (mem_univ _))
    have h := (hx.resolve_left hconst) v hv 2 Nat.prime_two h0
    have := Nat.odd_iff.mp op
    have := hp.two_le
    omega
  · have hp' : ¬p ∣ n := between (by omega) hu (by omega)
    have hq'' : ¬q ∣ n := by
      by_cases hh : q < n
      · exact between hh (by omega) he
      · exact Nat.not_dvd_of_pos_of_lt hn0 (by omega)
    exact win v hvz (diverse_of_adm hp' hq'' hv (hx.resolve_left hconst))

/- In dimension 3p the block sums are proportional to x, y, -x-y.
   The two congruence classes of p modulo 3 give constructions for a
   simultaneous translation of x and y by x-y. Cycling the blocks
   then reduces the absolute difference. -/
namespace Triple

variable {x y : ℤ}

lemma swap :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_w : Win n p q y x),
    Win n p q x y := by
  intro Can Win w
  exact fun v c A B hv ha hb hd h1 h2 => w v c B A hv hb ha hd.symm h2 h1

lemma neg :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_w : Win n p q (-x) (-y)),
    Win n p q x y := by
  intro Can Win w v c A B hv ha hb hd h1 h2
  exact w v (-c) A B hv ha hb hd (by simpa using h1) (by simpa using h2)

lemma last (hn : n = 3*p) {v : Fin n → ℚ} {c : ℚ} {A B : Finset (Fin n)}
    (hv : ∑ i, v i = 0) (ha : A.card = p) (hb : B.card = p) (hd : Disjoint A B)
    (h1 : (∑ i ∈ A, v i) = c*x) (h2 : (∑ i ∈ B, v i) = c*y) :
    ((A ∪ B)ᶜ).card = p ∧ Disjoint A (A ∪ B)ᶜ ∧ Disjoint B (A ∪ B)ᶜ ∧
    ∑ i ∈ (A ∪ B)ᶜ, v i = c*(-(x:ℚ)-y) := by
  obtain ⟨ha',hb'⟩ := disjoint_union_left.mp (show Disjoint (A ∪ B) (A ∪ B)ᶜ from disjoint_compl_right)
  refine ⟨?_,ha',hb',?_⟩
  · rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,ha,hb]
    omega
  · have h := (A ∪ B).sum_compl_add_sum v
    rw [hv,sum_union hd,h1,h2] at h
    linarith

lemma cycle (hn : n = 3*p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_w : Win n p q y (-x-y)),
    Win n p q x y := by
  intro Can Win w v c A B hv ha hb hd h1 h2
  obtain ⟨he,_,hbe,h3⟩ := last hn hv ha hb hd h1 h2
  apply w v c B (A ∪ B)ᶜ hv hb he hbe h2
  simpa using h3

lemma avg_three (hn : n = 3*p) (hp : 0 < p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_hw : ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∀ i ∈ A, v i = c*x) → (∀ i ∈ B, v i = c*y) →
        (∀ i ∈ (A ∪ B)ᶜ, v i = c*(-(x:ℚ)-y)) → Can p q v),
    Win n p q x y := by
  intro Can Win hw
  let avg {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) :=
    if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i
  have avgEq (s : Finset (Fin n)) (x : Fin n → ℚ) (i : Fin n) : avg s x i =
      if i ∈ s then (∑ j ∈ s, x j) / (s.card : ℚ) else x i := rfl
  intro v c A B hv ha hb hd h1 h2
  let E := (A ∪ B)ᶜ
  obtain ⟨he,hae,hbe,h3⟩ := last hn hv ha hb hd h1 h2
  have h4 : ∑ i ∈ B, avg A v i = c*y :=
    (sum_congr rfl fun i hi => if_neg (disjoint_right.mp hd hi)).trans h2
  have h5 : ∑ i ∈ E, avg B (avg A v) i = c*(-(x:ℚ)-y) := by
    refine (sum_congr (s₁ := E) (s₂ := E) (g := v) rfl ?_).trans h3
    intro i hi
    rw [avgEq,if_neg (disjoint_right.mp hbe hi),avgEq,if_neg (disjoint_right.mp hae hi)]
  apply can_step ha
  apply can_step hb
  apply can_step he
  apply hw (avg E (avg B (avg A v))) (c/p) A B _ ha hb hd
  · intro i hi
    rw [avgEq,if_neg (disjoint_left.mp hae hi),avgEq,if_neg (disjoint_left.mp hd hi),
      avgEq,if_pos hi,ha,h1]
    ring
  · intro i hi
    rw [avgEq,if_neg (disjoint_left.mp hbe hi),avgEq,if_pos hi,hb,h4]
    ring
  · intro i hi
    change E.card = p at he
    change i ∈ E at hi
    rw [avgEq,if_pos hi,he,h5]
    ring
  · rw [avg_sum (by omega : 0 < ((A ∪ B)ᶜ).card),avg_sum (by omega : 0 < B.card),
      avg_sum (by omega : 0 < A.card),hv]

lemma zero (hn : n = 3*p) (hp : 0 < p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    Win n p q 0 0 := by
  intro Can Win
  apply avg_three hn hp
  intro v c A B _ _ _ _ hx hy hz
  have h : v = fun _ => 0 := by
    ext i
    by_cases hi : i ∈ A ∪ B
    · rcases mem_union.mp hi with h | h
      · simp [hx _ h]
      · simp [hy _ h]
    · simp [hz i (mem_compl.mpr hi)]
  rw [h]

lemma form (hn : n = 3*p) (hp : 0 < p) {i j k l m r : ℕ}
    (h1 : i+j+k = p) (h2 : l+m+r = p)
    (hi : i+l ≤ p) (hj : j+m ≤ p) (hk : k+r ≤ p) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_w : Win n p q (i*x+j*y+k*(-x-y)) (l*x+m*y+r*(-x-y))),
    Win n p q x y := by
  intro Can Win w
  apply avg_three hn hp
  intro v c A B hv ha hb hd hx hy hz
  obtain ⟨hae,hbe⟩ := disjoint_union_left.mp (show Disjoint (A ∪ B) (A ∪ B)ᶜ from disjoint_compl_right)
  have he : ((A ∪ B)ᶜ).card = p := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,ha,hb]
    omega
  obtain ⟨s,U,V,D,hs,hs',hd',hu,hv',hd'',hc,hc',hc''⟩ :=
    Line.take_three hd hae hbe hx hy hz (show i ≤ _ by omega)
      (show j ≤ _ by omega) (show k ≤ _ by omega)
  obtain ⟨t,ht,hct,ht'⟩ := PairLeft.draw3 (Disjoint.mono hu hv' hd)
    (Disjoint.mono hu hd'' hae) (Disjoint.mono hv' hd'' hbe)
    (fun a hu' => hx a (hu hu')) (fun a hw => hy a (hv' hw))
    (fun a hw => hz a (hd'' hw))
    (show l ≤ _ by omega) (show m ≤ _ by omega) (show r ≤ _ by omega)
  apply w v c s t hv (hs.trans h1) (hct.trans h2) (Disjoint.mono_right ht hd')
  · rw [hs']
    push_cast
    ring
  · rw [ht']
    push_cast
    ring

lemma three (hn : n = 3*p) (hp : p = 3) (x y : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    Win n p q x y := by
  intro Can Win
  have hp' : 0 < p := by omega
  apply form hn hp' (i := 1) (j := 1) (k := 1) (l := 1) (m := 1) (r := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  convert (zero (q := q) hn hp') using 1
  push_cast
  ring_nf

lemma done (hn : n = 3*p) (hp : 3 ≤ p) (op : Odd p) (x : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    Win n p q x 0 := by
  intro Can Win
  obtain ⟨t,ht⟩ := op
  apply form hn (by omega) (i := t) (j := 1) (k := t) (l := t) (m := 1) (r := t)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  convert (zero (q := q) hn (by omega)) using 1
  push_cast
  ring_nf

lemma plus (hn : n = 3*p) (hp : p.Prime) (op : Odd p) (h3 : 3 < p)
    (x y : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_w : Win n p q (x+(x-y)) (y+(x-y))),
    Win n p q x y := by
  intro Can Win w
  have ht : ¬3 ∣ p := fun hd => h3.ne (((Nat.dvd_prime hp).mp hd).resolve_left (by decide))
  have h0 := Nat.odd_iff.mp op
  by_cases h : p % 3 = 1
  · let a := p/3
    have ha : 2 ≤ a := by unfold a; omega
    have he : 3*a+1 = p := by unfold a; omega
    apply form hn hp.pos (i := a+2) (j := a-1) (k := a) (l := a+1) (m := a) (r := a)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    convert w using 1 <;> push_cast [show 1 ≤ a by omega] <;> ring
  · let a := p/3+1
    have ha : 2 ≤ a := by unfold a; omega
    have he : 3*a = p+1 := by unfold a; omega
    apply form hn hp.pos (i := a-2) (j := a+1) (k := a) (l := a-1) (m := a) (r := a)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    apply neg
    convert w using 1 <;> push_cast [ha,show 1 ≤ a by omega] <;> ring

lemma move (hn : n = 3*p) (hp : p.Prime) (op : Odd p) (h3 : 3 < p)
    (x y i : ℤ) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    ∀ (_w : Win n p q (x+i*(x-y)) (y+i*(x-y))),
    Win n p q x y := by
  intro Can Win w
  have aux (x y : ℤ) (m : ℕ) (hw : Win n p q (x+m*(x-y)) (y+m*(x-y))) :
      Win n p q x y := by
    induction m with
    | zero => simpa using hw
    | succ m ih =>
      apply ih
      apply plus hn hp op h3
      convert hw using 1 <;> push_cast <;> ring
  by_cases hi : 0 ≤ i
  · exact aux x y i.toNat (by rwa [Int.toNat_of_nonneg hi])
  · apply swap
    apply aux _ _ (-i).toNat
    rw [Int.toNat_of_nonneg (by omega)]
    apply swap
    convert w using 1 <;> ring

lemma descend (hn : n = 3*p) (hp : p.Prime) (op : Odd p) (h3 : 3 < p)
    (x y : ℤ) (h : ¬(3:ℤ) ∣ x-y) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let Win (n p q : ℕ) (x y : ℤ) : Prop :=
      ∀ (v : Fin n → ℚ) (c : ℚ) (A B : Finset (Fin n)), (∑ i, v i = 0) →
        A.card = p → B.card = p → Disjoint A B →
        (∑ i ∈ A, v i) = c*x → (∑ i ∈ B, v i) = c*y → Can p q v
    Win n p q x y := by
  intro Can Win
  generalize he : (x-y).natAbs = d
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    have aux (x y : ℤ) (hd : 0 < x-y) (hh : ¬(3:ℤ) ∣ x-y) (he : (x-y).natAbs = d) :
        Win n p q x y := by
      let a := x-y
      let i := -(y/a)
      have h0 : 0 < a := hd
      have hs : y+i*a = y%a := by
        dsimp [i]
        linarith [Int.emod_add_ediv_mul y a]
      have hm := Int.emod_nonneg y h0.ne'
      have hu := Int.emod_lt_of_pos y h0
      by_cases hz : y%a = 0
      · apply move hn hp op h3 _ _ i
        rw [show y+i*(x-y) = 0 from hs.trans hz]
        exact done hn h3.le op _
      have hm' : 0 < y%a := by omega
      let X := x+(i-1)*a
      let Y := y+(i-1)*a
      have hX : X-Y = a := by dsimp [X,Y,a];ring
      have hY : -a < Y ∧ Y < 0 := by dsimp [Y];constructor <;> linarith
      have he' : a.natAbs = d := he
      have h' : ¬(3:ℤ) ∣ a := hh
      apply move hn hp op h3 x y (i-1)
      change Win n p q X Y
      by_cases hsmall : (Y-(-X-Y)).natAbs < d
      · apply cycle hn
        apply ih _ hsmall _ _ _ rfl
        omega
      · apply cycle hn
        apply cycle hn
        rw [show -Y-(-X-Y) = X by ring]
        apply ih ((-X-Y-X).natAbs) (by omega) _ _ _ rfl
        omega
    rcases lt_trichotomy 0 (x-y) with hxy|hxy|hxy
    · exact aux x y hxy h he
    · exact (h (by rw [←hxy];simp)).elim
    · exact swap (aux y x (by omega) (by omega) (by omega))

lemma at_nine (hn : n = 3*p) (hp : p = 3) {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ICan p q v := by
  intro Can ICan
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show p ≤ _ by simp;omega)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (s := Aᶜ) (show p ≤ _ by
    rw [card_compl,Fintype.card_fin];omega)
  apply three hn hp (∑ i ∈ A, v i) (∑ i ∈ B, v i) (v := fun i => (v i:ℚ)) 1 A B _
    ha hb (Disjoint.mono_right hB disjoint_compl_right)
  · simp
  · simp
  · rw [← Int.cast_sum,hv,Int.cast_zero]

open Outside

lemma integral (hn : n = 3*p) (hp : p.Prime) (op : Odd p) (h3 : 3 < p)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
      ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
    ∀ (_hs : Separates {3} v univ),
    ICan p q v := by
  intro Can ICan Separates hs
  let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
  have he : n = p+2*p := by omega
  have hf : ({3} : Finset ℕ) ⊆ n.primeFactors := by
    rw [singleton_subset_iff]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,⟨p,hn⟩,by omega⟩
  have hr : Regular p {3} := by
    intro r
    have hpr := Nat.prime_of_mem_primeFactors (hf r.property)
    have : r.val = 3 := mem_singleton.mp r.property
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_iff_eq hpr.ne_one]
    omega
  let : ∀ r : ↥({3} : Finset ℕ), Fact r.val.Prime :=
    fun r => ⟨Nat.prime_of_mem_primeFactors (hf r.property)⟩
  by_contra hno
  obtain ⟨z,hz,hc⟩ := start he hp.pos (by omega) (by rw [card_singleton]; omega)
    hr hv hs hno
  obtain ⟨w,i,j,hw,hij,hg⟩ := ready_pair hz he hp.two_le (by omega) hr hf hc
  obtain ⟨u,A,B,b,hu,hnu,ha,hb,hab,ha',hB⟩ := Line.from_profile he hp.pos (by omega) hr hw hij hg
  have hh : ¬(3:ℤ) ∣ (p:ℤ)*b-∑ a ∈ B, u a := by
    intro d
    have h0 : (↑((p:ℤ)*b-∑ a ∈ B, u a) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by simpa using d)
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at h0
    exact hB ⟨3,mem_singleton_self _⟩ (sub_eq_zero.mp h0).symm
  apply hnu
  apply descend hn hp op h3 _ _ hh (v := fun i => (u i:ℚ)) 1 A B _ ha hb hab
  · rw [← Int.cast_sum,sum_eq_card_nsmul ha',ha,nsmul_eq_mul,one_mul]
  · simp
  · rw [← Int.cast_sum,hu,Int.cast_zero]

end Triple

theorem at_three_p (hn : n = 3*p) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (hpq : p < q) (x : Fin n → ℚ) (hx : Admissible p q x) :
    Mixable p q x := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hn0 : 0 < n := by omega
  by_cases hconst : ∀ i j, x i = x j
  · exact mix_constant hn0 hconst
  obtain ⟨v,hv⟩ := shape_exists x hconst
  apply mix_shape hp.pos hq.pos hv
  by_cases he : p = 3
  · exact Triple.at_nine hn he (shape_sum hn0 hv)
  apply Triple.integral hn hp op (by omega) (shape_sum hn0 hv)
  intro r
  have hr : r.val = 3 := mem_singleton.mp r.property
  by_contra! hh
  have h0 : r.val ∣ G v := by
    apply Finset.dvd_gcd
    intro ij _
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
    exact sub_eq_zero.mpr (hh ij.1 (mem_univ _) ij.2 (mem_univ _))
  have h := (hx.resolve_left hconst) v hv r.val (by rw [hr];exact Nat.prime_three) h0
  omega

/- Bounds on the lengths of runs needed for a specific admissible input.
   The list in a schedule records exactly the sizes of its effective steps. -/
namespace Runs

lemma next_step {v : Fin n → ℤ} {L : List ℕ} (s : Finset (Fin n))
    (hs : s.card = p ∨ s.card = q) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    ∀ (_hl : live s v) (_h : Schedule p q (act s v) L),
    Schedule p q v (s.card :: L) := by
  intro act live Schedule hl h
  change ∃ u : Finset (Fin n), u.card = s.card ∧ (u.card = p ∨ u.card = q) ∧
    live u v ∧ Schedule p q (act u v) L
  exact ⟨s,rfl,hs,hl,h⟩

lemma exists_schedule {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    ∀ (_h : Ends p q v),
    ∃ L, Schedule p q v L := by
  intro act live Ends Schedule h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl⟩
  | @head v u step _ ih =>
    obtain ⟨s,hs,hl,rfl⟩ := step
    obtain ⟨L,hL⟩ := ih
    exact ⟨_,next_step s hs hl hL⟩

lemma scale_succ {k t : ℕ} (h : t ≠ 0) :
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    scale k (t+1) = k * scale k t := by
  intro scale
  have scaleEq (k t : ℕ) : scale k t =
      if t = 0 then 1 else (k-1)*k^(t-1) := rfl
  rw [scaleEq, if_neg (by omega),scaleEq,if_neg h, Nat.add_sub_cancel,
      show k^t = k^(t-1)*k by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

lemma scale_mono {p q n : ℕ} (hn : p < q) (hnq : q < n) (t : ℕ) :
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    (q-p) * scale (n-p) t ≤ scale (n-p) (t+1) := by
  intro scale
  by_cases ht : t = 0
  · subst t
    simp [scale]
    omega
  rw [show scale (n-p) (t+1) = (n-p)*scale (n-p) t from scale_succ ht]
  exact Nat.mul_le_mul_right _ (by omega)

lemma leftover {v : Fin n → ℤ} {C s : Finset (Fin n)}
    (hc : q ≤ C.card) (hC : C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j)
    (hs : s.card ≤ q) :
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    ∀ (_hl : live s v),
    (∃ i ∈ C, i ∉ s) ∧ q < (s ∪ C).card := by
  intro live hl
  have hlt : q < (s ∪ C).card := by
    by_contra! he
    have hc' := card_le_card (subset_union_right (s₁ := s) (s₂ := C))
    have heq : C = s ∪ C := eq_of_subset_of_card_le subset_union_right (by omega)
    have hsc : s ⊆ C := by rw [heq]; exact subset_union_left
    exact hl (fun i hi j hj => hC (by omega) i (hsc hi) j (hsc hj))
  refine ⟨?_,hlt⟩
  by_contra! h
  have hc' : C ⊆ s := h
  rw [union_eq_left.mpr hc'] at hlt
  omega

lemma out_sum {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    (s : Finset (Fin n)) (w : Fin n → ℕ) (b : ZMod q)
    (hm : ∀ i, (v i : ZMod q) = b * w i) :
    ((∑ i ∈ s, v i : ℤ) : ZMod q) = -b * (∑ i ∈ sᶜ, w i : ℕ) := by
  have h := s.sum_add_sum_compl v
  rw [hv] at h
  rw [eq_neg_of_add_eq_zero_left h,Int.cast_neg,Int.cast_sum,Nat.cast_sum,neg_mul,mul_sum]
  exact congrArg Neg.neg (sum_congr rfl (fun i _ => hm i))

lemma PathLaws.ends {v : Fin n → ℤ} {L : List ℕ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    ∀ (_h : Schedule p q v L),
    Ends p q v := by
  intro act live Ends Schedule h
  induction L generalizing v with
  | nil =>
    change v = fun _ => 0 at h
    subst v
    exact .refl
  | cons a L ih =>
    change ∃ s : Finset (Fin n), s.card = a ∧ (s.card = p ∨ s.card = q) ∧
      live s v ∧ Schedule p q (act s v) L at h
    obtain ⟨s,rfl,hs,hl,hL⟩ := h
    specialize ih hL
    exact Relation.ReflTransGen.head ⟨s,hs,hl,rfl⟩ ih

lemma not_flat (hn : 0 < n) (hr : r.Prime) (hrn : r ∣ n) (hp : ¬r ∣ p) (hq : ¬r ∣ q)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0) {s : Finset (Fin n)}
    (hs : ¬ r ∣ s.card) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    ∀ (_e : Ends p q (act s v)) (a : ℤ) (_ha : a ≠ 0) (_he : ∀ i ∉ s, v i = a),
    False := by
  intro act live Ends e a ha he
  have hh : ∑ i ∈ s, v i = a * ((s.card:ℤ)-n) := by
    have h := s.sum_add_sum_compl v
    have hc : s.card ≤ n := by simpa using s.card_le_univ
    rw [sum_eq_card_nsmul (fun i hi => he i (mem_compl.mp hi)),nsmul_eq_mul,
      card_compl,Fintype.card_fin,Nat.cast_sub hc,hv] at h
    linarith
  let z (i : Fin n) := if i ∈ s then (s.card:ℤ)-n else (s.card:ℤ)
  have hw (i : Fin n) : act s v i = a * z i := by
    unfold z act
    split
    · exact hh
    · next hi => rw [he i hi,mul_comm]
  apply EndLaws.residue hn hr hp hq (EndLaws.cancel e a z ha hw) s.card
    (fun h => hs ((ZMod.natCast_eq_zero_iff _ _).mp h))
  intro i
  simp [z,(ZMod.natCast_eq_zero_iff _ _).mpr hrn]

lemma small_sum {v : Fin n → ℤ} {s C : Finset (Fin n)} {t : ℕ}
    (hr : r.Prime) (hrn : r ∣ n) (hp : ¬r ∣ p) (hq : ¬r ∣ q)
    (hn : p < q) (hnq : q < n) (hv : ∑ i, v i = 0)
    (hs : s.card = p) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    ∀ (_hl : live s v) (_e : Ends p q (act s v)) (w : Fin n → ℕ) (_h : ∀ i, w i ≤ scale (n-p) t) (_hC : C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j) (_h0 : t = 0 → C.card = q ∧ ∀ i ∉ C, w i = 0) (_hw : ∀ i ∈ C, 0 < w i) (b : ZMod q) (_hb : b ≠ 0) (_hm : ∀ i, (v i : ZMod q) = b * w i),
    ∑ i ∈ sᶜ, w i ≤ scale (n-p) (t+1) := by
  intro act live Ends scale hl e w h hC h0 hw b hb hm
  by_cases ht : t = 0
  · obtain ⟨hc,hzero⟩ := h0 ht
    subst t
    simp [scale] at h
    have hex : ∃ i ∈ sᶜ, i ∉ C := by
      by_contra! hex
      obtain ⟨a,ha,_⟩ := (leftover (le_of_eq hc.symm) hC (by omega) hl).1
      apply not_flat (by omega) hr hrn hp hq hv (by rwa [hs]) e (v a)
      · intro h'
        have ea : w a = 1 := by have := hw a ha; have := h a; omega
        have := hm a
        rw [h',ea,Int.cast_zero,Nat.cast_one,mul_one] at this
        exact hb this.symm
      · intro j hj
        exact hC hc j (hex j (mem_compl.mpr hj)) a ha
    obtain ⟨i,hi,hi'⟩ := hex
    have hv' := sum_subset (inter_subset_left (s₁ := sᶜ) (s₂ := C))
      (f := w) (fun a ha hm => hzero a (fun h => hm (mem_inter.mpr ⟨ha,h⟩)))
    rw [← hv']
    have hh := sum_le_card_nsmul (sᶜ ∩ C) w 1 (fun i _ => h i)
    rw [smul_eq_mul,mul_one] at hh
    apply hh.trans
    have hu : (sᶜ ∩ C).card < (sᶜ).card :=
      card_lt_card ⟨inter_subset_left,fun hsub => hi' (mem_inter.mp (hsub hi)).2⟩
    rw [card_compl,Fintype.card_fin,hs] at hu
    simpa [scale] using (Nat.le_sub_one_of_lt hu)
  rw [show scale (n-p) (t+1) = (n-p)*scale (n-p) t from scale_succ ht]
  have he := sum_le_card_nsmul (sᶜ) w (scale (n-p) t) (fun i _ => h i)
  rwa [card_compl,Fintype.card_fin,hs,smul_eq_mul] at he

lemma fresh {v : Fin n → ℤ} {s : Finset (Fin n)} (hs : s.card = q)
    (a : ℤ) (ha : (a:ZMod q) ≠ 0)
    (hv : ∀ i ∈ s, v i = a) (hz : ∀ i ∉ s, (v i:ZMod q) = 0) :
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    let Marked {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (w : Fin n → ℕ) (b : ZMod q) (C : Finset (Fin n)),
        b ≠ 0 ∧ (∀ i, (v i : ZMod q) = b * w i) ∧
        (∀ i, w i ≤ scale (n-p) t) ∧ q ≤ C.card ∧
        (C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j) ∧
        (∀ i ∈ C, 0 < w i) ∧ (t = 0 → C.card = q ∧ ∀ i ∉ C, w i = 0)
    Marked p q 0 v := by
  intro scale Marked
  refine ⟨fun i => if i ∈ s then 1 else 0,a,s,ha,?_,?_,le_of_eq hs.symm,
    fun _ i hi j hj => (hv i hi).trans (hv j hj).symm,?_,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simp [hi,hv i hi]
    · simp [hi,hz i hi]
  · intro i
    by_cases hi : i ∈ s <;> simp [scale,hi]
  · intro i hi
    simp [hi]
  · exact fun _ => ⟨hs,fun _ hi => if_neg hi⟩

lemma step_p (hr : r.Prime) (hrn : r ∣ n) (hp : ¬r ∣ p) (hq : ¬r ∣ q)
    (hn : p < q) (hnq : q < n) {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    {s : Finset (Fin n)} (hs : s.card = p) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    let Marked {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (w : Fin n → ℕ) (b : ZMod q) (C : Finset (Fin n)),
        b ≠ 0 ∧ (∀ i, (v i : ZMod q) = b * w i) ∧
        (∀ i, w i ≤ scale (n-p) t) ∧ q ≤ C.card ∧
        (C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j) ∧
        (∀ i ∈ C, 0 < w i) ∧ (t = 0 → C.card = q ∧ ∀ i ∉ C, w i = 0)
    ∀ (_hl : live s v) (_e : Ends p q (act s v)) {t : ℕ} (_hmark : Marked p q t v),
    Marked p q (t+1) (act s v) := by
  intro act live Ends scale Marked hl e t hmark
  obtain ⟨w,b,C,hb,hm,h,hc,hC,hw,h0⟩ := hmark
  obtain ⟨⟨j,hj,hjs⟩,hsu⟩ := leftover hc hC (by omega) hl
  let f (i : Fin n) := if i ∈ s then ∑ a ∈ sᶜ, w a else (q-p)*w i
  refine ⟨f,-b,s ∪ C,neg_ne_zero.mpr hb,?_,?_,hsu.le,by omega,?_,by omega⟩
  · intro i
    unfold f act
    split
    · exact out_sum hv s w b hm
    · rw [hs,Int.cast_mul,Int.cast_natCast,hm,Nat.cast_mul,Nat.cast_sub hn.le,
        ZMod.natCast_self]
      ring
  · intro i
    unfold f
    split
    · exact small_sum hr hrn hp hq hn hnq hv hs hl e w h hC h0 hw b hb hm
    · exact (Nat.mul_le_mul_left _ (h i)).trans (scale_mono hn hnq t)
  · intro i hi
    unfold f
    split
    · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_compl.mpr hjs,hw j hj⟩
    · next his => exact Nat.mul_pos (by omega) (hw i ((mem_union.mp hi).resolve_left his))

lemma step_q (hq : q.Prime) {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    {s : Finset (Fin n)} (hs : s.card = q) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    let Marked {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (w : Fin n → ℕ) (b : ZMod q) (C : Finset (Fin n)),
        b ≠ 0 ∧ (∀ i, (v i : ZMod q) = b * w i) ∧
        (∀ i, w i ≤ scale (n-p) t) ∧ q ≤ C.card ∧
        (C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j) ∧
        (∀ i ∈ C, 0 < w i) ∧ (t = 0 → C.card = q ∧ ∀ i ∉ C, w i = 0)
    ∀ (_hl : live s v) {t : ℕ} (_hmark : Marked p q t v) (_ht : (n-q)*scale (n-p) t < q),
    Marked p q 0 (act s v) := by
  intro act live scale Marked hl t hmark ht
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨w,b,C,hb,hm,h,hc,hC,hw,_⟩ := hmark
  obtain ⟨j,hj,hjs⟩ := (leftover hc hC hs.le hl).1
  apply fresh (v := act s v) hs (∑ a ∈ s, v a) _ (fun i hi => if_pos hi)
  · intro i hi
    change ((act s v i:ℤ) : ZMod q) = 0
    rw [actEq,if_neg hi,hs,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  · rw [out_sum hv s w b hm]
    apply mul_ne_zero (neg_ne_zero.mpr hb)
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    have h1 : 0 < ∑ a ∈ sᶜ, w a :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_compl.mpr hjs,hw j hj⟩
    have h2 := sum_le_card_nsmul (sᶜ) w (scale (n-p) t) (fun i _ => h i)
    rw [card_compl,Fintype.card_fin,hs,smul_eq_mul] at h2
    exact (not_le_of_gt (h2.trans_lt ht)) (Nat.le_of_dvd h1 hd)

theorem schedule_bound (hr : r.Prime) (hrn : r ∣ n) (hpr : ¬r ∣ p) (hqr : ¬r ∣ q)
    (hq : q.Prime) (hpq : p < q) (hnq : q < n)
    {v : Fin n → ℤ} {L : List ℕ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    let Marked {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (w : Fin n → ℕ) (b : ZMod q) (C : Finset (Fin n)),
        b ≠ 0 ∧ (∀ i, (v i : ZMod q) = b * w i) ∧
        (∀ i, w i ≤ scale (n-p) t) ∧ q ≤ C.card ∧
        (C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j) ∧
        (∀ i ∈ C, 0 < w i) ∧ (t = 0 → C.card = q ∧ ∀ i ∉ C, w i = 0)
    let Requires (n p q : ℕ) (L : List ℕ) : Prop :=
      ∃ (u : ℕ) (A B : List ℕ),
        L = A ++ List.replicate u p ++ B ∧ q ≤ (n-q)*scale (n-p) u
    ∀ (_he : Schedule p q v L),
    (∑ i, v i = 0) → ∀ t, Marked p q t v → Requires n p q (List.replicate t p ++ L) := by
  intro act live Schedule scale Marked Requires he
  let : Fact q.Prime := ⟨hq⟩
  induction L generalizing v with
  | nil =>
    change v = fun _ => 0 at he
    subst v
    intro _ t h
    obtain ⟨w,b,C,hb,hm,h,hc,_,hw,_⟩ := h
    obtain ⟨i,hi⟩ := card_pos.mp (hq.pos.trans_le hc)
    have hh := hm i
    rw [Int.cast_zero,eq_comm,mul_eq_zero] at hh
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp (hh.resolve_left hb)
    exact ⟨t,[],[],by simp,(Nat.le_of_dvd (hw i hi) hd).trans
      ((h i).trans (Nat.le_mul_of_pos_left _ (by omega)))⟩
  | cons a L ih =>
    change ∃ s : Finset (Fin n), s.card = a ∧ (s.card = p ∨ s.card = q) ∧
      live s v ∧ Schedule p q (act s v) L at he
    obtain ⟨s,rfl,hs,hl,hL⟩ := he
    specialize ih hL
    intro hv t hm
    rcases hs with hs | hs
    · have h := ih (act_sum _ hv) (t+1) (step_p hr hrn hpr hqr hpq hnq hv hs hl (PathLaws.ends hL) hm)
      rw [List.replicate_succ',List.append_assoc,List.singleton_append] at h
      rw [hs]
      exact h
    · by_cases ht : (n-q)*scale (n-p) t < q
      · have h := ih (act_sum _ hv) 0 (step_q hq hv hs hl hm ht)
        simp only [List.replicate_zero,List.nil_append] at h
        obtain ⟨u,A,B,hh,hb⟩ := h
        refine ⟨u,List.replicate t p ++ (s.card :: A),B,?_,hb⟩
        simp [hh,List.append_assoc]
      · exact ⟨t,[],s.card :: L,by simp,by omega⟩

lemma example_properties (hn : q+2 ≤ n) (hq : q.Prime)
    {s : Finset (Fin n)} (hs : s.card = q) {b : Fin n} (hb : b ∉ s) :
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    let Marked {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (w : Fin n → ℕ) (b : ZMod q) (C : Finset (Fin n)),
        b ≠ 0 ∧ (∀ i, (v i : ZMod q) = b * w i) ∧
        (∀ i, w i ≤ scale (n-p) t) ∧ q ≤ C.card ∧
        (C.card = q → ∀ i ∈ C, ∀ j ∈ C, v i = v j) ∧
        (∀ i ∈ C, 0 < w i) ∧ (t = 0 → C.card = q ∧ ∀ i ∉ C, w i = 0)
    let exampleVec {n : ℕ} (b : Fin n) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
      if i ∈ s then 1 else if i = b then -(s.card:ℤ) else 0
    let v := exampleVec b s
    (∑ i, v i = 0) ∧ Admissible p q (fun i => (v i:ℚ)) ∧ Marked p q 0 v := by
  intro scale Marked exampleVec
  let : Fact q.Prime := ⟨hq⟩
  let v := exampleVec b s
  have hw : ∀ i ∈ s, v i = 1 := fun _ hi => if_pos hi
  have hsum : ∑ i, v i = 0 := by
    have hh : ∑ i ∈ sᶜ, v i = -(s.card:ℤ) := by
      rw [sum_eq_single_of_mem b (mem_compl.mpr hb)]
      · simp [v,exampleVec,hb]
      · intro i hi hib
        simp [v,exampleVec,mem_compl.mp hi,hib]
    rw [← s.sum_add_sum_compl v,hh,sum_eq_card_nsmul hw,nsmul_eq_mul,mul_one,add_neg_cancel]
  refine ⟨hsum,?_,fresh hs 1 (by simp) hw ?_⟩
  · have hc : 1 < (sᶜ).card := by rw [card_compl,Fintype.card_fin,hs]; omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by have := hq.pos; omega)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sᶜ.erase b).card by
      rw [card_erase_of_mem (mem_compl.mpr hb)]; omega)
    obtain ⟨hib,hi⟩ := mem_erase.mp hi
    have hz : v i = 0 := by simp [v,exampleVec,mem_compl.mp hi,hib]
    apply adm_of_separates hsum ⟨a,hw a ha⟩
    intro r hr
    let : Fact r.Prime := ⟨hr⟩
    exact ⟨a,i,by rw [hw a ha,hz,Int.cast_one,Int.cast_zero]; exact one_ne_zero⟩
  · intro i hi
    by_cases he : i = b
    · simp [exampleVec,he,hb,hs]
    · simp [exampleVec,hi,he]

theorem example_bound (hr : r.Prime) (hrn : r ∣ n) (hpr : ¬r ∣ p) (hqr : ¬r ∣ q)
    (hq : q.Prime) (hpq : p < q) (hn : q+2 ≤ n)
    {s : Finset (Fin n)} (hs : s.card = q) {b : Fin n} (hb : b ∉ s)
    {L : List ℕ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let scale (k t : ℕ) : ℕ :=
      if t = 0 then 1 else (k-1)*k^(t-1)
    let Requires (n p q : ℕ) (L : List ℕ) : Prop :=
      ∃ (u : ℕ) (A B : List ℕ),
        L = A ++ List.replicate u p ++ B ∧ q ≤ (n-q)*scale (n-p) u
    let exampleVec {n : ℕ} (b : Fin n) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
      if i ∈ s then 1 else if i = b then -(s.card:ℤ) else 0
    ∀ (_hl : Schedule p q (exampleVec b s) L),
    Requires n p q L := by
  intro act live Schedule scale Requires exampleVec hl
  obtain ⟨hz,_,hm⟩ := example_properties (p := p) hn hq hs hb
  exact schedule_bound hr hrn hpr hqr hq hpq (by omega) hl hz 0 hm

theorem twenty_nine {s : Finset (Fin 33)} (hs : s.card = 31) {b : Fin 33} (hb : b ∉ s)
    {L : List ℕ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let exampleVec {n : ℕ} (b : Fin n) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
      if i ∈ s then 1 else if i = b then -(s.card:ℤ) else 0
    ∀ (_hl : Schedule 29 31 (exampleVec b s) L),
    ∃ A B : List ℕ, L = A ++ [29,29,29] ++ B := by
  intro act live Schedule exampleVec hl
  obtain ⟨t,A,B,hL,h⟩ := example_bound (r := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hs hb hl
  have ht : 3 ≤ t := by
    by_contra! hh
    interval_cases t <;> revert h <;> decide
  refine ⟨A,List.replicate (t-3) 29 ++ B,?_⟩
  rw [hL,show t = 3+(t-3) by omega,List.replicate_add]
  simp [List.append_assoc]

end Runs

namespace Runs

variable {L : List ℕ}

lemma shortest {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Ends {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) : Prop :=
      Relation.ReflTransGen (fun u w => ∃ s : Finset (Fin n),
        (s.card = p ∨ s.card = q) ∧ live s u ∧ w = act s u) v (fun _ => 0)
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let Cheap {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∀ M : List ℕ, Schedule p q v M → L.length ≤ M.length
    ∀ (_h : Ends p q v),
    ∃ L, Schedule p q v L ∧ Cheap p q v L := by
  intro act live Ends Schedule Cheap h
  classical
  let P (t : ℕ) := ∃ L : List ℕ, Schedule p q v L ∧ L.length = t
  have hex : ∃ t, P t := by
    obtain ⟨L,hL⟩ := exists_schedule h
    exact ⟨_,_,hL,rfl⟩
  obtain ⟨L,hL,he⟩ := Nat.find_spec hex
  exact ⟨L,hL,fun M hM => he ▸ Nat.find_min' hex (show P M.length from ⟨M,hM,rfl⟩)⟩

lemma PathLaws.cancel {v : Fin n → ℤ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    ∀ (_h : Schedule p q v L),
    ∀ (a : ℤ) (w : Fin n → ℤ), a ≠ 0 → (∀ i, v i = a * w i) → Schedule p q w L := by
  intro act live Schedule h
  induction L generalizing v with
  | nil =>
    change v = fun _ => 0 at h
    subst v
    intro a w ha h
    have he : w = fun _ => 0 := funext fun i =>
      (mul_eq_zero.mp (h i).symm).resolve_left ha
    rw [he]
    rfl
  | cons a L ih =>
    change ∃ s : Finset (Fin n), s.card = a ∧ (s.card = p ∨ s.card = q) ∧
      live s v ∧ Schedule p q (act s v) L at h
    obtain ⟨s,rfl,hs,hl,hL⟩ := h
    specialize ih hL
    intro a w ha h
    apply next_step s hs
    · exact fun hc => hl fun i hi j hj => by rw [h,h,hc i hi j hj]
    · apply ih a _ ha
      rw [show v = _ from funext h, show act s (fun i => a * w i) = fun i => a * act s w i from act_smul s w a]
      intro i
      rfl

lemma camp_absorb {v : Fin n → ℤ} {A s : Finset (Fin n)} (ha : A ⊆ s) (i : Fin n) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    act s (act A v) i = A.card * act s v i := by
  intro act
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  by_cases hi : i ∈ s
  · rw [actEq,if_pos hi,show act s v i = ∑ k ∈ s, v k from if_pos hi,← sum_sdiff ha (f := act A v),
      ← sum_sdiff ha (f := v),mul_add]
    congr 1
    · rw [mul_sum]
      apply sum_congr rfl
      exact fun _ hj => if_neg (mem_sdiff.mp hj).2
    · rw [sum_eq_card_nsmul (fun j hj => show act A v j = ∑ k ∈ A, v k from if_pos hj),
        nsmul_eq_mul]
  · rw [actEq,if_neg hi,show act s v i = s.card * v i from if_neg hi,actEq,if_neg (fun h => hi (ha h))]
    ring

lemma next_cheap {v : Fin n → ℤ} {s : Finset (Fin n)}
    (hs : s.card = p ∨ s.card = q) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let Cheap {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∀ M : List ℕ, Schedule p q v M → L.length ≤ M.length
    let FreshHead {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) (A : Finset (Fin n)) : Prop :=
      ∀ (s : Finset (Fin n)) (K : List ℕ), L = s.card :: K → s.card = p ∨ s.card = q →
        Schedule p q (act s v) K → ¬A ⊆ s
    ∀ (_hl : live s v) (_hc : Cheap p q v (s.card :: L)),
    Cheap p q (act s v) L ∧ FreshHead p q (act s v) L s := by
  intro act live Schedule Cheap FreshHead hl hc
  constructor
  · intro M hM
    simpa using hc _ (next_step s hs hl hM)
  · rintro A K rfl ha hK he
    have hf : live A v := fun h => hl (fun i hi j hj => h i (he hi) j (he hj))
    have hn : (s.card:ℤ) ≠ 0 := by
      have hn : s.Nonempty := by
        by_contra! ht
        exact hl (by simp [ht])
      have := card_pos.mpr hn
      omega
    have hm := hc _ (next_step A ha hf (PathLaws.cancel hK _ _ hn (camp_absorb he)))
    simp at hm

lemma test_step {t : ℕ} {b x : ZMod p} :
    let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
      Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
        (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
          f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
    ∀ (_h : Test p (t+1) b x = true),
    3*b+x ≠ 0 ∧ b+x ≠ 0 ∧ Test p t (-(b+x)) (2*b) = true ∧
        Test p t (-(b+x)) (2*x) = true := by
  intro Test h
  change (decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
    Test p t (-(b+x)) (2*b) && Test p t (-(b+x)) (2*x)) = true at h
  simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

lemma test_scale [Fact p.Prime] {t : ℕ} {b x : ZMod p} :
    let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
      Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
        (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
          f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
    ∀ (_h : Test p t b x = true) (c : ZMod p) (_hc : c ≠ 0),
    Test p t (c*b) (c*x) = true := by
  intro Test h c hc
  induction t generalizing b x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h1,h2,h3,h4⟩ := test_step h
    have step (y z : ZMod p) : Test p (t+1) y z = (decide (3*y+z ≠ 0) && decide (y+z ≠ 0) &&
      Test p t (-(y+z)) (2*y) && Test p t (-(y+z)) (2*z)) := rfl
    rw [step]
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    rw [show 3*(c*b)+c*x = c*(3*b+x) by ring,← mul_add,← mul_neg,
      show 2*(c*b) = c*(2*b) by ring, show 2*(c*x) = c*(2*x) by ring]
    exact ⟨mul_ne_zero hc h1,mul_ne_zero hc h2,ih h3,ih h4⟩

lemma mark_p {s : Finset (Fin n)} (hs : s.card = p) {v : Fin n → ℤ}
    (h : ((∑ i ∈ s, v i : ℤ) : ZMod p) ≠ 0) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let FreshHead {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) (A : Finset (Fin n)) : Prop :=
      ∀ (s : Finset (Fin n)) (K : List ℕ), L = s.card :: K → s.card = p ∨ s.card = q →
        Schedule p q (act s v) K → ¬A ⊆ s
    let PTag {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = p ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ (∀ i ∉ A, (v i:ZMod p) = 0) ∧ FreshHead p q v L A
    ∀ (_hf : FreshHead p q (act s v) L s),
    PTag p q (act s v) L := by
  intro act live Schedule FreshHead PTag hf
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  refine ⟨s,_,hs,h,fun _ hi => if_pos hi,?_,hf⟩
  intro i hi
  rw [actEq,if_neg hi,hs,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]

lemma phase_p (hn : n = p+4) (hp : 5 ≤ p) [Fact p.Prime]
    {s : Finset (Fin n)} (hs : s.card = p) {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let FreshHead {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) (A : Finset (Fin n)) : Prop :=
      ∀ (s : Finset (Fin n)) (K : List ℕ), L = s.card :: K → s.card = p ∨ s.card = q →
        Schedule p q (act s v) K → ¬A ⊆ s
    let PTag {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = p ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ (∀ i ∉ A, (v i:ZMod p) = 0) ∧ FreshHead p q v L A
    ∀ (_he : Schedule p q (act s v) L) (_h : PTag p q v (s.card :: L)),
    ((∑ i ∈ s, v i : ℤ) : ZMod p) ≠ 0 := by
  intro act live Schedule FreshHead PTag he h
  obtain ⟨A,a,hA,ha,hw,hz,hf⟩ := h
  have hsub := hf s L rfl (Or.inl hs) he
  obtain ⟨j,hj,hjs⟩ := not_subset.mp hsub
  have hc : 0 < (sᶜ ∩ A).card := card_pos.mpr ⟨j,mem_inter.mpr ⟨mem_compl.mpr hjs,hj⟩⟩
  have hc' : (sᶜ ∩ A).card < p := by
    have := card_le_card (inter_subset_left (s₁ := sᶜ) (s₂ := A))
    rw [card_compl,Fintype.card_fin,hs] at this
    omega
  have hcast : ((sᶜ ∩ A).card : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hc') (Nat.le_of_dvd hc h)
  have hsum := s.sum_add_sum_compl v
  rw [hv] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum,Int.cast_neg,Int.cast_sum,neg_ne_zero]
  rw [← sum_subset (inter_subset_left (s₁ := sᶜ) (s₂ := A)) (f := fun i => (v i : ZMod p))
    (fun i hi hi' => hz i (fun e => hi' (mem_inter.mpr ⟨hi,e⟩)))]
  rw [sum_eq_card_nsmul (fun i hi => congrArg (Int.cast : ℤ → ZMod p)
    (hw i (mem_inter.mp hi).2)), nsmul_eq_mul]
  exact mul_ne_zero hcast ha

lemma unit_outside (hr : r.Prime) (hrn : r ∣ n) (hpr : ¬r ∣ p) (hqr : ¬r ∣ q)
    (hn : 0 < n) {v : Fin n → ℤ} (hv : ∑ i, v i = 0)
    {A s : Finset (Fin n)} {a : ℤ} (ha : (a:ZMod p) ≠ 0) (hw : ∀ i ∈ A, v i = a)
    (hs : s.card = p ∨ s.card = q) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    ∀ (_he : Schedule p q (act s v) L),
    ∃ i ∈ sᶜ, i ∉ A := by
  intro act live Schedule he
  by_contra! h
  have hns : ¬r ∣ s.card := by rcases hs with h'|h' <;> rw [h'] <;> assumption
  have ha' : a ≠ 0 := fun h0 => ha (by rw [h0,Int.cast_zero])
  exact not_flat hn hr hrn hpr hqr hv hns (PathLaws.ends he) a ha'
    (fun i hi => hw i (h i (mem_compl.mpr hi)))

lemma phase_pq (hr : r.Prime) (hrn : r ∣ n) (hpr : ¬r ∣ p) (hqr : ¬r ∣ q)
    (hn : n = q+2) (hq : q = p+2) [Fact p.Prime]
    {s : Finset (Fin n)} (hs : s.card = q) {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let FreshHead {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) (A : Finset (Fin n)) : Prop :=
      ∀ (s : Finset (Fin n)) (K : List ℕ), L = s.card :: K → s.card = p ∨ s.card = q →
        Schedule p q (act s v) K → ¬A ⊆ s
    let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
      Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
        (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
          f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
    let PTag {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = p ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ (∀ i ∉ A, (v i:ZMod p) = 0) ∧ FreshHead p q v L A
    let QTag {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = q ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ ∀ i ∉ A, Test p t a (v i) = true
    ∀ (_he : Schedule p q (act s v) L) (_h : PTag p q v (s.card :: L)) {t : ℕ} (_h0 : Test p t 1 0 = true) (_h2 : Test p t 1 (-2) = true),
    QTag p q t (act s v) := by
  intro act live Schedule FreshHead Test PTag QTag he h t h0 h2
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  obtain ⟨A,a,hA,ha,hw,hz,hf⟩ := h
  obtain ⟨i,hi,hi'⟩ := unit_outside hr hrn hpr hqr (by omega) hv ha hw (Or.inr hs) he
  obtain ⟨j,hj,hjs⟩ := not_subset.mp (hf s L rfl (Or.inr hs) he)
  have hij : i ≠ j := fun h => hi' (h.symm ▸ hj)
  have hs' : sᶜ = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · intro k hk
      rcases mem_insert.mp hk with h | h
      · exact h.symm ▸ hi
      · rw [mem_singleton.mp h]
        exact mem_compl.mpr hjs
    · rw [card_compl,Fintype.card_fin]
      simp [hij]
      omega
  have heq : ((∑ k ∈ s, v k : ℤ) : ZMod p) = -(a:ZMod p) := by
    have hsum := s.sum_add_sum_compl v
    rw [hv,hs',sum_pair hij] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum,Int.cast_neg,Int.cast_add,hz i hi',hw j hj,zero_add]
  refine ⟨s,∑ k ∈ s, v k,hs,by rw [heq]; exact neg_ne_zero.mpr ha,fun _ h => if_pos h,?_⟩
  intro k hk
  have hkm := mem_compl.mpr hk
  rw [hs'] at hkm
  rw [actEq,if_neg hk,hs,hq,Int.cast_mul,Int.cast_natCast,Nat.cast_add,ZMod.natCast_self,
    Nat.cast_ofNat,zero_add,heq]
  rcases mem_insert.mp hkm with hki | hkj
  · rw [hki,hz _ hi',mul_zero]
    simpa only [mul_one, mul_zero] using test_scale h0 (-a) (neg_ne_zero.mpr ha)
  · rw [mem_singleton.mp hkj,hw _ hj]
    simpa only [mul_one,neg_mul_neg, mul_comm (a : ZMod p) 2] using test_scale h2 (-a) (neg_ne_zero.mpr ha)

lemma phase_q (hr : r.Prime) (hrn : r ∣ n) (hpr : ¬r ∣ p) (hqr : ¬r ∣ q)
    (hn : n = q+2) (hq : q = p+2) [Fact p.Prime]
    {s : Finset (Fin n)} (hs : s.card = p ∨ s.card = q)
    {v : Fin n → ℤ} (hv : ∑ i, v i = 0) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
      Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
        (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
          f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
    let QTag {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = q ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ ∀ i ∉ A, Test p t a (v i) = true
    ∀ (_hl : live s v) (_he : Schedule p q (act s v) L) {t : ℕ} (_h : QTag p q (t+1) v),
    (s.card = p → ((∑ i ∈ s, v i : ℤ) : ZMod p) ≠ 0) ∧
        (s.card = q → QTag p q t (act s v)) := by
  intro act live Schedule Test QTag hl he t h
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  obtain ⟨A,a,hA,ha,hw,hz⟩ := h
  obtain ⟨i,hi,hi'⟩ := unit_outside hr hrn hpr hqr (by omega) hv ha hw hs he
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ s, j ∉ A := by
    by_contra! h
    exact hl (fun i hi j hj => (hw i (h i hi)).trans (hw j (h j hj)).symm)
  have hij : i ≠ j := by rintro rfl; exact mem_compl.mp hi hj
  have hpair : Aᶜ = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · intro k hk
      rcases mem_insert.mp hk with h | h
      · rw [h]; exact mem_compl.mpr hi'
      · rw [mem_singleton.mp h]; exact mem_compl.mpr hj'
    · rw [card_compl,Fintype.card_fin]
      simp [hij]
      omega
  have hsub : sᶜ.erase i ⊆ A := by
    intro k hk
    obtain ⟨hne,hks⟩ := mem_erase.mp hk
    by_contra hka
    have hkm := mem_compl.mpr hka
    rw [hpair] at hkm
    exact mem_compl.mp hks ((mem_singleton.mp ((mem_insert.mp hkm).resolve_left hne)).symm ▸ hj)
  have heq : ((∑ k ∈ s, v k : ℤ) : ZMod p) =
      -(((n-s.card-1 : ℕ) : ZMod p)*a+v i) := by
    have hsum := s.sum_add_sum_compl v
    rw [hv,← sum_erase_add _ _ hi,sum_eq_card_nsmul (fun k hk => hw k (hsub hk)),
      nsmul_eq_mul,card_erase_of_mem hi,card_compl,Fintype.card_fin] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum,Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  obtain ⟨h3,h1,ha',hi''⟩ := test_step (hz i hi')
  constructor
  · intro hsp
    rw [heq,show n-s.card-1 = 3 by omega,Nat.cast_ofNat,neg_ne_zero]
    exact h3
  · intro hsq
    rw [show n-s.card-1 = 1 by omega,Nat.cast_one,one_mul] at heq
    refine ⟨s,∑ k ∈ s, v k,hsq,by rw [heq]; exact neg_ne_zero.mpr h1,
      fun _ h => if_pos h,?_⟩
    intro k hk
    rw [actEq,if_neg hk,hsq,hq,Int.cast_mul,Int.cast_natCast,Nat.cast_add,ZMod.natCast_self,
      Nat.cast_ofNat,zero_add,heq]
    by_cases hki : k = i
    · rwa [hki]
    · rw [hw k (hsub (mem_erase.mpr ⟨hki,mem_compl.mpr hk⟩))]
      exact ha'

lemma RunLaw.prepend {t : ℕ} :
    let HasRun (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ A B : List ℕ, L = A ++ List.replicate t q ++ B
    ∀ (_h : HasRun q t L) (a : ℕ),
    HasRun q t (a :: L) := by
  intro HasRun h a
  obtain ⟨A,B,rfl⟩ := h
  exact ⟨a::A,B,rfl⟩

lemma RunLaw.extend {t : ℕ} :
    let Starts (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ B : List ℕ, L = List.replicate t q ++ B
    ∀ (_h : Starts q t L),
    Starts q (t+1) (q :: L) := by
  intro Starts h
  obtain ⟨B,rfl⟩ := h
  exact ⟨B,by rw [List.replicate_succ]; rfl⟩

lemma test_bound (hr : r.Prime) (hrn : r ∣ n) (hpr : ¬r ∣ p) (hqr : ¬r ∣ q)
    (hn : n = q+2) (hq : q = p+2) (hp : 5 ≤ p) [Fact p.Prime]
    {m : ℕ} :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let Cheap {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∀ M : List ℕ, Schedule p q v M → L.length ≤ M.length
    let FreshHead {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) (A : Finset (Fin n)) : Prop :=
      ∀ (s : Finset (Fin n)) (K : List ℕ), L = s.card :: K → s.card = p ∨ s.card = q →
        Schedule p q (act s v) K → ¬A ⊆ s
    let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
      Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
        (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
          f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
    let PTag {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = p ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ (∀ i ∉ A, (v i:ZMod p) = 0) ∧ FreshHead p q v L A
    let QTag {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = q ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ ∀ i ∉ A, Test p t a (v i) = true
    let HasRun (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ A B : List ℕ, L = A ++ List.replicate t q ++ B
    let Starts (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ B : List ℕ, L = List.replicate t q ++ B
    ∀ (_h0 : Test p m 1 0 = true) (_h2 : Test p m 1 (-2) = true) {v : Fin n → ℤ} (_he : Schedule p q v L),
    (∑ i, v i = 0) → Cheap p q v L →
      (PTag p q v L → HasRun q (m+1) L) ∧
      ∀ t, QTag p q t v → Starts q t L ∨ HasRun q (m+1) L := by
  intro act live Schedule Cheap FreshHead Test PTag QTag HasRun Starts h0 h2 v he
  induction L generalizing v with
  | nil =>
    change v = fun _ => 0 at he
    subst v
    intro _ _
    constructor
    · rintro ⟨A,a,ha,hb,hv,_⟩
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
      exact False.elim (hb (by rw [← hv i hi]; simp))
    · rintro t ⟨A,a,ha,hb,hv,_⟩
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
      exact False.elim (hb (by rw [← hv i hi]; simp))
  | cons a L ih =>
    change ∃ s : Finset (Fin n), s.card = a ∧ (s.card = p ∨ s.card = q) ∧
      live s v ∧ Schedule p q (act s v) L at he
    obtain ⟨s,rfl,hs,hl,he⟩ := he
    specialize ih he
    intro hv hc
    obtain ⟨hc',hf⟩ := next_cheap hs hl hc
    obtain ⟨ihp,ihq⟩ := ih (act_sum _ hv) hc'
    constructor
    · intro h
      rcases hs with hsp | hsq
      · have hb := phase_p (by omega) hp hsp hv he h
        exact RunLaw.prepend (ihp (mark_p hsp hb hf)) _
      · have hb := phase_pq hr hrn hpr hqr hn hq hsq hv he h h0 h2
        rcases ihq _ hb with ha | ha
        · rw [hsq]
          obtain ⟨B,hB⟩ := RunLaw.extend ha
          exact ⟨[],B,hB⟩
        · exact RunLaw.prepend ha _
    · intro t h
      cases t with
      | zero => exact Or.inl ⟨s.card :: L,by simp⟩
      | succ t =>
        obtain ⟨h1,h'⟩ := phase_q hr hrn hpr hqr hn hq hs hv hl he h
        rcases hs with hsp | hsq
        · exact Or.inr (RunLaw.prepend (ihp (mark_p hsp (h1 hsp) hf)) _)
        · rw [hsq]
          rcases ihq _ (h' hsq) with h | h
          · exact Or.inl (RunLaw.extend h)
          · exact Or.inr (RunLaw.prepend h _)

lemma initial_q [Fact p.Prime] (hq : q = p+2) {s : Finset (Fin n)} (hs : s.card = q)
    {b : Fin n} {t : ℕ} :
    let exampleVec {n : ℕ} (b : Fin n) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
      if i ∈ s then 1 else if i = b then -(s.card:ℤ) else 0
    let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
      Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
        (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
          f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
    let QTag {n : ℕ} (p q t : ℕ) (v : Fin n → ℤ) : Prop :=
      ∃ (A : Finset (Fin n)) (a : ℤ), A.card = q ∧ (a:ZMod p) ≠ 0 ∧
        (∀ i ∈ A, v i = a) ∧ ∀ i ∉ A, Test p t a (v i) = true
    ∀ (_h0 : Test p t 1 0 = true) (_h2 : Test p t 1 (-2) = true),
    QTag p q t (exampleVec b s) := by
  intro exampleVec Test QTag h0 h2
  refine ⟨s,1,hs,by simp,fun _ h => if_pos h,?_⟩
  intro i hi
  by_cases h : i = b
  · subst i
    simpa [exampleVec,hi,hs,hq] using h2
  · simpa [exampleVec,hi,h] using h0

theorem schedules_29 {s : Finset (Fin 33)} (hs : s.card = 31) {b : Fin 33}
    (hb : b ∉ s) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let exampleVec {n : ℕ} (b : Fin n) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
      if i ∈ s then 1 else if i = b then -(s.card:ℤ) else 0
    let Cheap {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∀ M : List ℕ, Schedule p q v M → L.length ≤ M.length
    let HasRun (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ A B : List ℕ, L = A ++ List.replicate t q ++ B
    let Starts (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ B : List ℕ, L = List.replicate t q ++ B
    ∀ (_h : Schedule 29 31 (exampleVec b s) L) (_hc : Cheap 29 31 (exampleVec b s) L),
    HasRun 29 3 L ∧ (Starts 31 5 L ∨ HasRun 31 6 L) := by
  intro act live Schedule exampleVec Cheap HasRun Starts h hc
  let Test (p : ℕ) (d : ℕ) : ZMod p → ZMod p → Bool :=
    Nat.rec (motive := fun _ => ZMod p → ZMod p → Bool) (fun _ _ => true)
      (fun _ f b x => decide (3*b+x ≠ 0) && decide (b+x ≠ 0) &&
        f (-(b+x)) (2*b) && f (-(b+x)) (2*x)) d
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h0 : Test 29 5 1 0 = true := by unfold Test; decide
  have h2 : Test 29 5 1 (-2) = true := by unfold Test; decide
  have hz := (example_properties (p := 29) (by decide) (by decide) hs hb).1
  refine ⟨?_,(test_bound (r := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h0 h2 h hz hc).2 5
    (initial_q (p := 29) (b := b) (t := 5) (by decide) hs h0 h2)⟩
  obtain ⟨A,B,he⟩ := twenty_nine hs hb h
  exact ⟨A,B,he⟩

end Runs

/- The sum is invariant along paths. A final q-move suffices as soon as
   the support of a centred state fits in a q-set. -/
lemma sum_path (hp : 0 < p) (hq : 0 < q) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Step p q) x y) : ∑ i, y i = ∑ i, x i := by
  induction h with
  | refl => rfl
  | @tail z w _ hw ih =>
    obtain ⟨s,hs,he⟩ := hw
    rw [funext he]
    exact (avg_sum (x := z) (show 0 < s.card by omega)).trans ih

lemma support_finish (hp : 0 < p) (hq : 0 < q) {x y : Fin n → ℚ}
    (hz : ∑ i, x i = 0) (h : Relation.ReflTransGen (Step p q) x y)
    {s : Finset (Fin n)} (hs : s.card = q) (he : ∀ i ∉ s, y i = 0) :
    Relation.ReflTransGen (Step p q) x (fun _ => 0) := by
  have hh : ∑ i ∈ s, y i = 0 := by
    have hh := s.sum_add_sum_compl y
    rw [sum_eq_zero (fun i hi => he i (mem_compl.mp hi)), add_zero, sum_path hp hq h, hz] at hh
    exact hh
  refine h.tail ⟨s,Or.inr hs,?_⟩
  intro i
  by_cases hi : i ∈ s
  · simp [hi,hh]
  · simp [hi,he i hi]

/- A centred vector with even one zero is automatically admissible.
   Any common prime divisor of its primitive differences would divide
   every entry, since one entry of that primitive shape is zero. -/
lemma admissible_zero {x : Fin n → ℚ} (hx : ∑ i, x i = 0)
    {i : Fin n} (hi : x i = 0) : Admissible p q x := by
  right
  intro v hv r hr hd
  obtain ⟨hg,c,hc,he⟩ := hv
  have hz : v i = 0 := by
    have h := he i
    rw [mean,hx,zero_div,hi,sub_zero,eq_comm,mul_eq_zero] at h
    exact_mod_cast h.resolve_left hc.ne'
  exfalso
  apply hr.not_dvd_one
  rw [← hg]
  apply Finset.dvd_gcd
  intro j _
  have h : r ∣ (v j - v i).natAbs := hd.trans (Finset.gcd_dvd (mem_univ (j,i)))
  simpa only [hz,sub_zero] using h

lemma restore_zero (i : Fin (n+1)) {y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Step p q) y (fun _ => 0)) :
    ∀ x : Fin (n+1) → ℚ, x i = 0 → (∀ j, x (i.succAbove j) = y j) →
      Relation.ReflTransGen (Step p q) x (fun _ => 0) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro x hi he
    have hz : x = fun _ => 0 := by
      funext j
      by_cases hji : j = i
      · exact hji.symm ▸ hi
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
      exact he k
    rw [hz]
  | @head y z hy _ ih =>
    intro x hi he
    obtain ⟨s,hs,hz⟩ := hy
    let T := s.image i.succAbove
    have ht : T.card = s.card := card_image_of_injective _ Fin.succAbove_right_injective
    have hn : i ∉ T := by
      intro hh
      obtain ⟨j,_,hj⟩ := mem_image.mp hh
      exact Fin.succAbove_ne i j hj
    have hsum : ∑ k ∈ T, x k = ∑ k ∈ s, y k := by
      unfold T
      rw [sum_image Fin.succAbove_right_injective.injOn]
      exact sum_congr rfl fun j _ => he j
    let w := fun j => if j ∈ T then (∑ k ∈ T, x k) / T.card else x j
    apply Relation.ReflTransGen.head (b := w) (show Step p q x w from
      ⟨T,by rw [ht]; exact hs,fun _ => rfl⟩)
    apply ih w (by simp [w,hn,hi])
    intro j
    have hm : i.succAbove j ∈ T ↔ j ∈ s := by
      constructor
      · intro hj
        obtain ⟨a,ha,haj⟩ := mem_image.mp hj
        exact Fin.succAbove_right_injective haj ▸ ha
      · exact fun hj => mem_image_of_mem _ hj
    simp only [w,hm,hsum,ht,he,hz]

/- Two zero coordinates permit an induction on dimension. One is set
   aside, the other certifies admissibility of the remaining vector. -/
lemma remove_one (x : Fin (n+1) → ℚ) (hz : ∑ i, x i = 0)
    {i j : Fin (n+1)} (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0)
    (ih : ∀ y : Fin n → ℚ, Admissible p q y → Mixable p q y) :
    Relation.ReflTransGen (Step p q) x (fun _ => 0) := by
  let y := fun a => x (i.succAbove a)
  have hy : ∑ a, y a = 0 := by
    rw [Fin.sum_univ_succAbove x i,hi,zero_add] at hz
    exact hz
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  have h := ih y (admissible_zero hy (i := k) (by unfold y; rw [hk,hj]))
  rw [Mixable,mean,hy,zero_div] at h
  exact restore_zero i h x hi (fun _ => rfl)

open Outside

/- In dimensions above 3p one can keep *two* separated blocks while
   averaging the unused coordinates in disjoint groups of size p. -/
theorem packed_obstruction (hp : p.Prime) (hq : q.Prime) (hn : 3*p < n)
    (x : Fin n → ℚ) (hx : Admissible p q x) (hfail : ¬Mixable p q x) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∃ (v : Fin n → ℤ) (U : Finset (Finset (Fin n))) (A B : Finset (Fin n)) (a b : ℤ),
        (∑ i, v i = 0) ∧ ¬ICan p q v ∧
        A.card = p ∧ B.card = p ∧ Disjoint A B ∧
        (∀ i ∈ A, v i = a) ∧ (∀ i ∈ B, v i = b) ∧
        (∀ r : ↥((n.primeFactors.erase p).erase q), (b : ZMod r.val) ≠ a) ∧
        (∀ S ∈ U, S.card = p ∧ Disjoint S (A ∪ B) ∧ ∃ c, ∀ i ∈ S, v i = c) ∧
        (∀ S ∈ U, ∀ T ∈ U, S ≠ T → Disjoint S T) ∧
        ((A ∪ B ∪ U.biUnion id)ᶜ).card < p := by
  intro Can ICan
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  let Regular (p : ℕ) (F : Finset ℕ) : Prop := ∀ r : ↥F, (p : ZMod r.val) ≠ 0
  let Separates {n : ℕ} (F : Finset ℕ) (v : Fin n → ℤ) (s : Finset (Fin n)) : Prop :=
    ∀ r : ↥F, ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r.val) ≠ v j
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  classical
  let F := (n.primeFactors.erase p).erase q
  have hf : F ⊆ n.primeFactors := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have hp2 := hp.two_le
  have ht : F.card ≤ n-p := by
    apply le_trans (card_le_card hf)
    by_cases h : 3 ≤ n.primeFactors.card
    · have := room (by omega : 0 < n) h
      omega
    · omega
  have hr : Regular p F := by
    intro r
    have hne := (mem_erase.mp (mem_erase.mp r.property).2).1
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_iff_eq (Nat.prime_of_mem_primeFactors (hf r.property)).ne_one]
    exact Ne.symm hne
  have hconst : ¬∀ i j, x i = x j := fun h => hfail (mix_constant (by omega) h)
  obtain ⟨v,hv⟩ := shape_exists x hconst
  have hvz := shape_sum (by omega) hv
  have hno : ¬ICan p q v := fun h => hfail (mix_shape hp.pos hq.pos hv h)
  have hs : Separates F v univ := by
    intro r
    by_contra! h
    have hd : r.val ∣ G v := by
      apply Finset.dvd_gcd
      intro ij _
      rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
      exact sub_eq_zero.mpr (h ij.1 (mem_univ _) ij.2 (mem_univ _))
    rcases (hx.resolve_left hconst) v hv r.val (Nat.prime_of_mem_primeFactors
        (hf r.property)) hd with he | he
    · exact (mem_erase.mp (mem_erase.mp r.property).2).1 he
    · exact (mem_erase.mp r.property).1 he
  let : ∀ r : ↥F, Fact r.val.Prime := fun r => ⟨Nat.prime_of_mem_primeFactors (hf r.property)⟩
  have he : n = p+(n-p) := by omega
  obtain ⟨z,hz,hc⟩ := start he hp.pos (by omega) ht hr hvz hs hno
  obtain ⟨w,i,j,hw,hij,hg⟩ := ready_pair hz he hp.two_le (by omega) hr hf hc
  obtain ⟨u,A,B,a,hu,hnu,ha,hb,hab,ha',hB⟩ := Line.from_profile he hp.pos (by omega) hr hw hij hg
  let P (t : ℕ) := ∃ (y : Fin n → ℤ) (U : Finset (Finset (Fin n))) (c d : ℤ),
    (∑ i, y i = 0) ∧ ¬ICan p q y ∧
    (∀ i ∈ A, y i = c) ∧ (∀ i ∈ B, y i = d) ∧
    (∀ r : ↥F, (d : ZMod r.val) ≠ c) ∧
    (∀ S ∈ U, S.card = p ∧ Disjoint S (A ∪ B) ∧ ∃ e, ∀ i ∈ S, y i = e) ∧
    (∀ S ∈ U, ∀ T ∈ U, S ≠ T → Disjoint S T) ∧ ((A ∪ B ∪ U.biUnion id)ᶜ).card = t
  have hex : ∃ t, P t := by
    refine ⟨_,act B u,∅,p*a,∑ j ∈ B, u j,act_sum B hu,?_,?_,?_,?_,by simp,by simp,rfl⟩
    · exact fun h => hnu (act_can hp.pos hb h)
    · intro i hi
      rw [actEq,if_neg (disjoint_left.mp hab hi),hb,ha' i hi]
    · exact fun _ h => if_pos h
    · intro r
      rw [Int.cast_mul,Int.cast_natCast]
      exact hB r
  obtain ⟨y,U,c,d,hy,hny,hA,hB,hsep,hU,hdis,hcard⟩ := Nat.find_spec hex
  refine ⟨y,U,A,B,c,d,hy,hny,ha,hb,hab,hA,hB,hsep,hU,hdis,?_⟩
  by_contra! hge
  obtain ⟨T,hT,hpT⟩ := exists_subset_card_eq hge
  have ht' : Disjoint (A ∪ B ∪ U.biUnion id) T := Disjoint.mono_right hT disjoint_compl_right
  obtain ⟨hAB,hUT⟩ := disjoint_union_left.mp ht'
  obtain ⟨hAT,hBT⟩ := disjoint_union_left.mp hAB
  have hd (S : Finset (Fin n)) (hS : S ∈ U) : Disjoint S T :=
    Disjoint.mono_left (show S ⊆ U.biUnion id from fun i hi => mem_biUnion.mpr ⟨S,hS,hi⟩) hUT
  have hlt : ((A ∪ B ∪ (insert T U).biUnion id)ᶜ).card < Nat.find hex := by
    rw [← hcard,biUnion_insert,id_eq,union_comm T,← union_assoc,card_compl,
      card_union_of_disjoint ht',card_compl,Fintype.card_fin]
    rw [card_compl,Fintype.card_fin] at hge
    omega
  apply Nat.find_min hex hlt
  refine ⟨act T y,insert T U,p*c,p*d,act_sum T hy,?_,?_,?_,?_,?_,?_,rfl⟩
  · exact fun h => hny (act_can hp.pos hpT h)
  · intro i hi
    rw [actEq,if_neg (disjoint_left.mp hAT hi),hpT,hA i hi]
  · intro i hi
    rw [actEq,if_neg (disjoint_left.mp hBT hi),hpT,hB i hi]
  · intro r heq
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast] at heq
    exact hsep r (mul_left_cancel₀ (hr r) heq)
  · intro S hS
    rcases mem_insert.mp hS with hst | hS
    · subst S
      exact ⟨hpT,hAB.symm,∑ i ∈ T, y i,fun _ h => if_pos h⟩
    · obtain ⟨hs,hs',e,he⟩ := hU S hS
      refine ⟨hs,hs',p*e,?_⟩
      intro i hi
      rw [actEq,if_neg (disjoint_left.mp (hd S hS) hi),hpT,he i hi]
  · intro S hS R hR hne
    rcases mem_insert.mp hS with he | hS
    · subst S
      exact (hd R ((mem_insert.mp hR).resolve_left (Ne.symm hne))).symm
    · rcases mem_insert.mp hR with he | hR
      · subst R
        exact hd S hS
      · exact hdis S hS R hR hne

namespace Runs

theorem threshold_29 : M 29 31 = 33 := by
  have hc : C 29 ≤ 33 := by
    unfold C
    refine Nat.add_le_add (by decide : 1 ≤ 1) (show _ ≤ 32 from ?_)
    apply Finset.sup_le
    intro m hm
    change m ≤ 32
    rcases mem_insert.mp hm with rfl | hm
    · decide
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    obtain ⟨_,hu⟩ := mem_Icc.mp hm
    by_contra! hx
    have ht : m.primeFactors.card < 6 := by
      by_contra! hge
      have h1 : (2:ℕ)^6 ≤ m :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans
          ((pow_card_le_prod m.primeFactors id 2
            (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le)).trans
            (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)))
      omega
    have he : m = 33 := by omega
    have h1 : (3:ℕ)^5 ≤ m := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show 5 ≤ m.primeFactors.card by omega))
      apply le_trans (pow_card_le_prod m.primeFactors id 3 ?_)
      · exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
      intro r hr
      have h2 := (Nat.prime_of_mem_primeFactors hr).two_le
      have h3 : r ≠ 2 := by
        intro h
        have hd := Nat.dvd_of_mem_primeFactors hr
        rw [he,h] at hd
        exact (by decide : ¬2 ∣ 33) hd
      change 3 ≤ r
      omega
    omega
  unfold M
  rw [show min (31+2) (2*29+1) = 33 by decide,max_eq_right hc]

theorem below_33 : ¬GoodFrom 29 31 32 := by
  have h := lower_bound (p := 29) (q := 31) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rwa [threshold_29] at h

lemma length_bound (L : List ℕ) : L.count 29 + L.count 31 ≤ L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = 29
    · subst a
      simp
      omega
    by_cases h' : a = 31
    · subst a
      simp
      omega
    simp [h,h']
    omega

theorem critical_schedule {s : Finset (Fin 33)} (hs : s.card = 31) {b : Fin 33}
    (hb : b ∉ s) :
    let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
    let live {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
      ¬ ∀ i ∈ s, ∀ j ∈ s, v i = v j
    let Schedule {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      List.foldr (fun r (P : (Fin n → ℤ) → Prop) u => ∃ s : Finset (Fin n),
        s.card = r ∧ (s.card = p ∨ s.card = q) ∧ live s u ∧ P (act s u))
        (fun u => u = fun _ => 0) L v
    let exampleVec {n : ℕ} (b : Fin n) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
      if i ∈ s then 1 else if i = b then -(s.card:ℤ) else 0
    let Cheap {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) (L : List ℕ) : Prop :=
      ∀ M : List ℕ, Schedule p q v M → L.length ≤ M.length
    let HasRun (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ A B : List ℕ, L = A ++ List.replicate t q ++ B
    let Starts (q t : ℕ) (L : List ℕ) : Prop :=
      ∃ B : List ℕ, L = List.replicate t q ++ B
    let x : Fin 33 → ℚ := fun i => (exampleVec b s i : ℚ)
    Admissible 29 31 x ∧ (Mixable 29 31 x →
      ∃ L, Schedule 29 31 (exampleVec b s) L ∧ Cheap 29 31 (exampleVec b s) L ∧
        8 ≤ L.length ∧ HasRun 29 3 L ∧ (Starts 31 5 L ∨ HasRun 31 6 L)) := by
  intro act live Schedule exampleVec Cheap HasRun Starts x
  obtain ⟨hz,ha,_⟩ := example_properties (p := 29) (by decide) (by decide) hs hb
  refine ⟨ha,?_⟩
  intro h
  obtain ⟨L,hL,hc⟩ := shortest (ends_of_mix (by decide : 0 < 29) (by decide : 0 < 31) hz h)
  obtain ⟨h1,h2⟩ := schedules_29 hs hb hL hc
  refine ⟨L,hL,hc,?_,h1,h2⟩
  have h3 : 3 ≤ L.count 29 := by
    obtain ⟨A,B,he⟩ := h1
    rw [he,List.count_append,List.count_append]
    simp
    omega
  have h5 : 5 ≤ L.count 31 := by
    rcases h2 with ⟨B,he⟩ | ⟨A,B,he⟩
    · rw [he,List.count_append]
      simp
    · rw [he,List.count_append,List.count_append]
      simp
      omega
  exact le_trans (Nat.add_le_add h3 h5) (length_bound L)

end Runs

end FiniteAverage

namespace OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R2

open FiniteAverage

/- The first question has just one rational parameter. The first q entries
   have the value determined by centring. All later entries are t,
   except for one t+1. It suffices to fit the support in a q-set. -/
def H1 : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
    M p q ≤ n → n ≤ 2*p →
    ∀ t : ℚ, -(1:ℚ)/2 ≤ t → t < 0 → (∀ r ∈ n.primeFactors.erase p, ¬r ∣ t.den) →
    let x : Fin n → ℚ := fun j =>
      if j.val < q then -(1 + ((n : ℚ)-q)*t)/q else if j.val = q then t+1 else t
    ∃ (z : Fin n → ℚ) (S : Finset (Fin n)),
      Relation.ReflTransGen (Step p q) x z ∧ S.card = q ∧ ∀ j ∉ S, z j = 0

/- In the remaining dimensions all but fewer than p positions lie in
   constant p-blocks. Two specified blocks differ modulo every prime
   dividing n outside the averaging primes. Only one zero-sum group
   needs to be reached. -/
def H2 : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q → 3*p < n →
    ∀ (v : Fin n → ℤ) (U : Finset (Finset (Fin n))) (A B : Finset (Fin n)) (a b : ℤ),
    (∑ i, v i = 0) → A.card = p → B.card = p → Disjoint A B →
    (∀ i ∈ A, v i = a) → (∀ i ∈ B, v i = b) →
    (∀ r : ↥((n.primeFactors.erase p).erase q), (b : ZMod r.val) ≠ a) →
    (∀ S ∈ U, S.card = p ∧ Disjoint S (A ∪ B) ∧ ∃ c, ∀ i ∈ S, v i = c) →
    (∀ S ∈ U, ∀ T ∈ U, S ≠ T → Disjoint S T) →
    ((A ∪ B ∪ U.biUnion id)ᶜ).card < p →
    ∃ (z : Fin n → ℚ) (S : Finset (Fin n)),
      Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) z ∧
      (S.card = p ∨ S.card = q) ∧ ∑ i ∈ S, z i = 0

variable {n p q : ℕ}

lemma permute_path (σ : Equiv.Perm (Fin n)) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Step p q) x y) :
    Relation.ReflTransGen (Step p q) (fun i => x (σ i)) (fun i => y (σ i)) := by
  let f := fun v : Fin n → ℚ => fun i => v (σ i)
  have hs : Step p q ≤ Function.onFun (Step p q) f := by
    intro a b hab
    obtain ⟨s,hs,he⟩ := hab
    refine ⟨s.image σ.symm,?_,?_⟩
    · rw [card_image_of_injective _ σ.symm.injective]
      exact hs
    intro i
    have hm : i ∈ s.image σ.symm ↔ σ i ∈ s := by
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        simpa using hj
      · intro hi
        exact mem_image.mpr ⟨σ i,hi,σ.symm_apply_apply i⟩
    dsimp only [f]
    rw [he,card_image_of_injective _ σ.symm.injective,sum_image σ.symm.injective.injOn]
    simp only [hm,Equiv.apply_symm_apply]
  exact Relation.ReflTransGen.lift f hs _ _ h

lemma align (A : Finset (Fin n)) (i : Fin n) (ha : A.card = q) (hi : i ∉ A) :
    ∃ σ : Equiv.Perm (Fin n), (∀ j, (σ j).val < q ↔ j ∈ A) ∧
      ∀ j, (σ j).val = q ↔ j = i := by
  have hqn : q < n := by
    have h := card_le_univ (insert i A)
    rw [card_insert_of_notMem hi,ha,Fintype.card_fin] at h
    omega
  let k : Fin n := ⟨q,hqn⟩
  let B := Iio k
  have hc : A.card = B.card := by rw [ha,show B = Iio k from rfl,Fin.card_Iio]
  let g : {j // j ∈ A} ≃ {j // j ∈ B} := Finset.equivOfCardEq hc
  let e := g.extendSubtype
  have h1 : e i ∉ B := g.extendSubtype_not_mem _ hi
  have h2 : k ∉ B := by simp [B]
  let σ := e.trans (Equiv.swap (e i) k)
  have he : σ i = k := by simp [σ]
  refine ⟨σ,?_,?_⟩
  · intro j
    change σ j < k ↔ j ∈ A
    rw [← mem_Iio]
    change σ j ∈ B ↔ j ∈ A
    have hm : σ j ∈ B ↔ e j ∈ B := by
      change Equiv.swap (e i) k (e j) ∈ B ↔ e j ∈ B
      by_cases h : e j = e i
      · rw [h,Equiv.swap_apply_left]
        exact iff_of_false h2 h1
      by_cases h' : e j = k
      · rw [h',Equiv.swap_apply_right]
        exact iff_of_false h1 h2
      rw [Equiv.swap_apply_of_ne_of_ne h h']
    rw [hm]
    exact ⟨fun h => Classical.byContradiction (fun hh => g.extendSubtype_not_mem j hh h),
      fun h => g.extendSubtype_mem j h⟩
  · intro j
    change (σ j).val = k.val ↔ j = i
    rw [← Fin.ext_iff,← he,σ.injective.eq_iff]

lemma on_block (h : H1) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (hpq : p < q) (hM : M p q ≤ n) (hn : n ≤ 2*p)
    (A : Finset (Fin n)) (i : Fin n) (ha : A.card = q) (hi : i ∉ A)
    (t : ℚ) (hl : -(1:ℚ)/2 ≤ t) (hu : t < 0) (ht : ∀ r ∈ n.primeFactors.erase p, ¬r ∣ t.den) :
    let x : Fin n → ℚ := fun j =>
      if j ∈ A then -(1 + ((n : ℚ)-q)*t)/q else if j = i then t+1 else t
    ∃ (z : Fin n → ℚ) (S : Finset (Fin n)),
      Relation.ReflTransGen (Step p q) x z ∧ S.card = q ∧ ∀ j ∉ S, z j = 0 := by
  obtain ⟨σ,hσ,hσ'⟩ := align A i ha hi
  obtain ⟨z,S,hpath,hs,hout⟩ := h p q n hp hq op oq hpq hM hn t hl hu ht
  refine ⟨fun j => z (σ j),S.image σ.symm,?_,?_,?_⟩
  · simpa only [hσ,hσ'] using permute_path σ hpath
  · rw [card_image_of_injective _ σ.symm.injective,hs]
  · intro j hj
    exact hout _ (fun h => hj (mem_image.mpr ⟨_,h,σ.symm_apply_apply j⟩))

lemma pair_total (hqn : q+2 ≤ n)
    (v : Fin n → ℤ) (A : Finset (Fin n)) (i : Fin n) (b y : ℤ)
    (hv : ∑ j, v j = 0) (ha : A.card = q) (hi : i ∉ A)
    (hb : ∀ j ∈ A, v j = b) (hy : ∀ j ∉ A, j ≠ i → v j = y) :
    (q : ℤ)*b + ((n : ℤ)-q)*y + (v i-y) = 0 := by
  have hic := mem_compl.mpr hi
  have h : ∀ j ∈ Aᶜ.erase i, v j = y := fun j hj =>
    hy j (mem_compl.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1
  have hh := A.sum_add_sum_compl v
  rw [hv,sum_eq_card_nsmul hb,nsmul_eq_mul,← sum_erase_add _ _ hic,
    sum_eq_card_nsmul h,nsmul_eq_mul,card_erase_of_mem hic,card_compl,Fintype.card_fin,
    ha,Nat.cast_sub (by omega : 1 ≤ n-q),Nat.cast_sub (by omega : q ≤ n),Nat.cast_one] at hh
  linear_combination hh

/- Repeating a q-move, with an ordinary outside entry becoming the
   exceptional entry, sends t to u with
   (1+n*t)*u = -(1+(n-q)*t).
   From a nonnegative t one reaches a negative one. Below -1/2
   the next parameter is already in the desired interval. -/
lemma parameter_range {N Q : ℚ} (hq : 0 < Q) (hk : Q+2 ≤ N) (hn : N < 2*Q)
    (P : ℚ → Prop)
    (base : ∀ t, -(1:ℚ)/2 ≤ t → t < 0 → P t)
    (step : ∀ t, (∀ u, (1+N*t)*u = -(1+(N-Q)*t) → P u) → P t) :
    ∀ t, P t := by
  have neg (t : ℚ) (ht : t < 0) : P t := by
    by_cases h : -(1:ℚ)/2 ≤ t
    · exact base t h ht
    apply step t
    intro u hu
    have ha : 1+N*t < 0 := by nlinarith [mul_neg_of_pos_of_neg hq ht]
    have hb : 1+(N-Q)*t < 0 := by nlinarith
    apply base
    · apply le_of_mul_le_mul_left _ (neg_pos.mpr ha)
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hn) ht]
    · by_contra! h'
      exact (mul_nonpos_of_nonpos_of_nonneg ha.le h').not_gt (hu.symm ▸ neg_pos.mpr hb)
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · exact neg t ht
  apply step t
  intro u hu
  apply neg
  have ha : 0 < 1+N*t := by nlinarith
  have hb : 0 < 1+(N-Q)*t := by nlinarith
  by_contra! h'
  exact (mul_nonneg ha.le h').not_gt (hu.symm ▸ neg_neg_of_pos hb)

/- The same move on integer data preserves the exceptional difference
   modulo each prime dividing n. -/
lemma change_pair (hq : 0 < q) (hqn : q+2 ≤ n) (hn : n < 2*q)
    (hf : (n.primeFactors.erase p).Nonempty)
    (v : Fin n → ℤ) (A : Finset (Fin n)) (i : Fin n) (b y : ℤ)
    (hv : ∑ j, v j = 0) (ha : A.card = q) (hi : i ∉ A)
    (hb : ∀ j ∈ A, v j = b) (hy : ∀ j ∉ A, j ≠ i → v j = y)
    (hsep : ∀ r : ↥(n.primeFactors.erase p), (v i : ZMod r.val) ≠ y)
    (t : ℚ) (htt : t = (y : ℚ)/↑(v i-y)) :
    let Can {n : ℕ} (p q : ℕ) (x : Fin n → ℚ) : Prop :=
      Relation.ReflTransGen (Step p q) x (fun _ => 0)
    let ICan {n : ℕ} (p q : ℕ) (v : Fin n → ℤ) := Can p q (fun i => (v i : ℚ))
    ∀ (_hnext : ∀ u : ℚ, (1+n*t)*u = -(1+((n:ℚ)-q)*t) →
        ∀ (w : Fin n → ℤ) (S : Finset (Fin n)) (j : Fin n) (c z : ℤ),
        (∑ k, w k = 0) → S.card = q → j ∉ S → (∀ k ∈ S, w k = c) →
        (∀ k ∉ S, k ≠ j → w k = z) →
        (∀ r : ↥(n.primeFactors.erase p), (w j : ZMod r.val) ≠ z) →
        u = (z:ℚ)/↑(w j-z) → ICan p q w),
    ICan p q v := by
  intro Can ICan hnext
  let act {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
    if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have actEq (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : act s v i =
      if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i := rfl
  let d := v i-y
  have he : (q : ℤ)*b + ((n : ℤ)-q)*y + d = 0 := pair_total hqn v A i b y hv ha hi hb hy
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Aᶜ.erase i).card by
    rw [card_erase_of_mem (mem_compl.mpr hi),card_compl,Fintype.card_fin,ha]
    omega)
  obtain ⟨hji,hjc⟩ := mem_erase.mp hj
  have hjA := mem_compl.mp hjc
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (s := A) (show n-q-1 ≤ A.card by omega)
  let S := (insert j B)ᶜ
  have hs : S.card = q := by
    unfold S
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (fun h => hjA (hB h))]
    omega
  have hjS : j ∉ S := fun h => mem_compl.mp h (mem_insert_self _ _)
  have hw : act S v j - (q:ℤ)*b = d + n*y := by
    rw [actEq,if_neg hjS,hs,hy j hjA hji]
    linear_combination -he
  have hr (r : ↥(n.primeFactors.erase p)) : (d : ZMod r.val) ≠ 0 := by
    unfold d
    rw [Int.cast_sub]
    exact sub_ne_zero.mpr (hsep r)
  have hr' (r : ↥(n.primeFactors.erase p)) : (↑(d + (n:ℤ)*y) : ZMod r.val) ≠ 0 := by
    have hdv := Nat.dvd_of_mem_primeFactors (mem_erase.mp r.property).2
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hdv,
      zero_mul,add_zero]
    exact hr r
  obtain ⟨r,hrm⟩ := hf
  have hd : (d : ℚ) ≠ 0 := by
    have hd : d ≠ 0 := fun h => hr ⟨r,hrm⟩ (by rw [h,Int.cast_zero])
    exact_mod_cast hd
  have hd' : (d : ℚ)+(n:ℚ)*y ≠ 0 := by
    have hd : d+(n:ℤ)*y ≠ 0 := fun h => hr' ⟨r,hrm⟩ (by rw [h,Int.cast_zero])
    exact_mod_cast hd
  let u := ((q:ℚ)*b)/((d:ℚ)+n*y)
  have hu : (1+n*t)*u = -(1+((n:ℚ)-q)*t) := by
    have hc : (q : ℚ)*b + ((n : ℚ)-q)*y + d = 0 := by exact_mod_cast he
    change t = (y:ℚ)/d at htt
    unfold u
    rw [htt]
    field_simp
    linear_combination hc
  apply Outside.act_can_q hq hs
  refine hnext u hu (act S v) S j (∑ k ∈ S, v k) (q*b) (act_sum S hv) hs hjS
    (fun _ h => if_pos h) ?_ ?_ ?_
  · intro k hk hkj
    have hkB := (mem_insert.mp (notMem_compl.mp hk)).resolve_left hkj
    rw [actEq,if_neg hk,hs,hb k (hB hkB)]
  · intro r
    rw [← sub_ne_zero,← Int.cast_sub,hw]
    exact hr' r
  · unfold u
    rw [hw,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]

lemma near (nearCase : H1) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (hpq : p < q) (hM : M p q ≤ n) (hn : n ≤ 2*p)
    (x : Fin n → ℚ) (hx : Admissible p q x) : Mixable p q x := by
  have hqn : q+2 ≤ n := by unfold M at hM; omega
  have hp2 := hp.two_le
  have hf : (n.primeFactors.erase p).Nonempty := by
    by_cases he : n = 2*p
    · have h2 : 2 ≠ p := by have := Nat.odd_iff.mp op; omega
      exact ⟨2,mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two,by rw [he]; exact dvd_mul_right _ _,by omega⟩⟩⟩
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hne : r ≠ p := fun h => between (by omega : p < n) (by omega) he (h ▸ hd)
    exact ⟨r,mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩⟩
  let P (t : ℚ) := ∀ (v : Fin n → ℤ) (A : Finset (Fin n)) (i : Fin n) (b y : ℤ),
    (∑ j, v j = 0) → A.card = q → i ∉ A → (∀ j ∈ A, v j = b) →
    (∀ j ∉ A, j ≠ i → v j = y) → (∀ r : ↥(n.primeFactors.erase p), (v i : ZMod r.val) ≠ y) →
    t = (y:ℚ)/↑(v i-y) → Relation.ReflTransGen (Step p q) (fun j => (v j : ℚ)) (fun _ => 0)
  have hall : ∀ t, P t := by
    refine parameter_range (N := n) (Q := q) (by exact_mod_cast hq.pos)
      (by exact_mod_cast hqn) (by exact_mod_cast (show n < 2*q by omega)) P ?_ ?_
    · intro t hlow hhigh v A i b y hv ha hi hb hy hsep htt
      subst t
      let d := v i - y
      have hres (r : ℕ) (hr : r ∈ n.primeFactors.erase p) : (d : ZMod r) ≠ 0 := by
        rw [show (d : ZMod r) = v i - (y : ZMod r) by unfold d; rw [Int.cast_sub]]
        exact sub_ne_zero.mpr (hsep ⟨r,hr⟩)
      have hd : d ≠ 0 := by
        obtain ⟨r,hr⟩ := hf
        intro h
        exact hres r hr (by rw [h,Int.cast_zero])
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
      have hq' : (q : ℚ) ≠ 0 := by have := hq.pos; positivity
      let t := (y : ℚ)/d
      have ht (r : ℕ) (hr : r ∈ n.primeFactors.erase p) : ¬r ∣ t.den := by
        intro h
        apply hres r hr
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        have hdiv : (t.den : ℤ) ∣ d := by
          unfold t
          rw [Rat.intCast_div_eq_divInt]
          exact Rat.den_dvd _ _
        exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hdiv
      let w : Fin n → ℚ := fun j =>
        if j ∈ A then -(1 + ((n : ℚ)-q)*t)/q else if j = i then t+1 else t
      have he : (q : ℤ)*b + ((n : ℤ)-q)*y + d = 0 := pair_total hqn v A i b y hv ha hi hb hy
      have hscale (j : Fin n) : (v j : ℚ) = d*w j := by
        unfold w t
        by_cases hj : j ∈ A
        · rw [if_pos hj,hb _ hj]
          have hc : (q : ℚ)*b + ((n : ℚ)-q)*y + d = 0 := by exact_mod_cast he
          field_simp
          linear_combination hc
        rw [if_neg hj]
        by_cases hji : j = i
        · rw [if_pos hji,hji]
          field_simp
          unfold d
          push_cast
          ring
        · rw [if_neg hji,hy j hj hji]
          field_simp
      have hw : ∑ j, w j = 0 := by
        apply mul_left_cancel₀ hd'
        rw [mul_zero,Finset.mul_sum,sum_congr rfl (fun j _ => (hscale j).symm),
          ← Int.cast_sum,hv,Int.cast_zero]
      obtain ⟨z,S,hpath,hsize,hout⟩ := on_block nearCase hp hq op oq hpq hM hn A i ha hi t hlow hhigh ht
      rw [funext hscale]
      exact scale_can (d:ℚ) (support_finish hp.pos hq.pos hw hpath hsize hout)
    · intro t hnext v A i b y hv ha hi hb hy hsep htt
      exact change_pair hq.pos hqn (by omega) hf v A i b y hv ha hi hb hy hsep t htt hnext
  refine Outside.near_threshold hp hq op oq hpq hM hn ?_ x hx
  intro v A i b y hv ha hi hb hy hsep
  exact hall _ v A i b y hv ha hi hb hy hsep rfl

/- Averaging a zero-sum group creates at least two zero entries. -/
lemma group_finish {v : Fin (n+1) → ℤ} (hv : ∑ i, v i = 0)
    (hp : p.Prime) (hq : q.Prime)
    (ih : ∀ y : Fin n → ℚ, Admissible p q y → Mixable p q y)
    {z : Fin (n+1) → ℚ} {S : Finset (Fin (n+1))}
    (hpath : Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) z)
    (hs : S.card = p ∨ S.card = q) (hz : ∑ i ∈ S, z i = 0) :
    Relation.ReflTransGen (Step p q) (fun i => (v i : ℚ)) (fun _ => 0) := by
  have hc : 1 < S.card := by have := hp.two_le; have := hq.two_le; omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hc
  let w := fun k => if k ∈ S then (∑ i ∈ S, z i) / S.card else z k
  have step : Step p q z w := ⟨S,hs,fun _ => rfl⟩
  have h := hpath.tail step
  have hw : ∑ i, w i = 0 := by rw [sum_path hp.pos hq.pos h,← Int.cast_sum,hv,Int.cast_zero]
  exact h.trans (remove_one w hw hij (by simp [w,hi,hz]) (by simp [w,hj,hz]) ih)

theorem large (farCase : H2) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (hpq : p < q) (hn : 2*p < n) (x : Fin n → ℚ) (hx : Admissible p q x) :
    Mixable p q x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n (3*p) with h | h | h
    · exact between_two_and_three hn h hp hq op oq hpq x hx
    · exact at_three_p h hp hq op hpq x hx
    cases n with
    | zero => omega
    | succ n =>
      by_contra hno
      obtain ⟨v,U,A,B,a,b,hv,hw,ha,hb,hab,hA,hB,hd,hU,hdis,hrest⟩ :=
        packed_obstruction hp hq h x hx hno
      obtain ⟨z,S,hpath,hs,hz⟩ := farCase p q (n+1) hp hq op oq hpq h
        v U A B a b hv ha hb hab hA hB hd hU hdis hrest
      exact hw (group_finish hv hp hq (ih n (by omega) (by omega)) hpath hs hz)

/- These two remaining tasks are exact characterisations of their
   respective ranges. In particular, the modular restrictions on the
   normal forms ensure admissibility without an extra assumption. -/
lemma uniform_residue {r : ℕ} {x : Fin n → ℚ} {v : Fin n → ℤ}
    (i : Fin n) (hv : IsPrimitiveShape x v) (hr : r.Prime) (hd : r ∣ G v) :
    r ∣ n ∧ (v i : ZMod r) ≠ 0 ∧ ∀ j, (v j : ZMod r) = v i := by
  let : Fact r.Prime := ⟨hr⟩
  have he (j : Fin n) : (v j : ZMod r) = v i := by
    have h : r ∣ (v j - v i).natAbs := hd.trans (Finset.gcd_dvd (mem_univ (j,i)))
    apply sub_eq_zero.mp
    rw [← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h)
  have hi : (v i : ZMod r) ≠ 0 := by
    intro hz
    apply hr.not_dvd_one
    rw [← hv.1]
    apply Finset.dvd_gcd
    intro j _
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (he j).trans hz
  refine ⟨?_,hi,he⟩
  have hsum : ∑ j, (v j : ZMod r) = 0 := by
    rw [← Int.cast_sum,shape_sum (by have := i.isLt; omega) hv,Int.cast_zero]
  rw [sum_eq_card_nsmul (fun j _ => he j),card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hsum).resolve_right hi)

theorem near_iff : H1 ↔
    ∀ p q n : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
    M p q ≤ n → n ≤ 2*p → ∀ x : Fin n → ℚ, Admissible p q x → Mixable p q x := by
  constructor
  · intro h p q n hp hq op oq hpq hM hn x hx
    exact near h hp hq op oq hpq hM hn x hx
  intro h p q n hp hq op oq hpq hM hn t _ _ ht
  have hqn : q+2 ≤ n := by unfold M at hM; omega
  let i : Fin n := ⟨q,by omega⟩
  let A := Iio i
  have ha : A.card = q := Fin.card_Iio _
  have hi : i ∉ A := by simp [A]
  let b := -(1 + ((n : ℚ)-q)*t)/q
  let x : Fin n → ℚ := fun j => if j ∈ A then b else if j = i then t+1 else t
  have hx (j : Fin n) (hj : j ∈ Aᶜ.erase i) : x j = t := by
    obtain ⟨hji,hjc⟩ := mem_erase.mp hj
    simp [x,hji,mem_compl.mp hjc]
  have hxi : x i = t+1 := by simp [x,hi]
  have hz : ∑ j, x j = 0 := by
    have hq0 : (q : ℚ) ≠ 0 := by have := hq.pos; positivity
    rw [← A.sum_add_sum_compl x,
      sum_eq_card_nsmul (fun j hj => show x j = b from if_pos hj),nsmul_eq_mul,
      ← sum_erase_add _ _ (mem_compl.mpr hi),sum_eq_card_nsmul hx,nsmul_eq_mul,
      card_erase_of_mem (mem_compl.mpr hi),card_compl,Fintype.card_fin,ha,hxi,
      Nat.cast_sub (by omega : 1 ≤ n-q),Nat.cast_sub (by omega : q ≤ n),Nat.cast_one]
    unfold b
    field_simp
    ring
  have hm : mean x = 0 := by rw [mean,hz,zero_div]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Aᶜ.erase i).card by
    rw [card_erase_of_mem (mem_compl.mpr hi),card_compl,Fintype.card_fin,ha]
    omega)
  have hadm : Admissible p q x := by
    right
    intro v hv r hr hd
    by_cases hpr : r = p
    · exact Or.inl hpr
    exfalso
    let : Fact r.Prime := ⟨hr⟩
    obtain ⟨hdv,h0,he⟩ := uniform_residue j hv hr hd
    have ht0 : (t.den : ZMod r) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact ht r (mem_erase.mpr ⟨hpr,Nat.mem_primeFactors.mpr ⟨hr,hdv,by omega⟩⟩)
    obtain ⟨c,_,hc⟩ := hv.2
    have hc1 : t+1 = c*(v i:ℚ) := by rw [← hc,hm,sub_zero,hxi]
    have hc2 : t = c*(v j:ℚ) := by rw [← hc,hm,sub_zero,hx j hj]
    have hd1 : (1:ℚ) = c*((v i:ℚ)-v j) := by linear_combination hc1 - hc2
    have hrepr : (v j:ℚ) = t*((v i:ℚ)-v j) := by
      rw [hc2]
      linear_combination (v j:ℚ)*hd1
    have heq : (t.den : ℤ)*v j = t.num*(v i-v j) := by
      have hh : (t.den : ℚ)*v j = (t.num : ℚ)*((v i : ℚ)-v j) := by
        calc
          _ = (t.den:ℚ)*(t*((v i:ℚ)-v j)) := congrArg ((t.den:ℚ) * ·) hrepr
          _ = _ := by rw [← mul_assoc,Rat.den_mul_eq_num]
      exact_mod_cast hh
    have hmod := congrArg (fun z : ℤ => (z : ZMod r)) heq
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,he i,sub_self,mul_zero] at hmod
    exact mul_ne_zero ht0 h0 hmod
  have hmix := h p q n hp hq op oq hpq hM hn x hadm
  rw [Mixable,hm] at hmix
  refine ⟨fun _ => 0,A,?_,ha,fun _ _ => rfl⟩
  simpa only [x,b,A,mem_Iio,Fin.lt_def,Fin.ext_iff,i] using hmix

theorem large_iff : H2 ↔
    ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q → GoodFrom p q (2*p+1) := by
  constructor
  · intro h p q hp hq op oq hpq n hn x hx
    exact large h hp hq op oq hpq hn x hx
  intro h p q n hp hq op oq hpq hn v U A B a b hv ha hb _ hA hB hsep _ _ _
  let x := fun i => (v i : ℚ)
  have hm : mean x = 0 := mean_zero hv
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by rw [ha]; exact hp.pos)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < B.card by rw [hb]; exact hp.pos)
  have hadm : Admissible p q x := by
    right
    intro w hw r hr hd
    by_contra! hbad
    let : Fact r.Prime := ⟨hr⟩
    obtain ⟨hdv,h0,he⟩ := uniform_residue i hw hr hd
    have hne : (b : ZMod r) ≠ a :=
      hsep ⟨r,mem_erase.mpr ⟨hbad.2,mem_erase.mpr
        ⟨hbad.1,Nat.mem_primeFactors.mpr ⟨hr,hdv,by omega⟩⟩⟩⟩
    obtain ⟨c,_,hc⟩ := hw.2
    have hc1 : (a:ℚ) = c*(w i:ℚ) := by rw [← hc,hm,sub_zero]; exact congrArg Int.cast (hA i hi).symm
    have hc2 : (b:ℚ) = c*(w j:ℚ) := by rw [← hc,hm,sub_zero]; exact congrArg Int.cast (hB j hj).symm
    have heq : b*w i = a*w j := by
      have hh : (b:ℚ)*w i = (a:ℚ)*w j := by rw [hc1,hc2]; ring
      exact_mod_cast hh
    have hmod := congrArg (fun z : ℤ => (z : ZMod r)) heq
    simp only [Int.cast_mul,he j] at hmod
    exact hne (mul_right_cancel₀ h0 hmod)
  have hmix := h p q hp hq op oq hpq n (by omega) x hadm
  rw [Mixable,hm] at hmix
  exact ⟨_,A,hmix,Or.inl ha,by simp⟩

theorem main : H1 → H2 → type_of% @OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028.main := by
  intro h₁ h₂ p q hp hq op oq hpq
  refine ⟨?_,lower_bound hp hq op oq hpq⟩
  intro n hn x hx
  rcases le_or_gt n (2*p) with h | h
  · exact near h₁ hp hq op oq hpq hn h x hx
  · exact large h₂ hp hq op oq hpq h x hx

end OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R2
