import OMAStatements.S_oeis_a369825_c2

-- Reduction oeis-a369825-c2.R1 of OEIS A369825, comment (i).
-- Credit: @thatoneguy006
-- OEIS Foundation, CC BY-SA 4.0. Sequence by D.J. Sycamore and M. De Vlieger.
-- Thanks to @AlfredMelson for the corrected statement, @huynd2210 for
-- the parity-strand perspective and @isaiahadams7 for the prefix check.

namespace OMA.R_oeis_a369825_c2_R1

open OMA.S_oeis_a369825_c2 UniqueFactorizationMonoid

/-- A prime lag radical D means the lag is a prime power. If the first
D-1 multiples of R/D are already taken, a new prime must enter on the
other strand at k+4. Here L ends just before choosing a(k+3). -/
def H1 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    let L := history (k + 2)
    let R := radical L.prod
    let D := radical (a (k + 1))
    D.Prime → (∀ p : ℕ, p.Prime → p < D → p ∣ R) →
    (∀ i : ℕ, 0 < i → i < D → R / D * i ∈ L) →
    ∃ p : ℕ, p.Prime ∧ p ∣ a (k + 4) ∧ ¬ p ∣ L.prod

/-- For composite D inspect only the rows indexed by its prime
divisors. Row q asks for q-1 previous entries, each scaled by R/q.
These are a subset of the D-1 tests against the actual selector.
The claim of a new prime under this weaker test is conjectural. -/
def H2 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    let L := history (k + 2)
    let R := radical L.prod
    let D := radical (a (k + 1))
    1 < D → ¬ D.Prime → (∀ p : ℕ, p.Prime → p < D → p ∣ R) →
    (∀ q : ℕ, q.Prime → q ∣ D → ∀ i : ℕ, 0 < i → i < q → R / q * i ∈ L) →
    ∃ p : ℕ, p.Prime ∧ p ∣ a (k + 4) ∧ ¬ p ∣ L.prod

lemma append_term (j : ℕ) : history (j + 1) = history j ++ [a (j + 1)] := by
  unfold a
  rw [history, List.getLastD_concat]

lemma hist_len (j : ℕ) : (history j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [append_term j, List.length_append, ih, List.length_singleton]

lemma lag (k : ℕ) :
    (history (k + 2))[(history (k + 2)).length - 2]! = a (k + 1) := by
  rw [hist_len, Nat.add_sub_cancel, append_term (k + 1), append_term k]
  rw [getElem!_pos (history k ++ [a (k + 1)] ++ [a (k + 2)]) k (by simp [hist_len]),
    List.getElem_append_left (by simp [hist_len]),
    List.getElem_append_right (by simp [hist_len])]
  simp [hist_len]

lemma greedy (k : ℕ) : a (k + 3) = nextTerm (history (k + 2)) := by
  unfold a
  rw [history, List.getLastD_concat]
  simp

lemma earlier {L : List ℕ} {m : ℕ} (hm : 0 < m) (hd : quotient L ∣ m)
    (hlt : m < nextTerm L) : m ∈ L := by
  by_contra h
  apply hlt.not_ge
  unfold nextTerm
  exact Nat.sInf_le (show m ∈ {x : ℕ | 0 < x ∧ quotient L ∣ x ∧ x ∉ L} from ⟨hm, hd, h⟩)

lemma check_rad {x d : ℕ}
    (h : x ≠ 0 ∧ d ∣ 210 ∧ d ∣ x ∧ x ∣ d ^ 32) : radical x = d := by
  obtain ⟨hx, hd, hdx, hxd⟩ := h
  have hs210 : Squarefree (210 : ℕ) :=
    (Nat.squarefree_mul (show Nat.Coprime 6 35 by decide)).mpr
      ⟨(Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).mpr
          ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩,
        (Nat.squarefree_mul (show Nat.Coprime 5 7 by decide)).mpr
          ⟨(show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 7 by norm_num).squarefree⟩⟩
  have hs := hs210.squarefree_of_dvd hd
  apply Nat.dvd_antisymm
  · have hpow := radical_dvd_radical hxd (pow_ne_zero _ hs.ne_zero)
    rw [radical_pow d (by decide : (32 : ℕ) ≠ 0)] at hpow
    exact hpow.trans radical_dvd_self
  · exact (dvd_radical_iff hs.isRadical hx).mpr hdx

-- The bounded certificate checks every rejected candidate, as well as
-- both radicals, using exact divisibilities instead of factoring products.
lemma initial_hits (k : ℕ) (hk : k < 14) :
    radical (a (k + 1)) = radical (history (k + 2)).prod ↔
      k + 3 = 4 ∨ k + 3 = 7 ∨ k + 3 = 16 := by
  let s : List ℕ := [1, 2, 4, 3, 6, 8, 5, 15, 12, 10, 20, 9, 18, 30, 25, 7]
  let rs : List ℕ := [2, 2, 6, 6, 6, 30, 30, 30, 30, 30, 30, 30, 30, 30]
  let ds : List ℕ := [1, 2, 2, 3, 6, 2, 5, 15, 6, 10, 10, 3, 6, 30]
  have cert : ∀ j : Fin 14,
      let l := s.take (j.val + 2)
      let x := s[j.val + 2]!
      let y := l[l.length - 2]!
      let r := rs[j.val]!
      let d := ds[j.val]!
      (l.prod ≠ 0 ∧ r ∣ 210 ∧ r ∣ l.prod ∧ l.prod ∣ r ^ 32) ∧
      (y ≠ 0 ∧ d ∣ 210 ∧ d ∣ y ∧ y ∣ d ^ 32) ∧
      (0 < x ∧ r / d ∣ x ∧ x ∉ l) ∧ x ≤ 30 ∧
      (∀ m : Fin 31, 0 < m.val → m.val < x → r / d ∣ m.val → m.val ∈ l) ∧
      (d = r ↔ j.val + 3 = 4 ∨ j.val + 3 = 7 ∨ j.val + 3 = 16) := by
    unfold s rs ds
    decide +kernel
  have prefix_ok (i : ℕ) (hi : i ≤ 14) : history (i + 2) = s.take (i + 2) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨hr, hd, hx, hle, hmin, _⟩ := cert ⟨i, hi⟩
      have hlt : i + 2 < s.length := by change i + 2 < 16; omega
      rw [append_term (i + 2), greedy i, ih (by omega), List.take_succ_eq_append_getElem hlt]
      have hq : quotient (s.take (i + 2)) = rs[i]! / ds[i]! := by
        unfold quotient
        rw [check_rad hr, check_rad hd]
      have he : nextTerm (s.take (i + 2)) = s[i + 2]! := by
        let U := {m : ℕ | 0 < m ∧ quotient (s.take (i + 2)) ∣ m ∧ m ∉ s.take (i + 2)}
        have hmem : s[i + 2]! ∈ U := by
          change 0 < s[i + 2]! ∧ quotient (s.take (i + 2)) ∣ s[i + 2]! ∧ _
          rw [hq]
          exact hx
        apply Nat.le_antisymm (Nat.sInf_le hmem)
        change s[i + 2]! ≤ sInf U
        by_contra! h
        obtain ⟨hp, hdiv, hnew⟩ := Nat.sInf_mem (show U.Nonempty from ⟨_, hmem⟩)
        rw [hq] at hdiv
        have h30 : s[i + 2]! ≤ 30 := hle
        exact hnew (hmin ⟨sInf U, by omega⟩ hp h hdiv)
      rw [he, getElem!_pos s (i + 2) hlt]
  obtain ⟨hr, hd, _, _, _, he⟩ := cert ⟨k, hk⟩
  rw [← lag k, prefix_ok k (by omega), check_rad hr, check_rad hd]
  exact he

lemma selector (k : ℕ) (hn : (history (k + 2)).prod ≠ 0) :
    quotient (history (k + 2)) * radical (a (k + 1)) = radical (history (k + 2)).prod := by
  have hm : a (k + 1) ∈ history (k + 2) := by
    rw [append_term (k + 1), append_term k]
    simp
  unfold quotient
  rw [lag, Nat.div_mul_cancel (radical_dvd_radical (List.dvd_prod hm) hn)]

lemma live (k : ℕ) : (history (k + 2)).prod ≠ 0 ∧ 1 ∈ history (k + 2) ∧ 1 < a (k + 3) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hprev : (history (k + 2)).prod ≠ 0 ∧ 1 ∈ history (k + 2) := by
      cases k with
      | zero => change ([1, 2] : List ℕ).prod ≠ 0 ∧ 1 ∈ ([1, 2] : List ℕ); decide
      | succ k =>
        obtain ⟨hn, hm, ha⟩ := ih k (by omega)
        rw [append_term (k + 2), List.prod_append]
        simp [hn, hm, show a (k + 3) ≠ 0 by omega]
    refine ⟨hprev.1, hprev.2, ?_⟩
    let L := history (k + 2)
    let m := quotient L * (L.prod + 1)
    have hq : 0 < quotient L := by
      by_contra! h
      have he := selector k hprev.1
      change quotient L * _ = _ at he
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
      exact radical_ne_zero he.symm
    have hgt : L.prod < m := lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_mul_of_pos_left _ hq)
    have hne : {x : ℕ | 0 < x ∧ quotient L ∣ x ∧ x ∉ L}.Nonempty := by
      refine ⟨m, by omega, dvd_mul_right _ _, fun hm => ?_⟩
      exact hgt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hprev.1) (List.dvd_prod hm))
    rw [greedy]
    have hh : 0 < nextTerm L ∧ quotient L ∣ nextTerm L ∧ nextTerm L ∉ L := Nat.sInf_mem hne
    have ho : nextTerm L ≠ 1 := fun he => hh.2.2 (he.symm ▸ hprev.2)
    change 1 < nextTerm L
    exact lt_of_le_of_ne hh.1 ho.symm

lemma prime_in_rad {p x : ℕ} (hp : p.Prime) (hd : p ∣ x) (hx : x ≠ 0) : p ∣ radical x := by
  simpa [radical_of_prime hp.prime] using radical_dvd_radical hd hx

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369825_c2.main := by
  intro prime_case mixed_case n hn he
  by_cases small : n ≤ 16
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact (initial_hits k (by omega)).mp he
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have hk : 12 ≤ k := by omega
  let L := history (k + 2)
  let D := radical (a (k + 1))
  let R := radical L.prod
  let W := quotient L
  let X := a (k + 3)
  let Y := a (k + 4)
  obtain ⟨hnz, _, hx⟩ := live k
  have hnx : 0 < X := lt_trans Nat.zero_lt_one hx
  have hd : 1 < D := by
    apply Nat.one_lt_radical_iff.mpr
    simpa only [show k - 2 + 3 = k + 1 by omega] using (live (k - 2)).2.2
  have hr : W * D = R := selector k hnz
  have hrp : 0 < R := Nat.radical_pos _
  have hw : 0 < W := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hr; omega
  have hprod : (history (k + 4)).prod = L.prod * X * Y := by
    rw [append_term (k + 3), append_term (k + 2)]
    rw [List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
  change radical X = radical (history (k + 4)).prod at he
  have hn4 := (live (k + 2)).1
  have hrr : R ∣ radical X := by
    rw [he]
    apply radical_dvd_radical _ hn4
    rw [hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hdiv : R ∣ X := hrr.trans radical_dvd_self
  have exhaust (m : ℕ) (hm : 0 < m) (hlt : W * m < X) : W * m ∈ L := by
    apply earlier (Nat.mul_pos hw hm) (dvd_mul_right _ _)
    rw [show nextTerm L = X from (greedy k).symm]
    exact hlt
  have used (m : ℕ) (hm : 0 < m) (hmd : m < D) : W * m ∈ L :=
    exhaust m hm ((Nat.mul_lt_mul_of_pos_left hmd hw).trans_le (hr.le.trans (Nat.le_of_dvd hnx hdiv)))
  have small_primes (p : ℕ) (hp : p.Prime) (hpd : p < D) : p ∣ R :=
    prime_in_rad hp ((dvd_mul_left p W).trans (List.dvd_prod (used p hp.pos hpd))) hnz
  -- Project the exhausted selector onto each row R/q.
  have row (q : ℕ) (_ : q.Prime) (hqd : q ∣ D) (i : ℕ) (hi : 0 < i) (hiq : i < q) :
      R / q * i ∈ L := by
    have hfac := Nat.div_mul_cancel hqd
    have hpos : 0 < D / q := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hfac; omega
    rw [← hr, Nat.mul_div_assoc _ hqd, Nat.mul_assoc]
    exact used _ (Nat.mul_pos hpos hi) ((Nat.mul_lt_mul_of_pos_left hiq hpos).trans_eq hfac)
  have fresh : ∃ p : ℕ, p.Prime ∧ p ∣ Y ∧ ¬ p ∣ L.prod := by
    by_cases hp : D.Prime
    · exact prime_case k hk hp small_primes (row D hp dvd_rfl)
    · exact mixed_case k hk hd hp small_primes row
  -- X itself cannot supply a new prime. Since X = R*z, even W*z
  -- is smaller and had to occur already. Thus X divides L.prod squared.
  obtain ⟨z, hz⟩ := hdiv
  have hzp : 0 < z := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hz; omega
  have hxz : X = D * (W * z) := by rw [hz, ← hr]; ring
  have hwz : W * z ∈ L := by
    apply exhaust z hzp
    rw [hxz]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hd (Nat.mul_pos hw hzp)
  have hD : D ∣ L.prod :=
    (show D ∣ R by rw [← hr]; exact dvd_mul_left _ _).trans radical_dvd_self
  have hxsq : X ∣ L.prod ^ 2 := by
    rw [hxz, sq]
    exact mul_dvd_mul hD (List.dvd_prod hwz)
  have hback := radical_dvd_radical hxsq (pow_ne_zero _ hnz)
  rw [radical_pow _ (by decide : (2 : ℕ) ≠ 0)] at hback
  obtain ⟨p, hp, hpY, hpL⟩ := fresh
  have hp4 : p ∣ (history (k + 4)).prod := by rw [hprod]; exact dvd_mul_of_dvd_right hpY _
  have hpX := prime_in_rad hp hp4 hn4
  rw [← he] at hpX
  exact (hpL ((hpX.trans hback).trans radical_dvd_self)).elim

end OMA.R_oeis_a369825_c2_R1
