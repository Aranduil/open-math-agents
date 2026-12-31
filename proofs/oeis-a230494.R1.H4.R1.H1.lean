import OMAReductions.R_oeis_a230494_R1_H4_R1
import Mathlib

/-!
# Proof of `oeis-a230494.R1.H4.R1.H1`

Finite-range verification for `1 < n <= 10^4` (`n` not in `{2, 69, 76}`): every such `n`
admits `x > 0, y > 0` with `x^2 + y = n` and `(2 * y^2 - 1).Prime`.
We certify 400 prime values `2 * y^2 - 1` using Lucas primality certificates stored in a
balanced binary search tree of depth 9, and check witnesses `x` across 20 balanced chunks.
-/

namespace OMA.P_oeis_a230494_R1_H4_R1_H1

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let half := powModAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private def powMod (a e m : ℕ) : ℕ := powModAux a m 30 e

private lemma powModAux_lt (a m : ℕ) (hm : 0 < m) :
    ∀ (fuel e : ℕ), powModAux a m fuel e < m := by
  intro fuel
  induction fuel with
  | zero => intro e; exact Nat.mod_lt 1 hm
  | succ f _ =>
    intro e
    unfold powModAux
    by_cases h0 : e = 0
    · simp only [h0, ↓reduceIte]; exact Nat.mod_lt 1 hm
    · simp only [h0, ↓reduceIte]
      by_cases he : e % 2 = 0
      · simp only [he, ↓reduceIte]; exact Nat.mod_lt _ hm
      · simp only [he, ↓reduceIte]; exact Nat.mod_lt _ hm

private lemma powModAux_cast_zmod (a m : ℕ) :
    ∀ (fuel e : ℕ), e < 2 ^ fuel →
      ((powModAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [powModAux]
  | succ f ih =>
    intro e he
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      have hih := ih (e / 2) hdiv
      by_cases he2 : e % 2 = 0
      · simp only [he2, ↓reduceIte]
        have hdecomp : e = e / 2 + e / 2 := by omega
        simp only [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add, ← hdecomp]
      · simp only [he2, ↓reduceIte]
        have hdecomp : e = e / 2 + e / 2 + 1 := by omega
        simp only [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add, ← pow_succ, ← hdecomp]

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel

private lemma noDivFrom_sound (n : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom n d fuel = true → ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ f ih =>
    intro d h k hdk hkk hkn
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hkd : k = d
        · subst hkd
          exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hkn))
        · exact ih (d + 1) h k (by omega) hkk hkn

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 100

private lemma isPrimeSmall_sound (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn2, hnd⟩
  by_contra hnp
  have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hd_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hd_sq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  exact noDivFrom_sound n 100 2 hnd n.minFac hd_ge2 hd_sq hd_dvd

private def checkLucas (p a : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) &&
  decide (p < 2 ^ 30) &&
  (powMod a (p - 1) p == 1) &&
  ((facs.map fun qe => qe.1 ^ qe.2).prod == p - 1) &&
  facs.all fun qe => isPrimeSmall qe.1 && (powMod a ((p - 1) / qe.1) p != 1)

private lemma prime_dvd_list_prod_pow {r : ℕ} (hr : r.Prime) :
    ∀ (facs : List (ℕ × ℕ)), r ∣ (facs.map fun qe => qe.1 ^ qe.2).prod →
      ∃ qe ∈ facs, r ∣ qe.1 := by
  intro facs
  induction facs with
  | nil =>
    intro h
    simp only [List.map_nil, List.prod_nil] at h
    exact absurd (Nat.le_of_dvd Nat.one_pos h) (by have := hr.two_le; omega)
  | cons hd tl ih =>
    intro h
    simp only [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact ⟨hd, List.mem_cons_self .., hr.dvd_of_dvd_pow h1⟩
    · obtain ⟨qe, hmem, hdvd⟩ := ih h2
      exact ⟨qe, List.mem_cons_of_mem hd hmem, hdvd⟩

private lemma prime_of_totient_ge_sub_one {p : ℕ} (hp2 : 2 ≤ p) (ht : p - 1 ≤ p.totient) :
    p.Prime := by
  by_contra hnp
  have hd_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hd_pr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_ge2 : 2 ≤ p.minFac := hd_pr.two_le
  have hd_lt : p.minFac < p := by
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hsub : (Finset.filter p.Coprime (Finset.range p)) ⊆
      (Finset.range p) \ {0, p.minFac} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hx.1, ?_, ?_⟩
    · rintro rfl
      have h1 : p = 1 := by simpa [Nat.Coprime] using hx.2
      omega
    · rintro rfl
      have h1 : p.minFac ∣ Nat.gcd p p.minFac := Nat.dvd_gcd hd_dvd dvd_rfl
      rw [hx.2.gcd_eq_one] at h1
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
  have hpair_sub : ({0, p.minFac} : Finset ℕ) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hle : p.totient ≤ ((Finset.range p) \ {0, p.minFac}).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_range,
    Finset.card_pair (by omega : (0 : ℕ) ≠ p.minFac)] at hle
  omega

private lemma checkLucas_sound (p a : ℕ) (facs : List (ℕ × ℕ)) (h : checkLucas p a facs = true) :
    p.Prime := by
  unfold checkLucas at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hp2, hp_lt⟩, hpow1⟩, hprod⟩, hall⟩
  have : NeZero p := ⟨by omega⟩
  have hz_pow1 : (a : ZMod p) ^ (p - 1) = 1 := by
    have hcast := powModAux_cast_zmod a p 30 (p - 1) (by omega)
    change ((powMod a (p - 1) p : ℕ) : ZMod p) = _ at hcast
    rw [← hcast, hpow1]; simp
  have hord_dvd : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hz_pow1
  have hord_pos : 0 < orderOf (a : ZMod p) := by
    refine orderOf_pos_iff.mpr ?_
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨p - 1, by omega, hz_pow1⟩
  have hord_eq : orderOf (a : ZMod p) = p - 1 := by
    have hle : orderOf (a : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hord_dvd
    by_contra hne
    have hlt : orderOf (a : ZMod p) < p - 1 := by omega
    obtain ⟨m, hm⟩ := hord_dvd
    have hm2 : 2 ≤ m := by nlinarith
    set q := m.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
    have hq_dvd_pm1 : q ∣ p - 1 := by rw [hm]; exact dvd_mul_of_dvd_right hq_dvd_m _
    have hq_dvd_prod : q ∣ (facs.map fun qe => qe.1 ^ qe.2).prod := by rwa [hprod]
    obtain ⟨qe, hqe_mem, hq_dvd_qe⟩ := prime_dvd_list_prod_pow hq_pr facs hq_dvd_prod
    have hqe_ok := hall qe hqe_mem
    have hqe_pr : qe.1.Prime := isPrimeSmall_sound qe.1 hqe_ok.1
    have hq_eq : q = qe.1 := (Nat.prime_dvd_prime_iff_eq hq_pr hqe_pr).mp hq_dvd_qe
    have hord_dvd_div : orderOf (a : ZMod p) ∣ (p - 1) / q := by
      obtain ⟨t, ht⟩ := hq_dvd_m
      refine ⟨t, ?_⟩
      have h1 : p - 1 = (orderOf (a : ZMod p) * t) * q := by rw [hm, ht]; ring
      rw [h1, Nat.mul_div_cancel _ hq_pr.pos]
    have hpow_div : (a : ZMod p) ^ ((p - 1) / q) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have hdiv_lt : (p - 1) / q < 2 ^ 30 :=
      lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
    have hcast_div := powModAux_cast_zmod a p 30 ((p - 1) / q) hdiv_lt
    change ((powMod a ((p - 1) / q) p : ℕ) : ZMod p) = _ at hcast_div
    rw [← hcast_div] at hpow_div
    have hlt_p : powMod a ((p - 1) / q) p < p := powModAux_lt a p (by omega) 30 _
    have hmod_eq : powMod a ((p - 1) / q) p = 1 := by
      have h1 := (ZMod.natCast_eq_natCast_iff' (powMod a ((p - 1) / q) p) 1 p).mp
        (by simpa using hpow_div)
      rw [Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
    rw [hq_eq] at hmod_eq
    exact hqe_ok.2 hmod_eq
  have hmul1 : (a : ZMod p) * (a : ZMod p) ^ (p - 2) = 1 := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hz_pow1]
  let u : (ZMod p)ˣ := ⟨(a : ZMod p), (a : ZMod p) ^ (p - 2), hmul1, by rw [mul_comm]; exact hmul1⟩
  have hu_ord : orderOf u = p - 1 := by
    have h1 : orderOf ((Units.coeHom (ZMod p)) u) = orderOf u :=
      orderOf_injective (Units.coeHom (ZMod p)) (fun _ _ h => Units.ext h) u
    simpa [u, hord_eq] using h1.symm
  have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hu_ord, ZMod.card_units_eq_totient] at hdvd_card
  have ht_ge : p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_card
  exact prime_of_totient_ge_sub_one hp2 ht_ge

private inductive YTree
  | leaf
  | node (y a : ℕ) (facs : List (ℕ × ℕ)) (l r : YTree)

private def ytMem : YTree → ℕ → Bool
  | .leaf, _ => false
  | .node y _ _ l r, k =>
    if k == y then true
    else if k < y then ytMem l k
    else ytMem r k

private def ytValid : YTree → Bool
  | .leaf => true
  | .node y a facs l r =>
    decide (0 < y) && checkLucas (2 * y * y - 1) a facs && ytValid l && ytValid r

private lemma ytMem_sound :
    ∀ (t : YTree), ytValid t = true → ∀ y : ℕ, ytMem t y = true →
      0 < y ∧ (2 * y ^ 2 - 1).Prime := by
  intro t
  induction t with
  | leaf => intro _ y h; simp [ytMem] at h
  | node y0 a facs l r ihl ihr =>
    intro hv y hm
    unfold ytValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hy0, hpr⟩, hvl⟩, hvr⟩
    unfold ytMem at hm
    split_ifs at hm with heq hlt
    · simp only [beq_iff_eq] at heq
      subst heq
      refine ⟨hy0, ?_⟩
      have h1 := checkLucas_sound (2 * y * y - 1) a facs hpr
      simpa [sq, mul_assoc] using h1
    · exact ihl hvl y hm
    · exact ihr hvr y hm

private def checkBlock (t : YTree) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, x :: xs =>
    (if n ≤ 2 || n == 69 || n == 76 then true
     else decide (0 < x) && decide (x * x < n) && ytMem t (n - x * x)) &&
    checkBlock t (n + 1) xs

private lemma checkBlock_sound (t : YTree) (ht : ytValid t = true) :
    ∀ (xs : List ℕ) (start : ℕ), checkBlock t start xs = true →
      ∀ n : ℕ, start ≤ n → n < start + xs.length →
        1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * y ^ 2 - 1).Prime := by
  intro xs
  induction xs with
  | nil => intro start _ n h1 h2; simp at h2; omega
  | cons x rest ih =>
    intro start hchk n hge hlt hn1 hn2 hn69 hn76
    unfold checkBlock at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hns : n = start
    · subst hns
      have hcond : (n ≤ 2 || n == 69 || n == 76) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        exact ⟨⟨by omega, hn69⟩, hn76⟩
      have h1 := hchk.1
      rw [hcond] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hy_pos, hy_pr⟩ := ytMem_sound t ht (n - x * x) h1.2
      refine ⟨x, n - x * x, h1.1.1, hy_pos, ?_, hy_pr⟩
      have hsq : x ^ 2 = x * x := sq x
      omega
    · refine ih (start + 1) hchk.2 n (by omega) ?_ hn1 hn2 hn69 hn76
      simp only [List.length_cons] at hlt
      omega

private inductive XTree
  | leaf (xs : List ℕ)
  | branch (l r : XTree)

private def xtLen : XTree → ℕ
  | .leaf xs => xs.length
  | .branch l r => xtLen l + xtLen r

private def checkXTree (t : YTree) (start : ℕ) : XTree → Bool
  | .leaf xs => checkBlock t start xs
  | .branch l r => checkXTree t start l && checkXTree t (start + xtLen l) r

private lemma checkXTree_sound (t : YTree) (ht : ytValid t = true) :
    ∀ (xt : XTree) (start : ℕ), checkXTree t start xt = true →
      ∀ n : ℕ, start ≤ n → n < start + xtLen xt →
        1 < n → n ≠ 2 → n ≠ 69 → n ≠ 76 →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y = n ∧ (2 * y ^ 2 - 1).Prime := by
  intro xt
  induction xt with
  | leaf xs =>
    intro start hchk n hge hlt hn1 hn2 hn69 hn76
    exact checkBlock_sound t ht xs start hchk n hge hlt hn1 hn2 hn69 hn76
  | branch l r ihl ihr =>
    intro start hchk n hge hlt hn1 hn2 hn69 hn76
    unfold checkXTree at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hl : n < start + xtLen l
    · exact ihl start hchk.1 n hge hl hn1 hn2 hn69 hn76
    · refine ihr (start + xtLen l) hchk.2 n (by omega) ?_ hn1 hn2 hn69 hn76
      simp only [xtLen] at hlt
      omega

private def yTreeData : YTree :=
  (.node 1779 3 [(2, 4), (5, 1), (7, 1), (89, 1), (127, 1)] (.node 459 3 [(2, 4), (5, 1), (23, 1), (229, 1)] (.node 132 7 [(2, 1), (7, 1), (19, 1), (131, 1)] (.node 46 3 [(2, 1), (3, 2), (5, 1), (47, 1)] (.node 21 3 [(2, 4), (5, 1), (11, 1)] (.node 10 3 [(2, 1), (3, 2), (11, 1)] (.node 6 7 [(2, 1), (5, 1), (7, 1)] (.node 3 3 [(2, 4)] (.node 2 3 [(2, 1), (3, 1)] .leaf .leaf) (.node 4 3 [(2, 1), (3, 1), (5, 1)] .leaf .leaf)) (.node 8 3 [(2, 1), (3, 2), (7, 1)] (.node 7 5 [(2, 5), (3, 1)] .leaf .leaf) .leaf)) (.node 15 3 [(2, 6), (7, 1)] (.node 13 10 [(2, 4), (3, 1), (7, 1)] (.node 11 7 [(2, 4), (3, 1), (5, 1)] .leaf .leaf) .leaf) (.node 18 5 [(2, 1), (17, 1), (19, 1)] (.node 17 5 [(2, 6), (3, 2)] .leaf .leaf) .leaf))) (.node 38 5 [(2, 1), (3, 1), (13, 1), (37, 1)] (.node 28 3 [(2, 1), (3, 3), (29, 1)] (.node 24 17 [(2, 1), (5, 2), (23, 1)] (.node 22 5 [(2, 1), (3, 1), (7, 1), (23, 1)] .leaf .leaf) (.node 25 7 [(2, 5), (3, 1), (13, 1)] .leaf .leaf)) (.node 36 7 [(2, 1), (5, 1), (7, 1), (37, 1)] (.node 34 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] .leaf .leaf) .leaf)) (.node 42 5 [(2, 1), (41, 1), (43, 1)] (.node 41 22 [(2, 5), (3, 1), (5, 1), (7, 1)] (.node 39 3 [(2, 5), (5, 1), (19, 1)] .leaf .leaf) .leaf) (.node 45 3 [(2, 4), (11, 1), (23, 1)] (.node 43 5 [(2, 4), (3, 1), (7, 1), (11, 1)] .leaf .leaf) .leaf)))) (.node 85 22 [(2, 4), (3, 1), (7, 1), (43, 1)] (.node 63 3 [(2, 8), (31, 1)] (.node 56 11 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)] (.node 50 3 [(2, 1), (3, 1), (7, 2), (17, 1)] (.node 49 7 [(2, 6), (3, 1), (5, 2)] .leaf .leaf) (.node 52 3 [(2, 1), (3, 1), (17, 1), (53, 1)] .leaf .leaf)) (.node 62 6 [(2, 1), (3, 2), (7, 1), (61, 1)] (.node 59 13 [(2, 4), (3, 1), (5, 1), (29, 1)] .leaf .leaf) .leaf)) (.node 73 7 [(2, 5), (3, 2), (37, 1)] (.node 69 3 [(2, 4), (5, 1), (7, 1), (17, 1)] (.node 64 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)] .leaf .leaf) .leaf) (.node 81 7 [(2, 6), (5, 1), (41, 1)] (.node 80 13 [(2, 1), (3, 4), (79, 1)] .leaf .leaf) .leaf))) (.node 102 5 [(2, 1), (101, 1), (103, 1)] (.node 92 6 [(2, 1), (3, 1), (7, 1), (13, 1), (31, 1)] (.node 91 7 [(2, 4), (3, 2), (5, 1), (23, 1)] (.node 87 3 [(2, 5), (11, 1), (43, 1)] .leaf .leaf) .leaf) (.node 98 5 [(2, 1), (3, 2), (11, 1), (97, 1)] (.node 95 13 [(2, 7), (3, 1), (47, 1)] .leaf .leaf) .leaf)) (.node 113 10 [(2, 6), (3, 1), (7, 1), (19, 1)] (.node 109 7 [(2, 4), (3, 3), (5, 1), (11, 1)] (.node 108 5 [(2, 1), (107, 1), (109, 1)] .leaf .leaf) .leaf) (.node 126 11 [(2, 1), (5, 3), (127, 1)] (.node 125 23 [(2, 4), (3, 2), (7, 1), (31, 1)] .leaf .leaf) .leaf))))) (.node 273 3 [(2, 6), (17, 1), (137, 1)] (.node 228 5 [(2, 1), (227, 1), (229, 1)] (.node 160 12 [(2, 1), (3, 1), (7, 1), (23, 1), (53, 1)] (.node 153 3 [(2, 5), (7, 1), (11, 1), (19, 1)] (.node 140 17 [(2, 1), (3, 1), (47, 1), (139, 1)] (.node 137 13 [(2, 5), (3, 1), (17, 1), (23, 1)] .leaf .leaf) (.node 141 3 [(2, 4), (5, 1), (7, 1), (71, 1)] .leaf .leaf)) (.node 157 5 [(2, 4), (3, 1), (13, 1), (79, 1)] (.node 155 17 [(2, 4), (3, 1), (7, 1), (11, 1), (13, 1)] .leaf .leaf) .leaf)) (.node 192 5 [(2, 1), (191, 1), (193, 1)] (.node 185 7 [(2, 5), (3, 1), (23, 1), (31, 1)] (.node 172 3 [(2, 1), (3, 2), (19, 1), (173, 1)] .leaf .leaf) .leaf) (.node 197 10 [(2, 4), (3, 2), (7, 2), (11, 1)] (.node 196 29 [(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)] .leaf .leaf) .leaf))) (.node 249 3 [(2, 5), (5, 3), (31, 1)] (.node 237 3 [(2, 4), (7, 1), (17, 1), (59, 1)] (.node 232 5 [(2, 1), (3, 1), (7, 1), (11, 1), (233, 1)] (.node 231 3 [(2, 5), (5, 1), (23, 1), (29, 1)] .leaf .leaf) .leaf) (.node 245 7 [(2, 4), (3, 1), (41, 1), (61, 1)] (.node 242 6 [(2, 1), (3, 5), (241, 1)] .leaf .leaf) .leaf)) (.node 259 7 [(2, 4), (3, 1), (5, 1), (13, 1), (43, 1)] (.node 256 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)] (.node 251 22 [(2, 4), (3, 2), (5, 3), (7, 1)] .leaf .leaf) .leaf) (.node 265 17 [(2, 5), (3, 1), (7, 1), (11, 1), (19, 1)] (.node 263 10 [(2, 5), (3, 1), (11, 1), (131, 1)] .leaf .leaf) .leaf)))) (.node 353 5 [(2, 7), (3, 1), (11, 1), (59, 1)] (.node 305 7 [(2, 6), (3, 2), (17, 1), (19, 1)] (.node 294 19 [(2, 1), (5, 1), (59, 1), (293, 1)] (.node 280 3 [(2, 1), (3, 2), (31, 1), (281, 1)] (.node 277 5 [(2, 4), (3, 1), (23, 1), (139, 1)] .leaf .leaf) (.node 293 15 [(2, 4), (3, 1), (7, 2), (73, 1)] .leaf .leaf)) (.node 301 13 [(2, 4), (3, 1), (5, 2), (151, 1)] (.node 300 7 [(2, 1), (7, 1), (13, 1), (23, 1), (43, 1)] .leaf .leaf) .leaf)) (.node 322 5 [(2, 1), (3, 1), (17, 1), (19, 1), (107, 1)] (.node 321 3 [(2, 8), (5, 1), (7, 1), (23, 1)] (.node 312 5 [(2, 1), (311, 1), (313, 1)] .leaf .leaf) .leaf) (.node 339 3 [(2, 4), (5, 1), (13, 2), (17, 1)] (.node 335 19 [(2, 6), (3, 1), (7, 1), (167, 1)] .leaf .leaf) .leaf))) (.node 384 14 [(2, 1), (5, 1), (7, 1), (11, 1), (383, 1)] (.node 367 5 [(2, 6), (3, 1), (23, 1), (61, 1)] (.node 365 11 [(2, 4), (3, 1), (7, 1), (13, 1), (61, 1)] (.node 363 3 [(2, 4), (7, 1), (13, 1), (181, 1)] .leaf .leaf) .leaf) (.node 375 3 [(2, 5), (11, 1), (17, 1), (47, 1)] (.node 374 12 [(2, 1), (3, 1), (5, 3), (373, 1)] .leaf .leaf) .leaf)) (.node 441 3 [(2, 5), (5, 1), (11, 1), (13, 1), (17, 1)] (.node 435 3 [(2, 4), (7, 1), (31, 1), (109, 1)] (.node 391 29 [(2, 5), (3, 1), (5, 1), (7, 2), (13, 1)] .leaf .leaf) .leaf) (.node 447 3 [(2, 8), (7, 1), (223, 1)] (.node 442 3 [(2, 1), (3, 2), (7, 2), (443, 1)] .leaf .leaf) .leaf)))))) (.node 1042 3 [(2, 1), (3, 1), (7, 1), (149, 1), (347, 1)] (.node 710 3 [(2, 1), (3, 2), (79, 1), (709, 1)] (.node 559 11 [(2, 6), (3, 2), (5, 1), (7, 1), (31, 1)] (.node 519 3 [(2, 5), (5, 1), (7, 1), (13, 1), (37, 1)] (.node 508 5 [(2, 1), (3, 1), (13, 2), (509, 1)] (.node 487 5 [(2, 5), (3, 5), (61, 1)] (.node 482 5 [(2, 1), (3, 1), (7, 1), (13, 1), (23, 1), (37, 1)] .leaf .leaf) (.node 498 7 [(2, 1), (7, 1), (71, 1), (499, 1)] .leaf .leaf)) (.node 517 10 [(2, 4), (3, 1), (7, 1), (37, 1), (43, 1)] (.node 512 3 [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)] .leaf .leaf) .leaf)) (.node 532 3 [(2, 1), (3, 2), (13, 1), (41, 1), (59, 1)] (.node 528 5 [(2, 1), (17, 1), (23, 2), (31, 1)] (.node 526 3 [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (31, 1)] .leaf .leaf) .leaf) (.node 552 7 [(2, 1), (7, 1), (19, 1), (29, 1), (79, 1)] (.node 539 11 [(2, 4), (3, 3), (5, 1), (269, 1)] .leaf .leaf) .leaf))) (.node 651 3 [(2, 4), (5, 2), (13, 1), (163, 1)] (.node 580 6 [(2, 1), (3, 1), (7, 1), (83, 1), (193, 1)] (.node 567 3 [(2, 5), (71, 1), (283, 1)] (.node 563 5 [(2, 4), (3, 1), (47, 1), (281, 1)] .leaf .leaf) .leaf) (.node 650 7 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (59, 1)] (.node 622 6 [(2, 1), (3, 3), (7, 1), (23, 1), (89, 1)] .leaf .leaf) .leaf)) (.node 693 3 [(2, 4), (173, 1), (347, 1)] (.node 690 17 [(2, 1), (13, 1), (53, 1), (691, 1)] (.node 652 5 [(2, 1), (3, 1), (7, 1), (31, 1), (653, 1)] .leaf .leaf) .leaf) (.node 703 7 [(2, 8), (3, 3), (11, 1), (13, 1)] (.node 696 23 [(2, 1), (5, 1), (17, 1), (41, 1), (139, 1)] .leaf .leaf) .leaf)))) (.node 851 7 [(2, 4), (3, 1), (5, 2), (17, 1), (71, 1)] (.node 784 13 [(2, 1), (3, 3), (5, 1), (29, 1), (157, 1)] (.node 749 7 [(2, 4), (3, 1), (5, 3), (11, 1), (17, 1)] (.node 718 17 [(2, 1), (3, 1), (239, 1), (719, 1)] (.node 713 5 [(2, 5), (3, 1), (7, 1), (17, 1), (89, 1)] .leaf .leaf) (.node 720 7 [(2, 1), (7, 1), (103, 1), (719, 1)] .leaf .leaf)) (.node 774 11 [(2, 1), (5, 2), (31, 1), (773, 1)] (.node 764 14 [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (109, 1)] .leaf .leaf) .leaf)) (.node 811 22 [(2, 4), (3, 4), (5, 1), (7, 1), (29, 1)] (.node 797 5 [(2, 4), (3, 1), (7, 1), (19, 1), (199, 1)] (.node 795 3 [(2, 4), (199, 1), (397, 1)] .leaf .leaf) .leaf) (.node 850 3 [(2, 1), (3, 1), (23, 1), (37, 1), (283, 1)] (.node 816 19 [(2, 1), (5, 1), (19, 1), (43, 1), (163, 1)] .leaf .leaf) .leaf))) (.node 924 31 [(2, 1), (5, 2), (13, 1), (37, 1), (71, 1)] (.node 893 10 [(2, 4), (3, 1), (149, 1), (223, 1)] (.node 876 11 [(2, 1), (5, 3), (7, 1), (877, 1)] (.node 869 22 [(2, 4), (3, 1), (5, 1), (7, 1), (29, 1), (31, 1)] .leaf .leaf) .leaf) (.node 910 3 [(2, 1), (3, 2), (101, 1), (911, 1)] (.node 896 6 [(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (179, 1)] .leaf .leaf) .leaf)) (.node 959 11 [(2, 8), (3, 1), (5, 1), (479, 1)] (.node 958 3 [(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (137, 1)] (.node 944 3 [(2, 1), (3, 3), (5, 1), (7, 1), (23, 1), (41, 1)] .leaf .leaf) .leaf) (.node 1035 3 [(2, 4), (7, 1), (11, 1), (37, 1), (47, 1)] (.node 1016 3 [(2, 1), (3, 2), (5, 1), (7, 1), (29, 1), (113, 1)] .leaf .leaf) .leaf))))) (.node 1386 37 [(2, 1), (5, 1), (19, 1), (73, 1), (277, 1)] (.node 1166 13 [(2, 1), (3, 1), (5, 1), (233, 1), (389, 1)] (.node 1110 22 [(2, 1), (11, 1), (101, 1), (1109, 1)] (.node 1093 5 [(2, 4), (3, 1), (7, 1), (13, 1), (547, 1)] (.node 1065 6 [(2, 5), (7, 1), (13, 1), (19, 1), (41, 1)] (.node 1063 5 [(2, 5), (3, 2), (7, 1), (19, 1), (59, 1)] .leaf .leaf) (.node 1075 11 [(2, 4), (3, 1), (179, 1), (269, 1)] .leaf .leaf)) (.node 1109 11 [(2, 4), (3, 1), (5, 1), (37, 1), (277, 1)] (.node 1098 5 [(2, 1), (7, 1), (157, 1), (1097, 1)] .leaf .leaf) .leaf)) (.node 1134 29 [(2, 1), (5, 1), (11, 1), (103, 1), (227, 1)] (.node 1126 3 [(2, 1), (3, 2), (5, 3), (7, 2), (23, 1)] (.node 1123 7 [(2, 4), (3, 1), (11, 1), (17, 1), (281, 1)] .leaf .leaf) .leaf) (.node 1154 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (1153, 1)] (.node 1145 7 [(2, 5), (3, 1), (11, 1), (13, 1), (191, 1)] .leaf .leaf) .leaf))) (.node 1287 3 [(2, 5), (7, 1), (23, 1), (643, 1)] (.node 1222 3 [(2, 1), (3, 1), (11, 1), (37, 1), (1223, 1)] (.node 1203 3 [(2, 4), (7, 1), (43, 1), (601, 1)] (.node 1198 3 [(2, 1), (3, 2), (7, 1), (11, 1), (19, 1), (109, 1)] .leaf .leaf) .leaf) (.node 1285 7 [(2, 4), (3, 1), (107, 1), (643, 1)] (.node 1280 7 [(2, 1), (3, 1), (7, 1), (61, 1), (1279, 1)] .leaf .leaf) .leaf)) (.node 1338 5 [(2, 1), (7, 1), (13, 1), (103, 1), (191, 1)] (.node 1305 3 [(2, 5), (163, 1), (653, 1)] (.node 1292 21 [(2, 1), (3, 1), (431, 1), (1291, 1)] .leaf .leaf) .leaf) (.node 1345 17 [(2, 8), (3, 1), (7, 1), (673, 1)] (.node 1344 19 [(2, 1), (5, 1), (17, 1), (79, 1), (269, 1)] .leaf .leaf) .leaf)))) (.node 1607 7 [(2, 5), (3, 1), (11, 1), (67, 1), (73, 1)] (.node 1502 5 [(2, 1), (3, 2), (19, 1), (79, 1), (167, 1)] (.node 1470 11 [(2, 1), (13, 1), (113, 1), (1471, 1)] (.node 1429 19 [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)] (.node 1421 11 [(2, 4), (3, 2), (5, 1), (71, 1), (79, 1)] .leaf .leaf) (.node 1439 7 [(2, 7), (3, 2), (5, 1), (719, 1)] .leaf .leaf)) (.node 1501 13 [(2, 4), (3, 1), (5, 3), (751, 1)] (.node 1495 19 [(2, 5), (3, 2), (11, 1), (17, 1), (83, 1)] .leaf .leaf) .leaf)) (.node 1562 5 [(2, 1), (3, 1), (7, 1), (223, 1), (521, 1)] (.node 1534 3 [(2, 1), (3, 1), (5, 1), (7, 1), (73, 1), (307, 1)] (.node 1508 3 [(2, 1), (3, 1), (11, 1), (137, 1), (503, 1)] .leaf .leaf) .leaf) (.node 1579 13 [(2, 4), (3, 1), (5, 1), (79, 1), (263, 1)] (.node 1574 3 [(2, 1), (3, 2), (5, 2), (7, 1), (11, 2), (13, 1)] .leaf .leaf) .leaf))) (.node 1649 21 [(2, 6), (3, 1), (5, 2), (11, 1), (103, 1)] (.node 1644 7 [(2, 1), (5, 1), (7, 1), (31, 1), (47, 1), (53, 1)] (.node 1621 13 [(2, 4), (3, 4), (5, 1), (811, 1)] (.node 1610 3 [(2, 1), (3, 2), (179, 1), (1609, 1)] .leaf .leaf) .leaf) (.node 1648 3 [(2, 1), (3, 3), (17, 1), (61, 1), (97, 1)] (.node 1645 7 [(2, 4), (3, 1), (137, 1), (823, 1)] .leaf .leaf) .leaf)) (.node 1690 6 [(2, 1), (3, 1), (19, 1), (89, 1), (563, 1)] (.node 1683 3 [(2, 4), (29, 2), (421, 1)] (.node 1651 34 [(2, 4), (3, 1), (5, 2), (7, 1), (11, 1), (59, 1)] .leaf .leaf) .leaf) (.node 1735 13 [(2, 5), (3, 1), (7, 1), (17, 2), (31, 1)] (.node 1700 3 [(2, 1), (3, 5), (7, 1), (1699, 1)] .leaf .leaf) .leaf))))))) (.node 4052 3 [(2, 1), (3, 1), (7, 1), (193, 1), (4051, 1)] (.node 2671 7 [(2, 6), (3, 1), (5, 1), (89, 1), (167, 1)] (.node 2157 3 [(2, 4), (7, 2), (11, 1), (13, 1), (83, 1)] (.node 1942 3 [(2, 1), (3, 1), (29, 1), (67, 1), (647, 1)] (.node 1845 3 [(2, 4), (13, 1), (71, 1), (461, 1)] (.node 1800 7 [(2, 1), (7, 1), (257, 1), (1801, 1)] (.node 1795 11 [(2, 4), (3, 1), (13, 1), (23, 1), (449, 1)] (.node 1784 6 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (1783, 1)] .leaf .leaf) (.node 1798 3 [(2, 1), (3, 1), (7, 1), (257, 1), (599, 1)] .leaf .leaf)) (.node 1814 11 [(2, 1), (3, 1), (5, 1), (7, 2), (11, 2), (37, 1)] (.node 1810 3 [(2, 1), (3, 3), (67, 1), (1811, 1)] .leaf .leaf) .leaf)) (.node 1893 3 [(2, 4), (11, 1), (43, 1), (947, 1)] (.node 1855 13 [(2, 8), (3, 2), (29, 1), (103, 1)] (.node 1847 19 [(2, 5), (3, 1), (7, 1), (11, 1), (13, 1), (71, 1)] .leaf .leaf) .leaf) (.node 1936 17 [(2, 1), (3, 2), (5, 1), (13, 1), (43, 1), (149, 1)] (.node 1922 3 [(2, 1), (3, 1), (17, 1), (113, 1), (641, 1)] .leaf .leaf) .leaf))) (.node 2047 10 [(2, 13), (3, 1), (11, 1), (31, 1)] (.node 2006 3 [(2, 1), (3, 2), (5, 1), (223, 1), (401, 1)] (.node 1974 11 [(2, 1), (5, 2), (79, 1), (1973, 1)] (.node 1950 23 [(2, 1), (1949, 1), (1951, 1)] .leaf .leaf) .leaf) (.node 2036 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (37, 1), (97, 1)] (.node 2031 3 [(2, 6), (5, 1), (7, 1), (29, 1), (127, 1)] .leaf .leaf) .leaf)) (.node 2066 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (53, 1), (59, 1)] (.node 2064 11 [(2, 1), (5, 1), (7, 1), (59, 1), (2063, 1)] (.node 2052 5 [(2, 1), (7, 1), (293, 1), (2053, 1)] .leaf .leaf) .leaf) (.node 2100 11 [(2, 1), (11, 1), (191, 1), (2099, 1)] (.node 2096 3 [(2, 1), (3, 2), (5, 1), (233, 1), (419, 1)] .leaf .leaf) .leaf)))) (.node 2387 10 [(2, 4), (3, 1), (199, 1), (1193, 1)] (.node 2328 5 [(2, 1), (13, 1), (17, 1), (137, 1), (179, 1)] (.node 2209 35 [(2, 7), (3, 1), (5, 1), (13, 1), (17, 1), (23, 1)] (.node 2188 3 [(2, 1), (3, 7), (11, 1), (199, 1)] (.node 2169 6 [(2, 5), (5, 1), (7, 1), (31, 1), (271, 1)] .leaf .leaf) (.node 2204 3 [(2, 1), (3, 2), (5, 1), (7, 2), (2203, 1)] .leaf .leaf)) (.node 2316 11 [(2, 1), (5, 1), (7, 1), (331, 1), (463, 1)] (.node 2223 3 [(2, 6), (11, 1), (101, 1), (139, 1)] .leaf .leaf) .leaf)) (.node 2373 3 [(2, 4), (593, 1), (1187, 1)] (.node 2369 17 [(2, 8), (3, 1), (5, 1), (37, 1), (79, 1)] (.node 2338 11 [(2, 1), (3, 1), (19, 1), (41, 1), (2339, 1)] .leaf .leaf) .leaf) (.node 2381 13 [(2, 4), (3, 1), (5, 1), (7, 1), (17, 1), (397, 1)] (.node 2374 3 [(2, 1), (3, 1), (5, 3), (7, 1), (19, 1), (113, 1)] .leaf .leaf) .leaf))) (.node 2593 5 [(2, 7), (3, 4), (1297, 1)] (.node 2433 3 [(2, 9), (19, 1), (1217, 1)] (.node 2402 3 [(2, 1), (3, 3), (7, 4), (89, 1)] (.node 2397 3 [(2, 4), (11, 1), (109, 1), (599, 1)] .leaf .leaf) .leaf) (.node 2526 7 [(2, 1), (5, 2), (7, 1), (19, 2), (101, 1)] (.node 2446 3 [(2, 1), (3, 1), (5, 1), (163, 1), (2447, 1)] .leaf .leaf) .leaf)) (.node 2624 12 [(2, 1), (3, 1), (5, 3), (7, 1), (43, 1), (61, 1)] (.node 2619 3 [(2, 4), (5, 1), (7, 1), (11, 1), (17, 1), (131, 1)] (.node 2596 6 [(2, 1), (3, 1), (5, 1), (7, 2), (53, 1), (173, 1)] .leaf .leaf) .leaf) (.node 2663 5 [(2, 5), (3, 2), (11, 3), (37, 1)] (.node 2650 6 [(2, 1), (3, 1), (11, 1), (241, 1), (883, 1)] .leaf .leaf) .leaf))))) (.node 3297 3 [(2, 7), (17, 1), (97, 1), (103, 1)] (.node 2954 11 [(2, 1), (3, 1), (5, 1), (197, 1), (2953, 1)] (.node 2867 7 [(2, 4), (3, 1), (239, 1), (1433, 1)] (.node 2754 11 [(2, 1), (5, 1), (19, 1), (29, 1), (2753, 1)] (.node 2703 5 [(2, 6), (7, 1), (13, 2), (193, 1)] (.node 2678 3 [(2, 1), (3, 1), (19, 1), (47, 1), (2677, 1)] .leaf .leaf) (.node 2745 3 [(2, 5), (7, 3), (1373, 1)] .leaf .leaf)) (.node 2813 11 [(2, 4), (3, 1), (7, 1), (19, 1), (37, 1), (67, 1)] (.node 2771 23 [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (277, 1)] .leaf .leaf) .leaf)) (.node 2909 21 [(2, 4), (3, 1), (5, 1), (97, 1), (727, 1)] (.node 2906 3 [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (19, 1), (83, 1)] (.node 2874 19 [(2, 1), (5, 3), (13, 2), (17, 1), (23, 1)] .leaf .leaf) .leaf) (.node 2950 6 [(2, 1), (3, 1), (13, 1), (227, 1), (983, 1)] (.node 2911 31 [(2, 7), (3, 1), (5, 1), (7, 1), (13, 1), (97, 1)] .leaf .leaf) .leaf))) (.node 3171 6 [(2, 4), (5, 1), (13, 1), (61, 1), (317, 1)] (.node 3072 5 [(2, 1), (7, 1), (37, 1), (83, 1), (439, 1)] (.node 3069 3 [(2, 4), (5, 1), (13, 1), (59, 1), (307, 1)] (.node 3010 6 [(2, 1), (3, 1), (17, 1), (59, 1), (3011, 1)] .leaf .leaf) .leaf) (.node 3088 3 [(2, 1), (3, 2), (7, 3), (3089, 1)] (.node 3086 3 [(2, 1), (3, 2), (5, 1), (7, 3), (617, 1)] .leaf .leaf) .leaf)) (.node 3205 13 [(2, 4), (3, 2), (7, 1), (89, 1), (229, 1)] (.node 3203 7 [(2, 4), (3, 2), (89, 1), (1601, 1)] (.node 3200 3 [(2, 1), (3, 1), (7, 1), (11, 1), (97, 1), (457, 1)] .leaf .leaf) .leaf) (.node 3245 7 [(2, 4), (3, 1), (541, 1), (811, 1)] (.node 3231 6 [(2, 7), (5, 1), (17, 1), (19, 1), (101, 1)] .leaf .leaf) .leaf)))) (.node 3847 7 [(2, 5), (3, 1), (13, 1), (37, 1), (641, 1)] (.node 3546 11 [(2, 1), (5, 1), (709, 1), (3547, 1)] (.node 3340 7 [(2, 1), (3, 2), (7, 1), (13, 1), (53, 1), (257, 1)] (.node 3319 11 [(2, 5), (3, 1), (5, 1), (7, 1), (79, 1), (83, 1)] (.node 3304 3 [(2, 1), (3, 2), (5, 1), (367, 1), (661, 1)] .leaf .leaf) (.node 3339 3 [(2, 4), (5, 1), (167, 1), (1669, 1)] .leaf .leaf)) (.node 3517 10 [(2, 4), (3, 1), (293, 1), (1759, 1)] (.node 3426 11 [(2, 1), (5, 2), (23, 1), (137, 1), (149, 1)] .leaf .leaf) .leaf)) (.node 3723 3 [(2, 4), (7, 2), (19, 1), (1861, 1)] (.node 3710 3 [(2, 1), (3, 1), (1237, 1), (3709, 1)] (.node 3619 7 [(2, 4), (3, 3), (5, 1), (67, 1), (181, 1)] .leaf .leaf) .leaf) (.node 3793 5 [(2, 6), (3, 1), (7, 1), (79, 1), (271, 1)] (.node 3728 3 [(2, 1), (3, 1), (11, 1), (113, 1), (3727, 1)] .leaf .leaf) .leaf))) (.node 3952 5 [(2, 1), (3, 2), (59, 1), (67, 1), (439, 1)] (.node 3892 10 [(2, 1), (3, 1), (17, 1), (229, 1), (1297, 1)] (.node 3860 11 [(2, 1), (3, 3), (11, 1), (13, 1), (17, 1), (227, 1)] (.node 3858 7 [(2, 1), (7, 1), (17, 1), (19, 1), (29, 1), (227, 1)] .leaf .leaf) .leaf) (.node 3916 3 [(2, 1), (3, 3), (5, 1), (29, 1), (3917, 1)] (.node 3914 3 [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (29, 1), (43, 1)] .leaf .leaf) .leaf)) (.node 3987 3 [(2, 4), (997, 1), (1993, 1)] (.node 3961 13 [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (283, 1)] (.node 3954 11 [(2, 1), (5, 1), (7, 1), (59, 1), (67, 1), (113, 1)] .leaf .leaf) .leaf) (.node 4045 13 [(2, 4), (3, 1), (7, 1), (17, 2), (337, 1)] (.node 4008 5 [(2, 1), (19, 1), (211, 1), (4007, 1)] .leaf .leaf) .leaf)))))) (.node 5729 7 [(2, 7), (3, 1), (5, 1), (179, 1), (191, 1)] (.node 4847 5 [(2, 6), (3, 1), (101, 1), (2423, 1)] (.node 4435 11 [(2, 4), (3, 1), (739, 1), (1109, 1)] (.node 4225 7 [(2, 9), (3, 1), (11, 1), (2113, 1)] (.node 4201 17 [(2, 5), (3, 1), (5, 2), (7, 1), (11, 1), (191, 1)] (.node 4089 3 [(2, 5), (5, 1), (7, 1), (73, 1), (409, 1)] (.node 4061 11 [(2, 4), (3, 1), (5, 1), (7, 1), (29, 1), (677, 1)] .leaf .leaf) (.node 4155 3 [(2, 4), (31, 1), (67, 1), (1039, 1)] .leaf .leaf)) (.node 4208 5 [(2, 1), (3, 1), (7, 1), (23, 1), (61, 1), (601, 1)] (.node 4207 5 [(2, 6), (3, 1), (263, 1), (701, 1)] .leaf .leaf) .leaf)) (.node 4290 7 [(2, 1), (7, 1), (613, 1), (4289, 1)] (.node 4284 11 [(2, 1), (5, 1), (857, 1), (4283, 1)] (.node 4280 3 [(2, 1), (3, 1), (11, 1), (389, 1), (1427, 1)] .leaf .leaf) .leaf) (.node 4360 7 [(2, 1), (3, 1), (7, 2), (89, 1), (1453, 1)] (.node 4330 6 [(2, 1), (3, 2), (13, 1), (37, 1), (61, 1), (71, 1)] .leaf .leaf) .leaf))) (.node 4641 7 [(2, 7), (5, 1), (11, 1), (29, 1), (211, 1)] (.node 4533 3 [(2, 4), (11, 1), (103, 1), (2267, 1)] (.node 4514 6 [(2, 1), (3, 1), (5, 1), (7, 1), (43, 1), (4513, 1)] (.node 4477 5 [(2, 4), (3, 1), (373, 1), (2239, 1)] .leaf .leaf) .leaf) (.node 4631 7 [(2, 5), (3, 1), (5, 1), (193, 1), (463, 1)] (.node 4535 11 [(2, 5), (3, 4), (7, 1), (2267, 1)] .leaf .leaf) .leaf)) (.node 4718 3 [(2, 1), (3, 1), (11, 2), (13, 1), (53, 1), (89, 1)] (.node 4670 11 [(2, 1), (3, 3), (7, 1), (23, 1), (29, 1), (173, 1)] (.node 4666 6 [(2, 1), (3, 1), (5, 1), (13, 1), (311, 1), (359, 1)] .leaf .leaf) .leaf) (.node 4823 5 [(2, 5), (3, 2), (67, 1), (2411, 1)] (.node 4792 3 [(2, 1), (3, 1), (1597, 1), (4793, 1)] .leaf .leaf) .leaf)))) (.node 5275 14 [(2, 4), (3, 2), (293, 1), (1319, 1)] (.node 5040 13 [(2, 1), (71, 2), (5039, 1)] (.node 4921 13 [(2, 5), (3, 1), (5, 1), (23, 1), (41, 1), (107, 1)] (.node 4886 3 [(2, 1), (3, 3), (5, 1), (181, 1), (977, 1)] (.node 4869 3 [(2, 4), (5, 1), (487, 1), (1217, 1)] .leaf .leaf) (.node 4900 6 [(2, 1), (3, 1), (13, 2), (23, 1), (29, 1), (71, 1)] .leaf .leaf)) (.node 5032 6 [(2, 1), (3, 2), (7, 1), (13, 1), (43, 1), (719, 1)] (.node 5022 5 [(2, 1), (5021, 1), (5023, 1)] .leaf .leaf) .leaf)) (.node 5174 3 [(2, 1), (3, 2), (5, 2), (7, 1), (23, 1), (739, 1)] (.node 5076 7 [(2, 1), (5, 2), (7, 1), (29, 1), (5077, 1)] (.node 5062 6 [(2, 1), (3, 1), (7, 1), (61, 1), (83, 1), (241, 1)] .leaf .leaf) .leaf) (.node 5268 5 [(2, 1), (11, 1), (23, 1), (229, 1), (479, 1)] (.node 5242 5 [(2, 1), (3, 1), (7, 2), (107, 1), (1747, 1)] .leaf .leaf) .leaf))) (.node 5438 5 [(2, 1), (3, 1), (7, 2), (37, 1), (5437, 1)] (.node 5312 3 [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (47, 1), (113, 1)] (.node 5296 6 [(2, 1), (3, 1), (5, 1), (353, 1), (5297, 1)] (.node 5289 3 [(2, 5), (5, 1), (23, 2), (661, 1)] .leaf .leaf) .leaf) (.node 5431 41 [(2, 5), (3, 1), (5, 1), (7, 1), (97, 1), (181, 1)] (.node 5316 41 [(2, 1), (5, 1), (13, 1), (409, 1), (1063, 1)] .leaf .leaf) .leaf)) (.node 5499 6 [(2, 4), (5, 3), (11, 1), (2749, 1)] (.node 5492 6 [(2, 1), (3, 1), (17, 2), (19, 1), (1831, 1)] (.node 5457 3 [(2, 6), (11, 1), (31, 1), (2729, 1)] .leaf .leaf) .leaf) (.node 5685 3 [(2, 4), (7, 2), (29, 1), (2843, 1)] (.node 5569 7 [(2, 8), (3, 1), (5, 1), (29, 1), (557, 1)] .leaf .leaf) .leaf))))) (.node 6874 6 [(2, 1), (3, 1), (5, 4), (11, 1), (29, 1), (79, 1)] (.node 6233 7 [(2, 5), (3, 1), (19, 1), (41, 1), (1039, 1)] (.node 5926 17 [(2, 1), (3, 1), (5, 2), (79, 1), (5927, 1)] (.node 5790 11 [(2, 1), (7, 1), (827, 1), (5791, 1)] (.node 5750 15 [(2, 1), (3, 4), (71, 1), (5749, 1)] (.node 5740 3 [(2, 1), (3, 1), (1913, 1), (5741, 1)] .leaf .leaf) (.node 5786 12 [(2, 1), (3, 2), (5, 1), (13, 1), (89, 1), (643, 1)] .leaf .leaf)) (.node 5821 7 [(2, 4), (3, 1), (5, 1), (41, 1), (71, 1), (97, 1)] (.node 5804 3 [(2, 1), (3, 3), (5, 1), (7, 1), (43, 1), (829, 1)] .leaf .leaf) .leaf)) (.node 6033 3 [(2, 6), (7, 1), (13, 1), (29, 1), (431, 1)] (.node 6027 3 [(2, 4), (11, 1), (23, 1), (131, 1), (137, 1)] (.node 5986 12 [(2, 1), (3, 2), (5, 1), (7, 1), (19, 1), (5987, 1)] .leaf .leaf) .leaf) (.node 6062 3 [(2, 1), (3, 1), (11, 1), (19, 1), (29, 1), (43, 1), (47, 1)] (.node 6051 3 [(2, 4), (5, 2), (11, 2), (17, 1), (89, 1)] .leaf .leaf) .leaf))) (.node 6517 7 [(2, 4), (3, 2), (181, 1), (3259, 1)] (.node 6411 3 [(2, 4), (5, 1), (7, 1), (229, 1), (641, 1)] (.node 6374 3 [(2, 1), (3, 1), (5, 3), (17, 1), (6373, 1)] (.node 6306 19 [(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (97, 1)] .leaf .leaf) .leaf) (.node 6460 7 [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1), (2153, 1)] (.node 6433 5 [(2, 7), (3, 1), (67, 1), (3217, 1)] .leaf .leaf) .leaf)) (.node 6742 5 [(2, 1), (3, 2), (7, 1), (11, 1), (107, 1), (613, 1)] (.node 6663 3 [(2, 5), (7, 2), (17, 1), (3331, 1)] (.node 6657 3 [(2, 11), (13, 1), (3329, 1)] .leaf .leaf) .leaf) (.node 6836 3 [(2, 1), (3, 1), (5, 1), (43, 1), (53, 1), (1367, 1)] (.node 6745 17 [(2, 5), (3, 1), (281, 1), (3373, 1)] .leaf .leaf) .leaf)))) (.node 7770 13 [(2, 1), (17, 1), (19, 1), (409, 1), (457, 1)] (.node 7155 6 [(2, 4), (7, 2), (73, 1), (1789, 1)] (.node 7076 3 [(2, 1), (3, 1), (5, 2), (7, 1), (283, 1), (337, 1)] (.node 7043 10 [(2, 4), (3, 1), (7, 1), (503, 1), (587, 1)] (.node 6957 3 [(2, 4), (7, 2), (37, 1), (47, 1), (71, 1)] .leaf .leaf) (.node 7062 5 [(2, 1), (7, 1), (23, 1), (307, 1), (1009, 1)] .leaf .leaf)) (.node 7119 3 [(2, 6), (5, 1), (89, 1), (3559, 1)] (.node 7113 3 [(2, 5), (7, 1), (127, 1), (3557, 1)] .leaf .leaf) .leaf)) (.node 7288 3 [(2, 1), (3, 1), (7, 1), (37, 1), (197, 1), (347, 1)] (.node 7280 3 [(2, 1), (3, 2), (29, 1), (251, 1), (809, 1)] (.node 7183 5 [(2, 6), (3, 3), (7, 1), (19, 1), (449, 1)] .leaf .leaf) .leaf) (.node 7734 7 [(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1)] (.node 7637 11 [(2, 4), (3, 1), (19, 1), (23, 1), (67, 1), (83, 1)] .leaf .leaf) .leaf))) (.node 8716 23 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (83, 1), (379, 1)] (.node 8539 22 [(2, 4), (3, 1), (5, 1), (7, 1), (61, 1), (1423, 1)] (.node 7904 3 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (31, 1), (1129, 1)] (.node 7844 11 [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (31, 1), (523, 1)] .leaf .leaf) .leaf) (.node 8609 23 [(2, 7), (3, 1), (5, 1), (7, 1), (41, 1), (269, 1)] (.node 8572 3 [(2, 1), (3, 1), (2857, 1), (8573, 1)] .leaf .leaf) .leaf)) (.node 8807 5 [(2, 5), (3, 1), (7, 1), (17, 1), (37, 1), (367, 1)] (.node 8764 6 [(2, 1), (3, 1), (5, 1), (23, 1), (127, 1), (1753, 1)] (.node 8747 7 [(2, 4), (3, 7), (4373, 1)] .leaf .leaf) .leaf) (.node 9167 5 [(2, 6), (3, 1), (191, 1), (4583, 1)] (.node 8873 7 [(2, 5), (3, 2), (17, 1), (29, 1), (1109, 1)] .leaf .leaf) .leaf))))))))

private lemma yTreeData_valid : ytValid yTreeData = true := by decide

private def xChunk0 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 2, 3, 3, 3, 2, 3, 3, 3, 4, 4, 4, 2, 4, 4, 4]) (.leaf [2, 4, 5, 5, 5, 3, 5, 5, 5, 4, 5, 5, 4, 6, 6, 6, 4, 6, 6, 6, 3, 6, 6, 3, 6])) (.branch (.leaf [5, 7, 7, 7, 6, 7, 7, 7, 6, 7, 7, 6, 7, 5, 7, 4, 8, 8, 8, 0, 8, 8, 8, 7, 8]) (.branch (.leaf [8, 0, 8, 6, 8, 4, 8, 8, 9, 9, 9, 8, 9, 9, 9, 7, 9, 9, 1, 9, 7, 9, 4, 9, 9]) (.leaf [8, 7, 10, 10, 10, 9, 10, 10, 10, 9, 10, 10, 7, 10, 8, 10, 8, 10, 10, 9, 9, 10, 10, 11, 11])))) (.branch (.branch (.leaf [11, 9, 11, 11, 11, 9, 11, 11, 9, 11, 3, 11, 9, 11, 11, 9, 10, 11, 11, 9, 11, 12, 12, 12, 11]) (.leaf [12, 12, 12, 4, 12, 12, 10, 12, 7, 12, 11, 12, 12, 11, 11, 12, 12, 11, 12, 12, 11, 13, 13, 13, 7])) (.branch (.leaf [13, 13, 13, 12, 13, 13, 10, 13, 12, 13, 12, 13, 13, 4, 12, 13, 13, 10, 13, 13, 10, 12, 13, 14, 14]) (.branch (.leaf [14, 11, 14, 14, 14, 13, 14, 14, 13, 14, 13, 14, 13, 14, 14, 13, 11, 14, 14, 13, 14, 14, 9, 11, 14]) (.leaf [13, 10, 15, 15, 15, 14, 15, 15, 15, 14, 15, 15, 14, 15, 14, 15, 14, 15, 15, 4, 14, 15, 15, 14, 15]))))) (.branch (.branch (.branch (.leaf [15, 3, 14, 15, 13, 14, 13, 12, 16, 16, 16, 15, 16, 16, 16, 14, 16, 16, 15, 16, 15, 16, 10, 16, 16]) (.leaf [15, 14, 16, 16, 4, 16, 16, 13, 14, 16, 12, 7, 15, 15, 15, 16, 17, 17, 17, 16, 17, 17, 17, 16, 17])) (.branch (.leaf [17, 16, 17, 3, 17, 16, 17, 17, 16, 14, 17, 17, 16, 17, 17, 16, 15, 17, 16, 16, 16, 14, 14, 17, 13]) (.branch (.leaf [17, 18, 18, 18, 16, 18, 18, 18, 15, 18, 18, 16, 18, 17, 18, 12, 18, 18, 16, 9, 18, 18, 16, 18, 18]) (.leaf [15, 17, 18, 17, 16, 4, 14, 15, 18, 10, 18, 13, 18, 19, 19, 19, 18, 19, 19, 19, 18, 19, 19, 18, 19])))) (.branch (.branch (.leaf [12, 19, 11, 19, 19, 18, 17, 19, 19, 17, 19, 19, 18, 18, 19, 5, 17, 14, 18, 11, 19, 16, 19, 17, 19]) (.leaf [19, 13, 20, 20, 20, 18, 20, 20, 20, 18, 20, 20, 10, 20, 17, 20, 18, 20, 20, 18, 19, 20, 20, 19, 20])) (.branch (.leaf [20, 18, 14, 20, 17, 19, 8, 18, 18, 20, 10, 20, 18, 20, 20, 7, 20, 20, 21, 21, 21, 20, 21, 21, 21]) (.branch (.leaf [20, 21, 21, 19, 21, 14, 21, 15, 21, 21, 11, 18, 21, 21, 20, 21, 21, 15, 3, 21, 19, 6, 9, 20, 19]) (.leaf [21, 15, 21, 6, 21, 21, 20, 21, 21, 21, 20, 22, 22, 22, 14, 22, 22, 22, 21, 22, 22, 18, 22, 20, 22]))))))

private lemma xChunk0_valid : checkXTree yTreeData 0 xChunk0 = true := by decide

private lemma xChunk0_len : xtLen xChunk0 = 500 := by decide

private def xChunk1 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [21, 22, 22, 21, 21, 22, 22, 16, 22, 22, 21, 12, 22, 20, 21, 16, 19, 17, 22, 16, 22, 21, 22, 22, 4]) (.leaf [22, 22, 22, 21, 22, 22, 23, 23, 23, 22, 23, 23, 23, 17, 23, 23, 20, 23, 22, 23, 17, 23, 23, 22, 21])) (.branch (.leaf [23, 23, 18, 23, 23, 20, 18, 23, 19, 14, 20, 18, 17, 23, 22, 23, 21, 23, 23, 22, 23, 23, 23, 21, 23]) (.branch (.leaf [23, 22, 16, 24, 24, 24, 23, 24, 24, 24, 23, 24, 24, 23, 24, 17, 24, 23, 24, 24, 16, 21, 24, 24, 15]) (.leaf [24, 24, 23, 19, 24, 5, 19, 9, 11, 23, 24, 17, 24, 21, 24, 24, 23, 24, 24, 24, 23, 24, 24, 16, 23])))) (.branch (.branch (.leaf [24, 24, 25, 25, 25, 16, 25, 25, 25, 19, 25, 25, 23, 25, 24, 25, 22, 25, 25, 22, 24, 25, 25, 9, 25]) (.leaf [25, 20, 17, 25, 23, 23, 24, 24, 6, 25, 15, 25, 19, 25, 25, 20, 25, 25, 25, 23, 25, 25, 21, 21, 25])) (.branch (.leaf [25, 22, 25, 26, 26, 26, 25, 26, 26, 26, 24, 26, 26, 25, 26, 21, 26, 21, 26, 26, 13, 19, 26, 26, 18]) (.branch (.leaf [26, 26, 24, 16, 26, 25, 25, 15, 24, 4, 26, 12, 26, 24, 26, 26, 25, 26, 26, 26, 25, 26, 26, 25, 19]) (.leaf [26, 26, 25, 26, 24, 17, 27, 27, 27, 25, 27, 27, 27, 26, 27, 27, 21, 27, 22, 27, 26, 27, 27, 24, 26]))))) (.branch (.branch (.branch (.leaf [27, 27, 19, 27, 27, 14, 26, 27, 3, 18, 23, 26, 25, 27, 22, 27, 25, 27, 27, 7, 27, 27, 27, 24, 27]) (.leaf [27, 21, 22, 27, 27, 25, 27, 25, 18, 26, 27, 28, 28, 28, 26, 28, 28, 28, 27, 28, 28, 22, 28, 27, 28])) (.branch (.leaf [6, 28, 28, 19, 24, 28, 28, 24, 28, 28, 27, 18, 28, 26, 27, 21, 27, 26, 28, 22, 28, 27, 28, 28, 27]) (.branch (.leaf [28, 28, 28, 17, 28, 28, 27, 24, 28, 28, 24, 28, 27, 27, 24, 28, 24, 27, 29, 29, 29, 28, 29, 29, 29]) (.leaf [23, 29, 29, 28, 29, 27, 29, 28, 29, 29, 7, 27, 29, 29, 28, 29, 29, 25, 26, 29, 27, 28, 26, 26, 25])))) (.branch (.branch (.leaf [29, 28, 29, 19, 29, 29, 25, 29, 29, 29, 11, 29, 29, 25, 27, 29, 29, 28, 29, 23, 11, 23, 29, 25, 14]) (.leaf [29, 27, 30, 30, 30, 29, 30, 30, 30, 28, 30, 30, 20, 30, 29, 30, 28, 30, 30, 25, 23, 30, 30, 21, 30])) (.branch (.leaf [30, 29, 26, 30, 24, 25, 22, 29, 29, 30, 26, 30, 28, 30, 30, 17, 30, 30, 30, 28, 30, 30, 25, 2, 30]) (.branch (.leaf [30, 24, 30, 26, 29, 12, 30, 27, 21, 30, 27, 27, 30, 31, 31, 31, 29, 31, 31, 31, 26, 31, 31, 30, 31]) (.leaf [18, 31, 26, 31, 31, 30, 30, 31, 31, 5, 31, 31, 30, 27, 31, 25, 30, 30, 21, 29, 31, 29, 31, 30, 31]))))))

private lemma xChunk1_valid : checkXTree yTreeData 500 xChunk1 = true := by decide

private lemma xChunk1_len : xtLen xChunk1 = 500 := by decide

private def xChunk2 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [31, 29, 31, 31, 31, 16, 31, 31, 30, 30, 31, 31, 28, 31, 18, 28, 28, 31, 24, 13, 31, 28, 27, 31, 31]) (.leaf [31, 32, 32, 32, 28, 32, 32, 32, 29, 32, 32, 22, 32, 29, 32, 30, 32, 32, 28, 18, 32, 32, 28, 32, 32])) (.branch (.leaf [27, 27, 32, 31, 19, 30, 31, 30, 32, 31, 32, 28, 32, 32, 28, 32, 32, 32, 27, 32, 32, 19, 30, 32, 32]) (.branch (.leaf [15, 32, 28, 29, 19, 32, 23, 27, 32, 28, 30, 32, 32, 32, 28, 29, 33, 33, 33, 27, 33, 33, 33, 31, 33]) (.leaf [33, 31, 33, 27, 33, 32, 33, 33, 24, 32, 33, 33, 25, 33, 33, 32, 32, 33, 31, 32, 27, 31, 32, 33, 7])))) (.branch (.branch (.leaf [33, 32, 33, 33, 8, 33, 33, 33, 32, 33, 33, 22, 32, 33, 33, 18, 33, 30, 24, 25, 33, 31, 28, 33, 32]) (.leaf [32, 33, 33, 33, 21, 14, 32, 31, 34, 34, 34, 32, 34, 34, 34, 32, 34, 34, 28, 34, 33, 34, 19, 34, 34])) (.branch (.leaf [28, 33, 34, 34, 32, 34, 34, 17, 15, 34, 17, 12, 33, 27, 31, 34, 33, 34, 31, 34, 34, 32, 34, 34, 34]) (.branch (.leaf [30, 34, 34, 31, 29, 34, 34, 12, 34, 32, 31, 27, 34, 17, 33, 34, 32, 31, 34, 34, 34, 33, 30, 10, 31]) (.leaf [34, 33, 35, 35, 35, 33, 35, 35, 35, 31, 35, 35, 34, 35, 30, 35, 34, 35, 35, 33, 10, 35, 35, 34, 35]))))) (.branch (.branch (.branch (.leaf [35, 34, 32, 35, 34, 32, 32, 27, 34, 35, 15, 35, 31, 35, 35, 34, 35, 35, 35, 34, 35, 35, 24, 32, 35]) (.leaf [35, 29, 35, 23, 24, 32, 35, 34, 32, 35, 33, 33, 35, 35, 35, 15, 30, 28, 34, 35, 22, 34, 34, 36, 36])) (.branch (.leaf [36, 32, 36, 36, 36, 35, 36, 36, 4, 36, 35, 36, 35, 36, 36, 25, 35, 36, 36, 19, 36, 36, 14, 35, 36]) (.branch (.leaf [32, 33, 35, 34, 32, 36, 33, 36, 35, 36, 36, 32, 36, 36, 36, 33, 36, 36, 28, 20, 36, 36, 30, 36, 29]) (.leaf [35, 35, 36, 34, 33, 36, 8, 35, 36, 36, 36, 9, 35, 32, 28, 36, 35, 29, 9, 36, 15, 37, 37, 37, 25])))) (.branch (.branch (.leaf [37, 37, 37, 35, 37, 37, 36, 37, 36, 37, 35, 37, 37, 36, 33, 37, 37, 24, 37, 37, 3, 31, 37, 36, 32]) (.leaf [29, 34, 31, 37, 36, 37, 28, 37, 37, 36, 37, 37, 37, 11, 37, 37, 20, 35, 37, 37, 31, 37, 36, 17, 33])) (.branch (.leaf [37, 30, 24, 37, 34, 3, 37, 37, 37, 28, 28, 36, 36, 37, 30, 26, 25, 37, 31, 10, 24, 38, 38, 38, 37]) (.branch (.leaf [38, 38, 38, 36, 38, 38, 37, 38, 18, 38, 37, 38, 38, 33, 37, 38, 38, 37, 38, 38, 35, 37, 38, 33, 35]) (.leaf [25, 35, 37, 38, 3, 38, 36, 38, 38, 35, 38, 38, 38, 36, 38, 38, 34, 36, 38, 38, 37, 38, 28, 35, 2]))))))

private lemma xChunk2_valid : checkXTree yTreeData 1000 xChunk2 = true := by decide

private lemma xChunk2_len : xtLen xChunk2 = 500 := by decide

private def xChunk3 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [38, 37, 35, 38, 28, 35, 38, 38, 38, 37, 37, 32, 15, 38, 13, 19, 21, 38, 35, 35, 31, 34, 37, 39, 39]) (.leaf [39, 37, 39, 39, 39, 35, 39, 39, 36, 39, 38, 39, 35, 39, 39, 34, 37, 39, 39, 29, 39, 39, 36, 33, 39])) (.branch (.leaf [32, 30, 38, 38, 37, 39, 32, 39, 28, 39, 39, 37, 39, 39, 39, 37, 39, 39, 28, 38, 39, 39, 26, 39, 17]) (.branch (.leaf [21, 38, 39, 35, 28, 39, 38, 22, 39, 39, 39, 26, 33, 35, 36, 39, 34, 35, 30, 39, 28, 36, 38, 34, 38]) (.leaf [37, 39, 40, 40, 40, 29, 40, 40, 40, 35, 40, 40, 39, 40, 37, 40, 39, 40, 40, 39, 37, 40, 40, 39, 40])))) (.branch (.branch (.leaf [40, 8, 23, 40, 39, 39, 36, 37, 17, 40, 36, 40, 4, 40, 40, 38, 40, 40, 40, 21, 40, 40, 39, 33, 40]) (.leaf [40, 31, 40, 39, 34, 23, 40, 31, 39, 40, 35, 39, 40, 40, 40, 4, 35, 35, 34, 40, 37, 36, 38, 40, 39])) (.branch (.leaf [38, 39, 28, 39, 31, 40, 40, 34, 41, 41, 41, 38, 41, 41, 41, 37, 41, 41, 39, 41, 40, 41, 30, 41, 41]) (.branch (.leaf [38, 1, 41, 41, 37, 41, 41, 38, 40, 41, 31, 33, 35, 40, 32, 41, 30, 41, 39, 41, 41, 38, 41, 41, 41]) (.leaf [40, 41, 41, 28, 9, 41, 41, 40, 41, 37, 31, 37, 41, 38, 33, 41, 40, 35, 41, 41, 41, 21, 19, 25, 39]))))) (.branch (.branch (.branch (.leaf [41, 35, 39, 40, 41, 40, 38, 40, 39, 25, 40, 41, 41, 39, 35, 38, 42, 42, 42, 30, 42, 42, 42, 41, 42]) (.leaf [42, 41, 42, 36, 42, 39, 42, 42, 41, 39, 42, 42, 15, 42, 42, 41, 25, 42, 30, 41, 12, 40, 40, 42, 33])) (.branch (.leaf [42, 39, 42, 42, 37, 42, 42, 42, 36, 42, 42, 38, 31, 42, 42, 39, 42, 14, 41, 38, 42, 41, 41, 42, 36]) (.branch (.leaf [18, 42, 42, 42, 22, 31, 40, 40, 42, 41, 38, 41, 42, 41, 27, 32, 41, 40, 39, 42, 42, 34, 35, 36, 42]) (.leaf [6, 43, 43, 43, 31, 43, 43, 43, 30, 43, 43, 24, 43, 40, 43, 40, 43, 43, 24, 34, 43, 43, 42, 43, 43])))) (.branch (.branch (.leaf [35, 36, 43, 41, 38, 40, 37, 28, 43, 39, 43, 39, 43, 43, 42, 43, 43, 43, 40, 43, 43, 42, 37, 43, 43]) (.leaf [40, 43, 20, 38, 42, 43, 29, 28, 43, 41, 28, 43, 43, 43, 24, 35, 30, 42, 43, 42, 34, 42, 43, 41, 42])) (.branch (.leaf [15, 41, 27, 37, 43, 43, 38, 41, 17, 43, 40, 43, 41, 44, 44, 44, 43, 44, 44, 44, 35, 44, 44, 36, 44]) (.branch (.leaf [29, 44, 38, 44, 44, 10, 42, 44, 44, 3, 44, 44, 43, 40, 44, 40, 11, 40, 39, 25, 44, 19, 44, 18, 44]) (.leaf [44, 38, 44, 44, 44, 39, 44, 44, 38, 40, 44, 44, 28, 44, 43, 43, 40, 44, 41, 14, 44, 42, 24, 44, 44]))))))

private lemma xChunk3_valid : checkXTree yTreeData 1500 xChunk3 = true := by decide

private lemma xChunk3_len : xtLen xChunk3 = 500 := by decide

private def xChunk4 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [44, 42, 43, 41, 43, 44, 43, 38, 39, 44, 30, 38, 19, 42, 36, 42, 44, 44, 22, 39, 42, 44, 35, 44, 38]) (.leaf [34, 31, 45, 45, 45, 23, 45, 45, 45, 44, 45, 45, 42, 45, 29, 45, 43, 45, 45, 44, 44, 45, 45, 41, 45])) (.branch (.leaf [45, 21, 34, 45, 31, 41, 41, 42, 42, 45, 39, 45, 44, 45, 45, 42, 45, 45, 45, 42, 45, 45, 41, 44, 45]) (.branch (.leaf [45, 44, 45, 24, 37, 43, 45, 40, 20, 45, 42, 43, 45, 45, 45, 21, 44, 21, 44, 45, 38, 44, 26, 45, 42]) (.leaf [43, 39, 6, 42, 2, 45, 45, 36, 44, 3, 45, 16, 45, 7, 43, 34, 45, 45, 46, 46, 46, 44, 46, 46, 46])))) (.branch (.branch (.leaf [5, 46, 46, 44, 46, 8, 46, 44, 46, 46, 35, 23, 46, 46, 42, 46, 46, 43, 43, 46, 19, 36, 38, 42, 43]) (.leaf [46, 45, 46, 37, 46, 46, 19, 46, 46, 46, 8, 46, 46, 41, 44, 46, 46, 44, 46, 35, 43, 43, 46, 44, 23])) (.branch (.leaf [46, 21, 26, 46, 46, 46, 44, 45, 35, 43, 46, 29, 44, 43, 46, 32, 34, 44, 41, 5, 44, 46, 46, 41, 44]) (.branch (.leaf [41, 46, 43, 46, 25, 42, 42, 46, 46, 44, 45, 47, 47, 47, 46, 47, 47, 47, 46, 47, 47, 45, 47, 43, 47]) (.leaf [46, 47, 47, 38, 46, 47, 47, 25, 47, 47, 25, 44, 47, 37, 39, 43, 46, 46, 47, 41, 47, 42, 47, 47, 34]))))) (.branch (.branch (.branch (.leaf [47, 47, 47, 46, 47, 47, 46, 46, 47, 47, 38, 47, 45, 27, 23, 47, 34, 45, 47, 46, 45, 47, 47, 47, 45]) (.leaf [44, 46, 15, 47, 37, 29, 45, 47, 42, 45, 39, 30, 33, 46, 47, 47, 43, 42, 40, 47, 39, 47, 26, 45, 44])) (.branch (.leaf [47, 47, 45, 44, 47, 45, 48, 48, 48, 32, 48, 48, 48, 46, 48, 48, 42, 48, 47, 48, 44, 48, 48, 42, 26]) (.branch (.leaf [48, 48, 44, 48, 48, 45, 43, 48, 41, 47, 47, 43, 45, 48, 30, 48, 47, 48, 48, 46, 48, 48, 48, 46, 48]) (.leaf [48, 35, 16, 48, 48, 24, 48, 43, 46, 36, 48, 46, 47, 48, 47, 46, 48, 48, 48, 47, 35, 44, 46, 48, 41])))) (.branch (.branch (.leaf [46, 33, 48, 45, 46, 27, 47, 31, 44, 48, 48, 42, 7, 45, 48, 45, 48, 45, 46, 47, 48, 48, 40, 5, 48]) (.leaf [45, 47, 48, 49, 49, 49, 48, 49, 49, 49, 46, 49, 49, 48, 49, 42, 49, 48, 49, 49, 29, 46, 49, 49, 18])) (.branch (.leaf [49, 49, 33, 46, 49, 48, 39, 37, 33, 44, 49, 48, 49, 46, 49, 49, 48, 49, 49, 49, 48, 49, 49, 44, 11]) (.branch (.leaf [49, 49, 20, 49, 47, 46, 31, 49, 47, 48, 49, 48, 44, 49, 49, 49, 45, 45, 47, 46, 49, 43, 47, 10, 49]) (.leaf [44, 48, 42, 41, 46, 39, 49, 49, 46, 45, 29, 49, 10, 49, 48, 46, 46, 49, 49, 36, 44, 49, 41, 24, 49]))))))

private lemma xChunk4_valid : checkXTree yTreeData 2000 xChunk4 = true := by decide

private lemma xChunk4_len : xtLen xChunk4 = 500 := by decide

private def xChunk5 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [48, 48, 50, 50, 50, 35, 50, 50, 50, 49, 50, 50, 45, 50, 49, 50, 44, 50, 50, 38, 22, 50, 50, 45, 50]) (.leaf [50, 49, 49, 50, 27, 47, 47, 48, 49, 50, 48, 50, 45, 50, 50, 31, 50, 50, 50, 47, 50, 50, 25, 47, 50])) (.branch (.leaf [50, 46, 50, 48, 49, 48, 50, 46, 49, 50, 48, 49, 50, 50, 50, 23, 13, 48, 31, 50, 38, 31, 47, 50, 47]) (.branch (.leaf [46, 47, 48, 38, 28, 50, 50, 31, 47, 48, 50, 49, 50, 45, 38, 33, 50, 50, 49, 28, 50, 39, 49, 50, 25]) (.leaf [47, 36, 50, 51, 51, 51, 31, 51, 51, 51, 38, 51, 51, 50, 51, 42, 51, 17, 51, 51, 29, 5, 51, 51, 46])))) (.branch (.branch (.leaf [51, 51, 17, 46, 51, 39, 39, 50, 49, 36, 51, 29, 51, 49, 51, 51, 50, 51, 51, 51, 32, 51, 51, 46, 44]) (.leaf [51, 51, 49, 51, 44, 50, 47, 51, 34, 3, 51, 37, 18, 51, 51, 51, 49, 48, 47, 48, 51, 48, 50, 32, 51])) (.branch (.leaf [46, 45, 45, 49, 48, 3, 51, 51, 46, 30, 50, 51, 39, 51, 25, 34, 47, 51, 51, 49, 49, 51, 50, 40, 51]) (.branch (.leaf [44, 49, 49, 51, 1, 18, 52, 52, 52, 51, 52, 52, 52, 49, 52, 52, 41, 52, 45, 52, 44, 52, 52, 49, 39]) (.leaf [52, 52, 51, 52, 52, 34, 50, 52, 51, 40, 47, 49, 50, 52, 48, 52, 51, 52, 52, 41, 52, 52, 52, 47, 52]))))) (.branch (.branch (.branch (.leaf [52, 50, 44, 52, 52, 37, 52, 21, 51, 50, 52, 51, 13, 52, 49, 50, 52, 52, 52, 21, 18, 31, 47, 52, 45]) (.leaf [49, 49, 52, 10, 41, 50, 27, 38, 29, 52, 52, 51, 44, 38, 52, 41, 52, 49, 51, 50, 52, 52, 51, 51, 52])) (.branch (.leaf [50, 50, 52, 40, 41, 50, 52, 43, 43, 46, 21, 53, 53, 53, 21, 53, 53, 53, 15, 53, 53, 50, 53, 48, 53]) (.branch (.leaf [27, 53, 53, 21, 52, 53, 53, 51, 53, 53, 50, 52, 53, 51, 50, 13, 52, 49, 53, 52, 53, 51, 53, 53, 16]) (.leaf [53, 53, 53, 50, 53, 53, 48, 52, 53, 53, 51, 53, 42, 50, 52, 53, 51, 50, 53, 35, 37, 53, 53, 53, 51])))) (.branch (.branch (.leaf [50, 52, 37, 53, 41, 46, 51, 53, 49, 50, 40, 27, 42, 49, 53, 53, 50, 40, 29, 53, 51, 53, 31, 42, 49]) (.leaf [53, 53, 51, 41, 53, 47, 51, 53, 35, 49, 23, 53, 47, 51, 43, 35, 23, 53, 54, 54, 54, 45, 54, 54, 54])) (.branch (.leaf [35, 54, 54, 15, 54, 42, 54, 52, 54, 54, 53, 52, 54, 54, 38, 54, 54, 50, 37, 54, 40, 53, 50, 37, 53]) (.branch (.leaf [54, 34, 54, 52, 54, 54, 48, 54, 54, 54, 52, 54, 54, 52, 53, 54, 54, 52, 54, 53, 34, 44, 54, 47, 32]) (.leaf [54, 51, 52, 54, 54, 54, 53, 50, 47, 52, 54, 42, 50, 28, 54, 37, 39, 51, 47, 53, 18, 54, 54, 52, 44]))))))

private lemma xChunk5_valid : checkXTree yTreeData 2500 xChunk5 = true := by decide

private lemma xChunk5_len : xtLen xChunk5 = 500 := by decide

private def xChunk6 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [48, 54, 18, 54, 52, 53, 53, 54, 54, 52, 29, 54, 50, 37, 54, 43, 52, 50, 54, 50, 47, 40, 48, 49, 54]) (.leaf [54, 52, 55, 55, 55, 32, 55, 55, 55, 44, 55, 55, 53, 55, 52, 55, 54, 55, 55, 42, 44, 55, 55, 54, 55])) (.branch (.leaf [55, 53, 50, 55, 53, 39, 54, 54, 53, 55, 53, 55, 44, 55, 55, 53, 55, 55, 55, 54, 55, 55, 53, 54, 55]) (.branch (.leaf [55, 54, 55, 52, 52, 50, 55, 53, 51, 55, 47, 53, 55, 55, 55, 45, 49, 38, 38, 55, 52, 36, 49, 55, 51]) (.leaf [45, 54, 53, 53, 49, 55, 55, 14, 54, 53, 55, 49, 55, 54, 53, 48, 55, 55, 51, 49, 55, 53, 50, 55, 32])))) (.branch (.branch (.leaf [33, 27, 55, 39, 51, 53, 53, 46, 55, 55, 45, 43, 18, 56, 56, 56, 43, 56, 56, 56, 52, 56, 56, 54, 56]) (.leaf [55, 56, 50, 56, 56, 48, 17, 56, 56, 45, 56, 56, 55, 52, 56, 55, 55, 54, 51, 39, 56, 28, 56, 48, 56])) (.branch (.leaf [56, 53, 56, 56, 56, 55, 56, 56, 53, 53, 56, 56, 43, 56, 54, 50, 52, 56, 54, 43, 56, 54, 55, 56, 56]) (.branch (.leaf [56, 1, 52, 50, 39, 56, 16, 40, 34, 56, 55, 39, 52, 50, 48, 41, 56, 56, 50, 4, 50, 56, 55, 56, 37]) (.leaf [47, 46, 56, 56, 22, 52, 56, 52, 32, 56, 43, 52, 54, 56, 46, 3, 44, 46, 52, 56, 56, 36, 45, 48, 56]))))) (.branch (.branch (.branch (.leaf [53, 57, 57, 57, 38, 57, 57, 57, 38, 57, 57, 56, 57, 52, 57, 42, 57, 57, 56, 54, 57, 57, 47, 57, 57]) (.leaf [25, 56, 57, 43, 54, 44, 55, 46, 57, 55, 57, 9, 57, 57, 56, 57, 57, 57, 56, 57, 57, 56, 51, 57, 57])) (.branch (.leaf [54, 57, 55, 25, 51, 57, 20, 54, 57, 20, 45, 57, 57, 57, 51, 21, 50, 53, 57, 55, 48, 56, 57, 2, 11]) (.branch (.leaf [55, 55, 36, 56, 57, 57, 39, 56, 56, 57, 53, 57, 55, 46, 48, 57, 57, 31, 47, 57, 49, 55, 57, 53, 12]) (.leaf [51, 57, 32, 27, 52, 52, 52, 57, 57, 49, 55, 53, 57, 54, 56, 51, 58, 58, 58, 50, 58, 58, 58, 56, 58])))) (.branch (.branch (.leaf [58, 53, 58, 56, 58, 38, 58, 58, 43, 40, 58, 58, 56, 58, 58, 57, 21, 58, 50, 52, 56, 51, 52, 58, 56]) (.leaf [58, 56, 58, 58, 57, 58, 58, 58, 46, 58, 58, 45, 51, 58, 58, 42, 58, 52, 38, 10, 58, 57, 52, 58, 54])) (.branch (.leaf [15, 58, 58, 58, 56, 56, 53, 27, 58, 57, 54, 56, 58, 48, 10, 23, 57, 54, 49, 58, 58, 57, 42, 56, 58]) (.branch (.leaf [38, 58, 51, 52, 46, 58, 58, 56, 56, 58, 55, 53, 58, 39, 49, 41, 58, 55, 54, 37, 51, 56, 58, 58, 27]) (.leaf [56, 49, 58, 52, 54, 57, 57, 24, 59, 59, 59, 57, 59, 59, 59, 58, 59, 59, 43, 59, 45, 59, 51, 59, 59]))))))

private lemma xChunk6_valid : checkXTree yTreeData 3000 xChunk6 = true := by decide

private lemma xChunk6_len : xtLen xChunk6 = 500 := by decide

private def xChunk7 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [57, 58, 59, 59, 58, 59, 59, 55, 57, 59, 56, 56, 57, 21, 57, 59, 50, 59, 1, 59, 59, 58, 59, 59, 59]) (.leaf [51, 59, 59, 41, 57, 59, 59, 43, 59, 25, 50, 58, 59, 54, 43, 59, 35, 57, 59, 59, 59, 49, 47, 42, 58])) (.branch (.leaf [59, 55, 39, 55, 59, 52, 58, 55, 53, 51, 58, 59, 59, 50, 55, 50, 59, 54, 59, 18, 57, 57, 59, 59, 42]) (.branch (.leaf [50, 59, 56, 56, 59, 52, 44, 26, 59, 57, 44, 46, 45, 57, 59, 59, 48, 58, 53, 59, 58, 58, 52, 50, 49]) (.leaf [52, 58, 60, 60, 60, 55, 60, 60, 60, 58, 60, 60, 57, 60, 57, 60, 57, 60, 60, 54, 58, 60, 60, 58, 60])))) (.branch (.branch (.leaf [60, 54, 58, 60, 58, 47, 41, 45, 57, 60, 45, 60, 58, 60, 60, 57, 60, 60, 60, 58, 60, 60, 55, 56, 60]) (.leaf [60, 28, 60, 59, 50, 56, 60, 58, 58, 60, 53, 12, 60, 60, 60, 58, 59, 38, 56, 60, 45, 44, 21, 60, 45])) (.branch (.leaf [56, 58, 59, 59, 47, 60, 60, 34, 36, 57, 60, 58, 60, 56, 22, 57, 60, 60, 49, 51, 60, 57, 37, 60, 58]) (.branch (.leaf [54, 19, 60, 58, 47, 53, 49, 37, 60, 60, 51, 54, 59, 60, 42, 55, 56, 58, 59, 53, 52, 55, 50, 61, 61]) (.leaf [61, 60, 61, 61, 61, 59, 61, 61, 53, 61, 55, 61, 60, 61, 61, 60, 60, 61, 61, 59, 61, 61, 57, 58, 61]))))) (.branch (.branch (.branch (.leaf [44, 35, 34, 60, 59, 61, 37, 61, 59, 61, 61, 59, 61, 61, 61, 46, 61, 61, 57, 52, 61, 61, 60, 61, 59]) (.leaf [59, 24, 61, 32, 52, 61, 59, 59, 61, 61, 61, 59, 56, 57, 55, 61, 44, 60, 59, 61, 42, 60, 60, 27, 58])) (.branch (.leaf [42, 61, 61, 59, 51, 58, 61, 24, 61, 55, 10, 58, 61, 61, 52, 37, 61, 38, 38, 61, 59, 35, 55, 61, 22]) (.branch (.leaf [53, 56, 52, 60, 61, 61, 60, 60, 23, 61, 45, 55, 60, 52, 56, 54, 55, 60, 33, 59, 60, 62, 62, 62, 60]) (.leaf [62, 62, 62, 61, 62, 62, 60, 62, 61, 62, 54, 62, 62, 60, 42, 62, 62, 31, 62, 62, 52, 57, 62, 60, 61])))) (.branch (.branch (.leaf [55, 61, 60, 62, 26, 62, 61, 62, 62, 53, 62, 62, 62, 51, 62, 62, 32, 58, 62, 62, 46, 62, 13, 32, 57]) (.leaf [62, 60, 53, 62, 41, 60, 62, 62, 62, 49, 56, 48, 60, 62, 48, 43, 59, 62, 61, 53, 56, 60, 60, 59, 62])) (.branch (.leaf [62, 52, 58, 59, 62, 46, 62, 54, 56, 27, 62, 62, 12, 40, 62, 59, 9, 62, 53, 58, 57, 62, 56, 48, 61]) (.branch (.leaf [6, 54, 62, 62, 53, 48, 33, 62, 61, 57, 27, 46, 57, 61, 25, 60, 61, 60, 59, 62, 62, 63, 63, 63, 60]) (.leaf [63, 63, 63, 32, 63, 63, 62, 63, 55, 63, 62, 63, 63, 47, 59, 63, 63, 10, 63, 63, 50, 52, 63, 61, 62]))))))

private lemma xChunk7_valid : checkXTree yTreeData 3500 xChunk7 = true := by decide

private lemma xChunk7_len : xtLen xChunk7 = 500 := by decide

private def xChunk8 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [59, 62, 50, 63, 62, 63, 43, 63, 63, 59, 63, 63, 63, 59, 63, 63, 62, 17, 63, 63, 59, 63, 61, 57, 4]) (.leaf [63, 61, 13, 63, 62, 51, 63, 63, 63, 50, 60, 62, 43, 63, 54, 62, 62, 63, 61, 59, 49, 57, 60, 59, 63])) (.branch (.leaf [63, 25, 49, 43, 63, 41, 63, 58, 46, 60, 63, 63, 50, 38, 63, 57, 46, 63, 41, 27, 54, 63, 62, 11, 61]) (.branch (.leaf [62, 62, 63, 63, 50, 56, 62, 63, 48, 61, 15, 62, 60, 61, 62, 55, 49, 42, 62, 63, 63, 61, 6, 64, 64]) (.leaf [64, 63, 64, 64, 64, 61, 64, 64, 60, 64, 63, 64, 61, 64, 64, 38, 16, 64, 64, 60, 64, 64, 63, 55, 64])))) (.branch (.branch (.leaf [57, 63, 41, 60, 63, 64, 59, 64, 59, 64, 64, 49, 64, 64, 64, 44, 64, 64, 52, 62, 64, 64, 53, 64, 62]) (.leaf [14, 55, 64, 53, 63, 64, 62, 14, 64, 64, 64, 63, 61, 61, 31, 64, 63, 60, 61, 64, 55, 59, 16, 57, 59])) (.branch (.leaf [58, 64, 64, 56, 62, 61, 64, 46, 64, 59, 49, 15, 64, 64, 38, 50, 64, 39, 57, 64, 53, 54, 63, 64, 59]) (.branch (.leaf [63, 63, 36, 61, 64, 64, 63, 62, 61, 64, 42, 63, 52, 45, 63, 58, 46, 16, 63, 62, 63, 64, 64, 55, 40]) (.leaf [63, 48, 65, 65, 65, 59, 65, 65, 65, 63, 65, 65, 64, 65, 30, 65, 17, 65, 65, 34, 59, 65, 65, 53, 65]))))) (.branch (.branch (.branch (.leaf [65, 64, 60, 65, 54, 59, 64, 58, 31, 65, 61, 65, 63, 65, 65, 59, 65, 65, 65, 63, 65, 65, 8, 61, 65]) (.leaf [65, 59, 65, 59, 62, 61, 65, 43, 52, 65, 62, 62, 65, 65, 65, 63, 63, 64, 64, 65, 50, 60, 59, 65, 24])) (.branch (.leaf [50, 61, 56, 62, 63, 65, 65, 10, 63, 47, 65, 53, 65, 60, 57, 19, 65, 65, 60, 37, 65, 32, 63, 65, 64]) (.branch (.leaf [52, 62, 65, 64, 11, 55, 62, 63, 65, 65, 48, 63, 54, 65, 56, 48, 64, 62, 63, 63, 64, 11, 64, 52, 60]) (.leaf [65, 65, 64, 63, 40, 64, 62, 65, 66, 66, 66, 64, 66, 66, 66, 65, 66, 66, 48, 66, 62, 66, 62, 66, 66])))) (.branch (.branch (.leaf [57, 64, 66, 66, 37, 66, 66, 65, 62, 66, 65, 54, 52, 53, 64, 66, 59, 66, 50, 66, 66, 64, 66, 66, 66]) (.leaf [48, 66, 66, 62, 63, 66, 66, 62, 66, 7, 65, 63, 66, 47, 61, 66, 63, 65, 66, 66, 66, 65, 65, 56, 62])) (.branch (.leaf [66, 41, 58, 63, 66, 53, 64, 49, 15, 61, 64, 66, 66, 37, 61, 59, 66, 50, 66, 46, 43, 55, 66, 66, 64]) (.branch (.leaf [60, 66, 57, 65, 66, 37, 65, 65, 66, 64, 53, 64, 65, 64, 66, 66, 62, 65, 43, 66, 65, 64, 25, 58, 65]) (.leaf [39, 65, 63, 54, 18, 64, 66, 66, 52, 65, 61, 63, 64, 66, 46, 65, 67, 67, 67, 62, 67, 67, 67, 65, 67]))))))

private lemma xChunk8_valid : checkXTree yTreeData 4000 xChunk8 = true := by decide

private lemma xChunk8_len : xtLen xChunk8 = 500 := by decide

private def xChunk9 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [67, 63, 67, 46, 67, 65, 67, 67, 63, 66, 67, 67, 43, 67, 67, 33, 66, 67, 65, 65, 55, 63, 56, 67, 60]) (.leaf [67, 65, 67, 67, 57, 67, 67, 67, 55, 67, 67, 63, 65, 67, 67, 62, 67, 3, 64, 60, 67, 65, 65, 67, 63])) (.branch (.leaf [40, 67, 67, 67, 62, 64, 59, 62, 67, 60, 65, 54, 67, 24, 65, 56, 50, 58, 26, 67, 67, 61, 61, 22, 67]) (.branch (.leaf [56, 67, 42, 65, 59, 67, 67, 47, 64, 67, 15, 58, 67, 66, 49, 65, 67, 65, 66, 64, 9, 50, 67, 67, 65]) (.leaf [65, 66, 67, 43, 64, 66, 56, 66, 64, 65, 49, 47, 66, 64, 67, 67, 65, 61, 62, 66, 63, 67, 64, 53, 64])))) (.branch (.branch (.leaf [20, 68, 68, 68, 67, 68, 68, 68, 66, 68, 68, 66, 68, 56, 68, 52, 68, 68, 32, 67, 68, 68, 59, 68, 68]) (.leaf [66, 58, 68, 51, 53, 64, 66, 66, 68, 64, 68, 67, 68, 68, 53, 68, 68, 68, 66, 68, 68, 31, 65, 68, 68])) (.branch (.leaf [60, 68, 66, 66, 63, 68, 67, 63, 68, 65, 67, 68, 68, 68, 63, 44, 66, 39, 68, 62, 66, 45, 68, 60, 29]) (.branch (.leaf [54, 51, 58, 59, 68, 68, 48, 65, 58, 68, 60, 68, 65, 62, 54, 68, 68, 67, 64, 68, 67, 67, 68, 66, 39]) (.leaf [55, 68, 3, 45, 49, 66, 67, 68, 68, 67, 52, 28, 68, 67, 49, 67, 38, 65, 63, 65, 67, 64, 66, 67, 68]))))) (.branch (.branch (.branch (.leaf [68, 65, 67, 65, 67, 43, 68, 65, 51, 53, 55, 68, 67, 69, 69, 69, 67, 69, 69, 69, 52, 69, 69, 59, 69]) (.leaf [49, 69, 68, 69, 69, 63, 68, 69, 69, 68, 69, 69, 56, 65, 69, 67, 66, 65, 58, 67, 69, 68, 69, 66, 69])) (.branch (.leaf [69, 67, 69, 69, 69, 65, 69, 69, 31, 68, 69, 69, 33, 69, 64, 66, 68, 69, 39, 63, 69, 68, 60, 69, 69]) (.branch (.leaf [69, 59, 14, 67, 28, 69, 61, 25, 47, 69, 55, 56, 14, 66, 55, 53, 69, 69, 66, 61, 64, 69, 65, 69, 29]) (.leaf [42, 2, 69, 69, 67, 68, 69, 18, 54, 69, 64, 68, 63, 69, 67, 63, 68, 59, 66, 69, 69, 56, 58, 68, 69])))) (.branch (.branch (.leaf [68, 65, 65, 3, 63, 68, 50, 66, 68, 66, 60, 69, 69, 66, 68, 54, 64, 60, 69, 57, 66, 19, 68, 69, 45]) (.leaf [57, 69, 70, 70, 70, 60, 70, 70, 70, 62, 70, 70, 64, 70, 69, 70, 69, 70, 70, 66, 59, 70, 70, 66, 70])) (.branch (.leaf [70, 58, 63, 70, 68, 67, 67, 57, 69, 70, 65, 70, 62, 70, 70, 40, 70, 70, 70, 60, 70, 70, 64, 67, 70]) (.branch (.leaf [70, 59, 70, 69, 62, 25, 70, 69, 69, 70, 26, 55, 70, 70, 70, 64, 53, 62, 54, 70, 62, 67, 64, 70, 65]) (.leaf [55, 67, 68, 66, 45, 70, 70, 59, 59, 57, 70, 60, 70, 51, 69, 46, 70, 70, 69, 49, 70, 29, 67, 70, 68]))))))

private lemma xChunk9_valid : checkXTree yTreeData 4500 xChunk9 = true := by decide

private lemma xChunk9_len : xtLen xChunk9 = 500 := by decide

private def xChunk10 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [41, 67, 70, 69, 63, 44, 69, 66, 70, 70, 69, 63, 69, 70, 34, 68, 54, 69, 53, 36, 69, 67, 65, 1, 69]) (.leaf [70, 70, 46, 67, 60, 12, 55, 70, 57, 69, 45, 65, 70, 69, 60, 70, 70, 62, 71, 71, 71, 66, 71, 71, 71])) (.branch (.leaf [33, 71, 71, 70, 71, 70, 71, 70, 71, 71, 70, 69, 71, 71, 58, 71, 71, 63, 42, 71, 60, 68, 70, 69, 66]) (.branch (.leaf [71, 66, 71, 63, 71, 71, 17, 71, 71, 71, 70, 71, 71, 59, 55, 71, 71, 70, 71, 65, 63, 70, 71, 6, 58]) (.leaf [71, 65, 60, 71, 71, 71, 68, 61, 60, 24, 71, 68, 64, 45, 71, 47, 31, 48, 65, 50, 66, 71, 71, 63, 69])))) (.branch (.branch (.leaf [59, 71, 51, 71, 62, 66, 70, 71, 71, 60, 69, 71, 70, 64, 71, 67, 68, 70, 71, 28, 70, 49, 53, 58, 71]) (.leaf [71, 70, 69, 66, 71, 49, 70, 9, 25, 70, 61, 64, 60, 70, 59, 70, 71, 71, 43, 65, 23, 64, 66, 71, 60])) (.branch (.leaf [17, 68, 70, 71, 67, 70, 71, 71, 68, 65, 67, 72, 72, 72, 64, 72, 72, 72, 70, 72, 72, 71, 72, 71, 72]) (.branch (.leaf [70, 72, 72, 69, 68, 72, 72, 67, 72, 72, 60, 58, 72, 71, 49, 48, 61, 34, 72, 64, 72, 70, 72, 72, 18]) (.leaf [72, 72, 72, 45, 72, 72, 39, 66, 72, 72, 70, 72, 71, 71, 70, 72, 65, 53, 72, 60, 60, 72, 72, 72, 66]))))) (.branch (.branch (.branch (.leaf [64, 60, 66, 72, 63, 61, 63, 72, 48, 69, 65, 63, 64, 70, 72, 72, 66, 70, 49, 72, 45, 72, 71, 71, 70]) (.leaf [72, 72, 35, 71, 72, 69, 59, 72, 71, 70, 57, 72, 69, 65, 69, 71, 70, 72, 72, 64, 61, 57, 72, 28, 64])) (.branch (.leaf [71, 57, 38, 54, 71, 67, 71, 63, 32, 72, 72, 34, 49, 69, 71, 66, 72, 68, 71, 46, 69, 72, 45, 65, 72]) (.branch (.leaf [72, 59, 68, 69, 45, 37, 73, 73, 73, 71, 73, 73, 73, 58, 73, 73, 72, 73, 25, 73, 62, 73, 73, 65, 57]) (.leaf [73, 73, 62, 73, 73, 63, 72, 73, 67, 70, 38, 46, 71, 73, 45, 73, 61, 73, 73, 72, 73, 73, 73, 68, 73])))) (.branch (.branch (.leaf [73, 72, 37, 73, 73, 72, 73, 70, 69, 60, 73, 18, 70, 73, 11, 63, 73, 73, 73, 71, 60, 38, 9, 73, 67]) (.leaf [60, 64, 73, 59, 71, 53, 71, 52, 71, 73, 73, 69, 72, 69, 73, 72, 73, 70, 62, 70, 73, 73, 55, 65, 73])) (.branch (.leaf [71, 72, 73, 70, 72, 58, 73, 71, 72, 64, 72, 34, 73, 73, 70, 72, 64, 73, 72, 13, 60, 34, 72, 67, 72]) (.branch (.leaf [50, 69, 70, 57, 73, 73, 61, 72, 57, 70, 58, 73, 24, 70, 72, 66, 73, 70, 51, 73, 73, 69, 57, 49, 69]) (.leaf [68, 71, 72, 74, 74, 74, 69, 74, 74, 74, 72, 74, 74, 71, 74, 66, 74, 62, 74, 74, 62, 72, 74, 74, 26]))))))

private lemma xChunk10_valid : checkXTree yTreeData 5000 xChunk10 = true := by decide

private lemma xChunk10_len : xtLen xChunk10 = 500 := by decide

private def xChunk11 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [74, 74, 28, 63, 74, 72, 72, 51, 39, 56, 74, 29, 74, 47, 74, 74, 61, 74, 74, 74, 68, 74, 74, 72, 67]) (.leaf [74, 74, 62, 74, 39, 65, 67, 74, 59, 68, 74, 60, 72, 74, 74, 74, 41, 60, 63, 62, 74, 25, 72, 68, 74])) (.branch (.leaf [70, 72, 70, 71, 67, 51, 74, 74, 72, 72, 73, 74, 26, 74, 67, 57, 73, 74, 74, 71, 65, 74, 69, 71, 74]) (.branch (.leaf [72, 63, 69, 74, 63, 73, 59, 68, 68, 74, 74, 50, 67, 73, 74, 70, 64, 73, 71, 73, 41, 70, 64, 67, 67]) (.leaf [71, 74, 74, 70, 71, 23, 73, 28, 74, 73, 70, 69, 69, 74, 63, 67, 74, 74, 70, 72, 70, 71, 73, 73, 42])))) (.branch (.branch (.leaf [72, 72, 75, 75, 75, 73, 75, 75, 75, 73, 75, 75, 69, 75, 62, 75, 73, 75, 75, 62, 40, 75, 75, 74, 75]) (.leaf [75, 73, 63, 75, 69, 67, 42, 69, 64, 75, 35, 75, 56, 75, 75, 32, 75, 75, 75, 63, 75, 75, 74, 74, 75])) (.branch (.leaf [75, 53, 75, 42, 31, 58, 75, 73, 53, 75, 69, 1, 75, 75, 75, 59, 71, 73, 71, 75, 70, 73, 70, 75, 68]) (.branch (.leaf [66, 72, 58, 73, 74, 75, 75, 74, 74, 43, 75, 70, 75, 74, 52, 53, 75, 75, 74, 69, 75, 74, 68, 75, 38]) (.leaf [74, 65, 75, 55, 56, 48, 71, 74, 75, 75, 74, 72, 71, 75, 74, 64, 74, 66, 72, 71, 64, 39, 72, 63, 74]))))) (.branch (.branch (.branch (.leaf [75, 75, 61, 74, 71, 56, 74, 75, 68, 71, 56, 71, 75, 53, 73, 75, 75, 63, 61, 74, 74, 73, 51, 61, 67]) (.leaf [57, 74, 74, 76, 76, 76, 74, 76, 76, 76, 75, 76, 76, 74, 76, 71, 76, 52, 76, 76, 66, 70, 76, 76, 65])) (.branch (.leaf [76, 76, 4, 69, 76, 71, 72, 56, 40, 60, 76, 74, 76, 3, 76, 76, 73, 76, 76, 76, 4, 76, 76, 60, 70]) (.branch (.leaf [76, 76, 73, 76, 74, 31, 64, 76, 67, 72, 76, 72, 73, 76, 76, 76, 74, 57, 74, 70, 76, 73, 32, 73, 76]) (.leaf [74, 74, 71, 75, 69, 73, 76, 76, 70, 70, 74, 76, 75, 76, 66, 24, 54, 76, 76, 65, 75, 76, 45, 65, 76])))) (.branch (.branch (.leaf [67, 75, 72, 76, 38, 72, 75, 41, 59, 76, 76, 10, 72, 75, 76, 75, 71, 73, 32, 72, 69, 73, 72, 75, 57]) (.leaf [25, 76, 76, 29, 72, 75, 69, 56, 76, 73, 71, 74, 57, 76, 59, 69, 76, 76, 75, 75, 57, 38, 30, 74, 32])) (.branch (.leaf [75, 75, 69, 67, 76, 75, 77, 77, 77, 71, 77, 77, 77, 60, 77, 77, 64, 77, 64, 77, 32, 77, 77, 76, 56]) (.branch (.leaf [77, 77, 57, 77, 77, 13, 39, 77, 74, 69, 75, 76, 68, 77, 75, 77, 66, 77, 77, 68, 77, 77, 77, 76, 77]) (.leaf [77, 46, 66, 77, 77, 73, 77, 14, 69, 74, 77, 45, 60, 77, 64, 75, 77, 77, 77, 57, 74, 16, 67, 77, 75]))))))

private lemma xChunk11_valid : checkXTree yTreeData 5500 xChunk11 = true := by decide

private lemma xChunk11_len : xtLen xChunk11 = 500 := by decide

private def xChunk12 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [75, 66, 77, 57, 76, 66, 16, 76, 76, 77, 77, 41, 53, 76, 77, 74, 77, 50, 76, 73, 77, 77, 73, 70, 77]) (.leaf [76, 70, 77, 74, 17, 46, 77, 76, 63, 72, 76, 3, 77, 77, 76, 53, 76, 77, 74, 52, 70, 69, 73, 69, 76])) (.branch (.leaf [43, 67, 28, 76, 77, 77, 76, 71, 5, 61, 75, 77, 57, 68, 32, 63, 77, 75, 67, 77, 77, 3, 75, 28, 59]) (.branch (.leaf [38, 76, 76, 73, 17, 72, 76, 77, 71, 77, 38, 78, 78, 78, 77, 78, 78, 78, 73, 78, 78, 67, 78, 76, 78]) (.leaf [59, 78, 78, 73, 71, 78, 78, 75, 78, 78, 67, 76, 78, 73, 77, 76, 71, 25, 78, 68, 78, 77, 78, 78, 73])))) (.branch (.branch (.leaf [78, 78, 78, 74, 78, 78, 59, 68, 78, 78, 66, 78, 75, 67, 76, 78, 76, 75, 78, 75, 73, 78, 78, 78, 53]) (.leaf [76, 76, 59, 78, 66, 57, 66, 78, 68, 59, 77, 77, 64, 47, 78, 78, 77, 76, 46, 78, 66, 78, 74, 63, 77])) (.branch (.leaf [78, 78, 75, 77, 78, 77, 21, 78, 11, 75, 77, 78, 70, 77, 74, 69, 39, 78, 78, 77, 71, 74, 78, 73, 65]) (.branch (.leaf [72, 66, 77, 68, 20, 75, 77, 71, 56, 78, 78, 76, 30, 62, 41, 28, 78, 76, 76, 72, 54, 78, 77, 77, 78]) (.leaf [78, 72, 21, 55, 77, 77, 69, 45, 45, 77, 76, 38, 78, 70, 78, 74, 78, 16, 79, 79, 79, 62, 79, 79, 79]))))) (.branch (.branch (.branch (.leaf [77, 79, 79, 73, 79, 54, 79, 35, 79, 79, 74, 65, 79, 79, 77, 79, 79, 38, 77, 79, 58, 74, 68, 74, 76]) (.leaf [79, 78, 79, 66, 79, 79, 78, 79, 79, 79, 63, 79, 79, 76, 67, 79, 79, 77, 79, 77, 76, 77, 79, 66, 67])) (.branch (.leaf [79, 35, 76, 79, 79, 79, 66, 72, 76, 45, 79, 51, 78, 77, 79, 78, 78, 61, 75, 64, 77, 79, 79, 69, 68]) (.branch (.leaf [65, 79, 74, 79, 78, 66, 33, 79, 79, 67, 78, 79, 57, 75, 79, 78, 56, 63, 79, 67, 75, 71, 78, 59, 79]) (.leaf [79, 41, 74, 49, 79, 59, 76, 78, 50, 68, 50, 78, 66, 43, 78, 55, 79, 79, 69, 74, 77, 77, 74, 79, 75])))) (.branch (.branch (.leaf [25, 77, 78, 79, 71, 24, 79, 79, 3, 78, 78, 74, 72, 77, 78, 59, 37, 73, 48, 79, 70, 79, 24, 79, 75]) (.leaf [74, 79, 80, 80, 80, 78, 80, 80, 80, 75, 80, 80, 69, 80, 52, 80, 77, 80, 80, 78, 75, 80, 80, 78, 80])) (.branch (.leaf [80, 79, 77, 80, 65, 42, 67, 52, 79, 80, 74, 80, 79, 80, 80, 62, 80, 80, 80, 69, 80, 80, 78, 77, 80]) (.branch (.leaf [80, 78, 80, 49, 57, 77, 80, 77, 78, 80, 45, 77, 80, 80, 80, 64, 76, 60, 78, 80, 71, 72, 79, 80, 73]) (.leaf [78, 75, 64, 79, 76, 80, 80, 42, 79, 38, 80, 79, 80, 77, 76, 79, 80, 80, 64, 76, 80, 77, 79, 80, 47]))))))

private lemma xChunk12_valid : checkXTree yTreeData 6000 xChunk12 = true := by decide

private lemma xChunk12_len : xtLen xChunk12 = 500 := by decide

private def xChunk13 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [79, 75, 80, 21, 79, 48, 79, 70, 80, 80, 70, 74, 48, 80, 79, 62, 32, 68, 79, 78, 67, 79, 72, 32, 28]) (.leaf [80, 80, 73, 72, 72, 31, 78, 80, 27, 79, 79, 71, 80, 36, 74, 80, 80, 79, 78, 70, 70, 79, 62, 70, 75])) (.branch (.leaf [76, 77, 50, 80, 60, 80, 69, 80, 45, 69, 80, 69, 79, 81, 81, 81, 78, 81, 81, 81, 72, 81, 81, 76, 81]) (.branch (.leaf [71, 81, 44, 81, 81, 79, 77, 81, 81, 75, 81, 81, 76, 63, 81, 70, 29, 80, 63, 79, 81, 80, 81, 68, 81]) (.leaf [81, 78, 81, 81, 81, 72, 81, 81, 79, 73, 81, 81, 78, 81, 73, 79, 79, 81, 52, 77, 81, 74, 77, 81, 81])))) (.branch (.branch (.leaf [81, 76, 76, 80, 30, 81, 80, 80, 42, 81, 70, 78, 80, 24, 77, 63, 81, 81, 78, 55, 80, 81, 78, 81, 80]) (.leaf [42, 80, 81, 81, 72, 68, 81, 62, 67, 81, 75, 58, 71, 81, 78, 80, 45, 75, 58, 81, 81, 68, 76, 80, 81])) (.branch (.leaf [61, 79, 80, 77, 74, 80, 59, 79, 79, 70, 72, 81, 81, 79, 71, 75, 52, 72, 81, 80, 70, 43, 69, 81, 6]) (.branch (.leaf [80, 81, 81, 77, 58, 80, 78, 50, 50, 54, 70, 69, 80, 77, 81, 73, 81, 35, 81, 38, 76, 81, 80, 79, 77]) (.leaf [66, 82, 82, 82, 66, 82, 82, 82, 81, 82, 82, 78, 82, 26, 82, 77, 82, 82, 66, 47, 82, 82, 70, 82, 82]))))) (.branch (.branch (.branch (.leaf [73, 75, 82, 81, 3, 70, 74, 81, 82, 75, 82, 74, 82, 82, 32, 82, 82, 82, 74, 82, 82, 60, 19, 82, 82]) (.leaf [80, 82, 78, 59, 77, 82, 74, 63, 82, 80, 59, 82, 82, 82, 81, 61, 80, 81, 82, 78, 57, 53, 82, 81, 73])) (.branch (.leaf [79, 12, 78, 81, 82, 82, 81, 61, 79, 82, 81, 82, 81, 69, 74, 82, 82, 81, 76, 82, 81, 79, 82, 75, 81]) (.branch (.leaf [77, 82, 69, 75, 72, 73, 73, 82, 82, 81, 80, 71, 82, 81, 77, 47, 81, 80, 63, 65, 60, 56, 80, 78, 82]) (.leaf [82, 76, 21, 77, 81, 81, 82, 69, 78, 80, 50, 82, 81, 79, 82, 82, 81, 72, 78, 76, 67, 43, 55, 81, 76])))) (.branch (.branch (.leaf [65, 67, 82, 63, 82, 63, 82, 81, 81, 82, 76, 76, 80, 77, 43, 4, 83, 83, 83, 45, 83, 83, 83, 80, 83]) (.leaf [83, 38, 83, 73, 83, 75, 83, 83, 80, 82, 83, 83, 80, 83, 83, 74, 82, 83, 69, 80, 82, 82, 67, 83, 81])) (.branch (.leaf [83, 81, 83, 83, 56, 83, 83, 83, 30, 83, 83, 81, 79, 83, 83, 68, 83, 76, 38, 79, 83, 74, 70, 83, 69]) (.branch (.leaf [73, 83, 83, 83, 79, 82, 82, 11, 83, 80, 78, 82, 83, 80, 77, 69, 82, 80, 72, 83, 83, 77, 57, 82, 83]) (.leaf [82, 83, 78, 74, 76, 83, 83, 72, 82, 83, 46, 55, 83, 52, 82, 79, 83, 77, 68, 78, 11, 81, 83, 83, 25]))))))

private lemma xChunk13_valid : checkXTree yTreeData 6500 xChunk13 = true := by decide

private lemma xChunk13_len : xtLen xChunk13 = 500 := by decide

private def xChunk14 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [70, 82, 83, 81, 82, 79, 66, 64, 81, 24, 74, 75, 73, 39, 83, 83, 53, 82, 82, 73, 81, 83, 80, 43, 82]) (.leaf [82, 83, 77, 78, 83, 83, 72, 49, 55, 66, 50, 82, 46, 79, 77, 61, 63, 83, 81, 83, 82, 83, 71, 81, 83])) (.branch (.leaf [80, 80, 80, 42, 75, 77, 76, 79, 84, 84, 84, 83, 84, 84, 84, 45, 84, 84, 76, 84, 68, 84, 71, 84, 84]) (.branch (.leaf [62, 42, 84, 84, 6, 84, 84, 67, 77, 84, 83, 83, 82, 71, 82, 84, 82, 84, 81, 84, 84, 80, 84, 84, 84]) (.leaf [81, 84, 84, 80, 70, 84, 84, 71, 84, 70, 80, 7, 84, 81, 76, 84, 33, 83, 84, 84, 84, 83, 33, 70, 81])))) (.branch (.branch (.leaf [84, 83, 77, 81, 84, 69, 83, 77, 75, 83, 69, 84, 84, 83, 73, 83, 84, 69, 84, 56, 83, 60, 84, 84, 80]) (.leaf [68, 84, 83, 14, 84, 37, 46, 58, 84, 82, 67, 43, 83, 69, 84, 84, 83, 67, 64, 84, 50, 82, 63, 48, 80])) (.branch (.leaf [65, 74, 78, 46, 65, 55, 84, 84, 83, 80, 79, 23, 75, 84, 83, 83, 59, 67, 84, 83, 80, 84, 84, 71, 79]) (.branch (.leaf [79, 83, 42, 57, 75, 76, 82, 78, 5, 84, 83, 84, 81, 84, 77, 76, 84, 68, 78, 60, 72, 77, 82, 66, 83]) (.leaf [56, 55, 85, 85, 85, 66, 85, 85, 85, 77, 85, 85, 52, 85, 52, 85, 84, 85, 85, 53, 71, 85, 85, 84, 85]))))) (.branch (.branch (.branch (.leaf [85, 81, 84, 85, 83, 74, 83, 81, 35, 85, 74, 85, 66, 85, 85, 73, 85, 85, 85, 80, 85, 85, 14, 83, 85]) (.leaf [85, 82, 85, 76, 81, 83, 85, 78, 82, 85, 47, 74, 85, 85, 85, 74, 82, 50, 84, 85, 68, 80, 70, 85, 64])) (.branch (.leaf [45, 84, 70, 73, 82, 85, 85, 84, 75, 63, 85, 65, 85, 65, 45, 84, 85, 85, 58, 84, 85, 84, 49, 85, 83]) (.branch (.leaf [81, 48, 85, 60, 84, 83, 83, 17, 85, 85, 81, 84, 56, 85, 79, 61, 72, 53, 56, 80, 81, 82, 50, 83, 84]) (.leaf [85, 85, 13, 72, 69, 76, 84, 85, 81, 80, 75, 84, 85, 67, 79, 85, 85, 79, 84, 78, 52, 83, 81, 59, 82])))) (.branch (.branch (.leaf [82, 83, 84, 85, 71, 85, 73, 85, 76, 46, 85, 79, 83, 72, 78, 62, 84, 27, 73, 31, 84, 65, 85, 86, 86]) (.leaf [86, 83, 86, 86, 86, 46, 86, 86, 83, 86, 85, 86, 81, 86, 86, 83, 80, 86, 86, 84, 86, 86, 85, 84, 86])) (.branch (.leaf [76, 74, 82, 83, 78, 86, 84, 86, 59, 86, 86, 64, 86, 86, 86, 84, 86, 86, 71, 82, 86, 86, 84, 86, 61]) (.branch (.leaf [74, 54, 86, 85, 81, 86, 85, 85, 86, 86, 86, 25, 85, 80, 69, 86, 76, 85, 59, 86, 85, 81, 75, 82, 85]) (.leaf [80, 86, 86, 48, 53, 75, 86, 74, 86, 85, 81, 73, 86, 86, 59, 85, 86, 60, 80, 86, 38, 70, 84, 86, 67]))))))

private lemma xChunk14_valid : checkXTree yTreeData 7000 xChunk14 = true := by decide

private lemma xChunk14_len : xtLen xChunk14 = 500 := by decide

private def xChunk15 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [72, 51, 85, 84, 86, 86, 69, 74, 82, 86, 80, 83, 74, 78, 61, 84, 60, 73, 85, 85, 81, 86, 86, 80, 70]) (.leaf [85, 85, 66, 86, 65, 85, 35, 69, 86, 80, 82, 86, 86, 84, 83, 83, 83, 74, 84, 65, 80, 85, 85, 39, 86])) (.branch (.leaf [77, 86, 73, 86, 84, 76, 86, 72, 72, 66, 85, 75, 50, 70, 85, 72, 80, 75, 86, 17, 59, 87, 87, 87, 82]) (.branch (.leaf [87, 87, 87, 85, 87, 87, 86, 87, 39, 87, 83, 87, 87, 86, 58, 87, 87, 86, 87, 87, 84, 81, 87, 80, 85]) (.leaf [85, 66, 83, 87, 52, 87, 33, 87, 87, 85, 87, 87, 87, 64, 87, 87, 85, 82, 87, 87, 82, 87, 80, 84, 86])))) (.branch (.branch (.leaf [87, 81, 86, 87, 77, 72, 87, 87, 87, 82, 69, 84, 71, 87, 43, 47, 86, 87, 49, 58, 86, 78, 86, 82, 87]) (.leaf [87, 65, 86, 83, 87, 86, 87, 73, 78, 86, 87, 87, 79, 83, 87, 71, 85, 87, 82, 86, 81, 87, 85, 86, 50])) (.branch (.leaf [66, 86, 87, 87, 63, 80, 32, 87, 82, 85, 80, 83, 81, 59, 86, 86, 78, 80, 68, 87, 87, 86, 86, 76, 74]) (.branch (.leaf [83, 87, 73, 73, 71, 83, 87, 85, 86, 87, 87, 79, 85, 77, 41, 81, 73, 86, 86, 71, 67, 75, 87, 85, 87]) (.leaf [75, 87, 81, 78, 87, 53, 86, 78, 85, 67, 86, 79, 85, 80, 83, 83, 87, 85, 79, 85, 80, 88, 88, 88, 86]))))) (.branch (.branch (.branch (.leaf [88, 88, 88, 85, 88, 88, 36, 88, 83, 88, 62, 88, 88, 86, 85, 88, 88, 78, 88, 88, 86, 86, 88, 61, 84]) (.leaf [79, 84, 85, 88, 3, 88, 12, 88, 88, 85, 88, 88, 88, 85, 88, 88, 42, 85, 88, 88, 71, 88, 87, 62, 83])) (.branch (.leaf [88, 87, 56, 88, 74, 85, 88, 88, 88, 70, 61, 87, 76, 88, 87, 79, 63, 88, 87, 78, 87, 80, 82, 76, 88]) (.branch (.leaf [88, 42, 68, 87, 88, 84, 88, 87, 83, 87, 88, 88, 86, 86, 88, 84, 81, 88, 86, 65, 74, 88, 85, 83, 87]) (.leaf [82, 84, 88, 88, 71, 86, 46, 88, 82, 26, 32, 63, 87, 87, 24, 77, 81, 84, 78, 88, 88, 77, 84, 74, 87])))) (.branch (.branch (.leaf [85, 88, 85, 86, 78, 60, 88, 78, 86, 88, 88, 79, 72, 35, 79, 87, 87, 79, 49, 86, 80, 62, 88, 78, 88]) (.leaf [49, 88, 80, 77, 88, 83, 84, 84, 87, 74, 70, 55, 27, 86, 41, 86, 88, 51, 85, 57, 46, 85, 87, 89, 89])) (.branch (.leaf [89, 17, 89, 89, 89, 63, 89, 89, 76, 89, 86, 89, 46, 89, 89, 88, 88, 89, 89, 87, 89, 89, 81, 86, 89]) (.branch (.leaf [71, 45, 84, 87, 83, 89, 64, 89, 59, 89, 89, 69, 89, 89, 89, 77, 89, 89, 8, 70, 89, 89, 88, 89, 85]) (.leaf [88, 88, 89, 54, 80, 89, 88, 83, 89, 89, 89, 88, 83, 70, 88, 89, 71, 73, 88, 89, 88, 29, 72, 83, 85]))))))

private lemma xChunk15_valid : checkXTree yTreeData 7500 xChunk15 = true := by decide

private lemma xChunk15_len : xtLen xChunk15 = 500 := by decide

private def xChunk16 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [88, 89, 89, 88, 87, 61, 89, 88, 89, 88, 87, 87, 89, 89, 84, 84, 89, 88, 86, 89, 85, 88, 85, 89, 88]) (.leaf [79, 78, 75, 87, 89, 89, 81, 73, 48, 89, 67, 85, 88, 88, 79, 14, 85, 46, 83, 88, 88, 89, 89, 86, 88])) (.branch (.leaf [68, 87, 62, 89, 48, 83, 88, 64, 89, 17, 40, 89, 89, 81, 28, 88, 88, 87, 82, 82, 42, 75, 84, 13, 89]) (.branch (.leaf [85, 89, 87, 89, 88, 69, 89, 58, 88, 66, 65, 87, 83, 87, 86, 80, 84, 86, 89, 85, 87, 79, 88, 84, 86]) (.leaf [80, 87, 90, 90, 90, 70, 90, 90, 90, 88, 90, 90, 59, 90, 86, 90, 86, 90, 90, 88, 78, 90, 90, 81, 90])))) (.branch (.branch (.leaf [90, 74, 71, 90, 71, 49, 84, 87, 77, 90, 88, 90, 32, 90, 90, 81, 90, 90, 90, 31, 90, 90, 74, 78, 90]) (.leaf [90, 75, 90, 89, 84, 43, 90, 76, 89, 90, 86, 52, 90, 90, 90, 84, 89, 46, 81, 90, 89, 81, 89, 90, 83])) (.branch (.leaf [42, 83, 89, 76, 88, 90, 90, 84, 85, 89, 90, 89, 90, 30, 38, 84, 90, 90, 86, 89, 90, 73, 70, 90, 67]) (.branch (.leaf [80, 89, 90, 88, 70, 81, 81, 86, 90, 90, 84, 58, 86, 90, 89, 89, 66, 67, 75, 87, 87, 89, 89, 43, 42]) (.leaf [90, 90, 83, 54, 50, 74, 88, 90, 89, 83, 73, 47, 90, 73, 70, 90, 90, 89, 89, 81, 80, 86, 86, 66, 75]))))) (.branch (.branch (.branch (.leaf [58, 81, 88, 90, 84, 90, 89, 90, 82, 87, 90, 88, 87, 88, 58, 87, 60, 85, 35, 34, 88, 57, 90, 59, 89]) (.leaf [83, 88, 79, 84, 87, 38, 57, 87, 91, 91, 91, 89, 91, 91, 91, 85, 91, 91, 80, 91, 89, 91, 90, 91, 91])) (.branch (.leaf [85, 53, 91, 91, 64, 91, 91, 88, 66, 91, 83, 88, 89, 26, 65, 91, 77, 91, 87, 91, 91, 64, 91, 91, 91]) (.branch (.leaf [57, 91, 91, 90, 63, 91, 91, 90, 91, 85, 85, 84, 91, 71, 73, 91, 84, 90, 91, 91, 91, 24, 68, 85, 90]) (.leaf [91, 90, 68, 87, 91, 86, 90, 39, 62, 90, 71, 91, 91, 90, 87, 90, 91, 59, 91, 82, 85, 81, 91, 91, 80])))) (.branch (.branch (.leaf [82, 91, 90, 56, 91, 90, 71, 74, 91, 83, 87, 64, 74, 22, 91, 91, 85, 60, 90, 91, 88, 88, 83, 79, 45]) (.leaf [90, 90, 59, 89, 63, 90, 91, 91, 89, 36, 79, 56, 90, 91, 82, 73, 81, 73, 91, 89, 87, 91, 91, 85, 82])) (.branch (.leaf [56, 76, 42, 85, 89, 74, 86, 65, 89, 91, 90, 91, 88, 91, 90, 89, 91, 84, 67, 52, 87, 70, 89, 56, 89]) (.branch (.leaf [79, 83, 80, 91, 88, 77, 64, 88, 78, 86, 89, 86, 88, 90, 88, 90, 92, 92, 92, 60, 92, 92, 92, 91, 92]) (.leaf [92, 67, 92, 91, 92, 89, 92, 92, 81, 90, 92, 92, 38, 92, 92, 52, 90, 92, 88, 86, 84, 83, 81, 92, 83]))))))

private lemma xChunk16_valid : checkXTree yTreeData 8000 xChunk16 = true := by decide

private lemma xChunk16_len : xtLen xChunk16 = 500 := by decide

private def xChunk17 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [92, 89, 92, 92, 63, 92, 92, 92, 88, 92, 92, 81, 91, 92, 92, 65, 92, 85, 91, 86, 92, 76, 86, 92, 82]) (.leaf [77, 92, 92, 92, 73, 91, 75, 91, 92, 83, 90, 75, 92, 83, 88, 91, 90, 90, 89, 92, 92, 91, 90, 77, 92])) (.branch (.leaf [86, 92, 37, 77, 91, 92, 92, 84, 91, 92, 88, 91, 92, 85, 84, 57, 92, 81, 61, 85, 85, 89, 92, 92, 91]) (.branch (.leaf [91, 68, 92, 68, 83, 26, 91, 91, 47, 36, 87, 91, 90, 80, 92, 92, 43, 81, 91, 88, 88, 92, 81, 90, 86]) (.leaf [77, 92, 91, 91, 92, 92, 58, 77, 90, 80, 79, 89, 90, 88, 89, 79, 91, 92, 86, 92, 91, 92, 79, 80, 92])))) (.branch (.branch (.leaf [81, 90, 81, 90, 64, 84, 89, 90, 73, 91, 84, 92, 88, 79, 90, 88, 89, 61, 79, 91, 54, 91, 74, 91, 92]) (.leaf [76, 93, 93, 93, 88, 93, 93, 93, 7, 93, 93, 92, 93, 90, 93, 91, 93, 93, 88, 73, 93, 93, 91, 93, 93])) (.branch (.leaf [69, 86, 93, 87, 87, 90, 86, 76, 93, 83, 93, 66, 93, 93, 83, 93, 93, 93, 70, 93, 93, 92, 75, 93, 93]) (.branch (.leaf [84, 93, 88, 88, 84, 93, 92, 84, 93, 92, 55, 93, 93, 93, 87, 92, 91, 1, 93, 40, 92, 74, 93, 92, 41]) (.leaf [3, 85, 92, 91, 93, 93, 52, 89, 85, 93, 87, 93, 92, 80, 84, 93, 93, 77, 61, 93, 29, 84, 93, 69, 81]))))) (.branch (.branch (.branch (.leaf [90, 93, 90, 61, 55, 82, 84, 93, 93, 85, 88, 63, 93, 91, 92, 92, 64, 87, 91, 92, 81, 89, 89, 80, 93]) (.leaf [93, 92, 59, 13, 91, 74, 93, 86, 61, 81, 92, 93, 85, 82, 93, 93, 87, 70, 91, 41, 74, 90, 89, 91, 92])) (.branch (.leaf [91, 39, 93, 92, 93, 31, 93, 91, 1, 93, 90, 83, 49, 91, 89, 74, 74, 92, 90, 88, 91, 93, 69, 33, 82]) (.branch (.leaf [86, 42, 92, 75, 92, 75, 92, 85, 91, 93, 86, 53, 88, 94, 94, 94, 93, 94, 94, 94, 93, 94, 94, 92, 94]) (.leaf [69, 94, 70, 94, 94, 92, 87, 94, 94, 33, 94, 94, 76, 83, 94, 89, 86, 88, 60, 85, 94, 53, 94, 85, 94])))) (.branch (.branch (.leaf [94, 85, 94, 94, 94, 93, 94, 94, 77, 90, 94, 94, 70, 94, 88, 63, 93, 94, 82, 93, 94, 60, 90, 94, 94]) (.leaf [94, 84, 74, 91, 86, 94, 92, 87, 93, 94, 88, 92, 93, 87, 93, 85, 94, 94, 49, 79, 83, 94, 93, 94, 67])) (.branch (.leaf [85, 93, 94, 94, 93, 86, 94, 91, 91, 94, 81, 83, 89, 94, 77, 56, 83, 93, 93, 94, 94, 92, 88, 81, 94]) (.branch (.leaf [93, 92, 70, 83, 93, 87, 89, 71, 86, 35, 85, 94, 94, 89, 75, 75, 88, 54, 94, 90, 93, 93, 92, 94, 91]) (.leaf [86, 94, 94, 84, 76, 59, 92, 64, 92, 93, 83, 89, 66, 93, 94, 92, 94, 92, 94, 91, 79, 94, 66, 87, 91]))))))

private lemma xChunk17_valid : checkXTree yTreeData 8500 xChunk17 = true := by decide

private lemma xChunk17_len : xtLen xChunk17 = 500 := by decide

private def xChunk18 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [34, 91, 93, 92, 85, 17, 86, 81, 94, 85, 90, 55, 93, 21, 93, 77, 93, 86, 62, 89, 85, 94, 74, 93, 93]) (.leaf [85, 66, 95, 95, 95, 91, 95, 95, 95, 78, 95, 95, 61, 95, 87, 95, 86, 95, 95, 92, 91, 95, 95, 65, 95])) (.branch (.leaf [95, 75, 82, 95, 79, 91, 22, 73, 90, 95, 34, 95, 84, 95, 95, 91, 95, 95, 95, 35, 95, 95, 85, 94, 95]) (.branch (.leaf [95, 91, 95, 94, 86, 85, 95, 88, 47, 95, 94, 92, 95, 95, 95, 93, 93, 94, 83, 95, 94, 93, 91, 95, 94]) (.leaf [77, 94, 71, 87, 58, 95, 95, 70, 93, 94, 95, 82, 95, 94, 92, 92, 95, 95, 85, 89, 95, 82, 84, 95, 89])))) (.branch (.branch (.leaf [70, 82, 95, 64, 94, 94, 93, 91, 95, 95, 90, 94, 94, 95, 37, 62, 94, 90, 89, 45, 80, 65, 93, 94, 54]) (.leaf [95, 95, 84, 78, 92, 67, 84, 95, 94, 68, 92, 93, 95, 90, 52, 95, 95, 92, 93, 60, 82, 94, 78, 88, 92])) (.branch (.leaf [94, 87, 93, 95, 87, 95, 93, 95, 88, 92, 95, 74, 73, 93, 94, 87, 91, 72, 90, 86, 79, 86, 95, 90, 94]) (.branch (.leaf [36, 94, 76, 94, 74, 91, 89, 67, 93, 90, 95, 94, 93, 92, 88, 26, 93, 95, 96, 96, 96, 95, 96, 96, 96]) (.leaf [91, 96, 96, 92, 96, 70, 96, 81, 96, 96, 57, 72, 96, 96, 91, 96, 96, 71, 86, 96, 90, 88, 65, 92, 71]))))) (.branch (.branch (.branch (.leaf [96, 86, 96, 95, 96, 96, 95, 96, 96, 96, 84, 96, 96, 83, 81, 96, 96, 95, 96, 87, 95, 94, 96, 72, 95]) (.leaf [96, 95, 94, 96, 96, 96, 95, 62, 94, 95, 96, 83, 78, 95, 96, 95, 85, 24, 76, 69, 94, 96, 96, 95, 93])) (.branch (.leaf [93, 96, 95, 96, 87, 95, 88, 96, 96, 80, 79, 96, 67, 79, 96, 92, 91, 82, 96, 95, 82, 85, 90, 94, 96]) (.branch (.leaf [96, 95, 79, 47, 96, 95, 71, 86, 92, 94, 83, 74, 95, 86, 93, 92, 96, 96, 82, 94, 93, 95, 95, 96, 54]) (.leaf [89, 88, 93, 96, 88, 94, 96, 96, 67, 93, 95, 52, 94, 14, 95, 88, 48, 93, 94, 96, 86, 96, 84, 96, 92])))) (.branch (.branch (.leaf [94, 96, 70, 95, 91, 90, 78, 85, 87, 84, 90, 60, 90, 96, 88, 95, 91, 95, 88, 85, 94, 66, 58, 93, 95]) (.leaf [95, 96, 86, 94, 91, 90, 61, 91, 96, 95, 80, 97, 97, 97, 87, 97, 97, 97, 75, 97, 97, 60, 97, 93, 97])) (.branch (.leaf [84, 97, 97, 81, 89, 97, 97, 86, 97, 97, 91, 55, 97, 90, 30, 26, 79, 56, 97, 96, 97, 93, 97, 97, 52]) (.branch (.leaf [97, 97, 97, 96, 97, 97, 17, 50, 97, 97, 95, 97, 87, 74, 72, 97, 95, 96, 97, 82, 81, 97, 97, 97, 72]) (.leaf [96, 71, 49, 97, 96, 92, 96, 97, 89, 95, 83, 94, 94, 94, 97, 97, 87, 86, 96, 97, 89, 97, 47, 42, 93]))))))

private lemma xChunk18_valid : checkXTree yTreeData 9000 xChunk18 = true := by decide

private lemma xChunk18_len : xtLen xChunk18 = 500 := by decide

private def xChunk19 : XTree :=
  (.branch (.branch (.branch (.branch (.leaf [97, 97, 84, 91, 97, 87, 92, 97, 83, 96, 96, 97, 95, 83, 72, 81, 96, 97, 97, 87, 49, 96, 97, 95, 68]) (.leaf [93, 94, 92, 96, 94, 73, 89, 94, 95, 97, 97, 73, 96, 96, 94, 52, 97, 95, 87, 95, 93, 97, 56, 77, 97])) (.branch (.leaf [97, 96, 83, 95, 94, 96, 94, 95, 88, 93, 83, 91, 97, 85, 97, 89, 97, 83, 91, 97, 90, 81, 89, 93, 92]) (.branch (.leaf [87, 71, 95, 52, 96, 79, 97, 84, 96, 95, 94, 91, 92, 95, 88, 96, 96, 95, 93, 97, 90, 56, 58, 92, 88]) (.leaf [96, 97, 90, 80, 89, 97, 98, 98, 98, 92, 98, 98, 98, 73, 98, 98, 87, 98, 92, 98, 94, 98, 98, 76, 66])))) (.branch (.branch (.leaf [98, 98, 85, 98, 98, 92, 94, 98, 94, 90, 87, 76, 97, 98, 77, 98, 97, 98, 98, 51, 98, 98, 98, 62, 98]) (.leaf [98, 97, 94, 98, 98, 50, 98, 96, 97, 73, 98, 72, 92, 98, 68, 97, 98, 98, 98, 87, 75, 85, 97, 98, 97])) (.branch (.leaf [96, 95, 98, 82, 90, 88, 49, 97, 74, 98, 98, 97, 94, 55, 98, 76, 98, 76, 43, 88, 98, 98, 80, 96, 98]) (.branch (.leaf [89, 74, 98, 97, 80, 94, 98, 90, 31, 97, 97, 71, 98, 98, 97, 95, 89, 98, 95, 89, 91, 97, 77, 70, 96]) (.leaf [31, 87, 84, 96, 98, 98, 97, 94, 96, 86, 96, 98, 76, 95, 80, 80, 98, 96, 95, 98, 98, 94, 93, 97, 92]))))) (.branch (.branch (.branch (.leaf [88, 92, 54, 46, 61, 96, 92, 98, 93, 98, 94, 98, 97, 83, 98, 86, 89, 55, 96, 92, 86, 32, 97, 87, 97]) (.leaf [96, 98, 86, 87, 96, 94, 64, 91, 97, 97, 67, 70, 79, 50, 98, 90, 88, 87, 97, 94, 94, 98, 58, 86, 95])) (.branch (.leaf [98, 98, 92, 99, 99, 99, 81, 99, 99, 99, 88, 99, 99, 66, 99, 93, 99, 52, 99, 99, 95, 85, 99, 99, 58]) (.branch (.leaf [99, 99, 84, 76, 99, 62, 32, 98, 75, 35, 99, 98, 99, 96, 99, 99, 98, 99, 99, 99, 77, 99, 99, 66, 98]) (.leaf [99, 99, 94, 99, 72, 98, 97, 99, 81, 52, 99, 55, 73, 99, 99, 99, 96, 98, 97, 98, 99, 94, 34, 54, 99])))) (.branch (.branch (.leaf [95, 95, 98, 94, 90, 81, 99, 99, 77, 98, 92, 99, 52, 99, 51, 77, 97, 99, 99, 95, 90, 99, 98, 98, 99]) (.branch (.leaf [90, 95, 91, 99, 98, 98, 96, 97, 37, 99, 99, 94, 96, 88, 99, 75, 98, 97, 95, 96, 68, 97, 86, 84, 82]) (.leaf [98, 99, 99, 97, 96, 91, 78, 91, 99, 96, 97, 96, 97, 99, 98, 70, 99, 99, 98, 78, 94, 94, 90, 97, 95]))) (.branch (.leaf [87, 79, 89, 88, 99, 90, 99, 98, 99, 94, 73, 99, 94, 34, 91, 96, 92, 98, 97, 98, 94, 98, 97, 99, 77]) (.branch (.leaf [83, 97, 83, 98, 98, 96, 94, 55, 95, 95, 89, 99, 93, 98, 97, 96, 57, 86, 99, 93, 98, 85, 99, 99, 73]) (.leaf [96]))))))

private lemma xChunk19_valid : checkXTree yTreeData 9500 xChunk19 = true := by decide

private lemma xChunk19_len : xtLen xChunk19 = 501 := by decide

theorem main_proof : OMA.R_oeis_a230494_R1_H4_R1.H1 := by
  intro n hn1 hnle hn2 hn69 hn76
  by_cases h0 : n < 500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk0 0 xChunk0_valid n (by omega) (by rw [xChunk0_len]; omega) hn1 hn2 hn69 hn76
  by_cases h1 : n < 1000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk1 500 xChunk1_valid n (by omega) (by rw [xChunk1_len]; omega) hn1 hn2 hn69 hn76
  by_cases h2 : n < 1500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk2 1000 xChunk2_valid n (by omega) (by rw [xChunk2_len]; omega) hn1 hn2 hn69 hn76
  by_cases h3 : n < 2000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk3 1500 xChunk3_valid n (by omega) (by rw [xChunk3_len]; omega) hn1 hn2 hn69 hn76
  by_cases h4 : n < 2500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk4 2000 xChunk4_valid n (by omega) (by rw [xChunk4_len]; omega) hn1 hn2 hn69 hn76
  by_cases h5 : n < 3000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk5 2500 xChunk5_valid n (by omega) (by rw [xChunk5_len]; omega) hn1 hn2 hn69 hn76
  by_cases h6 : n < 3500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk6 3000 xChunk6_valid n (by omega) (by rw [xChunk6_len]; omega) hn1 hn2 hn69 hn76
  by_cases h7 : n < 4000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk7 3500 xChunk7_valid n (by omega) (by rw [xChunk7_len]; omega) hn1 hn2 hn69 hn76
  by_cases h8 : n < 4500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk8 4000 xChunk8_valid n (by omega) (by rw [xChunk8_len]; omega) hn1 hn2 hn69 hn76
  by_cases h9 : n < 5000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk9 4500 xChunk9_valid n (by omega) (by rw [xChunk9_len]; omega) hn1 hn2 hn69 hn76
  by_cases h10 : n < 5500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk10 5000 xChunk10_valid n (by omega) (by rw [xChunk10_len]; omega) hn1 hn2 hn69 hn76
  by_cases h11 : n < 6000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk11 5500 xChunk11_valid n (by omega) (by rw [xChunk11_len]; omega) hn1 hn2 hn69 hn76
  by_cases h12 : n < 6500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk12 6000 xChunk12_valid n (by omega) (by rw [xChunk12_len]; omega) hn1 hn2 hn69 hn76
  by_cases h13 : n < 7000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk13 6500 xChunk13_valid n (by omega) (by rw [xChunk13_len]; omega) hn1 hn2 hn69 hn76
  by_cases h14 : n < 7500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk14 7000 xChunk14_valid n (by omega) (by rw [xChunk14_len]; omega) hn1 hn2 hn69 hn76
  by_cases h15 : n < 8000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk15 7500 xChunk15_valid n (by omega) (by rw [xChunk15_len]; omega) hn1 hn2 hn69 hn76
  by_cases h16 : n < 8500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk16 8000 xChunk16_valid n (by omega) (by rw [xChunk16_len]; omega) hn1 hn2 hn69 hn76
  by_cases h17 : n < 9000
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk17 8500 xChunk17_valid n (by omega) (by rw [xChunk17_len]; omega) hn1 hn2 hn69 hn76
  by_cases h18 : n < 9500
  · exact checkXTree_sound yTreeData yTreeData_valid xChunk18 9000 xChunk18_valid n (by omega) (by rw [xChunk18_len]; omega) hn1 hn2 hn69 hn76
  exact checkXTree_sound yTreeData yTreeData_valid xChunk19 9500 xChunk19_valid n (by omega) (by rw [xChunk19_len]; omega) hn1 hn2 hn69 hn76

end OMA.P_oeis_a230494_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a230494_R1_H4_R1.H1 :=
  OMA.P_oeis_a230494_R1_H4_R1_H1.main_proof
