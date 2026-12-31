import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R2
import Mathlib.Tactic

/-!
# A301743. Interior-marker prefix exposure from single queue-head shifts and unexposed queue-head recurrence

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The weakened interior-marker prefix-exposure target is
`OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H2` (merged in PR #403423), building on
@bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H2` via a purely `Valid`-level
pigeonhole principle on active queue heads:

For any valid sequence `a` and any nonzero-headed decimal word `v = e :: u`
(`e ≠ 0`), whenever `v` appears at the head of the active queue at step `n`
(`digitStr a (n + 1) ++ v <+: digitStr (fun k => a k + a (k + 1)) n`) without
being exposed as a prefix of `a (n + 1)` (`¬ (v <+: (Nat.digits 10 (a (n + 1))).reverse)`),
the term `a (n + 1)` MUST consume a strict guarded prefix of `v` (ending right
before one of the `nzList v - 1` nonzero digits of `u`). By injectivity of `a`,
at most `nzList v - 1` distinct steps `n` can ever fail to expose `v`.

This splits `OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H2` into two orthogonal hypotheses:
1. `H1` (marker-class single queue-head shift): for each `m > 0`, there exist a
   marker word `w` and cutoff `I` such that every `w`-marked term `a i` (`i ≥ I`)
   with `D (a i) = d :: (z ++ e :: u)` has its shifted suffix `e :: u` appear at
   the head of the active queue at least ONCE (`∃ n, digitStr a (n + 1) ++ (e :: u) <+: digitStr sums n`).
2. `H2` (queue-head recurrence of unexposed prefixes): whenever a nonzero-headed
   word `e :: u` appears at the head of the active queue at step `n` and is cut
   short (`¬ (e :: u <+: D (a (n + 1)))`), it reappears at the head of a strictly
   later active queue `n' > n`.

By the exact `nzList (e :: u) - 1` guarded-prefix ceiling, `H1` and `H2` force
`∃ n, e :: u <+: (Nat.digits 10 (a (n + 1))).reverse` within at most
`nzList (e :: u)` queue-head hits.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R2_H2_R1
open OMA.S_oeis_a301743
open scoped Classical

private def nzList (v : List ℕ) : ℕ := (v.filter (· ≠ 0)).length

private theorem nzList_cons_ne_zero {e : ℕ} (he : e ≠ 0) (u : List ℕ) :
    nzList (e :: u) = 1 + nzList u := by
  unfold nzList
  rw [List.filter_cons, if_pos (decide_eq_true he), List.length_cons]
  omega

private theorem D_injective {x y : ℕ}
    (h : (Nat.digits 10 x).reverse = (Nat.digits 10 y).reverse) : x = y := by
  have hdig : Nat.digits 10 x = Nat.digits 10 y := List.reverse_injective h
  rw [← Nat.ofDigits_digits 10 x, ← Nat.ofDigits_digits 10 y, hdig]

private theorem D_pos_cons {x : ℕ} (hx : 0 < x) :
    ∃ e u, (Nat.digits 10 x).reverse = e :: u ∧ e ≠ 0 := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hlast := Nat.getLast_digit_ne_zero 10 hx.ne'
  rw [List.getLast_eq_head_reverse hne] at hlast
  cases hD : (Nat.digits 10 x).reverse with
  | nil =>
    exfalso
    exact (List.reverse_ne_nil_iff.mpr hne) hD
  | cons e u =>
    refine ⟨e, u, rfl, ?_⟩
    have hhead : (Nat.digits 10 x).reverse.head (List.reverse_ne_nil_iff.mpr hne) = e := by
      simp [hD]
    rw [← hhead]
    exact hlast

private theorem digitStr_succ (f : ℕ → ℕ) (n : ℕ) :
    digitStr f (n + 1) = digitStr f n ++ (Nat.digits 10 (f n)).reverse := by
  unfold digitStr
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem card_guarded_prefix_lengths_eq (v : List ℕ) :
    ((Finset.range v.length).filter
      (fun k => ∃ p m, v = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t)).card =
      nzList v := by
  induction v with
  | nil => simp [nzList]
  | cons d w ih =>
    let P := fun (l : List ℕ) (k : ℕ) =>
      ∃ p m, l = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t
    let S := (Finset.range (d :: w).length).filter (P (d :: w))
    let Sw := (Finset.range w.length).filter (P w)
    have hPsucc : ∀ j, P (d :: w) (j + 1) ↔ P w j := by
      intro j
      constructor
      · rintro ⟨p, m, hpm, hplen, hmne, hm0⟩
        cases p with
        | nil => simp at hplen
        | cons d' p' =>
          have hcons := List.cons.inj hpm
          exact ⟨p', m, hcons.2, by simpa using hplen, hmne, hm0⟩
      · rintro ⟨p', m, hpm, hplen, hmne, hm0⟩
        exact ⟨d :: p', m, by simp [hpm], by simp [hplen], hmne, hm0⟩
    have hP0 : P (d :: w) 0 ↔ d ≠ 0 := by
      constructor
      · rintro ⟨p, m, hpm, hplen, _, hm0⟩
        have hp : p = [] := List.eq_nil_of_length_eq_zero hplen
        subst hp
        simp only [List.nil_append] at hpm
        intro hd0; subst hd0
        exact hm0 w hpm.symm
      · intro hd0
        exact ⟨[], d :: w, rfl, rfl, List.cons_ne_nil d w,
          fun t ht => hd0 (List.cons.inj ht).1⟩
    have hcard_img : (Sw.image Nat.succ).card = Sw.card :=
      Finset.card_image_of_injective Sw Nat.succ_injective
    have hnot0 : (0 : ℕ) ∉ Sw.image Nat.succ := by simp
    by_cases hd0 : d = 0
    · have hSeq : S = Sw.image Nat.succ := by
        ext k
        simp only [S, Sw, Finset.mem_filter, Finset.mem_range, Finset.mem_image, List.length_cons]
        cases k with
        | zero =>
          constructor
          · intro ⟨_, h0⟩; exact False.elim ((hP0.mp h0) hd0)
          · rintro ⟨_, _, h⟩; omega
        | succ j =>
          constructor
          · intro ⟨hjt, hPj⟩; exact ⟨j, ⟨by omega, (hPsucc j).mp hPj⟩, rfl⟩
          · rintro ⟨j', ⟨hj', hPj'⟩, heq⟩
            have : j' = j := Nat.succ.inj heq
            subst this
            exact ⟨by omega, (hPsucc j').mpr hPj'⟩
      have hnz : nzList (d :: w) = nzList w := by subst hd0; simp [nzList]
      change S.card = nzList (d :: w)
      rw [hSeq, hcard_img, hnz]
      exact ih
    · have hSeq : S = insert 0 (Sw.image Nat.succ) := by
        ext k
        simp only [S, Sw, Finset.mem_insert, Finset.mem_filter, Finset.mem_range,
          Finset.mem_image, List.length_cons]
        cases k with
        | zero =>
          constructor
          · intro _; exact Or.inl rfl
          · intro _; exact ⟨by omega, hP0.mpr hd0⟩
        | succ j =>
          constructor
          · intro ⟨hjt, hPj⟩; exact Or.inr ⟨j, ⟨by omega, (hPsucc j).mp hPj⟩, rfl⟩
          · rintro (h0 | ⟨j', ⟨hj', hPj'⟩, heq⟩)
            · omega
            · have : j' = j := Nat.succ.inj heq
              subst this
              exact ⟨by omega, (hPsucc j').mpr hPj'⟩
      have hnz : nzList (d :: w) = 1 + nzList w := nzList_cons_ne_zero hd0 w
      change S.card = nzList (d :: w)
      rw [hSeq, Finset.card_insert_of_notMem hnot0, hcard_img, hnz, ih]
      omega

private theorem card_strict_guarded_prefix_lengths_eq {e : ℕ} (he : e ≠ 0) (u : List ℕ) :
    ((Finset.Ico 1 (e :: u).length).filter
      (fun k => ∃ p m, e :: u = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t)).card =
      nzList (e :: u) - 1 := by
  let P := fun k => ∃ p m, e :: u = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t
  have hfull := card_guarded_prefix_lengths_eq (e :: u)
  have hP0 : P 0 := ⟨[], e :: u, rfl, rfl, List.cons_ne_nil e u, fun t ht => he (List.cons.inj ht).1⟩
  have hsplit : (Finset.range (e :: u).length).filter P =
      insert 0 ((Finset.Ico 1 (e :: u).length).filter P) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      List.length_cons]
    cases k with
    | zero =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨by omega, hP0⟩
    | succ j =>
      constructor
      · intro ⟨hj, hP⟩; exact Or.inr ⟨⟨by omega, hj⟩, hP⟩
      · rintro (h0 | ⟨⟨_, hj⟩, hP⟩)
        · omega
        · exact ⟨hj, hP⟩
  have hnot0 : (0 : ℕ) ∉ (Finset.Ico 1 (e :: u).length).filter P := by simp
  have hcard : ((Finset.range (e :: u).length).filter P).card =
      1 + ((Finset.Ico 1 (e :: u).length).filter P).card := by
    rw [hsplit, Finset.card_insert_of_notMem hnot0]; omega
  change ((Finset.range (e :: u).length).filter P).card = nzList (e :: u) at hfull
  change ((Finset.Ico 1 (e :: u).length).filter P).card = nzList (e :: u) - 1
  omega

private theorem valid_unexposed_queue_hits_card_le {a : ℕ → ℕ} (hv : Valid a)
    {e : ℕ} (he : e ≠ 0) (u : List ℕ) {S : Finset ℕ}
    (hS : ∀ n ∈ S,
      digitStr a (n + 1) ++ (e :: u) <+: digitStr (fun k => a k + a (k + 1)) n ∧
      ¬ (e :: u <+: (Nat.digits 10 (a (n + 1))).reverse)) :
    S.card ≤ nzList (e :: u) - 1 := by
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let sums := fun k : ℕ => a k + a (k + 1)
  let G := (Finset.Ico 1 (e :: u).length).filter
    (fun k => ∃ p m, e :: u = p ++ m ∧ p.length = k ∧ m ≠ [] ∧ ∀ t, m ≠ 0 :: t)
  let f : ℕ → ℕ := fun n => (D (a (n + 1))).length
  have hpref : ∀ n ∈ S, D (a (n + 1)) <+: e :: u := by
    intro n hn
    obtain ⟨⟨tail, htail⟩, hnot⟩ := hS n hn
    have hrem : digitStr sums n = digitStr a (n + 1) ++ ((e :: u) ++ tail) := by
      rw [← List.append_assoc]; exact htail.symm
    rcases hv.2.2 (n + 2) n with hle | hge
    · rw [digitStr_succ a (n + 1), hrem] at hle
      have hapre : D (a (n + 1)) <+: (e :: u) ++ tail := by
        obtain ⟨w, hw⟩ := hle
        rw [List.append_assoc] at hw
        exact ⟨w, List.append_cancel_left hw⟩
      have hvpre : e :: u <+: (e :: u) ++ tail := ⟨tail, rfl⟩
      rcases List.prefix_or_prefix_of_prefix hvpre hapre with h | h
      · exact False.elim (hnot h)
      · exact h
    · rw [digitStr_succ a (n + 1), hrem] at hge
      obtain ⟨w, hw⟩ := hge
      rw [List.append_assoc] at hw
      have hrem_pre : (e :: u) ++ tail <+: D (a (n + 1)) := ⟨w, List.append_cancel_left hw⟩
      exact False.elim (hnot (List.IsPrefix.trans ⟨tail, rfl⟩ hrem_pre))
  have hsub : S.image f ⊆ G := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨⟨tail, htail⟩, hnot⟩ := hS n hn
    obtain ⟨m, hm⟩ := hpref n hn
    have hm_ne : m ≠ [] := by
      intro hm0; subst hm0
      rw [List.append_nil] at hm
      exact hnot ⟨[], by rw [List.append_nil]; exact hm.symm⟩
    have hsums_eq : digitStr sums n = digitStr a (n + 2) ++ (m ++ tail) := by
      rw [digitStr_succ a (n + 1), List.append_assoc, ← List.append_assoc (D (a (n + 1))),
        hm, ← List.append_assoc]
      exact htail.symm
    have hm0 : ∀ t, m ≠ 0 :: t := by
      intro t hmt
      obtain ⟨c, w, hD2, hc0⟩ := D_pos_cons (hv.1 (n + 2))
      rcases hv.2.2 (n + 3) n with hle | hge
      · rw [digitStr_succ a (n + 2), hsums_eq] at hle
        obtain ⟨z, hz⟩ := hle
        rw [List.append_assoc] at hz
        have hcancel := List.append_cancel_left hz
        rw [hD2, hmt, List.cons_append, List.cons_append] at hcancel
        exact hc0 (List.cons.inj hcancel).1
      · rw [digitStr_succ a (n + 2), hsums_eq] at hge
        obtain ⟨z, hz⟩ := hge
        rw [List.append_assoc] at hz
        have hcancel := List.append_cancel_left hz
        rw [hD2, hmt, List.cons_append, List.cons_append] at hcancel
        exact hc0 (List.cons.inj hcancel).1.symm
    have hp_pos : 1 ≤ (D (a (n + 1))).length := by
      obtain ⟨e', u', hD', _⟩ := D_pos_cons (hv.1 (n + 1))
      change (Nat.digits 10 (a (n + 1))).reverse.length ≥ 1
      rw [hD', List.length_cons]; omega
    have hp_lt : (D (a (n + 1))).length < (e :: u).length := by
      have hm_pos : 0 < m.length := List.length_pos_of_ne_nil hm_ne
      have hlen := congrArg List.length hm
      rw [List.length_append] at hlen
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hp_pos, hp_lt⟩,
       ⟨D (a (n + 1)), m, hm.symm, rfl, hm_ne, hm0⟩⟩
  have hinj : Set.InjOn f ↑S := by
    intro n1 hn1 n2 hn2 hlen
    have hp1 := hpref n1 hn1
    have hp2 := hpref n2 hn2
    have hDeq : D (a (n1 + 1)) = D (a (n2 + 1)) := by
      rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h | h
      · exact h.eq_of_length hlen
      · exact (h.eq_of_length hlen.symm).symm
    have haeq : a (n1 + 1) = a (n2 + 1) := D_injective hDeq
    have hidx : n1 + 1 = n2 + 1 := hv.2.1 haeq
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (le_of_eq (card_strict_guarded_prefix_lengths_eq he u))

/-- Marker-class single queue-head shift: for each target `m > 0`, there exist a
marker word `w` and cutoff `I` such that every `w`-marked term `a i` (`i ≥ I`)
with second nonzero suffix `e :: u` has `e :: u` appear at the head of the active
queue at least once. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ m : ℕ, 0 < m →
      ∃ w : List ℕ, ∃ I : ℕ, (∀ d ∈ w, d < 10) ∧
        ∀ i ≥ I, ∀ p t d z e u, (Nat.digits 10 (a i)).reverse = p ++ w ++ t →
          (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
          (∀ c ∈ z, c = 0) → e ≠ 0 →
          ∃ n, digitStr a (n + 1) ++ (e :: u) <+: digitStr (fun k => a k + a (k + 1)) n

/-- Queue-head recurrence of unexposed prefixes: whenever a nonzero-headed word
`e :: u` appears at the head of the active queue at step `n` without being exposed
as a prefix of `a (n + 1)`, it reappears at the head of a strictly later active
queue `n' > n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ e : ℕ, ∀ u : List ℕ, e ≠ 0 →
      ∀ n, digitStr a (n + 1) ++ (e :: u) <+: digitStr (fun k => a k + a (k + 1)) n →
        ¬ (e :: u <+: (Nat.digits 10 (a (n + 1))).reverse) →
        ∃ n' > n, digitStr a (n' + 1) ++ (e :: u) <+: digitStr (fun k => a k + a (k + 1)) n'

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R2.H2 := by
  intro hshift hrec a ha hv m hm
  obtain ⟨w, I, hw, hmark⟩ := hshift a ha hv m hm
  refine ⟨w, I, hw, ?_⟩
  intro i hi p t d z e u hpw hdz hz he
  obtain ⟨n₀, hn0⟩ := hmark i hi p t d z e u hpw hdz hz he
  by_contra hno
  push Not at hno
  have hchain : ∀ k, ∃ n,
      digitStr a (n + 1) ++ (e :: u) <+: digitStr (fun s => a s + a (s + 1)) n ∧
      ∃ S : Finset ℕ, S.card = k + 1 ∧ (∀ j ∈ S, j ≤ n) ∧
        ∀ j ∈ S, digitStr a (j + 1) ++ (e :: u) <+: digitStr (fun s => a s + a (s + 1)) j := by
    intro k
    induction k with
    | zero =>
      refine ⟨n₀, hn0, {n₀}, by simp, fun j hj => by simp at hj; omega, ?_⟩
      intro j hj
      simp at hj; subst hj
      exact hn0
    | succ k ih =>
      obtain ⟨n, hn_hit, S, hScard, hSle, hSprop⟩ := ih
      obtain ⟨n', hn'gt, hn'_hit⟩ := hrec a ha hv e u he n hn_hit (hno (n + 1))
      have hn'_not : n' ∉ S := by
        intro hmem
        have := hSle n' hmem
        omega
      refine ⟨n', hn'_hit, insert n' S,
        by rw [Finset.card_insert_of_notMem hn'_not, hScard], ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact le_rfl
        · exact (hSle j hjS).trans (by omega)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact hn'_hit
        · exact hSprop j hjS
  obtain ⟨_, _, S, hScard, _, hSprop⟩ := hchain (nzList (e :: u))
  have hle := valid_unexposed_queue_hits_card_le hv he u
    (fun j hj => ⟨hSprop j hj, hno (j + 1)⟩)
  omega

end OMA.R_oeis_a301743_R1_H2_R1_H2_R2_H2_R1
