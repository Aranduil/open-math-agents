import OMAReductions.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1

-- Reduction oeis-a337648.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A337648 and https://oeis.org/A336957
-- Statement by Sudharsan Rajendiran. Cutoff steps by @walterreade.

/-!
# A recent pair 2q, 3q rules out every new cofactor greater than three

There are two questions here, one about frequency and one about return time.
In every window ending at n, H1 asks for a new prime q under simple conditions
on the two preceding terms. These force the pair 2q, 3q by minimality. H2 asks
that a prime so introduced take at least 8/5 of the first index to reach its
third occurrence, measured from the start of the sequence.

If p first appears at i, any earlier prime q is smaller. Take the witness
with 5*i < 8*k, where k is its first index. Then q has only occurred twice
and both occurrences are before the last two terms. If p appeared with a
shared prime b ≥ 5, the replacement b*q would be admissible, unused, and
strictly smaller. One q works simultaneously for every such b.

The lower index 111 follows from counting first appearances before the first
multiple of a prime above 600. The two infinite estimates remain conjectural.
-/

namespace OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a337648

/-!
The following extension machinery is adapted from @PhantasticUniverse's
proof in #212918. We retain the initial two terms in the first construction.
For the second we require only that r*p is unused and that p divides neither
of the last two entries. The factor p need not be globally new.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d031e83f3fd900061ddd34cdeb50833bcf9ab152/proofs/oeis-a337648.R1.H2.R1.H2.lean#L8-L353 (via LTS Wiki)
private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_getD_eq {k j : ℕ} (hj : j < k) :
    (terms k).getD j 0 = A336957 (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j < k
    · rw [terms, List.getD_append _ _ _ _ (by rw [terms_length]; exact hjk)]
      exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      rfl

private lemma coprime_prime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime p q :=
  (hp.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)

private lemma coprime_prime_mul_of_lt {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (h1 : c < a) (h2 : d < a) (h3 : c < b) (h4 : d < b) :
    Nat.Coprime (a * b) (c * d) :=
  ((coprime_prime_of_lt hc ha h1).symm.mul_right (coprime_prime_of_lt hd ha h2).symm).mul_left
    ((coprime_prime_of_lt hc hb h3).symm.mul_right (coprime_prime_of_lt hd hb h4).symm)

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma starts : Extendable [1, 2] := by
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let f : ℕ → ℕ := fun n =>
    if n = 1 then 1
    else if n = 2 then 2
    else p (n - 3) * p (n - 2)
  have hp_pos : ∀ k, 0 < p k := fun k => (nth_prime_prime k).pos
  have hp0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp_strict : StrictMono p := nth_prime_strictMono
  have hf_strict : StrictMonoOn f {n | 1 ≤ n} := by
    intro a ha b hb hab
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    dsimp only [f]
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hb2 : b = 2
      · subst hb2; decide
      · rw [if_pos rfl, if_neg (by omega), if_neg hb2]
        have h1 : 2 ≤ p (b - 3) := (nth_prime_prime _).two_le
        have h2 : 2 ≤ p (b - 2) := (nth_prime_prime _).two_le
        nlinarith
    · by_cases ha2 : a = 2
      · subst ha2
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
        have h1 : 2 ≤ p (b - 3) := (nth_prime_prime _).two_le
        have h2 : 2 ≤ p (b - 2) := (nth_prime_prime _).two_le
        nlinarith
      · rw [if_neg ha1, if_neg ha2, if_neg (by omega), if_neg (by omega)]
        exact Nat.mul_lt_mul_of_lt_of_lt (hp_strict (by omega)) (hp_strict (by omega))
  have init : ∀ j < [1, 2].length, f (j+1) = ([1, 2] : List ℕ).getD j 0 := by
    intro j hj
    change j < 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> rfl
  refine ⟨f, ⟨?_, hf_strict.injOn, ?_⟩, init⟩
  · intro n hn
    dsimp only [f]
    split_ifs
    · decide
    · decide
    · exact Nat.mul_pos (hp_pos _) (hp_pos _)
  · intro n hn
    have hfn : f n = p (n - 3) * p (n - 2) := by
      dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]
    by_cases hn3 : n = 3
    · subst hn3
      have hf3 : f 3 = 2 * p 1 := by dsimp only [f]; simp [hp0]
      have hf2 : f 2 = 2 := by dsimp only [f]; simp
      have hf1 : f 1 = 1 := by dsimp only [f]; simp
      rw [hf3, hf2, hf1]
      constructor
      · have : 2 ∣ Nat.gcd (2 * p 1) 2 := Nat.dvd_gcd (dvd_mul_right 2 _) (dvd_refl 2)
        have hpos : 0 < Nat.gcd (2 * p 1) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
        have := Nat.le_of_dvd hpos this; omega
      · exact Nat.gcd_one_right _
    · by_cases hn4 : n = 4
      · subst hn4
        have hf4 : f 4 = p 1 * p 2 := by dsimp only [f]; simp
        have hf3 : f 3 = p 0 * p 1 := by dsimp only [f]; simp
        have hf2 : f 2 = p 0 := by dsimp only [f]; simp [hp0]
        rw [hf4, hf3, hf2]
        constructor
        · have hd : p 1 ∣ Nat.gcd (p 1 * p 2) (p 0 * p 1) :=
            Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
          have hpos : 0 < Nat.gcd (p 1 * p 2) (p 0 * p 1) :=
            Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp_pos _) (hp_pos _))
          have hle := Nat.le_of_dvd hpos hd
          have h2 : 2 ≤ p 1 := (nth_prime_prime 1).two_le
          omega
        · exact ((coprime_prime_of_lt (nth_prime_prime 0) (nth_prime_prime 1)
            (hp_strict (by decide))).symm.mul_left
            (coprime_prime_of_lt (nth_prime_prime 0) (nth_prime_prime 2)
            (hp_strict (by decide))).symm)
      · have hfn1 : f (n - 1) = p (n - 4) * p (n - 3) := by
          dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]
          have : n - 1 - 3 = n - 4 := by omega
          have : n - 1 - 2 = n - 3 := by omega
          simp_all
        have hfn2 : f (n - 2) = p (n - 5) * p (n - 4) := by
          dsimp only [f]; rw [if_neg (by omega), if_neg (by omega)]
          have : n - 2 - 3 = n - 5 := by omega
          have : n - 2 - 2 = n - 4 := by omega
          simp_all
        rw [hfn, hfn1, hfn2]
        constructor
        · have hd : p (n - 3) ∣ Nat.gcd (p (n - 3) * p (n - 2)) (p (n - 4) * p (n - 3)) :=
            Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
          have hpos : 0 < Nat.gcd (p (n - 3) * p (n - 2)) (p (n - 4) * p (n - 3)) :=
            Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp_pos _) (hp_pos _))
          have hle := Nat.le_of_dvd hpos hd
          have h2 : 2 ≤ p (n - 3) := (nth_prime_prime (n - 3)).two_le
          omega
        · exact coprime_prime_mul_of_lt
            (nth_prime_prime _) (nth_prime_prime _) (nth_prime_prime _) (nth_prime_prime _)
            (hp_strict (by omega)) (hp_strict (by omega))
            (hp_strict (by omega)) (hp_strict (by omega))

private lemma extendable_terms (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero =>
    obtain ⟨f,hf,_⟩ := starts
    exact ⟨f,hf,by simp [terms]⟩
  | succ k ih =>
    rcases ih with ⟨f, hval, hpref⟩
    have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
      refine ⟨f (k + 1), f, hval, ?_⟩
      intro j hj
      rw [List.length_append, terms_length, List.length_singleton] at hj
      by_cases hjk : j < k
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hjk)]
        exact hpref j (by rw [terms_length]; exact hjk)
      · have hjeq : j = k := by omega
        subst hjeq
        rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
        simp [terms_length]
    exact Nat.sInf_mem hne

private lemma A336957_le_of_extendable {k m : ℕ} (h : Extendable (terms k ++ [m])) :
    A336957 (k + 1) ≤ m := by
  unfold A336957
  rw [Nat.add_sub_cancel, terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
  exact Nat.sInf_le h

private lemma not_dvd_of_lt_pos {q x : ℕ} (hx : 0 < x) (hlt : x < q) : ¬ q ∣ x :=
  fun hd => by have := Nat.le_of_dvd hx hd; omega

private lemma extendable_append_mul {i p r : ℕ} (hi : 3 ≤ i) (hp : p.Prime) (hr : r.Prime)
    (missing : ∀ j, 1 ≤ j → j < i → A336957 j ≠ r*p)
    (np1 : ¬ p ∣ A336957 (i-1)) (np2 : ¬ p ∣ A336957 (i-2))
    (hr1 : r ∣ A336957 (i - 1)) (hr2 : ¬ r ∣ A336957 (i - 2)) :
    Extendable (terms (i - 1) ++ [r * p]) := by
  obtain ⟨g, ⟨hg_pos, hg_inj, hg_gcd⟩, hg_pref⟩ := extendable_terms (i - 1)
  have hg_eq : ∀ j, 1 ≤ j → j < i → g j = A336957 j := by
    intro j hj1 hji
    have h1 := hg_pref (j - 1) (by rw [terms_length]; omega)
    rw [Nat.sub_add_cancel hj1, terms_getD_eq (by omega), Nat.sub_add_cancel hj1] at h1
    exact h1
  have hA_pos : ∀ j, 1 ≤ j → j < i → 0 < A336957 j := fun j hj1 hji => by
    rw [← hg_eq j hj1 hji]; exact hg_pos j hj1
  let M : ℕ := max (max r p) (∑ j ∈ Finset.range i, A336957 j)
  let q : ℕ → ℕ := fun t => Nat.nth Nat.Prime (M + 1 + t)
  have hq_prime : ∀ t, (q t).Prime := fun t => nth_prime_prime (M + 1 + t)
  have hq_strict : StrictMono q := fun a b hab => nth_prime_strictMono (by omega)
  have hq_gt_M : ∀ t, M < q t := fun t => by
    have := Nat.add_two_le_nth_prime (M + 1 + t); dsimp only [q]; omega
  have hq_gt_r : ∀ t, r < q t := fun t => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hq_gt_M t)
  have hq_gt_p : ∀ t, p < q t := fun t => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (hq_gt_M t)
  have hq_gt_A : ∀ t j, j < i → A336957 j < q t := fun t j hj =>
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj))
      (le_max_right _ _)) (hq_gt_M t)
  let f : ℕ → ℕ := fun n =>
    if n < i then A336957 n
    else if n = i then r * p
    else if n = i + 1 then p * q 0
    else q (n - i - 2) * q (n - i - 1)
  have hq_not_dvd_A : ∀ t j, 1 ≤ j → j < i → ¬ q t ∣ A336957 j :=
    fun t j hj1 hji => not_dvd_of_lt_pos (hA_pos j hj1 hji) (hq_gt_A t j hji)
  have hq_not_dvd_rp : ∀ t, ¬ q t ∣ r * p := fun t hd => by
    rcases (hq_prime t).dvd_mul.mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) hr).mp h; have := hq_gt_r t; omega
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) hp).mp h; have := hq_gt_p t; omega
  have hq_not_dvd_pq0 : ∀ t, 0 < t → ¬ q t ∣ p * q 0 := fun t ht hd => by
    rcases (hq_prime t).dvd_mul.mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) hp).mp h; have := hq_gt_p t; omega
    · have := (Nat.prime_dvd_prime_iff_eq (hq_prime t) (hq_prime 0)).mp h
      have := hq_strict ht; omega
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn
    dsimp only [f]
    split_ifs with h1 h2 h3
    · exact hA_pos n hn h1
    · exact Nat.mul_pos hr.pos hp.pos
    · exact Nat.mul_pos hp.pos (hq_prime 0).pos
    · exact Nat.mul_pos (hq_prime _).pos (hq_prime _).pos
  · intro a ha b hb hab
    change 1 ≤ a at ha; change 1 ≤ b at hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm hb ha (Ne.symm hne) (by omega)
    dsimp only [f] at hab
    by_cases hb1 : b < i
    · rw [if_pos (lt_trans hlt hb1), if_pos hb1] at hab
      rw [← hg_eq a ha (lt_trans hlt hb1), ← hg_eq b hb hb1] at hab
      exact hne (hg_inj ha hb hab)
    · by_cases hb2 : b = i
      · subst hb2
        rw [if_pos hlt, if_neg (lt_irrefl _), if_pos rfl] at hab
        exact missing a ha hlt hab
      · by_cases hb3 : b = i + 1
        · subst hb3
          have hfb : f (i + 1) = p * q 0 := by
            dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hd : q 0 ∣ f a := by
            have heq : f a = p * q 0 := by
              change f a = f (i + 1) at hab
              rw [hab, hfb]
            rw [heq]; exact dvd_mul_left _ _
          dsimp only [f] at hd
          by_cases ha1 : a < i
          · rw [if_pos ha1] at hd; exact hq_not_dvd_A 0 a ha ha1 hd
          · rw [if_neg ha1, if_pos (by omega)] at hd; exact hq_not_dvd_rp 0 hd
        · have hb_ge : i + 2 ≤ b := by omega
          have hfb : f b = q (b - i - 2) * q (b - i - 1) := by
            dsimp only [f]; rw [if_neg hb1, if_neg hb2, if_neg hb3]
          by_cases ha_ge : i + 2 ≤ a
          · have hfa : f a = q (a - i - 2) * q (a - i - 1) := by
              dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have heq : q (a - i - 2) * q (a - i - 1) = q (b - i - 2) * q (b - i - 1) := by
              change f a = f b at hab; rw [← hfa, ← hfb, hab]
            have hlt_prod : q (a - i - 2) * q (a - i - 1) < q (b - i - 2) * q (b - i - 1) :=
              Nat.mul_lt_mul_of_lt_of_lt (hq_strict (by omega)) (hq_strict (by omega))
            omega
          · have hd : q (b - i - 1) ∣ f a := by
              have heq : f a = q (b - i - 2) * q (b - i - 1) := by
                change f a = f b at hab; rw [hab, hfb]
              rw [heq]; exact dvd_mul_left _ _
            dsimp only [f] at hd
            by_cases ha1 : a < i
            · rw [if_pos ha1] at hd; exact hq_not_dvd_A _ a ha ha1 hd
            · by_cases ha2 : a = i
              · rw [if_neg ha1, if_pos ha2] at hd; exact hq_not_dvd_rp _ hd
              · rw [if_neg ha1, if_neg ha2, if_pos (by omega)] at hd
                exact hq_not_dvd_pq0 _ (by omega) hd
  · intro n hn
    by_cases hn1 : n < i
    · have hfn : f n = g n := by dsimp only [f]; rw [if_pos hn1, hg_eq n (by omega) hn1]
      have hfn1 : f (n - 1) = g (n - 1) := by dsimp only [f]; rw [if_pos (by omega), hg_eq (n - 1) (by omega) (by omega)]
      have hfn2 : f (n - 2) = g (n - 2) := by dsimp only [f]; rw [if_pos (by omega), hg_eq (n - 2) (by omega) (by omega)]
      rw [hfn, hfn1, hfn2]; exact hg_gcd n hn
    · by_cases hn2 : n = i
      · subst hn2
        have hfn : f n = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
        have hfn1 : f (n - 1) = A336957 (n - 1) := by dsimp only [f]; rw [if_pos (by omega)]
        have hfn2 : f (n - 2) = A336957 (n - 2) := by dsimp only [f]; rw [if_pos (by omega)]
        rw [hfn, hfn1, hfn2]
        constructor
        · have hd : r ∣ Nat.gcd (r * p) (A336957 (n - 1)) := Nat.dvd_gcd (dvd_mul_right r p) hr1
          have hpos : 0 < Nat.gcd (r * p) (A336957 (n - 1)) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr.pos hp.pos)
          have := Nat.le_of_dvd hpos hd; have := hr.two_le; omega
        · exact ((hr.coprime_iff_not_dvd).mpr hr2).mul_left
            ((hp.coprime_iff_not_dvd).mpr np2)
      · by_cases hn3 : n = i + 1
        · subst hn3
          have hfn : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hfn1 : f i = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
          have hfn2 : f (i - 1) = A336957 (i - 1) := by dsimp only [f]; rw [if_pos (by omega)]
          rw [show i + 1 - 1 = i by omega, show i + 1 - 2 = i - 1 by omega, hfn, hfn1, hfn2]
          constructor
          · have hd : p ∣ Nat.gcd (p * q 0) (r * p) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
            have hpos : 0 < Nat.gcd (p * q 0) (r * p) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos (hq_prime 0).pos)
            have := Nat.le_of_dvd hpos hd; have := hp.two_le; omega
          · exact ((hp.coprime_iff_not_dvd).mpr np1).mul_left
              (((hq_prime 0).coprime_iff_not_dvd).mpr (hq_not_dvd_A 0 (i - 1) (by omega) (by omega)))
        · by_cases hn4 : n = i + 2
          · subst hn4
            have hfn : f (i + 2) = q 0 * q 1 := by
              dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              simp
            have hfn1 : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
            have hfn2 : f i = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
            rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega, hfn, hfn1, hfn2]
            constructor
            · have hd : q 0 ∣ Nat.gcd (q 0 * q 1) (p * q 0) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
              have hpos : 0 < Nat.gcd (q 0 * q 1) (p * q 0) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hq_prime 0).pos (hq_prime 1).pos)
              have := Nat.le_of_dvd hpos hd; have := (hq_prime 0).two_le; omega
            · exact coprime_prime_mul_of_lt (hq_prime 0) (hq_prime 1) hr hp
                (hq_gt_r 0) (hq_gt_p 0) (hq_gt_r 1) (hq_gt_p 1)
          · by_cases hn5 : n = i + 3
            · subst hn5
              have hfn : f (i + 3) = q 1 * q 2 := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                simp
              have hfn1 : f (i + 2) = q 0 * q 1 := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                simp
              have hfn2 : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
              rw [show i + 3 - 1 = i + 2 by omega, show i + 3 - 2 = i + 1 by omega, hfn, hfn1, hfn2]
              constructor
              · have hd : q 1 ∣ Nat.gcd (q 1 * q 2) (q 0 * q 1) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
                have hpos : 0 < Nat.gcd (q 1 * q 2) (q 0 * q 1) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hq_prime 1).pos (hq_prime 2).pos)
                have := Nat.le_of_dvd hpos hd; have := (hq_prime 1).two_le; omega
              · exact coprime_prime_mul_of_lt (hq_prime 1) (hq_prime 2) hp (hq_prime 0)
                  (hq_gt_p 1) (hq_strict (by decide)) (hq_gt_p 2) (hq_strict (by decide))
            · have hfn : f n = q (n - i - 2) * q (n - i - 1) := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hfn1 : f (n - 1) = q (n - i - 3) * q (n - i - 2) := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                have : n - 1 - i - 2 = n - i - 3 := by omega
                have : n - 1 - i - 1 = n - i - 2 := by omega
                simp_all
              have hfn2 : f (n - 2) = q (n - i - 4) * q (n - i - 3) := by
                dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                have : n - 2 - i - 2 = n - i - 4 := by omega
                have : n - 2 - i - 1 = n - i - 3 := by omega
                simp_all
              rw [hfn, hfn1, hfn2]
              constructor
              · have hd : q (n - i - 2) ∣ Nat.gcd (q (n - i - 2) * q (n - i - 1)) (q (n - i - 3) * q (n - i - 2)) :=
                  Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
                have hpos : 0 < Nat.gcd (q (n - i - 2) * q (n - i - 1)) (q (n - i - 3) * q (n - i - 2)) :=
                  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hq_prime _).pos (hq_prime _).pos)
                have := Nat.le_of_dvd hpos hd; have := (hq_prime (n - i - 2)).two_le; omega
              · exact coprime_prime_mul_of_lt (hq_prime _) (hq_prime _) (hq_prime _) (hq_prime _)
                  (hq_strict (by omega)) (hq_strict (by omega))
                  (hq_strict (by omega)) (hq_strict (by omega))
  · intro j hj
    rw [List.length_append, terms_length, List.length_singleton] at hj
    by_cases hji : j < i - 1
    · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hji), terms_getD_eq hji]
      dsimp only [f]; rw [if_pos (by omega)]
    · have hjeq : j = i - 1 := by omega
      subst hjeq
      rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
      simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
      dsimp only [f]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), if_neg (lt_irrefl _), if_pos rfl]

/-! Consequences of extendability for any finite prefix. -/

private lemma prefix_spec {n : ℕ} :
    ∃ f : ℕ → ℕ, Valid f ∧ ∀ j, 1 ≤ j → j ≤ n → f j = A336957 j := by
  obtain ⟨f,hf,h⟩ := extendable_terms n
  refine ⟨f,hf,?_⟩
  intro j hj hjn
  have e := h (j-1) (by rw [terms_length]; omega)
  rwa [terms_getD_eq (by omega), Nat.sub_add_cancel hj] at e

private lemma initial : A336957 1 = 1 ∧ A336957 2 = 2 := by
  obtain ⟨f,hf,h⟩ := prefix_spec (n := 2)
  have pos : 1 ≤ A336957 1 := by rw [← h 1 (by decide) (by decide)]; exact hf.1 _ le_rfl
  have upper : A336957 1 ≤ 1 := by
    apply A336957_le_of_extendable (k := 0)
    obtain ⟨g,hg,hg'⟩ := starts
    refine ⟨g,hg,?_⟩
    intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact hg' 0 (by decide)
  have one : A336957 1 = 1 := le_antisymm upper pos
  refine ⟨one,?_⟩
  have two : A336957 2 ≤ 2 := by
    apply A336957_le_of_extendable (k := 1)
    obtain ⟨g,hg,hg'⟩ := starts
    refine ⟨g,hg,?_⟩
    intro j hj
    rw [List.length_append, terms_length, List.length_singleton] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [List.getD_append _ _ _ _ (by rw [terms_length]; omega), terms_getD_eq (by omega), one]
      exact hg' 0 (by decide)
    · exact hg' 1 (by decide)
  have pos2 : 1 ≤ A336957 2 := by rw [← h _ (by decide) le_rfl]; exact hf.1 _ (by decide)
  have ne : A336957 2 ≠ A336957 1 := by
    rw [← h _ (by decide) le_rfl,← h _ (by decide) (by decide)]
    exact fun e => (by decide : 2 ≠ 1) (hf.2.1 (by decide : 1 ≤ 2) (le_rfl : 1 ≤ 1) e)
  omega

private lemma local_rule {i : ℕ} (hi : 3 ≤ i) :
    0 < A336957 i ∧ 1 < Nat.gcd (A336957 i) (A336957 (i-1)) ∧
      Nat.Coprime (A336957 i) (A336957 (i-2)) := by
  obtain ⟨f,hf,h⟩ := prefix_spec (n := i)
  rw [← h i (by omega) le_rfl,← h _ (by omega) (by omega),← h _ (by omega) (by omega)]
  exact ⟨hf.1 _ (by omega), hf.2.2 i (by omega)⟩

private lemma le_product {i r q : ℕ} (hi : 3 ≤ i) (hr : r.Prime) (hq : q.Prime)
    (available : r ∣ A336957 (i-1)) (lag : ¬ r ∣ A336957 (i-2))
    (fresh : ¬ q ∣ A336957 (i-1)) (avoid : ¬ q ∣ A336957 (i-2))
    (missing : ∀ j, 1 ≤ j → j < i → A336957 j ≠ r*q) :
    A336957 i ≤ r*q := by
  have h := A336957_le_of_extendable
    (extendable_append_mul hi hq hr missing fresh avoid available lag)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h

/-- A new prime p occurs with an old prime r shared with the predecessor.
The product r*p is a lower bound independently of the greedy rule. -/
private lemma shared {p i : ℕ} (hp : p.Prime) (hi : 3 ≤ i)
    (hd : p ∣ A336957 i) (first : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) :
    ∃ r : ℕ, r.Prime ∧ r ∣ A336957 (i-1) ∧ ¬ r ∣ A336957 (i-2) ∧ r*p ≤ A336957 i := by
  obtain ⟨pos,g,cop⟩ := local_rule hi
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
  have d1 := d.trans (Nat.gcd_dvd_right _ _)
  have d0 := d.trans (Nat.gcd_dvd_left _ _)
  have ne : r ≠ p := fun e => first (i-1) (by omega) (by omega) (e ▸ d1)
  exact ⟨r,hr,d1,hr.coprime_iff_not_dvd.mp (cop.coprime_dvd_left d0),
    Nat.le_of_dvd pos (((Nat.coprime_primes hr hp).mpr ne).mul_dvd_of_dvd_of_dvd d0 hd)⟩

/-- All smaller primes have made an earlier appearance. -/
theorem smaller_before {p q i : ℕ} (hp : p.Prime) (hi : 3 ≤ i)
    (hd : p ∣ A336957 i) (first : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j)
    (hq : q.Prime) (lt : q < p) : ∃ j, 1 ≤ j ∧ j < i ∧ q ∣ A336957 j := by
  obtain ⟨r,hr,d1,d2,bound⟩ := shared hp hi hd first
  by_contra! absent
  have upper := le_product hi hr hq d1 d2
    (absent _ (by omega) (by omega)) (absent _ (by omega) (by omega))
    (fun j hj hji e => absent j hj hji (by rw [e]; exact dvd_mul_left _ _))
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt hr.pos)) (bound.trans upper)

private lemma debut_mono {q i j : ℕ} (hq : q.Prime) (hj : 1 ≤ j)
    (dj : q ∣ A336957 j) (earlier : ∀ n, 1 ≤ n → n < j → ¬ q ∣ A336957 n)
    (hji : j < i) {p : ℕ} (hp : p.Prime)
    (unseen : ∀ n, 1 ≤ n → n < i → ¬ p ∣ A336957 n) : q < p := by
  have h2 : j ≠ 1 := by rintro rfl; rw [initial.1] at dj; exact hq.not_dvd_one dj
  rcases lt_trichotomy q p with ok|e|gt
  · exact ok
  · exact (unseen j hj hji (e ▸ dj)).elim
  · by_cases h : j = 2
    · subst j
      rw [initial.2] at dj
      have := Nat.le_of_dvd (by decide : 0 < 2) dj
      have := hp.two_le
      omega
    obtain ⟨k,hk,hk',d⟩ := smaller_before hq (by omega) dj earlier hp gt
    exact (unseen k hk (by omega) d).elim

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma count600 : 109 ≤ ((Finset.range 601).filter Nat.Prime).card := by
  let L : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
    347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
    443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
    563, 569, 571, 577, 587, 593, 599]
  have nodup : L.Nodup := by unfold L; decide +kernel
  have checked : ∀ p ∈ L, p < 601 ∧
      (if p ≤ 25 then p.Prime else Nat.gcd p (Nat.factorial 25) = 1) := by
    unfold L
    decide +kernel
  have valid : ∀ p ∈ L, p < 601 ∧ p.Prime := by
    intro p hp
    obtain ⟨lt,h⟩ := checked p hp
    refine ⟨lt,?_⟩
    split at h
    · exact h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro d hd hs dv
    have le : d ≤ 25 := by
      by_contra! gt
      have a := Nat.le_sqrt.mp hs
      have b := Nat.mul_self_lt_mul_self gt
      omega
    have hh := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega : 0 < d) le)
    rw [h] at hh
    exact (by omega : d ≠ 1) (Nat.eq_one_of_dvd_one hh)
  have sub : L.toFinset ⊆ (Finset.range 601).filter Nat.Prime := by
    intro p hp
    obtain ⟨lt,h⟩ := valid p (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,h⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nodup] at this
  exact this

/-- Each of the 109 primes below 601 has a different first index in [2,i). -/
theorem index_lower {p i : ℕ} (big : 600 < p) (hp : p.Prime) (hi : 3 ≤ i)
    (hd : p ∣ A336957 i) (first : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) :
    111 ≤ i := by
  classical
  let S := (Finset.range 601).filter Nat.Prime
  have firsts : ∀ q ∈ S, ∃ j : ℕ, 2 ≤ j ∧ j < i ∧ q ∣ A336957 j ∧
      (∀ n, 1 ≤ n → n < j → ¬ q ∣ A336957 n) := by
    intro q hq
    obtain ⟨hr,hprime⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp hr
    have ex := smaller_before hp hi hd first hprime (by omega)
    let j := Nat.find ex
    obtain ⟨hj,hji,dj⟩ : 1 ≤ j ∧ j < i ∧ q ∣ A336957 j := Nat.find_spec ex
    have ne : j ≠ 1 := by
      intro e
      rw [e,initial.1] at dj
      exact hprime.not_dvd_one dj
    exact ⟨j,by omega,hji,dj,fun n hn hnj d => Nat.find_min ex hnj ⟨hn,by omega,d⟩⟩
  choose! f hf using firsts
  have bound : S.card ≤ (Finset.Ico 2 i).card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun q hq => Finset.mem_Ico.mpr ⟨(hf q hq).1,(hf q hq).2.1⟩
    intro a ha b hb eq
    obtain ⟨a2,_,da,ea⟩ := hf a ha
    obtain ⟨b2,_,db,eb⟩ := hf b hb
    have pa := (Finset.mem_filter.mp ha).2
    have pb := (Finset.mem_filter.mp hb).2
    by_cases small : f a = 2
    · rw [small,initial.2] at da
      rw [←eq,small,initial.2] at db
      have e1 := (Nat.prime_dvd_prime_iff_eq pa Nat.prime_two).mp da
      have e2 := (Nat.prime_dvd_prime_iff_eq pb Nat.prime_two).mp db
      exact e1.trans e2.symm
    rcases lt_trichotomy a b with h|h|h
    · obtain ⟨j,hj,hj',d⟩ := smaller_before pb (by omega) db eb pa h
      exact (ea j hj (by omega) d).elim
    · exact h
    · obtain ⟨j,hj,hj',d⟩ := smaller_before pa (by omega) da ea pb h
      exact (eb j hj (by omega) d).elim
  rw [Nat.card_Ico] at bound
  have : 109 ≤ i - 2 := count600.trans bound
  omega

/-- Any newly introduced prime in the configuration from H1 gives two
consecutive known entries. No later sequence information is assumed. -/
theorem pair {q k : ℕ} (hq : q.Prime) (big : 3 < q) (hk : 3 ≤ k)
    (d : q ∣ A336957 k) (first : ∀ j, 1 ≤ j → j < k → ¬ q ∣ A336957 j)
    (even : 2 ∣ A336957 (k-1)) (no3 : ¬ 3 ∣ A336957 (k-1))
    (odd : ¬ 2 ∣ A336957 (k-2)) :
    A336957 k = 2*q ∧ A336957 (k+1) = 3*q := by
  have x2 : A336957 k = 2*q := by
    obtain ⟨r,hr,_,_,bound⟩ := shared hq hk d first
    exact le_antisymm (le_product hk Nat.prime_two hq even odd
      (first _ (by omega) (by omega)) (first _ (by omega) (by omega))
      (fun j hj hji e => first j hj hji (by rw [e]; exact dvd_mul_left _ _)))
      ((Nat.mul_le_mul_right q hr.two_le).trans bound)
  have np : ¬ 3 ∣ A336957 k := by
    rw [x2]
    intro h
    have dd := (Nat.prime_three.dvd_mul.mp h).resolve_left (by decide)
    exact (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp dd)
  have x3 : A336957 (k+1) ≤ 3*q := by
    rw [Nat.mul_comm 3 q]
    apply le_product (by omega) hq Nat.prime_three
      (by rwa [Nat.add_sub_cancel]) (by
        rw [show k+1-2 = k-1 by omega]
        exact first _ (by omega) (by omega))
      (by rwa [Nat.add_sub_cancel]) (by rwa [show k+1-2 = k-1 by omega])
    · intro j hj hji e
      by_cases he : j = k
      · subst j
        rw [Nat.mul_comm] at e
        omega
      exact first _ hj (by omega) (by rw [e]; exact dvd_mul_right _ _)
  have eq1 := local_rule (show 3 ≤ k+1 by omega)
  rw [Nat.add_sub_cancel, show k+1-2 = k-1 by omega] at eq1
  obtain ⟨pos,g,cop⟩ := eq1
  have not_even : ¬ 2 ∣ A336957 (k+1) :=
    Nat.prime_two.coprime_iff_not_dvd.mp ((cop.coprime_dvd_right even).symm)
  have next : q ∣ A336957 (k+1) := by
    obtain ⟨s,hs,ds⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
    have d1 := ds.trans (Nat.gcd_dvd_left _ _)
    have d2 := ds.trans (Nat.gcd_dvd_right _ _)
    rw [x2] at d2
    rcases hs.dvd_mul.mp d2 with u|u
    · rw [(Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp u] at d1
      exact (not_even d1).elim
    rwa [← (Nat.prime_dvd_prime_iff_eq hs hq).mp u]
  have ne : A336957 (k+1) ≠ q := by
    intro e
    obtain ⟨_,g',c'⟩ := local_rule (show 3 ≤ k+2 by omega)
    rw [show k+2-1 = k+1 by omega, e] at g'
    rw [Nat.add_sub_cancel] at c'
    exact (ne_of_gt g') (c'.coprime_dvd_right d).gcd_eq_one
  obtain ⟨m,em⟩ := next
  have one : m ≠ 1 := by intro h; rw [h,Nat.mul_one] at em; contradiction
  have two : m ≠ 2 := by intro h; apply not_even; rw [em,h]; exact dvd_mul_left _ _
  have mp : 0 < m := by rw [em] at pos; exact Nat.pos_of_mul_pos_left pos
  refine ⟨x2,le_antisymm x3 ?_⟩
  rw [em, Nat.mul_comm q m]
  exact Nat.mul_le_mul_right q (by omega)

/-- A single prime already used only in the two stated products
excludes every possible shared prime greater than three at a new debut. -/
theorem two_hits {p q k i : ℕ} (hp : p.Prime) (hi : 3 ≤ i) (d : p ∣ A336957 i)
    (unseen : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j)
    (hq : q.Prime) (hk : 3 ≤ k) (gap : k+3 < i)
    (first : ∀ j, 1 ≤ j → j < k → ¬ q ∣ A336957 j)
    (e2 : A336957 k = 2*q) (e3 : A336957 (k+1) = 3*q)
    (waits : ∀ j, k+1 < j → j < i → ¬ q ∣ A336957 j) :
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i-1) ∧ ¬ r ∣ A336957 (i-2) := by
  have dq : q ∣ A336957 k := by rw [e2]; exact dvd_mul_left _ _
  have lt := debut_mono hq (by omega) dq first (by omega) hp unseen
  obtain ⟨r,hr,available,lag,bound⟩ := shared hp hi d unseen
  refine ⟨r,hr,?_,available,lag⟩
  by_contra! large
  have missing : ∀ j, 1 ≤ j → j < i → A336957 j ≠ r*q := by
    intro j hj hji e
    have dv : q ∣ A336957 j := by rw [e]; exact dvd_mul_left _ _
    by_cases before : j < k
    · exact first j hj before dv
    by_cases after : k+1 < j
    · exact waits _ after hji dv
    rcases (show j = k ∨ j = k+1 by omega) with rfl|rfl
    · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < r) hq.pos)) (e2.symm.trans e)
    · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_right large hq.pos)) (e3.symm.trans e)
  have upper := le_product hi hr hq available lag
    (waits _ (by omega) (by omega)) (waits _ (by omega) (by omega)) missing
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt hr.pos)) (bound.trans upper)

/-- A recent first appearance with even predecessor prime to three, and odd lag. -/
def H1 : Prop :=
  ∀ n : ℕ, 111 ≤ n → ∃ q k : ℕ, q.Prime ∧ 3 < q ∧ 3 ≤ k ∧
    5*n < 8*k ∧ k+3 < n ∧ q ∣ A336957 k ∧
    (∀ j, 1 ≤ j → j < k → ¬ q ∣ A336957 j) ∧
    2 ∣ A336957 (k-1) ∧ ¬ 3 ∣ A336957 (k-1) ∧ ¬ 2 ∣ A336957 (k-2)

/-- A prime first seen in a consecutive 2q, 3q pair has no third hit before 8k/5. -/
def H2 : Prop :=
  ∀ q k : ℕ, q.Prime → 3 < q → 3 ≤ k →
    (∀ j, 1 ≤ j → j < k → ¬ q ∣ A336957 j) →
    A336957 k = 2*q → A336957 (k+1) = 3*q →
    ∀ j, k+1 < j → 5*j < 8*k → ¬ q ∣ A336957 j

theorem main : H1 → H2 → OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro frequent delayed p i large hp _ hi d unseen
  obtain ⟨q,k,hq,big,hk,near,gap,dq,first,even,no3,odd⟩ :=
    frequent i (index_lower large hp hi d unseen)
  obtain ⟨e2,e3⟩ := pair hq big hk dq first even no3 odd
  exact two_hits hp hi d unseen hq hk gap first e2 e3
    (fun j lower upper => delayed q k hq big hk first e2 e3 j lower (by omega))

end OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1_H2_R1
