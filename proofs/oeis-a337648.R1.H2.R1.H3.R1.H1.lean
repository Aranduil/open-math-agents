import OMAReductions.R_oeis_a337648_R1_H2_R1_H3_R1
import Mathlib

/-!
# First multiples in the Enots Wolley sequence through the prime 293

Credit: @Tina-Sprant for the checked prefix, minimality argument and
first-multiple certificates. The reduction is by @walterreade
(https://lefttosolve.com/r/141934), after @SaveEnergy in PR 177121.
The basic list lemmas and the infinite extension by successive products
of large primes are adapted from @PhantasticUniverse, PR 212918,
https://github.com/lefttosolve2/open-math-agents/blob/708fb6aecc8832f611d4f0438ead4c4346a15f6d/proofs/oeis-a337648.R1.H2.R1.H2.lean
(blob 92e04a0ab645986257a776630ea8961fec90e28c).
The definitions follow OEIS A337648 and A336957, formalized by
Sudharsan Rajendiran.

The 599th term is the first multiple of 293, and by then every required
prime has occurred. A single infinite continuation certifies that all
599 proposed terms are attainable. We rule out each smaller positive
value by a repetition, a forbidden gcd, or the absence of any possible
successor. In the last test, a proposed value dividing a power of the
previous term cannot share a factor with a successor coprime to that
previous term. The exponent 12 suffices for this finite check.
-/

namespace EnotsPrefix

open OMA.S_oeis_a337648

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

private lemma A336957_le_of_extendable {k m : ℕ} (h : Extendable (terms k ++ [m])) :
    A336957 (k + 1) ≤ m := by
  unfold A336957
  rw [Nat.add_sub_cancel, terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
  exact Nat.sInf_le h

private lemma not_dvd_of_lt_pos {q x : ℕ} (hx : 0 < x) (hlt : x < q) : ¬ q ∣ x :=
  fun hd => by have := Nat.le_of_dvd hx hd; omega


-- At i the prefix ends in r*p. Append p*q₀, q₀*q₁, q₁*q₂, ...
-- where q runs through primes larger than all prefix entries.
set_option maxHeartbeats 4200000 in
private lemma continuePrefix (u : ℕ → ℕ) {i p r : ℕ} (hi : 3 ≤ i)
    (hp : p.Prime) (hr : r.Prime) (endAt : u i = r * p)
    (hA_pos : ∀ j, 1 ≤ j → j < i → 0 < u j)
    (noRepeat : ∀ a b, 1 ≤ a → a < b → b < i → u a ≠ u b)
    (localRule : ∀ n, 2 < n → n < i →
      1 < Nat.gcd (u n) (u (n-1)) ∧ Nat.gcd (u n) (u (n-2)) = 1)
    (hfirst : ∀ j, 1 ≤ j → j < i → ¬ p ∣ u j)
    (hr1 : r ∣ u (i - 1)) (hr2 : ¬ r ∣ u (i - 2)) :
    ∃ f, Valid f ∧ ∀ j, 1 ≤ j → j ≤ i → f j = u j := by
  let M : ℕ := max (max r p) (∑ j ∈ Finset.range i, u j)
  let q : ℕ → ℕ := fun t => Nat.nth Nat.Prime (M + 1 + t)
  have hq_prime : ∀ t, (q t).Prime := fun t => nth_prime_prime (M + 1 + t)
  have hq_strict : StrictMono q := fun a b hab => nth_prime_strictMono (by omega)
  have hq_gt_M : ∀ t, M < q t := fun t => by
    have := Nat.add_two_le_nth_prime (M + 1 + t); dsimp only [q]; omega
  have hq_gt_r : ∀ t, r < q t := fun t => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hq_gt_M t)
  have hq_gt_p : ∀ t, p < q t := fun t => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (hq_gt_M t)
  have hq_gt_A : ∀ t j, j < i → u j < q t := fun t j hj =>
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj))
      (le_max_right _ _)) (hq_gt_M t)
  let f : ℕ → ℕ := fun n =>
    if n < i then u n
    else if n = i then r * p
    else if n = i + 1 then p * q 0
    else q (n - i - 2) * q (n - i - 1)
  have hq_not_dvd_A : ∀ t j, 1 ≤ j → j < i → ¬ q t ∣ u j :=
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
      exact noRepeat a b ha hlt hb1 hab
    · by_cases hb2 : b = i
      · subst hb2
        rw [if_pos hlt, if_neg (lt_irrefl _), if_pos rfl] at hab
        exact hfirst a ha hlt (hab ▸ dvd_mul_left p r)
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
    · have hfn : f n = u n := by dsimp only [f]; rw [if_pos hn1]
      have hfn1 : f (n - 1) = u (n - 1) := by dsimp only [f]; rw [if_pos (by omega)]
      have hfn2 : f (n - 2) = u (n - 2) := by dsimp only [f]; rw [if_pos (by omega)]
      rw [hfn, hfn1, hfn2]
      exact localRule n hn hn1
    · by_cases hn2 : n = i
      · subst hn2
        have hfn : f n = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
        have hfn1 : f (n - 1) = u (n - 1) := by dsimp only [f]; rw [if_pos (by omega)]
        have hfn2 : f (n - 2) = u (n - 2) := by dsimp only [f]; rw [if_pos (by omega)]
        rw [hfn, hfn1, hfn2]
        constructor
        · have hd : r ∣ Nat.gcd (r * p) (u (n - 1)) := Nat.dvd_gcd (dvd_mul_right r p) hr1
          have hpos : 0 < Nat.gcd (r * p) (u (n - 1)) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr.pos hp.pos)
          have := Nat.le_of_dvd hpos hd; have := hr.two_le; omega
        · exact ((hr.coprime_iff_not_dvd).mpr hr2).mul_left
            ((hp.coprime_iff_not_dvd).mpr (hfirst (n - 2) (by omega) (by omega)))
      · by_cases hn3 : n = i + 1
        · subst hn3
          have hfn : f (i + 1) = p * q 0 := by dsimp only [f]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hfn1 : f i = r * p := by dsimp only [f]; rw [if_neg (by omega), if_pos rfl]
          have hfn2 : f (i - 1) = u (i - 1) := by dsimp only [f]; rw [if_pos (by omega)]
          rw [show i + 1 - 1 = i by omega, show i + 1 - 2 = i - 1 by omega, hfn, hfn1, hfn2]
          constructor
          · have hd : p ∣ Nat.gcd (p * q 0) (r * p) := Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
            have hpos : 0 < Nat.gcd (p * q 0) (r * p) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos (hq_prime 0).pos)
            have := Nat.le_of_dvd hpos hd; have := hp.two_le; omega
          · exact ((hp.coprime_iff_not_dvd).mpr (hfirst (i - 1) (by omega) (by omega))).mul_left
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
  · intro j _ hji
    dsimp only [f]
    by_cases lt : j < i
    · exact if_pos lt
    · have eq : j = i := by omega
      subst j
      rw [if_neg (lt_irrefl _), if_pos rfl, endAt]

-- The four tables have fixed-width, little-endian entries.
-- x is the proposed sequence. indexOf is its inverse on the stored
-- terms, firstHit gives an index for each relevant prime, and partner
-- gives the prime shared with the preceding term.
private def x (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 0x24a26037d31f24224e43d3452402843dd33123a23e2b94b723829c34358723623433957d23222e5bb32f2302c832133f22a27431131b22827e38330721c2564033652102223b532322624430f32d21e2202fd32721a23c2f73ed2183ec2f13092142982eb31520e3c42d349b20c3bc2cd3032022782c74771fc21242930d1fa20a2c14e71f61f853d2e91f42043d52fb1ea2083672e11e422c2b74b51e21e62df6891de1e02e52ff1d81fe3852b11d42242ad2d51d01d22bb2af1ca1d62a32a91c61ee2973f91c41cc45b29d1b01dc39528f1b81ec3af3531bc1c22cb9951be1a42b54991ac2462a75c51a61ba27d32519e1c82bf2751981ce37927b18621626f2991a224829139f19c1c028b38d1941a039b27f18c1ae41f27919219a25d27318019629b2c917417a31723519018e25526118818a24f24318217e23d23117620622b24916c1e822526d17017826331916e1f22454f316a1682374e51661a82472891621da22921b16017c38921f15c15437f2191561b422136115a15028522f15215e4bb20714a1b224d2011441721e11fb13e1841e526714814e1f51e91461f01d120d14225c1c51d713a2541bf1ef1341641bd1b313213c18b1db1301b616d2f312e1aa1f141312a12c1e31ff1241401c71ad12012819720511a1262532db10213814516311c1161a119b1121361951cb11015818325b10c11817718910611e16b17d0fe12214f1d50fc10e1a920f0f80f61b91ab0f41081551930ea0f023f1870ee0e421319d0e01042151710de0f229f1310d21141b52270e80d818f2ed0d60e21531dd0d40da14715f0d00fa2171410cc0e61812d10ce0b41652c30ca0dc2031350c00c81f912f0ba0ec12713b0c40c21231a70bc10a11d1590b814c0f910b0b20be1431ed0ae0a81731090aa0a21291d90ac0900ff19f0a60c613f17909c0961131c30a408a1110f50a009e0ed14d0940b00e70db09208e0d50e108c0b612b0cf08409a11f0cd0780880dd0f707207e1030b90820860c911707c07a0b70b107606a09f0c30680740cb14905e06c0a50fd05c0600ab0d105805a0bd12d0560660bb08f04e0700af08704809808509304206e0eb08d0360640d70810300620d909b03c0540a107305005207b09904404a06f10503a04606907503403e05d06302c03209105702404c05f04b01803807705501e02a05b04102802e04503902602203303f01c01a02702d01401604d01501200a03702100c00e02300f006002001000
    (Nat.mul 12 i)) 4096

private def indexOf (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 0x7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f000000000000000000000008f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000910000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d0000000000000000000000000000800005c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005540000000920007c00000000000000000000000000000000000000000000000000000000000000084000700000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000000000000000000000000000000000000000000000000000000007440000000000000000000000000000000000000000000000000000000000000000000000009440000000000000000000000000000000000000000000000081400000000000000000000006740000000000000000000000000004a000000000000000000000000000000000000008b400000000000000000000007500000000000000000000000000008721a00000000000000000000000000000000000934000000000000000007e40000000000000000000000000000000000000002120000000000000000020e0000000000000008a400000000000072400000000000000000000000000000000000006a000000006840000000000007340000000000000000069000000005940000000794008c400000005840095400000006c40000000000000000000000000000000000000000007d4008b0000000057000000000000000000000000000000000720000000000000000000000000000000009400091400000008e000000000000090400000000000000000930008f000890000000000000880006e0008a0008e40095000000008d0005e0006440085000000008d400894008100000000860008c0000000083000000007a000884007e0000000087400000004b000864000000036000854007f000000007a400000007d0007b400000004600000000000007800084400320000000083400714006523a824000000031000804006d4000000077400924007c400704000000079000770007840000000760006f4000000076400000003840074246654006b2167540000000000006a4007300000000694005b000000005664e0000000000682326e4006c0006720a000006d23666000000006b4005f000000000000052000000005e40063256000006653e42000000000022e6353a4640000000626525440000257601aa5b5be5d626622530024f3b64a6161e0024b002475c643642420023f6123b5623e001f2606375a633372275f5e20022a57622592230022f5a21f5821b335ae396173a6060022b3e2135020f00202001f655182471fa3060b54000491e600207532032f5fe001ff515fb001764a5424e1d62a1ca001f75117e001ee525f3495ef535ea001eb351ce4c16a281e74f1da3f1e3001de505df001b2001d2431db001b6485d74f5d3251c6001a64e5c34d5c7001ba3d5cb0012e3755e4d152001cf0019e481bf3d12a3e56e2d1bb001c2001ab445a2271b73a1a74419a001b347596435a33c19b0018f3658e0019f4c58a4118b3b1af0014a42587325970018640166001922617a41583001932954e3917b001774b57f40573001720016f315364516b0016734156001630015b2c10a0015f3c562355570015a3f546230ae0015319147345434554f2a53f331222654b001322e13b001160010e30137001333812f2f12b16126205272851e2e51a001232d4fe0011f1f5022c5130011b001061c112000de2550f2450b000fa001072b0b2290f2001030d0e61d51700000274ff180fb000ce2b4f71e0f6240f3000e2000ee000eb234ba124ef000db224ca000ea000d6210e7000e31e4c2220d2104da114d7214d3000df170cf200c71f0cb194c31c4be0009a000b71a0b6000bf000aa164b3154bb1d0af1b482000c6000ab1b08a144a70009f174a3000a60009b18493000a20f48f1a48e000971007e0e04e000960008b130870a49e1508612083000920007a140721347f0007311000000760006f0e46e0007b0846b0c0660f077000520d44a000620006a0c46700056000460b0420005e094630b45f0745a0005b0a0570803e0003a0003b0005303426090360004f00032064370004b070000502e0003f0003306022024470002f0542a000430001a0402b0001e0001b044170002701416020000001f0001300012000230000e0300f0000b0000001006000070000a0000000003000000000200400
    (Nat.mul 10 i)) 1024

private def firstHit (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 0x95c000000000000000000000090c008fc00000008dc00000000000088c0087c00000000000084c00000000000082c0000000000007fc00000000000000000000007bc007ac000000000000774000000076c0075c000000070c00000000000000000000000000067000000000000000000000000000063400624000000061c00614000000000000000000000059000580000000000000550000000000000514000000050c0000000000004ec0000000000004ac0049c00000000000000000000004440043c00000000000040c00000003fc000000000000000000000000000000003540000000344003300000000300002f000000002d4000000000000000002ac00000000000026c000000023400000000000021c0021400000001c40000000000001b4001ac0000000000001a40000000000001200000000110000e400000000d40000000000000b4000a0000000000000064000000005c000540000000044000200000000000000100000c0200000
    (Nat.mul 10 i)) 1024

private def partner (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 0x800008808008800800800800008800c0880800000c00000cc08c0000cc00c00c0800800880000c800808000000c0cc0cc0c00080080c008c0c00c800c00c0cc0c00cc00c08c0cc00c80
    (Nat.mul 2 i)) 4

private abbrev LocalCheck (j : ℕ) : Prop :=
  0 < x j ∧ indexOf (x j) = j ∧ (j < 599 → ¬ 293 ∣ x j) ∧
    (2 < j → 1 < Nat.gcd (x j) (x (j-1)) ∧ Nat.gcd (x j) (x (j-2)) = 1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private lemma localCheck (j : ℕ) (hj : 1 ≤ j) (hb : j ≤ 599) : LocalCheck j := by
  have cert : ∀ k : Fin 599, LocalCheck (k.val + 1) := by decide +kernel
  have h : LocalCheck ((j-1)+1) := cert ⟨j-1, by omega⟩
  rw [Nat.sub_add_cancel hj] at h
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private lemma continuation : ∃ f, Valid f ∧ ∀ j, 1 ≤ j → j ≤ 599 → f j = x j := by
  apply continuePrefix x (i := 599) (p := 293) (r := 2)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fun j hj hb => (localCheck j hj hb.le).1
  · intro a b ha hab hb eq
    have ia := (localCheck a ha (by omega)).2.1
    have ib := (localCheck b (by omega) hb.le).2.1
    rw [eq, ib] at ia
    omega
  · exact fun j hj hb => (localCheck j (by omega) hb.le).2.2.2 hj
  · exact fun j hj hb => (localCheck j hj hb.le).2.2.1 hb
  · decide +kernel
  · decide +kernel

-- Every positive m strictly below x i is impossible at i.
private abbrev Reject (i : ℕ) : Prop :=
  ∀ m ∈ List.range (x i), m = 0 ∨
    (2 < i ∧ (Nat.gcd m (x (i-1)) ≤ 1 ∨ Nat.gcd m (x (i-2)) ≠ 1 ∨
      m ∣ (x (i-1))^12)) ∨
    (1 ≤ indexOf m ∧ indexOf m < i ∧ x (indexOf m) = m)

private lemma interval {i b n : ℕ} (check : ∀ j : Fin n, Reject (b+j.val))
    (lo : b ≤ i) (hi : i < b+n) : Reject i := by
  have h : Reject (b+(i-b)) := check ⟨i-b, by omega⟩
  rw [Nat.add_sub_of_le lo] at h
  exact h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private lemma rejected (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 599) : Reject i := by
  by_cases h1 : i < 51
  · exact interval (b := 1) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h51 : i < 101
  · exact interval (b := 51) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h101 : i < 151
  · exact interval (b := 101) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h151 : i < 201
  · exact interval (b := 151) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h201 : i < 251
  · exact interval (b := 201) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h251 : i < 301
  · exact interval (b := 251) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h301 : i < 351
  · exact interval (b := 301) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h351 : i < 401
  · exact interval (b := 351) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h401 : i < 451
  · exact interval (b := 401) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h451 : i < 501
  · exact interval (b := 451) (n := 50) (by decide +kernel) (by omega) (by omega)
  by_cases h501 : i < 551
  · exact interval (b := 501) (n := 50) (by decide +kernel) (by omega) (by omega)
  exact interval (b := 551) (n := 49) (by decide +kernel) (by omega) (by omega)

-- If g is valid, g i shares a nontrivial divisor with g (i+1).
-- That divisor cannot also divide a power of g (i-1).
private lemma nextPossible {g : ℕ → ℕ} (rule : ∀ n, 2 < n →
    1 < Nat.gcd (g n) (g (n-1)) ∧ Nat.gcd (g n) (g (n-2)) = 1)
    {i : ℕ} (hi : 2 < i) : ¬ g i ∣ (g (i-1))^12 := by
  intro hd
  obtain ⟨h, co⟩ := rule (i+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [show i+1-2 = i-1 by omega] at co
  have hc : Nat.Coprime (g (i+1)) (g (i-1)) := co
  have he : Nat.gcd (g (i+1)) ((g (i-1))^12) = 1 := hc.pow_right 12
  have dv : Nat.gcd (g (i+1)) (g i) ∣ Nat.gcd (g (i+1)) ((g (i-1))^12) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) hd)
  rw [he] at dv
  have := Nat.le_of_dvd (by decide : 0 < 1) dv
  omega

private lemma actual (i : ℕ) : 1 ≤ i → i ≤ 599 → A336957 i = x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro lo hi
    obtain ⟨f,hf,hfx⟩ := continuation
    have ext : Extendable (terms (i-1) ++ [x i]) := by
      refine ⟨f,hf,?_⟩
      intro j hj
      rw [List.length_append, terms_length, List.length_singleton] at hj
      by_cases hjlt : j < i-1
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hjlt),
          terms_getD_eq hjlt, ih (j+1) (by omega) (by omega) (by omega)]
        exact hfx (j+1) (by omega) (by omega)
      · have heq : j = i-1 := by omega
        subst j
        rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
        simp only [terms_length, Nat.sub_self, List.getD_cons_zero, Nat.sub_add_cancel lo]
        exact hfx i lo hi
    have up := A336957_le_of_extendable ext
    rw [Nat.sub_add_cancel lo] at up
    refine le_antisymm up (le_of_not_gt fun below => ?_)
    have realized : Extendable (terms i) := by
      have ne : {m : ℕ | Extendable (terms (i-1) ++ [m])}.Nonempty := ⟨x i, ext⟩
      have e : Extendable (terms ((i-1)+1)) := by
        rw [terms]
        exact Nat.sInf_mem ne
      rwa [Nat.sub_add_cancel lo] at e
    obtain ⟨g, ⟨gpos, ginj, rule⟩, pref⟩ := realized
    have ge : ∀ j, 1 ≤ j → j ≤ i → g j = A336957 j := by
      intro j hj hb
      have h := pref (j-1) (by rw [terms_length]; omega)
      rw [Nat.sub_add_cancel hj, terms_getD_eq (by omega), Nat.sub_add_cancel hj] at h
      exact h
    have gx : ∀ j, 1 ≤ j → j < i → g j = x j :=
      fun j hj hb => (ge j hj hb.le).trans (ih j hb hj (by omega))
    have gi := ge i lo le_rfl
    rw [← gi] at below
    rcases rejected i lo hi (g i) (List.mem_range.mpr below) with
      zero | ⟨three, bad⟩ | ⟨ha,hb,eq⟩
    · exact (Nat.ne_of_gt (gpos i lo)) zero
    · rw [← gx (i-1) (by omega) (by omega), ← gx (i-2) (by omega) (by omega)] at bad
      rcases bad with h | h | h
      · exact (not_lt_of_ge h) (rule i three).1
      · exact h (rule i three).2
      · exact nextPossible rule three h
    · have same := (gx _ ha hb).trans eq
      have idx : indexOf (g i) = i := ginj ha lo same
      exact (ne_of_lt hb) idx

-- For every relevant prime, certify the index and rule out any earlier
-- positive hit. The prime 2 has its first hit at index 2.
private def Earlier (p j : ℕ) : Prop :=
  ∀ k : Fin 599, k.val + 1 < j → ¬ p ∣ x (k.val + 1)

private instance earlierDec (p j : ℕ) : Decidable (Earlier p j) := by
  unfold Earlier
  infer_instance

private def Hit (p j r : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ 599 ∧ p ∣ x j ∧ Earlier p j ∧
    (3 ≤ j → r.Prime ∧ r ≤ 3 ∧ r ∣ x (j-1) ∧ ¬ r ∣ x (j-2))

private instance hitDec (p j r : ℕ) : Decidable (Hit p j r) := by
  unfold Hit
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private lemma hits : ∀ p : Fin 301, p.val.Prime → p.val ≠ 7 →
    Hit p.val (firstHit p.val) (partner p.val) := by
  decide +kernel

private theorem result (p i : ℕ) (hp : p ≤ 300) (prime : p.Prime)
    (hne : p ≠ 7) (hi : 3 ≤ i) (hd : p ∣ A336957 i)
    (first : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) :
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i-1) ∧ ¬ r ∣ A336957 (i-2) := by
  have hit : Hit p (firstHit p) (partner p) := hits ⟨p, by omega⟩ prime hne
  unfold Hit Earlier at hit
  obtain ⟨lo,up,dv,early,w⟩ := hit
  have eq : i = firstHit p := by
    rcases lt_trichotomy i (firstHit p) with h | h | h
    · rw [actual i (by omega) (by omega)] at hd
      have he : ¬ p ∣ x ((i-1)+1) :=
        early ⟨i-1, by omega⟩ (show (i-1)+1 < firstHit p by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at he
      exact (he hd).elim
    · exact h
    · have hfirst := first _ lo h
      rw [actual _ lo up] at hfirst
      exact (hfirst dv).elim
  subst i
  refine ⟨partner p, ?_⟩
  rw [actual _ (by omega) (by omega), actual _ (by omega) (by omega)]
  exact w hi

end EnotsPrefix

theorem OMA.solution : OMA.R_oeis_a337648_R1_H2_R1_H3_R1.H1 :=
  EnotsPrefix.result
