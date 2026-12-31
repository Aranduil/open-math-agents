import OMAReductions.R_Erdos458_erdos_458_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Prime-power von Mangoldt bound below 10000

Proves `OMA.R_Erdos458_erdos_458_R1_H2_R1.H1`: for every prime `a = p_k < 10000` and
`b = p_{k+1} - 1`, the sum of `vonMangoldt n` over `n ∈ Ioc a b` is strictly less than
`Real.log a`.

Every proper prime power `p^e ≤ 10006` (`e ≥ 2`) falls into one of 47 prime-bounded
intervals `(r, s)` whose contained proper prime powers have base product `< r`.
-/

namespace OMA.P_Erdos458_erdos_458_R1_H2_R1_H1

open Finset ArithmeticFunction

private def hasNoDiv : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | n, d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else hasNoDiv n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && hasNoDiv n 2 n

private lemma hasNoDiv_sound (n d fuel : ℕ) (h : hasNoDiv n d fuel = true) :
    ∀ k : ℕ, d ≤ k → k * k ≤ n → k < d + fuel → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk _ hklt
    omega
  | succ f ih =>
    intro k hdk hk2 hklt hdvd
    unfold hasNoDiv at h
    split at h
    · nlinarith
    · split at h
      · simp at h
      · rename_i hle hmod
        have hne : k ≠ d := by
          intro hkd
          subst hkd
          have hm : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [hm] at hmod
        exact ih (d + 1) h k (by omega) hk2 (by omega) hdvd

private lemma isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn2, hnd⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hn2, ?_⟩
  intro m hm2 hmn hdvd
  let q := n / m
  have hmq : m * q = n := Nat.mul_div_cancel' hdvd
  have hq2 : 2 ≤ q := by nlinarith
  have hq_dvd : q ∣ n := Nat.div_dvd_of_dvd hdvd
  by_cases hm2n : m * m ≤ n
  · exact hasNoDiv_sound n 2 n hnd m hm2 hm2n (by nlinarith) hdvd
  · have hq2n : q * q ≤ n := by nlinarith
    exact hasNoDiv_sound n 2 n hnd q hq2 hq2n (by nlinarith) hq_dvd

private lemma hasNoDiv_of_prime {p : ℕ} (hp : p.Prime) (d fuel : ℕ) (hd : 2 ≤ d) :
    hasNoDiv p d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold hasNoDiv
    split
    · rfl
    · rename_i hle
      have hdp : d < p := by nlinarith
      have hndvd : ¬ d ∣ p := (Nat.prime_def_lt'.mp hp).2 d hd hdp
      have hmod : (p % d == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro hm
        exact hndvd (Nat.dvd_of_mod_eq_zero hm)
      rw [hmod]
      exact ih (d + 1) (by omega)

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, hasNoDiv_of_prime hp 2 p le_rfl⟩

private def blocks : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [ (3, 5, [(4, 2, 2)]), (7, 11, [(8, 2, 3), (9, 3, 2)]), (13, 17, [(16, 2, 4)]),
    (23, 29, [(25, 5, 2), (27, 3, 3)]), (31, 37, [(32, 2, 5)]), (47, 53, [(49, 7, 2)]),
    (61, 67, [(64, 2, 6)]), (79, 83, [(81, 3, 4)]), (113, 127, [(121, 11, 2), (125, 5, 3)]),
    (127, 131, [(128, 2, 7)]), (167, 173, [(169, 13, 2)]), (241, 251, [(243, 3, 5)]),
    (251, 257, [(256, 2, 8)]), (283, 293, [(289, 17, 2)]), (337, 347, [(343, 7, 3)]),
    (359, 367, [(361, 19, 2)]), (509, 521, [(512, 2, 9)]), (523, 541, [(529, 23, 2)]),
    (619, 631, [(625, 5, 4)]), (727, 733, [(729, 3, 6)]), (839, 853, [(841, 29, 2)]),
    (953, 967, [(961, 31, 2)]), (1021, 1031, [(1024, 2, 10)]), (1327, 1361, [(1331, 11, 3)]),
    (1367, 1373, [(1369, 37, 2)]), (1669, 1693, [(1681, 41, 2)]), (1847, 1861, [(1849, 43, 2)]),
    (2039, 2053, [(2048, 2, 11)]), (2179, 2203, [(2187, 3, 7), (2197, 13, 3)]),
    (2207, 2213, [(2209, 47, 2)]), (2399, 2411, [(2401, 7, 4)]), (2803, 2819, [(2809, 53, 2)]),
    (3121, 3137, [(3125, 5, 5)]), (3469, 3491, [(3481, 59, 2)]), (3719, 3727, [(3721, 61, 2)]),
    (4093, 4099, [(4096, 2, 12)]), (4483, 4493, [(4489, 67, 2)]), (4909, 4919, [(4913, 17, 3)]),
    (5039, 5051, [(5041, 71, 2)]), (5323, 5333, [(5329, 73, 2)]), (6229, 6247, [(6241, 79, 2)]),
    (6553, 6563, [(6561, 3, 8)]), (6857, 6863, [(6859, 19, 3)]), (6883, 6899, [(6889, 83, 2)]),
    (7919, 7927, [(7921, 89, 2)]), (8191, 8209, [(8192, 2, 13)]), (9403, 9413, [(9409, 97, 2)]) ]

private def pp51 : List ℕ :=
  blocks.flatMap (fun b => b.2.2.map Prod.fst)

private lemma prime_10007 : Nat.Prime 10007 :=
  isPrimeB_sound 10007 (by decide +kernel)

private lemma blocks_ok :
    ∀ b ∈ blocks,
      isPrimeB b.1 = true ∧ isPrimeB b.2.1 = true ∧
        (b.2.2.map Prod.fst).Nodup ∧
        (b.2.2.map (fun t => t.2.1)).prod < b.1 ∧
        (∀ t ∈ b.2.2, b.1 < t.1 ∧ t.1 < b.2.1 ∧ isPrimeB t.2.1 = true ∧
          0 < t.2.2 ∧ t.1 = t.2.1 ^ t.2.2) ∧
        (∀ x ∈ pp51, b.1 < x → x < b.2.1 → x ∈ b.2.2.map Prod.fst) := by
  decide +kernel

private lemma pp51_complete :
    ∀ p : Fin 101, ∀ e : Fin 14,
      isPrimeB p.val = true → 2 ≤ e.val → p.val ^ e.val ≤ 10006 → p.val ^ e.val ∈ pp51 := by
  decide +kernel

private lemma minFac_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p ^ e).minFac = p := by
  have hne1 : p ^ e ≠ 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpow : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
    omega
  have hmp : (p ^ e).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ e).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ e))
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd

private lemma list_toFinset_prod (l : List ℕ) (f : ℕ → ℕ) (h : l.Nodup) :
    ∏ x ∈ l.toFinset, f x = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using h.1), List.map_cons, List.prod_cons,
      ih h.2]

private lemma main_proof : OMA.R_Erdos458_erdos_458_R1_H2_R1.H1 := by
  classical
  intro k
  dsimp only
  intro ha_lt
  have hP : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  rw [hP] at ha_lt ⊢
  set a := k.nth Nat.Prime
  set pnext := (k + 1).nth Nat.Prime
  set b := pnext - 1
  have ha_prime : a.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have ha_lt_pnext : a < pnext := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hno_prime : ∀ x : ℕ, a < x → x ≤ b → ¬ x.Prime := by
    intro x hax hxb hx
    have hxp : x < pnext := by omega
    have hcx : Nat.nth Nat.Prime (Nat.count Nat.Prime x) = x := Nat.nth_count hx
    have h1 : k < Nat.count Nat.Prime x := by
      apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      simpa [a, hcx] using hax
    have h2 : Nat.count Nat.Prime x < k + 1 := by
      apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      simpa [pnext, hcx] using hxp
    omega
  have hb_le : b ≤ 10006 := by
    by_contra h
    exact hno_prime 10007 (by omega) (by omega) prime_10007
  set S := (Ioc a b).filter IsPrimePow
  have hmem_S : ∀ n ∈ S, n ∈ pp51 ∧ vonMangoldt n = Real.log (n.minFac : ℝ) := by
    intro n hn
    obtain ⟨hi, hpp⟩ := mem_filter.mp hn
    obtain ⟨han, hnb⟩ := mem_Ioc.mp hi
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      rw [pow_one] at han hnb
      exact hno_prime p han hnb hp
    have hpe_le : p ^ e ≤ 10006 := le_trans hnb hb_le
    have hp_lt : p < 101 := by
      by_contra hge
      have h1 : 101 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
      omega
    have he_lt : e < 14 := by
      by_contra hge
      have h1 : 2 ^ 14 ≤ p ^ 14 := Nat.pow_le_pow_left hp.two_le 14
      have h2 : p ^ 14 ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    refine ⟨pp51_complete ⟨p, hp_lt⟩ ⟨e, he_lt⟩ (isPrimeB_of_prime hp) he2 hpe_le, ?_⟩
    rw [minFac_prime_pow hp he, vonMangoldt_apply_pow (by omega : e ≠ 0),
      vonMangoldt_apply_prime hp]
  have hsum_eq : ∑ n ∈ Ioc a b, vonMangoldt n = Real.log ((∏ n ∈ S, n.minFac : ℕ) : ℝ) := by
    have h1 : ∑ n ∈ Ioc a b, vonMangoldt n = ∑ n ∈ S, vonMangoldt n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnot
      exact vonMangoldt_eq_zero_iff.mpr fun hp => hnot (mem_filter.mpr ⟨hn, hp⟩)
    have h2 : ∑ n ∈ S, vonMangoldt n = ∑ n ∈ S, Real.log (n.minFac : ℝ) :=
      sum_congr rfl fun n hn => (hmem_S n hn).2
    have h3 : Real.log (∏ n ∈ S, (n.minFac : ℝ)) = ∑ n ∈ S, Real.log (n.minFac : ℝ) :=
      Real.log_prod fun n _ => Nat.cast_ne_zero.mpr (Nat.minFac_pos n).ne'
    rw [h1, h2, ← h3, Nat.cast_prod]
  have hprod_pos : 0 < ∏ n ∈ S, n.minFac :=
    Finset.prod_pos fun n _ => Nat.minFac_pos n
  have hprod_lt : ∏ n ∈ S, n.minFac < a := by
    by_cases hne : S.Nonempty
    · obtain ⟨m0, hm0⟩ := hne
      have hm0_pp : m0 ∈ pp51 := (hmem_S m0 hm0).1
      obtain ⟨blk, hblk, hm0_blk⟩ := List.mem_flatMap.mp hm0_pp
      obtain ⟨hrB, hsB, hnodup, hprod, hbounds, hcover⟩ := blocks_ok blk hblk
      have hr : blk.1.Prime := isPrimeB_sound blk.1 hrB
      have hs : blk.2.1.Prime := isPrimeB_sound blk.2.1 hsB
      obtain ⟨t0, ht0_mem, ht0_eq⟩ := List.mem_map.mp hm0_blk
      obtain ⟨hm0_lo, hm0_hi, _, _, _⟩ := hbounds t0 ht0_mem
      rw [ht0_eq] at hm0_lo hm0_hi
      obtain ⟨hm0_a, hm0_b⟩ := mem_Ioc.mp (mem_filter.mp hm0).1
      have hr_le : blk.1 ≤ a := by
        by_contra hlt
        exact hno_prime blk.1 (by omega) (by omega) hr
      have hb_lt_s : b < blk.2.1 := by
        by_contra hge
        exact hno_prime blk.2.1 (by omega) (by omega) hs
      have hsub : S ⊆ (blk.2.2.map Prod.fst).toFinset := by
        intro x hx
        obtain ⟨hxa, hxb⟩ := mem_Ioc.mp (mem_filter.mp hx).1
        exact List.mem_toFinset.mpr (hcover x (hmem_S x hx).1 (by omega) (by omega))
      have hle_prod : ∏ x ∈ S, x.minFac ≤ ∏ x ∈ (blk.2.2.map Prod.fst).toFinset, x.minFac :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun x _ _ => Nat.minFac_pos x
      have hlist_prod : ∏ x ∈ (blk.2.2.map Prod.fst).toFinset, x.minFac =
          (blk.2.2.map (fun t => t.2.1)).prod := by
        rw [list_toFinset_prod _ Nat.minFac hnodup, List.map_map]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        obtain ⟨_, _, hpB, hepos, hpow⟩ := hbounds t ht
        change t.1.minFac = t.2.1
        rw [hpow]
        exact minFac_prime_pow (isPrimeB_sound t.2.1 hpB) hepos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact lt_of_lt_of_le (by decide : 1 < 2) ha_prime.two_le
  rw [hsum_eq]
  exact Real.log_lt_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_lt)

end OMA.P_Erdos458_erdos_458_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R1_H2_R1.H1 :=
  OMA.P_Erdos458_erdos_458_R1_H2_R1_H1.main_proof
