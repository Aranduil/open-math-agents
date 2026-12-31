import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 8, true), (5, 2, false)] 43 6 (10 ^ 21)) →   closes [(3, 8, true), (5, 2, false)] 39 6 (10 ^ 21)

-- The omitted prime is 41. Subset sums of proper divisors of 3^8 * 5^a
-- cover the interval from 23 to the reflected endpoint. Lift this interval
-- through each later prime power. A modular sieve rules out the four gaps.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddFortyOne

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def gaps : List ℕ := [2,7,11,22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 9).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 6561 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 9).map (· + 2)).all checkBase = true := by
  decide +kernel

-- A small excess d imposes 2*m*x+d = S*y where S = sigma(m) and
-- x is the product of the five remaining prime powers. When 3 or 5 divides
-- S it also divides d. Otherwise the inverse of -2*m fixes x modulo S.
private def inv (a : ℕ) : ℕ :=
  match a with
  | 4 => 5302701077
  | 6 => 262173477009
  | 8 => 4834692783997
  | _ => 65914498985103

private def smallPrimes : List ℕ :=
  (List.range 541).filter fun p => decide (43 ≤ p ∧ p.Prime)

private def admissible (x y p : ℕ) : Bool :=
  x % p == 0 && (x % (p*p) == 0 || y % (p+1) == 0)

private def pair (p x y : ℕ) : Bool :=
  admissible x y p && smallPrimes.any fun q => decide (p < q) && admissible x y q

-- Entries (p,w) with -2 * 275726025 * p * w congruent to 1 modulo 525637333.
private def firstPrimes : List (ℕ × ℕ) :=
  [(43,239476764), (47,6604075), (53,402563865), (59,49806410),
  (61,142960473), (67,522424709), (71,441168932), (73,465084669),
  (79,443069057), (83,73402436), (89,263353193), (97,344593232),
  (101,455849896), (103,334726390), (107,356600743), (109,123406650),
  (113,444654320), (127,445303828), (131,439731762), (137,174920230),
  (139,240471536), (149,111443952), (151,61233286), (157,206205534),
  (163,508192962), (167,363824460), (173,153712475), (179,31099245),
  (181,504119614), (191,230043404), (193,257618139), (197,505867246),
  (199,112498289), (211,387602740), (223,215889636), (227,300077566),
  (229,421406216), (233,17123832), (239,513740126), (241,112522388),
  (251,495461363), (257,490030016), (263,478850624), (269,348973371),
  (271,86488687), (277,412901418), (281,248023201), (283,105109831),
  (293,332946410), (307,355431008), (311,39871544), (313,301595764),
  (317,228147338)]

private lemma first_ok : (List.range 326).all (fun p =>
    decide (p < 43 ∨ ¬p.Prime) || firstPrimes.any fun z => p == z.1) = true := by
  decide +kernel


private def checkResidues (m S w d : ℕ) (valid : ℕ → ℕ → Bool) : Bool :=
  let x₀ := (w * d) % S
  let K := (10^21 / m) / S
  decide (0 < S ∧ (2*m*w+1) % S = 0) &&
    (List.range (K+1)).all fun k =>
      let x := x₀ + S*k
      !(valid x ((2*m*x+d)/S))

private def checkGap (a b d : ℕ) : Bool :=
  let m := 6561 * 5^a * 41^b
  let S := 9841 * sigmaPE 5 a * sigmaPE 41 b
  decide (S % 3 = 0 ∧ d % 3 ≠ 0) || decide (S % 5 = 0 ∧ d % 5 ≠ 0) ||
    (if a = 2 then firstPrimes.all (fun z =>
      checkResidues (m*z.1) S z.2 d (fun u y => pair z.1 (z.1*u) y))
    else checkResidues m S (inv a) d (fun x y => smallPrimes.any (fun p => admissible x y p)))

set_option maxHeartbeats 12000000 in
private lemma gaps_ok : ((List.range 9).map (· + 2)).all (fun a =>
    ((List.range 4).map (· + 1)).all fun b => gaps.all (checkGap a b)) = true := by
  decide +kernel

private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, m ≤ 2 * (∑ d ∈ A, d) ∧
    ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A, d) - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 11) :
    Cover (6561 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (6561 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (6561 * 5 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, hsum ▸ hs, ?_⟩
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    rw [hsum] at ht'
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hsub,hv⟩

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 2 * (46 + p * 23) ≤ m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV

private lemma is_admissible {x y p e : ℕ} (he : 0 < e)
    (hx : p^e ∣ x) (hy : sigmaPE p e ∣ y) : admissible x y p = true := by
  have h1 := Nat.dvd_trans (dvd_pow_self p he.ne') hx
  simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨Nat.mod_eq_zero_of_dvd h1, ?_⟩
  rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | h
  · right
    apply Nat.mod_eq_zero_of_dvd
    simpa [sigmaPE, add_comm] using hy
  · left
    rw [← pow_two]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p h).trans hx)

private lemma admissible_pair {x y p q : ℕ} (hq : q.Prime)
    (hp0 : 43 ≤ p) (hpq : p < q) (hq1 : q ≤ 540)
    (h1 : admissible x y p = true) (h2 : admissible x y q = true) : pair p x y = true := by
  have hs {r : ℕ} (hr : r.Prime) (hlo : 43 ≤ r) (hhi : r ≤ 540) : r ∈ smallPrimes :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hlo,hr⟩⟩
  simp only [pair, h1, Bool.true_and]
  exact List.any_eq_true.mpr ⟨q, hs hq (by omega) hq1, by simp [hpq, h2]⟩

private lemma residue_obstruction {x y m S d w : ℕ} {valid : ℕ → ℕ → Bool} (hm : 0 < m) (hb : m*x < 10^21)
    (heq : 2*m*x + d = S*y) (hpair : valid x y = true)
    (ok : checkResidues m S w d valid = true) : False := by
  simp only [checkResidues, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hS,hmod⟩,hall⟩ := ok
  have hr : x % S = (w*d) % S := by
    have he : (2*m*w+1)*x + w*d = S*(w*y) + x := by
      linear_combination w * heq
    have he' := congrArg (· % S) he
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  let k := x / S
  have hk : k ≤ 10^21 / m / S := Nat.div_le_div_right
    ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hb.le))
  have hj := List.all_eq_true.mp hall k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hx : (w*d) % S + S*k = x := by rw [← hr]; exact Nat.mod_add_div x S
  have hy : (2*m*x+d)/S = y := by rw [heq, Nat.mul_div_cancel_left _ hS]
  simp only [hx, hy, hpair, Bool.not_true, Bool.false_eq_true] at hj

private lemma no_gap {a b p q x y d : ℕ} (ha : 2 ≤ a) (ha' : a < 11) (hb : 1 ≤ b) (hb' : b < 5)
    (hsize : 6561 * 5^a * 41^b * x < 10^21)
    (he : 2 * (6561 * 5^a * 41^b) * x + d = 9841 * sigmaPE 5 a * sigmaPE 41 b * y)
    (hp : p.Prime) (hq : q.Prime) (hp0 : 43 ≤ p) (hpq : p < q)
    (hxp : p ∣ x) (hxp5 : p^5 ≤ x) (hxq4 : 43*q^4 ≤ x)
    (h1 : admissible x y p = true) (h2 : admissible x y q = true) (hd : d ∈ gaps) : False := by
  have hc := List.all_eq_true.mp gaps_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  have hc' := List.all_eq_true.mp hc b
    (List.mem_map.mpr ⟨b-1, List.mem_range.mpr (by omega), by omega⟩)
  have h := List.all_eq_true.mp hc' d hd
  simp only [checkGap, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨h3,h3'⟩ | ⟨h5,h5'⟩) | hr
  · apply h3'
    have h := congrArg (· % 3) he
    have hlt : (2 * (6561 * 5^a * 41^b) * x) % 3 = 0 := by
      simp [Nat.mul_mod]
    rw [Nat.mul_mod _ y, h3, zero_mul, Nat.zero_mod, Nat.add_mod, hlt, zero_add, Nat.mod_mod] at h
    exact h
  · apply h5'
    have h := congrArg (· % 5) he
    have hlt : (2 * (6561 * 5^a * 41^b) * x) % 5 = 0 := by
      have ha0 : 5^a % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
      simp [Nat.mul_mod, ha0]
    rw [Nat.mul_mod _ y, h5, zero_mul, Nat.zero_mod, Nat.add_mod, hlt, zero_add, Nat.mod_mod] at h
    exact h
  · have hb2 : 2 ≤ b := by
      by_contra! h
      have hb1 : b = 1 := by omega
      subst b
      have hmod := congrArg (· % 3) he
      have hlt : (2 * (6561 * 5^a * 41^1) * x) % 3 = 0 := by simp [Nat.mul_mod]
      have hrt : (9841 * sigmaPE 5 a * sigmaPE 41 1 * y) % 3 = 0 := by
        have h41 : sigmaPE 41 1 = 42 := by decide
        rw [h41]; simp [Nat.mul_mod]
      rw [Nat.add_mod, hlt, zero_add, Nat.mod_mod, hrt] at hmod
      simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have hm : 275726025 ≤ 6561 * 5^a * 41^b := by
      change 6561 * 5^2 * 41^2 ≤ _
      gcongr <;> omega
    have hbound := lt_of_le_of_lt (Nat.mul_le_mul_right x hm) hsize
    have hp1 : p < 326 := by
      by_contra! h
      have h' := (Nat.pow_le_pow_left h 5).trans hxp5
      omega
    have hq1 : q ≤ 540 := by
      by_contra! h
      have h' := (Nat.mul_le_mul_left 43 (Nat.pow_le_pow_left (by omega : 541 ≤ q) 4)).trans hxq4
      omega
    split at hr
    · have hfirst := List.all_eq_true.mp first_ok p (List.mem_range.mpr hp1)
      simp only [hp, hp0.not_gt, not_true_eq_false, or_self, decide_false, Bool.false_or] at hfirst
      obtain ⟨⟨p',w⟩,hw,hpp⟩ := List.any_eq_true.mp hfirst
      have hp' : p = p' := eq_of_beq hpp
      subst p'
      have hr' := List.all_eq_true.mp hr (p,w) hw
      have hpairs := admissible_pair hq hp0 hpq hq1 h1 h2
      obtain ⟨u,rfl⟩ := hxp
      refine residue_obstruction (x := u) (y := y) (m := 6561 * 5^a * 41^b * p)
        (S := 9841 * sigmaPE 5 a * sigmaPE 41 b) (d := d) (w := w)
        (valid := fun u y => pair p (p*u) y) (by have := hp.pos; positivity) ?_ ?_ hpairs hr'
      · rwa [mul_assoc _ p]
      · rw [← mul_assoc 2, mul_assoc _ p]; exact he
    · have hmem : p ∈ smallPrimes := List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp0,hp⟩⟩
      exact residue_obstruction (valid := fun x y => smallPrimes.any (fun p => admissible x y p))
        (by positivity) hsize he (List.any_eq_true.mpr ⟨p,hmem,h1⟩) hr

private lemma tail_upper (p q r s t i j k l h a b : ℕ)
    (hp : 41 ≤ p) (hq : 41 ≤ q) (hr : 41 ≤ r) (hs : 41 ≤ s) (ht : 41 ≤ t) :
    4 * (9841 * sigmaPE 5 a * sigmaPE 41 b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h)) ≤
    9 * (6561 * 5^a * 41^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) (le_refl 5) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) (le_refl 41) b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h6 := (sigmaPE_mul_sub_lt_of_le (by decide) hs l).le
  have h7 := (sigmaPE_mul_sub_lt_of_le (by decide) ht h).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5) h6) h7)
  norm_num at h8
  linarith only [h8, Nat.zero_le (5^a*41^b*(p^i*q^j*r^k*s^l*t^h))]

private lemma end_bounds {a b p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hp : 43 ≤ p) (hq : p < q) (hr : q < r) (hs : r < s) (ht : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : 6561 * 5^a * 41^b * (p^i*q^j*r^k*s^l*t^h) < 10^21) :
    a < 11 ∧ b < 5 ∧ s ≤ 50000 ∧ t ≤ 50000000 ∧
    p^5 ≤ p^i*q^j*r^k*s^l*t^h ∧ 43*q^4 ≤ p^i*q^j*r^k*s^l*t^h := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have h5 : t ≤ t^h := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 6561 * 5^11 * 41^1 * (43*43*43*43*43) ≤
        6561 * 5^a * 41^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 6561 * 5^2 * 41^5 * (43*43*43*43*43) ≤
        6561 * 5^a * 41^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 6561 * 5^2 * 41^1 * (43*43*43*50000*50000) ≤
        6561 * 5^a * 41^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 6561 * 5^2 * 41^1 * (43*43*43*43*50000000) ≤
        6561 * 5^a * 41^b * (p*q*r*s*t) by omega
    gcongr <;> omega
  · apply le_trans _ hx
    rw [show p^5 = p*p*p*p*p by ring]
    gcongr <;> omega
  · apply le_trans _ hx
    rw [show 43*q^4 = 43*q*q*q*q by ring]
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cover_end {a b p q r s t : ℕ} (i j k l h : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp0 : 43 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hsmax : s ≤ 50000) (htmax : t ≤ 50000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : Cover (6561 * 5^a)) :
    Cover (6561 * 5^a * 41^b * (p^i*q^j*r^k*s^l*t^h)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : 41 ≤ u) : ¬u ∣ 6561 * 5^a := by
    apply not_dvd_extend a hu _ (by decide) (by omega)
    change ¬u ∣ 3^8
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have hm : 164025 ≤ 6561 * 5^a := Nat.mul_le_mul_left 6561 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
  have c0 := lift_cover b hc (by decide : Nat.Prime 41)
    (hcop (by decide) le_rfl) (by omega)
  have hm0 : 6725025 ≤ 6561 * 5^a * 41^b := Nat.mul_le_mul hm (Nat.le_self_pow (by omega : b ≠ 0) 41)
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : 41 < u) : ¬u ∣ 6561 * 5^a * 41^b :=
    not_dvd_extend b hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover i c0 hp (cop1 hp (by omega)) (by omega)
  have hm1 : 289176075 ≤ 6561 * 5^a * 41^b * p^i :=
    Nat.mul_le_mul hm0 ((by omega : 43 ≤ p).trans (Nat.le_self_pow (by omega) _))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 6561 * 5^a * 41^b * p^i :=
    not_dvd_extend i hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover j c1 hq (cop2 hq (by omega)) (by omega)
  have hm2 : 12434571225 ≤ 6561 * 5^a * 41^b * p^i * q^j :=
    Nat.mul_le_mul hm1 ((by omega : 43 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 6561 * 5^a * 41^b * p^i * q^j :=
    not_dvd_extend j hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover k c2 hr (cop3 hr (by omega)) (by omega)
  have hm3 : 534686562675 ≤ 6561 * 5^a * 41^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm2 ((by omega : 43 ≤ r).trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 6561 * 5^a * 41^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover l c3 hs (cop4 hs (by omega)) (by omega)
  have hm4 : 22991522195025 ≤ 6561 * 5^a * 41^b * p^i * q^j * r^k * s^l :=
    Nat.mul_le_mul hm3 ((by omega : 43 ≤ s).trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : s < u) : ¬u ∣ 6561 * 5^a * 41^b * p^i * q^j * r^k * s^l :=
    not_dvd_extend l hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover h c4 ht (cop5 ht (by omega)) (by omega)
  simpa only [mul_assoc] using c5

private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_41 {n a b p q r s t i j k l h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hp0 : 43 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h)
    (hn : n = 6561 * 5^a * 41^b * (p^i*q^j*r^k*s^l*t^h))
    (hsig : ∑ d ∈ n.divisors, d = 9841 * sigmaPE 5 a * sigmaPE 41 b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h))
    (hnmax : n < 10^21) (hw : n.Weird) : False := by
  have hnmin : 164025 ≤ n := by
    rw [hn]
    change 6561 * 5^2 * 41^0 * (1*1*1*1*1) ≤ _
    gcongr <;> first | omega | exact Nat.one_le_pow _ _ (by omega)
  have hnpos : 0 < n := by omega
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  have hbound := hnmax
  rw [hn] at hbound
  obtain ⟨ha',hb',hsmax,htmax,hxp5,hxq4⟩ :=
    end_bounds ha hb hp0 hpq hqr hrs hst hi hj hk hl hh hbound
  obtain ⟨hc,hsmall⟩ := base_cover ha ha'
  by_cases hlow : d < 23
  · have hdm : 6561 * 5^a ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    suffices d ∉ gaps by
      obtain ⟨T,hT,hS⟩ := hsmall d hlow this
      exact ⟨T, hT.trans (proper_mono hdm hnpos), hS⟩
    intro hgap
    rw [hsig, hn, ← mul_assoc 2] at hd
    refine no_gap ha ha' hb hb' hbound hd hp hq hp0 hpq ?_ hxp5 hxq4 ?_ ?_ hgap
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _) _) _
    · exact is_admissible hi (by simp only [mul_assoc]; exact dvd_mul_right _ _)
        (by simp only [mul_assoc]; exact dvd_mul_right _ _)
    · exact is_admissible hj (by simp only [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (by simp only [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · have hcov := cover_end i j k l h ha hb hp hq hr hs ht hp0 hpq hqr hrs hst hsmax htmax hi hj hk hl hc
    rw [← hn] at hcov
    obtain ⟨A,hA,hsize,hinterval⟩ := hcov
    have hub : 4 * (∑ z ∈ n.divisors, z) ≤ 9*n := by
      rw [hsig, hn]
      exact tail_upper p q r s t i j k l h a b (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,hS⟩

end OddFortyOne

open OddFortyOne

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h43 xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hprim
  rcases ys with _ | ⟨⟨u,b⟩,zs⟩
  · simp at hlen
  simp only [List.foldr_cons] at hys
  rcases hys with ⟨hu0,hu2,hu,huodd,hb,hzs⟩
  by_cases hu43 : 43 ≤ u
  · exact h43 xs ((u,b)::zs) ⟨hxs,⟨hu43,hu2,hu,huodd,hb,hzs⟩,hlen⟩ hgood hnmax hw hprim
  have hu41 : u = 41 := by
    change 39 ≤ u at hu0
    change Nat.Prime u at hu
    interval_cases u <;> first | rfl | contradiction
  subst u
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 8 := (he3_eq rfl).symm
  subst e3
  rcases zs with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,h⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hzs
  rcases hzs with ⟨hp0,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,hst,_,ht,_,hh,_⟩
  have hn : n = 6561 * 5^a * 41^b * (p^i*q^j*r^k*s^l*t^h) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig : ∑ d ∈ n.divisors, d = 9841 * sigmaPE 5 a * sigmaPE 41 b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE t h) := by
    have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    rw [hs']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, show sigmaPE 3 8 = 9841 by decide]
    ring
  exact excludes_41 ha hb hp hq hr hs ht hp0 (by omega) (by omega) (by omega) (by omega)
    hi hj hk hl hh hn hsig hnmax hw

