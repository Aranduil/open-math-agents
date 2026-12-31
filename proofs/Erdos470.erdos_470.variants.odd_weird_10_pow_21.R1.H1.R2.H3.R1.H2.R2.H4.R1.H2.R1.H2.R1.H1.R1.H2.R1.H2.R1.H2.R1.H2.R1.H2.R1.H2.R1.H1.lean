import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,4,true),(7,2,true),(13,1,false)] 17 4 (10^21)

/-
For each of the 11 possible exponents of 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 81 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 147 = 81 + 3 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd4

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

/- ### Verified merged interval-list subset-sum certifier -/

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


/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 15, 18]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (81 * u) + D ∧ 81 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (81 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (81 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (81 * (u * T)) + D ∧ 81 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (81 * (u * q ^ e * T)) + D := hW
        _ = 2 * (81 * (u * (q ^ e * T))) + D := by ring
    · calc 81 * (u * (q ^ e * T)) = 81 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D < 27 ∧ D ∣ 90 := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (81 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 81 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (81 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (81 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (81 * u) * (q - 1) ^ ys.length)
          = 2 * (81 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 81 * u * q ^ ys.length ≤ 81 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 81 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds) (hu : Nat.Coprime u 90)
    (h : Sol D u s lo ys) : s % 27 ≠ 0 ∧ Nat.gcd s u = 1 := by
  obtain ⟨hD0, hD27, hD90⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  constructor
  · intro h27
    have h1 : 27 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h27) W
    rw [hW] at h1
    have h2 : 27 ∣ 2 * (81 * (u * T)) := ⟨6 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (81 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    have hg90 : Nat.Coprime g 90 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg90 (dvd_trans hgD hD90)

private lemma prime_coprime90 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : Nat.Coprime q 90 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h' : q ∣ 2 * 3 * 3 * 5 := by simpa using h
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (81 * u))

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let m := 81 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (81 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (81 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (81 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo


/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (81 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := by
      simp only [leafB, Bool.and_eq_true] at h
      simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨hD0, -, -⟩ := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (81 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 81 * u * q ^ e < NB := by
      calc 81 * u * q ^ e = 81 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (81 * u) - s) - 1) / (2 * (81 * u) - s)) = true then
        (s - D + (2 * (81 * u) - s) - 1) / (2 * (81 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hq17 : 17 ≤ q) (hu : Nat.Coprime u 90)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (81 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (81 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hcop : Nat.Coprime (u * q ^ j) 90 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime90 hq hq17))
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop hsol
        have hok := okB_of hf1 hf2 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hcop hdef D hD ys hlen ?_ hsol
        intro x hx
        have hu0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · subst h0; simp at hu
          · exact h0
        have hx1 := hhd x hx
        have : T ≤ 81 * (u * q ^ j * T) := by
          have hp : 0 < 81 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 81 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 81 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 81 * u * q ^ j * q ^ k' ≤ 81 * (u * q ^ e * T) := by
        calc 81 * u * q ^ j * q ^ k' ≤ 81 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 81 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : Nat.Coprime u 90)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq h17 hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := (Ds_pos hD).1
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hqh, c1, c2⟩

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))


private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro hu hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hu hsol
  rw [okB_of h1 h2 hdef] at h
  cases h


/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 38 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 19 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 19 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 19 ≤ x := by
        have h0 : p * 19 = 19 * p := Nat.mul_comm p 19
        have : p * 19 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 19 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 38) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 38 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 22 * q + 19 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (3 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 2) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith


/- ### The base block 3^3 * 7 * 13 -/

private def baseL : List ℕ := [819, 351, 273, 189, 117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2457 % d) 0 && Nat.blt d 2457) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 19 && Nat.ble 2004 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2457 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2457 % d = 0 ∧ d < 2457) {N : ℕ}
    (hN : 2457 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2457 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2457 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 19)
    (hD : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 13}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig27 : ∑ d ∈ Nat.divisors 27, d = 40 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 27 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig27]
  rfl

private lemma base_sum : ∑ d ∈ (2457 : ℕ).properDivisors, d = 2023 := by
  have h1 := propsum (N := 189 * 13 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig189] at h1
  have h2 : sigmaPE 13 1 = 14 := rfl
  rw [h2] at h1
  have e : 189 * 13 ^ 1 = 2457 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (2457 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma base_low {N : ℕ} (h : 2457 ∣ N) (hN : N ≠ 0) :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 320 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub189 (by decide), by decide⟩

private lemma cov_base : Cov 2457 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma cov13 : ∀ k, Cov (189 * 13 ^ (k + 1))
  | 0 => by
    rw [show 189 * 13 ^ (0 + 1) = 2457 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 189 * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 320 (cov13 k) res13 ?_ ?_
    · intro t h1 h2
      exact base_low ⟨13 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have := propsum_mono (d := 2457) (N := 189 * 13 ^ (k + 1)) ⟨13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig189]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 13 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 27 * (7 * 13 ^ (k + 1)) = 189 * 13 ^ (k + 1) by ring]
  exact cov13 k

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (243 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 243 * x * x ≤ 243 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (81 * (u * q ^ e)) < s * sigmaPE q e ∧ 81 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (81 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 81 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (81 * (u * T)) < s * W ∧ 81 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (81 * (u * (q ^ e * T))) = 2 * (81 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 81 * (u * (q ^ e * T)) = 81 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma invBound {u s q e : ℕ} (h : 147 * u ≤ s) : 147 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 147 * (u * q ^ e) = (147 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 147 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 243 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 3 * u ≤ q := by omega
      have h1 : 243 * u * u ≤ 81 * (u * T) := by
        calc 243 * u * u = 81 * u * (3 * u) := by ring
          _ ≤ 81 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 81 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (invBound hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (81 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (81 * u) * (t - 1) ^ ys.length * T
          = 2 * (81 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 81 * u * t ^ ys.length ≤ 81 * u * T := Nat.mul_le_mul_left _ htT
      _ = 81 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 81 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    81 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 81 * u - 19) / 22 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (81 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 147 * u ≤ s)
    (hnext : ∀ u' s', 147 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (81 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 147 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  147 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 147 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 147 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (invBound hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

/- ### Assembly of the cases -/

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 81 * u)
    (hs : ∑ d ∈ (81 * u).divisors, d = s) :
    ∑ d ∈ (81 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 81 * (u * q ^ e) = 81 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 81 * u) : ¬ q ∣ 81 * (u * p ^ k) := by
  rw [show 81 * (u * p ^ k) = 81 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (81 * u0).divisors, d = S0)
    (hcov0 : Cov (81 * u0)) (h2457 : 2457 ∣ 81 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 81 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 81 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 81 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 81 * u0 ∣ 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 81 * u0 ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 81 * (u0 * q1 ^ e1) ∈
      (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 81 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 81 * u0) (by omega)
  have hP1 := propsum (N := 81 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 81 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 81 * u := fun u => ⟨27 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (81 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 81 * u0 * q1 ^ e1 = 81 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 81 * (u0 * q1 ^ e1) * q2 ^ e2 = 81 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs


/- Increase the exponents of 7 and 3 without losing the central interval.
   Divisors of 9 represent every residue modulo 7, and divisors of 7
   represent every residue modulo 3. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 2457 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    exact base_low (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity) t ht (by omega)
  · have h3 := three_le_prop ((by decide : 3 ∣ 2457).trans hb) (by positivity)
    have hsize := Nat.le_of_dvd (by positivity) hb
    have hbound := Nat.mul_le_mul_left m hk
    rw [Nat.mul_comm m 7] at hbound
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp3)
    omega

private lemma subset_of_dvd {n m : ℕ} (hm : 0 < m) (hn : n ∣ m) {R : Finset ℕ}
    (h : ∀ d ∈ R, d ∣ n) : R ⊆ m.divisors :=
  fun d hd => Nat.mem_divisors.mpr ⟨(h d hd).trans hn, hm.ne'⟩

private lemma residues7 {m : ℕ} (hm : 0 < m) (hd : 9 ∣ m) :
    ∀ c, c < 7 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3,9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3,9}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma residues3 {m : ℕ} (hm : 0 < m) (hd : 7 ∣ m) :
    ∀ c, c < 3 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 3 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,7}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2457 ∣ 27 * (7 ^ a * 13 ^ b) := by
  exact Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 13 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (27 * 13 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 27 * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 27 * 13 ^ b * 7 ^ (k + 1) = 27 * (7 ^ (k + 1) * 13 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) (by decide) 3 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 13 ^ b * 3 ^ (3 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 13 ^ b * 3 ^ (3+0) = 27 * 13 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 3 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 13 ^ b * 3 ^ (3 + k) = 27 * (7 ^ a * 13 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)


/- A seed records the two checks for a given 7-exponent and 13-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 13 ^ b
  let s := 121 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 121 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 147 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : LGh 4 u s 17 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    81 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 4267091647 691264956888 1785 NB :=
  (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 1785 3505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 3505 5225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 5225 6945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 6945 8665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 8665 10385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 10385 12105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 12105 13825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 13825 15545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 15545 17265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 17265 18985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 18985 20705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 20705 22425 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 22425 24145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 24145 25865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 25865 27585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 27585 29305 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 29305 31025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 31025 32745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 32745 34465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 34465 36185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 36185 37905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 37905 39625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 39625 41345 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 41345 43065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 43065 44785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 44785 46505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 46505 48225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 48225 49945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 49945 51665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4267091647 691264956888 51665 53385 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4267091647 691264956888 53385 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 4281450901 693589839030 1791 NB :=
  (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 1791 3511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 3511 5231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 5231 6951 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 6951 8671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 8671 10391 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 10391 12111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 12111 13831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 13831 15551 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 15551 17271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 17271 18991 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 18991 20711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 20711 22431 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 22431 24151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 24151 25871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 25871 27591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 27591 29311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 29311 31031 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 31031 32751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 32751 34471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 34471 36191 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 36191 37911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 37911 39631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 39631 41351 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 41351 43071 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 43071 44791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 44791 46511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 46511 48231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 48231 49951 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 49951 51671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4281450901 693589839030 51671 53391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4281450901 693589839030 53391 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 4381965679 709864014024 1833 NB :=
  (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 1833 3553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 3553 5273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 5273 6993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 6993 8713 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 8713 10433 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 10433 12153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 12153 13873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 13873 15593 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 15593 17313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 17313 19033 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 19033 20753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 20753 22473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 22473 24193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 24193 25913 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 25913 27633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 27633 29353 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 29353 31073 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 31073 32793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 32793 34513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 34513 36233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 36233 37953 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 37953 39673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 39673 41393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 41393 43113 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 43113 44833 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 44833 46553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 46553 48273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 48273 49665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 49665 50641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 50641 51617 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4381965679 709864014024 51617 52581 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4381965679 709864014024 52581 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 4425043441 716838660450 1851 NB :=
  (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 1851 3571 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 3571 5291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 5291 7011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 7011 8731 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 8731 10451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 10451 12171 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 12171 13891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 13891 15611 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 15611 17331 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 17331 19051 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 19051 20771 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 20771 22491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 22491 24211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 24211 25931 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 25931 27651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 27651 29371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 29371 31091 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 31091 32811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 32811 34531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 34531 36251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 36251 37971 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 37971 39429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 39429 40429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 40429 41441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 41441 42429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 42429 43441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 43441 44417 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 44417 45405 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 45405 46401 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 46401 47401 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 47401 48363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 48363 49375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 49375 50385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 50385 51373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4425043441 716838660450 51373 52371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4425043441 716838660450 52371 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 4468121203 723813306876 1869 NB :=
  (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 1869 3589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 3589 5309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 5309 7029 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 7029 8749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 8749 10469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 10469 12189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 12189 13909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 13909 15629 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 15629 17349 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 17349 19069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 19069 20789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 20789 22509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 22509 24229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 24229 25949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 25949 27669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 27669 29389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 29389 31109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 31109 32673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 32673 33649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 33649 34611 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 34611 35587 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 35587 36561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 36561 37539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 37539 38499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 38499 39499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 39499 40473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 40473 41451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 41451 42439 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 42439 43415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 43415 44379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 44379 45339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 45339 46315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 46315 47279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 47279 48261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 48261 49225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 49225 50229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 50229 51201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4468121203 723813306876 51201 52165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4468121203 723813306876 52165 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 4482480457 726138189018 1875 NB :=
  (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 1875 3595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 3595 5315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 5315 7035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 7035 8755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 8755 10475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 10475 12195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 12195 13915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 13915 15635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 15635 17355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 17355 19075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 19075 20795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 20795 22515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 22515 24235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 24235 25955 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 25955 27675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 27675 29395 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 29395 30935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 30935 31899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 31899 32887 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 32887 33885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 33885 34837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 34837 35811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 35811 36795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 36795 37771 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 37771 38723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 38723 39735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 39735 40699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 40699 41663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 41663 42651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 42651 43639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 43639 44601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 44601 45565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 45565 46541 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 46541 47517 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 47517 48469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 48469 49455 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 49455 50439 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 50439 51411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4482480457 726138189018 51411 52399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4482480457 726138189018 52399 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 4496839711 728463071160 1881 NB :=
  (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 1881 3601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 3601 5321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 5321 7041 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 7041 8761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 8761 10481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 10481 12201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 12201 13921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 13921 15641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 15641 17361 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 17361 19081 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 19081 20801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 20801 22521 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 22521 24241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 24241 25961 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 25961 27681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 27681 29305 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 29305 30303 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 30303 31291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 31291 32255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 32255 33255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 33255 34233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 34233 35223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 35223 36175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 36175 37175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 37175 38163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 38163 39115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 39115 40103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 40103 41115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 41115 42081 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 42081 43081 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 43081 44055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 44055 45045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 45045 46021 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 46021 47009 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 47009 47961 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 47961 48969 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 48969 49945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 49945 50925 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4496839711 728463071160 50925 51925 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4496839711 728463071160 51925 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 4568635981 740087481870 1911 NB :=
  (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 1911 3631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 3631 5351 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 5351 7071 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 7071 8791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 8791 10511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 10511 12231 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 12231 13951 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 13951 15671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 15671 17391 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 17391 19111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 19111 20831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 20831 22551 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 22551 23911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 23911 24899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 24899 25935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 25935 26913 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 26913 27901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 27901 28913 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 28913 29895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 29895 30891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 30891 31875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 31875 32889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 32889 33925 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 33925 34901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 34901 35889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 35889 36901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 36901 37881 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 37881 38881 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 38881 39891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 39891 40915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 40915 41891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 41891 42879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 42879 43893 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 43893 44889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 44889 45877 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4568635981 740087481870 45877 46869 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4568635981 740087481870 46869 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 4597354489 744737246154 1923 NB :=
  (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 1923 3643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 3643 5363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 5363 7083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 7083 8803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 8803 10523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 10523 12243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 12243 13963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 13963 15683 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 15683 17403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 17403 19123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 19123 20843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 20843 22215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 22215 23215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 23215 24203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 24203 25215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 25215 26211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 26211 27211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 27211 28175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 28175 29169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 29169 30133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 30133 31145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 31145 32109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 32109 33135 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 33135 34131 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 34131 35119 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 35119 36095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 36095 37095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 37095 38055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 38055 39039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 39039 40059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 40059 41047 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 41047 42039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4597354489 744737246154 42039 43035 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4597354489 744737246154 43035 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 4611713743 747062128296 1929 NB :=
  (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 1929 3649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 3649 5369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 5369 7089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 7089 8809 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 8809 10529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 10529 12249 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 12249 13969 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 13969 15689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 15689 17409 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 17409 19129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 19129 20849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 20849 21921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 21921 22923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 22923 23923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 23923 24911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 24911 25935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 25935 26901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 26901 27889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 27889 28913 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 28913 29901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 29901 30891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 30891 31879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 31879 32871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 32871 33907 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 33907 34871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 34871 35859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 35859 36861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 36861 37849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 37849 38837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 38837 39849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 39849 40837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4611713743 747062128296 40837 41829 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4611713743 747062128296 41829 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 4626072997 749387010438 1935 NB :=
  (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 1935 3655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 3655 5375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 5375 7095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 7095 8815 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 8815 10535 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 10535 12255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 12255 13975 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 13975 15695 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 15695 17415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 17415 19135 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 19135 20639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 20639 21615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 21615 22591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 22591 23567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 23567 24555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 24555 25519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 25519 26495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 26495 27459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 27459 28459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 28459 29403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 29403 30399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 30399 31359 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 31359 32335 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 32335 33323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 33323 34287 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 34287 35263 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 35263 36203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 36203 37209 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 37209 38181 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 38181 39145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4626072997 749387010438 39145 40121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4626072997 749387010438 40121 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 2 4669150759 756361656864 1953 NB :=
  (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 1953 3673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 3673 5393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 5393 7113 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 7113 8833 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 8833 10553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 10553 12273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 12273 13993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 13993 15713 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 15713 17433 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 17433 18885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 18885 19861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 19861 20837 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 20837 21825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 21825 22801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 22801 23769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 23769 24757 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 24757 25733 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 25733 26709 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 26709 27661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 27661 28649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 28649 29601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 29601 30601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 30601 31545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 31545 32533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 32533 33513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 33513 34477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 34477 35465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4669150759 756361656864 35465 36405 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4669150759 756361656864 36405 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 2 4769665537 772635831858 1995 NB :=
  (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 1995 3715 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 3715 5435 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 5435 7155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 7155 8875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 8875 10595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 10595 12315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 12315 14035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 14035 15621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 15621 16609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 16609 17583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 17583 18549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 18549 19513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 19513 20481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 20481 21469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 21469 22455 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 22455 23439 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 23439 24415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 24415 25389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 25389 26373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 26373 27337 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 27337 28313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 28313 29259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4769665537 772635831858 29259 30243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4769665537 772635831858 30243 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 2 4784024791 774960714000 2001 NB :=
  (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 2001 3721 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 3721 5441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 5441 7161 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 7161 8881 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 8881 10601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 10601 12321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 12321 14041 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 14041 15473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 15473 16443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 16443 17419 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 17419 18381 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 18381 19357 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 19357 20333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 20333 21285 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 21285 22273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 22273 23261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 23261 24225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 24225 25213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 25213 26189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 26189 27153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 27153 28105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 28105 29085 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4784024791 774960714000 29085 30051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4784024791 774960714000 30051 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 4812743299 779610478284 2013 NB :=
  (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 2013 3733 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 3733 5453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 5453 7173 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 7173 8893 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 8893 10613 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 10613 12333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 12333 14053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 14053 15221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 15221 16185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 16185 17149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 17149 18113 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 18113 19101 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 19101 20053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 20053 21033 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 21033 22033 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 22033 23001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 23001 23985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 23985 24969 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 24969 25957 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 25957 26921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 26921 27885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4812743299 779610478284 27885 28873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4812743299 779610478284 28873 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 2 4827102553 781935360426 2019 NB :=
  (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 2019 3739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 3739 5459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 5459 7179 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 7179 8899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 8899 10619 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 10619 12339 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 12339 14059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 14059 15095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 15095 16059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 16059 17023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 17023 17987 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 17987 18963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 18963 19911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 19911 20899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 20899 21879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 21879 22855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 22855 23831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 23831 24813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 24813 25801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 25801 26765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4827102553 781935360426 26765 27717 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4827102553 781935360426 27717 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 4898898823 793559771136 2049 NB :=
  (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 2049 3769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 3769 5489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 5489 7209 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 7209 8929 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 8929 10649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 10649 12369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 12369 13563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 13563 14571 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 14571 15579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 15579 16555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 16555 17555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 17555 18555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 18555 19555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 19555 20543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 20543 21549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 21549 22549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 22549 23549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 23549 24555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4898898823 793559771136 24555 25539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4898898823 793559771136 25539 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 2 4927617331 798209535420 2061 NB :=
  (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 2061 3781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 3781 5501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 5501 7221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 7221 8941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 8941 10661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 10661 12381 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 12381 13383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 13383 14403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 14403 15403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 15403 16413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 16413 17413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 17413 18393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 18393 19389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 19389 20391 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 20391 21403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 21403 22419 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 22419 23419 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4927617331 798209535420 23419 24407 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4927617331 798209535420 24407 NB (by decide +kernel) rfl (by decide))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near18 : Good 2 4970695093 805184181846 2079 NB :=
  (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 2079 3799 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 3799 5519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 5519 7239 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 7239 8959 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 8959 10679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 10679 12129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 12129 13129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 13129 14139 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 14139 15151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 15151 16125 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 16125 17125 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 17125 18093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 18093 19101 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 19101 20079 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 20079 21079 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 21079 22091 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4970695093 805184181846 22091 23067 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4970695093 805184181846 23067 NB (by decide +kernel) rfl (by decide)))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 2 4985054347 807509063988 2085 NB :=
  (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 2085 3805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 3805 5525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 5525 7245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 7245 8965 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 8965 10685 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 10685 12045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 12045 13005 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 13005 13993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 13993 14969 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 14969 15945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 15945 16923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 16923 17887 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 17887 18851 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 18851 19815 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 19815 20803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 20803 21791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4985054347 807509063988 21791 22749 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4985054347 807509063988 22749 NB (by decide +kernel) rfl (by decide)))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 4999413601 809833946130 2091 NB :=
  (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 2091 3811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 3811 5531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 5531 7251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 7251 8971 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 8971 10691 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 10691 11979 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 11979 12939 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 12939 13915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 13915 14901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 14901 15889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 15889 16869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 16869 17835 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 17835 18795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 18795 19779 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 19779 20745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 20745 21741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4999413601 809833946130 21741 22701 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4999413601 809833946130 22701 NB (by decide +kernel) rfl (by decide)))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 5114287633 828433003266 2139 NB :=
  (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 2139 3859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 3859 5579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 5579 7299 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 7299 9019 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 9019 10503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 10503 11479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 11479 12455 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 12455 13407 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 13407 14395 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 14395 15371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 15371 16347 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 16347 17301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 17301 18277 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 18277 19265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5114287633 828433003266 19265 20229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5114287633 828433003266 20229 NB (by decide +kernel) rfl (by decide)))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 5128646887 830757885408 2145 NB :=
  (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 2145 3865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 3865 5585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 5585 7305 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 7305 9025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 9025 10443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 10443 11431 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 11431 12407 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 12407 13383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 13383 14371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 14371 15359 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 15359 16341 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 16341 17301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 17301 18277 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5128646887 830757885408 18277 19275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5128646887 830757885408 19275 NB (by decide +kernel) rfl (by decide))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 2 5171724649 837732531834 2163 NB :=
  (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 2163 3883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 3883 5603 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 5603 7323 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 7323 9043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 9043 10275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 10275 11301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 11301 12303 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 12303 13293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 13293 14317 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 14317 15321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 15321 16309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 16309 17297 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5171724649 837732531834 17297 18285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5171724649 837732531834 18285 NB (by decide +kernel) rfl (by decide)))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 2 5200443157 842382296118 2175 NB :=
  (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 2175 3895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 3895 5615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 5615 7335 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 7335 9055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 9055 10209 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 10209 11221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 11221 12225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 12225 13213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 13213 14201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 14201 15201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 15201 16201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 16201 17181 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5200443157 842382296118 17181 18169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5200443157 842382296118 18169 NB (by decide +kernel) rfl (by decide)))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 2 5214802411 844707178260 2181 NB :=
  (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 2181 3901 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 3901 5621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 5621 7341 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 7341 9061 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 9061 10149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 10149 11133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 11133 12121 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 12121 13089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 13089 14073 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 14073 15061 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 15061 16037 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 16037 17013 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5214802411 844707178260 17013 18003 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5214802411 844707178260 18003 NB (by decide +kernel) rfl (by decide)))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 2 5272239427 854006706828 2205 NB :=
  (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 2205 3925 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 3925 5645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 5645 7365 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 7365 9001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 9001 10001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 10001 10977 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 10977 11989 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 11989 12965 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 12965 13941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 13941 14943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 14943 15931 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5272239427 854006706828 15931 16923 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5272239427 854006706828 16923 NB (by decide +kernel) rfl (by decide))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 2 5315317189 860981353254 2223 NB :=
  (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 2223 3943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 3943 5663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 5663 7383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 7383 8883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 8883 9871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 9871 10847 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 10847 11835 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 11835 12801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 12801 13773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 13773 14781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 14781 15741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5315317189 860981353254 15741 16729 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5315317189 860981353254 16729 NB (by decide +kernel) rfl (by decide))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 5329676443 863306235396 2229 NB :=
  (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 2229 3949 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 3949 5669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 5669 7389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 7389 8853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 8853 9829 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 9829 10817 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 10817 11805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 11805 12765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 12765 13741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 13741 14745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 14745 15711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5329676443 863306235396 15711 16701 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5329676443 863306235396 16701 NB (by decide +kernel) rfl (by decide))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 2 5387113459 872605763964 2253 NB :=
  (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 2253 3973 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 3973 5693 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 5693 7413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 7413 8701 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 8701 9689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 9689 10659 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 10659 11635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 11635 12621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 12621 13573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 13573 14565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5387113459 872605763964 14565 15543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5387113459 872605763964 15543 NB (by decide +kernel) rfl (by decide)))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 5415831967 877255528248 2265 NB :=
  (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 2265 3985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 3985 5705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 5705 7425 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 7425 8653 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 8653 9663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 9663 10663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 10663 11651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 11651 12639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 12639 13629 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 13629 14661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5415831967 877255528248 14661 15637 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5415831967 877255528248 15637 NB (by decide +kernel) rfl (by decide)))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 2 5430191221 879580410390 2271 NB :=
  (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 2271 3991 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 3991 5711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 5711 7431 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 7431 8631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 8631 9615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 9615 10581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 10581 11581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 11581 12555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 12555 13519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 13519 14495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5430191221 879580410390 14495 15489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5430191221 879580410390 15489 NB (by decide +kernel) rfl (by decide)))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 2 5487628237 888879938958 2295 NB :=
  (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 2295 4015 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 4015 5735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 5735 7455 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 7455 8553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 8553 9525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 9525 10539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 10539 11539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 11539 12551 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 12551 13527 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5487628237 888879938958 13527 14551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5487628237 888879938958 14551 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 5573783761 902829231810 2331 NB :=
  (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 2331 4051 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 4051 5771 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 5771 7395 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 7395 8379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 8379 9321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 9321 10321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 10321 11309 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 11309 12291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 12291 13267 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5573783761 902829231810 13267 14243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5573783761 902829231810 14243 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 2 5602502269 907478996094 2343 NB :=
  (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 2343 4063 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 4063 5783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 5783 7371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 7371 8349 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 8349 9301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 9301 10277 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 10277 11253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 11253 12243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 12243 13215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5602502269 907478996094 13215 14193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5602502269 907478996094 14193 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 2 5616861523 909803878236 2349 NB :=
  (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 2349 4069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 4069 5789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 5789 7341 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 7341 8317 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 8317 9273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 9273 10251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 10251 11239 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 11239 12225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 12225 13189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5616861523 909803878236 13189 14177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5616861523 909803878236 14177 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 2 5674298539 919103406804 2373 NB :=
  (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 2373 4093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 4093 5813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 5813 7281 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 7281 8253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 8253 9201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 9201 10189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 10189 11165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 11165 12153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5674298539 919103406804 12153 13117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5674298539 919103406804 13117 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 2 5688657793 921428288946 2379 NB :=
  (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 2379 4099 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 4099 5819 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 5819 7275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 7275 8275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 8275 9251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 9251 10215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 10215 11251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 11251 12251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5688657793 921428288946 12251 13251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5688657793 921428288946 13251 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 2 5703017047 923753171088 2385 NB :=
  (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 2385 4105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 4105 5825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 5825 7233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 7233 8221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 8221 9173 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 9173 10143 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 10143 11131 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 11131 12107 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5703017047 923753171088 12107 13089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5703017047 923753171088 13089 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 2 5717376301 926078053230 2391 NB :=
  (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 2391 4111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 4111 5831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 5831 7227 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 7227 8211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 8211 9163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 9163 10139 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 10139 11115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 11115 12099 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5717376301 926078053230 12099 13087 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5717376301 926078053230 13087 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 2 5789172571 937702463940 2421 NB :=
  (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 2421 4141 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 4141 5861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 5861 7125 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 7125 8125 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 8125 9093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 9093 10093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 10093 11105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5789172571 937702463940 11105 12093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5789172571 937702463940 12093 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 2 5832250333 944677110366 2439 NB :=
  (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 2439 4159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 4159 5879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 5879 7095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 7095 8103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 8103 9079 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 9079 10091 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 10091 11109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5832250333 944677110366 11109 12099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5832250333 944677110366 12099 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 2 5889687349 953976638934 2463 NB :=
  (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 2463 4183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 4183 5903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 5903 7059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 7059 8071 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 8071 9051 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 9051 10071 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 10071 11059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5889687349 953976638934 11059 12059 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5889687349 953976638934 12059 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 2 5904046603 956301521076 2469 NB :=
  (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 2469 4189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 4189 5909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 5909 7011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 7011 7999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 7999 8951 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 8951 9939 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 9939 10911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5904046603 956301521076 10911 11911 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5904046603 956301521076 11911 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 5918405857 958626403218 2475 NB :=
  (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 2475 4195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 4195 5915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 5915 7011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 7011 7999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 7999 8951 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 8951 9939 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 9939 10905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5918405857 958626403218 10905 11893 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5918405857 958626403218 11893 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 2 5932765111 960951285360 2481 NB :=
  (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 2481 4201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 4201 5921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 5921 7017 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 7017 8041 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 8041 9021 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 9021 10041 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 10041 11049 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5932765111 960951285360 11049 12075 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5932765111 960951285360 12075 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 2 5990202127 970250813928 2505 NB :=
  (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 2505 4225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 4225 5945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 5945 6921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 6921 7899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 7899 8865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 8865 9849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 9849 10833 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5990202127 970250813928 10833 11829 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5990202127 970250813928 11829 NB (by decide +kernel) rfl (by decide))))))))))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 2 6076357651 984200106780 2541 NB :=
  (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 2541 4261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 4261 5909 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 5909 6873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 6873 7851 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 7851 8827 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 8827 9813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6076357651 984200106780 9813 10789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6076357651 984200106780 10789 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 2 6105076159 988849871064 2553 NB :=
  (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 2553 4273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 4273 5873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 5873 6861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 6861 7873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 7873 8849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 8849 9825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6105076159 988849871064 9825 10821 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6105076159 988849871064 10821 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 2 6119435413 991174753206 2559 NB :=
  (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 2559 4279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 4279 5871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 5871 6847 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 6847 7833 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 7833 8805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 8805 9781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6119435413 991174753206 9781 10745 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6119435413 991174753206 10745 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 2 6176872429 1000474281774 2583 NB :=
  (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 2583 4303 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 4303 5829 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 5829 6831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 6831 7831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 7831 8811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 8811 9811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6176872429 1000474281774 9811 10811 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6176872429 1000474281774 10811 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 2 6205590937 1005124046058 2595 NB :=
  (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 2595 4315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 4315 5807 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 5807 6783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 6783 7761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 7761 8725 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 8725 9713 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6205590937 1005124046058 9713 10671 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6205590937 1005124046058 10671 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 2 6334824223 1026047985336 2649 NB :=
  (good_split (chkN_sound [] sk_nil 2 6334824223 1026047985336 2649 4369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6334824223 1026047985336 4369 5739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6334824223 1026047985336 5739 6715 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6334824223 1026047985336 6715 7689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6334824223 1026047985336 7689 8655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6334824223 1026047985336 8655 9645 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6334824223 1026047985336 9645 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 2 6392261239 1035347513904 2673 NB :=
  (good_split (chkN_sound [] sk_nil 2 6392261239 1035347513904 2673 4393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6392261239 1035347513904 4393 5705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6392261239 1035347513904 5705 6681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6392261239 1035347513904 6681 7665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6392261239 1035347513904 7665 8643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6392261239 1035347513904 8643 9639 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6392261239 1035347513904 9639 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 2 6420979747 1039997278188 2685 NB :=
  (good_split (chkN_sound [] sk_nil 2 6420979747 1039997278188 2685 4405 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6420979747 1039997278188 4405 5703 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6420979747 1039997278188 5703 6681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6420979747 1039997278188 6681 7657 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6420979747 1039997278188 7657 8631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6420979747 1039997278188 8631 9615 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6420979747 1039997278188 9615 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 2 6435339001 1042322160330 2691 NB :=
  (good_split (chkN_sound [] sk_nil 2 6435339001 1042322160330 2691 4411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6435339001 1042322160330 4411 5699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6435339001 1042322160330 5699 6675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6435339001 1042322160330 6675 7641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6435339001 1042322160330 7641 8629 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6435339001 1042322160330 8629 9605 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6435339001 1042322160330 9605 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 2 6478416763 1049296806756 2709 NB :=
  (good_split (chkN_sound [] sk_nil 2 6478416763 1049296806756 2709 4429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6478416763 1049296806756 4429 5681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6478416763 1049296806756 5681 6669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6478416763 1049296806756 6669 7635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6478416763 1049296806756 7635 8611 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6478416763 1049296806756 8611 9587 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6478416763 1049296806756 9587 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 2 6492776017 1051621688898 2715 NB :=
  (good_split (chkN_sound [] sk_nil 2 6492776017 1051621688898 2715 4435 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6492776017 1051621688898 4435 5687 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6492776017 1051621688898 5687 6705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6492776017 1051621688898 6705 7689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6492776017 1051621688898 7689 8679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6492776017 1051621688898 8679 9691 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6492776017 1051621688898 9691 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 2 6535853779 1058596335324 2733 NB :=
  (good_split (chkN_sound [] sk_nil 2 6535853779 1058596335324 2733 4453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6535853779 1058596335324 4453 5661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6535853779 1058596335324 5661 6649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6535853779 1058596335324 6649 7623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6535853779 1058596335324 7623 8589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6535853779 1058596335324 8589 9565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6535853779 1058596335324 9565 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 2 6578931541 1065570981750 2751 NB :=
  (good_split (chkN_sound [] sk_nil 2 6578931541 1065570981750 2751 4471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6578931541 1065570981750 4471 5649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6578931541 1065570981750 5649 6625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6578931541 1065570981750 6625 7601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6578931541 1065570981750 7601 8565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6578931541 1065570981750 8565 9529 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6578931541 1065570981750 9529 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 2 6622009303 1072545628176 2769 NB :=
  (good_split (chkN_sound [] sk_nil 2 6622009303 1072545628176 2769 4489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6622009303 1072545628176 4489 5619 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6622009303 1072545628176 5619 6595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6622009303 1072545628176 6595 7571 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6622009303 1072545628176 7571 8553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6622009303 1072545628176 8553 9513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6622009303 1072545628176 9513 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 2 6636368557 1074870510318 2775 NB :=
  (good_split (chkN_sound [] sk_nil 2 6636368557 1074870510318 2775 4495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6636368557 1074870510318 4495 5627 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6636368557 1074870510318 5627 6621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6636368557 1074870510318 6621 7623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6636368557 1074870510318 7623 8613 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6636368557 1074870510318 8613 9637 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6636368557 1074870510318 9637 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 2 6679446319 1081845156744 2793 NB :=
  (good_split (chkN_sound [] sk_nil 2 6679446319 1081845156744 2793 4513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6679446319 1081845156744 4513 5619 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6679446319 1081845156744 5619 6595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6679446319 1081845156744 6595 7563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6679446319 1081845156744 7563 8539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6679446319 1081845156744 8539 9491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6679446319 1081845156744 9491 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 2 6693805573 1084170038886 2799 NB :=
  (good_split (chkN_sound [] sk_nil 2 6693805573 1084170038886 2799 4519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6693805573 1084170038886 4519 5613 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6693805573 1084170038886 5613 6585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6693805573 1084170038886 6585 7561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6693805573 1084170038886 7561 8525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6693805573 1084170038886 8525 9489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6693805573 1084170038886 9489 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 6708164827 1086494921028 2805 NB :=
  (good_split (chkN_sound [] sk_nil 2 6708164827 1086494921028 2805 4525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6708164827 1086494921028 4525 5609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6708164827 1086494921028 5609 6573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6708164827 1086494921028 6573 7549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6708164827 1086494921028 7549 8513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6708164827 1086494921028 8513 9471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6708164827 1086494921028 9471 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 2 6722524081 1088819803170 2811 NB :=
  (good_split (chkN_sound [] sk_nil 2 6722524081 1088819803170 2811 4531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6722524081 1088819803170 4531 5625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6722524081 1088819803170 5625 6621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6722524081 1088819803170 6621 7599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6722524081 1088819803170 7599 8565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6722524081 1088819803170 8565 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 6794320351 1100444213880 2841 NB :=
  (good_split (chkN_sound [] sk_nil 2 6794320351 1100444213880 2841 4561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6794320351 1100444213880 4561 5589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6794320351 1100444213880 5589 6573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6794320351 1100444213880 6573 7561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6794320351 1100444213880 7561 8549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6794320351 1100444213880 8549 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 2 6823038859 1105093978164 2853 NB :=
  (good_split (chkN_sound [] sk_nil 2 6823038859 1105093978164 2853 4573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6823038859 1105093978164 4573 5597 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6823038859 1105093978164 5597 6621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6823038859 1105093978164 6621 7629 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6823038859 1105093978164 7629 8617 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6823038859 1105093978164 8617 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 2 6837398113 1107418860306 2859 NB :=
  (good_split (chkN_sound [] sk_nil 2 6837398113 1107418860306 2859 4579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6837398113 1107418860306 4579 5579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6837398113 1107418860306 5579 6555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6837398113 1107418860306 6555 7531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6837398113 1107418860306 7531 8495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6837398113 1107418860306 8495 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 2 6894835129 1116718388874 2883 NB :=
  (good_split (chkN_sound [] sk_nil 2 6894835129 1116718388874 2883 4575 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6894835129 1116718388874 4575 5587 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6894835129 1116718388874 5587 6575 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6894835129 1116718388874 6575 7563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6894835129 1116718388874 7563 8553 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6894835129 1116718388874 8553 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 6909194383 1119043271016 2889 NB :=
  (good_split (chkN_sound [] sk_nil 2 6909194383 1119043271016 2889 4575 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6909194383 1119043271016 4575 5551 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6909194383 1119043271016 5551 6539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6909194383 1119043271016 6539 7503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6909194383 1119043271016 7503 8467 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6909194383 1119043271016 8467 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 2 6980990653 1130667681726 2919 NB :=
  (good_split (chkN_sound [] sk_nil 2 6980990653 1130667681726 2919 4567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6980990653 1130667681726 4567 5531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6980990653 1130667681726 5531 6513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6980990653 1130667681726 6513 7477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6980990653 1130667681726 7477 8445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6980990653 1130667681726 8445 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 2 7009709161 1135317446010 2931 NB :=
  (good_split (chkN_sound [] sk_nil 2 7009709161 1135317446010 2931 4567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7009709161 1135317446010 4567 5567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7009709161 1135317446010 5567 6555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7009709161 1135317446010 6555 7539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7009709161 1135317446010 7539 8523 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7009709161 1135317446010 8523 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near73 : Good 2 7038427669 1139967210294 2943 NB :=
  (good_split (chkN_sound [] sk_nil 2 7038427669 1139967210294 2943 4563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7038427669 1139967210294 4563 5529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7038427669 1139967210294 5529 6513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7038427669 1139967210294 6513 7477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7038427669 1139967210294 7477 8453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7038427669 1139967210294 8453 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 2 7110223939 1151591621004 2973 NB :=
  (good_split (chkN_sound [] sk_nil 2 7110223939 1151591621004 2973 4537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7110223939 1151591621004 4537 5513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7110223939 1151591621004 5513 6477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7110223939 1151591621004 6477 7455 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7110223939 1151591621004 7455 8419 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7110223939 1151591621004 8419 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 2 7182020209 1163216031714 3003 NB :=
  (good_split (chkN_sound [] sk_nil 2 7182020209 1163216031714 3003 4533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7182020209 1163216031714 4533 5521 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7182020209 1163216031714 5521 6509 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7182020209 1163216031714 6509 7473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7182020209 1163216031714 7473 8449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7182020209 1163216031714 8449 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 2 7196379463 1165540913856 3009 NB :=
  (good_split (chkN_sound [] sk_nil 2 7196379463 1165540913856 3009 4537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7196379463 1165540913856 4537 5537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7196379463 1165540913856 5537 6537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7196379463 1165540913856 6537 7525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7196379463 1165540913856 7525 8525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7196379463 1165540913856 8525 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 2 7210738717 1167865795998 3015 NB :=
  (good_split (chkN_sound [] sk_nil 2 7210738717 1167865795998 3015 4533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7210738717 1167865795998 4533 5523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7210738717 1167865795998 5523 6535 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7210738717 1167865795998 6535 7521 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7210738717 1167865795998 7521 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 2 7225097971 1170190678140 3021 NB :=
  (good_split (chkN_sound [] sk_nil 2 7225097971 1170190678140 3021 4525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7225097971 1170190678140 4525 5505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7225097971 1170190678140 5505 6493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7225097971 1170190678140 6493 7461 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7225097971 1170190678140 7461 8425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7225097971 1170190678140 8425 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 7282534987 1179490206708 3045 NB :=
  (good_split (chkN_sound [] sk_nil 2 7282534987 1179490206708 3045 4521 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7282534987 1179490206708 4521 5499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7282534987 1179490206708 5499 6465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7282534987 1179490206708 6465 7453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7282534987 1179490206708 7453 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 2 7296894241 1181815088850 3051 NB :=
  (good_split (chkN_sound [] sk_nil 2 7296894241 1181815088850 3051 4519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7296894241 1181815088850 4519 5495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7296894241 1181815088850 5495 6459 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7296894241 1181815088850 6459 7423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7296894241 1181815088850 7423 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 2 7325612749 1186464853134 3063 NB :=
  (good_split (chkN_sound [] sk_nil 2 7325612749 1186464853134 3063 4507 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7325612749 1186464853134 4507 5481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7325612749 1186464853134 5481 6457 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7325612749 1186464853134 6457 7421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7325612749 1186464853134 7421 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 2 7426127527 1202739028128 3105 NB :=
  (good_split (chkN_sound [] sk_nil 2 7426127527 1202739028128 3105 4501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7426127527 1202739028128 4501 5499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7426127527 1202739028128 5499 6475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7426127527 1202739028128 6475 7473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7426127527 1202739028128 7473 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 2 7440486781 1205063910270 3111 NB :=
  (good_split (chkN_sound [] sk_nil 2 7440486781 1205063910270 3111 4491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7440486781 1205063910270 4491 5479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7440486781 1205063910270 5479 6453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7440486781 1205063910270 6453 7419 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7440486781 1205063910270 7419 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near84 : Good 2 7512283051 1216688320980 3141 NB :=
  (good_split (chkN_sound [] sk_nil 2 7512283051 1216688320980 3141 4489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7512283051 1216688320980 4489 5481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7512283051 1216688320980 5481 6469 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7512283051 1216688320980 6469 7457 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7512283051 1216688320980 7457 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 2 7541001559 1221338085264 3153 NB :=
  (good_split (chkN_sound [] sk_nil 2 7541001559 1221338085264 3153 4491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7541001559 1221338085264 4491 5499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7541001559 1221338085264 5499 6511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7541001559 1221338085264 6511 7479 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7541001559 1221338085264 7479 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near86 : Good 2 7584079321 1228312731690 3171 NB :=
  (good_split (chkN_sound [] sk_nil 2 7584079321 1228312731690 3171 4485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7584079321 1228312731690 4485 5461 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7584079321 1228312731690 5461 6429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7584079321 1228312731690 6429 7405 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7584079321 1228312731690 7405 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 2 7612797829 1232962495974 3183 NB :=
  (good_split (chkN_sound [] sk_nil 2 7612797829 1232962495974 3183 4491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7612797829 1232962495974 4491 5499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7612797829 1232962495974 5499 6475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7612797829 1232962495974 6475 7473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7612797829 1232962495974 7473 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 2 7627157083 1235287378116 3189 NB :=
  (good_split (chkN_sound [] sk_nil 2 7627157083 1235287378116 3189 4477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7627157083 1235287378116 4477 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7627157083 1235287378116 5451 6427 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7627157083 1235287378116 6427 7391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7627157083 1235287378116 7391 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 2 7641516337 1237612260258 3195 NB :=
  (good_split (chkN_sound [] sk_nil 2 7641516337 1237612260258 3195 4491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7641516337 1237612260258 4491 5481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7641516337 1237612260258 5481 6465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7641516337 1237612260258 6465 7461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7641516337 1237612260258 7461 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 2 7698953353 1246911788826 3219 NB :=
  (good_split (chkN_sound [] sk_nil 2 7698953353 1246911788826 3219 4483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7698953353 1246911788826 4483 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7698953353 1246911788826 5451 6415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7698953353 1246911788826 6415 7389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7698953353 1246911788826 7389 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 2 7785108877 1260861081678 3255 NB :=
  (good_split (chkN_sound [] sk_nil 2 7785108877 1260861081678 3255 4483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7785108877 1260861081678 4483 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7785108877 1260861081678 5451 6415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7785108877 1260861081678 6415 7389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7785108877 1260861081678 7389 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 2 7799468131 1263185963820 3261 NB :=
  (good_split (chkN_sound [] sk_nil 2 7799468131 1263185963820 3261 4465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7799468131 1263185963820 4465 5445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7799468131 1263185963820 5445 6397 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7799468131 1263185963820 6397 7385 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7799468131 1263185963820 7385 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 2 7828186639 1267835728104 3273 NB :=
  (good_split (chkN_sound [] sk_nil 2 7828186639 1267835728104 3273 4477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7828186639 1267835728104 4477 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7828186639 1267835728104 5451 6415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7828186639 1267835728104 6415 7391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7828186639 1267835728104 7391 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 2 7842545893 1270160610246 3279 NB :=
  (good_split (chkN_sound [] sk_nil 2 7842545893 1270160610246 3279 4491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7842545893 1270160610246 4491 5503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7842545893 1270160610246 5503 6479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7842545893 1270160610246 6479 7461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7842545893 1270160610246 7461 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 2 7914342163 1281785020956 3309 NB :=
  (good_split (chkN_sound [] sk_nil 2 7914342163 1281785020956 3309 4477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7914342163 1281785020956 4477 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7914342163 1281785020956 5451 6415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7914342163 1281785020956 6415 7391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7914342163 1281785020956 7391 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 2 7928701417 1284109903098 3315 NB :=
  (good_split (chkN_sound [] sk_nil 2 7928701417 1284109903098 3315 4483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7928701417 1284109903098 4483 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7928701417 1284109903098 5451 6415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7928701417 1284109903098 6415 7389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7928701417 1284109903098 7389 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 2 7943060671 1286434785240 3321 NB :=
  (good_split (chkN_sound [] sk_nil 2 7943060671 1286434785240 3321 4491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7943060671 1286434785240 4491 5479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7943060671 1286434785240 5479 6443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7943060671 1286434785240 6443 7419 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7943060671 1286434785240 7419 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 2 7986138433 1293409431666 3339 NB :=
  (good_split (chkN_sound [] sk_nil 2 7986138433 1293409431666 3339 4495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7986138433 1293409431666 4495 5483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7986138433 1293409431666 5483 6471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7986138433 1293409431666 6471 7461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7986138433 1293409431666 7461 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 8000497687 1295734313808 3345 NB :=
  (good_split (chkN_sound [] sk_nil 2 8000497687 1295734313808 3345 4489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8000497687 1295734313808 4489 5463 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8000497687 1295734313808 5463 6429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8000497687 1295734313808 6429 7395 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8000497687 1295734313808 7395 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 2 8014856941 1298059195950 3351 NB :=
  (good_split (chkN_sound [] sk_nil 2 8014856941 1298059195950 3351 4495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8014856941 1298059195950 4495 5483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8014856941 1298059195950 5483 6453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8014856941 1298059195950 6453 7429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8014856941 1298059195950 7429 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 2 8043575449 1302708960234 3363 NB :=
  (good_split (chkN_sound [] sk_nil 2 8043575449 1302708960234 3363 4495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8043575449 1302708960234 4495 5471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8043575449 1302708960234 5471 6447 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8043575449 1302708960234 6447 7435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8043575449 1302708960234 7435 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 8115371719 1314333370944 3393 NB :=
  (good_split (chkN_sound [] sk_nil 2 8115371719 1314333370944 3393 4513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8115371719 1314333370944 4513 5489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8115371719 1314333370944 5489 6465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8115371719 1314333370944 6465 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 2 8129730973 1316658253086 3399 NB :=
  (good_split (chkN_sound [] sk_nil 2 8129730973 1316658253086 3399 4507 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8129730973 1316658253086 4507 5499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8129730973 1316658253086 5499 6487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8129730973 1316658253086 6487 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 2 8144090227 1318983135228 3405 NB :=
  (good_split (chkN_sound [] sk_nil 2 8144090227 1318983135228 3405 4537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8144090227 1318983135228 4537 5549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8144090227 1318983135228 5549 6573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8144090227 1318983135228 6573 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 2 8201527243 1328282663796 3429 NB :=
  (good_split (chkN_sound [] sk_nil 2 8201527243 1328282663796 3429 4515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8201527243 1328282663796 4515 5503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8201527243 1328282663796 5503 6513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8201527243 1328282663796 6513 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 2 8287682767 1342231956648 3465 NB :=
  (good_split (chkN_sound [] sk_nil 2 8287682767 1342231956648 3465 4501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8287682767 1342231956648 4501 5477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8287682767 1342231956648 5477 6441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8287682767 1342231956648 6441 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 2 8302042021 1344556838790 3471 NB :=
  (good_split (chkN_sound [] sk_nil 2 8302042021 1344556838790 3471 4507 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8302042021 1344556838790 4507 5481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8302042021 1344556838790 5481 6457 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8302042021 1344556838790 6457 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 2 8330760529 1349206603074 3483 NB :=
  (good_split (chkN_sound [] sk_nil 2 8330760529 1349206603074 3483 4515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8330760529 1349206603074 4515 5499 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8330760529 1349206603074 5499 6471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8330760529 1349206603074 6471 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 2 8402556799 1360831013784 3513 NB :=
  (good_split (chkN_sound [] sk_nil 2 8402556799 1360831013784 3513 4513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8402556799 1360831013784 4513 5481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8402556799 1360831013784 5481 6453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8402556799 1360831013784 6453 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 2 8416916053 1363155895926 3519 NB :=
  (good_split (chkN_sound [] sk_nil 2 8416916053 1363155895926 3519 4507 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8416916053 1363155895926 4507 5481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8416916053 1363155895926 5481 6453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8416916053 1363155895926 6453 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 2 8445634561 1367805660210 3531 NB :=
  (good_split (chkN_sound [] sk_nil 2 8445634561 1367805660210 3531 4515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8445634561 1367805660210 4515 5491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8445634561 1367805660210 5491 6465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8445634561 1367805660210 6465 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 2 8488712323 1374780306636 3549 NB :=
  (good_split (chkN_sound [] sk_nil 2 8488712323 1374780306636 3549 4525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8488712323 1374780306636 4525 5501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8488712323 1374780306636 5501 6465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8488712323 1374780306636 6465 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 8517430831 1379430070920 3561 NB :=
  (good_split (chkN_sound [] sk_nil 2 8517430831 1379430070920 3561 4561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8517430831 1379430070920 4561 5525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8517430831 1379430070920 5525 6513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8517430831 1379430070920 6513 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 2 8546149339 1384079835204 3573 NB :=
  (good_split (chkN_sound [] sk_nil 2 8546149339 1384079835204 3573 4569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8546149339 1384079835204 4569 5569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8546149339 1384079835204 5569 6545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8546149339 1384079835204 6545 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 8589227101 1391054481630 3591 NB :=
  (good_split (chkN_sound [] sk_nil 2 8589227101 1391054481630 3591 4579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8589227101 1391054481630 4579 5567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8589227101 1391054481630 5567 6555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8589227101 1391054481630 6555 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 8632304863 1398029128056 3609 NB :=
  (good_split (chkN_sound [] sk_nil 2 8632304863 1398029128056 3609 4605 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8632304863 1398029128056 4605 5583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8632304863 1398029128056 5583 6559 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8632304863 1398029128056 6559 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 2 8689741879 1407328656624 3633 NB :=
  (good_split (chkN_sound [] sk_nil 2 8689741879 1407328656624 3633 4609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8689741879 1407328656624 4609 5585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8689741879 1407328656624 5585 6555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8689741879 1407328656624 6555 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 8718460387 1411978420908 3645 NB :=
  (good_split (chkN_sound [] sk_nil 2 8718460387 1411978420908 3645 4621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8718460387 1411978420908 4621 5589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8718460387 1411978420908 5589 6565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8718460387 1411978420908 6565 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 2 8732819641 1414303303050 3651 NB :=
  (good_split (chkN_sound [] sk_nil 2 8732819641 1414303303050 3651 4651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8732819641 1414303303050 4651 5625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8732819641 1414303303050 5625 6621 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8732819641 1414303303050 6621 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 2 8790256657 1423602831618 3675 NB :=
  (good_split (chkN_sound [] sk_nil 2 8790256657 1423602831618 3675 4651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8790256657 1423602831618 4651 5619 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8790256657 1423602831618 5619 6595 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8790256657 1423602831618 6595 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 2 8847693673 1432902360186 3699 NB :=
  (good_split (chkN_sound [] sk_nil 2 8847693673 1432902360186 3699 4675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8847693673 1432902360186 4675 5655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8847693673 1432902360186 5655 6639 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8847693673 1432902360186 6639 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 2 8919489943 1444526770896 3729 NB :=
  (good_split (chkN_sound [] sk_nil 2 8919489943 1444526770896 3729 4689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8919489943 1444526770896 4689 5665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8919489943 1444526770896 5665 6653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8919489943 1444526770896 6653 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 2 8933849197 1446851653038 3735 NB :=
  (good_split (chkN_sound [] sk_nil 2 8933849197 1446851653038 3735 4699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8933849197 1446851653038 4699 5663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 8933849197 1446851653038 5663 6651 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8933849197 1446851653038 6651 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near124 : Good 2 9005645467 1458476063748 3765 NB :=
  (good_split (chkN_sound [] sk_nil 2 9005645467 1458476063748 3765 4741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9005645467 1458476063748 4741 5717 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9005645467 1458476063748 5717 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 2 9091800991 1472425356600 3801 NB :=
  (good_split (chkN_sound [] sk_nil 2 9091800991 1472425356600 3801 4765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9091800991 1472425356600 4765 5741 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9091800991 1472425356600 5741 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 2 9120519499 1477075120884 3813 NB :=
  (good_split (chkN_sound [] sk_nil 2 9120519499 1477075120884 3813 4779 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9120519499 1477075120884 4779 5751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9120519499 1477075120884 5751 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 2 9149238007 1481724885168 3825 NB :=
  (good_split (chkN_sound [] sk_nil 2 9149238007 1481724885168 3825 4789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9149238007 1481724885168 4789 5751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9149238007 1481724885168 5751 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 2 9221034277 1493349295878 3855 NB :=
  (good_split (chkN_sound [] sk_nil 2 9221034277 1493349295878 3855 4843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9221034277 1493349295878 4843 5823 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9221034277 1493349295878 5823 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 2 9235393531 1495674178020 3861 NB :=
  (good_split (chkN_sound [] sk_nil 2 9235393531 1495674178020 3861 4815 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9235393531 1495674178020 4815 5779 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9235393531 1495674178020 5779 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 2 9307189801 1507298588730 3891 NB :=
  (good_split (chkN_sound [] sk_nil 2 9307189801 1507298588730 3891 4843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9307189801 1507298588730 4843 5795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9307189801 1507298588730 5795 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near131 : Good 2 9335908309 1511948353014 3903 NB :=
  (good_split (chkN_sound [] sk_nil 2 9335908309 1511948353014 3903 4879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9335908309 1511948353014 4879 5843 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9335908309 1511948353014 5843 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 2 9350267563 1514273235156 3909 NB :=
  (good_split (chkN_sound [] sk_nil 2 9350267563 1514273235156 3909 4873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9350267563 1514273235156 4873 5825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9350267563 1514273235156 5825 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 2 9407704579 1523572763724 3933 NB :=
  (good_split (chkN_sound [] sk_nil 2 9407704579 1523572763724 3933 4897 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9407704579 1523572763724 4897 5841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9407704579 1523572763724 5841 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 2 9422063833 1525897645866 3939 NB :=
  (good_split (chkN_sound [] sk_nil 2 9422063833 1525897645866 3939 4935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9422063833 1525897645866 4935 5913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9422063833 1525897645866 5913 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 9493860103 1537522056576 3969 NB :=
  (good_split (chkN_sound [] sk_nil 2 9493860103 1537522056576 3969 4945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9493860103 1537522056576 4945 5909 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9493860103 1537522056576 5909 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 9508219357 1539846938718 3975 NB :=
  (good_split (chkN_sound [] sk_nil 2 9508219357 1539846938718 3975 4953 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9508219357 1539846938718 4953 5929 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9508219357 1539846938718 5929 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 2 9522578611 1542171820860 3981 NB :=
  (good_split (chkN_sound [] sk_nil 2 9522578611 1542171820860 3981 4959 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9522578611 1542171820860 4959 5959 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9522578611 1542171820860 5959 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 2 9623093389 1558445995854 4023 NB :=
  (good_split (chkN_sound [] sk_nil 2 9623093389 1558445995854 4023 4975 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9623093389 1558445995854 4975 5927 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9623093389 1558445995854 5927 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 9637452643 1560770877996 4029 NB :=
  (good_split (chkN_sound [] sk_nil 2 9637452643 1560770877996 4029 4989 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9637452643 1560770877996 4989 5977 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9637452643 1560770877996 5977 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 2 9651811897 1563095760138 4035 NB :=
  (good_split (chkN_sound [] sk_nil 2 9651811897 1563095760138 4035 5001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9651811897 1563095760138 5001 6001 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9651811897 1563095760138 6001 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 2 9694889659 1570070406564 4053 NB :=
  (good_split (chkN_sound [] sk_nil 2 9694889659 1570070406564 4053 5001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9694889659 1570070406564 5001 5989 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9694889659 1570070406564 5989 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 2 9709248913 1572395288706 4059 NB :=
  (good_split (chkN_sound [] sk_nil 2 9709248913 1572395288706 4059 5011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9709248913 1572395288706 5011 5991 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9709248913 1572395288706 5991 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 9723608167 1574720170848 4065 NB :=
  (good_split (chkN_sound [] sk_nil 2 9723608167 1574720170848 4065 5029 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9723608167 1574720170848 5029 6009 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9723608167 1574720170848 6009 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 9795404437 1586344581558 4095 NB :=
  (good_split (chkN_sound [] sk_nil 2 9795404437 1586344581558 4095 5061 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9795404437 1586344581558 5061 6073 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9795404437 1586344581558 6073 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 9809763691 1588669463700 4101 NB :=
  (good_split (chkN_sound [] sk_nil 2 9809763691 1588669463700 4101 5065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9809763691 1588669463700 5065 6051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9809763691 1588669463700 6051 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 9838482199 1593319227984 4113 NB :=
  (good_split (chkN_sound [] sk_nil 2 9838482199 1593319227984 4113 5077 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9838482199 1593319227984 5077 6053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9838482199 1593319227984 6053 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 2 9852841453 1595644110126 4119 NB :=
  (good_split (chkN_sound [] sk_nil 2 9852841453 1595644110126 4119 5115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9852841453 1595644110126 5115 6135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9852841453 1595644110126 6135 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 2 9910278469 1604943638694 4143 NB :=
  (good_split (chkN_sound [] sk_nil 2 9910278469 1604943638694 4143 5107 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9910278469 1604943638694 5107 6093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9910278469 1604943638694 6093 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 2 9938996977 1609593402978 4155 NB :=
  (good_split (chkN_sound [] sk_nil 2 9938996977 1609593402978 4155 5143 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9938996977 1609593402978 5143 6131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9938996977 1609593402978 6131 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 2 9996433993 1618892931546 4179 NB :=
  (good_split (chkN_sound [] sk_nil 2 9996433993 1618892931546 4179 5121 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9996433993 1618892931546 5121 6097 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9996433993 1618892931546 6097 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 10010793247 1621217813688 4185 NB :=
  (good_split (chkN_sound [] sk_nil 2 10010793247 1621217813688 4185 5149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10010793247 1621217813688 5149 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 2 10025152501 1623542695830 4191 NB :=
  (good_split (chkN_sound [] sk_nil 2 10025152501 1623542695830 4191 5155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10025152501 1623542695830 5155 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 10053871009 1628192460114 4203 NB :=
  (good_split (chkN_sound [] sk_nil 2 10053871009 1628192460114 4203 5167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10053871009 1628192460114 5167 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 10096948771 1635167106540 4221 NB :=
  (good_split (chkN_sound [] sk_nil 2 10096948771 1635167106540 4221 5193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10096948771 1635167106540 5193 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 10125667279 1639816870824 4233 NB :=
  (good_split (chkN_sound [] sk_nil 2 10125667279 1639816870824 4233 5209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10125667279 1639816870824 5209 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 10154385787 1644466635108 4245 NB :=
  (good_split (chkN_sound [] sk_nil 2 10154385787 1644466635108 4245 5211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10154385787 1644466635108 5211 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 2 10197463549 1651441281534 4263 NB :=
  (good_split (chkN_sound [] sk_nil 2 10197463549 1651441281534 4263 5229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10197463549 1651441281534 5229 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 2 10211822803 1653766163676 4269 NB :=
  (good_split (chkN_sound [] sk_nil 2 10211822803 1653766163676 4269 5235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10211822803 1653766163676 5235 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 2 10226182057 1656091045818 4275 NB :=
  (good_split (chkN_sound [] sk_nil 2 10226182057 1656091045818 4275 5251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10226182057 1656091045818 5251 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 2 10312337581 1670040338670 4311 NB :=
  (good_split (chkN_sound [] sk_nil 2 10312337581 1670040338670 4311 5299 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10312337581 1670040338670 5299 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 2 10341056089 1674690102954 4323 NB :=
  (good_split (chkN_sound [] sk_nil 2 10341056089 1674690102954 4323 5313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10341056089 1674690102954 5313 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 2 10355415343 1677014985096 4329 NB :=
  (good_split (chkN_sound [] sk_nil 2 10355415343 1677014985096 4329 5305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10355415343 1677014985096 5305 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 2 10427211613 1688639395806 4359 NB :=
  (good_split (chkN_sound [] sk_nil 2 10427211613 1688639395806 4359 5325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10427211613 1688639395806 5325 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 2 10441570867 1690964277948 4365 NB :=
  (good_split (chkN_sound [] sk_nil 2 10441570867 1690964277948 4365 5341 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10441570867 1690964277948 5341 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 2 10455930121 1693289160090 4371 NB :=
  (good_split (chkN_sound [] sk_nil 2 10455930121 1693289160090 4371 5359 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10455930121 1693289160090 5359 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 2 10499007883 1700263806516 4389 NB :=
  (good_split (chkN_sound [] sk_nil 2 10499007883 1700263806516 4389 5365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10499007883 1700263806516 5365 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 2 10527726391 1704913570800 4401 NB :=
  (good_split (chkN_sound [] sk_nil 2 10527726391 1704913570800 4401 5421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10527726391 1704913570800 5421 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near168 : Good 2 10599522661 1716537981510 4431 NB :=
  (good_split (chkN_sound [] sk_nil 2 10599522661 1716537981510 4431 5439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10599522661 1716537981510 5439 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 2 10628241169 1721187745794 4443 NB :=
  (good_split (chkN_sound [] sk_nil 2 10628241169 1721187745794 4443 5431 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10628241169 1721187745794 5431 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 10642600423 1723512627936 4449 NB :=
  (good_split (chkN_sound [] sk_nil 2 10642600423 1723512627936 4449 5445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10642600423 1723512627936 5445 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 10728755947 1737461920788 4485 NB :=
  (good_split (chkN_sound [] sk_nil 2 10728755947 1737461920788 4485 5463 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10728755947 1737461920788 5463 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 10743115201 1739786802930 4491 NB :=
  (good_split (chkN_sound [] sk_nil 2 10743115201 1739786802930 4491 5481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10743115201 1739786802930 5481 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 2 10800552217 1749086331498 4515 NB :=
  (good_split (chkN_sound [] sk_nil 2 10800552217 1749086331498 4515 5503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10800552217 1749086331498 5503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 2 10814911471 1751411213640 4521 NB :=
  (good_split (chkN_sound [] sk_nil 2 10814911471 1751411213640 4521 5505 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10814911471 1751411213640 5505 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 2 10843629979 1756060977924 4533 NB :=
  (good_split (chkN_sound [] sk_nil 2 10843629979 1756060977924 4533 5523 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10843629979 1756060977924 5523 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 10915426249 1767685388634 4563 NB :=
  (good_split (chkN_sound [] sk_nil 2 10915426249 1767685388634 4563 5529 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10915426249 1767685388634 5529 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 2 10929785503 1770010270776 4569 NB :=
  (good_split (chkN_sound [] sk_nil 2 10929785503 1770010270776 4569 5541 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10929785503 1770010270776 5541 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 10944144757 1772335152918 4575 NB :=
  (good_split (chkN_sound [] sk_nil 2 10944144757 1772335152918 4575 5551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10944144757 1772335152918 5551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 11001581773 1781634681486 4599 NB :=
  (good_split (chkN_sound [] sk_nil 2 11001581773 1781634681486 4599 5575 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11001581773 1781634681486 5575 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 11015941027 1783959563628 4605 NB :=
  (good_split (chkN_sound [] sk_nil 2 11015941027 1783959563628 4605 5583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11015941027 1783959563628 5583 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 2 11059018789 1790934210054 4623 NB :=
  (good_split (chkN_sound [] sk_nil 2 11059018789 1790934210054 4623 5599 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11059018789 1790934210054 5599 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 11102096551 1797908856480 4641 NB :=
  (good_split (chkN_sound [] sk_nil 2 11102096551 1797908856480 4641 5625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11102096551 1797908856480 5625 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 2 11130815059 1802558620764 4653 NB :=
  (good_split (chkN_sound [] sk_nil 2 11130815059 1802558620764 4653 5625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11130815059 1802558620764 5625 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 2 11159533567 1807208385048 4665 NB :=
  (good_split (chkN_sound [] sk_nil 2 11159533567 1807208385048 4665 5649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11159533567 1807208385048 5649 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 2 11202611329 1814183031474 4683 NB :=
  (good_split (chkN_sound [] sk_nil 2 11202611329 1814183031474 4683 5661 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11202611329 1814183031474 5661 NB (by decide +kernel) rfl (by decide)))

private theorem near186 : Good 2 11216970583 1816507913616 4689 NB :=
  (chkN_sound [] sk_nil 2 11216970583 1816507913616 4689 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 11245689091 1821157677900 4701 NB :=
  (chkN_sound [] sk_nil 2 11245689091 1821157677900 4701 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 11303126107 1830457206468 4725 NB :=
  (chkN_sound [] sk_nil 2 11303126107 1830457206468 4725 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 11317485361 1832782088610 4731 NB :=
  (chkN_sound [] sk_nil 2 11317485361 1832782088610 4731 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 11360563123 1839756735036 4749 NB :=
  (chkN_sound [] sk_nil 2 11360563123 1839756735036 4749 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 11432359393 1851381145746 4779 NB :=
  (chkN_sound [] sk_nil 2 11432359393 1851381145746 4779 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 11461077901 1856030910030 4791 NB :=
  (chkN_sound [] sk_nil 2 11461077901 1856030910030 4791 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 11518514917 1865330438598 4815 NB :=
  (chkN_sound [] sk_nil 2 11518514917 1865330438598 4815 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 11561592679 1872305085024 4833 NB :=
  (chkN_sound [] sk_nil 2 11561592679 1872305085024 4833 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 11647748203 1886254377876 4869 NB :=
  (chkN_sound [] sk_nil 2 11647748203 1886254377876 4869 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 11705185219 1895553906444 4893 NB :=
  (chkN_sound [] sk_nil 2 11705185219 1895553906444 4893 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 11719544473 1897878788586 4899 NB :=
  (chkN_sound [] sk_nil 2 11719544473 1897878788586 4899 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 11733903727 1900203670728 4905 NB :=
  (chkN_sound [] sk_nil 2 11733903727 1900203670728 4905 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 11748262981 1902528552870 4911 NB :=
  (chkN_sound [] sk_nil 2 11748262981 1902528552870 4911 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 11805699997 1911828081438 4935 NB :=
  (chkN_sound [] sk_nil 2 11805699997 1911828081438 4935 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 11848777759 1918802727864 4953 NB :=
  (chkN_sound [] sk_nil 2 11848777759 1918802727864 4953 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 11863137013 1921127610006 4959 NB :=
  (chkN_sound [] sk_nil 2 11863137013 1921127610006 4959 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 12021088807 1946701313568 5025 NB :=
  (chkN_sound [] sk_nil 2 12021088807 1946701313568 5025 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 12035448061 1949026195710 5031 NB :=
  (chkN_sound [] sk_nil 2 12035448061 1949026195710 5031 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 12064166569 1953675959994 5043 NB :=
  (chkN_sound [] sk_nil 2 12064166569 1953675959994 5043 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 12107244331 1960650606420 5061 NB :=
  (chkN_sound [] sk_nil 2 12107244331 1960650606420 5061 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 12150322093 1967625252846 5079 NB :=
  (chkN_sound [] sk_nil 2 12150322093 1967625252846 5079 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 12207759109 1976924781414 5103 NB :=
  (chkN_sound [] sk_nil 2 12207759109 1976924781414 5103 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 12308273887 1993198956408 5145 NB :=
  (chkN_sound [] sk_nil 2 12308273887 1993198956408 5145 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 12437507173 2014122895686 5199 NB :=
  (chkN_sound [] sk_nil 2 12437507173 2014122895686 5199 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 12466225681 2018772659970 5211 NB :=
  (chkN_sound [] sk_nil 2 12466225681 2018772659970 5211 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 3 2393209 387480357 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 2393209 387480357 19 1739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4267091647, 691264956888, 1785), (2, 4281450901, 693589839030, 1791), (2, 4381965679, 709864014024, 1833), (2, 4425043441, 716838660450, 1851), (2, 4468121203, 723813306876, 1869), (2, 4482480457, 726138189018, 1875), (2, 4496839711, 728463071160, 1881), (2, 4568635981, 740087481870, 1911), (2, 4597354489, 744737246154, 1923), (2, 4611713743, 747062128296, 1929)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 2393209 387480357 1739 1929 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4626072997, 749387010438, 1935), (2, 4669150759, 756361656864, 1953), (2, 4769665537, 772635831858, 1995), (2, 4784024791, 774960714000, 2001), (2, 4812743299, 779610478284, 2013), (2, 4827102553, 781935360426, 2019), (2, 4898898823, 793559771136, 2049), (2, 4927617331, 798209535420, 2061), (2, 4970695093, 805184181846, 2079), (2, 4985054347, 807509063988, 2085)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 2393209 387480357 1929 2085 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4999413601, 809833946130, 2091), (2, 5114287633, 828433003266, 2139), (2, 5128646887, 830757885408, 2145), (2, 5171724649, 837732531834, 2163), (2, 5200443157, 842382296118, 2175), (2, 5214802411, 844707178260, 2181), (2, 5272239427, 854006706828, 2205), (2, 5315317189, 860981353254, 2223), (2, 5329676443, 863306235396, 2229), (2, 5387113459, 872605763964, 2253)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 3 2393209 387480357 2085 2253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5415831967, 877255528248, 2265), (2, 5430191221, 879580410390, 2271), (2, 5487628237, 888879938958, 2295), (2, 5573783761, 902829231810, 2331), (2, 5602502269, 907478996094, 2343), (2, 5616861523, 909803878236, 2349), (2, 5674298539, 919103406804, 2373), (2, 5688657793, 921428288946, 2379), (2, 5703017047, 923753171088, 2385), (2, 5717376301, 926078053230, 2391)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))) 3 2393209 387480357 2253 2391 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5789172571, 937702463940, 2421), (2, 5832250333, 944677110366, 2439), (2, 5889687349, 953976638934, 2463), (2, 5904046603, 956301521076, 2469), (2, 5918405857, 958626403218, 2475), (2, 5932765111, 960951285360, 2481), (2, 5990202127, 970250813928, 2505), (2, 6076357651, 984200106780, 2541), (2, 6105076159, 988849871064, 2553), (2, 6119435413, 991174753206, 2559)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))))))))) 3 2393209 387480357 2391 2559 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6176872429, 1000474281774, 2583), (2, 6205590937, 1005124046058, 2595), (2, 6334824223, 1026047985336, 2649), (2, 6392261239, 1035347513904, 2673), (2, 6420979747, 1039997278188, 2685), (2, 6435339001, 1042322160330, 2691), (2, 6478416763, 1049296806756, 2709), (2, 6492776017, 1051621688898, 2715), (2, 6535853779, 1058596335324, 2733), (2, 6578931541, 1065570981750, 2751)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil)))))))))) 3 2393209 387480357 2559 2751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6622009303, 1072545628176, 2769), (2, 6636368557, 1074870510318, 2775), (2, 6679446319, 1081845156744, 2793), (2, 6693805573, 1084170038886, 2799), (2, 6708164827, 1086494921028, 2805), (2, 6722524081, 1088819803170, 2811), (2, 6794320351, 1100444213880, 2841), (2, 6823038859, 1105093978164, 2853), (2, 6837398113, 1107418860306, 2859), (2, 6894835129, 1116718388874, 2883)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil)))))))))) 3 2393209 387480357 2751 2883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6909194383, 1119043271016, 2889), (2, 6980990653, 1130667681726, 2919), (2, 7009709161, 1135317446010, 2931), (2, 7038427669, 1139967210294, 2943), (2, 7110223939, 1151591621004, 2973), (2, 7182020209, 1163216031714, 3003), (2, 7196379463, 1165540913856, 3009), (2, 7210738717, 1167865795998, 3015), (2, 7225097971, 1170190678140, 3021), (2, 7282534987, 1179490206708, 3045)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil)))))))))) 3 2393209 387480357 2883 3045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7296894241, 1181815088850, 3051), (2, 7325612749, 1186464853134, 3063), (2, 7426127527, 1202739028128, 3105), (2, 7440486781, 1205063910270, 3111), (2, 7512283051, 1216688320980, 3141), (2, 7541001559, 1221338085264, 3153), (2, 7584079321, 1228312731690, 3171), (2, 7612797829, 1232962495974, 3183), (2, 7627157083, 1235287378116, 3189), (2, 7641516337, 1237612260258, 3195)] (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil)))))))))) 3 2393209 387480357 3045 3195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7698953353, 1246911788826, 3219), (2, 7785108877, 1260861081678, 3255), (2, 7799468131, 1263185963820, 3261), (2, 7828186639, 1267835728104, 3273), (2, 7842545893, 1270160610246, 3279), (2, 7914342163, 1281785020956, 3309), (2, 7928701417, 1284109903098, 3315), (2, 7943060671, 1286434785240, 3321), (2, 7986138433, 1293409431666, 3339), (2, 8000497687, 1295734313808, 3345)] (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil)))))))))) 3 2393209 387480357 3195 3345 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8014856941, 1298059195950, 3351), (2, 8043575449, 1302708960234, 3363), (2, 8115371719, 1314333370944, 3393), (2, 8129730973, 1316658253086, 3399), (2, 8144090227, 1318983135228, 3405), (2, 8201527243, 1328282663796, 3429), (2, 8287682767, 1342231956648, 3465), (2, 8302042021, 1344556838790, 3471), (2, 8330760529, 1349206603074, 3483), (2, 8402556799, 1360831013784, 3513)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 sk_nil)))))))))) 3 2393209 387480357 3345 3513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8416916053, 1363155895926, 3519), (2, 8445634561, 1367805660210, 3531), (2, 8488712323, 1374780306636, 3549), (2, 8517430831, 1379430070920, 3561), (2, 8546149339, 1384079835204, 3573), (2, 8589227101, 1391054481630, 3591), (2, 8632304863, 1398029128056, 3609), (2, 8689741879, 1407328656624, 3633), (2, 8718460387, 1411978420908, 3645), (2, 8732819641, 1414303303050, 3651)] (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 sk_nil)))))))))) 3 2393209 387480357 3513 3651 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8790256657, 1423602831618, 3675), (2, 8847693673, 1432902360186, 3699), (2, 8919489943, 1444526770896, 3729), (2, 8933849197, 1446851653038, 3735), (2, 9005645467, 1458476063748, 3765), (2, 9091800991, 1472425356600, 3801), (2, 9120519499, 1477075120884, 3813), (2, 9149238007, 1481724885168, 3825), (2, 9221034277, 1493349295878, 3855), (2, 9235393531, 1495674178020, 3861)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil)))))))))) 3 2393209 387480357 3651 3861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9307189801, 1507298588730, 3891), (2, 9335908309, 1511948353014, 3903), (2, 9350267563, 1514273235156, 3909), (2, 9407704579, 1523572763724, 3933), (2, 9422063833, 1525897645866, 3939), (2, 9493860103, 1537522056576, 3969), (2, 9508219357, 1539846938718, 3975), (2, 9522578611, 1542171820860, 3981), (2, 9623093389, 1558445995854, 4023), (2, 9637452643, 1560770877996, 4029)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 sk_nil)))))))))) 3 2393209 387480357 3861 4029 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9651811897, 1563095760138, 4035), (2, 9694889659, 1570070406564, 4053), (2, 9709248913, 1572395288706, 4059), (2, 9723608167, 1574720170848, 4065), (2, 9795404437, 1586344581558, 4095), (2, 9809763691, 1588669463700, 4101), (2, 9838482199, 1593319227984, 4113), (2, 9852841453, 1595644110126, 4119), (2, 9910278469, 1604943638694, 4143), (2, 9938996977, 1609593402978, 4155)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil)))))))))) 3 2393209 387480357 4029 4155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9996433993, 1618892931546, 4179), (2, 10010793247, 1621217813688, 4185), (2, 10025152501, 1623542695830, 4191), (2, 10053871009, 1628192460114, 4203), (2, 10096948771, 1635167106540, 4221), (2, 10125667279, 1639816870824, 4233), (2, 10154385787, 1644466635108, 4245), (2, 10197463549, 1651441281534, 4263), (2, 10211822803, 1653766163676, 4269), (2, 10226182057, 1656091045818, 4275)] (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 sk_nil)))))))))) 3 2393209 387480357 4155 4275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10312337581, 1670040338670, 4311), (2, 10341056089, 1674690102954, 4323), (2, 10355415343, 1677014985096, 4329), (2, 10427211613, 1688639395806, 4359), (2, 10441570867, 1690964277948, 4365), (2, 10455930121, 1693289160090, 4371), (2, 10499007883, 1700263806516, 4389), (2, 10527726391, 1704913570800, 4401), (2, 10599522661, 1716537981510, 4431), (2, 10628241169, 1721187745794, 4443)] (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 sk_nil)))))))))) 3 2393209 387480357 4275 4443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10642600423, 1723512627936, 4449), (2, 10728755947, 1737461920788, 4485), (2, 10743115201, 1739786802930, 4491), (2, 10800552217, 1749086331498, 4515), (2, 10814911471, 1751411213640, 4521), (2, 10843629979, 1756060977924, 4533), (2, 10915426249, 1767685388634, 4563), (2, 10929785503, 1770010270776, 4569), (2, 10944144757, 1772335152918, 4575), (2, 11001581773, 1781634681486, 4599)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 sk_nil)))))))))) 3 2393209 387480357 4443 4599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 11015941027, 1783959563628, 4605), (2, 11059018789, 1790934210054, 4623), (2, 11102096551, 1797908856480, 4641), (2, 11130815059, 1802558620764, 4653), (2, 11159533567, 1807208385048, 4665), (2, 11202611329, 1814183031474, 4683), (2, 11216970583, 1816507913616, 4689), (2, 11245689091, 1821157677900, 4701), (2, 11303126107, 1830457206468, 4725), (2, 11317485361, 1832782088610, 4731)] (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))))))) 3 2393209 387480357 4599 4731 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 11360563123, 1839756735036, 4749), (2, 11432359393, 1851381145746, 4779), (2, 11461077901, 1856030910030, 4791), (2, 11518514917, 1865330438598, 4815), (2, 11561592679, 1872305085024, 4833), (2, 11647748203, 1886254377876, 4869), (2, 11705185219, 1895553906444, 4893), (2, 11719544473, 1897878788586, 4899), (2, 11733903727, 1900203670728, 4905), (2, 11748262981, 1902528552870, 4911)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 sk_nil)))))))))) 3 2393209 387480357 4731 4911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 11805699997, 1911828081438, 4935), (2, 11848777759, 1918802727864, 4953), (2, 11863137013, 1921127610006, 4959)] (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil))) 3 2393209 387480357 4911 4989 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12021088807, 1946701313568, 5025), (2, 12035448061, 1949026195710, 5031), (2, 12064166569, 1953675959994, 5043), (2, 12107244331, 1960650606420, 5061), (2, 12150322093, 1967625252846, 5079), (2, 12207759109, 1976924781414, 5103)] (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 sk_nil)))))) 3 2393209 387480357 4989 5107 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12308273887, 1993198956408, 5145), (2, 12437507173, 2014122895686, 5199), (2, 12466225681, 2018772659970, 5211)] (sk_cons near209 (sk_cons near210 (sk_cons near211 sk_nil))) 3 2393209 387480357 5107 5213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2393209 387480357 5213 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 3 691637401 112004541891 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 691637401 112004541891 19 1739 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 691637401 112004541891 1739 NB (by decide +kernel) rfl (by decide)))

private theorem near214 : Good 2 155263342507 25109418792348 69 NB :=
  (chkN_sound [] sk_nil 2 155263342507 25109418792348 69 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 11681828501161 1888006739489343 73 NB :=
  (chkN_sound [] sk_nil 2 11681828501161 1888006739489343 73 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 169167522433 27324955744614 75 NB :=
  (chkN_sound [] sk_nil 2 169167522433 27324955744614 75 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 18355834865641 2958111087433821 91 NB :=
  (chkN_sound [] sk_nil 2 18355834865641 2958111087433821 91 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 252592601989 40618177458210 111 NB :=
  (chkN_sound [] sk_nil 2 252592601989 40618177458210 111 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 294305141767 47264788315008 129 NB :=
  (chkN_sound [] sk_nil 2 294305141767 47264788315008 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 3 2317363321 369256158711 25 NB :=
  (good_split (chkN_sound [(2, 155263342507, 25109418792348, 69), (2, 11681828501161, 1888006739489343, 73), (2, 169167522433, 27324955744614, 75), (2, 18355834865641, 2958111087433821, 91), (2, 252592601989, 40618177458210, 111), (2, 294305141767, 47264788315008, 129)] (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 sk_nil)))))) 3 2317363321 369256158711 25 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2317363321 369256158711 129 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 3 1225885196809 195336538249743 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 1225885196809 195336538249743 25 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1225885196809 195336538249743 171 NB (by decide +kernel) rfl (by decide)))

private theorem near222 : Good 2 9845606848441 1593046783855593 43 NB :=
  (chkN_sound [] sk_nil 2 9845606848441 1593046783855593 43 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 251850740323 40681403650404 45 NB :=
  (chkN_sound [] sk_nil 2 251850740323 40681403650404 45 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 462702522919 73966188455280 81 NB :=
  (chkN_sound [] sk_nil 2 462702522919 73966188455280 81 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 46393249165081 7406789196440601 91 NB :=
  (chkN_sound [] sk_nil 2 46393249165081 7406789196440601 91 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 59747195396161 9525920495684373 103 NB :=
  (chkN_sound [] sk_nil 2 59747195396161 9525920495684373 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near227 : Good 3 5856993961 924577355691 31 NB :=
  (good_split (chkN_sound [(2, 9845606848441, 1593046783855593, 43), (2, 251850740323, 40681403650404, 45), (2, 462702522919, 73966188455280, 81), (2, 46393249165081, 7406789196440601, 91), (2, 59747195396161, 9525920495684373, 103)] (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 sk_nil))))) 3 5856993961 924577355691 31 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5856993961 924577355691 115 NB (by decide +kernel) rfl (by decide)))

private theorem near228 : Good 2 9498307 1534775616 39 NB :=
  (chkN_sound [] sk_nil 2 9498307 1534775616 39 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 13003182283 2102642593920 39 NB :=
  (chkN_sound [] sk_nil 2 13003182283 2102642593920 39 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 481117744471 77797816363872 39 NB :=
  (chkN_sound [] sk_nil 2 481117744471 77797816363872 39 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 11038573 1777108608 45 NB :=
  (chkN_sound [] sk_nil 2 11038573 1777108608 45 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 20410321477 3287650924800 45 NB :=
  (chkN_sound [] sk_nil 2 20410321477 3287650924800 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 877643823511 141369030155232 45 NB :=
  (chkN_sound [] sk_nil 2 877643823511 141369030155232 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 567074599 91157593824 49 NB :=
  (chkN_sound [] sk_nil 2 567074599 91157593824 49 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 2025573267991 324815912875872 55 NB :=
  (chkN_sound [] sk_nil 2 2025573267991 324815912875872 55 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 893610991 143016854112 61 NB :=
  (chkN_sound [] sk_nil 2 893610991 143016854112 61 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 3110659859671 497844092493792 61 NB :=
  (chkN_sound [] sk_nil 2 3110659859671 497844092493792 61 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 9998914243591 1593316845042912 81 NB :=
  (chkN_sound [] sk_nil 2 9998914243591 1593316845042912 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 3 256711 40388832 33 NB :=
  (good_split (chkN_sound [(2, 9498307, 1534775616, 39), (2, 13003182283, 2102642593920, 39), (2, 481117744471, 77797816363872, 39), (2, 11038573, 1777108608, 45), (2, 20410321477, 3287650924800, 45), (2, 877643823511, 141369030155232, 45), (2, 567074599, 91157593824, 49), (2, 2025573267991, 324815912875872, 55), (2, 893610991, 143016854112, 61), (2, 3110659859671, 497844092493792, 61)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 sk_nil)))))))))) 3 256711 40388832 33 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9998914243591, 1593316845042912, 81)] (sk_cons near238 sk_nil) 3 256711 40388832 61 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 256711 40388832 81 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 2 282964063837 45770126382090 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 282964063837 45770126382090 39 1279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 282964063837 45770126382090 1279 NB (by decide +kernel) rfl (by decide)))

private theorem near241 : Good 2 16893719378809 2718504611694135 49 NB :=
  (chkN_sound [] sk_nil 2 16893719378809 2718504611694135 49 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 26621565032881 4265053092604755 61 NB :=
  (chkN_sound [] sk_nil 2 26621565032881 4265053092604755 61 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 512394385867 81904436683740 69 NB :=
  (chkN_sound [] sk_nil 2 512394385867 81904436683740 69 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 38551941778441 6158490952411215 73 NB :=
  (chkN_sound [] sk_nil 2 38551941778441 6158490952411215 73 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 558280450273 89131298744070 75 NB :=
  (chkN_sound [] sk_nil 2 558280450273 89131298744070 75 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 604166514679 96358160804400 81 NB :=
  (chkN_sound [] sk_nil 2 604166514679 96358160804400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 3 7647677401 1204477010055 33 NB :=
  (good_split (chkN_sound [(2, 282964063837, 45770126382090, 39), (2, 16893719378809, 2718504611694135, 49), (2, 26621565032881, 4265053092604755, 61), (2, 512394385867, 81904436683740, 69), (2, 38551941778441, 6158490952411215, 73), (2, 558280450273, 89131298744070, 75), (2, 604166514679, 96358160804400, 81)] (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 sk_nil))))))) 3 7647677401 1204477010055 33 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7647677401 1204477010055 95 NB (by decide +kernel) rfl (by decide)))

private theorem near248 : Good 2 2417619706957 385718896540098 55 NB :=
  (chkN_sound [] sk_nil 2 2417619706957 385718896540098 55 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 1066567957 169832514258 61 NB :=
  (chkN_sound [] sk_nil 2 1066567957 169832514258 61 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 3712723058317 591189859836378 61 NB :=
  (chkN_sound [] sk_nil 2 3712723058317 591189859836378 61 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 20528599 3261398184 69 NB :=
  (chkN_sound [] sk_nil 2 20528599 3261398184 69 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 92152880911 14643677846160 69 NB :=
  (chkN_sound [] sk_nil 2 92152880911 14643677846160 69 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 6174243021037 981126463654458 69 NB :=
  (chkN_sound [] sk_nil 2 6174243021037 981126463654458 69 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 1544547277 245228366394 73 NB :=
  (chkN_sound [] sk_nil 2 1544547277 245228366394 73 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 7786062823357 1236199648237290 73 NB :=
  (chkN_sound [] sk_nil 2 7786062823357 1236199648237290 73 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 8701135847677 1380946063204818 75 NB :=
  (chkN_sound [] sk_nil 2 8701135847677 1380946063204818 75 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 24205363 3836939040 81 NB :=
  (chkN_sound [] sk_nil 2 24205363 3836939040 81 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 151065670483 23950173487680 81 NB :=
  (chkN_sound [] sk_nil 2 151065670483 23950173487680 81 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 11934187968157 1892063753488458 81 NB :=
  (chkN_sound [] sk_nil 2 11934187968157 1892063753488458 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 3 306397 47961738 39 NB :=
  (good_split (chkN_sound [(2, 2417619706957, 385718896540098, 55), (2, 1066567957, 169832514258, 61), (2, 3712723058317, 591189859836378, 61), (2, 20528599, 3261398184, 69), (2, 92152880911, 14643677846160, 69), (2, 6174243021037, 981126463654458, 69), (2, 1544547277, 245228366394, 73), (2, 7786062823357, 1236199648237290, 73), (2, 8701135847677, 1380946063204818, 75), (2, 24205363, 3836939040, 81), (2, 151065670483, 23950173487680, 81), (2, 11934187968157, 1892063753488458, 81)] (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil)))))))))))) 3 306397 47961738 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306397 47961738 81 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 3 419457493 65707581060 39 NB :=
  (chkN_sound [] sk_nil 3 419457493 65707581060 39 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 3 15519927241 2431181761371 39 NB :=
  (chkN_sound [] sk_nil 3 15519927241 2431181761371 39 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 70172539801 11119170402549 73 NB :=
  (chkN_sound [] sk_nil 2 70172539801 11119170402549 73 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 1016186353 160926776802 75 NB :=
  (chkN_sound [] sk_nil 2 1016186353 160926776802 75 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 395313766485001 62615001760576353 75 NB :=
  (chkN_sound [] sk_nil 2 395313766485001 62615001760576353 75 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 1099708519 173974893840 81 NB :=
  (chkN_sound [] sk_nil 2 1099708519 173974893840 81 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 6863280867079 1085951287349280 81 NB :=
  (chkN_sound [] sk_nil 2 6863280867079 1085951287349280 81 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 13920361 2174686173 43 NB :=
  (chkN_sound [(2, 70172539801, 11119170402549, 73), (2, 1016186353, 160926776802, 75), (2, 395313766485001, 62615001760576353, 75), (2, 1099708519, 173974893840, 81), (2, 6863280867079, 1085951287349280, 81)] (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))))) 3 13920361 2174686173 43 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 3 356083 55534644 45 NB :=
  (chkN_sound [] sk_nil 3 356083 55534644 45 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 3 18292729 2848674807 49 NB :=
  (chkN_sound [] sk_nil 3 18292729 2848674807 49 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 3 40408638361 6292783231911 49 NB :=
  (chkN_sound [] sk_nil 3 40408638361 6292783231911 49 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 3 65341073161 10150497277371 55 NB :=
  (chkN_sound [] sk_nil 3 65341073161 10150497277371 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 4 8281 1262151 17 NB :=
  (good_split (chkN_sound [(3, 2393209, 387480357, 19), (3, 691637401, 112004541891, 19), (3, 2317363321, 369256158711, 25), (3, 1225885196809, 195336538249743, 25), (3, 5856993961, 924577355691, 31), (3, 256711, 40388832, 33), (3, 7647677401, 1204477010055, 33), (3, 306397, 47961738, 39), (3, 419457493, 65707581060, 39), (3, 15519927241, 2431181761371, 39)] (sk_cons near212 (sk_cons near213 (sk_cons near220 (sk_cons near221 (sk_cons near227 (sk_cons near239 (sk_cons near247 (sk_cons near260 (sk_cons near261 (sk_cons near262 sk_nil)))))))))) 4 8281 1262151 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 13920361, 2174686173, 43), (3, 356083, 55534644, 45), (3, 18292729, 2848674807, 49), (3, 40408638361, 6292783231911, 49), (3, 65341073161, 10150497277371, 55)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 sk_nil))))) 4 8281 1262151 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 3 404452321 65513823639 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 404452321 65513823639 19 1739 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 404452321 65513823639 1739 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 2 112047287807 18135592143768 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 112047287807 18135592143768 61 1505 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112047287807 18135592143768 1505 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 2 1963483067 317539314576 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 1963483067 317539314576 63 1093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1963483067 317539314576 1093 NB (by decide +kernel) rfl (by decide)))

private theorem near277 : Good 2 7306120492307 1181881328851872 63 NB :=
  (chkN_sound [] sk_nil 2 7306120492307 1181881328851872 63 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 2156612549 348268925664 69 NB :=
  (chkN_sound [] sk_nil 2 2156612549 348268925664 69 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 9681033732461 1563727476231360 69 NB :=
  (chkN_sound [] sk_nil 2 9681033732461 1563727476231360 69 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 2349742031 378998536752 75 NB :=
  (chkN_sound [] sk_nil 2 2349742031 378998536752 75 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 15870061112633 2557523098817280 81 NB :=
  (chkN_sound [] sk_nil 2 15870061112633 2557523098817280 81 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 1253734827898007 202044329928166968 81 NB :=
  (chkN_sound [] sk_nil 2 1253734827898007 202044329928166968 81 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 221744833583 35712929686104 85 NB :=
  (chkN_sound [] sk_nil 2 221744833583 35712929686104 85 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 1527600158553287 246026802822125688 85 NB :=
  (chkN_sound [] sk_nil 2 1527600158553287 246026802822125688 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near285 : Good 3 32188247 5121601848 25 NB :=
  (good_split (chkN_sound [(2, 112047287807, 18135592143768, 61), (2, 1963483067, 317539314576, 63), (2, 7306120492307, 1181881328851872, 63), (2, 2156612549, 348268925664, 69), (2, 9681033732461, 1563727476231360, 69), (2, 2349742031, 378998536752, 75), (2, 15870061112633, 2557523098817280, 81), (2, 1253734827898007, 202044329928166968, 81), (2, 221744833583, 35712929686104, 85), (2, 1527600158553287, 246026802822125688, 85)] (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 sk_nil)))))))))) 3 32188247 5121601848 25 85 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 32188247 5121601848 85 155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32188247 5121601848 155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 2 1140848038421 184582530601920 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 1140848038421 184582530601920 69 1381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1140848038421 184582530601920 1381 NB (by decide +kernel) rfl (by decide)))

private theorem near287 : Good 2 1243013534399 200869224478560 75 NB :=
  (chkN_sound [] sk_nil 2 1243013534399 200869224478560 75 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 173698370745263 27966967835170320 103 NB :=
  (chkN_sound [] sk_nil 2 173698370745263 27966967835170320 103 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 1856006510267 298589387738400 111 NB :=
  (chkN_sound [] sk_nil 2 1856006510267 298589387738400 111 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 2162502998201 347449469368320 129 NB :=
  (chkN_sound [] sk_nil 2 2162502998201 347449469368320 129 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 292210346079743 46940966201455920 133 NB :=
  (chkN_sound [] sk_nil 2 292210346079743 46940966201455920 133 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 2571164982113 412596244874880 153 NB :=
  (chkN_sound [] sk_nil 2 2571164982113 412596244874880 153 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 2673330478091 428882938751520 159 NB :=
  (chkN_sound [] sk_nil 2 2673330478091 428882938751520 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 3 17027582663 2714448979440 25 NB :=
  (good_split (chkN_sound [(2, 1140848038421, 184582530601920, 69), (2, 1243013534399, 200869224478560, 75), (2, 173698370745263, 27966967835170320, 103), (2, 1856006510267, 298589387738400, 111), (2, 2162502998201, 347449469368320, 129), (2, 292210346079743, 46940966201455920, 133), (2, 2571164982113, 412596244874880, 153), (2, 2673330478091, 428882938751520, 159)] (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil)))))))) 3 17027582663 2714448979440 25 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17027582663 2714448979440 159 NB (by decide +kernel) rfl (by decide)))

private theorem near295 : Good 2 28589311291177 4620007954612578 75 NB :=
  (chkN_sound [] sk_nil 2 28589311291177 4620007954612578 75 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 39555074526149 6368119072574094 103 NB :=
  (chkN_sound [] sk_nil 2 39555074526149 6368119072574094 103 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 42688149736141 6867579391991670 111 NB :=
  (chkN_sound [] sk_nil 2 42688149736141 6867579391991670 111 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 44254687341137 7117309551700458 115 NB :=
  (chkN_sound [] sk_nil 2 44254687341137 7117309551700458 115 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 49737568958623 7991365110681216 129 NB :=
  (chkN_sound [] sk_nil 2 49737568958623 7991365110681216 129 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 51304106563619 8241095270390004 133 NB :=
  (chkN_sound [] sk_nil 2 51304106563619 8241095270390004 133 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 58353525786101 9364880989079550 151 NB :=
  (chkN_sound [] sk_nil 2 58353525786101 9364880989079550 151 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 59136794588599 9489746068933944 153 NB :=
  (chkN_sound [] sk_nil 2 59136794588599 9489746068933944 153 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 63836407403587 10238936548060308 165 NB :=
  (chkN_sound [] sk_nil 2 63836407403587 10238936548060308 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 391634401249 62432539927197 25 NB :=
  (good_split (chkN_sound [(2, 28589311291177, 4620007954612578, 75), (2, 39555074526149, 6368119072574094, 103), (2, 42688149736141, 6867579391991670, 111), (2, 44254687341137, 7117309551700458, 115), (2, 49737568958623, 7991365110681216, 129), (2, 51304106563619, 8241095270390004, 133), (2, 58353525786101, 9364880989079550, 151), (2, 59136794588599, 9489746068933944, 153), (2, 63836407403587, 10238936548060308, 165)] (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 sk_nil))))))))) 3 391634401249 62432539927197 25 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 391634401249 62432539927197 169 NB (by decide +kernel) rfl (by decide)))

private theorem near305 : Good 2 68223689261 11030649980130 43 NB :=
  (chkN_sound [] sk_nil 2 68223689261 11030649980130 43 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 1745162783 281688101640 45 NB :=
  (chkN_sound [] sk_nil 2 1745162783 281688101640 45 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 89652664829 14449319213670 49 NB :=
  (chkN_sound [] sk_nil 2 89652664829 14449319213670 49 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 320236599562061 51486317419530510 55 NB :=
  (chkN_sound [] sk_nil 2 320236599562061 51486317419530510 55 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 141277015061 22669490179710 61 NB :=
  (chkN_sound [] sk_nil 2 141277015061 22669490179710 61 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 491785289427341 78912879435709110 61 NB :=
  (chkN_sound [] sk_nil 2 491785289427341 78912879435709110 61 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 2475696041 396924143220 63 NB :=
  (chkN_sound [] sk_nil 2 2475696041 396924143220 63 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 9212064968561 1477351661064840 63 NB :=
  (chkN_sound [] sk_nil 2 9212064968561 1477351661064840 63 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 561935963082221 90118457726957550 63 NB :=
  (chkN_sound [] sk_nil 2 561935963082221 90118457726957550 63 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 2719207127 435336157080 69 NB :=
  (chkN_sound [] sk_nil 2 2719207127 435336157080 69 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 12206520793103 1954659345289200 69 NB :=
  (chkN_sound [] sk_nil 2 12206520793103 1954659345289200 69 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 817836893137901 130962182536378710 69 NB :=
  (chkN_sound [] sk_nil 2 817836893137901 130962182536378710 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 3 40585181 6402002310 31 NB :=
  (good_split (chkN_sound [(2, 68223689261, 11030649980130, 43), (2, 1745162783, 281688101640, 45), (2, 89652664829, 14449319213670, 49), (2, 320236599562061, 51486317419530510, 55), (2, 141277015061, 22669490179710, 61), (2, 491785289427341, 78912879435709110, 61), (2, 2475696041, 396924143220, 63), (2, 9212064968561, 1477351661064840, 63), (2, 561935963082221, 90118457726957550, 63), (2, 2719207127, 435336157080, 69), (2, 12206520793103, 1954659345289200, 69), (2, 817836893137901, 130962182536378710, 69)] (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil)))))))))))) 3 40585181 6402002310 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40585181 6402002310 69 NB (by decide +kernel) rfl (by decide)))

private theorem near318 : Good 2 1467681900503 237181381580880 45 NB :=
  (chkN_sound [] sk_nil 2 1467681900503 237181381580880 45 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 2286853193807 366553044261360 69 NB :=
  (chkN_sound [] sk_nil 2 2286853193807 366553044261360 69 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 2491646017133 398895959931480 75 NB :=
  (chkN_sound [] sk_nil 2 2491646017133 398895959931480 75 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 2696438840459 431238875601600 81 NB :=
  (chkN_sound [] sk_nil 2 2696438840459 431238875601600 81 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 235136293315469 37587858494624460 85 NB :=
  (chkN_sound [] sk_nil 2 235136293315469 37587858494624460 85 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 270360658927541 43183182905555220 91 NB :=
  (chkN_sound [] sk_nil 2 270360658927541 43183182905555220 91 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 348181931791421 55538176691541060 103 NB :=
  (chkN_sound [] sk_nil 2 348181931791421 55538176691541060 103 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 3720402957089 592953453952200 111 NB :=
  (chkN_sound [] sk_nil 2 3720402957089 592953453952200 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near326 : Good 3 34132137221 5390485945020 31 NB :=
  (good_split (chkN_sound [(2, 1467681900503, 237181381580880, 45), (2, 2286853193807, 366553044261360, 69), (2, 2491646017133, 398895959931480, 75), (2, 2696438840459, 431238875601600, 81), (2, 235136293315469, 37587858494624460, 85), (2, 270360658927541, 43183182905555220, 91), (2, 348181931791421, 55538176691541060, 103), (2, 3720402957089, 592953453952200, 111)] (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 sk_nil)))))))) 3 34132137221 5390485945020 31 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34132137221 5390485945020 111 NB (by decide +kernel) rfl (by decide)))

private theorem near327 : Good 2 60379750743949 9692106959950734 63 NB :=
  (chkN_sound [] sk_nil 2 60379750743949 9692106959950734 63 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 66318742620403 10630052794784676 69 NB :=
  (chkN_sound [] sk_nil 2 66318742620403 10630052794784676 69 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 72257734496857 11567998629618618 75 NB :=
  (chkN_sound [] sk_nil 2 72257734496857 11567998629618618 75 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 78196726373311 12505944464452560 81 NB :=
  (chkN_sound [] sk_nil 2 78196726373311 12505944464452560 81 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 99973029920309 15945079192177014 103 NB :=
  (chkN_sound [] sk_nil 2 99973029920309 15945079192177014 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 989831979409 156324305805657 31 NB :=
  (good_split (chkN_sound [(2, 60379750743949, 9692106959950734, 63), (2, 66318742620403, 10630052794784676, 69), (2, 72257734496857, 11567998629618618, 75), (2, 78196726373311, 12505944464452560, 81), (2, 99973029920309, 15945079192177014, 103)] (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil))))) 3 989831979409 156324305805657 31 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 989831979409 156324305805657 115 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 2 1605213883 259494493632 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 1605213883 259494493632 39 879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1605213883 259494493632 879 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 2 2197537805827 355507456275840 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 2197537805827 355507456275840 39 1203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2197537805827 355507456275840 1203 NB (by decide +kernel) rfl (by decide)))

private theorem near335 : Good 2 72928771279 11766026645472 43 NB :=
  (chkN_sound [] sk_nil 2 72928771279 11766026645472 43 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 80217309991 12926923064352 45 NB :=
  (chkN_sound [] sk_nil 2 80217309991 12926923064352 45 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 3449344329613 555864520569600 45 NB :=
  (chkN_sound [] sk_nil 2 3449344329613 555864520569600 45 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 148321806173359 23902181213295264 45 NB :=
  (chkN_sound [] sk_nil 2 148321806173359 23902181213295264 45 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 2039055473 327782518272 49 NB :=
  (chkN_sound [] sk_nil 2 2039055473 327782518272 49 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 95835607231 15412607161248 49 NB :=
  (chkN_sound [] sk_nil 2 95835607231 15412607161248 49 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 342321882290479 54918738580832544 55 NB :=
  (chkN_sound [] sk_nil 2 342321882290479 54918738580832544 55 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 2559665381 409728147840 61 NB :=
  (chkN_sound [] sk_nil 2 2559665381 409728147840 61 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 151020257479 24180789525024 61 NB :=
  (chkN_sound [] sk_nil 2 151020257479 24180789525024 61 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 8910195191261 1426673410778880 61 NB :=
  (chkN_sound [] sk_nil 2 8910195191261 1426673410778880 61 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 525701516284399 84173738064756384 61 NB :=
  (chkN_sound [] sk_nil 2 525701516284399 84173738064756384 61 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 3427348561 546304197120 81 NB :=
  (chkN_sound [] sk_nil 2 3427348561 546304197120 81 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 21390082369201 3410030798423040 81 NB :=
  (chkN_sound [] sk_nil 2 21390082369201 3410030798423040 81 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 298873471351 47617239581472 85 NB :=
  (chkN_sound [] sk_nil 2 298873471351 47617239581472 85 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 343645923439 54705536539104 91 NB :=
  (chkN_sound [] sk_nil 2 343645923439 54705536539104 91 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 408201552031 64921425025248 99 NB :=
  (chkN_sound [] sk_nil 2 408201552031 64921425025248 99 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 442561805959 70357151786592 103 NB :=
  (chkN_sound [] sk_nil 2 442561805959 70357151786592 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near352 : Good 3 43384159 6828802464 33 NB :=
  (good_split (chkN_sound [(2, 1605213883, 259494493632, 39), (2, 2197537805827, 355507456275840, 39), (2, 72928771279, 11766026645472, 43), (2, 80217309991, 12926923064352, 45), (2, 3449344329613, 555864520569600, 45), (2, 148321806173359, 23902181213295264, 45), (2, 2039055473, 327782518272, 49), (2, 95835607231, 15412607161248, 49), (2, 342321882290479, 54918738580832544, 55), (2, 2559665381, 409728147840, 61), (2, 151020257479, 24180789525024, 61), (2, 8910195191261, 1426673410778880, 61), (2, 525701516284399, 84173738064756384, 61)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 sk_nil))))))))))))) 3 43384159 6828802464 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 3427348561, 546304197120, 81), (2, 21390082369201, 3410030798423040, 81), (2, 298873471351, 47617239581472, 85), (2, 343645923439, 54705536539104, 91), (2, 408201552031, 64921425025248, 99), (2, 442561805959, 70357151786592, 103)] (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 sk_nil)))))) 3 43384159 6828802464 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near353 : Good 2 49761630373 8052438505518 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 49761630373 8052438505518 39 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49761630373 8052438505518 1375 NB (by decide +kernel) rfl (by decide)))

private theorem near354 : Good 2 57831083947 9323876164284 45 NB :=
  (chkN_sound [] sk_nil 2 57831083947 9323876164284 45 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 2970903824161 478272465972477 49 NB :=
  (chkN_sound [] sk_nil 2 2970903824161 478272465972477 49 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 4681627981849 750360124948401 61 NB :=
  (chkN_sound [] sk_nil 2 4681627981849 750360124948401 61 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 90108898243 14409626799348 69 NB :=
  (chkN_sound [] sk_nil 2 90108898243 14409626799348 69 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 404498844212827 64699224329072520 69 NB :=
  (chkN_sound [] sk_nil 2 404498844212827 64699224329072520 69 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 6779685911089 1083476791545093 73 NB :=
  (chkN_sound [] sk_nil 2 6779685911089 1083476791545093 73 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 98178351817 15681064458114 75 NB :=
  (chkN_sound [] sk_nil 2 98178351817 15681064458114 75 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 106247805391 16952502116880 81 NB :=
  (chkN_sound [] sk_nil 2 106247805391 16952502116880 81 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 663092553445231 105817518213564960 81 NB :=
  (chkN_sound [] sk_nil 2 663092553445231 105817518213564960 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near363 : Good 3 1344908929 211906276461 33 NB :=
  (good_split (chkN_sound [(2, 49761630373, 8052438505518, 39), (2, 57831083947, 9323876164284, 45), (2, 2970903824161, 478272465972477, 49), (2, 4681627981849, 750360124948401, 61), (2, 90108898243, 14409626799348, 69), (2, 404498844212827, 64699224329072520, 69), (2, 6779685911089, 1083476791545093, 73), (2, 98178351817, 15681064458114, 75), (2, 106247805391, 16952502116880, 81), (2, 663092553445231, 105817518213564960, 81)] (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 sk_nil)))))))))) 3 1344908929 211906276461 33 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1344908929 211906276461 81 NB (by decide +kernel) rfl (by decide)))

private theorem near364 : Good 2 76254991365371 12218925628889100 61 NB :=
  (chkN_sound [] sk_nil 2 76254991365371 12218925628889100 61 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 86594651211523 13848115712740980 69 NB :=
  (chkN_sound [] sk_nil 2 86594651211523 13848115712740980 69 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 94349396096137 15070008275629890 75 NB :=
  (chkN_sound [] sk_nil 2 94349396096137 15070008275629890 75 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 102104140980751 16291900838518800 81 NB :=
  (chkN_sound [] sk_nil 2 102104140980751 16291900838518800 81 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 3 1292457480769 203648760481485 33 NB :=
  (chkN_sound [(2, 76254991365371, 12218925628889100, 61), (2, 86594651211523, 13848115712740980, 69), (2, 94349396096137, 15070008275629890, 75), (2, 102104140980751, 16291900838518800, 81)] (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))) 3 1292457480769 203648760481485 33 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 177029252529493 28383840190788126 45 NB :=
  (chkN_sound [] sk_nil 2 177029252529493 28383840190788126 45 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 2433711371 389241740448 49 NB :=
  (chkN_sound [] sk_nil 2 2433711371 389241740448 49 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 252675215671333 40430547689536686 49 NB :=
  (chkN_sound [] sk_nil 2 252675215671333 40430547689536686 49 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 3055084487 486552175560 61 NB :=
  (chkN_sound [] sk_nil 2 3055084487 486552175560 61 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 180249984733 28714687560966 61 NB :=
  (chkN_sound [] sk_nil 2 180249984733 28714687560966 61 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 10634749099247 1694174675299920 61 NB :=
  (chkN_sound [] sk_nil 2 10634749099247 1694174675299920 61 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 627450196855573 99956313951898206 61 NB :=
  (chkN_sound [] sk_nil 2 627450196855573 99956313951898206 61 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 3158646673 502770581412 63 NB :=
  (chkN_sound [] sk_nil 2 3158646673 502770581412 63 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 11753324270233 1871312104015464 63 NB :=
  (chkN_sound [] sk_nil 2 11753324270233 1871312104015464 63 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 716952780484213 114150046454146230 63 NB :=
  (chkN_sound [] sk_nil 2 716952780484213 114150046454146230 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near379 : Good 3 51781093 8109202926 39 NB :=
  (good_split (chkN_sound [(2, 177029252529493, 28383840190788126, 45), (2, 2433711371, 389241740448, 49), (2, 252675215671333, 40430547689536686, 49), (2, 3055084487, 486552175560, 61), (2, 180249984733, 28714687560966, 61), (2, 10634749099247, 1694174675299920, 61), (2, 627450196855573, 99956313951898206, 61), (2, 3158646673, 502770581412, 63), (2, 11753324270233, 1871312104015464, 63), (2, 716952780484213, 114150046454146230, 63)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 sk_nil)))))))))) 3 51781093 8109202926 39 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51781093 8109202926 63 NB (by decide +kernel) rfl (by decide)))

private theorem near380 : Good 2 4749517193239 755453344586160 69 NB :=
  (chkN_sound [] sk_nil 2 4749517193239 755453344586160 69 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 357348002553997 56803425748074060 73 NB :=
  (chkN_sound [] sk_nil 2 357348002553997 56803425748074060 73 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 377763837653293 60025212070573860 75 NB :=
  (chkN_sound [] sk_nil 2 377763837653293 60025212070573860 75 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 5600176989043 888768640689600 81 NB :=
  (chkN_sound [] sk_nil 2 5600176989043 888768640689600 81 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 3 70888316317 11109608008620 39 NB :=
  (chkN_sound [(2, 4749517193239, 755453344586160, 69), (2, 357348002553997, 56803425748074060, 73), (2, 377763837653293, 60025212070573860, 75), (2, 5600176989043, 888768640689600, 81)] (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil)))) 3 70888316317 11109608008620 39 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 3 2622867703729 411055709719017 39 NB :=
  (chkN_sound [] sk_nil 3 2622867703729 411055709719017 39 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 483162519887411 76817446461625320 61 NB :=
  (chkN_sound [] sk_nil 2 483162519887411 76817446461625320 61 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 143505001549 22796676625602 63 NB :=
  (chkN_sound [] sk_nil 2 143505001549 22796676625602 63 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 533982110763829 84849230400490644 63 NB :=
  (chkN_sound [] sk_nil 2 533982110763829 84849230400490644 63 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 157620247603 25002806621628 69 NB :=
  (chkN_sound [] sk_nil 2 157620247603 25002806621628 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 3 2352541009 367688332671 43 NB :=
  (good_split (chkN_sound [(2, 483162519887411, 76817446461625320, 61), (2, 143505001549, 22796676625602, 63), (2, 533982110763829, 84849230400490644, 63), (2, 157620247603, 25002806621628, 69)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 sk_nil)))) 3 2352541009 367688332671 43 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2352541009 367688332671 69 NB (by decide +kernel) rfl (by decide)))

private theorem near391 : Good 2 13659268746487 2166782436228432 63 NB :=
  (chkN_sound [] sk_nil 2 13659268746487 2166782436228432 63 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 4031927809 638493030384 69 NB :=
  (chkN_sound [] sk_nil 2 4031927809 638493030384 69 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 18099323934601 2866833706424160 69 NB :=
  (chkN_sound [] sk_nil 2 18099323934601 2866833706424160 69 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 1212654703618267 192077867720022108 69 NB :=
  (chkN_sound [] sk_nil 2 1212654703618267 192077867720022108 69 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 303357434107 48009042122844 73 NB :=
  (chkN_sound [] sk_nil 2 303357434107 48009042122844 73 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 1529224825333387 242014257392700540 73 NB :=
  (chkN_sound [] sk_nil 2 1529224825333387 242014257392700540 73 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 4392995971 694830650712 75 NB :=
  (chkN_sound [] sk_nil 2 4392995971 694830650712 75 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 320688705883 50732027105364 75 NB :=
  (chkN_sound [] sk_nil 2 320688705883 50732027105364 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 3 60178027 9389603388 45 NB :=
  (good_split (chkN_sound [(2, 13659268746487, 2166782436228432, 63), (2, 4031927809, 638493030384, 69), (2, 18099323934601, 2866833706424160, 69), (2, 1212654703618267, 192077867720022108, 69), (2, 303357434107, 48009042122844, 73), (2, 1529224825333387, 242014257392700540, 73), (2, 4392995971, 694830650712, 75), (2, 320688705883, 50732027105364, 75)] (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 sk_nil)))))))) 3 60178027 9389603388 45 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 60178027 9389603388 79 NB (by decide +kernel) rfl (by decide)))

private theorem near400 : Good 3 111269171923 17370766267800 45 NB :=
  (chkN_sound [] sk_nil 3 111269171923 17370766267800 45 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 4784574392689 746943162915477 45 NB :=
  (chkN_sound [] sk_nil 3 4784574392689 746943162915477 45 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 65775983 10243203696 49 NB :=
  (chkN_sound [] sk_nil 3 65775983 10243203696 49 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 3091471201 481643973789 49 NB :=
  (chkN_sound [] sk_nil 3 3091471201 481643973789 49 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 11042641364209 1716210580651017 55 NB :=
  (chkN_sound [] sk_nil 3 11042641364209 1716210580651017 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 4 1399489 213400077 17 NB :=
  (good_split (chkN_sound [(3, 404452321, 65513823639, 19), (3, 32188247, 5121601848, 25), (3, 17027582663, 2714448979440, 25), (3, 391634401249, 62432539927197, 25), (3, 40585181, 6402002310, 31), (3, 34132137221, 5390485945020, 31), (3, 989831979409, 156324305805657, 31), (3, 43384159, 6828802464, 33), (3, 1344908929, 211906276461, 33), (3, 1292457480769, 203648760481485, 33)] (sk_cons near274 (sk_cons near285 (sk_cons near294 (sk_cons near304 (sk_cons near317 (sk_cons near326 (sk_cons near332 (sk_cons near352 (sk_cons near363 (sk_cons near368 sk_nil)))))))))) 4 1399489 213400077 17 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 51781093, 8109202926, 39), (3, 70888316317, 11109608008620, 39), (3, 2622867703729, 411055709719017, 39), (3, 2352541009, 367688332671, 43), (3, 60178027, 9389603388, 45), (3, 111269171923, 17370766267800, 45), (3, 4784574392689, 746943162915477, 45), (3, 65775983, 10243203696, 49), (3, 3091471201, 481643973789, 49), (3, 11042641364209, 1716210580651017, 55)] (sk_cons near379 (sk_cons near384 (sk_cons near385 (sk_cons near390 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 sk_nil)))))))))) 4 1399489 213400077 33 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1399489 213400077 55 NB (by decide +kernel) rfl (by decide))))

private theorem near406 : Good 2 331828638323 53664287841648 63 NB :=
  (chkN_sound [] sk_nil 2 331828638323 53664287841648 63 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 27422101078463 4425572640876552 73 NB :=
  (chkN_sound [] sk_nil 2 27422101078463 4425572640876552 73 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 397106403239 64050924198096 75 NB :=
  (chkN_sound [] sk_nil 2 397106403239 64050924198096 75 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 429745285697 69244242376320 81 NB :=
  (chkN_sound [] sk_nil 2 429745285697 69244242376320 81 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 37474876875527 6035501276125992 85 NB :=
  (chkN_sound [] sk_nil 2 37474876875527 6035501276125992 85 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 43088764658303 6933945320958744 91 NB :=
  (chkN_sound [] sk_nil 2 43088764658303 6933945320958744 91 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 55491539992343 8917792865040312 103 NB :=
  (chkN_sound [] sk_nil 2 55491539992343 8917792865040312 103 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 592939697987 95210833267440 111 NB :=
  (chkN_sound [] sk_nil 2 592939697987 95210833267440 111 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 690856345361 110790787802112 129 NB :=
  (chkN_sound [] sk_nil 2 690856345361 110790787802112 129 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 93352643643623 14968008542671272 133 NB :=
  (chkN_sound [] sk_nil 2 93352643643623 14968008542671272 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 3 5439813743 865553029704 25 NB :=
  (good_split (chkN_sound [(2, 331828638323, 53664287841648, 63), (2, 27422101078463, 4425572640876552, 73), (2, 397106403239, 64050924198096, 75), (2, 429745285697, 69244242376320, 81), (2, 37474876875527, 6035501276125992, 85), (2, 43088764658303, 6933945320958744, 91), (2, 55491539992343, 8917792865040312, 103), (2, 592939697987, 95210833267440, 111), (2, 690856345361, 110790787802112, 129), (2, 93352643643623, 14968008542671272, 133)] (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 sk_nil)))))))))) 3 5439813743 865553029704 25 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5439813743 865553029704 133 NB (by decide +kernel) rfl (by decide)))

private theorem near417 : Good 3 2877661470047 458743105743120 25 NB :=
  (chkN_sound [] sk_nil 3 2877661470047 458743105743120 25 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 11529803485109 1864184837724990 43 NB :=
  (chkN_sound [] sk_nil 2 11529803485109 1864184837724990 43 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 418392630929 67080359802060 63 NB :=
  (chkN_sound [] sk_nil 2 418392630929 67080359802060 63 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 459546004463 73572007524840 69 NB :=
  (chkN_sound [] sk_nil 2 459546004463 73572007524840 69 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 34575692664149 5531965801095690 73 NB :=
  (chkN_sound [] sk_nil 2 34575692664149 5531965801095690 73 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 500699377997 80063655247620 75 NB :=
  (chkN_sound [] sk_nil 2 500699377997 80063655247620 75 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 541852751531 86555302970400 81 NB :=
  (chkN_sound [] sk_nil 2 541852751531 86555302970400 81 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 47250931712621 7544376595157490 85 NB :=
  (chkN_sound [] sk_nil 2 47250931712621 7544376595157490 85 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 54329311960469 8667431651198430 91 NB :=
  (chkN_sound [] sk_nil 2 54329311960469 8667431651198430 91 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 69967593903389 11147241081300390 103 NB :=
  (chkN_sound [] sk_nil 2 69967593903389 11147241081300390 103 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 3 6858895589 1081941287130 31 NB :=
  (chkN_sound [(2, 11529803485109, 1864184837724990, 43), (2, 418392630929, 67080359802060, 63), (2, 459546004463, 73572007524840, 69), (2, 34575692664149, 5531965801095690, 73), (2, 500699377997, 80063655247620, 75), (2, 541852751531, 86555302970400, 81), (2, 47250931712621, 7544376595157490, 85), (2, 54329311960469, 8667431651198430, 91), (2, 69967593903389, 11147241081300390, 103)] (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 sk_nil))))))))) 3 6858895589 1081941287130 31 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 5768331190349 910994563763460 31 NB :=
  (chkN_sound [] sk_nil 3 5768331190349 910994563763460 31 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 271281146227 43854686838336 39 NB :=
  (chkN_sound [] sk_nil 2 271281146227 43854686838336 39 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 13556725388479 2184655846972896 45 NB :=
  (chkN_sound [] sk_nil 2 13556725388479 2184655846972896 45 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 344600374937 55395393901056 49 NB :=
  (chkN_sound [] sk_nil 2 344600374937 55395393901056 49 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 16196217622039 2604737584055904 49 NB :=
  (chkN_sound [] sk_nil 2 16196217622039 2604737584055904 49 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 432583449389 69244242376320 61 NB :=
  (chkN_sound [] sk_nil 2 432583449389 69244242376320 61 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 25522423513951 4086564370909152 61 NB :=
  (chkN_sound [] sk_nil 2 25522423513951 4086564370909152 61 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 1505822987323109 241108451954346240 61 NB :=
  (chkN_sound [] sk_nil 2 1505822987323109 241108451954346240 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near436 : Good 3 7331922871 1154070706272 33 NB :=
  (good_split (chkN_sound [(2, 271281146227, 43854686838336, 39), (2, 13556725388479, 2184655846972896, 45), (2, 344600374937, 55395393901056, 49), (2, 16196217622039, 2604737584055904, 49), (2, 432583449389, 69244242376320, 61), (2, 25522423513951, 4086564370909152, 61), (2, 1505822987323109, 241108451954346240, 61)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil))))))) 3 7331922871 1154070706272 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7331922871 1154070706272 63 NB (by decide +kernel) rfl (by decide)))

private theorem near437 : Good 2 8409715533037 1360865750952114 39 NB :=
  (chkN_sound [] sk_nil 2 8409715533037 1360865750952114 39 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 3 227289609001 35812256604003 33 NB :=
  (chkN_sound [(2, 8409715533037, 1360865750952114, 39)] (sk_cons near437 sk_nil) 3 227289609001 35812256604003 33 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 533811287737 84968455749276 63 NB :=
  (chkN_sound [] sk_nil 2 533811287737 84968455749276 63 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 586317316039 93191209531464 69 NB :=
  (chkN_sound [] sk_nil 2 586317316039 93191209531464 69 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 691329372643 109636717095840 81 NB :=
  (chkN_sound [] sk_nil 2 691329372643 109636717095840 81 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 3 8751004717 1370458963698 39 NB :=
  (chkN_sound [(2, 533811287737, 84968455749276, 63), (2, 586317316039, 93191209531464, 69), (2, 691329372643, 109636717095840, 81)] (sk_cons near439 (sk_cons near440 (sk_cons near441 sk_nil))) 3 8751004717 1370458963698 39 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 3 397579430521 62139494590833 43 NB :=
  (chkN_sound [] sk_nil 3 397579430521 62139494590833 43 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 3 10170086563 1586847221124 45 NB :=
  (chkN_sound [] sk_nil 3 10170086563 1586847221124 45 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 3 437313722209 68270495217903 45 NB :=
  (chkN_sound [] sk_nil 3 437313722209 68270495217903 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near446 : Good 4 236513641 36064709571 17 NB :=
  (good_split (chkN_sound [(3, 5439813743, 865553029704, 25), (3, 2877661470047, 458743105743120, 25), (3, 6858895589, 1081941287130, 31), (3, 5768331190349, 910994563763460, 31), (3, 7331922871, 1154070706272, 33), (3, 227289609001, 35812256604003, 33), (3, 8751004717, 1370458963698, 39), (3, 397579430521, 62139494590833, 43), (3, 10170086563, 1586847221124, 45), (3, 437313722209, 68270495217903, 45)] (sk_cons near416 (sk_cons near417 (sk_cons near427 (sk_cons near428 (sk_cons near436 (sk_cons near438 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 sk_nil)))))))))) 4 236513641 36064709571 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 236513641 36064709571 45 NB (by decide +kernel) rfl (by decide)))

private theorem near447 : Good 4 6755066100601 1030044186472191 17 NB :=
  (chkN_sound [] sk_nil 4 6755066100601 1030044186472191 17 NB (by decide +kernel) rfl (by decide))


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 3 10829 1738044 19 0 :=
  lchk_sound [] lsk_nil
    3 10829 1738044 19 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 3 12103 1931160 21 0 :=
  lchk_sound [] lsk_nil
    3 12103 1931160 21 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 3 14651 2317392 25 0 :=
  lchk_sound [] lsk_nil
    3 14651 2317392 25 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 3 18473 2896740 31 0 :=
  lchk_sound [] lsk_nil
    3 18473 2896740 31 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 4 637 96558 17 0 :=
  lchk_sound [(3, 10829, 1738044, 19), (3, 12103, 1931160, 21), (3, 14651, 2317392, 25), (3, 18473, 2896740, 31)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover2 (lsk_cons cover3 lsk_nil))))
    4 637 96558 17 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 4 8281 1262151 17 0 :=
  lchk_sound [] lsk_nil
    4 8281 1262151 17 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 4 107653 16414860 17 0 :=
  lchk_sound [] lsk_nil
    4 107653 16414860 17 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 4 1399489 213400077 17 0 :=
  lchk_sound [] lsk_nil
    4 1399489 213400077 17 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 4 18193357 2774207898 17 0 :=
  lchk_sound [] lsk_nil
    4 18193357 2774207898 17 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 4 236513641 36064709571 17 0 :=
  lchk_sound [] lsk_nil
    4 236513641 36064709571 17 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 4 3074677333 468841231320 17 0 :=
  lchk_sound [] lsk_nil
    4 3074677333 468841231320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 4 39970805329 6094936014057 17 0 :=
  lchk_sound [] lsk_nil
    4 39970805329 6094936014057 17 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 4 519620469277 79234168189638 17 0 :=
  lchk_sound [] lsk_nil
    4 519620469277 79234168189638 17 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 4 6755066100601 1030044186472191 17 0 :=
  lchk_sound [] lsk_nil
    4 6755066100601 1030044186472191 17 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 4 87815859307813 13390574424145380 17 0 :=
  lchk_sound [] lsk_nil
    4 87815859307813 13390574424145380 17 0 (by decide +kernel) rfl (by decide)

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 2 * 13 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 2 * 13 ^ 12) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 96558) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover4
  · exact seed_of_checks (u := 8281) (s := 1262151) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near273 cover5
  · exact seed_of_checks (u := 107653) (s := 16414860) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover6
  · exact seed_of_checks (u := 1399489) (s := 213400077) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near405 cover7
  · exact seed_of_checks (u := 18193357) (s := 2774207898) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover8
  · exact seed_of_checks (u := 236513641) (s := 36064709571) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near446 cover9
  · exact seed_of_checks (u := 3074677333) (s := 468841231320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover10
  · exact seed_of_checks (u := 39970805329) (s := 6094936014057) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover11
  · exact seed_of_checks (u := 519620469277) (s := 79234168189638) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover12
  · exact seed_of_checks (u := 6755066100601) (s := 1030044186472191) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near447 cover13
  · exact seed_of_checks (u := 87815859307813) (s := 13390574424145380) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover14

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 81 * (7 ^ a * 13 ^ b) := by
  rw [show 81 * (7 ^ a * 13 ^ b) = 3 ^ 4 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma4 (a b : ℕ) :
    ∑ d ∈ (81 * (7 ^ a * 13 ^ b)).divisors, d = 121 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 81 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 81) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (81 : ℕ) = 3 ^ 4 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haeq : a = 2)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 81 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨3, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (81 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 81]
    exact cov3 ha hb 1
  have small : 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      81 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  subst a
  obtain ⟨hg, hl⟩ := seed2 hb small
  exact core_gen hu0 (sigma4 2 b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd4

open Odd4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, haeq⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ((by decide : 1 ≤ 2).trans ha) hb (haeq rfl).symm hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

