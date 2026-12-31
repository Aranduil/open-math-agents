import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
The first free prime is ≤29, by the geometric upper bound for 31,37,41,43,47.
For 17, 19, 23 and 29, prove interval coverage with margin
46 by lifting from the first power. Check its four later lifts, and separately
exclude the ten exceptional excesses of 750141 below 46. The size constraint
leaves 28 first prime powers. All checks are reduced by the kernel.

Adapted from S105 by @adammcarter, PR #242664, with first-prime splitting,
common exceptional excesses and a gcd divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FivePrimes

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

private def Ds : List ℕ := [2, 5, 6, 14, 15, 18, 23, 26, 42, 45]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (2187 * u) + D ∧ 2187 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (2187 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (2187 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (2187 * (u * T)) + D ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (2187 * (u * q ^ e * T)) + D := hW
        _ = 2 * (2187 * (u * (q ^ e * T))) + D := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (2187 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 2187 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (2187 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (2187 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (2187 * u) * (q - 1) ^ ys.length)
          = 2 * (2187 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 2187 * u * q ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (2187 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (2187 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (2187 * (u * T)) := by
    rw [show 2 * (2187 * (u * T)) = 2 * (2187 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (2187 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (2187 * u))) 0) && Nat.blt s (2 * (2187 * u))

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
  let m := 2187 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (2187 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (2187 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (2187 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (2187 * u)) ∣ D)
    (hlt : s < 2 * (2187 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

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
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (2187 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 2187 * u * q ^ e < NB := by
      calc 2187 * u * q ^ e = 2187 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s)) = true then
        (s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (2187 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 2187 * (u * q ^ j * T) := by
          have hp : 0 < 2187 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 2187 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 2187 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 2187 * u * q ^ j * q ^ k' ≤ 2187 * (u * q ^ e * T) := by
        calc 2187 * u * q ^ j * q ^ k' ≤ 2187 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 2187 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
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
        exact eLoop_sound hk hq hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := Ds_pos hD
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
  intro _ hdef D hD ys _ _ hsol
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 92 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 46 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 46 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 46 ≤ x := by
        have h0 : p * 46 = 46 * p := Nat.mul_comm p 46
        have : p * 46 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 46 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 92) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 92 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 50 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (4 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 3) (by omega) (by omega)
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


private lemma sig750141 : ∑ d ∈ Nat.divisors 750141, d = 1312000 := by
  rw [show (750141 : ℕ) = 3 ^ 7 * 7 ^ 3 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 750141 % d = 0 ∧ d < 750141) {N : ℕ}
    (hN : 750141 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (750141 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 750141 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩

private lemma sub750141 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 750141) : R ⊆ Nat.divisors 750141 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [4250799, 1821771, 1416933, 750141, 607257, 472311, 260253, 250047, 202419, 157437, 107163, 86751, 83349, 67473, 52479, 37179, 35721, 28917, 27783, 22491, 17493, 15309, 12393, 11907, 9639, 9261, 7497, 5831, 5103, 4131, 3969, 3213, 3087, 2499, 2187, 1701, 1377, 1323, 1071, 1029, 833, 729, 567, 459, 441, 357, 343, 243, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (12752397 % d) 0 && Nat.blt d 12752397) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 10863557 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 10863557 → ∃ T ⊆ (12752397 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (12752397 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (12752397 : ℕ).properDivisors, d = 10863603 := by
  have h := propsum (N := 750141 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig750141,
    show sigmaPE 17 1 = 18 by rfl, show 750141 * 17 ^ 1 = 12752397 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 1312000 * 18 = 10863603 + 12752397))

private lemma cov_base17 : Cov 12752397 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 750141, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub750141 (by decide), by decide⟩
  · exact ⟨{1}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{3}, sub750141 (by decide), by decide⟩
  · exact ⟨{21}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub750141 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{7}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub750141 (by decide), by decide⟩
  · exact ⟨{9}, sub750141 (by decide), by decide⟩
  · exact ⟨{27}, sub750141 (by decide), by decide⟩
  · exact ⟨{147}, sub750141 (by decide), by decide⟩
  · exact ⟨{63}, sub750141 (by decide), by decide⟩
  · exact ⟨{81}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{49}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub750141 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (750141 * 17 ^ (k + 1))
  | 0 => by
    rw [show 750141 * 17 ^ (0 + 1) = 12752397 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 12752397) (N := 750141 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig750141]
      omega

private def baseL19 : List ℕ := [4750893, 2036097, 1583631, 750141, 678699, 527877, 290871, 250047, 226233, 175959, 107163, 96957, 83349, 75411, 58653, 41553, 35721, 32319, 27783, 25137, 19551, 15309, 13851, 11907, 10773, 9261, 8379, 6517, 5103, 4617, 3969, 3591, 3087, 2793, 2187, 1701, 1539, 1323, 1197, 1029, 931, 729, 567, 513, 441, 399, 343, 243, 189, 171, 147, 133, 81, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (14252679 % d) 0 && Nat.blt d 14252679) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 11987275 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 11987275 → ∃ T ⊆ (14252679 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (14252679 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (14252679 : ℕ).properDivisors, d = 11987321 := by
  have h := propsum (N := 750141 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig750141,
    show sigmaPE 19 1 = 20 by rfl, show 750141 * 19 ^ 1 = 14252679 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 1312000 * 20 = 11987321 + 14252679))

private lemma cov_base19 : Cov 14252679 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 750141, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub750141 (by decide), by decide⟩
  · exact ⟨{1}, sub750141 (by decide), by decide⟩
  · exact ⟨{21}, sub750141 (by decide), by decide⟩
  · exact ⟨{3}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub750141 (by decide), by decide⟩
  · exact ⟨{81}, sub750141 (by decide), by decide⟩
  · exact ⟨{63}, sub750141 (by decide), by decide⟩
  · exact ⟨{7}, sub750141 (by decide), by decide⟩
  · exact ⟨{27}, sub750141 (by decide), by decide⟩
  · exact ⟨{9}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{49}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{147}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub750141 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (750141 * 19 ^ (k + 1))
  | 0 => by
    rw [show 750141 * 19 ^ (0 + 1) = 14252679 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 14252679) (N := 750141 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig750141]
      omega

private def baseL23 : List ℕ := [5751081, 2464749, 1917027, 821583, 750141, 639009, 352107, 273861, 250047, 213003, 117369, 107163, 91287, 83349, 71001, 50301, 39123, 35721, 30429, 27783, 23667, 16767, 15309, 13041, 11907, 10143, 9261, 7889, 5589, 5103, 4347, 3969, 3381, 3087, 2187, 1863, 1701, 1449, 1323, 1127, 1029, 729, 621, 567, 483, 441, 343, 243, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (17253243 % d) 0 && Nat.blt d 17253243) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 14234711 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 14234711 → ∃ T ⊆ (17253243 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (17253243 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (17253243 : ℕ).properDivisors, d = 14234757 := by
  have h := propsum (N := 750141 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig750141,
    show sigmaPE 23 1 = 24 by rfl, show 750141 * 23 ^ 1 = 17253243 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 1312000 * 24 = 14234757 + 17253243))

private lemma cov_base23 : Cov 17253243 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 750141, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub750141 (by decide), by decide⟩
  · exact ⟨{1}, sub750141 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub750141 (by decide), by decide⟩
  · exact ⟨{3}, sub750141 (by decide), by decide⟩
  · exact ⟨{27}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub750141 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub750141 (by decide), by decide⟩
  · exact ⟨{7}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub750141 (by decide), by decide⟩
  · exact ⟨{9}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub750141 (by decide), by decide⟩
  · exact ⟨{81}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub750141 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{63}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{21}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub750141 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (750141 * 23 ^ (k + 1))
  | 0 => by
    rw [show 750141 * 23 ^ (0 + 1) = 17253243 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 17253243) (N := 750141 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig750141]
      omega

private def baseL29 : List ℕ := [7251363, 3107727, 2417121, 1035909, 805707, 750141, 443961, 345303, 268569, 250047, 147987, 115101, 107163, 89523, 83349, 63423, 49329, 38367, 35721, 29841, 27783, 21141, 16443, 15309, 12789, 11907, 9947, 9261, 7047, 5481, 5103, 4263, 3969, 3087, 2349, 2187, 1827, 1701, 1421, 1323, 1029, 783, 729, 609, 567, 441, 343, 261, 243, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (21754089 % d) 0 && Nat.blt d 21754089) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 17605865 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 17605865 → ∃ T ⊆ (21754089 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (21754089 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (21754089 : ℕ).properDivisors, d = 17605911 := by
  have h := propsum (N := 750141 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig750141,
    show sigmaPE 29 1 = 30 by rfl, show 750141 * 29 ^ 1 = 21754089 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 1312000 * 30 = 17605911 + 21754089))

private lemma cov_base29 : Cov 21754089 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 750141, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub750141 (by decide), by decide⟩
  · exact ⟨{1}, sub750141 (by decide), by decide⟩
  · exact ⟨{147}, sub750141 (by decide), by decide⟩
  · exact ⟨{3}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub750141 (by decide), by decide⟩
  · exact ⟨{63}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{7}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub750141 (by decide), by decide⟩
  · exact ⟨{9}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub750141 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub750141 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub750141 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub750141 (by decide), by decide⟩
  · exact ⟨{49}, sub750141 (by decide), by decide⟩
  · exact ⟨{21}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub750141 (by decide), by decide⟩
  · exact ⟨{81}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub750141 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub750141 (by decide), by decide⟩
  · exact ⟨{27}, sub750141 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub750141 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (750141 * 29 ^ (k + 1))
  | 0 => by
    rw [show 750141 * 29 ^ (0 + 1) = 21754089 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 21754089) (N := 750141 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig750141]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (72171 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 72171 * x * x ≤ 72171 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (2187 * (u * q ^ e)) < s * sigmaPE q e ∧ 2187 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 2187 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (2187 * (u * T)) < s * W ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (2187 * (u * (q ^ e * T))) = 2 * (2187 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 3849 * u ≤ s) : 3849 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 3849 * (u * q ^ e) = (3849 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 3849 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 72171 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 33 * u ≤ q := by omega
      have h1 : 72171 * u * u ≤ 2187 * (u * T) := by
        calc 72171 * u * u = 2187 * u * (33 * u) := by ring
          _ ≤ 2187 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 2187 * (u * T) := by ring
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
    have e1 : 2 * (2187 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (2187 * u) * (t - 1) ^ ys.length * T
          = 2 * (2187 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 2187 * u * t ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ htT
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 2187 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    2187 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 2187 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (2187 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 3849 * u ≤ s)
    (hnext : ∀ u' s', 3849 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 3849 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  3849 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 3849 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 3849 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 2187 * u)
    (hs : ∑ d ∈ (2187 * u).divisors, d = s) :
    ∑ d ∈ (2187 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 2187 * (u * q ^ e) = 2187 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 2187 * u) : ¬ q ∣ 2187 * (u * p ^ k) := by
  rw [show 2187 * (u * p ^ k) = 2187 * u * p ^ k by ring]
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

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (2187 * u0).divisors, d = S0)
    (hcov0 : Cov (2187 * u0)) (h750141 : 750141 ∣ 2187 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 2187 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 2187 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 19 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (hlo19.trans hlo) g1)
  have hb2 : 91 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 19 * 21 * 23 * 25 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 2187 * u0 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 2187 * u0 ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 2187 * (u0 * q1 ^ e1) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 2187 * u0) (by omega)
  have hP1 := propsum (N := 2187 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h750141 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 2187 * u := fun u => ⟨729 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (2187 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 2187 * u0 * q1 ^ e1 = 2187 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 2187 * (u0 * q1 ^ e1) * q2 ^ e2 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 4763927 20782080000 45 NB :=
  (chkN_sound [] sk_nil 2 4763927 20782080000 45 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 8808501023 38446848000000 45 NB :=
  (chkN_sound [] sk_nil 2 8808501023 38446848000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 378765543989 1653214936320000 45 NB :=
  (chkN_sound [] sk_nil 2 378765543989 1653214936320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 874178499509 3798501822720000 55 NB :=
  (chkN_sound [] sk_nil 2 874178499509 3798501822720000 55 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 385656509 1672485120000 61 NB :=
  (chkN_sound [] sk_nil 2 385656509 1672485120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 6758129 29283840000 63 NB :=
  (chkN_sound [] sk_nil 2 6758129 29283840000 63 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 25146998009 108994452480000 63 NB :=
  (chkN_sound [] sk_nil 2 25146998009 108994452480000 63 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 1533966878549 6648662073600000 63 NB :=
  (chkN_sound [] sk_nil 2 1533966878549 6648662073600000 63 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 2232522544469 9661986213120000 69 NB :=
  (chkN_sound [] sk_nil 2 2232522544469 9661986213120000 69 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 558487349 2414972160000 73 NB :=
  (chkN_sound [] sk_nil 2 558487349 2414972160000 73 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 2815334726309 12173908665600000 73 NB :=
  (chkN_sound [] sk_nil 2 2815334726309 12173908665600000 73 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 6951150138149 29971169982720000 91 NB :=
  (chkN_sound [] sk_nil 2 6951150138149 29971169982720000 91 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 1130158589 4866312960000 103 NB :=
  (chkN_sound [] sk_nil 2 1130158589 4866312960000 103 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 11528747766389 49641306681600000 103 NB :=
  (chkN_sound [] sk_nil 2 11528747766389 49641306681600000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 3 110789 472320000 21 NB :=
  (good_split (chkN_sound [(2, 4763927, 20782080000, 45), (2, 8808501023, 38446848000000, 45), (2, 378765543989, 1653214936320000, 45), (2, 874178499509, 3798501822720000, 55), (2, 385656509, 1672485120000, 61), (2, 6758129, 29283840000, 63), (2, 25146998009, 108994452480000, 63), (2, 1533966878549, 6648662073600000, 63), (2, 2232522544469, 9661986213120000, 69), (2, 558487349, 2414972160000, 73), (2, 2815334726309, 12173908665600000, 73)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 110789 472320000 21 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6951150138149, 29971169982720000, 91), (2, 1130158589, 4866312960000, 103), (2, 11528747766389, 49641306681600000, 103)] (sk_cons near11 (sk_cons near12 (sk_cons near13 sk_nil))) 3 110789 472320000 73 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 110789 472320000 103 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 2 88348577261 385901498880000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 88348577261 385901498880000 49 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 88348577261 385901498880000 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near16 : Good 2 15558668393093 67437868492800000 75 NB :=
  (chkN_sound [] sk_nil 2 15558668393093 67437868492800000 75 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 3159591491 13678387200000 81 NB :=
  (chkN_sound [] sk_nil 2 3159591491 13678387200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 19719010495331 85380492902400000 81 NB :=
  (chkN_sound [] sk_nil 2 19719010495331 85380492902400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 316799040509 1369719498240000 91 NB :=
  (chkN_sound [] sk_nil 2 316799040509 1369719498240000 91 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 407987250629 1761605291520000 103 NB :=
  (chkN_sound [] sk_nil 2 407987250629 1761605291520000 103 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 4119467387 17781903360000 105 NB :=
  (chkN_sound [] sk_nil 2 4119467387 17781903360000 105 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 4359436361 18807782400000 111 NB :=
  (chkN_sound [] sk_nil 2 4359436361 18807782400000 111 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 510693971501 2202733278720000 115 NB :=
  (chkN_sound [] sk_nil 2 510693971501 2202733278720000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 3 39994829 170979840000 21 NB :=
  (good_split (chkN_sound [(2, 88348577261, 385901498880000, 49), (2, 15558668393093, 67437868492800000, 75), (2, 3159591491, 13678387200000, 81), (2, 19719010495331, 85380492902400000, 81), (2, 316799040509, 1369719498240000, 91), (2, 407987250629, 1761605291520000, 103), (2, 4119467387, 17781903360000, 105), (2, 4359436361, 18807782400000, 111), (2, 510693971501, 2202733278720000, 115)] (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 sk_nil))))))))) 3 39994829 170979840000 21 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39994829 170979840000 117 NB (by decide +kernel) rfl (by decide)))

private theorem near25 : Good 2 55472827823 240399402624000 75 NB :=
  (chkN_sound [] sk_nil 2 55472827823 240399402624000 75 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 60032238329 259891246080000 81 NB :=
  (chkN_sound [] sk_nil 2 60032238329 259891246080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 6019181769671 26024859654336000 91 NB :=
  (chkN_sound [] sk_nil 2 6019181769671 26024859654336000 91 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 78269880353 337858619904000 105 NB :=
  (chkN_sound [] sk_nil 2 78269880353 337858619904000 105 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 82829290859 357350463360000 111 NB :=
  (chkN_sound [] sk_nil 2 82829290859 357350463360000 111 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 9703185458519 41852236540608000 115 NB :=
  (chkN_sound [] sk_nil 2 9703185458519 41852236540608000 115 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 96507522377 415825993728000 129 NB :=
  (chkN_sound [] sk_nil 2 96507522377 415825993728000 129 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 759901751 3248640576000 21 NB :=
  (chkN_sound [(2, 55472827823, 240399402624000, 75), (2, 60032238329, 259891246080000, 81), (2, 6019181769671, 26024859654336000, 91), (2, 78269880353, 337858619904000, 105), (2, 82829290859, 357350463360000, 111), (2, 9703185458519, 41852236540608000, 115), (2, 96507522377, 415825993728000, 129)] (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil))))))) 3 759901751 3248640576000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 50584339001 221091858432000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 50584339001 221091858432000 33 1573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 50584339001 221091858432000 1573 2549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50584339001 221091858432000 2549 NB (by decide +kernel) rfl (by decide))))

private theorem near34 : Good 3 1631752871 6909120576000 25 NB :=
  (chkN_sound [(2, 50584339001, 221091858432000, 33)] (sk_cons near33 sk_nil) 3 1631752871 6909120576000 25 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 210866453 905059584000 45 NB :=
  (chkN_sound [] sk_nil 2 210866453 905059584000 45 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 389892071597 1674360230400000 45 NB :=
  (chkN_sound [] sk_nil 2 389892071597 1674360230400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 16765359078671 71997510476736000 45 NB :=
  (chkN_sound [] sk_nil 2 16765359078671 71997510476736000 45 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 10832651039 46425442752000 49 NB :=
  (chkN_sound [] sk_nil 2 10832651039 46425442752000 49 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 38693900951951 165424754379456000 55 NB :=
  (chkN_sound [] sk_nil 2 38693900951951 165424754379456000 55 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 17070374951 72836726976000 61 NB :=
  (chkN_sound [] sk_nil 2 17070374951 72836726976000 61 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 59421975204431 253545880775616000 61 NB :=
  (chkN_sound [] sk_nil 2 59421975204431 253545880775616000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 3 4903871 20569536000 31 NB :=
  (good_split (chkN_sound [(2, 210866453, 905059584000, 45), (2, 389892071597, 1674360230400000, 45), (2, 16765359078671, 71997510476736000, 45), (2, 10832651039, 46425442752000, 49), (2, 38693900951951, 165424754379456000, 55), (2, 17070374951, 72836726976000, 61), (2, 59421975204431, 253545880775616000, 61)] (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 sk_nil))))))) 3 4903871 20569536000 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4903871 20569536000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near43 : Good 3 4124155511 17299688256000 31 NB :=
  (chkN_sound [] sk_nil 3 4124155511 17299688256000 31 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 3 180761 755712000 33 NB :=
  (chkN_sound [] sk_nil 3 180761 755712000 33 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 3 5385050951 22536866880000 33 NB :=
  (chkN_sound [] sk_nil 3 5385050951 22536866880000 33 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 3 295357643 1229448960000 39 NB :=
  (chkN_sound [] sk_nil 3 295357643 1229448960000 39 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 3 10928232791 45489635136000 39 NB :=
  (chkN_sound [] sk_nil 3 10928232791 45489635136000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 4 5831 23616000 19 NB :=
  (good_split (chkN_sound [(3, 110789, 472320000, 21), (3, 39994829, 170979840000, 21), (3, 759901751, 3248640576000, 21), (3, 1631752871, 6909120576000, 25), (3, 4903871, 20569536000, 31), (3, 4124155511, 17299688256000, 31), (3, 180761, 755712000, 33), (3, 5385050951, 22536866880000, 33), (3, 295357643, 1229448960000, 39), (3, 10928232791, 45489635136000, 39)] (sk_cons near14 (sk_cons near24 (sk_cons near32 (sk_cons near34 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil)))))))))) 4 5831 23616000 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5831 23616000 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 2 88520411 386672640000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 88520411 386672640000 49 999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 88520411 386672640000 999 1411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 88520411 386672640000 1411 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 2 4160459317 18181669760000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4160459317 18181669760000 49 1373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4160459317 18181669760000 1373 2013 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4160459317 18181669760000 2013 NB (by decide +kernel) rfl (by decide))))

private theorem near51 : Good 2 5290507117 23063411840000 55 NB :=
  (chkN_sound [] sk_nil 2 5290507117 23063411840000 55 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 111121367 483340800000 61 NB :=
  (chkN_sound [] sk_nil 2 111121367 483340800000 61 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 6556160653 28525162880000 61 NB :=
  (chkN_sound [] sk_nil 2 6556160653 28525162880000 61 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 114888193 499452160000 63 NB :=
  (chkN_sound [] sk_nil 2 114888193 499452160000 63 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 7008179773 30474637440000 63 NB :=
  (chkN_sound [] sk_nil 2 7008179773 30474637440000 63 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 133722323 580008960000 73 NB :=
  (chkN_sound [] sk_nil 2 133722323 580008960000 73 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 9494284933 41188691840000 73 NB :=
  (chkN_sound [] sk_nil 2 9494284933 41188691840000 73 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 674094230243 2924405176320000 73 NB :=
  (chkN_sound [] sk_nil 2 674094230243 2924405176320000 73 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 47860690347253 207632775574400000 73 NB :=
  (chkN_sound [] sk_nil 2 47860690347253 207632775574400000 73 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 148789627 644454400000 81 NB :=
  (chkN_sound [] sk_nil 2 148789627 644454400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 928596062107 4022684364800000 81 NB :=
  (chkN_sound [] sk_nil 2 928596062107 4022684364800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 156323279 676677120000 85 NB :=
  (chkN_sound [] sk_nil 2 156323279 676677120000 85 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 1076911069031 4662305356800000 85 NB :=
  (chkN_sound [] sk_nil 2 1076911069031 4662305356800000 85 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 167623757 725011200000 91 NB :=
  (chkN_sound [] sk_nil 2 167623757 725011200000 91 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 14918514373 64534052480000 91 NB :=
  (chkN_sound [] sk_nil 2 14918514373 64534052480000 91 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 17721032917 76585349760000 99 NB :=
  (chkN_sound [] sk_nil 2 17721032917 76585349760000 99 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 19212696013 82997671040000 103 NB :=
  (chkN_sound [] sk_nil 2 19212696013 82997671040000 103 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 193991539 837790720000 105 NB :=
  (chkN_sound [] sk_nil 2 193991539 837790720000 105 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 19981128517 86300499840000 105 NB :=
  (chkN_sound [] sk_nil 2 19981128517 86300499840000 105 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 2058056237251 8888959539200000 105 NB :=
  (chkN_sound [] sk_nil 2 2058056237251 8888959539200000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 3 1883413 8055680000 21 NB :=
  (good_split (chkN_sound [(2, 88520411, 386672640000, 49), (2, 4160459317, 18181669760000, 49), (2, 5290507117, 23063411840000, 55), (2, 111121367, 483340800000, 61), (2, 6556160653, 28525162880000, 61), (2, 114888193, 499452160000, 63), (2, 7008179773, 30474637440000, 63), (2, 133722323, 580008960000, 73), (2, 9494284933, 41188691840000, 73), (2, 674094230243, 2924405176320000, 73), (2, 47860690347253, 207632775574400000, 73)] (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil))))))))))) 3 1883413 8055680000 21 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 148789627, 644454400000, 81), (2, 928596062107, 4022684364800000, 81), (2, 156323279, 676677120000, 85), (2, 1076911069031, 4662305356800000, 85), (2, 167623757, 725011200000, 91), (2, 14918514373, 64534052480000, 91), (2, 17721032917, 76585349760000, 99), (2, 19212696013, 82997671040000, 103), (2, 193991539, 837790720000, 105), (2, 19981128517, 86300499840000, 105), (2, 2058056237251, 8888959539200000, 105)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 sk_nil))))))))))) 3 1883413 8055680000 73 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1883413 8055680000 105 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 2 100519635223 439357995552000 55 NB :=
  (good_split (chkN_sound [] sk_nil 2 100519635223 439357995552000 55 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100519635223 439357995552000 1593 NB (by decide +kernel) rfl (by decide)))

private theorem near73 : Good 2 2111305973 9207642240000 61 NB :=
  (chkN_sound [] sk_nil 2 2111305973 9207642240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 124567052407 543404352864000 61 NB :=
  (chkN_sound [] sk_nil 2 124567052407 543404352864000 61 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 2182875667 9514563648000 63 NB :=
  (chkN_sound [] sk_nil 2 2182875667 9514563648000 63 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 180391413727 784644579552000 73 NB :=
  (chkN_sound [] sk_nil 2 180391413727 784644579552000 73 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 2612293831 11356092096000 75 NB :=
  (chkN_sound [] sk_nil 2 2612293831 11356092096000 75 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 13920913825399 60527970871680000 75 NB :=
  (chkN_sound [] sk_nil 2 13920913825399 60527970871680000 75 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 2827002913 12276856320000 81 NB :=
  (chkN_sound [] sk_nil 2 2827002913 12276856320000 81 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 283451773087 1229373699744000 91 NB :=
  (chkN_sound [] sk_nil 2 283451773087 1229373699744000 91 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 336699625423 1458950912928000 99 NB :=
  (chkN_sound [] sk_nil 2 336699625423 1458950912928000 99 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 691399028887 2986498760544000 141 NB :=
  (chkN_sound [] sk_nil 2 691399028887 2986498760544000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 3 35784847 153460704000 21 NB :=
  (good_split (chkN_sound [(2, 100519635223, 439357995552000, 55), (2, 2111305973, 9207642240000, 61), (2, 124567052407, 543404352864000, 61), (2, 2182875667, 9514563648000, 63), (2, 180391413727, 784644579552000, 73), (2, 2612293831, 11356092096000, 75), (2, 13920913825399, 60527970871680000, 75), (2, 2827002913, 12276856320000, 81), (2, 283451773087, 1229373699744000, 91), (2, 336699625423, 1458950912928000, 99)] (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 sk_nil)))))))))) 3 35784847 153460704000 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 691399028887, 2986498760544000, 141)] (sk_cons near82 sk_nil) 3 35784847 153460704000 99 NB (by decide +kernel) rfl (by decide)))

private theorem near84 : Good 2 40114813487 174969369600000 61 NB :=
  (chkN_sound [] sk_nil 2 40114813487 174969369600000 61 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 41474637673 180801681920000 63 NB :=
  (chkN_sound [] sk_nil 2 41474637673 180801681920000 63 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 48273758603 209963243520000 73 NB :=
  (chkN_sound [] sk_nil 2 48273758603 209963243520000 73 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 3427436860813 14910306446080000 73 NB :=
  (chkN_sound [] sk_nil 2 3427436860813 14910306446080000 73 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 49633582789 215795555840000 75 NB :=
  (chkN_sound [] sk_nil 2 49633582789 215795555840000 75 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 3623251543597 15755991732480000 75 NB :=
  (chkN_sound [] sk_nil 2 3623251543597 15755991732480000 75 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 53713055347 233292492800000 81 NB :=
  (chkN_sound [] sk_nil 2 53713055347 233292492800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 56432703719 244957117440000 85 NB :=
  (chkN_sound [] sk_nil 2 56432703719 244957117440000 85 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 60512176277 262454054400000 91 NB :=
  (chkN_sound [] sk_nil 2 60512176277 262454054400000 91 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 5385583688653 23361326997760000 91 NB :=
  (chkN_sound [] sk_nil 2 5385583688653 23361326997760000 91 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 74110418137 320777177600000 111 NB :=
  (chkN_sound [] sk_nil 2 74110418137 320777177600000 111 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 8681797515517 37568839809280000 115 NB :=
  (chkN_sound [] sk_nil 2 8681797515517 37568839809280000 115 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 86348835811 373267988480000 129 NB :=
  (chkN_sound [] sk_nil 2 86348835811 373267988480000 129 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 89068484183 384932613120000 133 NB :=
  (chkN_sound [] sk_nil 2 89068484183 384932613120000 133 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 11667971427973 50429088474880000 133 NB :=
  (chkN_sound [] sk_nil 2 11667971427973 50429088474880000 133 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 93147956741 402429550080000 139 NB :=
  (chkN_sound [] sk_nil 2 93147956741 402429550080000 139 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 12761270073517 55135764517120000 139 NB :=
  (chkN_sound [] sk_nil 2 12761270073517 55135764517120000 139 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 94507780927 408261862400000 141 NB :=
  (chkN_sound [] sk_nil 2 94507780927 408261862400000 141 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 13136581548853 56751315029760000 141 NB :=
  (chkN_sound [] sk_nil 2 13136581548853 56751315029760000 141 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 101306901857 437423424000000 151 NB :=
  (chkN_sound [] sk_nil 2 101306901857 437423424000000 151 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 15094728376693 65179006332160000 151 NB :=
  (chkN_sound [] sk_nil 2 15094728376693 65179006332160000 151 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 679912093 2916156160000 21 NB :=
  (good_split (chkN_sound [(2, 40114813487, 174969369600000, 61), (2, 41474637673, 180801681920000, 63), (2, 48273758603, 209963243520000, 73), (2, 3427436860813, 14910306446080000, 73), (2, 49633582789, 215795555840000, 75), (2, 3623251543597, 15755991732480000, 75), (2, 53713055347, 233292492800000, 81), (2, 56432703719, 244957117440000, 85), (2, 60512176277, 262454054400000, 91), (2, 5385583688653, 23361326997760000, 91)] (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 sk_nil)))))))))) 3 679912093 2916156160000 21 91 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 74110418137, 320777177600000, 111), (2, 8681797515517, 37568839809280000, 115), (2, 86348835811, 373267988480000, 129), (2, 89068484183, 384932613120000, 133), (2, 11667971427973, 50429088474880000, 133), (2, 93147956741, 402429550080000, 139), (2, 12761270073517, 55135764517120000, 139), (2, 94507780927, 408261862400000, 141), (2, 13136581548853, 56751315029760000, 141), (2, 101306901857, 437423424000000, 151), (2, 15094728376693, 65179006332160000, 151)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 sk_nil))))))))))) 3 679912093 2916156160000 91 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 679912093 2916156160000 151 NB (by decide +kernel) rfl (by decide))))

private theorem near106 : Good 2 762181456253 3324442189440000 61 NB :=
  (chkN_sound [] sk_nil 2 762181456253 3324442189440000 61 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 788018115787 3435256929088000 63 NB :=
  (chkN_sound [] sk_nil 2 788018115787 3435256929088000 63 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1072221370661 4654219065216000 85 NB :=
  (chkN_sound [] sk_nil 2 1072221370661 4654219065216000 85 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1149731349263 4986663284160000 91 NB :=
  (chkN_sound [] sk_nil 2 1149731349263 4986663284160000 91 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 1330587966001 5762366461696000 105 NB :=
  (chkN_sound [] sk_nil 2 1330587966001 5762366461696000 105 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 1408097944603 6094810680640000 111 NB :=
  (chkN_sound [] sk_nil 2 1408097944603 6094810680640000 111 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 1640627880409 7092143337472000 129 NB :=
  (chkN_sound [] sk_nil 2 1640627880409 7092143337472000 129 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 1692301199477 7313772816768000 133 NB :=
  (chkN_sound [] sk_nil 2 1692301199477 7313772816768000 133 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 1769811178079 7646217035712000 139 NB :=
  (chkN_sound [] sk_nil 2 1769811178079 7646217035712000 139 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 1795647837613 7757031775360000 141 NB :=
  (chkN_sound [] sk_nil 2 1795647837613 7757031775360000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 3 12918329767 55407369824000 21 NB :=
  (good_split (chkN_sound [(2, 762181456253, 3324442189440000, 61), (2, 788018115787, 3435256929088000, 63), (2, 1072221370661, 4654219065216000, 85), (2, 1149731349263, 4986663284160000, 91), (2, 1330587966001, 5762366461696000, 105), (2, 1408097944603, 6094810680640000, 111), (2, 1640627880409, 7092143337472000, 129), (2, 1692301199477, 7313772816768000, 133), (2, 1769811178079, 7646217035712000, 139), (2, 1795647837613, 7757031775360000, 141)] (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil)))))))))) 3 12918329767 55407369824000 21 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12918329767 55407369824000 141 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 2 84357077 367339008000 39 NB :=
  (chkN_sound [] sk_nil 2 84357077 367339008000 39 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 115484838413 503254440960000 39 NB :=
  (chkN_sound [] sk_nil 2 115484838413 503254440960000 39 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 181269678947 786878822400000 45 NB :=
  (chkN_sound [] sk_nil 2 181269678947 786878822400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 7794596194721 33835799030016000 45 NB :=
  (chkN_sound [] sk_nil 2 7794596194721 33835799030016000 45 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 107156287 464007168000 49 NB :=
  (chkN_sound [] sk_nil 2 107156287 464007168000 49 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 5036345489 21818003712000 49 NB :=
  (chkN_sound [] sk_nil 2 5036345489 21818003712000 49 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 11125287185201 48196434206976000 49 NB :=
  (chkN_sound [] sk_nil 2 11125287185201 48196434206976000 49 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 6404298089 27676094208000 55 NB :=
  (chkN_sound [] sk_nil 2 6404298089 27676094208000 55 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 17989673332001 77742670638336000 55 NB :=
  (chkN_sound [] sk_nil 2 17989673332001 77742670638336000 55 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 134515339 580008960000 61 NB :=
  (chkN_sound [] sk_nil 2 134515339 580008960000 61 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 7936405001 34230195456000 61 NB :=
  (chkN_sound [] sk_nil 2 7936405001 34230195456000 61 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 468247895059 2019591198720000 61 NB :=
  (chkN_sound [] sk_nil 2 468247895059 2019591198720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 27626625808481 119155890391296000 61 NB :=
  (chkN_sound [] sk_nil 2 27626625808481 119155890391296000 61 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 886928027657 3812785566720000 75 NB :=
  (chkN_sound [] sk_nil 2 886928027657 3812785566720000 75 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 180113759 773345280000 81 NB :=
  (chkN_sound [] sk_nil 2 180113759 773345280000 81 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 1124089969919 4827221237760000 81 NB :=
  (chkN_sound [] sk_nil 2 1124089969919 4827221237760000 81 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 15706375769 67406707968000 85 NB :=
  (chkN_sound [] sk_nil 2 15706375769 67406707968000 85 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 18059254241 77440862976000 91 NB :=
  (chkN_sound [] sk_nil 2 18059254241 77440862976000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 3 2279921 9666816000 25 NB :=
  (good_split (chkN_sound [(2, 84357077, 367339008000, 39), (2, 115484838413, 503254440960000, 39), (2, 181269678947, 786878822400000, 45), (2, 7794596194721, 33835799030016000, 45), (2, 107156287, 464007168000, 49), (2, 5036345489, 21818003712000, 49), (2, 11125287185201, 48196434206976000, 49), (2, 6404298089, 27676094208000, 55), (2, 17989673332001, 77742670638336000, 55), (2, 134515339, 580008960000, 61), (2, 7936405001, 34230195456000, 61), (2, 468247895059, 2019591198720000, 61), (2, 27626625808481, 119155890391296000, 61)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil))))))))))))) 3 2279921 9666816000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 886928027657, 3812785566720000, 75), (2, 180113759, 773345280000, 81), (2, 1124089969919, 4827221237760000, 81), (2, 15706375769, 67406707968000, 85), (2, 18059254241, 77440862976000, 91)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil))))) 3 2279921 9666816000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near136 : Good 2 1940212771 8464102976000 39 NB :=
  (chkN_sound [] sk_nil 2 1940212771 8464102976000 39 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 4169202615781 18130999532800000 45 NB :=
  (chkN_sound [] sk_nil 2 4169202615781 18130999532800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 2464594601 10691498496000 49 NB :=
  (chkN_sound [] sk_nil 2 2464594601 10691498496000 49 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 115835946247 502723168864000 49 NB :=
  (chkN_sound [] sk_nil 2 115835946247 502723168864000 49 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 3093852797 13364373120000 61 NB :=
  (chkN_sound [] sk_nil 2 3093852797 13364373120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 182537315023 788720753632000 61 NB :=
  (chkN_sound [] sk_nil 2 182537315023 788720753632000 61 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 10769701586357 46534747203840000 61 NB :=
  (chkN_sound [] sk_nil 2 10769701586357 46534747203840000 61 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 3198729163 13809852224000 63 NB :=
  (chkN_sound [] sk_nil 2 3198729163 13809852224000 63 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 195122478943 842623725216000 63 NB :=
  (chkN_sound [] sk_nil 2 195122478943 842623725216000 63 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 11902471215523 51400269977728000 63 NB :=
  (chkN_sound [] sk_nil 2 11902471215523 51400269977728000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 3 52438183 222739552000 25 NB :=
  (good_split (chkN_sound [(2, 1940212771, 8464102976000, 39), (2, 4169202615781, 18130999532800000, 45), (2, 2464594601, 10691498496000, 49), (2, 115835946247, 502723168864000, 49), (2, 3093852797, 13364373120000, 61), (2, 182537315023, 788720753632000, 61), (2, 10769701586357, 46534747203840000, 61), (2, 3198729163, 13809852224000, 63), (2, 195122478943, 842623725216000, 63), (2, 11902471215523, 51400269977728000, 63)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))))))) 3 52438183 222739552000 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52438183 222739552000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near147 : Good 2 44624893733 194689674240000 39 NB :=
  (chkN_sound [] sk_nil 2 44624893733 194689674240000 39 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 2664226763681 11563541967360000 49 NB :=
  (chkN_sound [] sk_nil 2 2664226763681 11563541967360000 49 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 4198358245529 18142003591680000 61 NB :=
  (chkN_sound [] sk_nil 2 4198358245529 18142003591680000 61 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 73570770749 317651573760000 63 NB :=
  (chkN_sound [] sk_nil 2 73570770749 317651573760000 63 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 4487817015689 19381869411840000 63 NB :=
  (chkN_sound [] sk_nil 2 4487817015689 19381869411840000 63 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 6079840251569 26196008010240000 73 NB :=
  (chkN_sound [] sk_nil 2 6079840251569 26196008010240000 73 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 88043709257 379132523520000 75 NB :=
  (chkN_sound [] sk_nil 2 88043709257 379132523520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 6427190775761 27681797629440000 75 NB :=
  (chkN_sound [] sk_nil 2 6427190775761 27681797629440000 75 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 95280178511 409872998400000 81 NB :=
  (chkN_sound [] sk_nil 2 95280178511 409872998400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 8308672781801 35725555223040000 85 NB :=
  (chkN_sound [] sk_nil 2 8308672781801 35725555223040000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 1206078209 5123412480000 25 NB :=
  (good_split (chkN_sound [(2, 44624893733, 194689674240000, 39), (2, 2664226763681, 11563541967360000, 49), (2, 4198358245529, 18142003591680000, 61), (2, 73570770749, 317651573760000, 63), (2, 4487817015689, 19381869411840000, 63), (2, 6079840251569, 26196008010240000, 73), (2, 88043709257, 379132523520000, 75), (2, 6427190775761, 27681797629440000, 75), (2, 95280178511, 409872998400000, 81), (2, 8308672781801, 35725555223040000, 85)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))))))))) 3 1206078209 5123412480000 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1206078209 5123412480000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 2 1026372555859 4477877813312000 39 NB :=
  (chkN_sound [] sk_nil 2 1026372555859 4477877813312000 39 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 1969525715297 8484400067328000 73 NB :=
  (chkN_sound [] sk_nil 2 1969525715297 8484400067328000 73 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 2025005312911 8720077846976000 75 NB :=
  (chkN_sound [] sk_nil 2 2025005312911 8720077846976000 75 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 2191444105753 9427111185920000 81 NB :=
  (chkN_sound [] sk_nil 2 2191444105753 9427111185920000 81 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 2468842093823 10605500084160000 91 NB :=
  (chkN_sound [] sk_nil 2 2468842093823 10605500084160000 91 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 3 27739798807 117838889824000 25 NB :=
  (chkN_sound [(2, 1026372555859, 4477877813312000, 39), (2, 1969525715297, 8484400067328000, 73), (2, 2025005312911, 8720077846976000, 75), (2, 2191444105753, 9427111185920000, 81), (2, 2468842093823, 10605500084160000, 91)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 sk_nil))))) 3 27739798807 117838889824000 25 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 85639681253 371979079680000 33 NB :=
  (chkN_sound [] sk_nil 2 85639681253 371979079680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 2654830118843 11531363553600000 33 NB :=
  (chkN_sound [] sk_nil 2 2654830118843 11531363553600000 33 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 106363271 459173760000 39 NB :=
  (chkN_sound [] sk_nil 2 106363271 459173760000 39 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 5387618765963 23275529977920000 39 NB :=
  (chkN_sound [] sk_nil 2 5387618765963 23275529977920000 39 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 123611369 531674880000 45 NB :=
  (chkN_sound [] sk_nil 2 123611369 531674880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 5315288867 22874103360000 45 NB :=
  (chkN_sound [] sk_nil 2 5315288867 22874103360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 228557421281 983598528000000 45 NB :=
  (chkN_sound [] sk_nil 2 228557421281 983598528000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 9827969115083 42294748787520000 45 NB :=
  (chkN_sound [] sk_nil 2 9827969115083 42294748787520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 135110101 580008960000 49 NB :=
  (chkN_sound [] sk_nil 2 135110101 580008960000 49 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 6350174747 27272504640000 49 NB :=
  (chkN_sound [] sk_nil 2 6350174747 27272504640000 49 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 14027536016123 60245542758720000 49 NB :=
  (chkN_sound [] sk_nil 2 14027536016123 60245542758720000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 3 2874683 12083520000 31 NB :=
  (good_split (chkN_sound [(2, 85639681253, 371979079680000, 33), (2, 2654830118843, 11531363553600000, 33), (2, 106363271, 459173760000, 39), (2, 5387618765963, 23275529977920000, 39), (2, 123611369, 531674880000, 45), (2, 5315288867, 22874103360000, 45), (2, 228557421281, 983598528000000, 45), (2, 9827969115083, 42294748787520000, 45), (2, 135110101, 580008960000, 49), (2, 6350174747, 27272504640000, 49), (2, 14027536016123, 60245542758720000, 49)] (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil))))))))))) 3 2874683 12083520000 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2874683 12083520000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near176 : Good 2 2483550756337 10799792613376000 33 NB :=
  (chkN_sound [] sk_nil 2 2483550756337 10799792613376000 33 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 3084534859 13331344832000 39 NB :=
  (chkN_sound [] sk_nil 2 3084534859 13331344832000 39 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 4222728221971 18263942419840000 39 NB :=
  (chkN_sound [] sk_nil 2 4222728221971 18263942419840000 39 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 3584729701 15436294016000 45 NB :=
  (chkN_sound [] sk_nil 2 3584729701 15436294016000 45 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 154143377143 664111467552000 45 NB :=
  (chkN_sound [] sk_nil 2 154143377143 664111467552000 45 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 6628165217149 28557143929600000 45 NB :=
  (chkN_sound [] sk_nil 2 6628165217149 28557143929600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 3918192929 16839593472000 49 NB :=
  (chkN_sound [] sk_nil 2 3918192929 16839593472000 49 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 184155067663 791811718048000 49 NB :=
  (chkN_sound [] sk_nil 2 184155067663 791811718048000 49 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 234174551863 1004411585632000 55 NB :=
  (chkN_sound [] sk_nil 2 234174551863 1004411585632000 55 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 4918582613 21049491840000 61 NB :=
  (chkN_sound [] sk_nil 2 4918582613 21049491840000 61 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 290196374167 1242270843424000 61 NB :=
  (chkN_sound [] sk_nil 2 290196374167 1242270843424000 61 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 17121586075853 73294330586880000 61 NB :=
  (chkN_sound [] sk_nil 2 17121586075853 73294330586880000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 3 83365807 350824864000 31 NB :=
  (good_split (chkN_sound [(2, 2483550756337, 10799792613376000, 33), (2, 3084534859, 13331344832000, 39), (2, 4222728221971, 18263942419840000, 39), (2, 3584729701, 15436294016000, 45), (2, 154143377143, 664111467552000, 45), (2, 6628165217149, 28557143929600000, 45), (2, 3918192929, 16839593472000, 49), (2, 184155067663, 791811718048000, 49), (2, 234174551863, 1004411585632000, 55), (2, 4918582613, 21049491840000, 61), (2, 290196374167, 1242270843424000, 61), (2, 17121586075853, 73294330586880000, 61)] (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil)))))))))))) 3 83365807 350824864000 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 83365807 350824864000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near189 : Good 2 103957161329 447670248960000 45 NB :=
  (chkN_sound [] sk_nil 2 103957161329 447670248960000 45 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 113627594941 488367544320000 49 NB :=
  (chkN_sound [] sk_nil 2 113627594941 488367544320000 49 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 5340496962227 22963448906880000 49 NB :=
  (chkN_sound [] sk_nil 2 5340496962227 22963448906880000 49 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 142638895777 610459430400000 61 NB :=
  (chkN_sound [] sk_nil 2 142638895777 610459430400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 8415694850843 36027280717440000 61 NB :=
  (chkN_sound [] sk_nil 2 8415694850843 36027280717440000 61 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 147474112583 630808078080000 63 NB :=
  (chkN_sound [] sk_nil 2 147474112583 630808078080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 8995920867563 38489467086720000 63 NB :=
  (chkN_sound [] sk_nil 2 8995920867563 38489467086720000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 3 2417608403 10174323840000 31 NB :=
  (good_split (chkN_sound [(2, 103957161329, 447670248960000, 45), (2, 113627594941, 488367544320000, 49), (2, 5340496962227, 22963448906880000, 49), (2, 142638895777, 610459430400000, 61), (2, 8415694850843, 36027280717440000, 61), (2, 147474112583, 630808078080000, 63), (2, 8995920867563, 38489467086720000, 63)] (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 sk_nil))))))) 3 2417608403 10174323840000 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2417608403 10174323840000 67 NB (by decide +kernel) rfl (by decide)))

private theorem near197 : Good 3 70110643687 295055794144000 31 NB :=
  (chkN_sound [] sk_nil 3 70110643687 295055794144000 31 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 5681860513 24399043584000 45 NB :=
  (chkN_sound [] sk_nil 2 5681860513 24399043584000 45 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 244320002059 1049171763200000 45 NB :=
  (chkN_sound [] sk_nil 2 244320002059 1049171763200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 10505760088537 45114398706688000 45 NB :=
  (chkN_sound [] sk_nil 2 10505760088537 45114398706688000 45 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 144428039 618676224000 49 NB :=
  (chkN_sound [] sk_nil 2 144428039 618676224000 49 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 6788117833 29090671616000 49 NB :=
  (chkN_sound [] sk_nil 2 6788117833 29090671616000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 3 3072937 12889088000 33 NB :=
  (good_split (chkN_sound [(2, 5681860513, 24399043584000, 45), (2, 244320002059, 1049171763200000, 45), (2, 10505760088537, 45114398706688000, 45), (2, 144428039, 618676224000, 49), (2, 6788117833, 29090671616000, 49)] (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil))))) 3 3072937 12889088000 33 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3072937 12889088000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near204 : Good 2 5620401773 23997870720000 61 NB :=
  (chkN_sound [] sk_nil 2 5620401773 23997870720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 331603704607 1416274336992000 61 NB :=
  (chkN_sound [] sk_nil 2 331603704607 1416274336992000 61 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 19564618571813 83560585847040000 61 NB :=
  (chkN_sound [] sk_nil 2 19564618571813 83560585847040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 354466355887 1513065748896000 63 NB :=
  (chkN_sound [] sk_nil 2 354466355887 1513065748896000 63 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 480210937927 2045018549856000 73 NB :=
  (chkN_sound [] sk_nil 2 480210937927 2045018549856000 73 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 3 95261047 399964512000 33 NB :=
  (chkN_sound [(2, 5620401773, 23997870720000, 61), (2, 331603704607, 1416274336992000, 61), (2, 19564618571813, 83560585847040000, 61), (2, 354466355887, 1513065748896000, 63), (2, 480210937927, 2045018549856000, 73)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 sk_nil))))) 3 95261047 399964512000 33 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 3 2953092457 12399302656000 33 NB :=
  (chkN_sound [] sk_nil 3 2953092457 12399302656000 33 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 3 3667699 15305792000 39 NB :=
  (chkN_sound [] sk_nil 3 3667699 15305792000 39 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 3 4262461 17722496000 45 NB :=
  (chkN_sound [] sk_nil 3 4262461 17722496000 45 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 3 183285823 762470112000 45 NB :=
  (chkN_sound [] sk_nil 3 183285823 762470112000 45 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 3 7881290389 32786617600000 45 NB :=
  (chkN_sound [] sk_nil 3 7881290389 32786617600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 3 218971543 909083488000 49 NB :=
  (chkN_sound [] sk_nil 3 218971543 909083488000 49 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 3 483708138487 2008184758624000 49 NB :=
  (chkN_sound [] sk_nil 3 483708138487 2008184758624000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 4 99127 402784000 19 NB :=
  (good_split (chkN_sound [(3, 1883413, 8055680000, 21), (3, 35784847, 153460704000, 21), (3, 679912093, 2916156160000, 21), (3, 12918329767, 55407369824000, 21), (3, 2279921, 9666816000, 25), (3, 52438183, 222739552000, 25), (3, 1206078209, 5123412480000, 25), (3, 27739798807, 117838889824000, 25), (3, 2874683, 12083520000, 31), (3, 83365807, 350824864000, 31), (3, 2417608403, 10174323840000, 31), (3, 70110643687, 295055794144000, 31)] (sk_cons near71 (sk_cons near83 (sk_cons near105 (sk_cons near116 (sk_cons near135 (sk_cons near146 (sk_cons near157 (sk_cons near163 (sk_cons near175 (sk_cons near188 (sk_cons near196 (sk_cons near197 sk_nil)))))))))))) 4 99127 402784000 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 3072937, 12889088000, 33), (3, 95261047, 399964512000, 33), (3, 2953092457, 12399302656000, 33), (3, 3667699, 15305792000, 39), (3, 4262461, 17722496000, 45), (3, 183285823, 762470112000, 45), (3, 7881290389, 32786617600000, 45), (3, 218971543, 909083488000, 49), (3, 483708138487, 2008184758624000, 49)] (sk_cons near203 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil))))))))) 4 99127 402784000 31 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 99127 402784000 51 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 2 70727808389 309147609600000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 70727808389 309147609600000 49 1625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 70727808389 309147609600000 1625 NB (by decide +kernel) rfl (by decide)))

private theorem near219 : Good 2 2337315533 10135987200000 75 NB :=
  (chkN_sound [] sk_nil 2 2337315533 10135987200000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 3 32018021 136972800000 21 NB :=
  (good_split (chkN_sound [(2, 70727808389, 309147609600000, 49), (2, 2337315533, 10135987200000, 75)] (sk_cons near218 (sk_cons near219 sk_nil)) 3 32018021 136972800000 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32018021 136972800000 79 NB (by decide +kernel) rfl (by decide)))

private theorem near221 : Good 2 1190526074843 5156751974400000 105 NB :=
  (chkN_sound [] sk_nil 2 1190526074843 5156751974400000 105 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 1259877108329 5454256896000000 111 NB :=
  (chkN_sound [] sk_nil 2 1259877108329 5454256896000000 111 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 1467930208787 6346771660800000 129 NB :=
  (chkN_sound [] sk_nil 2 1467930208787 6346771660800000 129 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 3 11558505581 49584153600000 21 NB :=
  (chkN_sound [(2, 1190526074843, 5156751974400000, 105), (2, 1259877108329, 5454256896000000, 111), (2, 1467930208787, 6346771660800000, 129)] (sk_cons near221 (sk_cons near222 (sk_cons near223 sk_nil))) 3 11558505581 49584153600000 21 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 3 52239929 219156480000 33 NB :=
  (chkN_sound [] sk_nil 3 52239929 219156480000 33 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 3158259276599 13191994189440000 39 NB :=
  (chkN_sound [] sk_nil 3 3158259276599 13191994189440000 39 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 72461837 301340160000 45 NB :=
  (chkN_sound [] sk_nil 3 72461837 301340160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 3 3722516231 15457380480000 49 NB :=
  (chkN_sound [] sk_nil 3 3722516231 15457380480000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 4 1685159 6848640000 19 NB :=
  (good_split (chkN_sound [(3, 32018021, 136972800000, 21), (3, 11558505581, 49584153600000, 21), (3, 52239929, 219156480000, 33), (3, 3158259276599, 13191994189440000, 39), (3, 72461837, 301340160000, 45), (3, 3722516231, 15457380480000, 49)] (sk_cons near220 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 sk_nil)))))) 4 1685159 6848640000 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1685159 6848640000 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 2 25582398779 111771064320000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 25582398779 111771064320000 49 1233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25582398779 111771064320000 1233 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 2 32114075063 139713830400000 61 NB :=
  (chkN_sound [] sk_nil 2 32114075063 139713830400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1894730428717 8245444557440000 61 NB :=
  (chkN_sound [] sk_nil 2 1894730428717 8245444557440000 61 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 33202687777 144370958080000 63 NB :=
  (chkN_sound [] sk_nil 2 33202687777 144370958080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 2025363954397 8808957006720000 63 NB :=
  (chkN_sound [] sk_nil 2 2025363954397 8808957006720000 63 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 2743848345637 11905946913920000 73 NB :=
  (chkN_sound [] sk_nil 2 2743848345637 11905946913920000 73 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 39734364061 172313724160000 75 NB :=
  (chkN_sound [] sk_nil 2 39734364061 172313724160000 75 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 2900608576453 12581230427520000 75 NB :=
  (chkN_sound [] sk_nil 2 2900608576453 12581230427520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 43000202203 186285107200000 81 NB :=
  (chkN_sound [] sk_nil 2 43000202203 186285107200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 45177427631 195599362560000 85 NB :=
  (chkN_sound [] sk_nil 2 45177427631 195599362560000 85 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 69126907339 298056171520000 129 NB :=
  (chkN_sound [] sk_nil 2 69126907339 298056171520000 129 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 8779117232053 37855462346880000 129 NB :=
  (chkN_sound [] sk_nil 2 8779117232053 37855462346880000 129 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 9340841392477 40267854485120000 133 NB :=
  (chkN_sound [] sk_nil 2 9340841392477 40267854485120000 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 3 544306357 2328563840000 21 NB :=
  (good_split (chkN_sound [(2, 25582398779, 111771064320000, 49), (2, 32114075063, 139713830400000, 61), (2, 1894730428717, 8245444557440000, 61), (2, 33202687777, 144370958080000, 63), (2, 2025363954397, 8808957006720000, 63), (2, 2743848345637, 11905946913920000, 73), (2, 39734364061, 172313724160000, 75), (2, 2900608576453, 12581230427520000, 75), (2, 43000202203, 186285107200000, 81), (2, 45177427631, 195599362560000, 85)] (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 sk_nil)))))))))) 3 544306357 2328563840000 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 69126907339, 298056171520000, 129), (2, 8779117232053, 37855462346880000, 129), (2, 9340841392477, 40267854485120000, 133)] (sk_cons near240 (sk_cons near241 (sk_cons near242 sk_nil))) 3 544306357 2328563840000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near244 : Good 2 610167426197 2661548469120000 61 NB :=
  (chkN_sound [] sk_nil 2 610167426197 2661548469120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 630851067763 2750266751424000 63 NB :=
  (chkN_sound [] sk_nil 2 630851067763 2750266751424000 63 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 1354778522573 5855406632064000 133 NB :=
  (chkN_sound [] sk_nil 2 1354778522573 5855406632064000 133 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 1416829447271 6121561478976000 139 NB :=
  (chkN_sound [] sk_nil 2 1416829447271 6121561478976000 139 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1437513088837 6210279761280000 141 NB :=
  (chkN_sound [] sk_nil 2 1437513088837 6210279761280000 141 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 3 10341820783 44359141152000 21 NB :=
  (chkN_sound [(2, 610167426197, 2661548469120000, 61), (2, 630851067763, 2750266751424000, 63), (2, 1354778522573, 5855406632064000, 133), (2, 1416829447271, 6121561478976000, 139), (2, 1437513088837, 6210279761280000, 141)] (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil))))) 3 10341820783 44359141152000 21 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 3 196494594877 842940110080000 21 NB :=
  (chkN_sound [] sk_nil 3 196494594877 842940110080000 21 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 1218300865481 5289565618944000 45 NB :=
  (chkN_sound [] sk_nil 2 1218300865481 5289565618944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 30968166943 134125277184000 49 NB :=
  (chkN_sound [] sk_nil 2 30968166943 134125277184000 49 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 1455503846321 6306682304256000 49 NB :=
  (chkN_sound [] sk_nil 2 1455503846321 6306682304256000 49 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 1850842147721 8000013928704000 55 NB :=
  (chkN_sound [] sk_nil 2 1850842147721 8000013928704000 55 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 38874932971 167656596480000 61 NB :=
  (chkN_sound [] sk_nil 2 38874932971 167656596480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 2293621045289 9894533468928000 61 NB :=
  (chkN_sound [] sk_nil 2 2293621045289 9894533468928000 61 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 40192727309 173245149696000 63 NB :=
  (chkN_sound [] sk_nil 2 40192727309 173245149696000 63 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 2451756365849 10570748408064000 63 NB :=
  (chkN_sound [] sk_nil 2 2451756365849 10570748408064000 63 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 3321500628929 14287136296704000 73 NB :=
  (chkN_sound [] sk_nil 2 3321500628929 14287136296704000 73 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 48099493337 206776468992000 75 NB :=
  (chkN_sound [] sk_nil 2 48099493337 206776468992000 75 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 3511263013601 15097476513024000 75 NB :=
  (chkN_sound [] sk_nil 2 3511263013601 15097476513024000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 3 658897169 2794276608000 25 NB :=
  (good_split (chkN_sound [(2, 1218300865481, 5289565618944000, 45), (2, 30968166943, 134125277184000, 49), (2, 1455503846321, 6306682304256000, 49), (2, 1850842147721, 8000013928704000, 55), (2, 38874932971, 167656596480000, 61), (2, 2293621045289, 9894533468928000, 61), (2, 40192727309, 173245149696000, 63), (2, 2451756365849, 10570748408064000, 63), (2, 3321500628929, 14287136296704000, 73), (2, 48099493337, 206776468992000, 75), (2, 3511263013601, 15097476513024000, 75)] (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 sk_nil))))))))))) 3 658897169 2794276608000 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658897169 2794276608000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 2 560721490819 2446622026688000 39 NB :=
  (chkN_sound [] sk_nil 2 560721490819 2446622026688000 39 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 15154634887 64384790176000 25 NB :=
  (chkN_sound [(2, 560721490819, 2446622026688000, 39)] (sk_cons near263 sk_nil) 3 15154634887 64384790176000 25 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 348556602401 1480966602240000 25 NB :=
  (chkN_sound [] sk_nil 3 348556602401 1480966602240000 25 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 35723685641 153685213440000 45 NB :=
  (chkN_sound [] sk_nil 2 35723685641 153685213440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 66053094750209 284317644864000000 45 NB :=
  (chkN_sound [] sk_nil 2 66053094750209 284317644864000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 39046819189 167656596480000 49 NB :=
  (chkN_sound [] sk_nil 2 39046819189 167656596480000 49 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 1835200501883 7883352880320000 49 NB :=
  (chkN_sound [] sk_nil 2 1835200501883 7883352880320000 49 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 2333670534083 10000017410880000 55 NB :=
  (chkN_sound [] sk_nil 2 2333670534083 10000017410880000 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 3 830783387 3492845760000 31 NB :=
  (good_split (chkN_sound [(2, 35723685641, 153685213440000, 45), (2, 66053094750209, 284317644864000000, 45), (2, 39046819189, 167656596480000, 49), (2, 1835200501883, 7883352880320000, 49), (2, 2333670534083, 10000017410880000, 55)] (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 sk_nil))))) 3 830783387 3492845760000 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 830783387 3492845760000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near272 : Good 2 67676445488407 290333838829216000 55 NB :=
  (chkN_sound [] sk_nil 2 67676445488407 290333838829216000 55 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 1421470375157 6084537313920000 61 NB :=
  (chkN_sound [] sk_nil 2 1421470375157 6084537313920000 61 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 83866752134263 359089110476512000 61 NB :=
  (chkN_sound [] sk_nil 2 83866752134263 359089110476512000 61 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 1469655811603 6287355224384000 63 NB :=
  (chkN_sound [] sk_nil 2 1469655811603 6287355224384000 63 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 1710582993833 7301444776704000 73 NB :=
  (chkN_sound [] sk_nil 2 1710582993833 7301444776704000 73 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 1758768430279 7504262687168000 75 NB :=
  (chkN_sound [] sk_nil 2 1758768430279 7504262687168000 75 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 3 24092718223 101408955232000 31 NB :=
  (chkN_sound [(2, 67676445488407, 290333838829216000, 55), (2, 1421470375157, 6084537313920000, 61), (2, 83866752134263, 359089110476512000, 61), (2, 1469655811603, 6287355224384000, 63), (2, 1710582993833, 7301444776704000, 73), (2, 1758768430279, 7504262687168000, 75)] (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil)))))) 3 24092718223 101408955232000 31 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 3304541188753 14094331210752000 63 NB :=
  (chkN_sound [] sk_nil 2 3304541188753 14094331210752000 63 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 888078793 3725702144000 33 NB :=
  (chkN_sound [(2, 3304541188753, 14094331210752000, 63)] (sk_cons near279 sk_nil) 3 888078793 3725702144000 33 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 853443720073 3584125462528000 33 NB :=
  (chkN_sound [] sk_nil 3 853443720073 3584125462528000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 4 28647703 116428192000 19 NB :=
  (good_split (chkN_sound [(3, 544306357, 2328563840000, 21), (3, 10341820783, 44359141152000, 21), (3, 196494594877, 842940110080000, 21), (3, 658897169, 2794276608000, 25), (3, 15154634887, 64384790176000, 25), (3, 348556602401, 1480966602240000, 25), (3, 830783387, 3492845760000, 31), (3, 24092718223, 101408955232000, 31), (3, 888078793, 3725702144000, 33), (3, 853443720073, 3584125462528000, 33)] (sk_cons near243 (sk_cons near249 (sk_cons near250 (sk_cons near262 (sk_cons near264 (sk_cons near265 (sk_cons near271 (sk_cons near278 (sk_cons near280 (sk_cons near281 sk_nil)))))))))) 4 28647703 116428192000 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 28647703 116428192000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 14000103808397 60565987987200000 91 NB :=
  (chkN_sound [] sk_nil 2 14000103808397 60565987987200000 91 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 16202367328819 69987363896320000 105 NB :=
  (chkN_sound [] sk_nil 2 16202367328819 69987363896320000 105 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 17146194551857 74025096428800000 111 NB :=
  (chkN_sound [] sk_nil 2 17146194551857 74025096428800000 111 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 19977676220971 86138294026240000 129 NB :=
  (chkN_sound [] sk_nil 2 19977676220971 86138294026240000 129 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 3 157304537173 672955422080000 21 NB :=
  (chkN_sound [(2, 14000103808397, 60565987987200000, 91), (2, 16202367328819, 69987363896320000, 105), (2, 17146194551857, 74025096428800000, 111), (2, 19977676220971, 86138294026240000, 129)] (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 sk_nil)))) 3 157304537173 672955422080000 21 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 3 190421281841 807546506496000 25 NB :=
  (chkN_sound [] sk_nil 3 190421281841 807546506496000 25 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 3 240096398843 1009433133120000 31 NB :=
  (chkN_sound [] sk_nil 3 240096398843 1009433133120000 31 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 4 8279186167 33647771104000 19 NB :=
  (chkN_sound [(3, 157304537173, 672955422080000, 21), (3, 190421281841, 807546506496000, 25), (3, 240096398843, 1009433133120000, 31)] (sk_cons near287 (sk_cons near288 (sk_cons near289 sk_nil))) 4 8279186167 33647771104000 19 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 4 140746164839 572012110080000 19 NB :=
  (chkN_sound [] sk_nil 4 140746164839 572012110080000 19 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 4 2392684802263 9724205872672000 19 NB :=
  (chkN_sound [] sk_nil 4 2392684802263 9724205872672000 19 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 126058331 548520960000 31 NB :=
  (chkN_sound [] sk_nil 2 126058331 548520960000 31 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 106015056371 461325020160000 31 NB :=
  (chkN_sound [] sk_nil 2 106015056371 461325020160000 31 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 4646621 20152320000 33 NB :=
  (chkN_sound [] sk_nil 2 4646621 20152320000 33 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 4465402781 19386531840000 33 NB :=
  (chkN_sound [] sk_nil 2 4465402781 19386531840000 33 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 138427486211 600983116800000 33 NB :=
  (chkN_sound [] sk_nil 2 138427486211 600983116800000 33 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 280919866451 1213056936960000 39 NB :=
  (chkN_sound [] sk_nil 2 280919866451 1213056936960000 39 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 6445313 27709440000 45 NB :=
  (chkN_sound [] sk_nil 2 6445313 27709440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 277148459 1192135680000 45 NB :=
  (chkN_sound [] sk_nil 2 277148459 1192135680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 11917383737 51262464000000 45 NB :=
  (chkN_sound [] sk_nil 2 11917383737 51262464000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 512447500691 2204286581760000 45 NB :=
  (chkN_sound [] sk_nil 2 512447500691 2204286581760000 45 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 22035242529713 94784323645440000 45 NB :=
  (chkN_sound [] sk_nil 2 22035242529713 94784323645440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 521770571 2229980160000 61 NB :=
  (chkN_sound [] sk_nil 2 521770571 2229980160000 61 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 30784463689 131569459200000 61 NB :=
  (chkN_sound [] sk_nil 2 30784463689 131569459200000 61 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 1816283357651 7762598722560000 61 NB :=
  (chkN_sound [] sk_nil 2 1816283357651 7762598722560000 61 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 9143351 39045120000 63 NB :=
  (chkN_sound [] sk_nil 2 9143351 39045120000 63 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 557744411 2382382080000 63 NB :=
  (chkN_sound [] sk_nil 2 557744411 2382382080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 34022409071 145325936640000 63 NB :=
  (chkN_sound [] sk_nil 2 34022409071 145325936640000 63 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 10042697 42823680000 69 NB :=
  (chkN_sound [] sk_nil 2 10042697 42823680000 69 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 45081666833 192278323200000 69 NB :=
  (chkN_sound [] sk_nil 2 45081666833 192278323200000 69 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 3020471677811 12882648284160000 69 NB :=
  (chkN_sound [] sk_nil 2 3020471677811 12882648284160000 69 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 755600531 3219962880000 73 NB :=
  (chkN_sound [] sk_nil 2 755600531 3219962880000 73 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 3808982276771 16231878220800000 73 NB :=
  (chkN_sound [] sk_nil 2 3808982276771 16231878220800000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near315 : Good 3 149891 629760000 25 NB :=
  (good_split (chkN_sound [(2, 126058331, 548520960000, 31), (2, 106015056371, 461325020160000, 31), (2, 4646621, 20152320000, 33), (2, 4465402781, 19386531840000, 33), (2, 138427486211, 600983116800000, 33), (2, 280919866451, 1213056936960000, 39), (2, 6445313, 27709440000, 45), (2, 277148459, 1192135680000, 45), (2, 11917383737, 51262464000000, 45), (2, 512447500691, 2204286581760000, 45), (2, 22035242529713, 94784323645440000, 45)] (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 sk_nil))))))))))) 3 149891 629760000 25 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 521770571, 2229980160000, 61), (2, 30784463689, 131569459200000, 61), (2, 1816283357651, 7762598722560000, 61), (2, 9143351, 39045120000, 63), (2, 557744411, 2382382080000, 63), (2, 34022409071, 145325936640000, 63), (2, 10042697, 42823680000, 69), (2, 45081666833, 192278323200000, 69), (2, 3020471677811, 12882648284160000, 69), (2, 755600531, 3219962880000, 73), (2, 3808982276771, 16231878220800000, 73)] (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil))))))))))) 3 149891 629760000 45 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 149891 629760000 73 NB (by decide +kernel) rfl (by decide))))

private theorem near316 : Good 2 2899341613 12638837120000 31 NB :=
  (chkN_sound [] sk_nil 2 2899341613 12638837120000 31 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 2438346296533 10629697339520000 31 NB :=
  (chkN_sound [] sk_nil 2 2438346296533 10629697339520000 31 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 106872283 464343040000 33 NB :=
  (chkN_sound [] sk_nil 2 106872283 464343040000 33 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 3313040773 14409144960000 33 NB :=
  (chkN_sound [] sk_nil 2 3313040773 14409144960000 33 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 102704263963 446698004480000 33 NB :=
  (chkN_sound [] sk_nil 2 102704263963 446698004480000 33 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 3183832182853 13847652649600000 33 NB :=
  (chkN_sound [] sk_nil 2 3183832182853 13847652649600000 33 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 6461156928373 27950853589120000 39 NB :=
  (chkN_sound [] sk_nil 2 6461156928373 27950853589120000 39 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 148242199 638471680000 45 NB :=
  (chkN_sound [] sk_nil 2 148242199 638471680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 6374414557 27468792960000 45 NB :=
  (chkN_sound [] sk_nil 2 6374414557 27468792960000 45 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 274099825951 1181172608000000 45 NB :=
  (chkN_sound [] sk_nil 2 274099825951 1181172608000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 12828121453 54894053760000 63 NB :=
  (chkN_sound [] sk_nil 2 12828121453 54894053760000 63 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 782515408633 3348551790080000 63 NB :=
  (chkN_sound [] sk_nil 2 782515408633 3348551790080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 230982031 986728960000 69 NB :=
  (chkN_sound [] sk_nil 2 230982031 986728960000 69 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 1036878337159 4430413030400000 69 NB :=
  (chkN_sound [] sk_nil 2 1036878337159 4430413030400000 69 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 69470848589653 296837687547520000 69 NB :=
  (chkN_sound [] sk_nil 2 69470848589653 296837687547520000 69 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 17378812213 74193311360000 73 NB :=
  (chkN_sound [] sk_nil 2 17378812213 74193311360000 73 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 251666989 1073793280000 75 NB :=
  (chkN_sound [] sk_nil 2 251666989 1073793280000 75 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 18371690197 78401420160000 75 NB :=
  (chkN_sound [] sk_nil 2 18371690197 78401420160000 75 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 1341133384381 5723318182400000 75 NB :=
  (chkN_sound [] sk_nil 2 1341133384381 5723318182400000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 3 3447493 14510720000 25 NB :=
  (good_split (chkN_sound [(2, 2899341613, 12638837120000, 31), (2, 2438346296533, 10629697339520000, 31), (2, 106872283, 464343040000, 33), (2, 3313040773, 14409144960000, 33), (2, 102704263963, 446698004480000, 33), (2, 3183832182853, 13847652649600000, 33), (2, 6461156928373, 27950853589120000, 39), (2, 148242199, 638471680000, 45), (2, 6374414557, 27468792960000, 45), (2, 274099825951, 1181172608000000, 45)] (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 sk_nil)))))))))) 3 3447493 14510720000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 12828121453, 54894053760000, 63), (2, 782515408633, 3348551790080000, 63), (2, 230982031, 986728960000, 69), (2, 1036878337159, 4430413030400000, 69), (2, 69470848589653, 296837687547520000, 69), (2, 17378812213, 74193311360000, 73), (2, 251666989, 1073793280000, 75), (2, 18371690197, 78401420160000, 75), (2, 1341133384381, 5723318182400000, 75)] (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil))))))))) 3 3447493 14510720000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near336 : Good 2 66684857099 290716108800000 31 NB :=
  (chkN_sound [] sk_nil 2 66684857099 290716108800000 31 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 2458062509 10680729600000 33 NB :=
  (chkN_sound [] sk_nil 2 2458062509 10680729600000 33 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 76199937779 331436390400000 33 NB :=
  (chkN_sound [] sk_nil 2 76199937779 331436390400000 33 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 2362198071149 10274861875200000 33 NB :=
  (chkN_sound [] sk_nil 2 2362198071149 10274861875200000 33 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 3409570577 14686003200000 45 NB :=
  (chkN_sound [] sk_nil 2 3409570577 14686003200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 6304295996873 27169105920000000 45 NB :=
  (chkN_sound [] sk_nil 2 6304295996873 27169105920000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 3726739933 16021094400000 49 NB :=
  (chkN_sound [] sk_nil 2 3726739933 16021094400000 49 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 175156776851 753325209600000 49 NB :=
  (chkN_sound [] sk_nil 2 175156776851 753325209600000 49 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 8232368511997 35406618624000000 49 NB :=
  (chkN_sound [] sk_nil 2 8232368511997 35406618624000000 49 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 4678248001 20026368000000 61 NB :=
  (chkN_sound [] sk_nil 2 4678248001 20026368000000 61 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 276016632059 1181889484800000 61 NB :=
  (chkN_sound [] sk_nil 2 276016632059 1181889484800000 61 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 16284981291481 69731813376000000 61 NB :=
  (chkN_sound [] sk_nil 2 16284981291481 69731813376000000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near348 : Good 3 79292339 333772800000 25 NB :=
  (good_split (chkN_sound [(2, 66684857099, 290716108800000, 31), (2, 2458062509, 10680729600000, 33), (2, 76199937779, 331436390400000, 33), (2, 2362198071149, 10274861875200000, 33), (2, 3409570577, 14686003200000, 45), (2, 6304295996873, 27169105920000000, 45), (2, 3726739933, 16021094400000, 49), (2, 175156776851, 753325209600000, 49), (2, 8232368511997, 35406618624000000, 49), (2, 4678248001, 20026368000000, 61), (2, 276016632059, 1181889484800000, 61), (2, 16284981291481, 69731813376000000, 61)] (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil)))))))))))) 3 79292339 333772800000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79292339 333772800000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near349 : Good 2 1533751713277 6686493357440000 31 NB :=
  (chkN_sound [] sk_nil 2 1533751713277 6686493357440000 31 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 1752598568917 7623063035520000 33 NB :=
  (chkN_sound [] sk_nil 2 1752598568917 7623063035520000 33 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 2496677878093 10801258500480000 39 NB :=
  (chkN_sound [] sk_nil 2 2496677878093 10801258500480000 39 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 78420123271 337779228160000 45 NB :=
  (chkN_sound [] sk_nil 2 78420123271 337779228160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 144998807928079 624891572096000000 45 NB :=
  (chkN_sound [] sk_nil 2 144998807928079 624891572096000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 85715018459 368486430720000 49 NB :=
  (chkN_sound [] sk_nil 2 85715018459 368486430720000 49 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 4028605867573 17326539044480000 49 NB :=
  (chkN_sound [] sk_nil 2 4028605867573 17326539044480000 49 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 189344475775931 814355011891200000 49 NB :=
  (chkN_sound [] sk_nil 2 189344475775931 814355011891200000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 3 1823723797 7676800640000 25 NB :=
  (good_split (chkN_sound [(2, 1533751713277, 6686493357440000, 31), (2, 1752598568917, 7623063035520000, 33), (2, 2496677878093, 10801258500480000, 39), (2, 78420123271, 337779228160000, 45), (2, 144998807928079, 624891572096000000, 45), (2, 85715018459, 368486430720000, 49), (2, 4028605867573, 17326539044480000, 49), (2, 189344475775931, 814355011891200000, 49)] (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 sk_nil)))))))) 3 1823723797 7676800640000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1823723797 7676800640000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near358 : Good 2 8126699 34636800000 45 NB :=
  (chkN_sound [] sk_nil 2 8126699 34636800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 349448057 1490169600000 45 NB :=
  (chkN_sound [] sk_nil 2 349448057 1490169600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 15026266451 64078080000000 45 NB :=
  (chkN_sound [] sk_nil 2 15026266451 64078080000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 646129457393 2755358227200000 45 NB :=
  (chkN_sound [] sk_nil 2 646129457393 2755358227200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 8882671 37785600000 49 NB :=
  (chkN_sound [] sk_nil 2 8882671 37785600000 49 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 417485537 1776710400000 49 NB :=
  (chkN_sound [] sk_nil 2 417485537 1776710400000 49 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 19621820239 83506176000000 49 NB :=
  (chkN_sound [] sk_nil 2 19621820239 83506176000000 49 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 922225551233 3924791059200000 49 NB :=
  (chkN_sound [] sk_nil 2 922225551233 3924791059200000 49 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 530881337 2253753600000 55 NB :=
  (chkN_sound [] sk_nil 2 530881337 2253753600000 55 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 1491245675633 6330836371200000 55 NB :=
  (chkN_sound [] sk_nil 2 1491245675633 6330836371200000 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 188993 787200000 31 NB :=
  (good_split (chkN_sound [(2, 8126699, 34636800000, 45), (2, 349448057, 1490169600000, 45), (2, 15026266451, 64078080000000, 45), (2, 646129457393, 2755358227200000, 45), (2, 8882671, 37785600000, 49), (2, 417485537, 1776710400000, 49), (2, 19621820239, 83506176000000, 49), (2, 922225551233, 3924791059200000, 49), (2, 530881337, 2253753600000, 55), (2, 1491245675633, 6330836371200000, 55)] (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))))))))) 3 188993 787200000 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 188993 787200000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near369 : Good 2 235674271 1005621760000 45 NB :=
  (chkN_sound [] sk_nil 2 235674271 1005621760000 45 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 10133993653 43264590720000 45 NB :=
  (chkN_sound [] sk_nil 2 10133993653 43264590720000 45 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 435761727079 1860400256000000 45 NB :=
  (chkN_sound [] sk_nil 2 435761727079 1860400256000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 18737754264397 79997233863040000 45 NB :=
  (chkN_sound [] sk_nil 2 18737754264397 79997233863040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 257597459 1097041920000 49 NB :=
  (chkN_sound [] sk_nil 2 257597459 1097041920000 49 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 12107080573 51583825280000 49 NB :=
  (chkN_sound [] sk_nil 2 12107080573 51583825280000 49 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 569032786931 2424462643200000 49 NB :=
  (chkN_sound [] sk_nil 2 569032786931 2424462643200000 49 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 15395558773 65433979520000 55 NB :=
  (chkN_sound [] sk_nil 2 15395558773 65433979520000 55 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 43246124593357 183805282643840000 55 NB :=
  (chkN_sound [] sk_nil 2 43246124593357 183805282643840000 55 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 323367023 1371302400000 61 NB :=
  (chkN_sound [] sk_nil 2 323367023 1371302400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 19078654357 80929696640000 61 NB :=
  (chkN_sound [] sk_nil 2 19078654357 80929696640000 61 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 1125640607063 4774874956800000 61 NB :=
  (chkN_sound [] sk_nil 2 1125640607063 4774874956800000 61 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 66412795816717 281717645306240000 61 NB :=
  (chkN_sound [] sk_nil 2 66412795816717 281717645306240000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 3 5480797 22855040000 31 NB :=
  (good_split (chkN_sound [(2, 235674271, 1005621760000, 45), (2, 10133993653, 43264590720000, 45), (2, 435761727079, 1860400256000000, 45), (2, 18737754264397, 79997233863040000, 45), (2, 257597459, 1097041920000, 49), (2, 12107080573, 51583825280000, 49), (2, 569032786931, 2424462643200000, 49), (2, 15395558773, 65433979520000, 55), (2, 43246124593357, 183805282643840000, 55), (2, 323367023, 1371302400000, 61), (2, 19078654357, 80929696640000, 61), (2, 1125640607063, 4774874956800000, 61), (2, 66412795816717, 281717645306240000, 61)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 sk_nil))))))))))))) 3 5480797 22855040000 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5480797 22855040000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near383 : Good 3 158943113 662822400000 31 NB :=
  (chkN_sound [] sk_nil 3 158943113 662822400000 31 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 3 4609350277 19221875840000 31 NB :=
  (chkN_sound [] sk_nil 3 4609350277 19221875840000 31 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 567493843 2404003840000 55 NB :=
  (chkN_sound [] sk_nil 2 567493843 2404003840000 55 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 1594090204987 6752892129280000 55 NB :=
  (chkN_sound [] sk_nil 2 1594090204987 6752892129280000 55 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 3 202027 839680000 33 NB :=
  (chkN_sound [(2, 567493843, 2404003840000, 55), (2, 1594090204987, 6752892129280000, 55)] (sk_cons near385 (sk_cons near386 sk_nil)) 3 202027 839680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 6262837 26056320000 33 NB :=
  (chkN_sound [] sk_nil 3 6262837 26056320000 33 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 194147947 807772160000 33 NB :=
  (chkN_sound [] sk_nil 3 194147947 807772160000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 4 6517 26240000 21 NB :=
  (good_split (chkN_sound [(3, 149891, 629760000, 25), (3, 3447493, 14510720000, 25), (3, 79292339, 333772800000, 25), (3, 1823723797, 7676800640000, 25), (3, 188993, 787200000, 31), (3, 5480797, 22855040000, 31), (3, 158943113, 662822400000, 31), (3, 4609350277, 19221875840000, 31), (3, 202027, 839680000, 33), (3, 6262837, 26056320000, 33), (3, 194147947, 807772160000, 33)] (sk_cons near315 (sk_cons near335 (sk_cons near348 (sk_cons near357 (sk_cons near368 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near387 (sk_cons near388 (sk_cons near389 sk_nil))))))))))) 4 6517 26240000 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6517 26240000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near391 : Good 2 2395108289 10449324288000 31 NB :=
  (chkN_sound [] sk_nil 2 2395108289 10449324288000 31 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 2630122238009 11448728375040000 33 NB :=
  (chkN_sound [] sk_nil 2 2630122238009 11448728375040000 33 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 5337477462569 23108734649088000 39 NB :=
  (chkN_sound [] sk_nil 2 5337477462569 23108734649088000 39 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 122460947 527864832000 45 NB :=
  (chkN_sound [] sk_nil 2 122460947 527864832000 45 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 226430291003 976549939200000 45 NB :=
  (chkN_sound [] sk_nil 2 226430291003 976549939200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 9736502513129 41991659382528000 45 NB :=
  (chkN_sound [] sk_nil 2 9736502513129 41991659382528000 45 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 6291075161 27077066496000 49 NB :=
  (chkN_sound [] sk_nil 2 6291075161 27077066496000 49 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 13896985030649 59813815742208000 49 NB :=
  (chkN_sound [] sk_nil 2 13896985030649 59813815742208000 49 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 22471529663849 96481946297088000 55 NB :=
  (chkN_sound [] sk_nil 2 22471529663849 96481946297088000 55 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 9913640849 42481122048000 61 NB :=
  (chkN_sound [] sk_nil 2 9913640849 42481122048000 61 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 34509383795369 147877505664768000 61 NB :=
  (chkN_sound [] sk_nil 2 34509383795369 147877505664768000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 3 2847929 11996928000 25 NB :=
  (good_split (chkN_sound [(2, 2395108289, 10449324288000, 31), (2, 2630122238009, 11448728375040000, 33), (2, 5337477462569, 23108734649088000, 39), (2, 122460947, 527864832000, 45), (2, 226430291003, 976549939200000, 45), (2, 9736502513129, 41991659382528000, 45), (2, 6291075161, 27077066496000, 49), (2, 13896985030649, 59813815742208000, 49), (2, 22471529663849, 96481946297088000, 55), (2, 9913640849, 42481122048000, 61), (2, 34509383795369, 147877505664768000, 61)] (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 sk_nil))))))))))) 3 2847929 11996928000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2847929 11996928000 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 2 55087490647 240769847136000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 55087490647 240769847136000 31 1547 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 55087490647 240769847136000 1547 2511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55087490647 240769847136000 2511 NB (by decide +kernel) rfl (by decide))))

private theorem near404 : Good 2 2816601781 12162885504000 45 NB :=
  (chkN_sound [] sk_nil 2 2816601781 12162885504000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 3 65502367 276429216000 25 NB :=
  (good_split (chkN_sound [(2, 55087490647, 240769847136000, 31), (2, 2816601781, 12162885504000, 45)] (sk_cons near403 (sk_cons near404 sk_nil)) 3 65502367 276429216000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65502367 276429216000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near406 : Good 2 5244316009121 22514994685440000 61 NB :=
  (chkN_sound [] sk_nil 2 5244316009121 22514994685440000 61 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 91899820901 394219054080000 63 NB :=
  (chkN_sound [] sk_nil 2 91899820901 394219054080000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 1506554441 6358371840000 25 NB :=
  (good_split (chkN_sound [(2, 5244316009121, 22514994685440000, 61), (2, 91899820901, 394219054080000, 63)] (sk_cons near406 (sk_cons near407 sk_nil)) 3 1506554441 6358371840000 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1506554441 6358371840000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near409 : Good 2 1074173316433 4679777670144000 33 NB :=
  (chkN_sound [] sk_nil 2 1074173316433 4679777670144000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 3 34650752143 146243052192000 25 NB :=
  (good_split (chkN_sound [(2, 1074173316433, 4679777670144000, 33)] (sk_cons near409 sk_nil) 3 34650752143 146243052192000 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34650752143 146243052192000 71 NB (by decide +kernel) rfl (by decide)))

private theorem near411 : Good 2 49718573534147 211095020836800000 63 NB :=
  (chkN_sound [] sk_nil 2 49718573534147 211095020836800000 63 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 3 3590867 14996160000 31 NB :=
  (chkN_sound [(2, 49718573534147, 211095020836800000, 63)] (sk_cons near411 sk_nil) 3 3590867 14996160000 31 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 292515616687 1246517309856000 55 NB :=
  (chkN_sound [] sk_nil 2 292515616687 1246517309856000 55 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 6143973437 26123310720000 61 NB :=
  (chkN_sound [] sk_nil 2 6143973437 26123310720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 362494432783 1541710720992000 61 NB :=
  (chkN_sound [] sk_nil 2 362494432783 1541710720992000 61 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 21387171534197 90961367927040000 61 NB :=
  (chkN_sound [] sk_nil 2 21387171534197 90961367927040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 387486867103 1647074740896000 63 NB :=
  (chkN_sound [] sk_nil 2 387486867103 1647074740896000 63 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 23636698893283 100471994583168000 63 NB :=
  (chkN_sound [] sk_nil 2 23636698893283 100471994583168000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 3 104135143 435388512000 31 NB :=
  (good_split (chkN_sound [(2, 292515616687, 1246517309856000, 55), (2, 6143973437, 26123310720000, 61), (2, 362494432783, 1541710720992000, 61), (2, 21387171534197, 90961367927040000, 61), (2, 387486867103, 1647074740896000, 63), (2, 23636698893283, 100471994583168000, 63)] (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 sk_nil)))))) 3 104135143 435388512000 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 104135143 435388512000 65 NB (by decide +kernel) rfl (by decide)))

private theorem near420 : Good 3 3838513 15995904000 33 NB :=
  (chkN_sound [] sk_nil 3 3838513 15995904000 33 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 3 3688810993 15388059648000 33 NB :=
  (chkN_sound [] sk_nil 3 3688810993 15388059648000 33 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 3 232064237503 962863943712000 39 NB :=
  (chkN_sound [] sk_nil 3 232064237503 962863943712000 39 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 3 5324389 21994368000 45 NB :=
  (chkN_sound [] sk_nil 3 5324389 21994368000 45 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 3 9844795261 40689580800000 45 NB :=
  (chkN_sound [] sk_nil 3 9844795261 40689580800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 3 423326196223 1749652474272000 45 NB :=
  (chkN_sound [] sk_nil 3 423326196223 1749652474272000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near426 : Good 4 123823 499872000 21 NB :=
  (good_split (chkN_sound [(3, 2847929, 11996928000, 25), (3, 65502367, 276429216000, 25), (3, 1506554441, 6358371840000, 25), (3, 34650752143, 146243052192000, 25), (3, 3590867, 14996160000, 31), (3, 104135143, 435388512000, 31), (3, 3838513, 15995904000, 33), (3, 3688810993, 15388059648000, 33), (3, 232064237503, 962863943712000, 39), (3, 5324389, 21994368000, 45), (3, 9844795261, 40689580800000, 45), (3, 423326196223, 1749652474272000, 45)] (sk_cons near402 (sk_cons near405 (sk_cons near408 (sk_cons near410 (sk_cons near412 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 sk_nil)))))))))))) 4 123823 499872000 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 123823 499872000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near427 : Good 2 1569208879 6839193600000 31 NB :=
  (chkN_sound [] sk_nil 2 1569208879 6839193600000 31 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 45507057491 198564587520000 31 NB :=
  (chkN_sound [] sk_nil 2 45507057491 198564587520000 31 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 52000335611 226377308160000 33 NB :=
  (chkN_sound [] sk_nil 2 52000335611 226377308160000 33 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 1612010403941 7017924526080000 33 NB :=
  (chkN_sound [] sk_nil 2 1612010403941 7017924526080000 33 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 2326757993 10030817280000 45 NB :=
  (chkN_sound [] sk_nil 2 2326757993 10030817280000 45 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 100050593699 431553116160000 45 NB :=
  (chkN_sound [] sk_nil 2 100050593699 431553116160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 4302175529057 18557011968000000 45 NB :=
  (chkN_sound [] sk_nil 2 4302175529057 18557011968000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 2543200597 10942709760000 49 NB :=
  (chkN_sound [] sk_nil 2 2543200597 10942709760000 49 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 119530428059 514535331840000 49 NB :=
  (chkN_sound [] sk_nil 2 119530428059 514535331840000 49 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 5617930118773 24183388569600000 49 NB :=
  (chkN_sound [] sk_nil 2 5617930118773 24183388569600000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 3 54110651 227973120000 25 NB :=
  (good_split (chkN_sound [(2, 1569208879, 6839193600000, 31), (2, 45507057491, 198564587520000, 31), (2, 52000335611, 226377308160000, 33), (2, 1612010403941, 7017924526080000, 33), (2, 2326757993, 10030817280000, 45), (2, 100050593699, 431553116160000, 45), (2, 4302175529057, 18557011968000000, 45), (2, 2543200597, 10942709760000, 49), (2, 119530428059, 514535331840000, 49), (2, 5617930118773, 24183388569600000, 49)] (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 sk_nil)))))))))) 3 54110651 227973120000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54110651 227973120000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near438 : Good 2 36091804217 157586419200000 31 NB :=
  (chkN_sound [] sk_nil 2 36091804217 157586419200000 31 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 38580894163 168092180480000 33 NB :=
  (chkN_sound [] sk_nil 2 38580894163 168092180480000 33 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 53515433839 231126748160000 45 NB :=
  (chkN_sound [] sk_nil 2 53515433839 231126748160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 2301163655077 9943703051520000 45 NB :=
  (chkN_sound [] sk_nil 2 2301163655077 9943703051520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 58493613731 252138270720000 49 NB :=
  (chkN_sound [] sk_nil 2 58493613731 252138270720000 49 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 2749199845357 11855751604480000 49 NB :=
  (chkN_sound [] sk_nil 2 2749199845357 11855751604480000 49 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 73428153407 315172838400000 61 NB :=
  (chkN_sound [] sk_nil 2 73428153407 315172838400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 4332261051013 18600450346240000 61 NB :=
  (chkN_sound [] sk_nil 2 4332261051013 18600450346240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 75917243353 325678599680000 63 NB :=
  (chkN_sound [] sk_nil 2 75917243353 325678599680000 63 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 4630951844533 19871647461120000 63 NB :=
  (chkN_sound [] sk_nil 2 4630951844533 19871647461120000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 3 1244544973 5252880640000 25 NB :=
  (good_split (chkN_sound [(2, 36091804217, 157586419200000, 31), (2, 38580894163, 168092180480000, 33), (2, 53515433839, 231126748160000, 45), (2, 2301163655077, 9943703051520000, 45), (2, 58493613731, 252138270720000, 49), (2, 2749199845357, 11855751604480000, 49), (2, 73428153407, 315172838400000, 61), (2, 4332261051013, 18600450346240000, 61), (2, 75917243353, 325678599680000, 63), (2, 4630951844533, 19871647461120000, 63)] (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 sk_nil)))))))))) 3 1244544973 5252880640000 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1244544973 5252880640000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near449 : Good 2 887360565749 3866424115200000 33 NB :=
  (chkN_sound [] sk_nil 2 887360565749 3866424115200000 33 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 1746096597119 7491196723200000 63 NB :=
  (chkN_sound [] sk_nil 2 1746096597119 7491196723200000 63 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 1917843803393 8216151244800000 69 NB :=
  (chkN_sound [] sk_nil 2 1917843803393 8216151244800000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near452 : Good 3 28624534379 120825753600000 25 NB :=
  (good_split (chkN_sound [(2, 887360565749, 3866424115200000, 33), (2, 1746096597119, 7491196723200000, 63), (2, 1917843803393, 8216151244800000, 69)] (sk_cons near449 (sk_cons near450 (sk_cons near451 sk_nil))) 3 28624534379 120825753600000 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28624534379 120825753600000 71 NB (by decide +kernel) rfl (by decide)))

private theorem near453 : Good 3 658364290717 2779001831680000 25 NB :=
  (chkN_sound [] sk_nil 3 658364290717 2779001831680000 25 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 150712278857 643169164800000 49 NB :=
  (chkN_sound [] sk_nil 2 150712278857 643169164800000 49 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 191648162657 815858803200000 55 NB :=
  (chkN_sound [] sk_nil 2 191648162657 815858803200000 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near456 : Good 3 68226473 284966400000 31 NB :=
  (good_split (chkN_sound [(2, 150712278857, 643169164800000, 49), (2, 191648162657, 815858803200000, 55)] (sk_cons near454 (sk_cons near455 sk_nil)) 3 68226473 284966400000 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68226473 284966400000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near457 : Good 3 1978567717 8273524480000 31 NB :=
  (chkN_sound [] sk_nil 3 1978567717 8273524480000 31 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 3 72931747 303964160000 33 NB :=
  (chkN_sound [] sk_nil 3 72931747 303964160000 33 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 70087408867 292413521920000 33 NB :=
  (chkN_sound [] sk_nil 3 70087408867 292413521920000 33 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 3220760053 13364924160000 39 NB :=
  (chkN_sound [] sk_nil 3 3220760053 13364924160000 39 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 101163391 417950720000 45 NB :=
  (chkN_sound [] sk_nil 3 101163391 417950720000 45 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 3 4350025813 17981379840000 45 NB :=
  (chkN_sound [] sk_nil 3 4350025813 17981379840000 45 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 3 187051109959 773208832000000 45 NB :=
  (chkN_sound [] sk_nil 3 187051109959 773208832000000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 4 2352637 9498880000 21 NB :=
  (good_split (chkN_sound [(3, 54110651, 227973120000, 25), (3, 1244544973, 5252880640000, 25), (3, 28624534379, 120825753600000, 25), (3, 658364290717, 2779001831680000, 25), (3, 68226473, 284966400000, 31), (3, 1978567717, 8273524480000, 31), (3, 72931747, 303964160000, 33), (3, 70087408867, 292413521920000, 33), (3, 3220760053, 13364924160000, 39), (3, 101163391, 417950720000, 45), (3, 4350025813, 17981379840000, 45), (3, 187051109959, 773208832000000, 45)] (sk_cons near437 (sk_cons near448 (sk_cons near452 (sk_cons near453 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 sk_nil)))))))))))) 4 2352637 9498880000 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2352637 9498880000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near465 : Good 2 864634092329 3772754588928000 31 NB :=
  (chkN_sound [] sk_nil 2 864634092329 3772754588928000 31 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 988006376609 4301200122624000 33 NB :=
  (chkN_sound [] sk_nil 2 988006376609 4301200122624000 33 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 44208401867 190586913792000 45 NB :=
  (chkN_sound [] sk_nil 2 44208401867 190586913792000 45 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 1900961280281 8199568813824000 45 NB :=
  (chkN_sound [] sk_nil 2 1900961280281 8199568813824000 45 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 48320811343 207912996864000 49 NB :=
  (chkN_sound [] sk_nil 2 48320811343 207912996864000 49 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 2271078133121 9776242373376000 49 NB :=
  (chkN_sound [] sk_nil 2 2271078133121 9776242373376000 49 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 2887939554521 12401143958784000 55 NB :=
  (chkN_sound [] sk_nil 2 2887939554521 12401143958784000 55 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 60658039771 259891246080000 61 NB :=
  (chkN_sound [] sk_nil 2 60658039771 259891246080000 61 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 3578824346489 15337915039488000 61 NB :=
  (chkN_sound [] sk_nil 2 3578824346489 15337915039488000 61 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 62714244509 268554287616000 63 NB :=
  (chkN_sound [] sk_nil 2 62714244509 268554287616000 63 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 3825568915049 16386143065344000 63 NB :=
  (chkN_sound [] sk_nil 2 3825568915049 16386143065344000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near476 : Good 3 1028102369 4331520768000 25 NB :=
  (good_split (chkN_sound [(2, 864634092329, 3772754588928000, 31), (2, 988006376609, 4301200122624000, 33), (2, 44208401867, 190586913792000, 45), (2, 1900961280281, 8199568813824000, 45), (2, 48320811343, 207912996864000, 49), (2, 2271078133121, 9776242373376000, 49), (2, 2887939554521, 12401143958784000, 55), (2, 60658039771, 259891246080000, 61), (2, 3578824346489, 15337915039488000, 61), (2, 62714244509, 268554287616000, 63), (2, 3825568915049, 16386143065344000, 63)] (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 sk_nil))))))))))) 3 1028102369 4331520768000 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1028102369 4331520768000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near477 : Good 2 685744280123 2994163730880000 31 NB :=
  (chkN_sound [] sk_nil 2 685744280123 2994163730880000 31 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 733036989097 3193774646272000 33 NB :=
  (chkN_sound [] sk_nil 2 733036989097 3193774646272000 33 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 3 23646354487 99805457696000 25 NB :=
  (chkN_sound [(2, 685744280123, 2994163730880000, 31), (2, 733036989097, 3193774646272000, 33)] (sk_cons near477 (sk_cons near478 sk_nil)) 3 23646354487 99805457696000 25 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 3 543866153201 2295706007040000 25 NB :=
  (chkN_sound [] sk_nil 3 543866153201 2295706007040000 25 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 3 1296302987 5414400960000 31 NB :=
  (chkN_sound [] sk_nil 3 1296302987 5414400960000 31 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 3 37592786623 157198107872000 31 NB :=
  (chkN_sound [] sk_nil 3 37592786623 157198107872000 31 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 3 1331660768473 5555897305088000 33 NB :=
  (chkN_sound [] sk_nil 3 1331660768473 5555897305088000 33 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 4 44700103 180480032000 21 NB :=
  (chkN_sound [(3, 1028102369, 4331520768000, 25), (3, 23646354487, 99805457696000, 25), (3, 543866153201, 2295706007040000, 25), (3, 1296302987, 5414400960000, 31), (3, 37592786623, 157198107872000, 31), (3, 1331660768473, 5555897305088000, 33)] (sk_cons near476 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 sk_nil)))))) 4 44700103 180480032000 21 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 3 371144955209 1563679627008000 25 NB :=
  (chkN_sound [] sk_nil 3 371144955209 1563679627008000 25 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 4 16136737183 65153317792000 21 NB :=
  (chkN_sound [(3, 371144955209, 1563679627008000, 25)] (sk_cons near485 sk_nil) 4 16136737183 65153317792000 21 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 4 306598006477 1237913039360000 21 NB :=
  (chkN_sound [] sk_nil 4 306598006477 1237913039360000 21 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 3 228781 944640000 31 NB :=
  (chkN_sound [] sk_nil 3 228781 944640000 31 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 3 6634649 27426048000 31 NB :=
  (chkN_sound [] sk_nil 3 6634649 27426048000 31 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 3 244559 1007616000 33 NB :=
  (chkN_sound [] sk_nil 3 244559 1007616000 33 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 3 235021199 969326592000 33 NB :=
  (chkN_sound [] sk_nil 3 235021199 969326592000 33 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 3 7285657169 30049155840000 33 NB :=
  (chkN_sound [] sk_nil 3 7285657169 30049155840000 33 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 3 399601517 1639265280000 39 NB :=
  (chkN_sound [] sk_nil 3 399601517 1639265280000 39 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 3 14785256129 60652846848000 39 NB :=
  (chkN_sound [] sk_nil 3 14785256129 60652846848000 39 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 4 7889 31488000 25 NB :=
  (chkN_sound [(3, 228781, 944640000, 31), (3, 6634649, 27426048000, 31), (3, 244559, 1007616000, 33), (3, 235021199, 969326592000, 33), (3, 7285657169, 30049155840000, 33), (3, 399601517, 1639265280000, 39), (3, 14785256129, 60652846848000, 39)] (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 sk_nil))))))) 4 7889 31488000 25 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 3 5261963 21766080000 31 NB :=
  (chkN_sound [] sk_nil 3 5261963 21766080000 31 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 3 152596927 631941856000 31 NB :=
  (chkN_sound [] sk_nil 3 152596927 631941856000 31 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 3 6713539 27570368000 39 NB :=
  (chkN_sound [] sk_nil 3 6713539 27570368000 39 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 3 9190834891 37771404160000 39 NB :=
  (chkN_sound [] sk_nil 3 9190834891 37771404160000 39 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 3 340060890967 1397542679456000 39 NB :=
  (chkN_sound [] sk_nil 3 340060890967 1397542679456000 39 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 4 181447 725536000 25 NB :=
  (chkN_sound [(3, 5261963, 21766080000, 31), (3, 152596927, 631941856000, 31), (3, 6713539, 27570368000, 39), (3, 9190834891, 37771404160000, 39), (3, 340060890967, 1397542679456000, 39)] (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 sk_nil))))) 4 181447 725536000 25 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 3 2951682358961 12225113034240000 31 NB :=
  (chkN_sound [] sk_nil 3 2951682358961 12225113034240000 31 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 3 129371711 534036480000 33 NB :=
  (chkN_sound [] sk_nil 3 129371711 534036480000 33 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 3 4010523041 16571819520000 33 NB :=
  (chkN_sound [] sk_nil 3 4010523041 16571819520000 33 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 3 3854112642401 15926052595200000 33 NB :=
  (chkN_sound [] sk_nil 3 3854112642401 15926052595200000 33 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 3 154411397 634168320000 39 NB :=
  (chkN_sound [] sk_nil 3 154411397 634168320000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near507 : Good 4 4173281 16688640000 25 NB :=
  (good_split (chkN_sound [(3, 2951682358961, 12225113034240000, 31), (3, 129371711, 534036480000, 33), (3, 4010523041, 16571819520000, 33), (3, 3854112642401, 15926052595200000, 33), (3, 154411397, 634168320000, 39)] (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 sk_nil))))) 4 4173281 16688640000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4173281 16688640000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near508 : Good 3 2975549353 12282881024000 33 NB :=
  (chkN_sound [] sk_nil 3 2975549353 12282881024000 33 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 3 92242029943 381153151776000 33 NB :=
  (chkN_sound [] sk_nil 3 92242029943 381153151776000 33 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 3 2859502928233 11816131545088000 33 NB :=
  (chkN_sound [] sk_nil 3 2859502928233 11816131545088000 33 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 3 131404098847 540062925024000 39 NB :=
  (chkN_sound [] sk_nil 3 131404098847 540062925024000 39 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 4861951657339 19982712065920000 39 NB :=
  (chkN_sound [] sk_nil 3 4861951657339 19982712065920000 39 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 3 177477121087 726609180576000 45 NB :=
  (chkN_sound [] sk_nil 3 177477121087 726609180576000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 4 95985463 383840032000 25 NB :=
  (good_split (chkN_sound [(3, 2975549353, 12282881024000, 33), (3, 92242029943, 381153151776000, 33), (3, 2859502928233, 11816131545088000, 33), (3, 131404098847, 540062925024000, 39), (3, 4861951657339, 19982712065920000, 39), (3, 177477121087, 726609180576000, 45)] (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 sk_nil)))))) 4 95985463 383840032000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 95985463 383840032000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near515 : Good 4 50776309927 203051408416000 25 NB :=
  (chkN_sound [] sk_nil 4 50776309927 203051408416000 25 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 4 1167855128321 4670182394880000 25 NB :=
  (chkN_sound [] sk_nil 4 1167855128321 4670182394880000 25 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 4 9947 39360000 31 NB :=
  (chkN_sound [] sk_nil 4 9947 39360000 31 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 4 288463 1142752000 31 NB :=
  (chkN_sound [] sk_nil 4 288463 1142752000 31 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 4 8365427 33141120000 31 NB :=
  (chkN_sound [] sk_nil 4 8365427 33141120000 31 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 4 242597383 961093792000 31 NB :=
  (chkN_sound [] sk_nil 4 242597383 961093792000 31 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 4 7035324107 27871721280000 31 NB :=
  (chkN_sound [] sk_nil 4 7035324107 27871721280000 31 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 4 204024399103 808279918432000 31 NB :=
  (chkN_sound [] sk_nil 4 204024399103 808279918432000 31 NB (by decide +kernel) rfl (by decide))

private def Seed (p b : ℕ) : Prop :=
  let u := 343 * p ^ b
  let s := 1312000 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 343 * p ^ b = u)
    (hs : 1312000 * sigmaPE p b = s) (hinv : 3849 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds17 {b : ℕ} (hb : 1 ≤ b) (h : 2187 * (343 * 17 ^ b) * 19 ^ 4 < NB) : Seed 17 b := by
  have hb' : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (343 * 17 ^ 9) * 19 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 5831) (s := 23616000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near48 (by decide +kernel)
  · exact seed_of_checks (u := 99127) (s := 402784000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near217 (by decide +kernel)
  · exact seed_of_checks (u := 1685159) (s := 6848640000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near229 (by decide +kernel)
  · exact seed_of_checks (u := 28647703) (s := 116428192000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near282 (by decide +kernel)
  · exact seed_of_checks (u := 487010951) (s := 1979280576000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8279186167) (s := 33647771104000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near290 (by decide +kernel)
  · exact seed_of_checks (u := 140746164839) (s := 572012110080000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near291 (by decide +kernel)
  · exact seed_of_checks (u := 2392684802263) (s := 9724205872672000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near292 (by decide +kernel)

private lemma seeds19 {b : ℕ} (hb : 1 ≤ b) (h : 2187 * (343 * 19 ^ b) * 21 ^ 4 < NB) : Seed 19 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (343 * 19 ^ 8) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 6517) (s := 26240000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near390 (by decide +kernel)
  · exact seed_of_checks (u := 123823) (s := 499872000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near426 (by decide +kernel)
  · exact seed_of_checks (u := 2352637) (s := 9498880000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near464 (by decide +kernel)
  · exact seed_of_checks (u := 44700103) (s := 180480032000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near484 (by decide +kernel)
  · exact seed_of_checks (u := 849301957) (s := 3429121920000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16136737183) (s := 65153317792000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near486 (by decide +kernel)
  · exact seed_of_checks (u := 306598006477) (s := 1237913039360000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near487 (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 2187 * (343 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (343 * 23 ^ 8) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 7889) (s := 31488000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near495 (by decide +kernel)
  · exact seed_of_checks (u := 181447) (s := 725536000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near501 (by decide +kernel)
  · exact seed_of_checks (u := 4173281) (s := 16688640000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near507 (by decide +kernel)
  · exact seed_of_checks (u := 95985463) (s := 383840032000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near514 (by decide +kernel)
  · exact seed_of_checks (u := 2207665649) (s := 8828322048000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 50776309927) (s := 203051408416000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near515 (by decide +kernel)
  · exact seed_of_checks (u := 1167855128321) (s := 4670182394880000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near516 (by decide +kernel)

private lemma seeds29 {b : ℕ} (hb : 1 ≤ b) (h : 2187 * (343 * 29 ^ b) * 31 ^ 4 < NB) : Seed 29 b := by
  have hb' : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (343 * 29 ^ 7) * 31 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 9947) (s := 39360000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near517 (by decide +kernel)
  · exact seed_of_checks (u := 288463) (s := 1142752000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near518 (by decide +kernel)
  · exact seed_of_checks (u := 8365427) (s := 33141120000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near519 (by decide +kernel)
  · exact seed_of_checks (u := 242597383) (s := 961093792000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near520 (by decide +kernel)
  · exact seed_of_checks (u := 7035324107) (s := 27871721280000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near521 (by decide +kernel)
  · exact seed_of_checks (u := 204024399103) (s := 808279918432000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near522 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 2187 * 343 := by
  rw [show 2187 * 343 = 3 ^ 7 * 7 ^ 3 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (750141 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 2187 * (343 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * ((343 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * ((343 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * ((343 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 343 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 750141 ∣ 2187 * (343 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (2187 * (343 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (2187 * (343 * p ^ b)).divisors, d = 1312000 * sigmaPE p b := by
    rw [show 2187 * (343 * p ^ b) = 750141 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig750141]
  have small : 2187 * (343 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 2187 * (343 * p ^ b) * (p+2) ^ 4 =
      2187 * (343 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (2187 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h37 : 37 ≤ q1 := prime_gap hp1 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q2 := prime_gap hp2 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q3 := by omega
  have h47 : 47 ≤ q4 := prime_gap hp4 (a := 45) (by omega) (by decide)
  have s0 : ∑ d ∈ (2187 * 343).divisors, d = 1312000 := sig750141
  have s1 := sig_step (e := e0) hp0 (nd250 q0 hp0 (by omega)) s0
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 31) h31 e0).le
  have s2 := sig_step (e := e1) hp1 (nd_step hp1 hp0 (by omega) (nd250 q1 hp1 (by omega))) s1
  have b1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 37) h37 e1).le
  have s3 := sig_step (e := e2) hp2 (nd_step hp2 hp1 (by omega) (nd_step hp2 hp0 (by omega) (nd250 q2 hp2 (by omega)))) s2
  have b2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) h41 e2).le
  have s4 := sig_step (e := e3) hp3 (nd_step hp3 hp2 (by omega) (nd_step hp3 hp1 (by omega) (nd_step hp3 hp0 (by omega) (nd250 q3 hp3 (by omega))))) s3
  have b3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) h43 e3).le
  have s5 := sig_step (e := e4) hp4 (nd_step hp4 hp3 (by omega) (nd_step hp4 hp2 (by omega) (nd_step hp4 hp1 (by omega) (nd_step hp4 hp0 (by omega) (nd250 q4 hp4 (by omega)))))) s4
  have b4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 47) h47 e4).le
  have hprod := Nat.mul_le_mul_left 1312000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (1312000 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 ≤ (2 * (2187 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by
    calc (1312000 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 =
          1312000 * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ 1312000 * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (1312000 * 95041567) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (1500282 * 83462400) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (2187 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 2187 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, ha_eq⟩
  have he3 : e3 = 7 := (he3_eq rfl).symm
  have ha : a = 3 := (ha_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 2187 * (343 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
