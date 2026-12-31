import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1

/-!
Fang, Theorem 1.1. Nine distinct primes with exponent one at 3, divisible by 7 and coprime to 5.

Order the nine prime powers as 3, 7^i, x^j, k^b and five larger powers.
Geometric bounds leave nine pairs (x,k). If 7 or x repeats, it is
enough to check two starting products per pair. A short subset sum
coprime term by term to the next multiplier represents any residue
modulo that multiplier. Lifting the rest proves coverage up to half
the enlarged product. Deficiency and complementation finish the interval.
For the other prefixes compute an interval on four or five prime powers.
Extend it over the remaining factors.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
open Nat renaming not_le → notLe, le_mul_of_pos_right → leMulR, dvd_of_mod_eq_zero → dvdOfMod
open Bool renaming and_eq_true → andTrue, false_or → dropFalse
open List renaming all_eq_true → allTrue, mem_cons → inCons
open Nat renaming
  mul_le_mul → mulLE,
  mul_le_mul_left → mulL,
  mul_le_mul_right → mulR,
  pow_le_pow_left → powL,
  pow_le_pow_right → powR,
  le_of_succ_le → leStep,
  le_self_pow → lePow,
  mul_lt_mul_of_pos_right → mulLtR,
  mul_lt_mul_of_pos_left → mulLtL,
  mem_properDivisors → memPD,
  lt_of_mul_lt_mul_right → ltMulR

open List renaming not_mem_nil → noNil, forall_mem_cons → forCons

namespace SingleThreeSevenNine
open Bool renaming or_eq_true → orT
open Nat renaming Prime → primeN, le_of_lt_succ → ltS, dvd_of_mem_primeFactors → dvdPF
open Finset renaming sum_insert → sumIns, sdiff_subset → diffSub, sum_sdiff → sumDiff

open Bool renaming or_self → orB
open Nat renaming gcd → gcdN, mul_mod → mulMod, sub_add_cancel → subCan, le_of_dvd → leD, mul_pos → mulP, mul_div_cancel_left → divCancel

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false

private abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e <;> simp [sigmaPE]

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [sigmaPE, Finset.sum_range_succ, *]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    totalD (p ^ e) = sigmaPE p e := by
  rw [totalD, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    conv_lhs => rw [sigmaPE, ih]
    rw [sigmaPE, Nat.mul_add, ← pow_succ', Nat.add_assoc]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    totalD (a * b) = totalD a * totalD b := by
  simpa [totalD, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    totalD n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [totalD, ← Nat.insert_self_properDivisors hn.ne', sumIns Nat.self_notMem_properDivisors]
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < totalD n)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = totalD n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, diffSub, ?_⟩
  have hsdiff := sumDiff (f := λ d : ℕ => d) hT
  omega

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
  | nil => simpa [pushIv, ValidIvs] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [ValidIvs, forCons] at hacc
    rw [pushIv]
    split <;> simp only [ValidIvs, forCons]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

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
      ValidIvs S (mergeIvsRev fuel xs ys acc) := by
  intro fuel
  induction fuel with
  | zero =>
    simp only [mergeIvsRev, ValidIvs, List.forall_mem_append]
    exact λ _ _ _ h k r ↦ ⟨⟨h,k⟩,r⟩
  | succ n ih =>
    intro xs ys a hx hy ha
    cases xs <;> cases ys <;> simp only [mergeIvsRev]
    · exact ha
    all_goals try split
    all_goals
      apply ih <;> first | assumption | refine validIvs_pushIv ?_ ha | skip
    all_goals
      simp only [ValidIvs, forCons] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sumIns (λ u ↦ hx (hT u)), hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [subsetSumIvs, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (List.nodup_cons.mp h).1)
      (validIvs_subsetSumIvs xs (List.nodup_cons.mp h).2)

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (allTrue.mp hc iv hiv)
  simp only [andTrue, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (λ v ↦ q * v), ?_, ?_⟩
  · intro x hx
    rw [memPD]
    rcases Finset.mem_union.mp hx with hx | hx
    · have dx := (Nat.mem_divisors.mp (hU hx)).1.trans hAB
      exact ⟨dx.trans (dvd_mul_left B q),
        (leD hB dx).trans_lt (by simpa using mulLtR hq.one_lt hB)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have h := memPD.mp (hV hv)
      exact ⟨Nat.mul_dvd_mul_left q h.1, mulLtL h.2 hq.pos⟩
  · have hd : Disjoint U (V.image (λ v ↦ q * v)) := by
      rw [Finset.disjoint_left]
      intro x hx hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact hqA ((dvd_mul_right q v).trans (Nat.mem_divisors.mp (hU hx)).1)
    rw [Finset.sum_union hd, Finset.sum_image
      (λ _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    totalD (A * q ^ j) = totalD A * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

/- ### Subset sums grow along a coprime prime power (threshold 210) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 210 ≤ t → t + 210 + A ≤ totalD A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- Index the short divisor lists by the common factor 3*7*x*k.
private def choices : List ℕ := [3003,3927,4389,5313,6699,4641,5187,6279,6783]

private def holes (w : ℕ) : List ℕ :=
  if w = 3003 then [2,5,6,9,26,30] else
  if w = 3927 then [2,5,6,9,13,16,23,26,30,67] else
  if w = 4389 then [2,5,6,9,13,16,17,46,49] else
  if w = 5313 then [2,5,6,9,13,16,17,20,46,49,50,53,82,86,159,163] else
  if w = 6699 then [2,5,6,9,13,16,17,20,23,26,27,38,46,49,56,59,67,79,82,100,103,133,136,166,169,187,190,202] else
  if w = 4641 then [2,5,6,9,12,15,19,26,36] else
  if w = 5187 then [2,5,6,9,12,15,18] else
  if w = 6279 then [2,5,6,9,12,15,18,19,88,179] else
  [2,5,6,9,12,13,14,15,16,33,34,35,53,56,63,66,110,113]

private def short (w : ℕ) : List ℕ :=
  if w = 3003 then [1,3,7,11,13,21,33,39,77,91,143] else
  if w = 3927 then [1,3,7,11,17,21,33,51,77,119,187] else
  if w = 4389 then [1,3,7,11,19,21,33,57,77,133,209] else
  if w = 5313 then [1,3,7,11,21,23,33,69,77,161] else
  if w = 6699 then [1,3,7,11,21,29,33,77,87,203] else
  if w = 4641 then [1,3,7,13,17,21,39,51,91,119] else
  if w = 5187 then [1,3,7,13,19,21,39,57,91,133] else
  if w = 6279 then [1,3,7,13,21,23,39,69,91,161] else
  [1,3,7,17,19,21,51,57,119,133]

private def anchor (w : ℕ) : ℕ := w

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (w b : ℕ) : ℕ :=
  if !bad w (b-1) then 1 else if !bad w (b-2) then 2 else if !bad w (b-3) then 3 else if !bad w (b-4) then 4 else 5

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (anchor w % d = 0 ∧ d < 1287)) &&
    (List.range 210).all (λ b ↦ if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5)
    else containedB [(b,b)] (subsetSumIvs (short w)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma small_table : choices.all smallOK = true := by
  apply allTrue.mpr
  intro w hw
  simp only [choices,inCons,noNil,orF] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, anchor w % d = 0 ∧ d < 1287) ∧
    ∀ b < 210, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := allTrue.mp small_table w hw
  simpa only [smallOK,andTrue,decide_eq_true_eq,allTrue,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 210) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

private lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : anchor w ∣ B) (hB : 1287 ≤ B)
    (hb : b < 210) (hbad : bad w b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ B.properDivisors := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact memPD.mpr ⟨dvd_trans (dvdOfMod h0) hP0, by omega⟩
  have h0 : containedB [(b,b)] (subsetSumIvs (short w)) = true := by
    simpa [hbad] using ht b hb
  exact validIvs_contained (validIvs_sub hsub (validIvs_subsetSumIvs _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

private lemma half_core {w A q B : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 6 * q + 419 + A ≤ totalD A)
    (h2 : totalD A + 420 * q + q * A ≤ q * totalD A)
    (hmono : totalD A + B ≤ totalD B + A)
    (t : ℕ) (ht : 210 ≤ t)
    (ht2 : 2 * t + q * B ≤ totalD A + q * totalD B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 210) q
  have hml := Nat.mod_lt (t - 210) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 210 ≤ a ∧ a ≤ 6 * q + 209 ∧
      (b < 210 → bad w b = false) ∧ q * b + 210 ≤ t := by
    by_cases hbad : (t - 210) / q < 210 ∧ bad w ((t - 210) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 210) / q) ≤ q * 5 := mulL q hb3
      have hqb : q * shf w ((t - 210) / q) ≤ q * ((t - 210) / q) := mulL q hb2
      have hsub : q * ((t - 210) / q - shf w ((t - 210) / q)) =
          q * ((t - 210) / q) - q * shf w ((t - 210) / q) := Nat.mul_sub _ _ _
      exact ⟨210 + (t - 210) % q + q * shf w ((t - 210) / q), (t - 210) / q - shf w ((t - 210) / q),
        by omega, by omega, by omega, λ _ ↦ hb1, by omega⟩
    · refine ⟨210 + (t - 210) % q, (t - 210) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 210) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 210 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * totalD B < q * (b + 210 + B) :=
        mulLtL (by omega) hq.pos
      have e2 : q * (totalD A + B) ≤ q * (totalD B + A) :=
        mulL q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {w A q : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 6 * q + 419 + A ≤ totalD A)
    (h2 : totalD A + 420 * q + q * A ≤ q * totalD A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := mulP (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := leMulR A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : totalD (A * q ^ (j + 1)) =
        totalD A + q * totalD (A * q ^ j) := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ totalD A := by omega
    have hmono : totalD A + A * q ^ j ≤ (totalD (A * q ^ j)) + A := by
      rw [hσB]
      have k1 : totalD A * q ^ j ≤ totalD A * sigmaPE q j :=
        mulL _ hXY
      have k2 : (totalD A - A) * 1 ≤ (totalD A - A) * q ^ j :=
        mulL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ totalD A * q ^ j := mulR _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact mulP hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        totalD A + q * totalD (A * q ^ j)
    · exact half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (totalD A + q * (totalD (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, diffSub, ?_⟩
      have := sumDiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1620/1000 -/

private lemma grow' {w A q : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 6 * q + 419 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 420 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1620 * A) ≤ q * (1000 * totalD A) := mulL q hr
    have k2 : 13 * totalD A ≤ q * totalD A := mulR _ hlo
    have k3 : q * 1287 ≤ q * A := mulL q hA
    have e1 : q * (1620 * A) = 1620 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1620 * (A * q ^ e) = (1620 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mulR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mulL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

private lemma grow {w A q : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * totalD A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 10 * q + 720 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, andTrue, Nat.blt_eq] at h
    rcases inCons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, andTrue] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H2.R1.H1.lean#L859-L870 (via LTS Wiki)
private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [sumIns (λ h ↦ hv (ht h)), hs]
    omega

-- The sorted tail of small divisors supplies an initial interval.
-- A larger divisor may extend it whenever the translated interval touches it.
private def buildInterval : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, high =>
    if x ≤ 900 then containedB [(210,high)] (subsetSumIvs (x::xs))
    else decide (210+x ≤ high-x+1) && buildInterval xs (high-x)

private lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 210 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [buildInterval] at hc
  | cons x xs ih =>
    rw [buildInterval] at hc
    split at hc
    · exact validIvs_contained (validIvs_subsetSumIvs _ hd) hc _ (List.mem_singleton_self _)
    · rw [andTrue] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact subsetSumIntervalInsert (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (of_decide_eq_true htouch) t ht (by omega)

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 420) ||
    buildInterval ((divsS fs).filter (λ d ↦ decide (d < P))) (S - P - 210)) &&
  decide (1620 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1620 * P ≤ 1000 * totalD P := by
  unfold baseOK at hok
  simp only [andTrue, orT] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ((divsS fs).filter (λ d ↦ decide (d < P))).toFinset ⊆ P.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (allTrue.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact memPD.mpr ⟨dvdOfMod h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · obtain ⟨U,hu,hs⟩ := buildInterval_ok ((nodup_of_descB hnd).filter _) hc t ht (by omega)
    exact ⟨U,hu.trans hv,hs⟩

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (w A S : ℕ) : Prop where
  lower : 1287 ≤ A
  member : w ∈ choices
  factor : anchor w ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1620 * A ≤ 1000 * totalD A

private lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 10*p+720 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (leMulR _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {w n : ℕ} (hc : w ∈ choices) (hn : 1287 ≤ n) (hd : anchor w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, totalD n = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := totalD n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 210 with h | h
    · apply small_rep hc hd hn h
      by_contra he
      have hb : e ∈ holes w := List.contains_iff_mem.mp (show bad w e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13

private def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 17 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 17 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

set_option maxHeartbeats 750000 in
private lemma wide_ok {q : ℕ} (hq : q.Prime) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wide
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 128 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

private def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

private lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, andTrue] at h
    rcases Nat.eq_or_lt_of_le (ltS hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- If U is the final prime power and V is its divisor sum then
-- V-1 is the prime times V-U. This gives an exact divisibility test.
private def rejectPower (r R T e : ℕ) : Bool :=
  let U := R/r^e
  let V := T/sigmaPE r e
  R % r^e != 0 || T % sigmaPE r e != 0 || decide (V ≤ U) || (V-1) % (V-U) != 0

-- If R = r*s and T = (r+1)*(s+1) then the discriminant is (s-r)^2.
private def badSquare (R T : ℕ) : Bool :=
  let D := (T-R-1)^2 - 4*R
  decide (D.sqrt ^ 2 + 4*R ≠ (T-R-1)^2)

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
private def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && ((decide (R < (R/(T-R))^3) && badSquare R T) ||
    (decide (cap < 400) &&
    ((decide (128 ≤ lo) && gcdN wide R != 1) ||
      scan (λ j ↦
        let r := l+2*j
        R % r != 0 || scan (λ d ↦ rejectPower r R T (d+1)) 8) ((cap+2-l)/2))))

-- A Bézout coefficient w with 2*A*w = g modulo S, for g = gcd(2*A,S),
-- forces g*R = -t*w modulo S. Check the coefficient before using it.
private def reject (lo A S t g x : ℕ) : Bool :=
  let R := x / g
  decide (g * (10^21 / A) < x) || x % g != 0 || (2*A*R+t) % S != 0 ||
    gcdN wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

private def residueTest (lo A S t : ℕ) : Bool :=
  let g := gcdN (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := (t*w) % S
  let n := (g * (10^21 / A) + S) / S
  decide (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) || t % g != 0 || (decide (n ≤ if lo = 0 then 128 else if 10^21/A < (S/(2*A-S))^3 then 4608 else 10) && (2*A*w % S == g % S) &&
    scan (λ j ↦ reject lo A S t g (S*(j+1)-m)) n)

private def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

private lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mulMod, h1, h2]
    · right; rw [mulMod, h2, mul_zero, Nat.zero_mod]
  · right; rw [mulMod, h1, zero_mul, Nat.zero_mod]

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 17 ≤ p) (i : ℕ) :
    Clean (p^i) (sigmaPE p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ sigmaPE p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ sigmaPE p i % 4 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [mulMod, hi, hp4, Nat.add_mod, mulMod p, hp4, hs]
          decide
        · left
          rw [mulMod, hi, hp4, Nat.add_mod, mulMod p, hp4, hs]
          decide
    exact aux.imp And.left And.right

private lemma residue_false {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) (hxtra : extra lo R T = false) : residueTest lo A S t = false := by
  let g := gcdN (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := t*w % S
  have hg : gcdN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ht
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject lo A S t g (g * R) = false := by
    have hcop : gcdN wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mulL g hcap)
    simp only [reject, divCancel _ hg0, hcop, bne_self_eq_false,
      Nat.mod_eq_zero_of_dvd (dvd_mul_right g R), Nat.mod_eq_zero_of_dvd (dvd_mul_right S T),
      decide_eq_false H, dropFalse, ← h, divCancel _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest lo A S t = true := by simpa using he
  have hpar : ¬ (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) := by
    rintro ⟨hm4,hn4⟩
    have hr2 : ¬ 2 ∣ R := by
      intro h2
      have hdiv := Nat.dvd_gcd (by decide : 2 ∣ wheel) h2
      rw [show gcdN wheel R = 1 from hw.1] at hdiv
      omega
    have hm : 4 ∣ S*T := (dvdOfMod hm4).mul_right T
    obtain ⟨k,hk⟩ := (show Odd R from Nat.odd_iff.mpr (by omega))
    rw [h, hk, show 2*A*(2*k+1)+t = 4*(A*k)+(2*A+t) by ring] at hm
    omega
  simp only [residueTest, decide_eq_false hpar, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, dropFalse,
    andTrue, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ g [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ g * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := mulP hg0 hr
  have hlim := mulL g hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp only [this, mul_zero] at hk
    omega
  have hk1 : k ≤ (g * (10^21 / A) + S) / S := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k]
    omega
  have hj := scan_ok hscan (i := k-1) (show k-1 < (g * (10^21 / A) + S) / S by omega)
  change reject lo A S t g (S*(k-1+1)-m) = true at hj
  rw [subCan hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

private def first (x k i j b : ℕ) := 3 * 7^i * x^j * k^b
private def firstSum (x k i j b : ℕ) := 4 * sigmaPE 7 i * sigmaPE x j * sigmaPE k b
private def trial4 (x k i j b : ℕ) :=
  baseOK (first x k i j b) (firstSum x k i j b) [(3,1),(7,i),(x,j),(k,b)]
private def trial5 (x k i j b p d : ℕ) :=
  baseOK (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) [(3,1),(7,i),(x,j),(k,b),(p,d)]

private def pairs : List (ℕ × ℕ) := [(11, 13),(11, 17),(11, 19),(11, 23),(11, 29),(13, 17),(13, 19),(13, 23),(17, 19)]
private def fifths : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

private def following (k : ℕ) : ℕ :=
  if k < 17 then 17 else
  if k < 19 then 19 else
  if k < 23 then 23 else
  if k < 29 then 29 else
  if k < 31 then 31 else
  if k < 37 then 37 else
  if k < 41 then 41 else
  if k < 43 then 43 else
  if k < 47 then 47 else
  if k < 53 then 53 else
  if k < 59 then 59 else
  if k < 61 then 61 else
  if k < 67 then 67 else
  if k < 71 then 71 else
  if k < 73 then 73 else
  if k < 79 then 79 else
  if k < 83 then 83 else
  if k < 89 then 89 else
  97

private def tailSize (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  let v := following s
  p*q*r*s*v

private def tailDen (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  let v := following s
  (p-1)*(q-1)*(r-1)*(s-1)*(v-1)

private def prune (A S k : ℕ) : Bool :=
  decide (10^21 ≤ A * tailSize k ∨ 2*A ≤ S ∨ S * tailSize k ≤ 2*A*tailDen k)

private def prune5 (A S p : ℕ) : Bool :=
  decide (10^21 ≤ A * (p+2)^4 ∨ 2*A ≤ S ∨ S * (p+2)^4 ≤ 2*A*(p+1)^4)

-- Once 7 or x occurs at least twice we only need one small base per
-- support and repeated prime. Short divisors coprime to q give a
-- representative of every residue class modulo q.
private def digits (w q : ℕ) := (short w).filter (λ d ↦ w/q % d == 0)

private def complete (w q : ℕ) : Bool :=
  let D := digits w q
  decide (q ≤ 29 ∧ 0 < w/q ∧ w/q ∣ w ∧ ¬q ∣ w/q ∧ D.Nodup) &&
    scan (λ r ↦ (List.range 97).any (λ a ↦
      a % q == r && containedB [(a,a)] (subsetSumIvs D))) q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
private lemma complete_table {x k : ℕ} (hm : (x,k) ∈ pairs) :
    complete (21*x*k) 7 = true ∧ complete (21*x*k) x = true ∧
    complete (21*x*k) k = true := by
  have h : pairs.all (λ z ↦ complete (21*z.1*z.2) 7 &&
    complete (21*z.1*z.2) z.1 && complete (21*z.1*z.2) z.2) = true := by decide +kernel
  simpa only [andTrue,and_assoc] using allTrue.mp h _ hm

private def Half (w A : ℕ) : Prop := 20000 ≤ A ∧ w ∣ A ∧
  ∀ t, 210 ≤ t → 2*t ≤ A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private lemma half_mul {w A q : ℕ} (hc : complete w q = true)
    (hq : q.Prime) (h : Half w A) : Half w (q*A) := by
  obtain ⟨ha,hw,hi⟩ := h
  have hl := Nat.le_mul_of_pos_left A hq.pos
  refine ⟨ha.trans hl,hw.mul_left _,?_⟩
  intro t ht hhi
  by_cases ht' : 2*t ≤ A
  · obtain ⟨U,hu,hz⟩ := hi t ht ht'
    refine ⟨U,?_,hz⟩
    intro d hd
    obtain ⟨hdv,hle⟩ := memPD.mp (hu hd)
    exact memPD.mpr ⟨hdv.mul_left _,by omega⟩
  simp only [complete,andTrue,decide_eq_true_eq] at hc
  obtain ⟨⟨h29,hpos,hfactor,hnd,hn⟩,hr⟩ := hc
  obtain ⟨a,hmem,hgood⟩ := List.any_eq_true.mp (scan_ok hr (Nat.mod_lt t hq.pos))
  simp only [andTrue,beq_iff_eq] at hgood
  have ham := List.mem_range.mp hmem
  have hd : (digits w q).toFinset ⊆ (w/q).divisors := by
    intro d hm
    have hx := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
    exact Nat.mem_divisors.mpr ⟨dvdOfMod (eq_of_beq hx),by omega⟩
  obtain ⟨U,hu,hs⟩ := validIvs_contained
    (validIvs_sub hd (validIvs_subsetSumIvs _ hn)) hgood.2 _ (List.mem_singleton_self _) a le_rfl le_rfl
  have hdv : q ∣ t-a := dvdOfMod (by
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod t q
    rw [hgood.1] at h1
    have he : t-a = q*(t/q-a/q) := by rw [Nat.mul_sub]; omega
    rw [he,Nat.mul_mod_right])
  obtain ⟨b,hb⟩ := hdv
  have hb' : a+q*b = t := by omega
  have hlo : 210 ≤ b := by
    by_contra! hn'
    have hz := mulLE h29 (by omega : b ≤ 209)
    omega
  have htop : 2*b ≤ A := Nat.le_of_mul_le_mul_left (by
    rw [← mulA,mul_comm q 2,mulA]
    omega) hq.pos
  obtain ⟨V,hv,hs'⟩ := hi b hlo htop
  obtain ⟨T,huv,hsum⟩ := combine hpos hq hnd (dvd_trans hfactor hw) (by omega) hu hv
  exact ⟨T,huv,by rwa [hsum,hs,hs']⟩

private lemma half_pow {w A q : ℕ} (hc : complete w q = true)
    (hq : q.Prime) (h : Half w A) (i : ℕ) : Half w (A*q^i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ,← mulA,mul_comm _ q]
    exact half_mul hc hq ih

private lemma pp_of_half {w A S : ℕ} (h : Half w A) (hd : S < 2*A)
    (hs : totalD A = S) : PP A := by
  obtain ⟨ha,_,hi⟩ := h
  have hb := sum_div_split (show 0 < A by omega)
  intro t ht hu
  by_cases hlow : 2*t ≤ A
  · exact hi t ht hlow
  obtain ⟨U,hu',hz⟩ := hi (S-A-t) (by omega) (by omega)
  refine ⟨A.properDivisors \ U,diffSub,?_⟩
  have := sumDiff (f := λ d : ℕ => d) hu'
  omega

private lemma first_free {x k p : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hp : p.Prime) (hl : k < p) (i j b : ℕ) :
    ¬ p ∣ first x k i j b :=
  ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp
    (λ hm ↦ absurd (leD (by decide : 0 < 3) hm) (by omega))
    (ndvd_pow hp (by decide : primeN 7) (by omega)))
    (ndvd_pow hp hx (by omega))) (ndvd_pow hp hk (by omega))

private lemma first_sum {x k : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (i j b : ℕ) :
    totalD (first x k i j b) = firstSum x k i j b := by
  have h7 : primeN 7 := by decide
  have hsmall (p : ℕ) (hp : 7 ≤ p) : ¬ p ∣ 3 :=
    λ hm ↦ absurd (leD (by decide : 0 < 3) hm) (by omega)
  have hn : ¬ x ∣ 3*7^i := ndvd_mul2 hx (hsmall x (by omega)) (ndvd_pow hx h7 (by omega))
  have hn' : ¬ k ∣ 3*7^i*x^j :=
    ndvd_mul2 hk (ndvd_mul2 hk (hsmall k (by omega)) (ndvd_pow hk h7 (by omega)))
      (ndvd_pow hk hx (by omega))
  have h3 : totalD (3:ℕ) = 4 := by
    simpa only [pow_one,show sigmaPE 3 1 = 4 by decide] using sum_divisors_prime_pow_eq_sigmaPE (by decide : primeN 3) 1
  rw [first,firstSum,sig_mul_pow hk hn' b,sig_mul_pow hx hn j,
    sig_mul_pow h7 (hsmall 7 le_rfl) i,h3]

private lemma first_min {x k i j b : ℕ} (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) : 3003 ≤ first x k i j b :=
  mulLE (mulLE (mulLE (le_refl 3)
    (lePow (by omega : i ≠ 0) 7)) (hx0.trans (lePow (by omega : j ≠ 0) x)))
    ((by omega : 13 ≤ k).trans (lePow (by omega : b ≠ 0) k))

private lemma first_factor {x k i j b : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) :
    21*x*k ∣ first x k i j b :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3)
    (dvd_pow_self 7 (by omega : i ≠ 0))) (dvd_pow_self x (by omega : j ≠ 0)))
    (dvd_pow_self k (by omega : b ≠ 0))

private lemma launch {x k i j : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ha : 20000 ≤ first x k i j 1) (h : trial4 x k i j 1 = true) :
    Half (21*x*k) (first x k i j 1) := by
  obtain ⟨hc,hr⟩ := pp_of_baseOK (first_sum hx hk hx0 hk0 i j 1) h
  exact ⟨ha,first_factor hi hj le_rfl,λ t ht hl ↦ hc t ht (by omega)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 28000000 in
private lemma launches {x k : ℕ} (hm : (x,k) ∈ pairs) :
    (20000 ≤ first x k 2 1 1 ∧ trial4 x k 2 1 1 = true) ∧
    (20000 ≤ first x k 1 2 1 ∧ trial4 x k 1 2 1 = true) := by
  have h : pairs.all (λ z ↦ (decide (20000 ≤ first z.1 z.2 2 1 1) && trial4 z.1 z.2 2 1 1) &&
    (decide (20000 ≤ first z.1 z.2 1 2 1) && trial4 z.1 z.2 1 2 1)) = true := by decide +kernel
  simpa only [andTrue,decide_eq_true_eq] using allTrue.mp h _ hm

private lemma advance {x k i j b c d : ℕ} (hm : (x,k) ∈ pairs) (hx : x.Prime)
    (hk : k.Prime) (hi : c ≤ i) (hj : d ≤ j) (hb : 1 ≤ b)
    (h : Half (21*x*k) (first x k c d 1)) : Half (21*x*k) (first x k i j b) := by
  obtain ⟨h7,hx',hk'⟩ := complete_table hm
  have hh := half_pow hk' hk (half_pow hx' hx
    (half_pow h7 (by decide : primeN 7) h (i-c)) (j-d)) (b-1)
  have he : first x k c d 1 * 7^(i-c) * x^(j-d) * k^(b-1) = first x k i j b := by
    calc
      _ = 3 * 7^(c+(i-c)) * x^(d+(j-d)) * k^(1+(b-1)) := by
        unfold first
        simp only [pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,Nat.add_sub_of_le hb]; rfl
  rwa [he] at hh

private lemma repeated {x k i j b : ℕ} (hm : (x,k) ∈ pairs) (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hr : 2 ≤ i ∨ 2 ≤ j) (hd : firstSum x k i j b < 2*first x k i j b) :
    PP (first x k i j b) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := launches hm
  apply pp_of_half (w := 21*x*k) _ hd (first_sum hx hk hx0 hk0 i j b)
  rcases hr with h|h
  · exact advance hm hx hk h hj hb (launch hx hk hx0 hk0 (by decide) le_rfl h1 h2)
  · exact advance hm hx hk hi h hb (launch hx hk hx0 hk0 le_rfl (by decide) h3 h4)

private def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest (if m = 2 then p else 0) A S t

private def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

private def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The final upper bound is always checked in expand.
private def seek (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outside A S m mid then seek A S m fuel l mid else seek A S m fuel mid u

private def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

private def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := max 2 (seek A S m 14 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    gcdN wheel p != 1 || (decide (128 ≤ p) && gcdN wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else if 10^21 ≤ A * p^(m+2) then 2 else if 10^21 ≤ A * p^(m+3) then 3 else 10)) ((cap+1-l)/2)

private def finalTest (t r A S : ℕ) : Bool :=
  let D := 2*A-S
  let l := max (r+2) ((S-t)/D)
  decide (2*A ≤ S) || scan (λ i ↦
    let s := l+i
    (S-t) % s != 0 || scan (λ j ↦ decide (10^21 ≤ A*s^(j+1) ∨ S*sigmaPE s (j+1) ≠ 2*A*s^(j+1)+t)) 8)
    (2*A/D+1-l)

-- For the one prefix where the penultimate prime could exceed 32768,
-- size forces both exponents to be one. Test both possible excesses
-- simultaneously using the exact linear equation for the last prime.
private def exceptional (A S t : ℕ) : Bool :=
  decide (A = 49766871 ∧ S = 99532800 ∧ (t = 6 ∨ t = 30))

private def afterR (t r A S : ℕ) : Bool :=
  let l := max 29 (r+2)
  below A S 2 l || cut A S t 2 l || exceptional A S t || expand A S 2 l (finalTest t)

private def afterQ (z c p t q A S : ℕ) : Bool :=
  let l := max 23 (q+2)
  (q/2+3*p) % c != z || cut A S t 3 l || expand A S 3 l (afterR t)

private def afterP (z c t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  cut A S t 4 l || expand A S 4 l (afterQ z c p t)

private def row (x k z c A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes (21*x*k)).all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP z c t))

-- A small number of prefixes need one further prime to fill the interval.
private def begins (x k i j b : ℕ) : Bool :=
  trial4 x k i j b || fifths.all (λ p ↦ decide (p < k+2) ||
    scan (λ d ↦ prune5 (first x k i j b*p^(d+1))
      (firstSum x k i j b*sigmaPE p (d+1)) p || trial5 x k i j b p (d+1)) 9)

private def initial (x k i : ℕ) : Bool :=
  scan (λ j ↦ scan (λ b ↦
    let A := first x k i (j+1) (b+1)
    let S := firstSum x k i (j+1) (b+1)
    prune A S k || (decide (1620*A ≤ 1000*S) &&
      (decide (2 ≤ i ∨ 2 ≤ j+1) || begins x k i (j+1) (b+1)))) 10) 11

-- Split the longest searches by the residue of q/2 + 3*p.
private def groups (x k i : ℕ) : ℕ :=
  (if x = 11 ∧ k = 13 ∧ i = 1 then 12 else
   if x = 11 ∧ k = 13 ∧ i = 2 then 6 else
   if x = 11 ∧ k = 13 ∧ i = 3 then 3 else
   if x = 11 ∧ k = 13 ∧ i = 4 then 2 else
   if x = 11 ∧ k = 17 ∧ i = 1 then 10 else
   if x = 11 ∧ k = 17 ∧ i = 2 then 4 else
   if x = 11 ∧ k = 17 ∧ i = 3 then 6 else
   if x = 11 ∧ k = 17 ∧ i = 4 then 2 else
   0) + 1

private def part (x k i c z : ℕ) : Bool :=
  scan (λ j ↦ scan (λ b ↦
    let A := first x k i (j+1) (b+1)
    let S := firstSum x k i (j+1) (b+1)
    prune A S k || row x k z c A S) 10) 11

private def chunk (x k i : ℕ) : Bool :=
  scan (part x k i (groups x k i)) (groups x k i)

private def baseBlock (x k : ℕ) := scan (λ i ↦ initial x k (i+1)) 13
private def searchBlock (x k : ℕ) := scan (λ i ↦ chunk x k (i+1)) 13

-- The individual tables below are closed reductions checked by the kernel.
-- None depend on evaluated or externally computed values.

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_1 : chunk 11 13 1 = true := by
  unfold chunk
  rw [show groups 11 13 1 = 13 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_2 : chunk 11 13 2 = true := by
  unfold chunk
  rw [show groups 11 13 2 = 7 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_3 : chunk 11 13 3 = true := by
  unfold chunk
  rw [show groups 11 13 3 = 4 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_4 : chunk 11 13 4 = true := by
  unfold chunk
  rw [show groups 11 13 4 = 3 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma searchBlock_11_13 : searchBlock 11 13 = true := by
  unfold searchBlock
  simp only [scan,andTrue]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_11_13_4, chunk_11_13_3, chunk_11_13_2, chunk_11_13_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_1 : chunk 11 17 1 = true := by
  unfold chunk
  rw [show groups 11 17 1 = 11 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_2 : chunk 11 17 2 = true := by
  unfold chunk
  rw [show groups 11 17 2 = 5 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_3 : chunk 11 17 3 = true := by
  unfold chunk
  rw [show groups 11 17 3 = 7 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_4 : chunk 11 17 4 = true := by
  unfold chunk
  rw [show groups 11 17 4 = 3 by decide]
  simp only [scan,andTrue]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma searchBlock_11_17 : searchBlock 11 17 = true := by
  unfold searchBlock
  simp only [scan,andTrue]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_11_17_4, chunk_11_17_3, chunk_11_17_2, chunk_11_17_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma baseBlock_ok {x k : ℕ} (hm : (x,k) ∈ pairs) : baseBlock x k = true := by
  simp only [pairs,inCons,noNil,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    simp only [baseBlock, scan, andTrue]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma searchBlock_ok {x k : ℕ} (hm : (x,k) ∈ pairs) : searchBlock x k = true := by
  simp only [pairs,inCons,noNil,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact searchBlock_11_13
  · exact searchBlock_11_17
  all_goals
    simp only [searchBlock, scan, andTrue]
    and_intros <;> decide +kernel

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : totalD A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (memPD.mpr ⟨dvd_mul_right _ _, by simpa using mulLtL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

private lemma cut_false {A S t R T m p : ℕ}
    (hl : 1287 ≤ A) (hsum : totalD A = S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 1287) hl
  have hdef := deficient_prefix hp hR hsum hd
  have hsplit := sum_div_split hp
  rw [hsum] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := leLt (mulL A hpow) hc
  simp only [cut, decide_eq_false (notLe.mpr hsm), decide_eq_false (notLe.mpr hdef), hn,
    orB]

private lemma geom_bound {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * sigmaPE p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [sigmaPE, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * sigmaPE p e) * p := by ring
      _ ≤ p + ((u-1) * sigmaPE p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mulR p ih

private def RatioCap (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

private lemma capLast (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RatioCap v 1 (p^e) (sigmaPE p e) :=
  ⟨hv, by simpa only [pow_one] using leStep (geom_bound hv hp e)⟩

private lemma capMul (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RatioCap v n N T) :
    RatioCap v (n+1) (p^e * N) (sigmaPE p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mulLE (leStep (geom_bound b.1 hp e)) b.2 using 1 <;> ring

private lemma capLt {A S v n N T : ℕ} (b : RatioCap v n N T) (h : 2*A*N < S*T) :
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := mulLtR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mulL S b.2 using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (ltMulR bound))

private lemma capAdd {A S v n N T t : ℕ} (b : RatioCap v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

private lemma rejectPower_false {r s f g : ℕ} (hr : r.Prime) (hg : 0 < g) :
    rejectPower r (r^f * s^g) (sigmaPE r f * sigmaPE s g) f = false := by
  have hv : s^g < sigmaPE s g ∧ (sigmaPE s g - 1) % (sigmaPE s g - s^g) = 0 := by
    cases g with
    | zero => omega
    | succ g =>
      have h1 : sigmaPE s (g+1) = sigmaPE s g + s^(g+1) := by rw [sigmaPE]
      have h2 := sigmaPE_succ_eq s g
      have h3 := sigmaPE_pos s g
      refine ⟨by omega, ?_⟩
      rw [show sigmaPE s (g+1) - 1 = s * sigmaPE s g by omega,
        show sigmaPE s (g+1) - s^(g+1) = sigmaPE s g by omega]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  simp only [rejectPower, divCancel _ (pow_pos hr.pos f),
    divCancel _ (sigmaPE_pos r f), Nat.mod_eq_zero_of_dvd (dvd_mul_right (r^f) (s^g)),
    Nat.mod_eq_zero_of_dvd (dvd_mul_right (sigmaPE r f) (sigmaPE s g)), hv.2,
    decide_eq_false (notLe.mpr hv.1), bne_self_eq_false, orB]

set_option maxHeartbeats 800000 in
private lemma extra_two_false {lo r s f g : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 8) (hg : 0 < g) :
    extra lo (r^f * s^g) (sigmaPE r f * sigmaPE s g) = false := by
  let R := r^f * s^g
  let T := sigmaPE r f * sigmaPE s g
  have hr2 := hr.two_le
  have hprod := mulLE (leStep (geom_bound hr2 le_rfl f))
    (leStep (geom_bound hr2 hrs g))
  have hmul : (r-1)^2*T ≤ r^2*R := by
    unfold T R
    convert hprod using 1 <;> ring
  have heq : (r-1)^2 + 2*r = r^2+1 := by
    have h1 : r-1+1 = r := by omega
    nlinarith
  have hsub : r*T ≤ r*R + 2*T := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    calc
      r*(r*T) = r^2*T := by ring
      _ ≤ ((r-1)^2 + 2*r)*T := mulR T (by omega)
      _ ≤ r*(r*R + 2*T) := by
        rw [add_mul]
        convert Nat.add_le_add_right hmul (2*r*T) using 1
        ring
  by_contra h
  have hh : extra lo R T = true := by simpa using h
  simp only [extra, andTrue, decide_eq_true_eq] at hh
  obtain ⟨⟨-,ht⟩,hc⟩ := hh
  have hsmall : (r+1)*r^f ≤ r*sigmaPE r f := by
    cases f with
    | zero => omega
    | succ e =>
      rw [sigmaPE, mul_add r, add_mul, one_mul, add_comm (r * r^(e+1)), pow_succ' r e]
      exact Nat.add_le_add_right (mulL r (sigmaPE_ge_pow r e)) _
  have hbound : (r+1)*R ≤ r*T := by
    unfold R T
    rw [← mulA, ← mulA]
    exact mulLE hsmall (sigmaPE_ge_pow s g)
  have hlower : R / (T-R) ≤ r := by
    rw [add_mul, one_mul] at hbound
    apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.mul_sub]
    omega
  have hcube : R < (R/(T-R))^3 → badSquare R T = false := by
    intro hlt
    have h3 : R < r^3 := ltLe hlt (powL hlower 3)
    have hf1 : f = 1 := by
      by_contra! hne
      have ha : r^2 ≤ r^f := powR hr.pos (by omega)
      have hb : r ≤ s^g := hrs.trans (lePow (by omega) _)
      exact (not_le.mpr h3) (by rw [show r^3 = r^2*r by ring]; exact mulLE ha hb)
    have hg1 : g = 1 := by
      by_contra! hne
      have ha : r ≤ r^f := lePow (by omega) _
      have hb : r^2 ≤ s^g := (powL hrs 2).trans (powR hs.pos (by omega))
      exact (not_le.mpr h3) (by rw [show r^3 = r*r^2 by ring]; exact mulLE ha hb)
    have hsum : T - R - 1 = r+s := by
      have hz : T = R + 1 + (r+s) := by
        unfold R T
        rw [hf1,hg1, show sigmaPE r 1 = 1+r by rw [sigmaPE, pow_one]; rfl,
          show sigmaPE s 1 = 1+s by rw [sigmaPE, pow_one]; rfl, pow_one, pow_one]
        ring
      omega
    have hz : (r+s)^2 = (s-r)^2 + 4*R := by
      unfold R
      rw [hf1,hg1,pow_one,pow_one]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hrs
      rw [Nat.add_sub_cancel_left]
      ring
    simp only [badSquare,hsum,hz,Nat.add_sub_cancel,Nat.sqrt_eq',ne_eq,
      not_true_eq_false,decide_false]
  have hn : (decide (R < (R/(T-R))^3) && badSquare R T) = false := by
    by_cases hc : R < (R/(T-R))^3
    · simp [hcube hc]
    · simp [hc]
  simp only [hn, dropFalse, andTrue] at hc
  have hsn := hc.2
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hw' : (decide (128 ≤ lo) && gcdN wide R != 1) = false := by
    by_cases h : 128 ≤ lo
    · have hcop : gcdN wide R = 1 := ((wide_ok hr (by omega)).pow_right f).mul_right
        ((wide_ok hs (by omega)).pow_right g)
      simp [hcop]
    · simp [h]
  rw [hw', dropFalse] at hsn
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scan_ok hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, Nat.mod_eq_zero_of_dvd hdiv, bne_self_eq_false, dropFalse] at hx
  have hd := scan_ok hx (i := f-1) (by omega)
  rw [subCan hf] at hd
  exact Bool.false_ne_true ((rejectPower_false (f := f) hr hg).symm.trans hd)

private lemma lower_ok {A S p e : ℕ} (he : 1 ≤ e)
    (h : S * sigmaPE p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltMulR
    (leLt (mulL S (sigmaPE_ge_pow p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ sigmaPE p (e+1) := by
      rw [sigmaPE, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact Nat.add_le_add_right (sigmaPE_ge_pow p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mulL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltMulR hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

private lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 17 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 10)
    (hnext : S * sigmaPE p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := max 2 (seek A S m 14 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, andTrue] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mulL A (powL hvp m)) hs
    simp only [outside, decide_eq_false (notLe.mpr hsm), hgeo v hv hvp, orB]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gcdN wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && gcdN wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gcdN wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bne_self_eq_false, dropFalse] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else if 10^21 ≤ A * p^(m+2) then 2 else if 10^21 ≤ A * p^(m+3) then 3 else 10 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mulL A
        (powR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    split
    · rename_i h
      by_contra! hh
      have hb := mulL A
        (powR hp.pos (show m+2 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    split
    · rename_i h
      by_contra! hh
      have hb := mulL A
        (powR hp.pos (show m+3 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [subCan he] at hd

private def separate (j : ℕ) : Bool :=
  let s := 105663 + 2*j
  let D := 942*s - 99532800
  let T := 99532800*(s+1)
  (T-6) % D != 0 && (T-30) % D != 0

private def band (r : ℕ) := scan (λ j ↦ separate (4096*r+j)) 4096

set_option maxRecDepth 32000 in
set_option maxHeartbeats 26000000 in
private lemma separated {s : ℕ} (ho : s % 2 = 1) (hl : 105662 ≤ s) (hu : s < 211324) :
    separate ((s-105663)/2) = true := by
  have hb : ∀ r, r < 13 → band r = true := by
    intro r hr
    have hv : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  let j := (s-105663)/2
  have h := scan_ok (hb (j/4096) (by unfold j; omega))
    (i := j%4096) (Nat.mod_lt j (by decide : 0 < 4096))
  rwa [Nat.div_add_mod] at h

private lemma exceptional_false {A S s u g h t : ℕ} (hs : s.Prime)
    (hu : s+2 ≤ u) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hdef : S * sigmaPE s g < 2*(A*s^g))
    (hsz : A*s^g*u^h < 10^21)
    (heq : S*sigmaPE s g*sigmaPE u h = 2*(A*s^g*u^h)+t)
    (geo : ∀ v, 2 ≤ v → v ≤ s → below A S 2 v = false) :
    exceptional A S t = false := by
  by_contra! hn
  obtain ⟨rfl,rfl,ht⟩ := of_decide_eq_true (show decide (A = 49766871 ∧ S = 99532800 ∧ (t = 6 ∨ t = 30)) = true from Bool.eq_true_of_not_eq_false hn)
  have hl : 105662 ≤ s := lower_ok hg hdef
  have hub : s < 211324 := by
    by_contra! hv
    have hbad := geo 211324 (by decide) hv
    exact Bool.false_ne_true (hbad.symm.trans (by decide))
  have hpow : g+h < 3 := by
    by_contra! hn'
    have hm : 105662^3 ≤ s^g*u^h := by
      have hp := powR (by decide : 0 < 105662) hn'
      rw [pow_add] at hp
      exact hp.trans (mulLE (powL hl _) (powL (by omega) _))
    rw [mulA] at hsz
    exact absurd ((by decide : 10^21 ≤ 49766871*105662^3).trans
      (mulL _ hm)) (not_le.mpr hsz)
  have ho := Nat.odd_iff.mp (hs.odd_of_ne_two (by omega))
  have hc := separated ho hl hub
  rw [show g = 1 by omega, show h = 1 by omega] at heq
  have hσ (x : ℕ) : sigmaPE x 1 = 1+x := by rw [sigmaPE,pow_one]; rfl
  simp only [hσ,pow_one] at heq
  have he : (942*s-99532800)*u = 99532800*(s+1)-t := by
    rw [Nat.sub_mul, mulA]
    simp only [add_mul, mul_add, mul_one, mulA] at heq ⊢
    omega
  have hm := Nat.mod_eq_zero_of_dvd (show 942*s-99532800 ∣ 99532800*(s+1)-t from ⟨u,he.symm⟩)
  have hj : 105663 + 2*((s-105663)/2) = s := by omega
  rcases ht with rfl | rfl <;> simp [separate,hj,hm] at hc

-- Lower bounds for consecutive prime factors. Past 97 it suffices
-- to keep using 97, which still gives a valid upper bound on the ratio.
set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 900000 in
private lemma following_bounds (k : ℕ) : 17 ≤ following k ∧ following k ≤ 97 := by
  by_cases h : k < 97
  · exact (by decide +kernel : ∀ t, t < 97 → 17 ≤ following t ∧ following t ≤ 97) k h
  have hz : following k = 97 := by
    unfold following
    rw [if_neg (by omega : ¬ k < 17),
      if_neg (by omega : ¬ k < 19),
      if_neg (by omega : ¬ k < 23),
      if_neg (by omega : ¬ k < 29),
      if_neg (by omega : ¬ k < 31),
      if_neg (by omega : ¬ k < 37),
      if_neg (by omega : ¬ k < 41),
      if_neg (by omega : ¬ k < 43),
      if_neg (by omega : ¬ k < 47),
      if_neg (by omega : ¬ k < 53),
      if_neg (by omega : ¬ k < 59),
      if_neg (by omega : ¬ k < 61),
      if_neg (by omega : ¬ k < 67),
      if_neg (by omega : ¬ k < 71),
      if_neg (by omega : ¬ k < 73),
      if_neg (by omega : ¬ k < 79),
      if_neg (by omega : ¬ k < 83),
      if_neg (by omega : ¬ k < 89)]
  rw [hz]
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 7000000 in
private lemma following_ok {k p : ℕ} (hp : p.Prime) (hp0 : 17 ≤ p) (hl : k < p) :
    following k ≤ p := by
  by_cases h : p < 97
  · exact (by decide +kernel :
      ∀ p, p < 97 → 17 ≤ p → p.Prime → ∀ k, k < p → following k ≤ p) p h hp0 hp k hl
  exact (following_bounds k).2.trans (by omega)

set_option maxHeartbeats 2200000 in
private lemma fourth_lt {x k i j b p q r s u d e f g h : ℕ}
    (hx0 : 11 ≤ x) (_hk0 : x+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) : k < 61 := by
  by_contra! hz
  have t3 : 3*4 ≤ 4*3 := by decide
  have t7 := leStep (geom_bound (by omega : 2 ≤ 7) (by omega : 7 ≤ 7) i)
  have tx := leStep (geom_bound (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := leStep (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ k) b)
  have tp := leStep (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ p) d)
  have tq := leStep (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ q) e)
  have tr := leStep (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ r) f)
  have ts := leStep (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ s) g)
  have tu := leStep (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ u) h)
  have hprod := (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE t3 t7) tx) tk) tp) tq) tr) ts) tu)
  have hupper : 8398080000000 * (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
      15868275303188 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold firstSum first
    convert hprod using 1 <;> ring
  omega

set_option maxHeartbeats 2200000 in
private lemma fifth_lt {x k i j b p q r s u d e f g h : ℕ}
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (_hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) : p < 79 := by
  by_contra! hz
  have t3 : 3*4 ≤ 4*3 := by decide
  have t7 := leStep (geom_bound (by omega : 2 ≤ 7) (by omega : 7 ≤ 7) i)
  have tx := leStep (geom_bound (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := leStep (geom_bound (by omega : 2 ≤ 13) (by omega : 13 ≤ k) b)
  have tp := leStep (geom_bound (by omega : 2 ≤ 79) (by omega : 79 ≤ p) d)
  have tq := leStep (geom_bound (by omega : 2 ≤ 79) (by omega : 79 ≤ q) e)
  have tr := leStep (geom_bound (by omega : 2 ≤ 79) (by omega : 79 ≤ r) f)
  have ts := leStep (geom_bound (by omega : 2 ≤ 79) (by omega : 79 ≤ s) g)
  have tu := leStep (geom_bound (by omega : 2 ≤ 79) (by omega : 79 ≤ u) h)
  have hprod := (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE (mulLE t3 t7) tx) tk) tp) tq) tr) ts) tu)
  have hupper : 6236296634880 * (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
      12320533821596 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold firstSum first
    convert hprod using 1 <;> ring
  omega

private def midPrimes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59]

private lemma mid_prime {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hu : p < 61) : p ∈ midPrimes :=
  (by decide +kernel : ∀ q, q < 61 → 11 ≤ q → q.Prime → q ∈ midPrimes) p hu hl hp

private lemma fifth_prime {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (hu : p < 79) : p ∈ fifths :=
  (by decide +kernel : ∀ q, q < 79 → 17 ≤ q → q.Prime → q ∈ fifths) p hu hl hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private lemma selected {x k : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hu : k < 61)
    (h : 2*(3*6*(x-1)*(k-1))*tailDen k < 4*7*x*k*tailSize k) :
    (x,k) ∈ pairs ∧ 21*x*k ∈ choices := by
  have htable : ∀ x ∈ midPrimes, ∀ k ∈ midPrimes,
      x+2 ≤ k → 2*(3*6*(x-1)*(k-1))*tailDen k < 4*7*x*k*tailSize k →
      (x,k) ∈ pairs ∧ 21*x*k ∈ choices := by decide +kernel
  exact htable x (mid_prime hx hx0 (by omega)) k (mid_prime hk (by omega) hu) hk0 h

set_option maxHeartbeats 1800000 in
private lemma tail_bounds {k p q r s u d e f g h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp17 : 17 ≤ p) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) :
    0 < tailDen k ∧ tailSize k ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) ∧
    tailDen k * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) ≤ tailSize k * (p^d * (q^e * (r^f * (s^g * u^h)))) := by
  let vp := following k
  have lp : 17 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have dp : 0 < vp-1 := by omega
  have ap : vp ≤ p^d := up.trans (lePow (by omega : d ≠ 0) _)
  let vq := following vp
  have lq : 17 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have dq : 0 < vq-1 := by omega
  have aq : vq ≤ q^e := uq.trans (lePow (by omega : e ≠ 0) _)
  let vr := following vq
  have lr : 17 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have dr : 0 < vr-1 := by omega
  have ar : vr ≤ r^f := ur.trans (lePow (by omega : f ≠ 0) _)
  let vs := following vr
  have ls : 17 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have ds : 0 < vs-1 := by omega
  have as : vs ≤ s^g := us.trans (lePow (by omega : g ≠ 0) _)
  let vu := following vs
  have lu : 17 ≤ vu := (following_bounds _).1
  have uu : vu ≤ u := following_ok hu (by omega) (by omega)
  have du : 0 < vu-1 := by omega
  have au : vu ≤ u^h := uu.trans (lePow (by omega : h ≠ 0) _)
  have tp := leStep (geom_bound (by omega : 2 ≤ vp) (by omega : vp ≤ p) d)
  have tq := leStep (geom_bound (by omega : 2 ≤ vq) (by omega : vq ≤ q) e)
  have tr := leStep (geom_bound (by omega : 2 ≤ vr) (by omega : vr ≤ r) f)
  have ts := leStep (geom_bound (by omega : 2 ≤ vs) (by omega : vs ≤ s) g)
  have tu := leStep (geom_bound (by omega : 2 ≤ vu) (by omega : vu ≤ u) h)
  change 0 < (vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1) ∧ vp*vq*vr*vs*vu ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) ∧
    (vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1) * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) ≤ vp*vq*vr*vs*vu * (p^d * (q^e * (r^f * (s^g * u^h))))
  refine ⟨by positivity,?_,?_⟩
  · convert (mulLE (mulLE (mulLE (mulLE ap aq) ar) as) au) using 1
    ring
  · convert (mulLE (mulLE (mulLE (mulLE tp tq) tr) ts) tu) using 1 <;> ring

private lemma usable_tail {A S k T U : ℕ}
    (hdef : S < 2*A) (hsize : A*T < 10^21) (hbig : 2*(A*T) < S*U)
    (ht : 0 < tailDen k ∧ tailSize k ≤ T ∧ tailDen k * U ≤ tailSize k * T) :
    prune A S k = false ∧ 2*A*tailDen k < S*tailSize k := by
  have hs := leLt (mulL A ht.2.1) hsize
  have hl : 2*A*tailDen k * T < S*tailSize k * T := by
    calc
      _ = tailDen k * (2*(A*T)) := by ring
      _ < tailDen k * (S*U) := mulLtL hbig ht.1
      _ ≤ _ := by convert mulL S ht.2.2 using 1 <;> ring
  have hh := ltMulR hl
  exact ⟨decide_eq_false (by omega),hh⟩

private lemma large_ratio {x k i j b : ℕ} (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (h : 2*first x k i j b*tailDen k < firstSum x k i j b*tailSize k) :
    2*(3*6*(x-1)*(k-1))*tailDen k < 4*7*x*k*tailSize k := by
  have t3 : 3*4 ≤ 4*3 := by decide
  have t7 := leStep (geom_bound (by omega : 2 ≤ 7) (by omega : 7 ≤ 7) i)
  have tx := leStep (geom_bound (by omega : 2 ≤ x) (by omega : x ≤ x) j)
  have tk := leStep (geom_bound (by omega : 2 ≤ k) (by omega : k ≤ k) b)
  have ht : 3*6*(x-1)*(k-1)*firstSum x k i j b ≤ 4*7*x*k*first x k i j b := by
    unfold firstSum first
    convert (mulLE (mulLE (mulLE t3 t7) tx) tk) using 1 <;> ring
  have hh : 2*(3*6*(x-1)*(k-1))*tailDen k*first x k i j b <
      4*7*x*k*tailSize k*first x k i j b := by
    calc
      _ = 3*6*(x-1)*(k-1)*(2*first x k i j b*tailDen k) := by ring
      _ < 3*6*(x-1)*(k-1)*(firstSum x k i j b*tailSize k) := by
        apply mulLtL h
        exact mulP (mulP (by decide) (by omega)) (by omega)
      _ ≤ _ := by convert mulR (tailSize k) ht using 1 <;> ring
  exact ltMulR hh

private lemma holes_pos {w t : ℕ} (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (allTrue.mp (allTrue.mp h w hw) t ht)

set_option maxHeartbeats 2200000 in
private lemma choose {x k i j b : ℕ} (p q : ℕ)
    (bs : baseBlock x k = true) (ss : searchBlock x k = true)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : first x k i j b * (17*(19*(23*(29*31)))) < 10^21)
    (hpr : prune (first x k i j b) (firstSum x k i j b) k = false) :
    (1620*first x k i j b ≤ 1000*firstSum x k i j b ∧
      ((2 ≤ i ∨ 2 ≤ j) ∨ begins x k i j b = true)) ∧
    row x k ((q/2+3*p) % groups x k i) (groups x k i) (first x k i j b) (firstSum x k i j b) = true := by
  have h7 := lePow (by omega : i ≠ 0) 7
  have hX := hx0.trans (lePow (by omega : j ≠ 0) x)
  have hK := (show 13 ≤ k by omega).trans (lePow (by omega : b ≠ 0) k)
  have hi1 : i ≤ 13 := by
    by_contra! h
    have hz := (powL (show 7 ≤ 7 by omega) 14).trans
      (powR (by omega) h)
    have hlow := mulR (17*(19*(23*(29*31)))) (mulLE (mulLE (mulLE (le_refl 3) hz) hX) hK)
    exact absurd (leLt hlow hp) (by decide)
  have hj1 : j ≤ 11 := by
    by_contra! h
    have hz := (powL (show 11 ≤ x by omega) 12).trans
      (powR (by omega) h)
    have hlow := mulR (17*(19*(23*(29*31)))) (mulLE (mulLE (mulLE (le_refl 3) h7) hz) hK)
    exact absurd (leLt hlow hp) (by decide)
  have hb1 : b ≤ 10 := by
    by_contra! h
    have hz := (powL (show 13 ≤ k by omega) 11).trans
      (powR (by omega) h)
    have hlow := mulR (17*(19*(23*(29*31)))) (mulLE (mulLE (mulLE (le_refl 3) h7) hX) hz)
    exact absurd (leLt hlow hp) (by decide)
  have hseed := scan_ok bs (i := i-1) (by omega)
  have hts := scan_ok ss (i := i-1) (by omega)
  rw [subCan hi] at hseed hts
  have hv := scan_ok (scan_ok hseed (i := j-1) (by omega)) (i := b-1) (by omega)
  have hh := scan_ok hts (i := (q/2+3*p) % groups x k i) (Nat.mod_lt _ (Nat.succ_pos _))
  have hs := scan_ok (scan_ok hh (i := j-1) (by omega)) (i := b-1) (by omega)
  simp only [subCan hj,subCan hb,hpr,dropFalse,
    andTrue,orT,decide_eq_true_eq] at hv hs
  exact ⟨hv,hs⟩

private lemma prune5_false {A S p q : ℕ} (hd : S < 2*A)
    (hp : p+2 ≤ q) (hc : A*q^4 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ q → below A S 4 v = false) :
    prune5 A S p = false := by
  have hlt := leLt (mulL A (powL hp 4)) hc
  have hz := geo (p+2) (by omega) hp
  simp only [below,decide_eq_false_iff_not,not_le,show p+2-1 = p+1 by omega] at hz
  exact decide_eq_false (by omega)

set_option maxHeartbeats 2400000 in
private lemma first_covered {x k i j b p d : ℕ}
    (hm : (x,k) ∈ pairs) (hm' : 21*x*k ∈ choices)
    (hx : x.Prime) (hk : k.Prime) (hp : p.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hp0 : k+2 ≤ p)
    (hp17 : 17 ≤ p) (hp1 : p < 79)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (hd1 : d ≤ 9)
    (hdef : firstSum x k i j b < 2*first x k i j b)
    (hpr : prune5 (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) p = false)
    (h : 1620*first x k i j b ≤ 1000*firstSum x k i j b ∧
      ((2 ≤ i ∨ 2 ≤ j) ∨ begins x k i j b = true)) :
    Covered (21*x*k) (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) := by
  have hlo := first_min hx0 hk0 hi hj hb
  have ht := first_sum hx hk hx0 hk0 i j b
  have hf := first_factor (x := x) (k := k) hi hj hb
  have hnd := first_free hx hk hx0 hk0 hp (by omega) i j b
  have hpass (hcov : PP (first x k i j b)) :
      Covered (21*x*k) (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) := by
    exact extend ⟨by omega,hm',hf,ht,hcov,by rw [ht]; exact h.1⟩ hp hnd (by omega) (by omega) d
  rcases h.2 with hr|hs
  · exact hpass (repeated hm hx hk hx0 hk0 hi hj hb hr hdef)
  rw [begins,orT] at hs
  rcases hs with hs|hs
  · exact hpass (pp_of_baseOK ht hs).1
  have he := allTrue.mp hs p (fifth_prime hp hp17 hp1)
  simp only [decide_eq_false (Nat.not_lt.mpr hp0),dropFalse] at he
  have ht5 := scan_ok he (i := d-1) (by omega)
  simp only [subCan hd,hpr,dropFalse] at ht5
  have hsum := sig_mul_pow hp hnd d
  rw [ht] at hsum
  have hpp := pp_of_baseOK hsum ht5
  exact ⟨(show 1287 ≤ first x k i j b by omega).trans
    (leMulR _ (pow_pos hp.pos _)),hm',hf.mul_right _,hsum,hpp.1,hpp.2⟩

private lemma grow_bound {A S m p : ℕ} (ha : 1287 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (h : outside A S m ((A-720)/10+1) = true) : 10*p+720 ≤ A := by
  let v := (A-720)/10+1
  have hv : 2 ≤ v := by unfold v; omega
  have hsmall : p < v := by
    by_contra! hn
    have hlt := leLt (mulL A (powL hn m)) hc
    have hf : outside A S m v = false := by
      simp only [outside, decide_eq_false (notLe.mpr hlt), geo v hv hn, dropFalse]
    exact Bool.false_ne_true (hf.symm.trans h)
  unfold v at hsmall
  omega

-- These tests only concern products too small for the size bound
-- alone to give the next interval extension.
private def prefixPrimes : List ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private def visitSmall (A S lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  prefixPrimes.all (λ p ↦ decide (p < lo) || f (A*p) (S*sigmaPE p 1) (p+2))

private def safeStep (A S m limit : ℕ) (next : Bool) : Bool :=
  decide (limit ≤ A ∨ 2*A ≤ S) || (outside A S m ((A-720)/10+1) && next)

private def safe2 (A S _lo : ℕ) : Bool := safeStep A S 2 47000000 true
private def safe3 (A S lo : ℕ) : Bool := safeStep A S 3 2050000 (visitSmall A S lo safe2)
private def safe4 (A S lo : ℕ) : Bool := safeStep A S 4 110000 (visitSmall A S lo safe3)

private lemma safe_large {m L A S : ℕ} {step : Bool} (h : L ≤ A) :
    safeStep A S m L step = true := by simp [safeStep,h]

private lemma follow_ok {A S lo p e D u L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hp0 : 17 ≤ p) (hl : lo ≤ p) (he : 1 ≤ e)
    (ha : D ≤ A) (hu : u ≤ p) (hcap : L ≤ D*115) (hsq : L ≤ D*u^2)
    (large : ∀ {X Y l}, L ≤ X → f X Y l = true)
    (h : L ≤ A*p^e ∨ visitSmall A S lo f = true) :
    f (A*p^e) (S*sigmaPE p e) (p+2) = true := by
  rcases h with h|h
  · exact large h
  by_cases he1 : e = 1
  · subst e
    rw [pow_one]
    by_cases h115 : p < 115
    · have hm := (by decide +kernel : ∀ x, x < 115 → 17 ≤ x → x.Prime → x ∈ prefixPrimes)
        p h115 hp0 hp
      have hh := allTrue.mp h p hm
      simpa only [decide_eq_false (Nat.not_lt.mpr hl), dropFalse] using hh
    exact large (hcap.trans (mulLE ha (by omega)))
  exact large (hsq.trans (mulLE ha
    ((powL hu 2).trans (powR hp.pos (by omega)))))

private lemma step_ok {A S m L p : ℕ} {step : Bool}
    (ha : 1287 ≤ A) (hd : S < 2*A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (limit : 10^21 ≤ L*((L-720)/10+1)^m) (hs : safeStep A S m L step = true) :
    10*p+720 ≤ A ∧ (L ≤ A ∨ step = true) := by
  by_cases hl : L ≤ A
  · have hp : p < (L-720)/10+1 := by
      by_contra! hn
      exact absurd (limit.trans (mulLE hl (powL hn m))) (not_le.mpr hc)
    exact ⟨by omega, Or.inl hl⟩
  have hbad : ¬ (L ≤ A ∨ 2*A ≤ S) := by omega
  simp only [safeStep,decide_eq_false hbad,dropFalse,andTrue] at hs
  exact ⟨grow_bound ha hc geo hs.1,Or.inr hs.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
private lemma small_starts {x k : ℕ} (hm : (x,k) ∈ pairs) :
    visitSmall (first x k 1 1 1) (firstSum x k 1 1 1) (k+2) safe4 = true := by
  have h : pairs.all (λ z ↦
    visitSmall (first z.1 z.2 1 1 1) (firstSum z.1 z.2 1 1 1) (z.2+2) safe4) = true := by
    decide +kernel
  exact allTrue.mp h _ hm

private lemma growth_begin {x k i j b p d : ℕ}
    (hm : (x,k) ∈ pairs) (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : p.Prime) (hp17 : 17 ≤ p) (hp0 : k+2 ≤ p) (hd : 1 ≤ d) :
    safe4 (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) (p+2) = true := by
  refine follow_ok (L := 110000) hp hp17 hp0 hd (first_min hx0 hk0 hi hj hb)
    hp17 (by decide) (by decide) (λ h ↦ safe_large h) ?_
  have h7 := lePow (by omega : i ≠ 0) 7
  have hX := hx0.trans (lePow (by omega : j ≠ 0) x)
  have hK := (show 13 ≤ k by omega).trans (lePow (by omega : b ≠ 0) k)
  have hp' := hp17.trans (lePow (by omega : d ≠ 0) p)
  by_cases hi2 : 2 ≤ i
  · have hz := (powL (by omega : 7 ≤ 7) 2).trans
      (powR (by omega) hi2)
    exact Or.inl ((by decide : 110000 ≤ 3*49*11*13*17).trans
      (mulLE (mulLE (mulLE (mulLE (le_refl 3) hz) hX) hK) hp'))
  by_cases hj2 : 2 ≤ j
  · have hz := (powL (by omega : 11 ≤ x) 2).trans
      (powR (by omega) hj2)
    exact Or.inl ((by decide : 110000 ≤ 3*7*121*13*17).trans
      (mulLE (mulLE (mulLE (mulLE (le_refl 3) h7) hz) hK) hp'))
  by_cases hb2 : 2 ≤ b
  · have hz := (powL (by omega : 13 ≤ k) 2).trans
      (powR (by omega) hb2)
    exact Or.inl ((by decide : 110000 ≤ 3*7*11*169*17).trans
      (mulLE (mulLE (mulLE (mulLE (le_refl 3) h7) hX) hz) hp'))
  right
  rw [show i = 1 by omega,show j = 1 by omega,show b = 1 by omega]
  exact small_starts hm

-- The final prime lies in an interval obtained from the exact excess
-- and the lower and upper geometric bounds for the sum of its divisors.
private lemma finalTest_false {A S r s g t : ℕ} (hs : s.Prime)
    (hr : r+2 ≤ s) (hg : 1 ≤ g) (hg1 : g ≤ 8)
    (hdef : S < 2*A) (hlt : A*s^g < 10^21)
    (h : S*sigmaPE s g = 2*A*s^g+t) : finalTest t r A S = false := by
  let D := 2*A-S
  have hd : 0 < D := by unfold D; omega
  have hd' : D+S = 2*A := by unfold D; omega
  have hlow : (S-t)/D ≤ s := by
    cases g with
    | zero => omega
    | succ g =>
      have hj : S*sigmaPE s g = D*s*s^g+t := by
        rw [sigmaPE,mul_add,← hd', add_mul,pow_succ',← mulA D] at h
        omega
      have hp := pow_pos hs.pos g
      have hmul : S*s^g ≤ (D*s+t)*s^g := by
        rw [add_mul]
        exact (mulL _ (sigmaPE_ge_pow s g)).trans
          (hj.le.trans (Nat.add_le_add_left (leMulR _ hp) _))
      have hle := Nat.le_of_mul_le_mul_right hmul hp
      apply ltS
      rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm s D]
      omega
  have hu : s ≤ 2*A/D := by
    have hv := mulL S (leStep (geom_bound hs.two_le le_rfl g))
    have hmul : 2*A*(s-1)*s^g ≤ S*s*s^g := by
      calc
        _ = (s-1)*(2*A*s^g) := by ring
        _ ≤ (s-1)*(S*sigmaPE s g) := mulL _ (by omega)
        _ ≤ _ := by convert hv using 1 <;> ring
    have hle := Nat.le_of_mul_le_mul_right hmul (pow_pos hs.pos g)
    rw [Nat.le_div_iff_mul_le hd,mul_comm s D]
    rw [Nat.mul_sub,mul_one] at hle
    have hm := congrArg (λ x ↦ x*s) hd'
    rw [add_mul] at hm
    omega
  let l := max (r+2) ((S-t)/D)
  have hl : l ≤ s := max_le hr hlow
  by_contra! hn
  have hh := Bool.eq_true_of_not_eq_false hn
  simp only [finalTest,decide_eq_false (notLe.mpr hdef),dropFalse] at hh
  have hc := scan_ok hh (i := s-l) (show s-l < 2*A/D+1-l by omega)
  have hz : max (r+2) ((S-t)/(2*A-S)) + (s-l) = s := Nat.add_sub_of_le hl
  have hm : (S-t) % s = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    cases g with
    | zero => omega
    | succ g =>
      rw [sigmaPE_succ_eq, mul_add, mul_one] at h
      have he : S-t = 2*A*s^(g+1) - S*(s*sigmaPE s g) := by omega
      rw [he]
      exact Nat.dvd_sub ((dvd_pow_self s (by omega : g+1 ≠ 0)).mul_left _)
        ((dvd_mul_right s _).mul_left _)
  simp only [hz,hm,bne_self_eq_false,dropFalse] at hc
  have hx := scan_ok hc (i := g-1) (by omega)
  simp only [subCan hg, decide_eq_true_eq] at hx
  exact hx.elim (notLe.mpr hlt) (λ ne ↦ ne h)

private lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mulL _ (powL hv m)) h.1.1⟩

set_option maxHeartbeats 2600000 in
private lemma no_row {x k c A S p q r s u d e f g h t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hpMin : max 17 (k+2) ≤ p) (hqMin : max 19 (p+2) ≤ q)
    (hrMin : max 23 (q+2) ≤ r) (hsMin : max 29 (r+2) ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (hdMax : d ≤ 9) (he : 1 ≤ e) (heMax : e ≤ 9)
    (hf : 1 ≤ f) (hfMax : f ≤ 8) (hg : 1 ≤ g) (hgMax : g ≤ 8)
    (hh : 1 ≤ h) (hhMax : h ≤ 8)
    (hrow : row x k ((q/2+3*p) % c) c A S = true) (ht : t ∈ holes (21*x*k))
    (hc5 : A * p^5 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (A) (S) 5 v = false)
    (hc4 : A * p^d * q^4 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (S * sigmaPE p d) 4 v = false)
    (hc3 : A * p^d * q^e * r^3 < 10^21)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (A * p^d * q^e) (S * sigmaPE p d * sigmaPE q e) 3 v = false)
    (hc2 : A * p^d * q^e * r^f * s^2 < 10^21)
    (g2 : ∀ v, 2 ≤ v → v ≤ s → below (A * p^d * q^e * r^f) (S * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 v = false)
    (hd4 : S*sigmaPE p d*sigmaPE q e*sigmaPE r f*sigmaPE s g < 2*(A*p^d*q^e*r^f*s^g))
    (hsize : A*p^d*q^e*r^f*s^g*u^h < 10^21)
    (heq : S*sigmaPE p d*sigmaPE q e*sigmaPE r f*sigmaPE s g*sigmaPE u h =
      2*(A*p^d*q^e*r^f*s^g*u^h)+t)
    (h0 : cut (A) (S) t 5 (max 17 (k+2)) = false)
    (h1 : cut (A * p^d) (S * sigmaPE p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (A * p^d * q^e) (S * sigmaPE p d * sigmaPE q e) t 3 (max 23 (q+2)) = false)
    (h3 : cut (A * p^d * q^e * r^f) (S * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (max 29 (r+2)) = false) : False := by
  have hbr := allTrue.mp hrow t ht
  simp only [h0,dropFalse] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hcp := expand_ok hbr hp (by omega) hpMin hc5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP,h1,dropFalse] at hcp
  have hq' := next_data (p := q) (by omega) h2
  have hcq := expand_ok hcp hq (by omega) hqMin hc4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ,bne_self_eq_false,h2,dropFalse] at hcq
  have hr' := next_data (p := r) (by omega) h3
  have hcr := expand_ok hcq hr (by omega) hrMin hc3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  have hex := exceptional_false hs hu0 hg hh hd4 hsize heq g2
  simp only [afterR,g2 _ (by omega) hsMin,h3,hex,dropFalse] at hcr
  have hlast : A*p^d*q^e*r^f*s^g*s < 10^21 := leLt
    (mulL _ ((show s ≤ u by omega).trans (lePow (by omega : h ≠ 0) _))) hsize
  have hcs := expand_ok hcr hs (by omega) hsMin hc2 (by decide) g2 hg (by omega) hd4
    (by simpa using hlast)
  rw [← mulA 2] at heq
  exact Bool.false_ne_true ((finalTest_false hu hu0 hh hhMax hd4 hsize heq).symm.trans hcs)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
private lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 170000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 10*s+720) (he : 2 ∣ S) (hd : S < 2*C)
    (hw : (C*s).Weird) (hbig : 2*(C*s) < S*sigmaPE s 1)
    (htot : totalD (C*s) = S*sigmaPE s 1) :
    ∃ t ∈ holes w, S*sigmaPE s 1 = 2*(C*s)+t := by
  obtain ⟨t,hpos,ht⟩ : ∃ t, 0 < t ∧ S*sigmaPE s 1 = 2*(C*s)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  refine ⟨t,?_,ht⟩
  have ht' := ht
  rw [show sigmaPE s 1 = 1+s by rw [sigmaPE, pow_one]; rfl, mul_add, mul_one,
    ← mulA 2] at ht'
  have ht2 : t + 2*s ≤ S := by
    have hz := mulR s (show S+2 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have near : 2*C ≤ S+21 := by
    by_contra! hn
    have hz := mulR s (show S+21 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have hlt : C < C*s := by
    simpa using mulLtL (show 1 < s by omega) (show 0 < C by omega)
  have hsub : C.properDivisors ⊆ (C*s).properDivisors := by
    intro d hm
    obtain ⟨hdv,hlt'⟩ := memPD.mp hm
    exact memPD.mpr ⟨dvd_trans hdv (dvd_mul_right _ _),by omega⟩
  have hi : ∀ x, 210 ≤ x → x+210+C ≤ S → ∃ U ⊆ C.properDivisors, ∑ d ∈ U, d = x := by
    rw [← h.total]
    exact h.interval
  have shift : ∀ x ∈ (C*s).properDivisors, x ∉ C.properDivisors →
      x+210 ≤ t → t-x+210+C ≤ S → ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    intro x hx hnot h1 h2
    obtain ⟨U,hu,hu'⟩ := hi (t-x) (by omega) h2
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans hsub), ?_⟩
    rw [sumIns (λ hmem ↦ hnot (hu hmem)),hu']
    omega
  by_contra hn
  apply hw.2
  have hex : ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    by_cases hsmall : t < 210
    · have hbad : bad w t = false := by
        by_contra! hh
        exact hn (List.contains_iff_mem.mp (show bad w t = true by simpa using hh))
      obtain ⟨U,hu,hu'⟩ := small_rep h.member h.factor h.lower hsmall hbad
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hfit : t+210+C ≤ S
    · obtain ⟨U,hu,hu'⟩ := hi t (by omega) hfit
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hlarge : C+210 ≤ t
    · exact shift C (memPD.mpr ⟨dvd_mul_right _ _,hlt⟩)
        Nat.self_notMem_properDivisors hlarge (by omega)
    have hlt' : s < C*s := by
      simpa using mulLtR (show 1 < C by omega) (show 0 < s by omega)
    exact shift s (memPD.mpr ⟨dvd_mul_left _ _,hlt'⟩)
      (λ hm ↦ hnd (memPD.mp hm).1) (by omega) (by omega)
  obtain ⟨U,hu,hu'⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hu (by omega)

lemma more {a b x y n : ℕ} (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mulLE u ((powL h n).trans v)

set_option maxHeartbeats 9000000 in
private lemma ruled_out {x k i j b p q r s u d e f g h : ℕ}
    (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ z ∈ (first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, z.Deficient) :
    False := by
  let A := first x k i j b
  have B₀ : 3003 ≤ A := first_min hx0 hk0 hi hj hb
  have hpd : p ≤ p^d := lePow (by omega) _
  have hp17 : 17 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 17 → 15 ≤ n → ¬ primeN n) p h (by omega) hp
  have wp := hp17.trans hpd
  have hpMin := max_le hp17 hp0
  have B₁ : 51051 ≤ A * p^d := mulLE B₀ wp
  have hpFree : ¬ p ∣ A :=
    (first_free hx hk hx0 hk0 hp (by omega) i j b)
  have hqe : q ≤ q^e := lePow (by omega) _
  have hq19 : 19 ≤ q := by omega
  have wq := hq19.trans hqe
  have hqMin := max_le hq19 hq0
  have B₂ : 969969 ≤ A * p^d * q^e := mulLE B₁ wq
  have hqFree : ¬ q ∣ A * p^d :=
    (ndvd_mul2 hq (first_free hx hk hx0 hk0 hq (by omega) i j b) (ndvd_pow hq hp (by omega)))
  have hrf : r ≤ r^f := lePow (by omega) _
  have hr23 : 23 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ primeN n) r h (by omega) hr
  have wr := hr23.trans hrf
  have hrMin := max_le hr23 hr0
  have B₃ : 22309287 ≤ A * p^d * q^e * r^f := mulLE B₂ wr
  have hrFree : ¬ r ∣ A * p^d * q^e :=
    (ndvd_mul2 hr (ndvd_mul2 hr (first_free hx hk hx0 hk0 hr (by omega) i j b) (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
  have hsg : s ≤ s^g := lePow (by omega) _
  have hs29 : 29 ≤ s := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ primeN n) s h (by omega) hs
  have ws := hs29.trans hsg
  have hsMin := max_le hs29 hs0
  have B₄ : 646969323 ≤ A * p^d * q^e * r^f * s^g := mulLE B₃ ws
  have hsFree : ¬ s ∣ A * p^d * q^e * r^f :=
    (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (first_free hx hk hx0 hk0 hs (by omega) i j b) (ndvd_pow hs hp (by omega))) (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega)))
  have huh : u ≤ u^h := lePow (by omega) _
  have hu31 : 31 ≤ u := by omega
  have wu := hu31.trans huh
  have huMin := max_le hu31 hu0
  have B₅ : 20056049013 ≤ A * p^d * q^e * r^f * s^g * u^h := mulLE B₄ wu
  have huFree : ¬ u ∣ A * p^d * q^e * r^f * s^g :=
    (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (first_free hx hk hx0 hk0 hu (by omega) i j b) (ndvd_pow hu hp (by omega))) (ndvd_pow hu hq (by omega))) (ndvd_pow hu hr (by omega))) (ndvd_pow hu hs (by omega)))
  have htot : totalD (A * p^d * q^e * r^f * s^g * u^h) = firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    rw [sig_mul_pow hu huFree h, sig_mul_pow hs hsFree g, sig_mul_pow hr hrFree f, sig_mul_pow hq hqFree e, sig_mul_pow hp hpFree d]
    unfold A
    rw [first_sum hx hk hx0 hk0]
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by simpa only [A,mulA] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g * u^h by omega)
    have ha : A * p^d * q^e * r^f * s^g * u^h < ∑ x ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, x := hz.1
    omega
  have hsmall := fourth_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
  have htail := tail_bounds hp hq hr hs hu hp17 hp0 hq0 hr0 hs0 hu0 hd he hf hg hh
  have hminProd : (17 * (19 * (23 * (29 * 31)))) ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := (mulLE wp (mulLE wq (mulLE wr (mulLE ws wu))))
  have hsize0 := leLt (mulL (first x k i j b) hminProd) hlt
  have hsum0 := deficient_prefix (show 0 < first x k i j b by change 0 < A; omega)
    (ltLe (by decide : 1 < (17 * (19 * (23 * (29 * 31))))) hminProd)
    (first_sum hx hk hx0 hk0 i j b) hdef
  have htBig : 2*(first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))) < firstSum x k i j b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) := by
    simpa only [A,mulA] using hbig
  obtain ⟨hpr,hcover⟩ := usable_tail hsum0 hlt htBig htail
  obtain ⟨hm,hm2⟩ := selected hx hk hx0 hk0 hsmall (large_ratio hx0 hk0 hcover)
  have hpUpper := fifth_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
  obtain ⟨htrial,hrow⟩ := choose p q (baseBlock_ok hm) (searchBlock_ok hm) hx0 hk0 hi hj hb hsize0 hpr
  have hdMax : d ≤ 9 := by
    by_contra! hc
    have hz := (powL hp17 10).trans (powR hp.pos hc)
    have hn := leLt (mulLE B₀ (mulLE hz (mulLE wq (mulLE wr (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have heMax : e ≤ 9 := by
    by_contra! hc
    have hz := (powL hq19 10).trans (powR hq.pos hc)
    have hn := leLt (mulLE B₀ (mulLE wp (mulLE hz (mulLE wr (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hfMax : f ≤ 8 := by
    by_contra! hc
    have hz := (powL hr23 9).trans (powR hr.pos hc)
    have hn := leLt (mulLE B₀ (mulLE wp (mulLE wq (mulLE hz (mulLE ws wu))))) hlt
    exact absurd hn (by decide)
  have hgMax : g ≤ 8 := by
    by_contra! hc
    have hz := (powL hs29 9).trans (powR hs.pos hc)
    have hn := leLt (mulLE B₀ (mulLE wp (mulLE wq (mulLE wr (mulLE hz wu))))) hlt
    exact absurd hn (by decide)
  have hhMax : h ≤ 8 := by
    by_contra! hc
    have hz := (powL hu31 9).trans (powR hu.pos hc)
    have hn := leLt (mulLE B₀ (mulLE wp (mulLE wq (mulLE wr (mulLE ws hz))))) hlt
    exact absurd hn (by decide)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧ firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h = 2*(A * p^d * q^e * r^f * s^g * u^h)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have L₁ : u^1 ≤ u^h := by simpa using huh
  have L₂ := more hsg L₁
  have L₃ := more hrf L₂
  have L₄ := more hqe L₃
  have L₅ := more hpd L₄
  have hc5 : A * p^5 < 10^21 :=
    leLt (mulL _ L₅) (by simpa only [A,mulA] using hlt)
  have g5 : ∀ v, 2 ≤ v → v ≤ p → below (A) (firstSum x k i j b) 5 v = false := by
    intro v hv hvp
    refine capAdd (capMul p d hvp (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega)))))) ht0 ?_
    simpa only [mulA] using hpos
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mulL _ L₄) (by simpa only [A,mulA] using hlt)
  have g4 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (firstSum x k i j b * sigmaPE p d) 4 v = false := by
    intro v hv hvp
    refine capAdd (capMul q e hvp (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))) ht0 ?_
    simpa only [mulA] using hpos
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mulL _ L₃) (by simpa only [A,mulA] using hlt)
  have g3 : ∀ v, 2 ≤ v → v ≤ r → below (A * p^d * q^e) (firstSum x k i j b * sigmaPE p d * sigmaPE q e) 3 v = false := by
    intro v hv hvp
    refine capAdd (capMul r f hvp (capMul s g (by omega) (capLast u h hv (by omega)))) ht0 ?_
    simpa only [mulA] using hpos
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mulL _ L₂) (by simpa only [A,mulA] using hlt)
  have g2 : ∀ v, 2 ≤ v → v ≤ s → below (A * p^d * q^e * r^f) (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 v = false := by
    intro v hv hvp
    refine capAdd (capMul s g hvp (capLast u h hv (by omega))) ht0 ?_
    simpa only [mulA] using hpos
  have htot1 : totalD (A * p^d) = firstSum x k i j b * sigmaPE p d := by
    rw [sig_mul_pow hp hpFree d]
    unfold A
    rw [first_sum hx hk hx0 hk0]
  have hsum1 := deficient_prefix (show 0 < A * p^d by omega)
    (ltLe (by decide : 1 < 19*(23*(29*31))) (mulLE wq (mulLE wr (mulLE ws wu))))
    htot1 (by simpa only [A,mulA] using hdef)
  have hpr1 := prune5_false hsum1 hq0 hc4 g4
  have h1 := first_covered hm hm2 hx hk hp hx0 hk0 hp0 hp17 hpUpper
    hi hj hb hd hdMax hsum0 hpr1 htrial
  have safe4ok := growth_begin hm hx0 hk0 hi hj hb hp hp17 hp0 hd
  obtain ⟨hgrow4,hgo3⟩ := step_ok (L := 110000) (by omega)
    hsum1 hc4 g4 (by decide) safe4ok
  have h2 := extend h1 hq hqFree (by omega) hgrow4 e
  have hsum2 := deficient_prefix (show 0 < A * p^d * q^e by omega)
    (ltLe (by decide : 1 < (23 * (29 * 31))) (mulLE wr (mulLE ws wu)))
    h2.total (by simpa only [A,mulA] using hdef)
  have safe3ok : safe3 (A * p^d * q^e) (firstSum x k i j b * sigmaPE p d * sigmaPE q e) (q+2) = true := by
    refine follow_ok (L := 2050000) hq (by omega) hq0 he B₁ hq19
      (by decide) (by decide) (λ h ↦ safe_large h) ?_
    exact hgo3.imp_left (λ h ↦ (by decide : 2050000 ≤ 110000*19).trans
      (mulLE h wq))
  obtain ⟨hgrow3,hgo2⟩ := step_ok (L := 2050000) (by omega)
    hsum2 hc3 g3 (by decide) safe3ok
  have h3 := extend h2 hr hrFree (by omega) hgrow3 f
  have hsum3 := deficient_prefix (show 0 < A * p^d * q^e * r^f by omega)
    (ltLe (by decide : 1 < (29 * 31)) (mulLE ws wu))
    h3.total (by simpa only [A,mulA] using hdef)
  have safe2ok : safe2 (A * p^d * q^e * r^f) (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f) (r+2) = true := by
    refine follow_ok (L := 47000000) hr (by omega) hr0 hf B₂ hr23
      (by decide) (by decide) (λ h ↦ safe_large h) ?_
    exact hgo2.imp_left (λ h ↦ (by decide : 47000000 ≤ 2050000*23).trans
      (mulLE h wr))
  obtain ⟨hgrow2,_⟩ := step_ok (L := 47000000) (by omega)
    hsum3 hc2 g2 (by decide) safe2ok
  have h4 := extend h3 hs hsFree (by omega) hgrow2 g
  have hsize : A * p^d * q^e * r^f * s^g * u^h < 10^21 := by simpa only [A,mulA] using hlt
  have hsumLast := deficient_prefix (show 0 < A * p^d * q^e * r^f * s^g by omega)
    (show 1 < u^h by omega) h4.total (by simpa only [A,mulA] using hdef)
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ holes (21*x*k),
      firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h = 2*(A * p^d * q^e * r^f * s^g * u^h)+t := by
    by_cases hfit : 10*u+720 ≤ A * p^d * q^e * r^f * s^g
    · have hlast := extend h4 hu huFree (by omega) hfit h
      obtain ⟨t,ht,hex⟩ := small_gap hlast.member hlast.lower hlast.factor
        (by simpa only [A,mulA] using hw) hlast.interval
      exact ⟨t,ht,hlast.total.symm.trans hex⟩
    have hlarge : 16000000 ≤ u := by omega
    have hsingle : h = 1 := by
      by_contra! hc
      have hz := (powL hlarge 2).trans
        (powR hu.pos (by omega : 2 ≤ h))
      exact absurd (leLt (mulLE B₄ hz) hsize) (by decide)
    have heven : 2 ∣ firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
      unfold firstSum
      exact (((((((by decide : 2 ∣ 4).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
    subst h
    rw [pow_one] at hbig htot ⊢
    exact last_gap h4 (by omega) huFree (by omega) heven hsumLast
      (by simpa only [A,mulA,pow_one] using hw) hbig htot
  have htpos := holes_pos hm2 ht
  have clean4 := (clean_power hu (by omega) h)
  have clean3 := clean_mul (clean_power hs (by omega) g) clean4
  have clean2 := clean_mul (clean_power hr (by omega) f) clean3
  have clean1 := clean_mul (clean_power hq (by omega) e) clean2
  have clean0 := clean_mul (clean_power hp (by omega) d) clean1
  refine no_row hp hq hr hs hu hpMin hqMin hrMin hsMin hu0
    hd hdMax he heMax hf hfMax hg hgMax hh hhMax hrow ht
    hc5 g5 hc4 g4 hc3 g3 hc2 g2 hsumLast hsize heq
    (cut_false (by omega) (first_sum hx hk hx0 hk0 i j b) htpos ((powL hpMin 5).trans L₅) ?_ clean0 ?_ ?_ (by simp [extra]))
    (cut_false h1.lower h1.total htpos ((powL hqMin 4).trans L₄) ?_ clean1 ?_ ?_ (by simp [extra]))
    (cut_false h2.lower h2.total htpos ((powL hrMin 3).trans L₃) ?_ clean2 ?_ ?_ (by simp [extra]))
    (cut_false h3.lower h3.total htpos ((powL hsMin 2).trans L₂) ?_ clean3 ?_ ?_
      (extra_two_false (lo := max 29 (r+2)) hs hu (by omega) hsMin
        (by omega) hg (by omega) hh))
  all_goals simp only [A,mulA] at heq ⊢ <;> assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

private lemma mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

private lemma primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

private lemma primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

private lemma primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

private lemma primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (dvdPF (mem_primeCoordinates.mp hx).1)

private lemma primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

private lemma primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma next_pair {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : (x::y::l).Pairwise (λ u v ↦ u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (λ u v ↦ u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := Nat.odd_iff.mp hx
  have := Nat.odd_iff.mp hy
  exact ⟨by omega,h2⟩

private lemma first_of_pairwise {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : (x::l).Pairwise (λ u v ↦ u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases inCons.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

private lemma data_of_mem {n : ℕ} (ho : Odd n) (h5 : ¬ 5 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 5 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := dvdPF (mem_primeCoordinates.mp hx).1
  exact λ heq ↦ h5 (heq ▸ h)

end SingleThreeSevenNine

open SingleThreeSevenNine

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1.H1 := by
  intro n hlt ho ha hdef h3 hc he3 h5 h7
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  have h7m : (7,n.factorization 7) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h5
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h7m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨x,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [forCons, noNil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hx,ox,nx,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h7y : 7 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h7m' := (inCons.mp h7m).resolve_left (by simp)
  have hm7 := first_of_pairwise hpw1.2 h7m' h7y
  have hy7 : y = 7 := (Prod.mk.inj hm7).1
  subst y
  have hpw2 := next_pair hpw1.2 oy ox
  have hx0 : 11 ≤ x := by
    have hl : 7+2 ≤ x := hpw2.1
    by_contra! hs
    exact (by decide +kernel : ∀ z, z < 11 → 9 ≤ z → ¬ z.Prime) x hs hl hx
  have hpw3 := next_pair hpw2.2 ox ok
  have hk0 : x+2 ≤ k := hpw3.1
  have hpw4 := next_pair hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := next_pair hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := next_pair hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := next_pair hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hpw8 := next_pair hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hfinish : first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,he3]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hx hk hx0 hk0 hi hj hb
    hp hq hr hs hu hp0 hq0 hr0 hs0 hu0 hd he hf hg hh hlt hw hdef
