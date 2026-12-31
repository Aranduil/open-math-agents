import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-!
Fang, Theorem 1.1. Nine distinct primes, exact exponent 5 at 3, divisible by 5, no factor 7.

Order the nine prime powers and bound the third prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
open Nat renaming
  mul_le_mul → mB,
  mul_le_mul_left → mL,
  mul_le_mul_right → mR,
  pow_le_pow_left → pL,
  pow_le_pow_right → pR,
  le_of_succ_le → lS,
  le_self_pow → lP,
  mul_lt_mul_of_pos_right → ltR,
  mul_lt_mul_of_pos_left → ltL,
  mem_properDivisors → mP,
  lt_of_mul_lt_mul_right → ltM

open List renaming not_mem_nil → nnL, forall_mem_cons → fC

namespace WeirdNineWithFive5
variable {P a i X w A j S k R b v p x c q y B n r N s T u U d V e f g t h : ℕ}

open List renaming nodup_cons → nC
open Nat renaming properDivisors → pD, mod_eq_zero_of_dvd → mD, odd_iff → oI, not_le → nL, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
alias dT := decide_eq_true_eq
open Bool renaming and_eq_true → aT, or_eq_true → orT
open List renaming mem_cons → iC
open Nat renaming Prime → pN, dvd_of_mem_primeFactors → dP
open Finset renaming sum_insert → sI, sdiff_subset → dS

lemma gapP (a b : ℕ) {p : ℕ} (h : pN p) (u : a ≤ p := by omega)
    (v : ∀ n, n < b → a ≤ n → ¬ pN n := by decide +kernel) :
    b ≤ p := by
  by_contra! e
  exact v p e u h

open List renaming all_eq_true → lT
open Bool renaming false_or → fOr, or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, le_mul_of_pos_right → lM, mul_div_cancel_left → dC, dvd_of_mod_eq_zero → dM

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false
alias leT := le_trans

abbrev totalD (n : ℕ) := ∑ d ∈ n.divisors, d

def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

lemma sum_divisors_prime_pow_eq_sigmaPE (hp : pN p) (e : ℕ) :
    totalD (p ^ e) = sigmaPE p e := by
  rw [totalD, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

lemma sum_divisors_mul_coprime (h : Nat.Coprime a b) :
    totalD (a * b) = totalD a * totalD b := by
  simpa [totalD, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sum_div_split (hn : 0 < n) :
    totalD n = (∑ d ∈ (pD n), d) + n := by
  rw [totalD, ← Nat.insert_self_properDivisors hn.ne', sI Nat.self_notMem_properDivisors]
  omega

lemma pseudoperfect_of_complement (hn : 0 < n)
    (hAb : 2 * n < totalD n)
    {T : Finset ℕ} (hT : T ⊆ (pD n))
    (hsum : ∑ d ∈ T, d = totalD n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, (pD n) \ T, dS, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil => simpa [pushIv, ValidIvs] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [ValidIvs, fC] at hacc
    rw [pushIv]
    split <;> simp only [ValidIvs, fC]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

lemma validIvs_mergeIvsRev {S : Finset ℕ} :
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
      simp only [ValidIvs, fC] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sI (λ u ↦ hx (hT u)), hs]; omega

def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [subsetSumIvs, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (nC.mp h).1)
      (validIvs_subsetSumIvs xs (nC.mp h).2)

def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (lT.mp hc iv hiv)
  simp only [aT, dT] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

open Finset in
lemma combine (hq : pN q) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ pD B) :
    ∃ T ⊆ pD (q * B), ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (q * ·), ?_, ?_⟩
  · rw [union_subset_iff, image_subset_iff]
    refine ⟨λ _ h ↦ mP.mpr ?_, λ _ h ↦ mP.mpr ?_⟩
    · have d := (Nat.mem_divisors.mp (hU h)).1.trans hAB
      exact ⟨d.trans (dvd_mul_left _ _), (leD hB d).trans_lt (by simpa using ltR hq.one_lt hB)⟩
    have d := mP.mp (hV h)
    exact ⟨Nat.mul_dvd_mul_left _ d.1, ltL d.2 hq.pos⟩
  rw [sum_union, sum_image (λ _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hq.pos), mul_sum]
  rw [disjoint_left]
  intro _ h v
  obtain ⟨x, _, rfl⟩ := mem_image.mp v
  exact hqA ((dR q x).trans (Nat.mem_divisors.mp (hU h)).1)

lemma sig_mul_pow (hq : pN q) (hqA : ¬ q ∣ A) (j : ℕ) :
    totalD (A * q ^ j) = totalD A * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

/- ### Subset sums grow along a coprime prime power (threshold 87) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 + A ≤ totalD A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

-- The geometric bound leaves this list of possible third primes.
def choices : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

def holes : ℕ → List ℕ
  | 11 => [2,7,22]
  | 13 => [2,7,11]
  | 17 => [2,7,11]
  | 19 => [2,7,11,26]
  | 23 => [2,7,11,22,34]
  | 29 => [2,7,11,22,26,67]
  | 31 => [2,7,11,22,26,38]
  | 37 => [2,7,11,22,26,34,71]
  | 41 => [2,7,11,22,26,34,38,67,79]
  | 43 => [2,7,11,22,26,34,38]
  | 47 => [2,7,11,22,26,34,38]
  | 53 => [2,7,11,22,26,34,38,79]
  | 59 => [2,7,11,22,26,34,38]
  | 61 => [2,7,11,22,26,34,38,83]
  | 67 => [2,7,11,22,26,34,38]
  | 71 => [2,7,11,22,26,34,38,67]
  | 73 => [2,7,11,22,26,34,38,67,71]
  | 79 => [2,7,11,22,26,34,38,67,71]
  | 83 => [2,7,11,22,26,34,38,67,71,79]
  | _ => [2,7,11,22,26,34,38,67,71,79,83]

def bad (w b : ℕ) : Bool := (holes w).contains b

def shf (w b : ℕ) : ℕ := if bad w (b-1) then 2 else 1

def short (w : ℕ) : List ℕ := [1,3,5,9,15,27,45,w,3*w,5*w]

def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (1215*w % d = 0 ∧ d < 13365)) &&
    (List.range 87).all (λ b ↦ if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w)))

lemma small_table : choices.all smallOK = true := by
  rw [List.all_eq_true]
  intro w hw
  simp only [choices, iC, nnL, orF] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma small_row (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, 1215*w % d = 0 ∧ d < 13365) ∧
    ∀ b < 87, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := lT.mp small_table w hw
  simpa only [smallOK,aT,dT,List.all_eq_true,
    List.mem_range] using hx

lemma shift_ok (hw : w ∈ choices) (b : ℕ) (hb : b < 87) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2 := by
  simpa only [hh, if_true, dT] using (small_row hw).2 b hb

lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : 1215*w ∣ B) (hB : 13365 ≤ B)
    (hb : b < 87) (hbad : bad w b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ (pD B) := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dM h0) hP0, by omega⟩
  have h0 : containedB [(b,b)] (subsetSumIvs (short w)) = true := by
    simpa [hbad] using ht b hb
  exact validIvs_contained (validIvs_sub hsub (validIvs_subsetSumIvs _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma half_core (hw : w ∈ choices) (hA : 13365 ≤ A) (hP0 : 1215*w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 173 + A ≤ totalD A)
    (h2 : totalD A + 174 * q + q * A ≤ q * totalD A)
    (hmono : totalD A + B ≤ totalD B + A)
    (t : ℕ) (ht : 87 ≤ t)
    (ht2 : 2 * t + q * B ≤ totalD A + q * totalD B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 87) q
  have hml := Nat.mod_lt (t - 87) hq.pos
  obtain ⟨b,hl,hu,hbb⟩ : ∃ b, q*b + 87 ≤ t ∧ t < q*b + 3*q + 87 ∧
      (b < 87 → bad w b = false) := by
    generalize (t-87)/q = d at hdm
    by_cases h : d < 87 ∧ bad w d = true
    · obtain ⟨e,i,j⟩ := shift_ok hw _ h.1 h.2
      have := mL q i
      have := mL q j
      refine ⟨d-shf w d,?_,?_,λ _ ↦ e⟩ <;> rw [Nat.mul_sub] <;> omega
    · exact ⟨d,by omega,by omega,λ u ↦ Bool.eq_false_iff.2 λ e ↦ h ⟨u,e⟩⟩
  obtain ⟨U, hU, hUs⟩ := hPA (t-q*b) (by omega) (by omega)
  have hV : ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 87 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      have g := mL q hmono
      refine Nat.le_of_mul_le_mul_left ?_ hq.pos
      simp only [Nat.mul_add] at g ⊢
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs,hUs,hVsum]; omega⟩

lemma step (hw : w ∈ choices) (hA : 13365 ≤ A) (hP0 : 1215*w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 173 + A ≤ totalD A)
    (h2 : totalD A + 174 * q + q * A ≤ q * totalD A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := mU (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := lM A hX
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
        mL _ hXY
      have k2 : (totalD A - A) * 1 ≤ (totalD A - A) * q ^ j :=
        mL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ totalD A * q ^ j := mR _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact mU hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        totalD A + q * totalD (A * q ^ j)
    · exact half_core hw hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono
        (totalD A + q * (totalD (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1770/1000 -/

lemma grow' (hw : w ∈ choices) (hA : 13365 ≤ A) (hP0 : 1215*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * totalD A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 173 + A ≤ totalD A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) := by
  have h2 : totalD A + 174 * q + q * A ≤ q * totalD A := by
    have k1 : q * (1770 * A) ≤ q * (1000 * totalD A) := mL q hr
    have k2 : 13 * totalD A ≤ q * totalD A := mR _ hlo
    have k3 : q * 13365 ≤ q * A := mL q hA
    have e1 : q * (1770 * A) = 1770 * (q * A) := by ring
    have e2 : q * (1000 * totalD A) = 1000 * (q * totalD A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1770 * (A * q ^ e) = (1770 * A) * q ^ e := by ring
    _ ≤ (1000 * totalD A) * q ^ e := mR _ hr
    _ ≤ (1000 * totalD A) * sigmaPE q e := mL _ (sigmaPE_ge_pow q e)
    _ = 1000 * (totalD A * sigmaPE q e) := by ring

lemma grow (hw : w ∈ choices) (hA : 13365 ≤ A) (hP0 : 1215*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * totalD A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 300 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * totalD (A * q ^ e) :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, aT, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine nC.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, aT] at h
      exact nodup_of_descB h.2

def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H2.R1.H1.lean#L859-L870 (via LTS Wiki)
lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [sI (λ h ↦ hv (ht h)), hs]
    omega

-- The sorted tail of small divisors supplies an initial interval.
-- A larger divisor may extend it whenever the translated interval touches it.
def buildInterval : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, high =>
    if x ≤ 300 then containedB [(87,high)] (subsetSumIvs (x::xs))
    else decide (87+x ≤ high-x+1) && buildInterval xs (high-x)

lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 87 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [buildInterval] at hc
  | cons x xs ih =>
    rw [buildInterval] at hc
    split at hc
    · exact validIvs_contained (validIvs_subsetSumIvs _ hd) hc _ (List.mem_singleton_self _)
    · rw [aT] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := nC.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact subsetSumIntervalInsert (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (ofT htouch) t ht (by omega)

def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 174) ||
    buildInterval ((divsS fs).filter (λ d ↦ decide (d < P))) (S - P - 87)) &&
  decide (1770 * P ≤ 1000 * S)

lemma pp_of_baseOK {fs : List (ℕ × ℕ)} (hS : totalD P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1770 * P ≤ 1000 * totalD P := by
  unfold baseOK at hok
  simp only [aT, orT] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact ofT hr⟩
  have hv : ((divsS fs).filter (λ d ↦ decide (d < P))).toFinset ⊆ (pD P) := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := ofT (lT.mp hdv d hd)
    have h5 := ofT (List.mem_filter.mp hd).2
    exact mP.mpr ⟨dM h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := ofT hc
    omega
  · obtain ⟨U,hu,hs⟩ := buildInterval_ok ((nodup_of_descB hnd).filter _) hc t ht (by omega)
    exact ⟨U,hu.trans hv,hs⟩

lemma ndvd_mul2 {q a b : ℕ} (hq : pN q) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndvd_pow {q p e : ℕ} (hq : pN q) (hp : pN p) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure Covered (w A S : ℕ) : Prop where
  lower : 13365 ≤ A
  member : w ∈ choices
  factor : 1215*w ∣ A
  total : totalD A = S
  interval : PP A
  ratio : 1770 * A ≤ 1000 * totalD A

lemma extend (h : Covered w A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 5*p+300 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lM _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

lemma small_gap (hc : w ∈ choices) (hn : 13365 ≤ n) (hd : 1215*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, totalD n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := totalD n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 87 with h | h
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

def wheel : ℕ := 2 * 3 * 5 * 7 * 11

def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok (hq : pN q) (hl : 13 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  simp only [wheel, hq.dvd_mul, not_or]
  repeat' apply And.intro
  all_goals exact λ h ↦ (leD (by decide) h).not_gt (lt_of_lt_of_le (by decide) hl)

set_option maxHeartbeats 750000 in
lemma wide_ok (hq : pN q) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  simp only [wide, hq.dvd_mul, not_or]
  repeat' apply And.intro
  all_goals exact λ h ↦ (leD (by decide) h).not_gt (lt_of_lt_of_le (by decide) hl)

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, aT] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- If U is the final prime power and V is its divisor sum then
-- V-1 is the prime times V-U. This gives an exact divisibility test.
def rejectPower (r R T e : ℕ) : Bool :=
  let U := R/r^e
  let V := T/sigmaPE r e
  R % r^e != 0 || T % sigmaPE r e != 0 || decide (V ≤ U) || (V-1) % (V-U) != 0

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    ((decide (128 ≤ lo) && gN wide R != 1) ||
      scan (λ j ↦
        let r := l+2*j
        R % r != 0 || scan (λ d ↦ rejectPower r R T (d+1)) 7) ((cap+2-l)/2))

-- A Bézout coefficient w with 2*A*w = g modulo S, for g = gcd(2*A,S),
-- forces g*R = -t*w modulo S. Check the coefficient before using it.
def reject (lo A S t g x : ℕ) : Bool :=
  let R := x / g
  decide (g * (10^21 / A) < x) || x % g != 0 || (2*A*R+t) % S != 0 ||
    gN wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

def residueTest (lo A S t : ℕ) : Bool :=
  let g := gN (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := (t*w) % S
  let n := (g * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 512) && (2*A*w % S == g % S) &&
    scan (λ j ↦ reject lo A S t g (S*(j+1)-m)) n)

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clean_mul (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clean_power (hp : pN p) (h : 13 ≤ p) (i : ℕ) :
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
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
        · left
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
    exact aux.imp And.left And.right

lemma residue_false {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) (hxtra : extra lo R T = false) : residueTest lo A S t = false := by
  let g := gN (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := t*w % S
  have hg : gN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ht
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject lo A S t g (g * R) = false := by
    have hcop : gN wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mL g hcap)
    simp only [reject, dC _ hg0, hcop, bF,
      mD (dR g R), mD (dR S T),
      dF H, fOr, ← h, dC _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest lo A S t = true := by simpa using he
  simp only [residueTest, mD hg, bF, fOr,
    aT, beq_iff_eq, dT] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ g [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ g * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dR S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := mU hg0 hr
  have hlim := mL g hcap
  obtain ⟨_|k,hk⟩ := hdiv
  · rw [Nat.mul_zero] at hk
    omega
  have hj := scan_ok hscan (i := k) (show k < (g*(10^21/A)+S)/S by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hs, Nat.mul_comm _ S]
    omega)
  simp [← hk, m, w] at hj
  cases hre.symm.trans hj

def first (i w j k b : ℕ) := 243 * 5^i * w^j * k^b
def firstSum (i w j k b : ℕ) :=
  364 * sigmaPE 5 i * sigmaPE w j * sigmaPE k b

def seed (i w j : ℕ) := 243 * 5^i * w^j
def seedSum (i w j : ℕ) := 364 * sigmaPE 5 i * sigmaPE w j

def trial (i w j : ℕ) := baseOK (seed i w j) (seedSum i w j) [(3,5),(5,i),(w,j)]

lemma seed_sum (hw : pN w) (hw0 : 11 ≤ w) (i j : ℕ) :
    totalD (seed i w j) = seedSum i w j := by
  have h5 : pN 5 := by decide
  have hnw : ¬ w ∣ 243 * 5^i := by
    rw [show (243 : ℕ) = 3^5 by decide]
    exact ndvd_mul2 hw (ndvd_pow hw (by decide : pN 3) (by omega))
      (ndvd_pow hw h5 (by omega))
  have hpow : totalD (243 : ℕ) = 364 := by
    rw [show (243 : ℕ) = 3^5 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : pN 3)]
    decide
  rw [seed, seedSum, sig_mul_pow hw hnw j, sig_mul_pow (A := 243) h5 (by decide) i, hpow]

lemma seed_free (hw : pN w) (hw0 : 11 ≤ w) (hp : pN p)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ seed i w j := by
  unfold seed
  rw [show (243 : ℕ) = 3^5 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : pN 3) (by omega))
    (ndvd_pow hp (by decide : pN 5) (by omega)))
    (ndvd_pow hp hw (by omega))

lemma first_sum (hw : pN w) (hw0 : 11 ≤ w)
    (hk : pN k) (hk0 : w < k) (i j b : ℕ) :
    totalD (first i w j k b) = firstSum i w j k b := by
  change totalD (seed i w j * k^b) = seedSum i w j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hw hw0 hk hk0 i j) b, seed_sum hw hw0]

lemma start_covered (hw : pN w) (hw0 : 11 ≤ w) (hmem : w ∈ choices)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trial i w j = true) :
    Covered w (seed i w j) (seedSum i w j) := by
  have hs := seed_sum hw hw0 i j
  have hp := pp_of_baseOK hs ht
  have hd : 1215*w ∣ seed i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 243) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < seed i w j := by unfold seed; positivity
  exact ⟨(mL 1215 hw0).trans (leD hpos hd),hmem,hd,hs,hp.1,hp.2⟩

def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest (if m = 2 then p else 0) A S t

def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The final upper bound is always checked in expand.
def seek (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outside A S m mid then seek A S m fuel l mid else seek A S m fuel mid u

def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    gN wheel p != 1 || (decide (128 ≤ p) && gN wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 9)) ((cap+1-l)/2)

def afterQ (t q A S : ℕ) : Bool :=
  cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ below X Y 2 (r+2) || cut X Y t 2 (r+2))

def afterP (t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  cut A S t 4 l || expand A S 4 l (afterQ t)

def row (w k A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes w).all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP t))

def startRow (i w j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (13*17*19*23*29*31)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^6) || below A S 6 (w+2) ||
    expand A S 6 (max 13 (w+2)) (row w)

def rowsFor (w i : ℕ) : Bool :=
  scan (λ j ↦ startRow i w (j+1)) 9

def initial (w i j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (13*17*19*23*29*31)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^6) || below A S 6 (w+2) || trial i w j

def seedsFor (w i : ℕ) : Bool :=
  scan (λ j ↦ initial w i (j+1)) 9

def seedBlock (w : ℕ) : Bool :=
  scan (λ i ↦ seedsFor w (i+1)) 13

def searchBlock (w : ℕ) : Bool :=
  scan (λ i ↦ rowsFor w (i+1)) 13

lemma scan_intro {f : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → f i = true) :
    scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, aT]
    exact ⟨h n (by omega), ih (λ i hi ↦ h i (by omega))⟩

-- Separate kernel declarations keep the interval computations independent.

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock_ok (hm : w ∈ choices) : seedBlock w = true := by
  simp only [choices, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold seedBlock
    apply scan_intro
    intro i hi
    change i < 13 at hi
    interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock_ok (hm : w ∈ choices) : searchBlock w = true := by
  simp only [choices, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold searchBlock
    apply scan_intro
    intro i hi
    change i < 13 at hi
    interval_cases i <;> decide +kernel

lemma deficient_prefix (hp : 0 < A) (hR : 1 < R)
    (h : totalD A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dR _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

lemma cut_false {w A S t R T m p : ℕ}
    (hA : Covered w A S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 13365) hA.lower
  have hdef := deficient_prefix hp hR hA.total hd
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := leLt (mL A hpow) hc
  simp only [cut, dF (nL.mpr hsm), dF (nL.mpr hdef), hn,
    orB]

lemma geom_bound {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * sigmaPE p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [sigmaPE, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * sigmaPE p e) * p := by ring
      _ ≤ p + ((u-1) * sigmaPE p e) * p := aR (by omega) _
      _ = ((u-1) * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mR p ih

lemma geomP (u p e : ℕ) (hu : 2 ≤ u := by decide) (hp : u ≤ p := by omega) :
    (u-1)*sigmaPE p e ≤ u*p^e := lS (geom_bound hu hp e)

def RatioCap (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

lemma capLast (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RatioCap v 1 (p^e) (sigmaPE p e) :=
  ⟨hv, by simpa only [pow_one] using lS (geom_bound hv hp e)⟩

lemma capMul (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RatioCap v n N T) :
    RatioCap v (n+1) (p^e * N) (sigmaPE p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mB (lS (geom_bound b.1 hp e)) b.2 using 1 <;> ring

lemma capLt (b : RatioCap v n N T) (h : 2*A*N < S*T) :
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact dF (nL.mpr (ltM bound))

lemma capAdd (b : RatioCap v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

lemma rejectPower_false (hr : pN r) (hg : 0 < g) :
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
      exact mD (dvd_mul_left _ _)
  simp only [rejectPower, dC _ (pow_pos hr.pos f),
    dC _ (sigmaPE_pos r f), mD (dR (r^f) (s^g)),
    mD (dR (sigmaPE r f) (sigmaPE s g)), hv.2,
    dF (nL.mpr hv.1), bF, orB]

set_option maxHeartbeats 800000 in
lemma extra_two_false {lo r s f g : ℕ} (hr : pN r) (hs : pN s)
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 7) (hg : 0 < g) :
    extra lo (r^f * s^g) (sigmaPE r f * sigmaPE s g) = false := by
  let R := r^f * s^g
  let T := sigmaPE r f * sigmaPE s g
  have hr2 := hr.two_le
  have hprod := mB (lS (geom_bound hr2 le_rfl f))
    (lS (geom_bound hr2 hrs g))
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
      _ ≤ ((r-1)^2 + 2*r)*T := mR T (by omega)
      _ ≤ r*(r*R + 2*T) := by
        rw [add_mul]
        convert aR hmul (2*r*T) using 1
        ring
  by_contra h
  have hh : extra lo R T = true := by simpa using h
  simp only [extra, aT, dT] at hh
  obtain ⟨⟨⟨-,ht⟩,-⟩,hsn⟩ := hh
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hw' : (decide (128 ≤ lo) && gN wide R != 1) = false := by
    by_cases h : 128 ≤ lo
    · have hcop : gN wide R = 1 := ((wide_ok hr (by omega)).pow_right f).mul_right
        ((wide_ok hs (by omega)).pow_right g)
      simp [hcop]
    · simp [h]
  rw [hw', fOr] at hsn
  have hsmall : (r+1)*r^f ≤ r*sigmaPE r f := by
    cases f with
    | zero => omega
    | succ e =>
      rw [sigmaPE, mul_add r, add_mul, one_mul, add_comm (r * r^(e+1)), pow_succ' r e]
      exact aR (mL r (sigmaPE_ge_pow r e)) _
  have hbound : (r+1)*R ≤ r*T := by
    unfold R T
    rw [← mulA, ← mulA]
    exact mB hsmall (sigmaPE_ge_pow s g)
  have hlower : R / (T-R) ≤ r := by
    rw [add_mul, one_mul] at hbound
    apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.mul_sub]
    omega
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := oI.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scan_ok hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, mD hdiv, bF, fOr] at hx
  have hd := scan_ok hx (i := f-1) (by omega)
  rw [sC hf] at hd
  exact Bool.false_ne_true ((rejectPower_false (f := f) hr hg).symm.trans hd)

lemma lower_ok (he : 1 ≤ e)
    (h : S * sigmaPE p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltM
    (leLt (mL S (sigmaPE_ge_pow p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ sigmaPE p (e+1) := by
      rw [sigmaPE, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact aR (sigmaPE_ge_pow p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltM hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 13 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 9)
    (hnext : S * sigmaPE p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := oI.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, aT] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mL A (pL hvp m)) hs
    simp only [outside, dF (nL.mpr hsm), hgeo v hv hvp, orB]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gN wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && gN wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gN wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bF, fOr] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 9 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [sC he] at hd

-- At 97 or above the geometric bounds for seven consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
lemma first_choices
    (hw : pN w) (hw0 : 11 ≤ w) (hk : pN k)
    (_hp : pN p) (hq : pN q) (_hr : pN r) (hs : pN s) (hu : pN u)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) :
    w ∈ choices := by
  have hwLimit : w < 97 := by
    by_contra! hz
    have hk101 := gapP 99 101 hk
    have hp103 : 103 ≤ p := by omega
    have hq107 := gapP 105 107 hq
    have hr109 : 109 ≤ r := by omega
    have hs113 := gapP 111 113 hs
    have hu127 := gapP 115 127 hu
    have t5 := geomP 5 5 i
    have tw := geomP 97 w j
    have tk := geomP 101 k b
    have tp := geomP 103 p d
    have tq := geomP 107 q e
    have tr := geomP 109 r f
    have ts := geomP 113 s g
    have tu := geomP 127 u h
    have hprod := (mB (mB (mB (mB (mB (mB (mB t5 tw) tk) tp) tq) tr) ts) tu)
    have hupper : 153764421363302400 * (firstSum i w j k b * sigmaPE p d * sigmaPE q e *
        sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
        307393132604527060 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) := by
      unfold firstSum first
      convert mL (243*364) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 97 → 11 ≤ n → pN n → n ∈ choices) w hwLimit hw0 hw

lemma holes_pos (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact ofT (lT.mp (lT.mp h w hw) t ht)

lemma choose
    (hm : w ∈ choices) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : pN k) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i w j * k^6 < 10^21)
    (hp : first i w j k b * (17*19*23*29*31) < 10^21)
    (hnext : firstSum i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false) :
    trial i w j = true ∧ k < 800 ∧ row w k (first i w j k b) (firstSum i w j k b) = true := by
  have hlim : seed i w j * (13*17*19*23*29*31) < 10^21 := by
    rw [show 13*17*19*23*29*31 = 13*(17*19*23*29*31) by decide, ← mulA]
    exact leLt (mR _ (mL (seed i w j)
      (hks.trans (lP (by omega : b ≠ 0) k)))) hp
  have h5 := lP (by omega : i ≠ 0) 5
  have h11 := hw0.trans (lP (by omega : j ≠ 0) w)
  have hi' : i ≤ 13 := by
    by_contra! h
    have hlow := mB (mL 243
      (pR (by decide : 0 < 5) h)) h11
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hj' : j ≤ 9 := by
    by_contra! h
    have hlow := mB (mL 243 h5)
      ((pL hw0 10).trans (pR (by omega : 0 < w) h))
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hb' : b ≤ 9 := by
    by_contra! h
    have ha := mB (mL 243 h5) h11
    have h13 := (pL hks 10).trans (pR hk.pos h)
    have hm := mR (17*19*23*29*31) (mB ha h13)
    exact absurd (leLt hm hp) (by decide)
  have hseed : 13365 ≤ seed i w j := mB (mL 243 h5) h11
  have hmax : k < 800 := by
    by_contra! h
    exact absurd (leLt (mB hseed (pL h 6)) hcap) (by decide)
  have hdef : seedSum i w j < 2*seed i w j := by
    have hh : seedSum i w j * k^b ≤ firstSum i w j k b :=
      mL _ (sigmaPE_ge_pow k b)
    have hlt : seedSum i w j * k^b < 2*seed i w j * k^b := by
      rw [mulA 2]
      exact leLt hh hnext
    exact ltM hlt
  have hlow := leLt (mL (seed i w j) (pL hkw 6)) hcap
  have hinit : ¬ (2*seed i w j ≤ seedSum i w j ∨ 10^21 ≤ seed i w j * (w+2)^6) := by omega
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  have hh := scan_ok (scan_ok (searchBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  simp only [sC hi, sC hj, initial, startRow,
    dF (nL.mpr hlim), dF hinit,
    geo (w+2) (by omega) hkw, fOr] at hs hh
  exact ⟨hs,hmax,expand_ok hh hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩

lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
lemma no_row
    (hp : pN p) (hq : pN q) (hr : pN r)
    (hp0 : max 17 (k+2) ≤ p) (hq0 : max 19 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 8) (he' : e ≤ 7) (hf' : f ≤ 7)
    (hrow : row w k (first i w j k b) (firstSum i w j k b) = true) (ht : t ∈ holes w)
    (h5 : first i w j k b * p^5 < 10^21)
    (h4 : first i w j k b * p^d * q^4 < 10^21)
    (h3 : first i w j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (firstSum i w j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (firstSum i w j k b * sigmaPE p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) 3 v = false)
    (g2 : below (first i w j k b * p^d * q^e * r^f)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 (r+2) = false)
    (h0 : cut (first i w j k b) (firstSum i w j k b) t 5 (max 17 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (firstSum i w j k b * sigmaPE p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) t 3 (q+2) = false)
    (h3' : cut (first i w j k b * p^d * q^e * r^f)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (r+2) = false) :
    False := by
  have hbr := lT.mp hrow t ht
  simp only [h0, fOr] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hr' := next_data (p := r) (by omega) h3'
  have hpc := expand_ok hbr hp (by omega) hp0 h5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP, h1, fOr] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ, h2, fOr] at hqc
  have hrc := expand_ok hqc hr (by omega) hr0 h3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [g2, h3', fOr, Bool.false_eq_true] at hrc

-- A positive exponent gives at least the top two terms in the
-- divisor sum. Bounding the base from above lowers this ratio.
lemma sigma_lower (he : 1 ≤ e) (hc : p ≤ c) :
    (c+1) * p^e ≤ c * sigmaPE p e := by
  cases e with
  | zero => omega
  | succ e =>
    have aux : p^(e+1) ≤ c * sigmaPE p e := by
      rw [pow_succ']
      exact mB hc (sigmaPE_ge_pow p e)
    rw [sigmaPE, mul_add c, add_mul, one_mul, add_comm (c * p^(e+1))]
    exact aR aux _

-- An eight-prime proper divisor stays deficient even after all
-- its exponents except the first are reduced to one. Bound its size.
def below80 : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

def mass : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, S, _ => decide (76000000000 ≤ A ∨ 2*A ≤ S)
  | d+1, A, S, l =>
    decide (76000000000 ≤ A*l^(d+1) ∨ 2*A ≤ S) ||
    (decide (76000000000 ≤ A*80^(d+1)) &&
      below80.all (λ p ↦ decide (p < l) || mass d (A*p) (S*(p+1)) (p+2)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma mass_start : mass 6 1215 2184 11 = true := by decide +kernel

lemma mass_auto {d A S l : ℕ}
    (h : 76000000000 ≤ A*l^d ∨ 2*A ≤ S) : mass d A S l = true := by
  cases d with
  | zero => simpa [mass] using h
  | succ d => simp only [mass, decide_eq_true h, Bool.true_or]

lemma mass_next {d A S l p : ℕ} (hp : pN p) (hl : 11 ≤ l) (hlp : l ≤ p)
    (h : mass (d+1) A S l = true) : mass d (A*p) (S*(p+1)) (p+2) = true := by
  have enough : 76000000000 ≤ A*p^(d+1) → mass d (A*p) (S*(p+1)) (p+2) = true := by
    intro hsize
    apply mass_auto
    left
    rw [pow_succ', ← mulA] at hsize
    exact hsize.trans (mL _ (pL (by omega) _))
  simp only [mass, orT, aT, dT,
    List.all_eq_true] at h
  rcases h with (hsize|hratio)|⟨hcap,h⟩
  · exact enough (hsize.trans (mL _ (pL hlp _)))
  · apply mass_auto
    right
    rw [← mulA]
    exact mB hratio (by omega)
  · by_cases h80 : 80 ≤ p
    · exact enough (hcap.trans (mL _ (pL h80 _)))
    have hm := (by decide +kernel : ∀ x, x < 80 → 11 ≤ x → pN x → x ∈ below80)
      p (by omega) (by omega) hp
    have hh := h p hm
    exact hh.resolve_left (by omega)

lemma prefix_mass {i w j k b p d q e r f s g : ℕ}
    (hw : pN w) (hk : pN k) (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hkp : k+2 ≤ p)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hσ : firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g <
      2*(first i w j k b * p^d * q^e * r^f * s^g)) :
    76000000000 ≤ first i w j k b * p^d * q^e * r^f * s^g := by
  have h0 := mass_next hw le_rfl hw0 mass_start
  have h1 := mass_next hk (by omega) hkw h0
  have h2 := mass_next hp (by omega) hkp h1
  have h3 := mass_next hq (by omega) hpq h2
  have h4 := mass_next hr (by omega) hqr h3
  have h5 := mass_next hs (by omega) hrs h4
  rw [mass, dT] at h5
  rcases h5 with h5|h5
  · exact h5.trans (mB (mB (mB (mB
      (mB (mB (mL 243 (lP (by omega : i ≠ 0) 5))
        (lP (by omega : j ≠ 0) w)) (lP (by omega : b ≠ 0) k))
        (lP (by omega : d ≠ 0) p)) (lP (by omega : e ≠ 0) q))
        (lP (by omega : f ≠ 0) r)) (lP (by omega : g ≠ 0) s))
  · let A := first i w j k b * p^d * q^e * r^f * s^g
    let S := firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g
    let D := 1215*w*k*p*q*r*s
    have hD : 0 < D := by
      have := hw.pos; have := hk.pos; have := hp.pos
      have := hq.pos; have := hr.pos; have := hs.pos
      unfold D
      positivity
    have t := mB (mB (mB (mB
      (mB (mB (sigma_lower (p := 5) hi le_rfl)
        (sigma_lower (p := w) hj le_rfl)) (sigma_lower (p := k) hb le_rfl))
        (sigma_lower (p := p) hd le_rfl)) (sigma_lower (p := q) he le_rfl))
        (sigma_lower (p := r) hf le_rfl)) (sigma_lower (p := s) hg le_rfl)
    have hbound : 2184*(w+1)*(k+1)*(p+1)*(q+1)*(r+1)*(s+1) * A ≤ D * S := by
      unfold A S D firstSum first
      convert mL (243*364) t using 1 <;> ring
    have bad : D * (2*A) ≤ D * S := by
      rw [← mulA, mul_comm D 2]
      exact leT (mR A h5) hbound
    exact absurd bad (not_le.mpr (ltL hσ hD))

lemma more (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

lemma bound (m : ℕ) (h : a ≤ X) (c : X * p^n < 10^21)
    (z : 10^21 ≤ a*m^n := by decide) : p < m := by
  by_contra! u
  exact (not_lt.mpr z) (leLt (mB h (pL u n)) c)

set_option maxHeartbeats 5500000 in
lemma ruled_out
    (hw' : pN w) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : pN k) (hks : 13 ≤ k)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  obtain ⟨freep, freeq, freer, frees, freeu⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) ∧
      (¬ u ∣ A * p^d * q^e * r^f * s^g) := by
    unfold A first
    and_intros
    all_goals
      repeat' first
        | exact seed_free hw' hw0 (by assumption) (by omega) i j
        | exact ndvd_pow (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have B₀ : 173745 ≤ A := mB (mB (mL 243
    (lP (by omega : i ≠ 0) 5)) (hw0.trans (lP (by omega : j ≠ 0) w)))
    (hks.trans (lP (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lP (by omega) _
  have hqe : q ≤ q^e := lP (by omega) _
  have hrf : r ≤ r^f := lP (by omega) _
  have hsg : s ≤ s^g := lP (by omega) _
  have huh : u ≤ u^h := lP (by omega) _
  have hp17 := gapP 15 17 hp
  have hq19 : 19 ≤ q := by omega
  have hr23 := gapP 21 23 hr
  have hs29 := gapP 25 29 hs
  have hu31 : 31 ≤ u := by omega
  have wp := hp17.trans hpd
  have wq := hq19.trans hqe
  have wr := hr23.trans hrf
  have ws := (show 29 ≤ s by omega).trans hsg
  have wu := hu31.trans huh
  have hp0 := max_le hp17 hkp
  have hq1 := max_le hq19 hq0
  have L₁ : u^1 ≤ u^h := by simpa using huh
  have L₂ := more hsg L₁
  have L₃ := more hrf L₂
  have L₄ := more hqe L₃
  have L₅ := more hpd L₄
  have hmin : (max 17 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
    (pL hp0 5).trans L₅
  have hbound := leLt (mL (first i w j k b) hmin) hlt
  have hcap6 : seed i w j * k^6 < 10^21 := by
    rw [show seed i w j * k^6 = seed i w j * k * k^5 by ring]
    exact leLt (mB (mL _ (lP
      (by omega : b ≠ 0) k)) (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  have htot : totalD (A * p^d * q^e * r^f * s^g * u^h) =
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    rw [sig_mul_pow hu freeu,
      sig_mul_pow hs frees,
      sig_mul_pow hr freer,
      sig_mul_pow hq freeq,
      sig_mul_pow hp freep, show A = seed i w j * k^b from rfl,
      sig_mul_pow hk (seed_free hw' hw0 hk (by omega) i j), seed_sum hw' hw0]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by
      simpa only [A,mulA] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g * u^h by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := hu.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g * u^h <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, y := hz.1
    omega
  have hmem := first_choices hw' hw0 hk hp hq hr hs hu hkw hkp hq0 hr0 hs0 hu0 hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false := by
    intro v hv hvk
    refine capLt (capMul k b hvk (capMul p d (by omega) (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))))) ?_
    simpa only [A,seed,seedSum,first,firstSum,mulA] using hbig
  have hminProd : first i w j k b * (17*19*23*29*31) < 10^21 := by
    rw [show (17*19*23*29*31 : ℕ) = 17*(19*(23*(29*31))) by decide]
    exact leLt (mL _ (mB wp
      (mB wq (mB wr (mB ws wu))))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact ltLe (by decide : 1 < 17^5)
        ((pL hp17 5).trans L₅))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := leLt (mL (first i w j k b)
    (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  obtain ⟨hor,hk800,hrow⟩ := choose hmem hw0 hkw hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := start_covered hw' hw0 hmem (by omega : 1 ≤ i) hj hor
  have h0 : Covered w A (firstSum i w j k b) := extend hseed hk (seed_free hw' hw0 hk (by omega) i j)
    (by omega) (leT (show 5*k+300 ≤ 13365 by omega) hseed.lower) b
  have hdMax : d ≤ 8 := by
    by_contra! hc
    have hz : 17^9 ≤ p^d := (pL (by omega : 17 ≤ p) 9).trans
      (pR hp.pos hc)
    have hn := leLt (mB B₀ (mB hz (mB wq (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc5 : A * p^5 < 10^21 :=
    leLt (mL _ L₅) (by simpa only [A,mulA] using hlt)
  have Mp := bound 2100 B₀ hc5
  have h1 := extend h0 hp freep
    (by omega) (by omega) d
  have B₁ : 2953665 ≤ A * p^d := mB B₀ wp
  have heMax : e ≤ 7 := by
    by_contra! hc
    have hz : 19^8 ≤ q^e := (pL (by omega : 19 ≤ q) 8).trans
      (pR hq.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB hz (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have Mq := bound 6000 B₁ hc4
  have h2 := extend h1 hq freeq
    (by omega) (by omega) e
  have B₂ : 56119635 ≤ A * p^d * q^e := mB B₁ wq
  have hfMax : f ≤ 7 := by
    by_contra! hc
    have hz : 23^8 ≤ r^f := (pL (by omega : 23 ≤ r) 8).trans
      (pR hr.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB hz (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have Mr := bound 60000 B₂ hc3
  have h3 := extend h2 hr freer
    (by omega) (by omega) f
  have B₃ : 1290751605 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hgMax : g ≤ 7 := by
    by_contra! hc
    have hz8 : 29^8 ≤ s^g := (pL hs29 8).trans
      (pR hs.pos hc)
    have hn := leLt (mB B₀ (mB wp
      (mB wq (mB wr (mB hz8 wu))))) hlt
    exact absurd hn (by decide)
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have Ms := bound 3000000 B₃ hc2
  have h4 := extend h3 hs frees
    (by omega) (by omega) g
  have hsum4 := deficient_prefix (show 0 < A * p^d * q^e * r^f * s^g from
      mU (by omega) (pow_pos hs.pos g)) (show 1 < u^h by omega) h4.total
      (by simpa only [A,mulA] using hdef)
  have B₄ : 76000000000 ≤ A * p^d * q^e * r^f * s^g :=
    prefix_mass hw' hk hp hq hr hs hw0 hkw hkp hq0 hr0 hs0 hi hj hb hd he hf hg hsum4
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    leLt (mL _ L₁) (by simpa only [A,mulA] using hlt)
  have Mu := bound 14000000000 B₄ hc1
  have h5 := extend h4 hu freeu
    (by omega) (by omega) h

  obtain ⟨t,ht,hex⟩ := small_gap h5.member h5.lower h5.factor
    (by simpa only [A,mulA] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := holes_pos hmem ht
  have wsu := clean_mul (clean_power hs (by omega) g) (clean_power hu (by omega) h)
  have wrsu := clean_mul (clean_power hr (by omega) f) wsu
  have wqrsu := clean_mul (clean_power hq (by omega) e) wrsu
  have wpqrsu := clean_mul (clean_power hp (by omega) d) wqrsu
  refine no_row hp hq hr hp0 hq1 hr0 hd he hf hdMax heMax hfMax hrow ht
    hc5 hc4 hc3
    (λ v hv hvp ↦ capAdd (capMul p d hvp (capMul q e (by omega) (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega)))))) ht0 ?_)
    (λ v hv hvq ↦ capAdd (capMul q e hvq (capMul r f (by omega) (capMul s g (by omega) (capLast u h hv (by omega))))) ht0 ?_)
    (λ v hv hvr ↦ capAdd (capMul r f hvr (capMul s g (by omega) (capLast u h hv (by omega)))) ht0 ?_)
    (capAdd (capMul s g hs0 (capLast u h (by omega) (by omega))) ht0 ?_)
    (cut_false h0 ht0 hmin ?_ wpqrsu ?_ ?_ (by simp [extra]))
    (cut_false h1 ht0 ((pL hq1 4).trans L₄) ?_ wqrsu ?_ ?_ (by simp [extra]))
    (cut_false h2 ht0 ((pL hr0 3).trans L₃) ?_ wrsu ?_ ?_ (by simp [extra]))
    (cut_false h3 ht0 ((pL hs0 2).trans L₂) ?_ wsu ?_ ?_
      (extra_two_false (lo := r+2) hs hu (by omega) hs0 (by omega : s ≤ u) hg hgMax hh))
  all_goals simp only [A,mulA] at heq ⊢ <;> assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

lemma mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

lemma primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

lemma primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

lemma primeCoordinates_prime_pos {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : pN x.1 ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

lemma primeCoordinates_odd (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (dP (mem_primeCoordinates.mp hx).1)

lemma primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

lemma primeCoordinates_prod (hn : n ≠ 0) :
    ((primeCoordinates n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma next_pair {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : (x::y::l).Pairwise (λ u v ↦ u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (λ u v ↦ u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := oI.mp hx
  have := oI.mp hy
  exact ⟨by omega,h2⟩

lemma first_of_pairwise {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : (x::l).Pairwise (λ u v ↦ u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases List.mem_cons.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

lemma data_of_mem (ho : Odd n) (h7 : ¬ 7 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    pN x.1 ∧ Odd x.1 ∧ x.1 ≠ 7 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := dP (mem_primeCoordinates.mp hx).1
  exact λ heq ↦ h7 (heq ▸ h)

end WeirdNineWithFive5

open WeirdNineWithFive5

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h5m : (5,n.factorization 5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [fC, nnL, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h5y : 5 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h5m' := (List.mem_cons.mp h5m).resolve_left (by simp)
  have hm5 := first_of_pairwise hpw1.2 h5m' h5y
  have hy5 : y = 5 := (Prod.mk.inj hm5).1
  subst y
  have hpw2 := next_pair hpw1.2 oy ol
  have hl0 : 5+2 ≤ l := hpw2.1
  have hpw3 := next_pair hpw2.2 ol ok
  have hk0 : l+2 ≤ k := hpw3.1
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
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ z.Prime) l h hl0 nl hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^5 = 243 by decide]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
    hd he hf hg hh hlt hw hdef
