import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1

/-!
Fang, Theorem 1.1. Eight distinct primes with 3 and at least one of 11 and 13, no 5 or 7, exponent of 3 from 2 through 21.

Order the eight prime powers and bound the first four primes and all exponents.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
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

namespace WeirdWithoutFiveSeven8
variable {P u w A x S i R m v y L j n N k T b U p V a q B r s d e f g t : ℕ}

open List renaming nodup_cons → nC
open Nat renaming Prime → pN, properDivisors → pD, mod_eq_zero_of_dvd → mD, odd_iff → oI, not_le → nL, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
alias dT := decide_eq_true_eq
-- sigmaPE = ψ, totalD = σ, firstSum = fS, primeCoordinates = PC, ValidIvs = IV, choices = K, seedSum = sS.
open Bool renaming and_eq_true → aT, or_eq_true → orT
open List renaming mem_cons → iC
open Nat renaming le_of_lt_succ → ltS, dvd_of_mem_primeFactors → dP
open Finset renaming sum_insert → sI, sdiff_subset → dS

open List renaming all_eq_true → lT
open Bool renaming false_or → fOr, or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, le_mul_of_pos_right → lM, mul_div_cancel_left → dC, dvd_of_mod_eq_zero → dM

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false

abbrev σ (n : ℕ) := ∑ d ∈ n.divisors, d

def ψ (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => ψ p e + p ^ (e + 1)

lemma sigmaPE_pos (p e : ℕ) : 0 < ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih => simp only [ψ]; exact Nat.add_pos_left ih _

lemma ψlb (p e : ℕ) : p ^ e ≤ ψ p e := by
  cases e with
  | zero => simp [ψ]
  | succ e => simp only [ψ]; exact Nat.le_add_left _ _

lemma sigmaPE_eq_sum (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [ψ]
  | succ e ih => rw [ψ, Finset.sum_range_succ, ih]

lemma sdP (hp : pN p) (e : ℕ) :
    σ (p ^ e) = ψ p e := by
  rw [σ, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma ψn (p e : ℕ) :
    ψ p (e + 1) = 1 + p * ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih =>
    change ψ p (e + 1) + p ^ (e + 2) = 1 + p * (ψ p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

lemma sdM {a b : ℕ} (h : Nat.Coprime a b) :
    σ (a * b) = σ a * σ b := by
  simpa [σ, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sdS (hn : 0 < n) :
    σ n = (∑ d ∈ (pD n), d) + n := by
  rw [σ, ← Nat.insert_self_properDivisors hn.ne', sI Nat.self_notMem_properDivisors]
  omega

lemma ppC (hn : 0 < n)
    (hAb : 2 * n < σ n)
    {T : Finset ℕ} (hT : T ⊆ (pD n))
    (hsum : ∑ d ∈ T, d = σ n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sdS hn
  refine ⟨hn, (pD n) \ T, dS, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

def IV (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : IV S acc) :
    IV S (pushIv iv acc) := by
  cases acc with
  | nil => simpa [pushIv, IV] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [IV, fC] at hacc
    rw [pushIv]
    split <;> simp only [IV, fC]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

def imr : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => imr fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => imr fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then imr fuel xs (y :: ys) (pushIv x acc)
    else imr fuel (x :: xs) ys (pushIv y acc)

lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      IV S xs → IV S ys → IV S acc →
      IV S (imr fuel xs ys acc) := by
  intro fuel
  induction fuel with
  | zero =>
    simp only [imr, IV, List.forall_mem_append]
    exact λ _ _ _ h k r ↦ ⟨⟨h,k⟩,r⟩
  | succ n ih =>
    intro xs ys a hx hy ha
    cases xs <;> cases ys <;> simp only [imr]
    · exact ha
    all_goals try split
    all_goals
      apply ih <;> first | assumption | refine validIvs_pushIv ?_ ha | skip
    all_goals
      simp only [IV, fC] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (imr (xs.length + ys.length + 1) xs ys []).reverse

lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : IV S xs) (hys : IV S ys) :
    IV S (mergeIvs xs ys) :=
  λ j hj ↦ validIvs_mergeIvsRev _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : IV A ivs) :
    IV B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : IV S ivs) :
    IV (insert x S) (stepIvs ivs x) := by
  refine validIvs_mergeIvs (validIvs_sub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sI (λ u ↦ hx (hT u)), hs]; omega

def ssI : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (ssI xs) x

lemma vss : ∀ (l : List ℕ), l.Nodup → IV l.toFinset (ssI l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [ssI, List.toFinset_cons]
    exact validIvs_stepIvs (by simpa using (nC.mp h).1)
      (vss xs (nC.mp h).2)

def ctB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma vct {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : IV S ivs)
    (hc : ctB ivs' ivs = true) : IV S ivs' := by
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

lemma sMP (hq : pN q) (hqA : ¬ q ∣ A) (j : ℕ) :
    σ (A * q ^ j) = σ A * ψ q j := by
  rw [sdM
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sdP hq]

/- ### Subset sums grow along a coprime prime power (threshold 210) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 210 ≤ t → t + 210 + A ≤ σ A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

-- Each row is indexed by a divisor of the prefix. Its short
-- divisor list witnesses the small sums outside the excluded list.
def K : List ℕ := [1287,1683,1881,1989,2223,21879,24453,29601,37323,39897,47619,31977,38709,48807,43263,54549,37791,45747,51129]

def holes (w : ℕ) : List ℕ :=
  if w = 1287 then [2,5,6,7,8,18,19,29,30,31,32,35,38,41,68,71,74,77,78,79,80,90,91,101,104,107] else
  if w = 1683 then [2,5,6,7,8,16,19,22,25,35,39,49,58,67,76,86,90,106,118,134,138,148,175] else
  if w = 1881 then [2,5,6,7,8,16,17,18,25,26,27,35,38,41,49,50,51,59,74,82,83,84,92,95,98,106,107,115,116,117,125,126,134,137,140,148,149,150,158,173,197,206] else
  if w = 1989 then [2,5,6,7,8,11,15,19,24,28,32,35,36,37,38,41,44,45,46,47,50,58,75,83,86,87,88,89,92,95,96,97,98,101,105,109,114,122,125,128,136,141,145,149,152,155,158,161,164,200,203] else
  if w = 2223 then [2,5,6,7,8,11,15,18,21,24,27,30,34,37,38,46,47,50,54,63,78,87,91,94,95,103,104,107,111,114,123,135,144,147,151,154,155,163,164,167,195,208] else
  if w = 21879 then [2,5,6,7,8,19,35] else
  if w = 24453 then [2,5,6,7,8,18,38] else
  if w = 29601 then [2,5,6,7,8,18,19,29,30,31,41] else
  if w = 37323 then [2,5,6,7,8,18,19,31,35] else
  if w = 39897 then [2,5,6,7,8,18,19,29,30,38] else
  if w = 47619 then [2,5,6,7,8,18,19,29,30,31,32,35,68,78] else
  if w = 31977 then [2,5,6,7,8,16,25,35] else
  if w = 38709 then [2,5,6,7,8,16,19,22,25,39,58] else
  if w = 48807 then [2,5,6,7,8,16,19,22,25,35] else
  if w = 43263 then [2,5,6,7,8,16,17,18,25,41,49,50,74] else
  if w = 54549 then [2,5,6,7,8,16,17,18,25,26,27,35] else
  if w = 37791 then [2,5,6,7,8,11,15,24,38,47] else
  if w = 45747 then [2,5,6,7,8,11,15,19,28,38,47,58] else
  [2,5,6,7,8,11,15,18,21,30,34,38,47,50]

def short (w : ℕ) : List ℕ :=
  if w = 1287 then [1,3,9,11,13,33,39,99,117,143] else
  if w = 1683 then [1,3,9,11,17,33,51,99,153,187] else
  if w = 1881 then [1,3,9,11,19,33,57,99,171,209] else
  if w = 1989 then [1,3,9,13,17,39,51,117,153] else
  if w = 2223 then [1,3,9,13,19,39,57,117,171] else
  if w = 21879 then [1,3,9,11,13,17,33,39,51,99,117,143,153,187] else
  if w = 24453 then [1,3,9,11,13,19,33,39,57,99,117,143,171,209] else
  if w = 29601 then [1,3,9,11,13,23,33,39,69,99,117,143,207] else
  if w = 37323 then [1,3,9,11,13,29,33,39,87,99,117,143] else
  if w = 39897 then [1,3,9,11,13,31,33,39,93,99,117,143] else
  if w = 47619 then [1,3,9,11,13,33,37,39,99,111,117,143] else
  if w = 31977 then [1,3,9,11,17,19,33,51,57,99,153,171,187,209] else
  if w = 38709 then [1,3,9,11,17,23,33,51,69,99,153,187,207] else
  if w = 48807 then [1,3,9,11,17,29,33,51,87,99,153,187] else
  if w = 43263 then [1,3,9,11,19,23,33,57,69,99,171,207,209] else
  if w = 54549 then [1,3,9,11,19,29,33,57,87,99,171,209] else
  if w = 37791 then [1,3,9,13,17,19,39,51,57,117,153,171] else
  if w = 45747 then [1,3,9,13,17,23,39,51,69,117,153,207] else
  [1,3,9,13,19,23,39,57,69,117,171,207]

def anchor (w : ℕ) : ℕ := w

def bad (w b : ℕ) : Bool := (holes w).contains b

def shf (w b : ℕ) : ℕ :=
  if !bad w (b-1) then 1 else if !bad w (b-2) then 2 else if !bad w (b-3) then 3 else 4

def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (anchor w % d = 0 ∧ d < 1287)) &&
    (List.range 210).all (λ b ↦ if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 4)
    else ctB [(b,b)] (ssI (short w)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma small_table : K.all smallOK = true := by
  apply lT.mpr
  intro w hw
  simp only [K,iC,nnL,orF] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma small_row (hw : w ∈ K) :
    ((short w).Nodup ∧ ∀ d ∈ short w, anchor w % d = 0 ∧ d < 1287) ∧
    ∀ b < 210, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 4)
    else ctB [(b,b)] (ssI (short w))) = true := by
  have hx := lT.mp small_table w hw
  simpa only [smallOK,aT,dT,List.all_eq_true,
    List.mem_range] using hx

lemma shift_ok (hw : w ∈ K) (b : ℕ) (hb : b < 210) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 4 := by
  simpa only [hh, if_true, dT] using (small_row hw).2 b hb

lemma small_rep {w B b : ℕ} (hw : w ∈ K) (hP0 : anchor w ∣ B) (hB : 1287 ≤ B)
    (hb : b < 210) (hbad : bad w b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ (pD B) := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dM h0) hP0, by omega⟩
  have h0 : ctB [(b,b)] (ssI (short w)) = true := by
    simpa [hbad] using ht b hb
  exact vct (validIvs_sub hsub (vss _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma half_core (hw : w ∈ K) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 419 + A ≤ σ A)
    (h2 : σ A + 420 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 210 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 210) q
  have hml := Nat.mod_lt (t - 210) hq.pos
  obtain ⟨b,hl,hu,hbb⟩ : ∃ b, q*b + 210 ≤ t ∧ t < q*b + 5*q + 210 ∧
      (b < 210 → bad w b = false) := by
    generalize (t-210)/q = d at hdm
    by_cases h : d < 210 ∧ bad w d = true
    · obtain ⟨e,i,j⟩ := shift_ok hw _ h.1 h.2
      have := mL q i
      have := mL q j
      refine ⟨d-shf w d,?_,?_,λ _ ↦ e⟩ <;> rw [Nat.mul_sub] <;> omega
    · exact ⟨d,by omega,by omega,λ u ↦ Bool.eq_false_iff.2 λ e ↦ h ⟨u,e⟩⟩
  obtain ⟨U, hU, hUs⟩ := hPA (t-q*b) (by omega) (by omega)
  have hV : ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 210 with hb | hb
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

lemma step (hw : w ∈ K) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 419 + A ≤ σ A)
    (h2 : σ A + 420 * q + q * A ≤ q * σ A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := ψlb q j
    have hBpos : 0 < A * q ^ j := mU (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := lM A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sMP hq hqA j
    have hσN : σ (A * q ^ (j + 1)) =
        σ A + q * σ (A * q ^ j) := by
      rw [sMP hq hqA (j + 1), ψn, hσB]; ring
    have hsA := sdS (show 0 < A by omega)
    have hAσ : A ≤ σ A := by omega
    have hmono : σ A + A * q ^ j ≤ (σ (A * q ^ j)) + A := by
      rw [hσB]
      have k1 : σ A * q ^ j ≤ σ A * ψ q j :=
        mL _ hXY
      have k2 : (σ A - A) * 1 ≤ (σ A - A) * q ^ j :=
        mL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ σ A * q ^ j := mR _ hAσ
      omega
    have hsN := sdS (show 0 < A * q ^ (j + 1) by rw [hN]; exact mU hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        σ A + q * σ (A * q ^ j)
    · exact half_core hw hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono
        (σ A + q * (σ (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1620/1000 -/

lemma grow' (hw : w ∈ K) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 5 * q + 419 + A ≤ σ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
  have h2 : σ A + 420 * q + q * A ≤ q * σ A := by
    have k1 : q * (1620 * A) ≤ q * (1000 * σ A) := mL q hr
    have k2 : 13 * σ A ≤ q * σ A := mR _ hlo
    have k3 : q * 1287 ≤ q * A := mL q hA
    have e1 : q * (1620 * A) = 1620 * (q * A) := by ring
    have e2 : q * (1000 * σ A) = 1000 * (q * σ A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sMP hq hqA e]
  calc 1620 * (A * q ^ e) = (1620 * A) * q ^ e := by ring
    _ ≤ (1000 * σ A) * q ^ e := mR _ hr
    _ ≤ (1000 * σ A) * ψ q e := mL _ (ψlb q e)
    _ = 1000 * (σ A * ψ q e) := by ring

lemma grow (hw : w ∈ K) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 9 * q + 720 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) :=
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
lemma ssi {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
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
def bi : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, high =>
    if x ≤ 900 then ctB [(210,high)] (ssI (x::xs))
    else decide (210+x ≤ high-x+1) && bi xs (high-x)

lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : bi xs high = true) :
    ∀ t, 210 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [bi] at hc
  | cons x xs ih =>
    rw [bi] at hc
    split at hc
    · exact vct (vss _ hd) hc _ (List.mem_singleton_self _)
    · rw [aT] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := nC.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact ssi (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (ofT htouch) t ht (by omega)

def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 420) ||
    bi ((divsS fs).filter (λ d ↦ decide (d < P))) (S - P - 210)) &&
  decide (1620 * P ≤ 1000 * S)

lemma pp_of_baseOK {fs : List (ℕ × ℕ)} (hS : σ P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1620 * P ≤ 1000 * σ P := by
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

lemma ndM {q a b : ℕ} (hq : pN q) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndP {q p e : ℕ} (hq : pN q) (hp : pN p) (hne : q ≠ p := by omega) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure Covered (w A S : ℕ) : Prop where
  lower : 1287 ≤ A
  member : w ∈ K
  factor : anchor w ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1620 * A ≤ 1000 * σ A

lemma extend (h : Covered w A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 9*p+720 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * ψ p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lM _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma small_gap (hc : w ∈ K) (hn : 1287 ≤ n) (hd : anchor w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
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
  exact ppC (by omega) (by omega) hU hsum

def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13

def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok (hq : pN q) (hl : 17 ≤ q) : wheel.Coprime q := by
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

def sc (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && sc f n

lemma scOk {f : ℕ → Bool} {n : ℕ} (h : sc f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sc, aT] at h
    rcases Nat.eq_or_lt_of_le (ltS hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- If U is the final prime power and V is its divisor sum then
-- V-1 is the prime times V-U. This gives an exact divisibility test.
def rejectPower (r R T e : ℕ) : Bool :=
  let U := R/r^e
  let V := T/ψ r e
  R % r^e != 0 || T % ψ r e != 0 || decide (V ≤ U) || (V-1) % (V-U) != 0

-- If R = r*s and T = (r+1)*(s+1) then the discriminant is (s-r)^2.
def badSquare (R T : ℕ) : Bool :=
  let D := (T-R-1)^2 - 4*R
  decide (D.sqrt ^ 2 + 4*R ≠ (T-R-1)^2)

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && ((decide (16000 ≤ cap ∧ R < (R/(T-R))^3) && badSquare R T) ||
    (decide (cap < 16000) &&
    ((decide (128 ≤ lo) && gN wide R != 1) ||
      sc (λ j ↦
        let r := l+2*j
        R % r != 0 || sc (λ d ↦ rejectPower r R T (d+1)) 8) ((cap+2-l)/2))))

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
  decide (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) || t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 640) && (2*A*w % S == g % S) &&
    sc (λ j ↦ reject lo A S t g (S*(j+1)-m)) n)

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

lemma clean_power (hp : pN p) (h : 17 ≤ p) (i : ℕ) :
    Clean (p^i) (ψ p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ ψ p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ ψ p i % 4 = 0) := by
      induction i with
      | zero => simp [ψ]
      | succ i ih =>
        rw [pow_succ, ψn]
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
  have hpar : ¬ (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) := by
    rintro ⟨hm4,hn4⟩
    have hr2 : ¬ 2 ∣ R := by
      intro h2
      have hdiv := Nat.dvd_gcd (by decide : 2 ∣ wheel) h2
      rw [show gN wheel R = 1 from hw.1] at hdiv
      omega
    have hm : 4 ∣ S*T := (dM hm4).mul_right T
    obtain ⟨k,hk⟩ := (show Odd R from oI.mpr (by omega))
    rw [h, hk, show 2*A*(2*k+1)+t = 4*(A*k)+(2*A+t) by ring] at hm
    omega
  simp only [residueTest, dF hpar, mD hg, bF, fOr,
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
  have hj := scOk hscan (i := k) (show k < (g*(10^21/A)+S)/S by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hs, Nat.mul_comm _ S]
    omega)
  simp [← hk, m, w] at hj
  cases hre.symm.trans hj

def sd (w x i y j : ℕ) := 3^w * x^i * y^j
def sS (w x i y j : ℕ) := ψ 3 w * ψ x i * ψ y j
def first (w x i y j k b : ℕ) := sd w x i y j * k^b
def fS (w x i y j k b : ℕ) := sS w x i y j * ψ k b
def trial (w x i y j : ℕ) :=
  baseOK (sd w x i y j) (sS w x i y j) [(3,w),(x,i),(y,j)]
def trial4 (w x i y j k b : ℕ) :=
  baseOK (first w x i y j k b) (fS w x i y j k b) [(3,w),(x,i),(y,j),(k,b)]

def pairs : List (ℕ × ℕ) := [(11,13),(11,17),(11,19),(13,17),(13,19)]

def fourths (x y : ℕ) : List ℕ :=
  if x = 11 ∧ y = 13 then [17,19,23,29,31,37] else
  if x = 11 ∧ y = 17 then [19,23,29] else
  if x = 11 ∧ y = 19 then [23,29] else
  if x = 13 ∧ y = 17 then [19,23] else
  [23]

def following (k : ℕ) : ℕ :=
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

def tailSize (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  p*q*r*s

def tailDen (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  (p-1)*(q-1)*(r-1)*(s-1)

def prune (A S k : ℕ) : Bool :=
  decide (10^21 ≤ A * tailSize k ∨ 2*A ≤ S ∨ S * tailSize k ≤ 2*A*tailDen k)

lemma sdF (hx : pN x) (hy : pN y)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (hp : pN p) (hl : y < p) (w i j : ℕ) :
    ¬ p ∣ sd w x i y j :=
  ndM hp (ndM hp (ndP hp (by decide : Nat.Prime 3) (by omega))
    (ndP hp hx)) (ndP hp hy)

lemma seed_sum (hx : pN x) (hy : pN y)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (w i j : ℕ) :
    σ (sd w x i y j) = sS w x i y j := by
  have h3 : Nat.Prime 3 := by decide
  have hn : ¬ y ∣ 3^w * x^i := ndM hy (ndP hy h3) (ndP hy hx)
  rw [sd,sS,sMP hy hn j,sMP hx (ndP hx h3) i,
    sdP h3]

lemma first_sum (hx : pN x) (hy : pN y) (hk : pN k)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (hyk : y+2 ≤ k) (w i j b : ℕ) :
    σ (first w x i y j k b) = fS w x i y j k b := by
  rw [first,fS,sMP hk (sdF hx hy hx0 hxy hk (by omega) w i j) b,
    seed_sum hx hy hx0 hxy]

lemma seed_min (hx0 : 11 ≤ x) (hxy : x+2 ≤ y)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) : 1287 ≤ sd w x i y j :=
  mB (mB (pR (by decide : 0 < 3) hw)
    (hx0.trans (lP (by omega : i ≠ 0) x)))
    ((by omega : 13 ≤ y).trans (lP (by omega : j ≠ 0) y))

-- Add a family of divisors, one at a time. The available interval
-- can only get longer, so the first length bound suffices throughout.
lemma add_short {D : Finset ℕ} (hcov : ∀ t, 210 ≤ t →
    t+210 ≤ ∑ v ∈ D, v → ∃ U ⊆ D, ∑ d ∈ U, d = t)
    (E : Finset ℕ) (he : ∀ v ∈ E, 419+v ≤ ∑ d ∈ D, d) :
    ∀ t, 210 ≤ t → t+210 ≤ ∑ d ∈ D ∪ E, d → ∃ U ⊆ D ∪ E, ∑ d ∈ U, d = t := by
  induction E using Finset.induction_on with
  | empty => simpa only [Finset.union_empty] using hcov
  | @insert v E hne ih =>
    have hc := ih (λ x h ↦ he x (Finset.mem_insert_of_mem h))
    by_cases h : v ∈ D
    · rw [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left _ h)]
      exact hc
    have hv : v ∉ D ∪ E := by simp [h,hne]
    have hh := he v (Finset.mem_insert_self _ _)
    have hs : (∑ d ∈ D, d) ≤ ∑ d ∈ D ∪ E, d :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    rw [Finset.union_insert]
    intro t ht htop
    rw [sI hv] at htop
    exact ssi (a := 210) (b := (∑ d ∈ D ∪ E, d)-210) hv
      (λ x hx hy ↦ hc x hx (by omega)) (by omega) t ht (by omega)

lemma triple_pp (ha : 10000 ≤ A) (h2 : ¬ 2 ∣ 3*A) (h5 : ¬ 5 ∣ 3*A)
    (h : PP A) (hs : 5*A+419 ≤ 3 * σ A)
    (hs' : 3 * σ A ≤ σ (3*A)) : PP (3*A) := by
  let E := (3*A).properDivisors.erase A
  have hA : A ∈ (3*A).properDivisors :=
    mP.mpr ⟨dvd_mul_left _ _,by omega⟩
  have hu : (pD A) ⊆ E := by
    intro v hv
    obtain ⟨hd,hl⟩ := mP.mp hv
    exact Finset.mem_erase.mpr ⟨by omega,mP.mpr
      ⟨hd.mul_left _,by omega⟩⟩
  have ha0 := sdS (show 0 < A by omega)
  have ha1 := sdS (show 0 < 3*A by omega)
  have hc : ∀ t, 210 ≤ t → t+210 ≤ ∑ d ∈ E, d → ∃ U ⊆ E, ∑ d ∈ U, d = t := by
    rw [← Finset.union_eq_right.mpr hu]
    apply add_short (λ t ht hu ↦ h t ht (by omega))
    intro v hv
    obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hv
    obtain ⟨⟨m,hm⟩,hl⟩ := mP.mp hd
    have hm6 : 6 ≤ m := by
      by_contra! he
      have hx : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · omega
      · omega
      · exact h2 ⟨v,by omega⟩
      · omega
      · exact h2 ⟨2*v,by omega⟩
      · exact h5 ⟨v,by omega⟩
    have hmul := mL v hm6
    omega
  have hn : A ∉ E := Finset.notMem_erase _ _
  have heq : insert A E = (3*A).properDivisors := Finset.insert_erase hA
  have hsum : (∑ d ∈ (3*A).properDivisors, d) = A + ∑ d ∈ E, d := by
    rw [← heq,sI hn]
  intro t ht ht'
  rw [← heq]
  exact ssi (a := 210) (b := (∑ d ∈ E, d)-210) hn
    (λ x hx hy ↦ hc x hx (by omega)) (by omega) t ht (by omega)

-- The seed at exponent five suffices for every higher exponent.
lemma advance (hx : pN x) (hy : pN y)
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hw : 5 ≤ w) (h : trial 5 x i y j = true)
    (hs : 5*sd 5 x i y j+419 ≤ 3*sS 5 x i y j) :
    PP (sd w x i y j) ∧
    5*sd w x i y j+419 ≤ 3*σ (sd w x i y j) := by
  induction w, hw using Nat.le_induction with
  | base =>
    have hz := seed_sum hx hy hx0 hy0 5 i j
    exact ⟨(pp_of_baseOK hz h).1,by rwa [hz]⟩
  | succ w hw ih =>
    have hA : 10000 ≤ sd w x i y j := by
      have hz := mB (mB (pR (by decide : 0 < 3) hw)
        (hx0.trans (lP (by omega : i ≠ 0) x)))
        ((by omega : 13 ≤ y).trans (lP (by omega : j ≠ 0) y))
      exact (by decide : 10000 ≤ 3^5*11*13).trans hz
    have he : sd (w+1) x i y j = 3*sd w x i y j := by
      unfold sd
      rw [pow_succ]
      ring
    have hf : ∀ p, pN p → p ≠ 3 → p < 11 → ¬ p ∣ 3*sd w x i y j := by
      intro p hp hne hlt
      rw [← he]
      exact ndM hp (ndM hp (ndP hp (by decide : Nat.Prime 3) hne)
        (ndP hp hx)) (ndP hp hy)
    have hsum : 3*(σ (sd w x i y j)) ≤
        σ (3*sd w x i y j) := by
      rw [← he,seed_sum hx hy hx0 hy0,seed_sum hx hy hx0 hy0]
      unfold sS
      rw [ψn]
      have hb := mR (ψ y j) (mR (ψ x i)
        (show 3*ψ 3 w ≤ 1+3*ψ 3 w by omega))
      simpa only [mulA] using hb
    rw [he]
    refine ⟨triple_pp hA (hf 2 (by decide) (by decide) (by decide))
      (hf 5 (by decide) (by decide) (by decide)) ih.1 ih.2 hsum,?_⟩
    omega

lemma first_covered
    (hx : pN x) (hy : pN y) (hk : pN k)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (hyk : y+2 ≤ k) (hu : k < 61) (hb : 1 ≤ b)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hm : 9*x*y ∈ K) (hm' : 9*x*y*k ∈ K)
    (ht : (trial w x i y j = true ∨ (5 ≤ w ∧ trial 5 x i y j = true ∧
      5*sd 5 x i y j+419 ≤ 3*sS 5 x i y j)) ∨ trial4 w x i y j k b = true) :
    Covered (9*x*y*k) (first w x i y j k b) (fS w x i y j k b) := by
  have ha := seed_min hx0 hxy hw hi hj
  have hd : 9*x*y ∣ sd w x i y j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 hw)
      (dvd_pow_self x (by omega : i ≠ 0))) (dvd_pow_self y (by omega : j ≠ 0))
  have hf : 9*x*y*k ∣ first w x i y j k b := Nat.mul_dvd_mul hd (dvd_pow_self k (by omega : b ≠ 0))
  have hc := first_sum hx hy hk hx0 hxy hyk w i j b
  have hp : PP (first w x i y j k b) ∧
      1620 * first w x i y j k b ≤ 1000 * σ (first w x i y j k b) := by
    rcases ht with ht|ht
    · have hh : PP (sd w x i y j) ∧
          1620*sd w x i y j ≤ 1000*σ (sd w x i y j) := by
        rcases ht with ht|⟨hw5,ht,hs⟩
        · exact pp_of_baseOK (seed_sum hx hy hx0 hxy w i j) ht
        have hv := advance hx hy hx0 hxy hi hj hw5 ht hs
        exact ⟨hv.1,by omega⟩
      exact grow hm ha hd hh.1 hh.2 hk (sdF hx hy hx0 hxy hk (by omega) w i j)
        (by omega) (by omega) b
    exact pp_of_baseOK hc ht
  exact ⟨ha.trans (lM _ (pow_pos hk.pos _)),hm',hf,hc,hp.1,hp.2⟩

def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest (if m = 2 then p else 0) A S t

def bl (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || bl A S m n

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
  outside A S m cap && sc (λ j ↦
    let p := l+2*j
    gN wheel p != 1 || (decide (128 ≤ p) && gN wide p != 1) ||
      outside A S m p ||
      sc (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 10)) ((cap+1-l)/2)

-- With one prime left the geometric series confines it to a short interval.
def finalTest (t r A S : ℕ) : Bool :=
  let D := 2*A-S
  let l := max (r+2) ((S-t)/D)
  decide (2*A ≤ S) || sc (λ i ↦
    let s := l+i
    sc (λ j ↦ decide (10^21 ≤ A*s^(j+1) ∨ S*ψ s (j+1) ≠ 2*A*s^(j+1)+t)) 8)
    (2*A/D+1-l)

def afterQ (t q A S : ℕ) : Bool :=
  let l := max 29 (q+2)
  bl A S 2 l || cut A S t 2 l || expand A S 2 l (finalTest t)

-- A residue class of the next pair of primes splits the larger
-- computations into small independent decisions.
def groups (x y w i : ℕ) : ℕ :=
  (if x = 11 ∧ y = 13 then
    if w = 3 ∧ i = 1 then 12 else
    if w = 3 ∧ i = 2 then 8 else
    if w = 6 ∧ i = 1 then 8 else
    if w = 6 ∧ i = 2 then 6 else
    if w = 7 ∧ i = 1 then 6 else
    if w = 3 ∧ i = 3 then 4 else
    if w = 3 ∧ i = 4 then 3 else
    if w = 7 ∧ i = 2 then 3 else
    if w = 6 ∧ i = 3 then 2 else
    if w = 10 ∧ i = 1 then 1 else
    0
   else 0) + 1

def afterP (c u k t p A S : ℕ) : Bool :=
  let l := max 23 (p+2)
  (p/2+3*k) % c != u || cut A S t 3 l || expand A S 3 l (afterQ t)

def row (x y c u k A S : ℕ) : Bool :=
  let l := max 19 (k+2)
  (holes (9*x*y*k)).all (λ t ↦ cut A S t 4 l || expand A S 4 l (afterP c u k t))

def easy (x y w i j : ℕ) : Bool :=
  let A := sd w x i y j
  decide (10^21 ≤ A * (17*19*23*29*31) ∨ 2*A ≤ sS w x i y j)

def initial (x y w i j : ℕ) : Bool :=
  easy x y w i j || trial w x i y j || (fourths x y).all (λ k ↦
    sc (λ z ↦
      let b := z+1
      prune (first w x i y j k b) (fS w x i y j k b) k ||
        trial4 w x i y j k b) 9)

def startRow (x y w i j u : ℕ) : Bool :=
  easy x y w i j || (fourths x y).all (λ k ↦
    sc (λ z ↦
      let b := z+1
      let A := first w x i y j k b
      let S := fS w x i y j k b
      prune A S k || row x y (groups x y w i) u k A S) 9)

def seedsFor (x y w i : ℕ) : Bool :=
  sc (λ j ↦ initial x y w i (j+1)) 10

def partialRow (x y w i u : ℕ) : Bool :=
  sc (λ j ↦ startRow x y w i (j+1) u) 10

def rF (x y w i : ℕ) : Bool :=
  sc (partialRow x y w i) (groups x y w i)

def seedsBy (x y w : ℕ) : Bool := sc (λ i ↦ seedsFor x y w (i+1)) 11
def rowsBy (x y w : ℕ) : Bool := sc (λ i ↦ rF x y w (i+1)) 11

def highSeed (x y i j : ℕ) : Bool :=
  decide (10^21 ≤ sd 5 x i y j * (17*19*23*29*31)) ||
    (trial 5 x i y j && decide (5*sd 5 x i y j+419 ≤ 3*sS 5 x i y j))

def highFor (x y i : ℕ) := sc (λ j ↦ highSeed x y i (j+1)) 10
def highBlock (x y : ℕ) := sc (λ i ↦ highFor x y (i+1)) 11

def sB (x y : ℕ) : Bool :=
  sc (λ w ↦ seedsBy x y (w+2)) 3 && highBlock x y

def sbK (x y : ℕ) : Bool := sc (λ w ↦ rowsBy x y (w+2)) 20

-- Every instance below is a closed reduction in the Lean kernel.
-- Split each block into small independent checks.

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma seedsFor_11_13_2_1 : seedsFor 11 13 2 1 = true := by
  unfold seedsFor
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma seedsBy_11_13_2 : seedsBy 11 13 2 = true := by
  unfold seedsBy
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, seedsFor_11_13_2_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma seedBlock_11_13 : sB 11 13 = true := by
  simp only [sB, sc, aT]
  refine ⟨⟨?_, ?_, seedsBy_11_13_2, True.intro⟩, ?_⟩
  all_goals
    simp only [seedsBy, highBlock, sc, aT]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_3_1 : rF 11 13 3 1 = true := by
  unfold rF
  change sc (partialRow 11 13 3 1) 13 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_3_2 : rF 11 13 3 2 = true := by
  unfold rF
  change sc (partialRow 11 13 3 2) 9 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_3_3 : rF 11 13 3 3 = true := by
  unfold rF
  change sc (partialRow 11 13 3 3) 5 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_3_4 : rF 11 13 3 4 = true := by
  unfold rF
  change sc (partialRow 11 13 3 4) 4 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsBy_11_13_3 : rowsBy 11 13 3 = true := by
  unfold rowsBy
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rowsFor_11_13_3_4, rowsFor_11_13_3_3, rowsFor_11_13_3_2, rowsFor_11_13_3_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_6_1 : rF 11 13 6 1 = true := by
  unfold rF
  change sc (partialRow 11 13 6 1) 9 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_6_2 : rF 11 13 6 2 = true := by
  unfold rF
  change sc (partialRow 11 13 6 2) 7 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_6_3 : rF 11 13 6 3 = true := by
  unfold rF
  change sc (partialRow 11 13 6 3) 3 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsBy_11_13_6 : rowsBy 11 13 6 = true := by
  unfold rowsBy
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rowsFor_11_13_6_3, rowsFor_11_13_6_2, rowsFor_11_13_6_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_7_1 : rF 11 13 7 1 = true := by
  unfold rF
  change sc (partialRow 11 13 7 1) 7 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_7_2 : rF 11 13 7 2 = true := by
  unfold rF
  change sc (partialRow 11 13 7 2) 4 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsBy_11_13_7 : rowsBy 11 13 7 = true := by
  unfold rowsBy
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rowsFor_11_13_7_2, rowsFor_11_13_7_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor_11_13_10_1 : rF 11 13 10 1 = true := by
  unfold rF
  change sc (partialRow 11 13 10 1) 2 = true
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma rowsBy_11_13_10 : rowsBy 11 13 10 = true := by
  unfold rowsBy
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rowsFor_11_13_10_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_11_13 : sbK 11 13 = true := by
  simp only [sbK, sc, aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rowsBy_11_13_10, ?_, ?_, rowsBy_11_13_7, rowsBy_11_13_6, ?_, ?_, rowsBy_11_13_3, ?_, True.intro⟩
  all_goals
    simp only [rowsBy, sc, aT]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 192000000 in
lemma seedBlock_ok (hm : (x,y) ∈ pairs) : sB x y = true := by
  simp only [pairs,iC,nnL,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact seedBlock_11_13
  all_goals
    simp only [sB, sc, aT]
    simp only [seedsBy, highBlock, sc, aT]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 192000000 in
lemma searchBlock_ok (hm : (x,y) ∈ pairs) : sbK x y = true := by
  simp only [pairs,iC,nnL,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact searchBlock_11_13
  all_goals
    simp only [sbK, sc, aT]
    simp only [rowsBy, sc, aT]
    and_intros <;> decide +kernel

lemma dfp (hp : 0 < A) (hR : 1 < R)
    (h : σ A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dR _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  omega

lemma cut_false {w A S t R T m p : ℕ}
    (hA : Covered w A S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 1287) hA.lower
  have hdef := dfp hp hR hA.total hd
  have hsplit := sdS hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := leLt (mL A hpow) hc
  simp only [cut, dF (nL.mpr hsm), dF (nL.mpr hdef), hn,
    orB]

lemma gB (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * ψ p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [ψ, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [ψn, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * ψ p e) * p := by ring
      _ ≤ p + ((u-1) * ψ p e) * p := aR (by omega) _
      _ = ((u-1) * ψ p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mR p ih

def RC (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

lemma cL (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p := by omega) :
    RC v 1 (p^e) (ψ p e) :=
  ⟨hv, by simpa only [pow_one] using lS (gB hv hp e)⟩

lemma cM (p e : ℕ) {v n N T : ℕ} (b : RC v n N T) (hp : v ≤ p := by omega) :
    RC v (n+1) (p^e * N) (ψ p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mB (lS (gB b.1 hp e)) b.2 using 1 <;> ring

lemma capLt (b : RC v n N T) (h : 2*A*N < S*T) :
    bl A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact dF (nL.mpr (ltM bound))

lemma capAdd (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : bl A S n v = false :=
  capLt b (by omega)

lemma rejectPower_false (hr : pN r) (hg : 0 < g) :
    rejectPower r (r^f * s^g) (ψ r f * ψ s g) f = false := by
  have hv : s^g < ψ s g ∧ (ψ s g - 1) % (ψ s g - s^g) = 0 := by
    cases g with
    | zero => omega
    | succ g =>
      have h1 : ψ s (g+1) = ψ s g + s^(g+1) := by rw [ψ]
      have h2 := ψn s g
      have h3 := sigmaPE_pos s g
      refine ⟨by omega, ?_⟩
      rw [show ψ s (g+1) - 1 = s * ψ s g by omega,
        show ψ s (g+1) - s^(g+1) = ψ s g by omega]
      exact mD (dvd_mul_left _ _)
  simp only [rejectPower, dC _ (pow_pos hr.pos f),
    dC _ (sigmaPE_pos r f), mD (dR (r^f) (s^g)),
    mD (dR (ψ r f) (ψ s g)), hv.2,
    dF (nL.mpr hv.1), bF, orB]

set_option maxHeartbeats 800000 in
lemma extra_two_false {lo r s f g : ℕ} (hr : pN r) (hs : pN s)
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 8) (hg : 0 < g) :
    extra lo (r^f * s^g) (ψ r f * ψ s g) = false := by
  let R := r^f * s^g
  let T := ψ r f * ψ s g
  have hr2 := hr.two_le
  have hprod := mB (lS (gB hr2 le_rfl f))
    (lS (gB hr2 hrs g))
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
  obtain ⟨⟨-,ht⟩,hc⟩ := hh
  have hsmall : (r+1)*r^f ≤ r*ψ r f := by
    cases f with
    | zero => omega
    | succ e =>
      rw [ψ, mul_add r, add_mul, one_mul, add_comm (r * r^(e+1)), pow_succ' r e]
      exact aR (mL r (ψlb r e)) _
  have hbound : (r+1)*R ≤ r*T := by
    unfold R T
    rw [← mulA, ← mulA]
    exact mB hsmall (ψlb s g)
  have hlower : R / (T-R) ≤ r := by
    rw [add_mul, one_mul] at hbound
    apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.mul_sub]
    omega
  have hcube : R < (R/(T-R))^3 → badSquare R T = false := by
    intro hlt
    have h3 : R < r^3 := ltLe hlt (pL hlower 3)
    have hf1 : f = 1 := by
      by_contra! hne
      have ha : r^2 ≤ r^f := pR hr.pos (by omega)
      have hb : r ≤ s^g := hrs.trans (lP (by omega) _)
      exact (not_le.mpr h3) (by rw [show r^3 = r^2*r by ring]; exact mB ha hb)
    have hg1 : g = 1 := by
      by_contra! hne
      have ha : r ≤ r^f := lP (by omega) _
      have hb : r^2 ≤ s^g := (pL hrs 2).trans (pR hs.pos (by omega))
      exact (not_le.mpr h3) (by rw [show r^3 = r*r^2 by ring]; exact mB ha hb)
    have hsum : T - R - 1 = r+s := by
      have hz : T = R + 1 + (r+s) := by
        unfold R T
        rw [hf1,hg1, show ψ r 1 = 1+r by rw [ψ, pow_one]; rfl,
          show ψ s 1 = 1+s by rw [ψ, pow_one]; rfl, pow_one, pow_one]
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
  have hn : (decide (16000 ≤ 2*T/(T-R) ∧ R < (R/(T-R))^3) && badSquare R T) = false := by
    by_cases hc : R < (R/(T-R))^3
    · simp [hcube hc]
    · simp [hc]
  simp only [hn, fOr, aT] at hc
  have hsn := hc.2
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
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := oI.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scOk hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, mD hdiv, bF, fOr] at hx
  have hd := scOk hx (i := f-1) (by omega)
  rw [sC hf] at hd
  exact Bool.false_ne_true ((rejectPower_false (f := f) hr hg).symm.trans hd)

lemma lower_ok (he : 1 ≤ e)
    (h : S * ψ p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltM
    (leLt (mL S (ψlb p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ ψ p (e+1) := by
      rw [ψ, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact aR (ψlb p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltM hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 17 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 10)
    (hnext : S * ψ p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * ψ p e) = true := by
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
  have hx := scOk ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gN wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && gN wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gN wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bF, fOr] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 10 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scOk hx (i := e-1) (by omega)
  rwa [sC he] at hd

-- Lower bounds for consecutive prime factors. Past 97 it suffices
-- to keep using 97, which still gives a valid upper bound on the ratio.
set_option maxHeartbeats 3000000 in
lemma following_bounds (k : ℕ) : 19 ≤ following k ∧ following k ≤ 97 := by
  by_cases h : k < 97
  · exact (by decide +kernel : ∀ t, t < 97 → 19 ≤ following t ∧ following t ≤ 97) k h
  have hz : following k = 97 := by
    unfold following
    rw [if_neg (by omega : ¬ k < 19),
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
lemma following_ok (hp : pN p) (hp0 : 19 ≤ p) (hl : k < p) :
    following k ≤ p := by
  by_cases h : p < 97
  · exact (by decide +kernel :
      ∀ p, p < 97 → 19 ≤ p → pN p → ∀ k, k < p → following k ≤ p) p h hp0 hp k hl
  exact (following_bounds k).2.trans (by omega)

set_option maxHeartbeats 2000000 in
lemma fourth_lt
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (_hk0 : y+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hbig : 2 * (first w x i y j k b * p^d * q^e * r^f * s^g) < fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g) : k < 61 := by
  by_contra! hz
  have t3 := lS (gB (by omega : 2 ≤ 3) (by omega : 3 ≤ 3) w)
  have tx := lS (gB (by omega : 2 ≤ 11) (by omega : 11 ≤ x) i)
  have ty := lS (gB (by omega : 2 ≤ 13) (by omega : 13 ≤ y) j)
  have tk := lS (gB (by omega : 2 ≤ 61) (by omega : 61 ≤ k) b)
  have tp := lS (gB (by omega : 2 ≤ 61) (by omega : 61 ≤ p) d)
  have tq := lS (gB (by omega : 2 ≤ 61) (by omega : 61 ≤ q) e)
  have tr := lS (gB (by omega : 2 ≤ 61) (by omega : 61 ≤ r) f)
  have ts := lS (gB (by omega : 2 ≤ 61) (by omega : 61 ≤ s) g)
  have hprod := (mB (mB (mB (mB (mB (mB (mB t3 tx) ty) tk) tp) tq) tr) ts)
  have hupper : 186624000000 * (fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g) ≤
      362331813129 * (first w x i y j k b * p^d * q^e * r^f * s^g) := by
    unfold fS first sS sd
    convert hprod using 1 <;> ring
  omega

def midPrimes : List ℕ := [13,17,19,23,29,31,37,41,43,47,53,59]

lemma mid_prime (hp : pN p) (hl : 13 ≤ p) (hu : p < 61) : p ∈ midPrimes :=
  (by decide +kernel : ∀ q, q < 61 → 13 ≤ q → pN q → q ∈ midPrimes) p hu hl hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
lemma selected (hx : pN x) (hy : pN y) (hk : pN k)
    (hx0 : 11 ≤ x) (hx1 : x ≤ 13) (hy0 : x+2 ≤ y) (hk0 : y+2 ≤ k) (hu : k < 61)
    (h : 2*(2*(x-1)*(y-1)*(k-1))*tailDen k < 3*x*y*k*tailSize k) :
    (x,y) ∈ pairs ∧ k ∈ fourths x y ∧ 9*x*y ∈ K ∧ 9*x*y*k ∈ K := by
  have hx2 : x ∈ ([11,13] : List ℕ) := (by decide +kernel :
    ∀ p, p < 14 → 11 ≤ p → pN p → p ∈ ([11,13] : List ℕ)) x (by omega) hx0 hx
  have htable : ∀ x ∈ ([11,13] : List ℕ), ∀ y ∈ midPrimes, ∀ k ∈ midPrimes,
      x+2 ≤ y → y+2 ≤ k → 2*(2*(x-1)*(y-1)*(k-1))*tailDen k < 3*x*y*k*tailSize k →
      (x,y) ∈ pairs ∧ k ∈ fourths x y ∧ 9*x*y ∈ K ∧ 9*x*y*k ∈ K := by decide +kernel
  exact htable x hx2 y (mid_prime hy (by omega) (by omega)) k (mid_prime hk (by omega) hu) hy0 hk0 h

set_option maxHeartbeats 1800000 in
lemma tail_bounds
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hp19 : 19 ≤ p) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) :
    0 < tailDen k ∧ tailSize k ≤ (p^d * (q^e * (r^f * s^g))) ∧
    tailDen k * (ψ p d * (ψ q e * (ψ r f * ψ s g))) ≤ tailSize k * (p^d * (q^e * (r^f * s^g))) := by
  let vp := following k
  have lp : 19 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have dp : 0 < vp-1 := by omega
  have ap : vp ≤ p^d := up.trans (lP (by omega : d ≠ 0) _)
  let vq := following vp
  have lq : 19 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have dq : 0 < vq-1 := by omega
  have aq : vq ≤ q^e := uq.trans (lP (by omega : e ≠ 0) _)
  let vr := following vq
  have lr : 19 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have dr : 0 < vr-1 := by omega
  have ar : vr ≤ r^f := ur.trans (lP (by omega : f ≠ 0) _)
  let vs := following vr
  have ls : 19 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have ds : 0 < vs-1 := by omega
  have as : vs ≤ s^g := us.trans (lP (by omega : g ≠ 0) _)
  have tp := lS (gB (by omega : 2 ≤ vp) (by omega : vp ≤ p) d)
  have tq := lS (gB (by omega : 2 ≤ vq) (by omega : vq ≤ q) e)
  have tr := lS (gB (by omega : 2 ≤ vr) (by omega : vr ≤ r) f)
  have ts := lS (gB (by omega : 2 ≤ vs) (by omega : vs ≤ s) g)
  change 0 < (vp-1)*(vq-1)*(vr-1)*(vs-1) ∧ vp*vq*vr*vs ≤ (p^d * (q^e * (r^f * s^g))) ∧
    (vp-1)*(vq-1)*(vr-1)*(vs-1) * (ψ p d * (ψ q e * (ψ r f * ψ s g))) ≤ vp*vq*vr*vs * (p^d * (q^e * (r^f * s^g)))
  refine ⟨by positivity,?_,?_⟩
  · convert (mB (mB (mB ap aq) ar) as) using 1
    ring
  · convert (mB (mB (mB tp tq) tr) ts) using 1 <;> ring

lemma usable_tail
    (hdef : S < 2*A) (hsize : A*T < 10^21) (hbig : 2*(A*T) < S*U)
    (ht : 0 < tailDen k ∧ tailSize k ≤ T ∧ tailDen k * U ≤ tailSize k * T) :
    prune A S k = false ∧ 2*A*tailDen k < S*tailSize k := by
  have hs := leLt (mL A ht.2.1) hsize
  have hl : 2*A*tailDen k * T < S*tailSize k * T := by
    calc
      _ = tailDen k * (2*(A*T)) := by ring
      _ < tailDen k * (S*U) := ltL hbig ht.1
      _ ≤ _ := by convert mL S ht.2.2 using 1 <;> ring
  have hh := ltM hl
  exact ⟨dF (by omega),hh⟩

lemma large_ratio (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hk0 : y+2 ≤ k)
    (h : 2*first w x i y j k b*tailDen k < fS w x i y j k b*tailSize k) :
    2*(2*(x-1)*(y-1)*(k-1))*tailDen k < 3*x*y*k*tailSize k := by
  have t3 := lS (gB (by omega : 2 ≤ 3) (by omega : 3 ≤ 3) w)
  have tx := lS (gB (by omega : 2 ≤ x) (by omega : x ≤ x) i)
  have ty := lS (gB (by omega : 2 ≤ y) (by omega : y ≤ y) j)
  have tk := lS (gB (by omega : 2 ≤ k) (by omega : k ≤ k) b)
  have ht : 2*(x-1)*(y-1)*(k-1)*fS w x i y j k b ≤ 3*x*y*k*first w x i y j k b := by
    unfold fS first sS sd
    convert (mB (mB (mB t3 tx) ty) tk) using 1 <;> ring
  have hh : 2*(2*(x-1)*(y-1)*(k-1))*tailDen k*first w x i y j k b <
      3*x*y*k*tailSize k*first w x i y j k b := by
    calc
      _ = 2*(x-1)*(y-1)*(k-1)*(2*first w x i y j k b*tailDen k) := by ring
      _ < 2*(x-1)*(y-1)*(k-1)*(fS w x i y j k b*tailSize k) := by
        apply ltL h
        exact mU (mU (mU (by decide) (by omega)) (by omega)) (by omega)
      _ ≤ _ := by convert mR (tailSize k) ht using 1 <;> ring
  exact ltM hh

lemma holes_pos (hw : w ∈ K) (ht : t ∈ holes w) : 0 < t := by
  have h : K.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact ofT (lT.mp (lT.mp h w hw) t ht)

set_option maxHeartbeats 1600000 in
lemma choose (p : ℕ) {w x i y j k b : ℕ}
    (hm : (x,y) ∈ pairs) (hk1 : k ∈ fourths x y)
    (hw0 : 2 ≤ w) (hw1 : w < 22) (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hk0 : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : first w x i y j k b * (19*23*29*31) < 10^21)
    (hdef : fS w x i y j k b < 2*first w x i y j k b)
    (hpr : prune (first w x i y j k b) (fS w x i y j k b) k = false) :
    ((trial w x i y j = true ∨ (5 ≤ w ∧ trial 5 x i y j = true ∧
      5*sd 5 x i y j+419 ≤ 3*sS 5 x i y j)) ∨ trial4 w x i y j k b = true) ∧
    row x y (groups x y w i) ((p/2+3*k) % groups x y w i) k (first w x i y j k b) (fS w x i y j k b) = true := by
  have hl : sd w x i y j * (17*19*23*29*31) < 10^21 := by
    rw [show 17*19*23*29*31 = 17*(19*23*29*31) by decide, ← mulA]
    exact leLt (mR _ (mL (sd w x i y j)
      (hk0.trans (lP (by omega : b ≠ 0) k)))) hp
  have h3 := pR (by decide : 0 < 3) hw0
  have hX := hx0.trans (lP (by omega : i ≠ 0) x)
  have hY := (show 13 ≤ y by omega).trans (lP (by omega : j ≠ 0) y)
  have hK := hk0.trans (lP (by omega : b ≠ 0) k)
  have hi1 : i ≤ 11 := by
    by_contra! h
    have hz := (pL (show 11 ≤ x by omega) 12).trans
      (pR (by omega) h)
    have hlow := mR (19*23*29*31) (mB (mB (mB h3 hz) hY) hK)
    exact absurd (leLt hlow hp) (by decide)
  have hj1 : j ≤ 10 := by
    by_contra! h
    have hz := (pL (show 13 ≤ y by omega) 11).trans
      (pR (by omega) h)
    have hlow := mR (19*23*29*31) (mB (mB (mB h3 hX) hz) hK)
    exact absurd (leLt hlow hp) (by decide)
  have hb1 : b ≤ 9 := by
    by_contra! h
    have hz := (pL (show 17 ≤ k by omega) 10).trans
      (pR (by omega) h)
    have hlow := mR (19*23*29*31) (mB (mB (mB h3 hX) hY) hz)
    exact absurd (leLt hlow hp) (by decide)
  have hsd : sS w x i y j < 2*sd w x i y j := by
    have hh := mL (sS w x i y j) (ψlb k b)
    have hlt : sS w x i y j * k^b < 2*sd w x i y j*k^b := by
      rw [mulA 2]
      exact leLt hh hdef
    exact ltM hlt
  have hinit : easy x y w i j = false := dF (by omega)
  have hsb := seedBlock_ok hm
  rw [sB,aT] at hsb
  have ht := scOk (scOk (searchBlock_ok hm) (i := w-2) (by omega))
    (i := i-1) (by omega)
  rw [sC hw0,sC hi] at ht
  have ht' := scOk ht (i := (p/2+3*k) % groups x y w i) (Nat.mod_lt _ (Nat.succ_pos _))
  have hr := scOk ht' (i := j-1) (by omega)
  simp only [sC hj,
    startRow,hinit,fOr] at hr
  constructor
  · by_cases hw5 : 5 ≤ w
    · have hlim : sd 5 x i y j * (17*19*23*29*31) < 10^21 := by
        have hle : sd 5 x i y j ≤ sd w x i y j :=
          mR _ (mR _
            (pR (by decide : 0 < 3) hw5))
        exact leLt (mR _ hle) hl
      have hh := scOk (scOk hsb.2 (i := i-1) (by omega)) (i := j-1) (by omega)
      simp only [sC hi,sC hj,highSeed,
        dF (nL.mpr hlim),fOr,aT,dT] at hh
      exact Or.inl (Or.inr ⟨hw5,hh⟩)
    have hs := scOk (scOk (scOk hsb.1 (i := w-2) (by omega))
      (i := i-1) (by omega)) (i := j-1) (by omega)
    simp only [sC hw0,sC hi,sC hj,
      initial,hinit,fOr,orT] at hs
    rcases hs with h|h
    · exact Or.inl (Or.inl h)
    have h1 := scOk (lT.mp h k hk1) (i := b-1) (by omega)
    right
    simpa only [sC hb,hpr,fOr] using h1
  · have h1 := scOk (lT.mp hr k hk1) (i := b-1) (by omega)
    simpa only [sC hb,hpr,fOr] using h1

lemma grow_bound (ha : 1287 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (h : outside A S m ((A-720)/9+1) = true) : 9*p+720 ≤ A := by
  let v := (A-720)/9+1
  have hv : 2 ≤ v := by unfold v; omega
  have hsmall : p < v := by
    by_contra! hn
    have hlt := leLt (mL A (pL hn m)) hc
    have hf : outside A S m v = false := by
      simp only [outside, dF (nL.mpr hlt), geo v hv hn, fOr]
    exact Bool.false_ne_true (hf.symm.trans h)
  unfold v at hsmall
  omega

-- These tests only concern products too small for the size bound
-- alone to give the next interval extension.
def prefixPrimes : List ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def checkNext (A S lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  prefixPrimes.all (λ p ↦ decide (p < lo) || f (A*p) (S*ψ p 1) (p+2))

def safeStep (A S m limit : ℕ) (next : Bool) : Bool :=
  decide (limit ≤ A ∨ 2*A ≤ S) || (outside A S m ((A-720)/9+1) && next)

def safe2 (A S _lo : ℕ) : Bool := safeStep A S 2 44000000 true
def safe3 (A S lo : ℕ) : Bool := safeStep A S 3 1950000 (checkNext A S lo safe2)
def safe4 (A S lo : ℕ) : Bool := safeStep A S 4 112000 (checkNext A S lo safe3)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
lemma start_small {x y k w : ℕ} (hm : (x,y) ∈ pairs) (hk : k ∈ fourths x y)
    (hw : w ∈ ([2,3] : List ℕ)) :
    safe4 (first w x 1 y 1 k 1) (fS w x 1 y 1 k 1) (k+2) = true := by
  have h : ∀ z ∈ pairs, ∀ k ∈ fourths z.1 z.2, ∀ w ∈ ([2,3] : List ℕ),
      safe4 (first w z.1 1 z.2 1 k 1) (fS w z.1 1 z.2 1 k 1) (k+2) = true := by
    decide +kernel
  exact h (x,y) hm k hk w hw

lemma safe_large {m L A S : ℕ} {step : Bool} (h : L ≤ A) :
    safeStep A S m L step = true := by simp [safeStep,h]

lemma follow_ok {A S lo p e D u L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : pN p) (hp0 : 17 ≤ p) (hl : lo ≤ p) (he : 1 ≤ e)
    (ha : D ≤ A) (hu : u ≤ p) (hcap : L ≤ D*115) (hsq : L ≤ D*u^2)
    (large : ∀ {X Y l}, L ≤ X → f X Y l = true)
    (h : L ≤ A*p^e ∨ checkNext A S lo f = true) :
    f (A*p^e) (S*ψ p e) (p+2) = true := by
  rcases h with h|h
  · exact large h
  by_cases he1 : e = 1
  · subst e
    rw [pow_one]
    by_cases h115 : p < 115
    · have hm := (by decide +kernel : ∀ x, x < 115 → 17 ≤ x → pN x → x ∈ prefixPrimes)
        p h115 hp0 hp
      have hh := lT.mp h p hm
      simpa only [dF (Nat.not_lt.mpr hl), fOr] using hh
    exact large (hcap.trans (mB ha (by omega)))
  exact large (hsq.trans (mB ha
    ((pL hu 2).trans (pR hp.pos (by omega)))))

lemma growth_begin
    (hm : (x,y) ∈ pairs) (hk : k ∈ fourths x y)
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hk0 : 17 ≤ k)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) :
    safe4 (first w x i y j k b) (fS w x i y j k b) (k+2) = true := by
  have h3 := pR (by decide : 0 < 3) hw
  have hx := hx0.trans (lP (by omega : i ≠ 0) x)
  have hy := (show 13 ≤ y by omega).trans (lP (by omega : j ≠ 0) y)
  have hz := hk0.trans (lP (by omega : b ≠ 0) k)
  by_cases hw2 : 4 ≤ w
  · have h := (pL (show 3 ≤ 3 by omega) 4).trans
      (pR (by omega) hw2)
    exact safe_large ((by decide : 112000 ≤ 3^4*11*13*17).trans
      (mB (mB (mB h hx) hy) hz))
  by_cases hi2 : 2 ≤ i
  · have h := (pL (show 11 ≤ x by omega) 2).trans
      (pR (by omega) hi2)
    exact safe_large ((by decide : 112000 ≤ 3^2*11^2*13*17).trans
      (mB (mB (mB h3 h) hy) hz))
  by_cases hj2 : 2 ≤ j
  · have h := (pL (show 13 ≤ y by omega) 2).trans
      (pR (by omega) hj2)
    exact safe_large ((by decide : 112000 ≤ 3^2*11*13^2*17).trans
      (mB (mB (mB h3 hx) h) hz))
  by_cases hb2 : 2 ≤ b
  · have h := (pL (show 17 ≤ k by omega) 2).trans
      (pR (by omega) hb2)
    exact safe_large ((by decide : 112000 ≤ 3^2*11*13*17^2).trans
      (mB (mB (mB h3 hx) hy) h))
  rw [show i = 1 by omega,show j = 1 by omega,show b = 1 by omega]
  exact start_small hm hk (by simp only [iC,nnL,orF]; omega)

lemma step_ok {step : Bool}
    (ha : 1287 ≤ A) (hd : S < 2*A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (limit : 10^21 ≤ L*((L-720)/9+1)^m) (hs : safeStep A S m L step = true) :
    9*p+720 ≤ A ∧ (L ≤ A ∨ step = true) := by
  by_cases hl : L ≤ A
  · have hp : p < (L-720)/9+1 := by
      by_contra! hn
      exact absurd (limit.trans (mB hl (pL hn m))) (not_le.mpr hc)
    exact ⟨by omega, Or.inl hl⟩
  have hbad : ¬ (L ≤ A ∨ 2*A ≤ S) := by omega
  simp only [safeStep,dF hbad,fOr,aT] at hs
  exact ⟨grow_bound ha hc geo hs.1,Or.inr hs.2⟩

lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*ψ p e) t m v = false) :
    S * ψ p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

-- The final prime lies in an interval obtained from the exact excess
-- and the lower and upper geometric bounds for the sum of its divisors.
lemma finalTest_false (hs : pN s)
    (hr : r+2 ≤ s) (hg : 1 ≤ g) (hg1 : g ≤ 8)
    (hdef : S < 2*A) (hlt : A*s^g < 10^21)
    (h : S*ψ s g = 2*A*s^g+t) : finalTest t r A S = false := by
  let D := 2*A-S
  have hd : 0 < D := by unfold D; omega
  have hd' : D+S = 2*A := by unfold D; omega
  have hlow : (S-t)/D ≤ s := by
    cases g with
    | zero => omega
    | succ g =>
      have hj : S*ψ s g = D*s*s^g+t := by
        rw [ψ,mul_add,← hd', add_mul,pow_succ',← mulA D] at h
        omega
      have hp := pow_pos hs.pos g
      have hmul : S*s^g ≤ (D*s+t)*s^g := by
        rw [add_mul]
        exact (mL _ (ψlb s g)).trans
          (hj.le.trans (Nat.add_le_add_left (lM _ hp) _))
      have hle := Nat.le_of_mul_le_mul_right hmul hp
      apply ltS
      rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm s D]
      omega
  have hu : s ≤ 2*A/D := by
    have hv := mL S (lS (gB hs.two_le le_rfl g))
    have hmul : 2*A*(s-1)*s^g ≤ S*s*s^g := by
      calc
        _ = (s-1)*(2*A*s^g) := by ring
        _ ≤ (s-1)*(S*ψ s g) := mL _ (by omega)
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
  simp only [finalTest,dF (nL.mpr hdef),fOr] at hh
  have hc := scOk hh (i := s-l) (show s-l < 2*A/D+1-l by omega)
  have hx := scOk hc (i := g-1) (by omega)
  have hz : max (r+2) ((S-t)/(2*A-S)) + (s-l) = s := Nat.add_sub_of_le hl
  simp only [hz, sC hg, dT] at hx
  exact hx.elim (nL.mpr hlt) (λ ne ↦ ne h)

set_option maxHeartbeats 2400000 in
lemma no_row
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hpMin : max 19 (k+2) ≤ p) (hqMin : max 23 (p+2) ≤ q) (hrMin : max 29 (q+2) ≤ r)
    (hd : 1 ≤ d) (hdMax : d ≤ 9) (he : 1 ≤ e) (heMax : e ≤ 9) (hf : 1 ≤ f) (hfMax : f ≤ 8) (hg : 1 ≤ g) (hgMax : g ≤ 8)
    (hrow : row x y (groups x y w i) ((p/2+3*k) % groups x y w i) k (first w x i y j k b) (fS w x i y j k b) = true) (ht : t ∈ holes (9*x*y*k))
    (hc4 : first w x i y j k b * p^4 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ p → bl (first w x i y j k b) (fS w x i y j k b) 4 v = false)
    (hc3 : first w x i y j k b * p^d * q^3 < 10^21)
    (g3 : ∀ v, 2 ≤ v → v ≤ q → bl (first w x i y j k b * p^d) (fS w x i y j k b * ψ p d) 3 v = false)
    (hc2 : first w x i y j k b * p^d * q^e * r^2 < 10^21)
    (g2 : ∀ v, 2 ≤ v → v ≤ r → bl (first w x i y j k b * p^d * q^e) (fS w x i y j k b * ψ p d * ψ q e) 2 v = false)
    (hrs : r+2 ≤ s)
    (hd3 : fS w x i y j k b * ψ p d * ψ q e * ψ r f < 2*(first w x i y j k b * p^d * q^e * r^f)) (hsize : first w x i y j k b * p^d * q^e * r^f * s^g < 10^21)
    (heq : fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g = 2*(first w x i y j k b * p^d * q^e * r^f)*s^g+t)
    (h0 : cut (first w x i y j k b) (fS w x i y j k b) t 4 (max 19 (k+2)) = false)
    (h1 : cut (first w x i y j k b * p^d) (fS w x i y j k b * ψ p d) t 3 (max 23 (p+2)) = false)
    (h2 : cut (first w x i y j k b * p^d * q^e) (fS w x i y j k b * ψ p d * ψ q e) t 2 (max 29 (q+2)) = false) : False := by
  have hbr := lT.mp hrow t ht
  simp only [h0,fOr] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hcp := expand_ok hbr hp (by omega) hpMin hc4 (by decide) g4 hd (by omega) hp'.1 hp'.2
  simp only [afterP,bF,h1,fOr] at hcp
  have hq' := next_data (p := q) (by omega) h2
  have hcq := expand_ok hcp hq (by omega) hqMin hc3 (by decide) g3 he (by omega) hq'.1 hq'.2
  simp only [afterQ,g2 _ (by omega) hrMin,h2,fOr] at hcq
  have hlast : first w x i y j k b * p^d * q^e * r^f * r < 10^21 := leLt
    (mL _ ((show r ≤ s by omega).trans (lP (by omega : g ≠ 0) _))) hsize
  have hcr := expand_ok hcq hr (by omega) hrMin hc2 (by decide) g2 hf (by omega) hd3 (by simpa using hlast)
  exact Bool.false_ne_true ((finalTest_false hs hrs hg hgMax hd3 hsize heq).symm.trans hcr)

lemma odd_pair (h : ¬ 2 ∣ x*y) : ¬ 2 ∣ x ∧ ¬ 2 ∣ y :=
  ⟨λ hd ↦ h (hd.mul_right y),λ hd ↦ h (hd.mul_left x)⟩

lemma odd_exponent (hp : pN p) (hp0 : 3 ≤ p) (he : 1 ≤ e)
    (h : ¬ 2 ∣ ψ p e) : 2 ≤ e := by
  have ho := oI.mp (hp.odd_of_ne_two (by omega))
  by_contra! hn
  rw [show e = 1 by omega, show ψ p 1 = 1+p by rw [ψ, pow_one]; rfl] at h
  omega

lemma even_total {w x y k p q r i j b d e f : ℕ}
    (hw : 2 ≤ w) (hx : pN x) (hy : pN y) (hk : pN k) (hp : pN p) (hq : pN q) (hr : pN r)
    (hx0 : 11 ≤ x) (hy0 : 13 ≤ y) (hk0 : 17 ≤ k) (hp0 : 19 ≤ p) (hq0 : 23 ≤ q) (hr0 : 29 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hlt : first w x i y j k b * p^d * q^e * r^f < 60000000000000) :
    2 ∣ fS w x i y j k b * ψ p d * ψ q e * ψ r f := by
  by_contra hn
  unfold fS sS at hn
  obtain ⟨hn,hnr⟩ := odd_pair hn
  obtain ⟨hn,hnq⟩ := odd_pair hn
  obtain ⟨hn,hnp⟩ := odd_pair hn
  obtain ⟨hn,hnk⟩ := odd_pair hn
  obtain ⟨hn,hny⟩ := odd_pair hn
  obtain ⟨hn,hnx⟩ := odd_pair hn
  have h3 := pR (by decide : 0 < 3) hw
  have h11 := (pL hx0 2).trans
    (pR hx.pos (odd_exponent hx (by omega) hi hnx))
  have h13 := (pL hy0 2).trans
    (pR hy.pos (odd_exponent hy (by omega) hj hny))
  have h17 := (pL hk0 2).trans
    (pR hk.pos (odd_exponent hk (by omega) hb hnk))
  have h19 := (pL hp0 2).trans
    (pR hp.pos (odd_exponent hp (by omega) hd hnp))
  have h23 := (pL hq0 2).trans
    (pR hq.pos (odd_exponent hq (by omega) he hnq))
  have h29 := (pL hr0 2).trans
    (pR hr.pos (odd_exponent hr (by omega) hf hnr))
  have hl := (mB (mB (mB (mB (mB (mB h3 h11) h13) h17) h19) h23) h29)
  exact absurd (leLt hl hlt) (by decide)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 170000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 9*s+720) (he : 2 ∣ S) (hd : S < 2*C)
    (hw : (C*s).Weird) (hbig : 2*(C*s) < S*ψ s 1)
    (htot : σ (C*s) = S*ψ s 1) :
    ∃ t ∈ holes w, S*ψ s 1 = 2*(C*s)+t := by
  obtain ⟨t,hpos,ht⟩ : ∃ t, 0 < t ∧ S*ψ s 1 = 2*(C*s)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  refine ⟨t,?_,ht⟩
  have ht' := ht
  rw [show ψ s 1 = 1+s by rw [ψ, pow_one]; rfl, mul_add, mul_one,
    ← mulA 2] at ht'
  have ht2 : t + 2*s ≤ S := by
    have hz := mR s (show S+2 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have near : 2*C ≤ S+19 := by
    by_contra! hn
    have hz := mR s (show S+19 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have hlt : C < C*s := by
    simpa using ltL (show 1 < s by omega) (show 0 < C by omega)
  have hsub : (pD C) ⊆ (C*s).properDivisors := by
    intro d hm
    obtain ⟨hdv,hlt'⟩ := mP.mp hm
    exact mP.mpr ⟨dvd_trans hdv (dR _ _),by omega⟩
  have hi : ∀ x, 210 ≤ x → x+210+C ≤ S → ∃ U ⊆ (pD C), ∑ d ∈ U, d = x := by
    rw [← h.total]
    exact h.interval
  have shift : ∀ x ∈ (C*s).properDivisors, x ∉ (pD C) →
      x+210 ≤ t → t-x+210+C ≤ S → ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    intro x hx hnot h1 h2
    obtain ⟨U,hu,hu'⟩ := hi (t-x) (by omega) h2
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans hsub), ?_⟩
    rw [sI (λ hmem ↦ hnot (hu hmem)),hu']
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
    · exact shift C (mP.mpr ⟨dR _ _,hlt⟩)
        Nat.self_notMem_properDivisors hlarge (by omega)
    have hlt' : s < C*s := by
      simpa using ltR (show 1 < C by omega) (show 0 < s by omega)
    exact shift s (mP.mpr ⟨dvd_mul_left _ _,hlt'⟩)
      (λ hm ↦ hnd (mP.mp hm).1) (by omega) (by omega)
  obtain ⟨U,hu,hu'⟩ := hex
  exact ppC (by omega) (by omega) hu (by omega)

lemma more {a b x y n : ℕ} (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

set_option maxHeartbeats 9000000 in
lemma ruled_out
    (hw0 : 2 ≤ w) (hw1 : w < 22) (hx : pN x) (hy : pN y) (hk : pN k)
    (hx0 : 11 ≤ x) (hx1 : x ≤ 13) (hy0 : x+2 ≤ y) (hk0 : y+2 ≤ k) (hks : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hlt : first w x i y j k b * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first w x i y j k b * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ z ∈ (first w x i y j k b * (p^d * (q^e * (r^f * s^g)))).properDivisors, z.Deficient) :
    False := by
  let A := first w x i y j k b
  have B₀ : 21879 ≤ A := mB (seed_min hx0 hy0 hw0 hi hj)
    (hks.trans (lP (by omega : b ≠ 0) k))
  have hy13 : 13 ≤ y := by omega
  have hpd : p ≤ p^d := lP (by omega) _
  have hp19 : 19 ≤ p := by omega
  have wp := hp19.trans hpd
  have hpMin := max_le hp19 hp0
  have B₁ : 415701 ≤ A * p^d := mB B₀ wp
  have hpFree : ¬ p ∣ A :=
    (ndM hp (sdF hx hy hx0 hy0 hp (by omega) w i j) (ndP hp hk))
  have hqe : q ≤ q^e := lP (by omega) _
  have hq23 : 23 ≤ q := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ Nat.Prime n) q h (by omega) hq
  have wq := hq23.trans hqe
  have hqMin := max_le hq23 hq0
  have B₂ : 9561123 ≤ A * p^d * q^e := mB B₁ wq
  have hqFree : ¬ q ∣ A * p^d :=
    (ndM hq (ndM hq (sdF hx hy hx0 hy0 hq (by omega) w i j) (ndP hq hk)) (ndP hq hp))
  have hrf : r ≤ r^f := lP (by omega) _
  have hr29 : 29 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ Nat.Prime n) r h (by omega) hr
  have wr := hr29.trans hrf
  have hrMin := max_le hr29 hr0
  have B₃ : 277272567 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hrFree : ¬ r ∣ A * p^d * q^e :=
    (ndM hr (ndM hr (ndM hr (sdF hx hy hx0 hy0 hr (by omega) w i j) (ndP hr hk)) (ndP hr hp)) (ndP hr hq))
  have hsg : s ≤ s^g := lP (by omega) _
  have hs31 : 31 ≤ s := by omega
  have ws := hs31.trans hsg
  have hsMin := max_le hs31 hs0
  have B₄ : 8595449577 ≤ A * p^d * q^e * r^f * s^g := mB B₃ ws
  have hsFree : ¬ s ∣ A * p^d * q^e * r^f :=
    (ndM hs (ndM hs (ndM hs (ndM hs (sdF hx hy hx0 hy0 hs (by omega) w i j) (ndP hs hk)) (ndP hs hp)) (ndP hs hq)) (ndP hs hr))
  have htot : σ (A * p^d * q^e * r^f * s^g) = fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g := by
    rw [sMP hs hsFree g, sMP hr hrFree f, sMP hq hqFree e, sMP hp hpFree d]
    unfold A
    rw [first_sum hx hy hk hx0 hy0 hk0]
  have hbig : 2 * (A * p^d * q^e * r^f * s^g) < fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g := by
    have hz : (A * p^d * q^e * r^f * s^g).Weird := by simpa only [A,mulA] using hw
    have hsum := sdS (show 0 < A * p^d * q^e * r^f * s^g by omega)
    have ha : A * p^d * q^e * r^f * s^g < ∑ x ∈ (A * p^d * q^e * r^f * s^g).properDivisors, x := hz.1
    omega
  have hsmall := fourth_lt hx0 hy0 hk0 hp0 hq0 hr0 hs0 hbig
  have htail := tail_bounds hp hq hr hs hp19 hp0 hq0 hr0 hs0 hd he hf hg
  have hminProd : (19 * (23 * (29 * 31))) ≤ (p^d * (q^e * (r^f * s^g))) := (mB wp (mB wq (mB wr ws)))
  have hsize0 := leLt (mL (first w x i y j k b) hminProd) hlt
  have hsum0 := dfp (show 0 < first w x i y j k b by change 0 < A; omega)
    (ltLe (by decide : 1 < (19 * (23 * (29 * 31)))) hminProd)
    (first_sum hx hy hk hx0 hy0 hk0 w i j b) hdef
  have htBig : 2*(first w x i y j k b * (p^d * (q^e * (r^f * s^g)))) < fS w x i y j k b * (ψ p d * (ψ q e * (ψ r f * ψ s g))) := by
    simpa only [A,mulA] using hbig
  obtain ⟨hpr,hcover⟩ := usable_tail hsum0 hlt htBig htail
  obtain ⟨hm,hks1,hm1,hm2⟩ := selected hx hy hk hx0 hx1 hy0 hk0 hsmall
    (large_ratio hx0 hy0 hk0 hcover)
  obtain ⟨htrial,hrow⟩ := choose p hm hks1 hw0 hw1 hx0 hy0 hks hi hj hb hsize0 hsum0 hpr
  have h0 := first_covered hx hy hk hx0 hy0 hk0 hsmall hb hw0 hi hj hm1 hm2 htrial
  have hdMax : d ≤ 9 := by
    by_contra! hc
    have hz := (pL hp19 10).trans (pR hp.pos hc)
    have hn := leLt (mB B₀ (mB hz (mB wq (mB wr ws)))) hlt
    exact absurd hn (by decide)
  have heMax : e ≤ 9 := by
    by_contra! hc
    have hz := (pL hq23 10).trans (pR hq.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB hz (mB wr ws)))) hlt
    exact absurd hn (by decide)
  have hfMax : f ≤ 8 := by
    by_contra! hc
    have hz := (pL hr29 9).trans (pR hr.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB hz ws)))) hlt
    exact absurd hn (by decide)
  have hgMax : g ≤ 8 := by
    by_contra! hc
    have hz := (pL hs31 9).trans (pR hs.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB wr hz)))) hlt
    exact absurd hn (by decide)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧ fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g = 2*(A * p^d * q^e * r^f * s^g)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have L₁ : s^1 ≤ s^g := by simpa using hsg
  have L₂ := more hrf L₁
  have L₃ := more hqe L₂
  have L₄ := more hpd L₃
  have hc4 : A * p^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have g4 : ∀ v, 2 ≤ v → v ≤ p → bl (A) (fS w x i y j k b) 4 v = false := by
    intro v hv hvp
    refine capAdd (cM p d (cM q e (cM r f (cL s g hv))) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have hc3 : A * p^d * q^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have g3 : ∀ v, 2 ≤ v → v ≤ q → bl (A * p^d) (fS w x i y j k b * ψ p d) 3 v = false := by
    intro v hv hvp
    refine capAdd (cM q e (cM r f (cL s g hv)) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have hc2 : A * p^d * q^e * r^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have g2 : ∀ v, 2 ≤ v → v ≤ r → bl (A * p^d * q^e) (fS w x i y j k b * ψ p d * ψ q e) 2 v = false := by
    intro v hv hvp
    refine capAdd (cM r f (cL s g hv) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have safe4ok := growth_begin hm hks1 hx0 hy0 hks hw0 hi hj hb
  obtain ⟨hpg,hgo3⟩ := step_ok (L := 112000) (by omega)
    hsum0 hc4 g4 (by decide) safe4ok
  have h1 := extend h0 hp hpFree (by omega) hpg d
  have hsum1 := dfp (show 0 < A * p^d by omega)
    (ltLe (by decide : 1 < (23 * (29 * 31))) (mB wq (mB wr ws)))
    h1.total (by simpa only [A,mulA] using hdef)
  have safe3ok : safe3 (A * p^d) (fS w x i y j k b * ψ p d) (p+2) = true := by
    refine follow_ok (L := 1950000) hp (by omega) hp0 hd B₀ hp19
      (by decide) (by decide) (λ h ↦ safe_large h) ?_
    exact hgo3.imp_left (λ h ↦ (by decide : 1950000 ≤ 112000*19).trans
      (mB h wp))
  obtain ⟨hqg,hgo2⟩ := step_ok (L := 1950000) (by omega)
    hsum1 hc3 g3 (by decide) safe3ok
  have h2 := extend h1 hq hqFree (by omega) hqg e
  have hsum2 := dfp (show 0 < A * p^d * q^e by omega)
    (ltLe (by decide : 1 < (29 * 31)) (mB wr ws))
    h2.total (by simpa only [A,mulA] using hdef)
  have safe2ok : safe2 (A * p^d * q^e) (fS w x i y j k b * ψ p d * ψ q e) (q+2) = true := by
    refine follow_ok (L := 44000000) hq (by omega) hq0 he B₁ hq23
      (by decide) (by decide) (λ h ↦ safe_large h) ?_
    exact hgo2.imp_left (λ h ↦ (by decide : 44000000 ≤ 1950000*23).trans
      (mB h wq))
  obtain ⟨hrg,_⟩ := step_ok (L := 44000000) (by omega)
    hsum2 hc2 g2 (by decide) safe2ok
  have h3 := extend h2 hr hrFree (by omega) hrg f
  have hsize : A * p^d * q^e * r^f * s^g < 10^21 := by simpa only [A,mulA] using hlt
  have hsumLast := dfp (show 0 < A * p^d * q^e * r^f by omega)
    (show 1 < s^g by omega) h3.total (by simpa only [A,mulA] using hdef)
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ holes (9*x*y*k),
      fS w x i y j k b * ψ p d * ψ q e * ψ r f * ψ s g = 2*(A * p^d * q^e * r^f * s^g)+t := by
    by_cases hfit : 9*s+720 ≤ A * p^d * q^e * r^f
    · have hlast := extend h3 hs hsFree (by omega) hfit g
      obtain ⟨t,ht,hex⟩ := small_gap hlast.member hlast.lower hlast.factor
        (by simpa only [A,mulA] using hw) hlast.interval
      exact ⟨t,ht,hlast.total.symm.trans hex⟩
    have hlarge : 17000000 ≤ s := by omega
    have hsingle : g = 1 := by
      by_contra! hc
      have hz := (pL hlarge 2).trans
        (pR hs.pos (by omega : 2 ≤ g))
      exact absurd (leLt (mB B₃ hz) hsize) (by decide)
    have hc : A * p^d * q^e * r^f < 60000000000000 := by
      by_contra! h
      exact absurd (leLt (mB h (hlarge.trans hsg)) hsize) (by decide)
    have heven := even_total hw0 hx hy hk hp hq hr hx0 hy13 hks
      hp19 hq23 hr29 hi hj hb hd he hf hc
    subst g
    rw [pow_one] at hbig htot ⊢
    exact last_gap h3 (by omega) hsFree (by omega) heven hsumLast
      (by simpa only [A,mulA,pow_one] using hw) hbig htot
  have htpos := holes_pos hm2 ht
  have clean3 := (clean_power hs (by omega) g)
  have clean2 := clean_mul (clean_power hr (by omega) f) clean3
  have clean1 := clean_mul (clean_power hq (by omega) e) clean2
  have clean0 := clean_mul (clean_power hp (by omega) d) clean1
  refine no_row hp hq hr hs hpMin hqMin hrMin
    hd hdMax he heMax hf hfMax hg hgMax hrow ht
    hc4 g4 hc3 g3 hc2 g2
    hs0 hsumLast hsize (by simpa only [A,mulA] using heq)
    (cut_false h0 htpos ((pL hpMin 4).trans L₄) ?_ clean0 ?_ ?_ (by simp [extra]))
    (cut_false h1 htpos ((pL hqMin 3).trans L₃) ?_ clean1 ?_ ?_ (by simp [extra]))
    (cut_false h2 htpos ((pL hrMin 2).trans L₂) ?_ clean2 ?_ ?_
      (extra_two_false (lo := max 29 (q+2)) hr hs (by omega) hrMin
        (by omega) hf (by omega) hg))
  all_goals simp only [A,mulA] at heq ⊢ <;> assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
def PC (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

lemma mPC :
    (p, a) ∈ PC n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp [PC,eq_comm]

lemma pcP (n : ℕ) :
    (PC n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [PC, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

lemma primeCoordinates_length (n : ℕ) :
    (PC n).length = n.primeFactors.card := by
  simp [PC, Finset.length_sort]

lemma primeCoordinates_prod (hn : n ≠ 0) :
    ((PC n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [PC, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma nxP {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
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

lemma data_of_mem (ho : Odd n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ PC n) :
    pN x.1 ∧ Odd x.1 ∧ (x.1 ≠ 5 ∧ x.1 ≠ 7) ∧ 1 ≤ x.2 := by
  obtain ⟨p,e⟩ := x
  obtain ⟨h,rfl⟩ := mPC.mp hx
  have ⟨a,b,c⟩ := Nat.mem_primeFactors.mp h
  exact ⟨a, ho.of_dvd_nat b, ⟨fun e => h5 (e ▸ b),fun e => h7 (e ▸ b)⟩, a.factorization_pos_of_dvd c b⟩

end WeirdWithoutFiveSeven8

open WeirdWithoutFiveSeven8

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1.H3 := by
  intro n hlt ho ha hdef h3 hc hlo hhi h5 h7 hex
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  obtain ⟨v,hv,hvd⟩ := hex
  have hvp : v.Prime ∧ 11 ≤ v ∧ v ≤ 13 := (by decide +kernel :
    ∀ p ∈ ([11,13] : List ℕ), p.Prime ∧ 11 ≤ p ∧ p ≤ 13) v hv
  have hvm : (v,n.factorization v) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨hvp.1,hvd,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h5 h7
  have hpw := pcP n
  generalize hhxs : PC n = xs at hdata hlen htotal hpw h3m hvm
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨x,i⟩,_ | ⟨⟨y,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [fC, nnL, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hx,ox,nx,hi⟩,⟨hy,oy,ny,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := nxP hpw oz ox
  have hx0 : 11 ≤ x := by
    have hl : 3+2 ≤ x := hpw1.1
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 5 ≤ z → z ≠ 5 → z ≠ 7 → ¬ z.Prime)
      x h hl nx.1 nx.2 hx
  have hvm' := (List.mem_cons.mp hvm).resolve_left (by intro h; have := (Prod.mk.inj h).1; omega)
  have hx1 : x ≤ 13 := by
    by_contra! h
    have hxv := first_of_pairwise hpw1.2 hvm' (show v ≤ x by omega)
    have := (Prod.mk.inj hxv).1
    omega
  obtain ⟨hy0,hpw2⟩ := nxP hpw1.2 ox oy
  obtain ⟨hk0,hpw3⟩ := nxP hpw2 oy ok
  obtain ⟨hp0,hpw4⟩ := nxP hpw3 ok op
  obtain ⟨hq0,hpw5⟩ := nxP hpw4 op oq
  obtain ⟨hr0,hpw6⟩ := nxP hpw5 oq or
  obtain ⟨hs0,hpw7⟩ := nxP hpw6 or os
  have hks : 17 ≤ k := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 17 → 15 ≤ z → ¬ z.Prime) k h (by omega) hk
  have hfinish : first (n.factorization 3) x i y j k b * (p^d * (q^e * (r^f * s^g))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,sd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hlo hhi hx hy hk hx0 hx1 hy0 hk0 hks hi hj hb
    hp hq hr hs hp0 hq0 hr0 hs0 hd he hf hg hlt hw hdef
