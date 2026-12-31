import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1

/-!
Fang, Theorem 1.1. Eight distinct primes, exact exponent 2 at 3, divisible by 5, no factor 7.

Order the eight prime powers and bound the third prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
open Nat renaming Prime → pN, not_le → nL
open Bool renaming and_eq_true → aT, false_or → fO
open List renaming all_eq_true → lT, mem_cons → iC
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

namespace WeirdEightWithFive2
variable {P a i u X w A j S k R b m v p x c q y B n r N s T d U e V f t g : ℕ}

lemma gapP (a b : ℕ) {p : ℕ} (h : pN p) (u : a ≤ p := by omega)
    (v : ∀ n, n < b → a ≤ n → ¬ pN n := by decide +kernel) :
    b ≤ p := by
  by_contra! e
  exact v p e u h

open List renaming nodup_cons → nC
open Nat renaming properDivisors → pD, mod_eq_zero_of_dvd → mD, odd_iff → oI, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
alias dT := decide_eq_true_eq
-- sigmaPE = ψ, totalD = σ, firstSum = fS, primeCoordinates = PC, choices = K, ValidIvs = IV, seedSum = sS.
open Bool renaming or_eq_true → orT
open Nat renaming dvd_of_mem_primeFactors → dP
open Finset renaming sum_insert → sI, sdiff_subset → dS

open Bool renaming or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, le_mul_of_pos_right → lM, mul_div_cancel_left → dC, dvd_of_mod_eq_zero → dM

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false
alias leT := le_trans

abbrev σ (n : ℕ) := ∑ d ∈ n.divisors, d

def ψ (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => ψ p e + p ^ (e + 1)

lemma sigmaPE_pos (p e : ℕ) : 0 < ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih => exact Nat.add_pos_left ih _

lemma ψlb (p e : ℕ) : p ^ e ≤ ψ p e := by
  cases e <;> simp [ψ]

lemma sigmaPE_eq_sum (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [ψ, Finset.sum_range_succ, *]

lemma sdP (hp : pN p) (e : ℕ) :
    σ (p ^ e) = ψ p e := by
  rw [σ, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma sigmaPE_succ_eq (p e : ℕ) :
    ψ p (e + 1) = 1 + p * ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih =>
    conv_lhs => rw [ψ, ih]
    rw [ψ, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sum_divisors_mul_coprime (h : Nat.Coprime a b) :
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

def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : IV S ivs)
    (hc : containedB ivs' ivs = true) : IV S ivs' := by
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
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sdP hq]

/- ### Subset sums grow along a coprime prime power (threshold 135) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 135 ≤ t → t + 135 + A ≤ σ A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

-- The geometric bound leaves this list of possible third primes.
def K : List ℕ := [11,13,17,19,23,29,31,37,41,43,47]

def holes : ℕ → List ℕ
  | 11 => [2,7,22]
  | 13 => [2,7,11,35]
  | 17 => [2,7,11,39,43]
  | 19 => [2,7,11,26,41,56]
  | 23 => [2,7,11,22,34,67,103]
  | 29 => [2,7,11,22,26,31,36,40,67,71,76,81,85,109,113,118,123,127]
  | 31 => [2,7,11,22,26,38,42,67,71,83,87,115,119,131]
  | 37 => [2,7,11,22,36]
  | 41 => [2,7,11,22,36]
  | 43 => [2,7,11,22,36]
  | _ => [2,7,11,22,36]

def anchor (w : ℕ) := if 37 ≤ w then 225*w else 45*w

def bad (w b : ℕ) : Bool := (holes w).contains b

def shf (w b : ℕ) : ℕ := if bad w (b-1) then 2 else 1

def short (w : ℕ) : List ℕ := [1,3,5,9,15,45,w,3*w,5*w,9*w] ++ if 37 ≤ w then [25,75] else []

def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (anchor w % d = 0 ∧ d < 495)) &&
    (List.range 135).all (λ b ↦ if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (ssI (short w)))

lemma small_table : K.all smallOK = true := by
  rw [lT]
  intro w hw
  simp only [K, iC, nnL, orF] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma small_row (hw : w ∈ K) :
    ((short w).Nodup ∧ ∀ d ∈ short w, anchor w % d = 0 ∧ d < 495) ∧
    ∀ b < 135, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (ssI (short w))) = true := by
  have hx := lT.mp small_table w hw
  simpa only [smallOK,aT,dT,lT,
    List.mem_range] using hx

lemma shift_ok (hw : w ∈ K) (b : ℕ) (hb : b < 135) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2 := by
  simpa only [hh, if_true, dT] using (small_row hw).2 b hb

lemma small_rep {w B b : ℕ} (hw : w ∈ K) (hP0 : anchor w ∣ B) (hB : 495 ≤ B)
    (hb : b < 135) (hbad : bad w b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ (pD B) := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dM h0) hP0, by omega⟩
  have h0 : containedB [(b,b)] (ssI (short w)) = true := by
    simpa [hbad] using ht b hb
  exact validIvs_contained (validIvs_sub hsub (vss _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma half_core (hw : w ∈ K) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 269 + A ≤ σ A)
    (h2 : σ A + 270 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 135 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 135) q
  have hml := Nat.mod_lt (t - 135) hq.pos
  obtain ⟨b,hl,hu,hbb⟩ : ∃ b, q*b + 135 ≤ t ∧ t < q*b + 3*q + 135 ∧
      (b < 135 → bad w b = false) := by
    generalize (t-135)/q = d at hdm
    by_cases h : d < 135 ∧ bad w d = true
    · obtain ⟨e,i,j⟩ := shift_ok hw _ h.1 h.2
      have := mL q i
      have := mL q j
      refine ⟨d-shf w d,?_,?_,λ _ ↦ e⟩ <;> rw [Nat.mul_sub] <;> omega
    · exact ⟨d,by omega,by omega,λ u ↦ Bool.eq_false_iff.2 λ e ↦ h ⟨u,e⟩⟩
  obtain ⟨U, hU, hUs⟩ := hPA (t-q*b) (by omega) (by omega)
  have hV : ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 135 with hb | hb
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

lemma step (hw : w ∈ K) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 269 + A ≤ σ A)
    (h2 : σ A + 270 * q + q * A ≤ q * σ A) :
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
      rw [sMP hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1770/1000 -/

lemma grow' (hw : w ∈ K) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 269 + A ≤ σ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
  have h2 : σ A + 270 * q + q * A ≤ q * σ A := by
    have k1 : q * (1770 * A) ≤ q * (1000 * σ A) := mL q hr
    have k2 : 13 * σ A ≤ q * σ A := mR _ hlo
    have k3 : q * 495 ≤ q * A := mL q hA
    have e1 : q * (1770 * A) = 1770 * (q * A) := by ring
    have e2 : q * (1000 * σ A) = 1000 * (q * σ A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sMP hq hqA e]
  calc 1770 * (A * q ^ e) = (1770 * A) * q ^ e := by ring
    _ ≤ (1000 * σ A) * q ^ e := mR _ hr
    _ ≤ (1000 * σ A) * ψ q e := mL _ (ψlb q e)
    _ = 1000 * (σ A * ψ q e) := by ring

lemma grow (hw : w ∈ K) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 400 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, aT, Nat.blt_eq] at h
    rcases iC.mp hz with rfl | hz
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
    if x ≤ 500 then containedB [(135,high)] (ssI (x::xs))
    else decide (135+x ≤ high-x+1) && buildInterval xs (high-x)

lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 135 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [buildInterval] at hc
  | cons x xs ih =>
    rw [buildInterval] at hc
    split at hc
    · exact validIvs_contained (vss _ hd) hc _ (List.mem_singleton_self _)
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
  (decide (S < P + 270) ||
    buildInterval ((divsS fs).filter (λ d ↦ decide (d < P))) (S - P - 135)) &&
  decide (1770 * P ≤ 1000 * S)

lemma pp_of_baseOK {fs : List (ℕ × ℕ)} (hS : σ P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1770 * P ≤ 1000 * σ P := by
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
  lower : 495 ≤ A
  member : w ∈ K
  factor : anchor w ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1770 * A ≤ 1000 * σ A

lemma extend (h : Covered w A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 5*p+400 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * ψ p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lM _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma small_gap (hc : w ∈ K) (hn : 495 ≤ n) (hd : anchor w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 135 with h | h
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
      scan (λ j ↦
        let r := l+2*j
        R % r != 0 || scan (λ d ↦ rejectPower r R T (d+1)) 9) ((cap+2-l)/2))))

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
  decide (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) || t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 512) && (2*A*w % S == g % S) &&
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
      dF H, fO, ← h, dC _ hs, hxtra, Bool.or_false]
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
  simp only [residueTest, dF hpar, mD hg, bF, fO,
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

def first (i w j k b : ℕ) := 9 * 5^i * w^j * k^b
def fS (i w j k b : ℕ) :=
  13 * ψ 5 i * ψ w j * ψ k b

def sd (i w j : ℕ) := 9 * 5^i * w^j
def sS (i w j : ℕ) := 13 * ψ 5 i * ψ w j

def trial (i w j : ℕ) := baseOK (sd i w j) (sS i w j) [(3,2),(5,i),(w,j)]

lemma seed_sum (hw : pN w) (hw0 : 11 ≤ w) (i j : ℕ) :
    σ (sd i w j) = sS i w j := by
  have h5 : pN 5 := by decide
  have hnw : ¬ w ∣ 9 * 5^i := by
    rw [show (9 : ℕ) = 3^2 by decide]
    exact ndM hw (ndP hw (by decide : pN 3))
      (ndP hw h5)
  have hpow : σ (9 : ℕ) = 13 := by
    rw [show (9 : ℕ) = 3^2 by decide, sdP (by decide : pN 3)]
    decide
  rw [sd, sS, sMP hw hnw j, sMP (A := 9) h5 (by decide) i, hpow]

lemma seed_free (hw : pN w) (hw0 : 11 ≤ w) (hp : pN p)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ sd i w j := by
  unfold sd
  rw [show (9 : ℕ) = 3^2 by decide]
  exact ndM hp (ndM hp (ndP hp (by decide : pN 3))
    (ndP hp (by decide : pN 5)))
    (ndP hp hw)

lemma first_sum (hw : pN w) (hw0 : 11 ≤ w)
    (hk : pN k) (hk0 : w < k) (i j b : ℕ) :
    σ (first i w j k b) = fS i w j k b := by
  change σ (sd i w j * k^b) = sS i w j * ψ k b
  rw [sMP hk (seed_free hw hw0 hk hk0 i j) b, seed_sum hw hw0]

lemma anchor_dvd (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hsharp : ¬ (i = 1 ∧ 37 ≤ w)) : anchor w ∣ sd i w j := by
  unfold anchor sd
  split
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9)
      (show 5^2 ∣ 5^i from pow_dvd_pow 5 (by omega))) (dvd_pow_self w (by omega : j ≠ 0))
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9)
      (dvd_pow_self 5 (by omega : i ≠ 0))) (dvd_pow_self w (by omega : j ≠ 0))

lemma start_covered (hw : pN w) (hw0 : 11 ≤ w) (hmem : w ∈ K)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hsharp : ¬ (i = 1 ∧ 37 ≤ w)) (ht : trial i w j = true) :
    Covered w (sd i w j) (sS i w j) := by
  have hs := seed_sum hw hw0 i j
  have hp := pp_of_baseOK hs ht
  have hd : 45*w ∣ sd i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < sd i w j := by unfold sd; positivity
  exact ⟨(mL 45 hw0).trans (leD hpos hd),hmem,anchor_dvd hi hj hsharp,hs,hp.1,hp.2⟩

def trial4 (i w j k b : ℕ) := baseOK (first i w j k b)
  (fS i w j k b) [(3,2),(5,i),(w,j),(k,b)]

lemma fourth_covered (hw : pN w) (hw0 : 11 ≤ w)
    (hk : pN k) (hkw : w < k) (hm : w ∈ K) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hsharp : ¬ (i = 1 ∧ 37 ≤ w)) (ht : trial4 i w j k b = true) :
    Covered w (first i w j k b) (fS i w j k b) := by
  have hs := first_sum hw hw0 hk hkw i j b
  have hp := pp_of_baseOK hs ht
  have hd0 : 45*w ∣ sd i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hd : 45*w ∣ first i w j k b := hd0.mul_right _
  have hpos : 0 < first i w j k b := by
    have := hk.pos
    unfold first
    positivity
  exact ⟨(mL 45 hw0).trans (leD hpos hd),hm,(anchor_dvd hi hj hsharp).mul_right _,hs,hp.1,hp.2⟩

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
      scan (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 11)) ((cap+1-l)/2)

def afterQ (t q A S : ℕ) : Bool :=
  let l := max 23 (q+2)
  below A S 2 l || cut A S t 2 l

-- The actual fourth and fifth primes determine a residue class.
-- Splitting these computations keeps each kernel evaluation small.
def parts (w i : ℕ) : ℕ :=
  if w = 11 ∧ i = 2 then 32 else
  if w = 17 ∧ i = 2 then 6 else
  if w = 11 ∧ i = 4 then 6 else
  if w = 17 ∧ i = 4 then 5 else
  if w = 23 ∧ i = 2 then 4 else
  if w = 29 ∧ i = 2 then 4 else
  if w = 29 ∧ i = 4 then 4 else
  if w = 31 ∧ i = 4 then 4 else
  if w = 23 ∧ i = 4 then 4 else
  if w = 31 ∧ i = 6 then 2 else
  1

lemma parts_pos (w i : ℕ) : 0 < parts w i := by
  unfold parts
  split_ifs <;> decide

def afterP (w i z k t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  (k+p/2) % parts w i != z || cut A S t 3 l || expand A S 3 l (afterQ t)

def row (w i z k A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes w).all (λ t ↦ cut A S t 4 l || expand A S 4 l (afterP w i z k t))

def startRow (i w j z : ℕ) : Bool :=
  let A := sd i w j
  let S := sS i w j
  decide (i = 1 ∧ 37 ≤ w) || decide (10^21 ≤ A * (13*17*19*23*29)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^5) || below A S 5 (w+2) ||
    expand A S 5 (max 13 (w+2)) (row w i z)

def sectionRow (w i z : ℕ) : Bool :=
  scan (λ j ↦ startRow i w (j+1) z) 12

def rF (w i : ℕ) : Bool :=
  scan (sectionRow w i) (parts w i)

def smallFourth : List ℕ := [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

def initial (w i j : ℕ) : Bool :=
  let A := sd i w j
  let S := sS i w j
  decide (i = 1 ∧ 37 ≤ w) || decide (10^21 ≤ A * (13*17*19*23*29)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^5) || below A S 5 (w+2) ||
    (outside A S 5 ((A-400)/5+1) && trial i w j) ||
    (below A S 5 96 && smallFourth.all (λ k ↦
      decide (k < w+2) || below A S 5 k ||
      scan (λ z ↦
        let b := z+1
        let X := first i w j k b
        decide (10^21 ≤ X*k^4 ∨ 10^21 ≤ X*(17*19*23*29) ∨
          2*X ≤ fS i w j k b) || trial4 i w j k b) 11))

def seedsFor (w i : ℕ) : Bool := scan (λ j ↦ initial w i (j+1)) 12

def sB (w : ℕ) : Bool :=
  scan (λ i ↦ seedsFor w (i+1)) 17

def sbK (w : ℕ) : Bool :=
  scan (λ i ↦ rF w (i+1)) 17

lemma scI {f : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → f i = true) :
    scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, aT]
    exact ⟨h n (by omega), ih (λ i hi ↦ h i (by omega))⟩

-- Separate kernel declarations keep the interval computations independent.

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedsFor13_1 : seedsFor 13 1 = true := by
  apply scI
  intro j hj
  change j < 12 at hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock13 : sB 13 = true := by
  unfold sB
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · exact seedsFor13_1
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedsFor17_1 : seedsFor 17 1 = true := by
  apply scI
  intro j hj
  change j < 12 at hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock17 : sB 17 = true := by
  unfold sB
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · exact seedsFor17_1
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedsFor19_1 : seedsFor 19 1 = true := by
  apply scI
  intro j hj
  change j < 12 at hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock19 : sB 19 = true := by
  unfold sB
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · exact seedsFor19_1
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedsFor23_1 : seedsFor 23 1 = true := by
  apply scI
  intro j hj
  change j < 12 at hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock23 : sB 23 = true := by
  unfold sB
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · exact seedsFor23_1
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedsFor29_1 : seedsFor 29 1 = true := by
  apply scI
  intro j hj
  change j < 12 at hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma seedBlock29 : sB 29 = true := by
  unfold sB
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · exact seedsFor29_1
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 160000000 in
lemma seedBlock_ok (hm : w ∈ K) : sB w = true := by
  simp only [K, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  rotate_left 1
  · exact seedBlock13
  · exact seedBlock17
  · exact seedBlock19
  · exact seedBlock23
  · exact seedBlock29
  all_goals
    unfold sB
    apply scI
    intro i hi
    change i < 17 at hi
    interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor11_2 : rF 11 2 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 32 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor11_4 : rF 11 4 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 6 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock11 : sbK 11 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · decide +kernel
  · exact rowsFor11_2
  · decide +kernel
  · exact rowsFor11_4
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor17_2 : rF 17 2 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 6 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor17_4 : rF 17 4 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 5 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock17 : sbK 17 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · decide +kernel
  · exact rowsFor17_2
  · decide +kernel
  · exact rowsFor17_4
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor23_2 : rF 23 2 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 4 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor23_4 : rF 23 4 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 4 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock23 : sbK 23 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · decide +kernel
  · exact rowsFor23_2
  · decide +kernel
  · exact rowsFor23_4
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor29_2 : rF 29 2 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 4 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor29_4 : rF 29 4 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 4 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock29 : sbK 29 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · decide +kernel
  · exact rowsFor29_2
  · decide +kernel
  · exact rowsFor29_4
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor31_4 : rF 31 4 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 4 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
lemma rowsFor31_6 : rF 31 6 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 2 at hr
  interval_cases r <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock31 : sbK 31 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 17 at hi
  interval_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rowsFor31_4
  · decide +kernel
  · exact rowsFor31_6
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 160000000 in
lemma searchBlock_ok (hm : w ∈ K) : sbK w = true := by
  simp only [K, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact searchBlock11
  rotate_left 1
  · exact searchBlock17
  rotate_left 1
  · exact searchBlock23
  · exact searchBlock29
  · exact searchBlock31
  all_goals
    unfold sbK
    apply scI
    intro i hi
    change i < 17 at hi
    interval_cases i <;> decide +kernel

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
  have hp : 0 < A := ltLe (by decide : 0 < 495) hA.lower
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
    rw [sigmaPE_succ_eq, pow_succ]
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
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact dF (nL.mpr (ltM bound))

lemma capAdd (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

lemma rejectPower_false (hr : pN r) (hg : 0 < g) :
    rejectPower r (r^f * s^g) (ψ r f * ψ s g) f = false := by
  have hv : s^g < ψ s g ∧ (ψ s g - 1) % (ψ s g - s^g) = 0 := by
    cases g with
    | zero => omega
    | succ g =>
      have h1 : ψ s (g+1) = ψ s g + s^(g+1) := by rw [ψ]
      have h2 := sigmaPE_succ_eq s g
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
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 9) (hg : 0 < g) :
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
  simp only [hn, fO, aT] at hc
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
  rw [hw', fO] at hsn
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := oI.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scan_ok hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, mD hdiv, bF, fO] at hx
  have hd := scan_ok hx (i := f-1) (by omega)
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
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 13 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 11)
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
  have hx := scan_ok ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gN wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && gN wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gN wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bF, fO] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 11 := by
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

-- At 53 or above the geometric bounds for six consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
lemma first_choices
    (hw : pN w) (hw0 : 11 ≤ w) (hk : pN k)
    (_hp : pN p) (hq : pN q) (hr : pN r) (_hs : pN s)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g) <
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g) :
    w ∈ K := by
  have hwLimit : w < 53 := by
    by_contra! hz
    have hk59 := gapP 55 59 hk
    have hp61 : 61 ≤ p := by omega
    have hq67 := gapP 63 67 hq
    have hr71 := gapP 69 71 hr
    have hs73 : 73 ≤ s := by omega
    have t5 := lS (gB (by decide : 2 ≤ 5) (by omega : 5 ≤ 5) i)
    have tw := lS (gB (by decide : 2 ≤ 53) (by omega : 53 ≤ w) j)
    have tk := lS (gB (by decide : 2 ≤ 59) (by omega : 59 ≤ k) b)
    have tp := lS (gB (by decide : 2 ≤ 61) (by omega : 61 ≤ p) d)
    have tq := lS (gB (by decide : 2 ≤ 67) (by omega : 67 ≤ q) e)
    have tr := lS (gB (by decide : 2 ≤ 71) (by omega : 71 ≤ r) f)
    have ts := lS (gB (by decide : 2 ≤ 73) (by omega : 73 ≤ s) g)
    have hprod := (mB (mB (mB (mB (mB (mB t5 tw) tk) tp) tq) tr) ts)
    have hupper : 2167003238400 * (fS i w j k b * ψ p d * ψ q e *
        ψ r f * ψ s g) ≤
        4305534607855 * (first i w j k b * p^d * q^e * r^f * s^g) := by
      unfold fS first
      convert mL (9*13) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 53 → 11 ≤ n → pN n → n ∈ K) w hwLimit hw0 hw

lemma holes_pos (hw : w ∈ K) (ht : t ∈ holes w) : 0 < t := by
  have h : K.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact ofT (lT.mp (lT.mp h w hw) t ht)

lemma choose (p : ℕ) {i w j k b : ℕ}
    (hsharp : ¬ (i = 1 ∧ 37 ≤ w)) (hm : w ∈ K) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : pN k) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : sd i w j * k^5 < 10^21)
    (hp : first i w j k b * (17*19*23*29) < 10^21)
    (hnext : fS i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^4 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (sd i w j) (sS i w j) 5 v = false) :
    ((5*k+400 ≤ sd i w j ∧ trial i w j = true) ∨ trial4 i w j k b = true) ∧
    row w i ((k+p/2) % parts w i) k (first i w j k b) (fS i w j k b) = true := by
  have hlim : sd i w j * (13*17*19*23*29) < 10^21 := by
    rw [show 13*17*19*23*29 = 13*(17*19*23*29) by decide, ← mulA]
    exact leLt (mR _ (mL (sd i w j)
      (hks.trans (lP (by omega : b ≠ 0) k)))) hp
  have h5 := lP (by omega : i ≠ 0) 5
  have h11 := hw0.trans (lP (by omega : j ≠ 0) w)
  have hi' : i ≤ 17 := by
    by_contra! h
    have hlow := mB (mL 9
      (pR (by decide : 0 < 5) h)) h11
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hj' : j ≤ 12 := by
    by_contra! h
    have hlow := mB (mL 9 h5)
      ((pL hw0 13).trans (pR (by omega : 0 < w) h))
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hb' : b ≤ 11 := by
    by_contra! h
    have ha := mB (mL 9 h5) h11
    have h13 := (pL hks 12).trans (pR hk.pos h)
    have hm := mR (17*19*23*29) (mB ha h13)
    exact absurd (leLt hm hp) (by decide)
  have hseed : 495 ≤ sd i w j := mB (mL 9 h5) h11
  have hdef : sS i w j < 2*sd i w j := by
    have hh : sS i w j * k^b ≤ fS i w j k b :=
      mL _ (ψlb k b)
    have hlt : sS i w j * k^b < 2*sd i w j * k^b := by
      rw [mulA 2]
      exact leLt hh hnext
    exact ltM hlt
  have hlow := leLt (mL (sd i w j) (pL hkw 5)) hcap
  have hinit : ¬ (2*sd i w j ≤ sS i w j ∨ 10^21 ≤ sd i w j * (w+2)^5) := by omega
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  have hs0 := scan_ok (searchBlock_ok hm) (i := i-1) (by omega)
  rw [sC hi] at hs0
  have hs1 := scan_ok hs0 (i := (k+p/2) % parts w i) (Nat.mod_lt _ (parts_pos w i))
  have hh := scan_ok hs1 (i := j-1) (by omega)
  simp only [sC hi, sC hj, initial, startRow,
    dF hsharp, dF (nL.mpr hlim), dF hinit,
    geo (w+2) (by omega) hkw, fO] at hs hh
  refine ⟨?_,expand_ok hh hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩
  rw [orT] at hs
  rcases hs with hs | hs
  · rw [aT] at hs
    have hmax : 5*k+400 ≤ sd i w j := by
      let v := (sd i w j - 400)/5+1
      have hv : 2 ≤ v := by unfold v; omega
      have hsmall : k < v := by
        by_contra! hh
        have hlt := leLt (mL _ (pL hh 5)) hcap
        have hf : outside (sd i w j) (sS i w j) 5 v = false := by
          simp only [outside, dF (nL.mpr hlt), geo v hv hh, fO]
        exact Bool.false_ne_true (hf.symm.trans hs.1)
      unfold v at hsmall
      omega
    exact Or.inl ⟨hmax,hs.2⟩
  · right
    rw [aT] at hs
    have hk96 : k < 96 := by
      by_contra! hn
      exact Bool.false_ne_true ((geo 96 (by decide) hn).symm.trans hs.1)
    have hkr := (by decide +kernel : ∀ n, n < 96 → 13 ≤ n → pN n → n ∈ smallFourth)
      k hk96 hks hk
    have ht := lT.mp hs.2 k hkr
    simp only [dF (Nat.not_lt.mpr hkw), geo k (by omega) le_rfl,
      fO] at ht
    have htest := scan_ok ht (i := b-1) (by omega)
    have hx : ¬ (10^21 ≤ first i w j k b * k^4 ∨
        10^21 ≤ first i w j k b * (17*19*23*29) ∨ 2 * first i w j k b ≤ fS i w j k b) := by omega
    simpa only [sC hb, dF hx, fO] using htest

lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*ψ p e) t m v = false) :
    S * ψ p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
lemma no_row
    (hp : pN p) (hq : pN q)
    (hp0 : max 17 (k+2) ≤ p) (hq0 : max 19 (p+2) ≤ q)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hd' : d ≤ 10) (he' : e ≤ 10)
    (hrow : row w i ((k+p/2) % parts w i) k (first i w j k b) (fS i w j k b) = true) (ht : t ∈ holes w)
    (h4 : first i w j k b * p^4 < 10^21)
    (h3 : first i w j k b * p^d * q^3 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (fS i w j k b) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (fS i w j k b * ψ p d) 3 v = false)
    (g2 : below (first i w j k b * p^d * q^e)
      (fS i w j k b * ψ p d * ψ q e) 2 (max 23 (q+2)) = false)
    (h0 : cut (first i w j k b) (fS i w j k b) t 4 (max 17 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (fS i w j k b * ψ p d) t 3 (max 19 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (fS i w j k b * ψ p d * ψ q e) t 2 (max 23 (q+2)) = false) :
    False := by
  have hbr := lT.mp hrow t ht
  simp only [h0, fO] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hpc := expand_ok hbr hp (by omega) hp0 h4 (by decide) g4 hd (by omega) hp'.1 hp'.2
  simp only [afterP, bF, h1, fO] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h3 (by decide) g3 he (by omega) hq'.1 hq'.2
  simp only [afterQ, g2, h2, fO, Bool.false_eq_true] at hqc

-- A positive exponent gives at least the top two terms in the
-- divisor sum. Bounding the base from above lowers this ratio.
lemma sigma_lower (he : 1 ≤ e) (hc : p ≤ c) :
    (c+1) * p^e ≤ c * ψ p e := by
  cases e with
  | zero => omega
  | succ e =>
    have aux : p^(e+1) ≤ c * ψ p e := by
      rw [pow_succ']
      exact mB hc (ψlb p e)
    rw [ψ, mul_add c, add_mul, one_mul, add_comm (c * p^(e+1))]
    exact aR aux _

-- A six-prime proper divisor stays deficient even after all
-- its exponents except the first are reduced to one. Bound its size.
def below80 : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

def mass : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, S, _ => decide (30000000 ≤ A ∨ 2*A ≤ S)
  | d+1, A, S, l =>
    decide (30000000 ≤ A*l^(d+1) ∨ 2*A ≤ S) ||
    (decide (30000000 ≤ A*80^(d+1)) &&
      below80.all (λ p ↦ decide (p < l) || mass d (A*p) (S*(p+1)) (p+2)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma mass_start : mass 4 45 78 11 = true := by decide +kernel

lemma mass_auto {d A S l : ℕ}
    (h : 30000000 ≤ A*l^d ∨ 2*A ≤ S) : mass d A S l = true := by
  cases d with
  | zero => simpa [mass] using h
  | succ d => simp only [mass, decide_eq_true h, Bool.true_or]

lemma mass_next {d A S l p : ℕ} (hp : pN p) (hl : 11 ≤ l) (hlp : l ≤ p)
    (h : mass (d+1) A S l = true) : mass d (A*p) (S*(p+1)) (p+2) = true := by
  have enough : 30000000 ≤ A*p^(d+1) → mass d (A*p) (S*(p+1)) (p+2) = true := by
    intro hsize
    apply mass_auto
    left
    rw [pow_succ', ← mulA] at hsize
    exact hsize.trans (mL _ (pL (by omega) _))
  simp only [mass, orT, aT, dT,
    lT] at h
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

lemma prefix_mass {i w j k b p d q e : ℕ}
    (hw : pN w) (hk : pN k) (hp : pN p) (hq : pN q)
    (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hkp : k+2 ≤ p)
    (hpq : p+2 ≤ q)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hσ : fS i w j k b * ψ p d * ψ q e <
      2*(first i w j k b * p^d * q^e)) :
    30000000 ≤ first i w j k b * p^d * q^e := by
  have h0 := mass_next hw le_rfl hw0 mass_start
  have h1 := mass_next hk (by omega) hkw h0
  have h2 := mass_next hp (by omega) hkp h1
  have h3 := mass_next hq (by omega) hpq h2
  rw [mass, dT] at h3
  rcases h3 with h3|h3
  · exact h3.trans (mB (mB
      (mB (mB (mL 9 (lP (by omega : i ≠ 0) 5))
        (lP (by omega : j ≠ 0) w)) (lP (by omega : b ≠ 0) k))
        (lP (by omega : d ≠ 0) p)) (lP (by omega : e ≠ 0) q))
  · let A := first i w j k b * p^d * q^e
    let U := fS i w j k b * ψ p d * ψ q e
    let D := 45*w*k*p*q
    have hD : 0 < D := by
      have := hw.pos; have := hk.pos; have := hp.pos
      have := hq.pos
      unfold D
      positivity
    have t := mB (mB
      (mB (mB (sigma_lower (p := 5) hi le_rfl)
        (sigma_lower (p := w) hj le_rfl)) (sigma_lower (p := k) hb le_rfl))
        (sigma_lower (p := p) hd le_rfl)) (sigma_lower (p := q) he le_rfl)
    have hbound : 78*(w+1)*(k+1)*(p+1)*(q+1) * A ≤ D * U := by
      unfold A U D fS first
      convert mL (9*13) t using 1 <;> ring
    have bad : D * (2*A) ≤ D * U := by
      rw [← mulA, mul_comm D 2]
      exact leT (mR A h3) hbound
    exact absurd bad (not_le.mpr (ltL hσ hD))

-- For small prefixes, use the geometric bound on the remaining primes
-- when the global product bound would permit too big a step.
def prefixPrimes : List ℕ :=
  [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def checkGrowth (w k i : ℕ) : Bool :=
  let A := first i w 1 k 1
  let S := fS i w 1 k 1
  decide (k < w+2 ∨ 60000 ≤ A ∨ 2*A ≤ S) ||
    (outside A S 4 ((A-400)/5+1) && prefixPrimes.all (λ p ↦
      let U := A*p
      let V := S*ψ p 1
      decide (p < k+2 ∨ 620000 ≤ U ∨ 2*U ≤ V) ||
        outside U V 3 ((U-400)/5+1)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma growth_table : K.all (λ w ↦
    prefixPrimes.all (λ k ↦ [1,2].all (checkGrowth w k))) = true := by decide +kernel

lemma small_prime (hp : pN p) (hl : 13 ≤ p) (hu : p < 122) :
    p ∈ prefixPrimes := (by decide +kernel :
      ∀ x, x < 122 → 13 ≤ x → pN x → x ∈ prefixPrimes) p hu hl hp

lemma grow_bound (ha : 495 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (h : outside A S m ((A-400)/5+1) = true) : 5*p+400 ≤ A := by
  let v := (A-400)/5+1
  have hv : 2 ≤ v := by unfold v; omega
  have hsmall : p < v := by
    by_contra! hn
    have hlt := leLt (mL A (pL hn m)) hc
    have hf : outside A S m v = false := by
      simp only [outside, dF (nL.mpr hlt), geo v hv hn, fO]
    exact Bool.false_ne_true (hf.symm.trans h)
  unfold v at hsmall
  omega

set_option maxHeartbeats 1400000 in
lemma early_growth {i w j k b p d q : ℕ}
    (hm : w ∈ K) (hw : 11 ≤ w) (hk : pN k) (hk0 : 13 ≤ k)
    (hkw : w+2 ≤ k) (hp : pN p) (hp0 : 17 ≤ p) (hkp : k+2 ≤ p)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (ha : 6435 ≤ first i w j k b)
    (hs : fS i w j k b < 2*first i w j k b)
    (hs1 : fS i w j k b * ψ p d < 2*(first i w j k b * p^d))
    (hc : first i w j k b * p^4 < 10^21)
    (hc1 : first i w j k b * p^d * q^3 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (fS i w j k b) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (fS i w j k b * ψ p d) 3 v = false) :
    5*p+400 ≤ first i w j k b ∧ 5*q+400 ≤ first i w j k b * p^d := by
  have h5 := lP (by omega : i ≠ 0) 5
  have h11 := hw.trans (lP (by omega : j ≠ 0) w)
  have h13 := hk0.trans (lP (by omega : b ≠ 0) k)
  have h17 := hp0.trans (lP (by omega : d ≠ 0) p)
  have hq : 620000 ≤ first i w j k b * p^d → 5*q+400 ≤ first i w j k b * p^d := by
    intro h
    have hq0 : q < 123920 := by
      by_contra! hq1
      exact absurd (leLt (mB h (pL hq1 3)) hc1) (by decide)
    omega
  by_cases hA : 60000 ≤ first i w j k b
  · have hp1 : p < 11920 := by
      by_contra! h
      exact absurd (leLt (mB hA (pL h 4)) hc) (by decide)
    exact ⟨by omega, hq ((by decide : 620000 ≤ 60000*17).trans (mB hA h17))⟩
  have hk1 : k < 122 := by
    by_contra! h
    have hh := h.trans (lP (by omega : b ≠ 0) k)
    exact hA ((by decide : 60000 ≤ 9*5*11*122).trans
      (mB (mB (mL 9 h5) h11) hh))
  have hi1 : i ≤ 2 := by
    by_contra! h
    have hh := pR (by decide : 0 < 5) h
    exact hA ((by decide : 60000 ≤ 9*5^3*11*13).trans
      (mB (mB (mL 9 hh) h11) h13))
  have hj1 : j = 1 := by
    by_contra! h
    have hh := (pL hw 2).trans (pR (by omega : 0 < w) (by omega : 2 ≤ j))
    exact hA ((by decide : 60000 ≤ 9*5*11^2*13).trans
      (mB (mB (mL 9 h5) hh) h13))
  have hb1 : b = 1 := by
    by_contra! h
    have hh := (pL hk0 2).trans (pR hk.pos (by omega : 2 ≤ b))
    exact hA ((by decide : 60000 ≤ 9*5*11*13^2).trans
      (mB (mB (mL 9 h5) h11) hh))
  subst j b
  have him : i ∈ ([1,2] : List ℕ) := by simp; omega
  have htab := lT.mp (lT.mp
    (lT.mp growth_table w hm) k (small_prime hk hk0 hk1)) i him
  have hn : ¬ (k < w+2 ∨ 60000 ≤ first i w 1 k 1 ∨ 2*first i w 1 k 1 ≤ fS i w 1 k 1) := by omega
  simp only [checkGrowth, dF hn, fO, aT] at htab
  refine ⟨grow_bound (by omega) hc g4 htab.1, ?_⟩
  by_cases h1 : 620000 ≤ first i w 1 k 1 * p^d
  · exact hq h1
  have hd1 : d = 1 := by
    by_contra! h
    have hh := (pL hp0 2).trans (pR hp.pos (by omega : 2 ≤ d))
    exact h1 ((by decide : 620000 ≤ 6435*17^2).trans (mB ha hh))
  subst d
  have hp1 : p < 122 := by
    by_contra! h
    exact h1 ((by decide : 620000 ≤ 6435*122).trans
      (mB ha (h.trans (lP (by decide : 1 ≠ 0) p))))
  have ht := lT.mp htab.2 p (small_prime hp (by omega) hp1)
  rw [pow_one] at h1 hs1 hc1 g3 ⊢
  have hn1 : ¬ (p < k+2 ∨ 620000 ≤ first i w 1 k 1 * p ∨
      2*(first i w 1 k 1 * p) ≤ fS i w 1 k 1 * ψ p 1) := by omega
  simp only [dF hn1, fO] at ht
  exact grow_bound ((by decide : 495 ≤ 6435*17).trans (mB ha hp0)) hc1 g3 ht

lemma odd_pair (h : ¬ 2 ∣ x*y) : ¬ 2 ∣ x ∧ ¬ 2 ∣ y :=
  ⟨λ hd ↦ h (hd.mul_right y),λ hd ↦ h (hd.mul_left x)⟩

lemma odd_exponent (hp : pN p) (hp0 : 3 ≤ p) (he : 1 ≤ e)
    (h : ¬ 2 ∣ ψ p e) : 2 ≤ e := by
  have ho := oI.mp (hp.odd_of_ne_two (by omega))
  by_contra! hn
  rw [show e = 1 by omega, show ψ p 1 = 1+p by rw [ψ, pow_one]; rfl] at h
  omega

lemma even_total {i w j k b p d q e r f : ℕ}
    (hw : pN w) (hk : pN k) (hp : pN p) (hq : pN q) (hr : pN r)
    (hw0 : 11 ≤ w) (hk0 : 13 ≤ k) (hp0 : 17 ≤ p) (hq0 : 19 ≤ q) (hr0 : 23 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hlt : first i w j k b * p^d * q^e * r^f < 10000000000000) :
    2 ∣ fS i w j k b * ψ p d * ψ q e * ψ r f := by
  by_contra hn
  unfold fS at hn
  obtain ⟨hn,hfr⟩ := odd_pair hn
  obtain ⟨hn,heq⟩ := odd_pair hn
  obtain ⟨hn,hdp⟩ := odd_pair hn
  obtain ⟨hn,hbk⟩ := odd_pair hn
  obtain ⟨hn,hjw⟩ := odd_pair hn
  have hi5 := odd_exponent (by decide : pN 5) (by decide) hi (odd_pair hn).2
  have h5 := pR (by decide : 0 < 5) hi5
  have h11 := (pL hw0 2).trans (pR hw.pos (odd_exponent hw (by omega) hj hjw))
  have h13 := (pL hk0 2).trans (pR hk.pos (odd_exponent hk (by omega) hb hbk))
  have h17 := (pL hp0 2).trans (pR hp.pos (odd_exponent hp (by omega) hd hdp))
  have h19 := (pL hq0 2).trans (pR hq.pos (odd_exponent hq (by omega) he heq))
  have h23 := (pL hr0 2).trans (pR hr.pos (odd_exponent hr (by omega) hf hfr))
  have hl := mB (mB (mB (mB (mB
    (mL 9 h5) h11) h13) h17) h19) h23
  exact absurd (leLt hl hlt) (by decide)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 690000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 5*s+400) (he : 2 ∣ S) (hd : S < 2*C)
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
  have near : 2*C ≤ S+11 := by
    by_contra! hn
    have hz := mR s (show S+11 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have hlt : C < C*s := by
    simpa using ltL (show 1 < s by omega) (show 0 < C by omega)
  have hsub : (pD C) ⊆ (C*s).properDivisors := by
    intro d hm
    obtain ⟨hdv,hlt'⟩ := mP.mp hm
    exact mP.mpr ⟨dvd_trans hdv (dR _ _),by omega⟩
  have hi : ∀ x, 135 ≤ x → x+135+C ≤ S → ∃ U ⊆ (pD C), ∑ d ∈ U, d = x := by
    rw [← h.total]
    exact h.interval
  have shift : ∀ x ∈ (C*s).properDivisors, x ∉ (pD C) →
      x+135 ≤ t → t-x+135+C ≤ S → ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    intro x hx hnot h1 h2
    obtain ⟨U,hu,hu'⟩ := hi (t-x) (by omega) h2
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans hsub), ?_⟩
    rw [sI (λ hmem ↦ hnot (hu hmem)),hu']
    omega
  by_contra hn
  apply hw.2
  have hex : ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    by_cases hsmall : t < 135
    · have hbad : bad w t = false := by
        by_contra! hh
        exact hn (List.contains_iff_mem.mp (show bad w t = true by simpa using hh))
      obtain ⟨U,hu,hu'⟩ := small_rep h.member h.factor h.lower hsmall hbad
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hfit : t+135+C ≤ S
    · obtain ⟨U,hu,hu'⟩ := hi t (by omega) hfit
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hlarge : C+135 ≤ t
    · exact shift C (mP.mpr ⟨dR _ _,hlt⟩)
        Nat.self_notMem_properDivisors hlarge (by omega)
    have hlt' : s < C*s := by
      simpa using ltR (show 1 < C by omega) (show 0 < s by omega)
    exact shift s (mP.mpr ⟨dvd_mul_left _ _,hlt'⟩)
      (λ hm ↦ hnd (mP.mp hm).1) (by omega) (by omega)
  obtain ⟨U,hu,hu'⟩ := hex
  exact ppC (by omega) (by omega) hu (by omega)

lemma more (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

lemma bound (m : ℕ) (h : a ≤ X) (c : X * p^n < 10^21)
    (z : 10^21 ≤ a*m^n := by decide) : p < m := by
  by_contra! u
  exact (not_lt.mpr z) (leLt (mB h (pL u n)) c)

set_option maxHeartbeats 8200000 in
lemma ruled_out
    (hw' : pN w) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : pN k) (hks : 13 ≤ k)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * s^g)))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  obtain ⟨freep, freeq, freer, frees⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) := by
    unfold A first
    and_intros
    all_goals
      repeat' first
        | exact seed_free hw' hw0 (by assumption) (by omega) i j
        | exact ndP (by assumption) (by assumption) (by omega)
        | refine ndM (by assumption) ?_ ?_
  have B₀ : 6435 ≤ A := mB (mB (mL 9
    (lP (by omega : i ≠ 0) 5)) (hw0.trans (lP (by omega : j ≠ 0) w)))
    (hks.trans (lP (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lP (by omega) _
  have hqe : q ≤ q^e := lP (by omega) _
  have hrf : r ≤ r^f := lP (by omega) _
  have hsg : s ≤ s^g := lP (by omega) _
  have hp17 := gapP 15 17 hp
  have hq19 : 19 ≤ q := by omega
  have hr23 := gapP 21 23 hr
  have hs29 := gapP 25 29 hs
  have wp := hp17.trans hpd
  have wq := hq19.trans hqe
  have wr := hr23.trans hrf
  have ws := (show 29 ≤ s by omega).trans hsg
  have hp0 := max_le hp17 hkp
  have hq1 := max_le hq19 hq0
  have L₁ : s^1 ≤ s^g := by simpa using hsg
  have L₂ := more hrf L₁
  have L₃ := more hqe L₂
  have L₄ := more hpd L₃
  have hmin : (max 17 (k+2))^4 ≤ p^d * (q^e * (r^f * s^g)) :=
    (pL hp0 4).trans L₄
  have hbound := leLt (mL (first i w j k b) hmin) hlt
  have hcap5 : sd i w j * k^5 < 10^21 := by
    rw [show sd i w j * k^5 = sd i w j * k * k^4 by ring]
    exact leLt (mB (mL _ (lP
      (by omega : b ≠ 0) k)) (pL (show k ≤ max 17 (k+2) by omega) 4)) hbound
  have htot : σ (A * p^d * q^e * r^f * s^g) =
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g := by
    rw [sMP hs frees,
      sMP hr freer,
      sMP hq freeq,
      sMP hp freep, show A = sd i w j * k^b from rfl,
      sMP hk (seed_free hw' hw0 hk (by omega) i j), seed_sum hw' hw0]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g) <
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g := by
    have hz : (A * p^d * q^e * r^f * s^g).Weird := by
      simpa only [A,mulA] using hw
    have hsum := sdS (show 0 < A * p^d * q^e * r^f * s^g by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g).properDivisors, y := hz.1
    omega
  have hmem := first_choices hw' hw0 hk hp hq hr hs hkw hkp hq0 hr0 hs0 hbig
  have hsharp : ¬ (i = 1 ∧ 37 ≤ w) := by
    rintro ⟨hi1,h37⟩
    have hk41 := gapP 39 41 hk
    have hp43 : 43 ≤ p := by omega
    have hq47 := gapP 45 47 hq
    have hr53 := gapP 49 53 hr
    have hs59 := gapP 55 59 hs
    have t5 : 5 * ψ 5 i ≤ 6 * 5^i := by rw [hi1]; decide
    have tw := lS (gB (by decide : 2 ≤ 37) (by omega : 37 ≤ w) j)
    have tk := lS (gB (by decide : 2 ≤ 41) (by omega : 41 ≤ k) b)
    have tp := lS (gB (by decide : 2 ≤ 43) (by omega : 43 ≤ p) d)
    have tq := lS (gB (by decide : 2 ≤ 47) (by omega : 47 ≤ q) e)
    have tr := lS (gB (by decide : 2 ≤ 53) (by omega : 53 ≤ r) f)
    have ts := lS (gB (by decide : 2 ≤ 59) (by omega : 59 ≤ s) g)
    have hprod := (mB (mB (mB (mB (mB (mB t5 tw) tk) tp) tq) tr) ts)
    have hupper : 377583897600 * (fS i w j k b * ψ p d * ψ q e *
        ψ r f * ψ s g) ≤
        747780917442 * (first i w j k b * p^d * q^e * r^f * s^g) := by
      unfold fS first
      convert mL (9*13) hprod using 1 <;> ring
    unfold A at hbig
    omega
  have hgeo5 : ∀ v, 2 ≤ v → v ≤ k → below (sd i w j) (sS i w j) 5 v = false := by
    intro v hv hvk
    obtain ⟨t,ht,hpos⟩ : ∃ t, 0 < t ∧
        fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g =
        2 * (A * p^d * q^e * r^f * s^g) + t := by
      exact ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
    refine capAdd (cM k b (cM p d (cM q e (cM r f (cL s g hv)))) hvk) ht ?_
    simpa only [A,sd,sS,first,fS,mulA] using hpos
  have hminProd : first i w j k b * (17*19*23*29) < 10^21 := by
    rw [show (17*19*23*29 : ℕ) = 17*(19*(23*29)) by decide]
    exact leLt (mL _ (mB wp
      (mB wq (mB wr ws)))) hlt
  have hsum1 := dfp (show 0 < A by omega)
    (show 1 < p^d * (q^e * (r^f * s^g)) by
      exact ltLe (by decide : 1 < 17^4)
        ((pL hp17 4).trans L₄))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := leLt (mL (first i w j k b)
    (pL (show k ≤ max 17 (k+2) by omega) 4)) hbound
  obtain ⟨hor,hrow⟩ := choose p hsharp hmem hw0 hkw hk hks hi hj hb hcap5 hminProd hsum1 hsize1 hgeo5
  have h0 : Covered w A (fS i w j k b) := by
    rcases hor with ⟨hkg,ht⟩|ht
    · exact extend (start_covered hw' hw0 hmem hi hj hsharp ht) hk
        (seed_free hw' hw0 hk (by omega) i j) hks hkg b
    · exact fourth_covered hw' hw0 hk (by omega) hmem hi hj hsharp ht
  have hdMax : d ≤ 10 := by
    by_contra! hc
    have hz : 17^11 ≤ p^d := (pL (by omega : 17 ≤ p) 11).trans
      (pR hp.pos hc)
    have hn := leLt (mB B₀ (mB hz (mB wq (mB wr ws)))) hlt
    exact absurd hn (by decide)
  have hc4 : A * p^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have heMax : e ≤ 10 := by
    by_contra! hc
    have hz : 19^11 ≤ q^e := (pL (by omega : 19 ≤ q) 11).trans
      (pR hq.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB hz (mB wr ws)))) hlt
    exact absurd hn (by decide)
  have hc3 : A * p^d * q^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g =
      2 * (A * p^d * q^e * r^f * s^g) + t := by
    exact ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have g4 : ∀ v, 2 ≤ v → v ≤ p → below A (fS i w j k b) 4 v = false := by
    intro v hv hvp
    refine capAdd (cM p d (cM q e (cM r f (cL s g hv))) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have g3 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (fS i w j k b * ψ p d) 3 v = false := by
    intro v hv hvq
    refine capAdd (cM q e (cM r f (cL s g hv)) hvq) ht0 ?_
    simpa only [mulA] using hpos
  have B₁ : 109395 ≤ A * p^d := mB B₀ wp
  have hs1 := dfp (show 0 < A * p^d by omega)
    (show 1 < q^e * (r^f * s^g) from ltLe (by decide : 1 < 19^3)
      ((pL hq19 3).trans L₃))
    ((sMP hp freep d).trans (congrArg (· * ψ p d) h0.total))
    (by simpa only [A,mulA] using hdef)
  obtain ⟨hpg,hqg⟩ := early_growth hmem hw0 hk hks hkw hp hp17 hkp hi hj hb hd
    B₀ hsum1 hs1 hc4 hc3 g4 g3
  have h1 := extend h0 hp freep
    (by omega) hpg d
  have h2 := extend h1 hq freeq
    (by omega) hqg e
  have hs2 := dfp (show 0 < A * p^d * q^e from
      mU (by omega) (pow_pos hq.pos _))
    (show 1 < r^f * s^g from ltLe (by decide : 1 < 23*29) (mB wr ws))
    h2.total (by simpa only [A,mulA] using hdef)
  have B₂ : 30000000 ≤ A * p^d * q^e :=
    prefix_mass hw' hk hp hq hw0 hkw hkp hq0 hi hj hb hd he hs2
  have hfMax : f ≤ 9 := by
    by_contra! hc
    have hz : 23^10 ≤ r^f := (pL hr23 10).trans (pR hr.pos hc)
    have hn := leLt (mB B₀ (mB wp
      (mB wq (mB hz ws)))) hlt
    exact absurd hn (by decide)
  have hc2 : A * p^d * q^e * r^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have Mr := bound 5800000 B₂ hc2
  have h3 := extend h2 hr freer
    (by omega) (by omega) f
  have B₃ : 690000000 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hsfree : ¬ s ∣ A * p^d * q^e * r^f := frees
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ holes w,
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g =
        2*(A * p^d * q^e * r^f * s^g)+t := by
    by_cases hfit : 5*s+400 ≤ A * p^d * q^e * r^f
    · have h4 := extend h3 hs hsfree (by omega) hfit g
      obtain ⟨t,ht,hex⟩ := small_gap h4.member h4.lower h4.factor
        (by simpa only [A,mulA] using hw) h4.interval
      exact ⟨t,ht,h4.total.symm.trans hex⟩
    have hlarge : 100000000 ≤ s := by omega
    have hsize : A * p^d * q^e * r^f * s^g < 10^21 := by simpa only [A,mulA] using hlt
    have hg1 : g = 1 := by
      by_contra! hc
      have hz := (pL hlarge 2).trans (pR hs.pos (by omega : 2 ≤ g))
      exact absurd (leLt (mB B₃ hz) hsize) (by decide)
    have hc : A * p^d * q^e * r^f < 10000000000000 := by
      by_contra! h
      exact absurd (leLt (mB h (hlarge.trans hsg)) hsize) (by decide)
    have heven := even_total hw' hk hp hq hr hw0 hks hp17 hq19 hr23 hi hj hb hd he hf hc
    have hs3 := dfp (show 0 < A * p^d * q^e * r^f by omega)
      (show 1 < s^g by omega) h3.total (by simpa only [A,mulA] using hdef)
    subst g
    rw [pow_one] at hbig htot ⊢
    exact last_gap h3 B₃ hsfree (by omega) heven hs3
      (by simpa only [A,mulA,pow_one] using hw) hbig htot
  have ht0 : 0 < t := holes_pos hmem ht
  have wrs := clean_mul (clean_power hr (by omega) f) (clean_power hs (by omega) g)
  have wqrs := clean_mul (clean_power hq (by omega) e) wrs
  have wpqrs := clean_mul (clean_power hp (by omega) d) wqrs
  have hr1 := max_le hr23 hr0
  refine no_row hp hq hp0 hq1 hd he hdMax heMax hrow ht hc4 hc3 g4 g3
    (capAdd (cM r f (cL s g (by omega) (by omega)) hr1) ht0 ?_)
    (cut_false h0 ht0 hmin ?_ wpqrs ?_ ?_ (by simp [extra]))
    (cut_false h1 ht0 ((pL hq1 3).trans L₃) ?_ wqrs ?_ ?_ (by simp [extra]))
    (cut_false h2 ht0 ((pL hr1 2).trans L₂) ?_ wrs ?_ ?_
      (extra_two_false (lo := max 23 (q+2)) hr hs (le_max_left _ _) hr1 (by omega) hf hfMax hg))
  all_goals simp only [A,mulA] at heq ⊢ <;> assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
def PC (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

lemma mPC {n p a : ℕ} :
    (p, a) ∈ PC n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp [PC,eq_comm]

lemma primeCoordinates_pairwise (n : ℕ) :
    (PC n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [PC, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

lemma primeCoordinates_length (n : ℕ) :
    (PC n).length = n.primeFactors.card := by
  simp [PC, Finset.length_sort]

lemma primeCoordinates_prod (hn : n ≠ 0) :
    ((PC n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [PC, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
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
  rcases iC.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

lemma data_of_mem (ho : Odd n) (h7 : ¬ 7 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ PC n) :
    pN x.1 ∧ Odd x.1 ∧ x.1 ≠ 7 ∧ 1 ≤ x.2 := by
  obtain ⟨p,e⟩ := x
  obtain ⟨h,rfl⟩ := mPC.mp hx
  have ⟨a,b,c⟩ := Nat.mem_primeFactors.mp h
  exact ⟨a, ho.of_dvd_nat b, fun e => h7 (e ▸ b), a.factorization_pos_of_dvd c b⟩

end WeirdEightWithFive2

open WeirdEightWithFive2

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,2) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h5m : (5,n.factorization 5) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : PC n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [fC, nnL, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h5m' := (iC.mp h5m).resolve_left (by simp)
  have hm5 := first_of_pairwise hpw1.2 h5m' hpw1.1
  have hy5 : y = 5 := (Prod.mk.inj hm5).1
  subst y
  obtain ⟨hl0,hpw2⟩ := next_pair hpw1.2 oy ol
  obtain ⟨hk0,hpw3⟩ := next_pair hpw2 ol ok
  obtain ⟨hp0,hpw4⟩ := next_pair hpw3 ok op
  obtain ⟨hq0,hpw5⟩ := next_pair hpw4 op oq
  obtain ⟨hr0,hpw6⟩ := next_pair hpw5 oq or
  obtain ⟨hs0,hpw7⟩ := next_pair hpw6 or os
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ z.Prime) l h hl0 nl hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * s^g))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^2 = 9 by decide]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hp0 hq0 hr0 hs0
    hd he hf hg hlt hw hdef
