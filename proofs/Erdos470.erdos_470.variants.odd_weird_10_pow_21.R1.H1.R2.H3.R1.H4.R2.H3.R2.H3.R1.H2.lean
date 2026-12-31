import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1

/-!
Fang, Theorem 1.1. Nine distinct primes with exponent one at 3, divisible by 5 and coprime to 7.

Order the nine prime powers as 3, 5^i, x^j, k^b and five larger powers.
The geometric bounds leave 34 possibilities for (x,k), of which 16 can
arise when 5 occurs only once. In the latter case include also the fifth
prime in the initial product. Short subset sums represent all residues
needed to reach higher powers. Complementation and deficiency extend
the coverage from half of the product to the central interval.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
open Nat renaming not_le → nL, le_mul_of_pos_right → lR, dvd_of_mod_eq_zero → dO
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

namespace SingleThreeFiveNine
variable {w x R k i c j A b P S D m v L n N p T a q B U r V s u d e f g h t : ℕ}

open List renaming nodup_cons → nC
open Nat renaming properDivisors → pD, mod_eq_zero_of_dvd → mD, odd_iff → oI, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
alias dT := decide_eq_true_eq
-- sigmaPE = ψ, totalD = σ, firstSum = fS, primeCoordinates = PC, ValidIvs = IV.
open Nat renaming Prime → pN, le_of_lt_succ → ltS, dvd_of_mem_primeFactors → dP
open Finset renaming sum_insert → sI, sdiff_subset → dS, sum_sdiff → sD

lemma gapP (a b : ℕ) {p : ℕ} (h : pN p) (u : a ≤ p := by omega)
    (v : ∀ n, n < b → a ≤ n → ¬ pN n := by decide +kernel) :
    b ≤ p := by
  by_contra! e
  exact v p e u h

open Bool renaming or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, mul_div_cancel_left → dC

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
  | succ e ih => exact Nat.add_pos_left ih _

lemma ψlb (p e : ℕ) : p ^ e ≤ ψ p e := by
  cases e <;> simp [ψ]

lemma sigmaPE_eq_sum (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [ψ, Finset.sum_range_succ, *]

lemma sdP (hp : pN p) (e : ℕ) :
    σ (p ^ e) = ψ p e := by
  rw [σ, Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

lemma ψn (p e : ℕ) :
    ψ p (e + 1) = 1 + p * ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih =>
    conv_lhs => rw [ψ, ih]
    rw [ψ, Nat.mul_add, ← pow_succ', Nat.add_assoc]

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
  have hsdiff := sD (f := λ d : ℕ => d) hT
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

-- Short divisors of the common factor 3 * 5^min(i,2) * x * k.
def choices : List ℕ := [2145,2805,3135,3795,4785,5115,6105,3315,3705,4485,5655,6045,4845,5865,7395,6555,10725,14025,15675,18975,23925,25575,30525,33825,35475,38775,43725,48675,16575,18525,22425,28275,30225,36075,39975,41925,45825,24225,29325,36975,39525,47175,52275,32775,41325,44175,52725,50025,53475,67425]

def below210 := (List.range 209).map Nat.succ
def short (w : ℕ) := below210.filter (λ d ↦ w % d == 0)

-- Bit b records whether the divisors processed so far can sum to b.
-- The kernel checks the small_table certificate using the resulting list.
def O (w : ℕ) : List ℕ :=
  let bits := (short w).foldl (λ z d ↦ z ||| (z <<< d)) (1 : ℕ)
  below210.filter (λ b ↦ (bits >>> b) % 2 == 0)

def bad (w b : ℕ) : Bool := (O w).contains b

def shf (w b : ℕ) : ℕ :=
  if !bad w (b-1) then 1 else if !bad w (b-2) then 2 else if !bad w (b-3) then 3 else if !bad w (b-4) then 4 else 5

def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (w % d = 0 ∧ d < 1287)) &&
    (List.range 210).all (λ b ↦ if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5)
    else ctB [(b,b)] (ssI (short w)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma small_table : choices.all smallOK = true := by
  apply lT.mpr
  intro w hw
  simp only [choices,iC,nnL,orF] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma small_row (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, w % d = 0 ∧ d < 1287) ∧
    ∀ b < 210, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5)
    else ctB [(b,b)] (ssI (short w))) = true := by
  have hx := lT.mp small_table w hw
  simpa only [smallOK,aT,dT,lT,
    List.mem_range] using hx

lemma shift_ok (hw : w ∈ choices) (b : ℕ) (hb : b < 210) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5 := by
  simpa only [hh, if_true, dT] using (small_row hw).2 b hb

lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : w ∣ B) (hB : 1287 ≤ B)
    (hb : b < 210) (hbad : bad w b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ (pD B) := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dO h0) hP0, by omega⟩
  have h0 : ctB [(b,b)] (ssI (short w)) = true := by
    simpa [hbad] using ht b hb
  exact vct (validIvs_sub hsub (vss _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma half_core (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 6 * q + 419 + A ≤ σ A)
    (h2 : σ A + 420 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 210 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 210) q
  have hml := Nat.mod_lt (t - 210) hq.pos
  obtain ⟨b,hl,hu,hbb⟩ : ∃ b, q*b + 210 ≤ t ∧ t < q*b + 6*q + 210 ∧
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

lemma step (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : w ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 6 * q + 419 + A ≤ σ A)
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
    have hAleB : A ≤ A * q ^ j := lR A hX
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
      have := sD (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1620/1000 -/

lemma grow' (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 6 * q + 419 + A ≤ σ A) (e : ℕ) :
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

lemma grow (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 10 * q + 720 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) :=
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
      exact subsetSumIntervalInsert (by simpa using hx : x ∉ xs.toFinset)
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
  simp only [aT, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact ofT hr⟩
  have hv : ((divsS fs).filter (λ d ↦ decide (d < P))).toFinset ⊆ (pD P) := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := ofT (lT.mp hdv d hd)
    have h5 := ofT (List.mem_filter.mp hd).2
    exact mP.mpr ⟨dO h4, h5⟩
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
  member : w ∈ choices
  factor : w ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1620 * A ≤ 1000 * σ A

lemma extend (h : Covered w A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 10*p+720 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * ψ p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lR _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma small_gap (hc : w ∈ choices) (hn : 1287 ≤ n) (hd : w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ O w, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 210 with h | h
    · apply small_rep hc hd hn h
      by_contra he
      have hb : e ∈ O w := List.contains_iff_mem.mp (show bad w e = true by simpa using he)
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

lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : sc f n = true) {i : ℕ} (hi : i < n) :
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
  lo != 0 && decide (R < T) && ((decide (R < (R/(T-R))^3) && badSquare R T) ||
    (decide (cap < 400) &&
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
  decide (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) || t % g != 0 || (decide (n ≤ if lo = 0 then 128 else if 10^21/A < (S/(2*A-S))^3 then 4608 else 10) && (2*A*w % S == g % S) &&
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

lemma clP (hp : pN p) (h : 17 ≤ p) (i : ℕ) :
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
    have hm : 4 ∣ S*T := (dO hm4).mul_right T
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

def first (x k i j b : ℕ) := 3 * 5^i * x^j * k^b
def fS (x k i j b : ℕ) := 4 * ψ 5 i * ψ x j * ψ k b
def trial4 (x k i j b : ℕ) :=
  baseOK (first x k i j b) (fS x k i j b) [(3,1),(5,i),(x,j),(k,b)]
def trial5 (x k i j b p d : ℕ) :=
  baseOK (first x k i j b*p^d) (fS x k i j b*ψ p d) [(3,1),(5,i),(x,j),(k,b),(p,d)]

def tag (x k i : ℕ) := if i = 1 then 15*x*k else 75*x*k
def pairs : List (ℕ × ℕ) := [(11, 13),(11, 17),(11, 19),(11, 23),(11, 29),(11, 31),(11, 37),(11, 41),(11, 43),(11, 47),(11, 53),(11, 59),(13, 17),(13, 19),(13, 23),(13, 29),(13, 31),(13, 37),(13, 41),(13, 43),(13, 47),(17, 19),(17, 23),(17, 29),(17, 31),(17, 37),(17, 41),(19, 23),(19, 29),(19, 31),(19, 37),(23, 29),(23, 31),(29, 31)]
def singles : List (ℕ × ℕ) := [(11, 13),(11, 17),(11, 19),(11, 23),(11, 29),(11, 31),(11, 37),(13, 17),(13, 19),(13, 23),(13, 29),(13, 31),(17, 19),(17, 23),(17, 29),(19, 23)]
def fifths : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
def fits (x k p : ℕ) := decide (k < p ∧ 30*(x-1)*(k-1)*(p-1)^5 < 24*x*k*p^5)

def following (k : ℕ) : ℕ :=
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

def tailSize (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  let v := following s
  p*q*r*s*v

def tailDen (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  let v := following s
  (p-1)*(q-1)*(r-1)*(s-1)*(v-1)

def prune (A S k : ℕ) : Bool :=
  decide (10^21 ≤ A * tailSize k ∨ 2*A ≤ S ∨ S * tailSize k ≤ 2*A*tailDen k)

-- Divisors of the part of w coprime to q supply short representatives
-- of the residue classes that we need when increasing an exponent.
def smallPart (w q : ℕ) :=
  if q = 5 then w/25 else if w % q = 0 then w/q else w

def digits (w q : ℕ) := (short w).filter (λ d ↦ smallPart w q % d == 0)

def complete (w q : ℕ) : Bool :=
  let D := digits w q
  let K := smallPart w q
  decide (0 < K ∧ K ∣ w ∧ ¬q ∣ K ∧ D.Nodup) &&
    sc (λ r ↦ (List.range 7).any (λ j ↦
      let a := r+j*q
      decide (a ≤ 113) && a % q == r && ctB [(a,a)] (ssI D))) q

def Half (w R A : ℕ) : Prop := 10000 ≤ A ∧ 2*(210*R+113) ≤ A ∧ w ∣ A ∧
  ∀ t, 210 ≤ t → 2*t ≤ A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

lemma half_mul (hc : complete w q = true)
    (hq : pN q) (hR : q ≤ R) (h : Half w R A) : Half w R (q*A) := by
  obtain ⟨ha,hbound,hw,hi⟩ := h
  have hl := Nat.le_mul_of_pos_left A hq.pos
  refine ⟨ha.trans hl,hbound.trans hl,hw.mul_left _,?_⟩
  intro t ht hhi
  by_cases ht' : 2*t ≤ A
  · obtain ⟨U,hu,hz⟩ := hi t ht ht'
    refine ⟨U,?_,hz⟩
    intro d hd
    obtain ⟨hdv,hle⟩ := mP.mp (hu hd)
    exact mP.mpr ⟨hdv.mul_left _,by omega⟩
  simp only [complete,aT,dT] at hc
  obtain ⟨⟨hpos,hfactor,hnd,hn⟩,hr⟩ := hc
  obtain ⟨j,_,hgood⟩ := List.any_eq_true.mp (scan_ok hr (Nat.mod_lt t hq.pos))
  let a := t % q + j*q
  change (decide (a ≤ 113) && a % q == t%q && ctB [(a,a)] (ssI (digits w q))) = true at hgood
  simp only [aT,dT,beq_iff_eq] at hgood
  have ham := hgood.1.1
  have hd : (digits w q).toFinset ⊆ (smallPart w q).divisors := by
    intro d hm
    have hx := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
    exact Nat.mem_divisors.mpr ⟨dO (eq_of_beq hx),by omega⟩
  obtain ⟨U,hu,hs⟩ := vct
    (validIvs_sub hd (vss _ hn)) hgood.2 _ (List.mem_singleton_self _) a le_rfl le_rfl
  have hdv : q ∣ t-a := dO (by
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod t q
    rw [hgood.1.2] at h1
    have he : t-a = q*(t/q-a/q) := by rw [Nat.mul_sub]; omega
    rw [he,Nat.mul_mod_right])
  obtain ⟨b,hb⟩ := hdv
  have hb' : a+q*b = t := by omega
  have hlo : 210 ≤ b := by
    by_contra! hn'
    have hz := mB hR (by omega : b ≤ 209)
    rw [mul_comm R 209] at hz
    omega
  have htop : 2*b ≤ A := Nat.le_of_mul_le_mul_left (by
    rw [← mulA,mul_comm q 2,mulA]
    omega) hq.pos
  obtain ⟨V,hv,hs'⟩ := hi b hlo htop
  obtain ⟨T,huv,hsum⟩ := combine hq hnd (dvd_trans hfactor hw) (by omega) hu hv
  exact ⟨T,huv,by rwa [hsum,hs,hs']⟩

lemma half_pow (hc : complete w q = true)
    (hq : pN q) (hR : q ≤ R) (h : Half w R A) (i : ℕ) : Half w R (A*q^i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ,← mulA,mul_comm _ q]
    exact half_mul hc hq hR ih

lemma pp_of_half (h : Half w R A) (hd : S < 2*A)
    (hs : σ A = S) : PP A := by
  obtain ⟨ha,_,_,hi⟩ := h
  have hb := sdS (show 0 < A by omega)
  intro t ht hu
  by_cases hlow : 2*t ≤ A
  · exact hi t ht hlow
  obtain ⟨U,hu',hz⟩ := hi (S-A-t) (by omega) (by omega)
  refine ⟨(pD A) \ U,dS,?_⟩
  have := sD (f := λ d : ℕ => d) hu'
  omega

-- Embedding all divisors by scaling transfers the ratio lower bound
-- from the seed to any multiple, including repeated prime factors.
lemma transfer {D A : ℕ} (h : D ∣ A) (ha : 0 < A)
    (hr : 1620*D ≤ 1000*σ D) :
    1620*A ≤ 1000*σ A := by
  obtain ⟨m,rfl⟩ := h
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at ha)
  have hs : D.divisors.image (λ x ↦ x*m) ⊆ (D*m).divisors := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hv).1 (dvd_refl m),ha.ne'⟩
  have he := Finset.sum_le_sum_of_subset (f := λ t : ℕ => t) hs
  rw [Finset.sum_image (λ x _ y _ h ↦ Nat.eq_of_mul_eq_mul_right hm h),← Finset.sum_mul] at he
  calc
    _ = 1620*D*m := by ring
    _ ≤ (1000*σ D)*m := mR m hr
    _ ≤ _ := by rw [mulA]; exact mL _ he

-- With two copies of 5 the four smallest prime powers suffice.
-- Otherwise include the fifth prime once before extending the interval.
def startSquare (x k : ℕ) : Bool :=
  let w := 75*x*k
  decide (10000 ≤ w ∧ 2*(210*k+113) ≤ w) &&
    complete w 5 && complete w x && complete w k && trial4 x k 2 1 1

def startSingle (x k : ℕ) : Bool :=
  let w := 15*x*k
  complete w x && complete w k &&
    fifths.all (λ p ↦ !fits x k p || (complete w p && trial5 x k 1 1 1 p 1))

def singleLimit (x k : ℕ) : Bool :=
  decide (2*(3*5*(x-1)*(k-1))*tailDen k < 24*x*k*tailSize k)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
lemma startSquare_ok (hm : (x,k) ∈ pairs) : startSquare x k = true := by
  simp only [pairs,iC,nnL,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
lemma startSingle_ok (hm : (x,k) ∈ singles) : startSingle x k = true := by
  simp only [singles,iC,nnL,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals decide +kernel

lemma first_free (hx : pN x) (hk : pN k)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hp : pN p) (hl : k < p) (i j b : ℕ) :
    ¬ p ∣ first x k i j b :=
  ndM hp (ndM hp (ndM hp
    (λ hm ↦ absurd (leD (by decide : 0 < 3) hm) (by omega))
    (ndP hp (by decide : pN 5)))
    (ndP hp hx)) (ndP hp hk)

lemma first_sum (hx : pN x) (hk : pN k)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (i j b : ℕ) :
    σ (first x k i j b) = fS x k i j b := by
  have h5 : pN 5 := by decide
  have hsmall (p : ℕ) (hp : 5 ≤ p) : ¬ p ∣ 3 :=
    λ hm ↦ absurd (leD (by decide : 0 < 3) hm) (by omega)
  have hn : ¬ x ∣ 3*5^i := ndM hx (hsmall x (by omega)) (ndP hx h5)
  have hn' : ¬ k ∣ 3*5^i*x^j :=
    ndM hk (ndM hk (hsmall k (by omega)) (ndP hk h5))
      (ndP hk hx)
  have h3 : σ (3:ℕ) = 4 := by
    simpa only [pow_one,show ψ 3 1 = 4 by decide] using sdP (by decide : pN 3) 1
  rw [first,fS,sMP hk hn' b,sMP hx hn j,
    sMP h5 (hsmall 5 le_rfl) i,h3]

lemma first_min (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) : 2145 ≤ first x k i j b :=
  mB (mB (mB (le_refl 3)
    (lP (by omega : i ≠ 0) 5)) (hx0.trans (lP (by omega : j ≠ 0) x)))
    ((by omega : 13 ≤ k).trans (lP (by omega : b ≠ 0) k))

lemma to_half {D R w S : ℕ} {fs : List (ℕ × ℕ)}
    (ha : 10000 ≤ D) (hb : 2*(210*R+113) ≤ D) (hw : w ∣ D)
    (hs : σ D = S) (ht : baseOK D S fs = true) :
    Half w R D ∧ 1620*D ≤ 1000*σ D := by
  obtain ⟨hi,hr⟩ := pp_of_baseOK hs ht
  exact ⟨⟨ha,hb,hw,λ t ht' hl ↦ hi t ht' (by omega)⟩,hr⟩

lemma from_half (hm : w ∈ choices) (hh : Half w R A)
    (hd : S < 2*A) (hs : σ A = S)
    (hv : D ∣ A) (hr : 1620*D ≤ 1000*σ D) :
    Covered w A S :=
  ⟨(by decide : 1287 ≤ 10000).trans hh.1,hm,hh.2.2.1,hs,pp_of_half hh hd hs,
   transfer hv (ltLe (by decide : 0 < 10000) hh.1) hr⟩

set_option maxHeartbeats 1800000 in
lemma square_covered
    (hm : 75*x*k ∈ choices) (hx : pN x) (hk : pN k)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hd : fS x k i j b < 2*first x k i j b)
    (ht : startSquare x k = true) :
    Covered (75*x*k) (first x k i j b) (fS x k i j b) := by
  simp only [startSquare,aT,dT] at ht
  obtain ⟨⟨⟨⟨⟨ha,hsize⟩,c5⟩,cx⟩,ck⟩,hz⟩ := ht
  have he : first x k 2 1 1 = 75*x*k := by unfold first; ring
  obtain ⟨h,hr⟩ := to_half (D := first x k 2 1 1) (w := 75*x*k) (R := k)
    (by rwa [he]) (by rwa [he]) (by rw [he]) (first_sum hx hk hx0 hk0 2 1 1) hz
  have hh := half_pow ck hk le_rfl (half_pow cx hx (by omega)
    (half_pow c5 (by decide : pN 5) (by omega) h (i-2)) (j-1)) (b-1)
  have heq : first x k 2 1 1 * 5^(i-2) * x^(j-1) * k^(b-1) = first x k i j b := by
    calc
      _ = 3 * 5^(2+(i-2)) * x^(1+(j-1)) * k^(1+(b-1)) := by
        unfold first
        simp only [pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,Nat.add_sub_of_le hb]; rfl
  rw [heq] at hh
  exact from_half hm hh hd (first_sum hx hk hx0 hk0 i j b)
    (by rw [he]; exact hh.2.2.1) hr

set_option maxHeartbeats 2200000 in
lemma single_covered
    (hm : 15*x*k ∈ choices) (hx : pN x) (hk : pN k) (hp : pN p)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hp0 : k+2 ≤ p) (hp17 : 17 ≤ p)
    (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hp1 : p ∈ fifths) (hp2 : fits x k p = true)
    (hdef : fS x k 1 j b*ψ p d < 2*(first x k 1 j b*p^d))
    (ht : startSingle x k = true) :
    Covered (15*x*k) (first x k 1 j b*p^d) (fS x k 1 j b*ψ p d) := by
  simp only [startSingle,aT] at ht
  obtain ⟨⟨cx,ck⟩,hs⟩ := ht
  have hv := lT.mp hs p hp1
  simp only [hp2,Bool.not_true,fO,aT] at hv
  obtain ⟨cp,hz⟩ := hv
  have htot (l m n : ℕ) : σ (first x k 1 l m*p^n) =
      fS x k 1 l m*ψ p n := by
    rw [sMP hp (first_free hx hk hx0 hk0 hp (by omega) 1 l m) n,
      first_sum hx hk hx0 hk0]
  have hbase : first x k 1 1 1 * p^1 = 15*x*k*p := by unfold first; ring
  have hlo := mR p (first_min (i := 1) (j := 1) (b := 1)
    hx0 hk0 le_rfl le_rfl le_rfl)
  obtain ⟨h,hr⟩ := to_half (D := first x k 1 1 1*p^1) (w := 15*x*k) (R := p)
    (by rw [pow_one]; omega) (by rw [pow_one]; omega)
    (by rw [hbase]; exact dR _ _) (htot 1 1 1) hz
  have hh := half_pow cp hp le_rfl (half_pow ck hk (by omega)
    (half_pow cx hx (by omega) h (j-1)) (b-1)) (d-1)
  have heq : first x k 1 1 1 * p^1 * x^(j-1) * k^(b-1) * p^(d-1) = first x k 1 j b*p^d := by
    calc
      _ = 3 * 5^1 * x^(1+(j-1)) * k^(1+(b-1)) * p^(1+(d-1)) := by
        unfold first
        simp only [pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hj,Nat.add_sub_of_le hb,Nat.add_sub_of_le hd]; rfl
  have hdiv : first x k 1 1 1*p^1 ∣ first x k 1 j b*p^d := by
    rw [← heq]
    exact ((dR _ _).mul_right _).mul_right _
  rw [heq] at hh
  exact from_half hm hh hdef (htot j b d) hdiv hr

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
  let cap := max 2 (seek A S m 14 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && sc (λ j ↦
    let p := l+2*j
    gN wheel p != 1 || (decide (128 ≤ p) && gN wide p != 1) ||
      outside A S m p ||
      sc (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else if 10^21 ≤ A * p^(m+2) then 2 else if 10^21 ≤ A * p^(m+3) then 3 else 10)) ((cap+1-l)/2)

def finalTest (t r A S : ℕ) : Bool :=
  let D := 2*A-S
  let l := max (r+2) ((S-t)/D)
  decide (2*A ≤ S) || sc (λ i ↦
    let s := l+i
    (S-t) % s != 0 || sc (λ j ↦ decide (10^21 ≤ A*s^(j+1) ∨ S*ψ s (j+1) ≠ 2*A*s^(j+1)+t)) 8)
    (2*A/D+1-l)

def afterR (t r A S : ℕ) : Bool :=
  let l := max 29 (r+2)
  bl A S 2 l || cut A S t 2 l || expand A S 2 l (finalTest t)

def afterQ (z c p t q A S : ℕ) : Bool :=
  let l := max 23 (q+2)
  (q/2+3*p) % c != z || cut A S t 3 l || expand A S 3 l (afterR t)

def afterP (z c t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  cut A S t 4 l || expand A S 4 l (afterQ z c p t)

def row (x k i z c A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (O (tag x k i)).all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP z c t))

def part (x k i c z : ℕ) : Bool :=
  sc (λ j ↦ sc (λ b ↦
    let A := first x k i (j+1) (b+1)
    let S := fS x k i (j+1) (b+1)
    prune A S k || row x k i z c A S) 10) 11

-- Divide the longer searches by the residue of q/2 + 3*p.
def groups (x k i : ℕ) : ℕ :=
  (if x = 13 ∧ k = 19 ∧ i = 1 then 16 else
   if x = 11 ∧ k = 13 ∧ i = 2 then 10 else
   if x = 17 ∧ k = 19 ∧ i = 1 then 6 else
   if x = 13 ∧ k = 23 ∧ i = 1 then 4 else
   if x = 13 ∧ k = 17 ∧ i = 2 then 2 else
   if x = 11 ∧ k = 17 ∧ i = 2 then 2 else
   if x = 17 ∧ k = 23 ∧ i = 1 then 1 else
   0) + 1

def chunk (x k i : ℕ) : Bool :=
  sc (part x k i (groups x k i)) (groups x k i)

def sbK (x k : ℕ) := sc (λ i ↦ chunk x k (i+1)) 16

-- The individual tables below are closed reductions checked by the kernel.
-- None depend on evaluated or externally computed values.

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_11_13_2 : chunk 11 13 2 = true := by
  unfold chunk
  rw [show groups 11 13 2 = 11 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_11_13 : sbK 11 13 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_11_13_2, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_11_17_2 : chunk 11 17 2 = true := by
  unfold chunk
  rw [show groups 11 17 2 = 3 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_11_17 : sbK 11 17 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_11_17_2, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma group0 :
    sbK 11 19 = true ∧
    sbK 11 23 = true ∧
    sbK 11 29 = true ∧
    sbK 11 31 = true ∧
    sbK 11 37 = true := by
  and_intros
  all_goals
    simp only [sbK, sc, aT]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma group1 :
    sbK 11 41 = true ∧
    sbK 11 43 = true ∧
    sbK 11 47 = true ∧
    sbK 11 53 = true ∧
    sbK 11 59 = true := by
  and_intros
  all_goals
    simp only [sbK, sc, aT]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_13_17_2 : chunk 13 17 2 = true := by
  unfold chunk
  rw [show groups 13 17 2 = 3 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_13_17 : sbK 13 17 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_13_17_2, ?_, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_13_19_1 : chunk 13 19 1 = true := by
  unfold chunk
  rw [show groups 13 19 1 = 17 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_13_19 : sbK 13 19 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_13_19_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_13_23_1 : chunk 13 23 1 = true := by
  unfold chunk
  rw [show groups 13 23 1 = 5 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_13_23 : sbK 13 23 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_13_23_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma group2 :
    sbK 13 29 = true ∧
    sbK 13 31 = true ∧
    sbK 13 37 = true ∧
    sbK 13 41 = true ∧
    sbK 13 43 = true ∧
    sbK 13 47 = true := by
  and_intros
  all_goals
    simp only [sbK, sc, aT]
    and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_17_19_1 : chunk 17 19 1 = true := by
  unfold chunk
  rw [show groups 17 19 1 = 7 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_17_19 : sbK 17 19 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_17_19_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma chunk_17_23_1 : chunk 17 23 1 = true := by
  unfold chunk
  rw [show groups 17 23 1 = 2 by decide]
  simp only [sc,aT]
  and_intros <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_17_23 : sbK 17 23 = true := by
  unfold sbK
  simp only [sc,aT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chunk_17_23_1, True.intro⟩ <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
lemma searchBlock_ok (hm : (x,k) ∈ pairs) : sbK x k = true := by
  simp only [pairs,iC,nnL,orF,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact searchBlock_11_13
  · exact searchBlock_11_17
  · exact group0.1
  · exact group0.2.1
  · exact group0.2.2.1
  · exact group0.2.2.2.1
  · exact group0.2.2.2.2
  · exact group1.1
  · exact group1.2.1
  · exact group1.2.2.1
  · exact group1.2.2.2.1
  · exact group1.2.2.2.2
  · exact searchBlock_13_17
  · exact searchBlock_13_19
  · exact searchBlock_13_23
  · exact group2.1
  · exact group2.2.1
  · exact group2.2.2.1
  · exact group2.2.2.2.1
  · exact group2.2.2.2.2.1
  · exact group2.2.2.2.2.2
  · exact searchBlock_17_19
  · exact searchBlock_17_23
  all_goals
    simp only [sbK, sc, aT]
    and_intros <;> decide +kernel

lemma dfp {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : σ A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dR _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  omega

lemma cut_false {A S t R T m p : ℕ}
    (hl : 1287 ≤ A) (hsum : σ A = S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 1287) hl
  have hdef := dfp hp hR hsum hd
  have hsplit := sdS hp
  rw [hsum] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := leLt (mL A hpow) hc
  simp only [cut, dF (nL.mpr hsm), dF (nL.mpr hdef), hn,
    orB]

lemma gB {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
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
  have hn : (decide (R < (R/(T-R))^3) && badSquare R T) = false := by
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
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 17 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 10)
    (hnext : S * ψ p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * ψ p e) = true := by
  let cap := max 2 (seek A S m 14 2 32768)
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
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else if 10^21 ≤ A * p^(m+2) then 2 else if 10^21 ≤ A * p^(m+3) then 3 else 10 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+2 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+3 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [sC he] at hd

-- Lower bounds for consecutive prime factors. Past 97 it suffices
-- to keep using 97, which still gives a valid upper bound on the ratio.
set_option maxHeartbeats 3000000 in
set_option maxHeartbeats 900000 in
lemma following_bounds (k : ℕ) : 17 ≤ following k ∧ following k ≤ 97 := by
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
lemma following_ok (hp : pN p) (hp0 : 17 ≤ p) (hl : k < p) :
    following k ≤ p := by
  by_cases h : p < 97
  · exact (by decide +kernel :
      ∀ p, p < 97 → 17 ≤ p → pN p → ∀ k, k < p → following k ≤ p) p h hp0 hp k hl
  exact (following_bounds k).2.trans (by omega)

set_option maxHeartbeats 2300000 in
lemma fourth_lt
    (hx0 : 11 ≤ x) (_hk0 : x+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) < fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) : k < 71 := by
  by_contra! hz
  have t3 : 3*4 ≤ 4*3 := by decide
  have t5 := lS (gB (by omega : 2 ≤ 5) (by omega : 5 ≤ 5) i)
  have tx := lS (gB (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := lS (gB (by omega : 2 ≤ 71) (by omega : 71 ≤ k) b)
  have tp := lS (gB (by omega : 2 ≤ 71) (by omega : 71 ≤ p) d)
  have tq := lS (gB (by omega : 2 ≤ 71) (by omega : 71 ≤ q) e)
  have tr := lS (gB (by omega : 2 ≤ 71) (by omega : 71 ≤ r) f)
  have ts := lS (gB (by omega : 2 ≤ 71) (by omega : 71 ≤ s) g)
  have tu := lS (gB (by omega : 2 ≤ 71) (by omega : 71 ≤ u) h)
  have hprod := (mB (mB (mB (mB (mB (mB (mB (mB t3 t5) tx) tk) tp) tq) tr) ts) tu)
  have hupper : 14117880000000 * (fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) ≤
      28182062462620 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold fS first
    convert hprod using 1 <;> ring
  omega

set_option maxHeartbeats 2300000 in
lemma fifth_lt
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (_hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) < fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) : p < 800 := by
  by_contra! hz
  have t3 : 3*4 ≤ 4*3 := by decide
  have t5 := lS (gB (by omega : 2 ≤ 5) (by omega : 5 ≤ 5) i)
  have tx := lS (gB (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := lS (gB (by omega : 2 ≤ 13) (by omega : 13 ≤ k) b)
  have tp := lS (gB (by omega : 2 ≤ 800) (by omega : 800 ≤ p) d)
  have tq := lS (gB (by omega : 2 ≤ 800) (by omega : 800 ≤ q) e)
  have tr := lS (gB (by omega : 2 ≤ 800) (by omega : 800 ≤ r) f)
  have ts := lS (gB (by omega : 2 ≤ 800) (by omega : 800 ≤ s) g)
  have tu := lS (gB (by omega : 2 ≤ 800) (by omega : 800 ≤ u) h)
  have hprod := (mB (mB (mB (mB (mB (mB (mB (mB t3 t5) tx) tk) tp) tq) tr) ts) tu)
  have hupper : 468917443589758560 * (fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) ≤
      937164800000000000 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold fS first
    convert hprod using 1 <;> ring
  omega

set_option maxHeartbeats 2300000 in
lemma single_lt
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (_hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k 1 j b * p^d * q^e * r^f * s^g * u^h) < fS x k 1 j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) : p < 107 := by
  by_contra! hz
  have t3 : 15*(4*ψ 5 1) ≤ 24*(3*5^1) := by decide
  have tx := lS (gB (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := lS (gB (by omega : 2 ≤ 13) (by omega : 13 ≤ k) b)
  have tp := lS (gB (by omega : 2 ≤ 107) (by omega : 107 ≤ p) d)
  have tq := lS (gB (by omega : 2 ≤ 107) (by omega : 107 ≤ q) e)
  have tr := lS (gB (by omega : 2 ≤ 107) (by omega : 107 ≤ r) f)
  have ts := lS (gB (by omega : 2 ≤ 107) (by omega : 107 ≤ s) g)
  have tu := lS (gB (by omega : 2 ≤ 107) (by omega : 107 ≤ u) h)
  have hprod := (mB (mB (mB (mB (mB (mB (mB t3 tx) tk) tp) tq) tr) ts) tu)
  have hupper : 24088060396800 * (fS x k 1 j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) ≤
      48135575397624 * (first x k 1 j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold fS first
    convert hprod using 1 <;> ring
  omega

def midPrimes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

lemma mid_prime (hp : pN p) (hl : 11 ≤ p) (hu : p < 71) : p ∈ midPrimes :=
  (by decide +kernel : ∀ q, q < 71 → 11 ≤ q → pN q → q ∈ midPrimes) p hu hl hp

lemma fifth_prime (hp : pN p) (hl : 17 ≤ p) (hu : p < 107) : p ∈ fifths :=
  (by decide +kernel : ∀ q, q < 107 → 17 ≤ q → pN q → q ∈ fifths) p hu hl hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
lemma selected (hx : pN x) (hk : pN k)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hu : k < 71)
    (h : 2*(3*4*(x-1)*(k-1))*tailDen k < 4*5*x*k*tailSize k) :
    (x,k) ∈ pairs ∧ 75*x*k ∈ choices := by
  have htable : ∀ x ∈ midPrimes, ∀ k ∈ midPrimes,
      x+2 ≤ k → 2*(3*4*(x-1)*(k-1))*tailDen k < 4*5*x*k*tailSize k →
      (x,k) ∈ pairs ∧ 75*x*k ∈ choices := by decide +kernel
  exact htable x (mid_prime hx hx0 (by omega)) k (mid_prime hk (by omega) hu) hk0 h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma single_pair (hm : (x,k) ∈ pairs) (hl : singleLimit x k = true) :
    (x,k) ∈ singles ∧ 15*x*k ∈ choices := by
  have h : ∀ z ∈ pairs, singleLimit z.1 z.2 = true → z ∈ singles ∧ 15*z.1*z.2 ∈ choices := by decide +kernel
  exact h _ hm hl

set_option maxHeartbeats 1800000 in
lemma tail_bounds
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hp17 : 17 ≤ p) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) :
    0 < tailDen k ∧ tailSize k ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) ∧
    tailDen k * (ψ p d * (ψ q e * (ψ r f * (ψ s g * ψ u h)))) ≤ tailSize k * (p^d * (q^e * (r^f * (s^g * u^h)))) := by
  let vp := following k
  have lp : 17 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have dp : 0 < vp-1 := by omega
  have ap : vp ≤ p^d := up.trans (lP (by omega : d ≠ 0) _)
  let vq := following vp
  have lq : 17 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have dq : 0 < vq-1 := by omega
  have aq : vq ≤ q^e := uq.trans (lP (by omega : e ≠ 0) _)
  let vr := following vq
  have lr : 17 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have dr : 0 < vr-1 := by omega
  have ar : vr ≤ r^f := ur.trans (lP (by omega : f ≠ 0) _)
  let vs := following vr
  have ls : 17 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have ds : 0 < vs-1 := by omega
  have as : vs ≤ s^g := us.trans (lP (by omega : g ≠ 0) _)
  let vu := following vs
  have lu : 17 ≤ vu := (following_bounds _).1
  have uu : vu ≤ u := following_ok hu (by omega) (by omega)
  have du : 0 < vu-1 := by omega
  have au : vu ≤ u^h := uu.trans (lP (by omega : h ≠ 0) _)
  have tp := lS (gB (by omega : 2 ≤ vp) (by omega : vp ≤ p) d)
  have tq := lS (gB (by omega : 2 ≤ vq) (by omega : vq ≤ q) e)
  have tr := lS (gB (by omega : 2 ≤ vr) (by omega : vr ≤ r) f)
  have ts := lS (gB (by omega : 2 ≤ vs) (by omega : vs ≤ s) g)
  have tu := lS (gB (by omega : 2 ≤ vu) (by omega : vu ≤ u) h)
  change 0 < (vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1) ∧ vp*vq*vr*vs*vu ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) ∧
    (vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1) * (ψ p d * (ψ q e * (ψ r f * (ψ s g * ψ u h)))) ≤ vp*vq*vr*vs*vu * (p^d * (q^e * (r^f * (s^g * u^h))))
  refine ⟨by positivity,?_,?_⟩
  · convert (mB (mB (mB (mB ap aq) ar) as) au) using 1
    ring
  · convert (mB (mB (mB (mB tp tq) tr) ts) tu) using 1 <;> ring

lemma usable_tail {A S k T U : ℕ}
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

lemma large_ratio (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (h : 2*first x k i j b*tailDen k < fS x k i j b*tailSize k) :
    2*(3*4*(x-1)*(k-1))*tailDen k < 4*5*x*k*tailSize k := by
  have t3 : 3*4 ≤ 4*3 := by decide
  have t5 := lS (gB (by omega : 2 ≤ 5) (by omega : 5 ≤ 5) i)
  have tx := lS (gB (by omega : 2 ≤ x) (by omega : x ≤ x) j)
  have tk := lS (gB (by omega : 2 ≤ k) (by omega : k ≤ k) b)
  have ht : 3*4*(x-1)*(k-1)*fS x k i j b ≤ 4*5*x*k*first x k i j b := by
    unfold fS first
    convert (mB (mB (mB t3 t5) tx) tk) using 1 <;> ring
  have hh : 2*(3*4*(x-1)*(k-1))*tailDen k*first x k i j b <
      4*5*x*k*tailSize k*first x k i j b := by
    calc
      _ = 3*4*(x-1)*(k-1)*(2*first x k i j b*tailDen k) := by ring
      _ < 3*4*(x-1)*(k-1)*(fS x k i j b*tailSize k) := by
        apply ltL h
        exact mU (mU (by decide) (by omega)) (by omega)
      _ ≤ _ := by convert mR (tailSize k) ht using 1 <;> ring
  exact ltM hh

lemma single_ratio (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (h : 2*first x k 1 j b*D < fS x k 1 j b*P) :
    2*(3*5*(x-1)*(k-1))*D < 24*x*k*P := by
  have t3 : 15*(4*ψ 5 1) ≤ 24*(3*5^1) := by decide
  have tx := lS (gB (by omega : 2 ≤ x) le_rfl j)
  have tk := lS (gB (by omega : 2 ≤ k) le_rfl b)
  have ht : 3*5*(x-1)*(k-1)*fS x k 1 j b ≤ 24*x*k*first x k 1 j b := by
    unfold fS first
    convert mB (mB t3 tx) tk using 1 <;> ring
  have hh : 2*(3*5*(x-1)*(k-1))*D*first x k 1 j b < 24*x*k*P*first x k 1 j b := by
    calc
      _ = 3*5*(x-1)*(k-1)*(2*first x k 1 j b*D) := by ring
      _ < 3*5*(x-1)*(k-1)*(fS x k 1 j b*P) := by
        apply ltL h
        exact mU (mU (by decide) (by omega)) (by omega)
      _ ≤ _ := by convert mR P ht using 1 <;> ring
  exact ltM hh

lemma holes_pos (ht : t ∈ O w) : 0 < t := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
  exact Nat.succ_pos x

set_option maxHeartbeats 2200000 in
lemma choose (p q : ℕ)
    (ss : sbK x k = true)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : first x k i j b * (17*(19*(23*(29*31)))) < 10^21)
    (hpr : prune (first x k i j b) (fS x k i j b) k = false) :
    row x k i ((q/2+3*p) % groups x k i) (groups x k i) (first x k i j b) (fS x k i j b) = true := by
  have h5 := lP (by omega : i ≠ 0) 5
  have hX := hx0.trans (lP (by omega : j ≠ 0) x)
  have hK := (show 13 ≤ k by omega).trans (lP (by omega : b ≠ 0) k)
  have hi1 : i ≤ 16 := by
    by_contra! h
    have hz := (pL (show 5 ≤ 5 by omega) 17).trans
      (pR (by omega) h)
    have hlow := mR (17*(19*(23*(29*31)))) (mB (mB (mB (le_refl 3) hz) hX) hK)
    exact absurd (leLt hlow hp) (by decide)
  have hj1 : j ≤ 11 := by
    by_contra! h
    have hz := (pL (show 11 ≤ x by omega) 12).trans
      (pR (by omega) h)
    have hlow := mR (17*(19*(23*(29*31)))) (mB (mB (mB (le_refl 3) h5) hz) hK)
    exact absurd (leLt hlow hp) (by decide)
  have hb1 : b ≤ 10 := by
    by_contra! h
    have hz := (pL (show 13 ≤ k by omega) 11).trans
      (pR (by omega) h)
    have hlow := mR (17*(19*(23*(29*31)))) (mB (mB (mB (le_refl 3) h5) hX) hz)
    exact absurd (leLt hlow hp) (by decide)
  have hts := scan_ok ss (i := i-1) (by omega)
  rw [sC hi] at hts
  have hh := scan_ok hts (i := (q/2+3*p) % groups x k i) (Nat.mod_lt _ (Nat.succ_pos _))
  have hs := scan_ok (scan_ok hh (i := j-1) (by omega)) (i := b-1) (by omega)
  simpa only [sC hj,sC hb,hpr,fO] using hs

set_option maxHeartbeats 2700000 in
lemma first_covered
    (baseProof : startSquare x k = true)
    (singleProof : (x,k) ∈ singles → startSingle x k = true)
    (hm : (x,k) ∈ pairs) (hm2 : 75*x*k ∈ choices)
    (hx : pN x) (hk : pN k) (hp : pN p)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hp17 : 17 ≤ p)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hd0 : fS x k i j b < 2*first x k i j b)
    (hd1 : fS x k i j b*ψ p d < 2*(first x k i j b*p^d))
    (hcover : 2*first x k i j b*tailDen k < fS x k i j b*tailSize k)
    (hbig : 2*(first x k i j b * p^d * q^e * r^f * s^g * u^h) < fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → bl (first x k i j b) (fS x k i j b) 5 v = false) :
    Covered (tag x k i) (first x k i j b*p^d) (fS x k i j b*ψ p d) := by
  by_cases hi1 : i = 1
  · subst i
    have hlimit : singleLimit x k = true := decide_eq_true (single_ratio hx0 hk0 hcover)
    obtain ⟨hm1,ha⟩ := single_pair hm hlimit
    have hp1 := single_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
    have hg := g5 p hp.two_le le_rfl
    simp only [bl,decide_eq_false_iff_not,not_le] at hg
    have hfit : fits x k p = true := by
      have hz := single_ratio hx0 hk0 hg
      apply decide_eq_true
      refine ⟨by omega,?_⟩
      convert hz using 1
      ring
    exact single_covered ha hx hk hp hx0 hk0 hp0 hp17 hj hb hd
      (fifth_prime hp hp17 hp1) hfit hd1 (singleProof hm1)
  have hi2 : 2 ≤ i := by omega
  rw [tag,if_neg hi1]
  have hc := square_covered hm2 hx hk hx0 hk0 hi2 hj hb hd0 baseProof
  have hp1 := fifth_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
  have hlo : 10725 ≤ first x k i j b := mB
    (mB (mB (le_refl 3) (pR (by decide : 0 < 5) hi2))
      (hx0.trans (lP (by omega : j ≠ 0) x)))
    ((show 13 ≤ k by omega).trans (lP (by omega : b ≠ 0) k))
  exact extend hc hp (first_free hx hk hx0 hk0 hp (by omega) i j b) (by omega) (by omega) d

lemma grow_bound (ha : 1287 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (h : outside A S m ((A-720)/10+1) = true) : 10*p+720 ≤ A := by
  let v := (A-720)/10+1
  have hv : 2 ≤ v := by unfold v; omega
  have hsmall : p < v := by
    by_contra! hn
    have hlt := leLt (mL A (pL hn m)) hc
    have hf : outside A S m v = false := by
      simp only [outside, dF (nL.mpr hlt), geo v hv hn, fO]
    exact Bool.false_ne_true (hf.symm.trans h)
  unfold v at hsmall
  omega

-- These tests only concern products too small for the size bound
-- alone to give the next interval extension.
def prefixPrimes : List ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def visitSmall (A S lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  prefixPrimes.all (λ p ↦ decide (p < lo) || f (A*p) (S*ψ p 1) (p+2))

def safeStep (A S m limit : ℕ) (next : Bool) : Bool :=
  decide (limit ≤ A ∨ 2*A ≤ S) || (outside A S m ((A-720)/10+1) && next)

def safe2 (A S _lo : ℕ) : Bool := safeStep A S 2 47000000 true
def safe3 (A S lo : ℕ) : Bool := safeStep A S 3 2050000 (visitSmall A S lo safe2)
def safe4 (A S lo : ℕ) : Bool := safeStep A S 4 110000 (visitSmall A S lo safe3)

lemma safe_large {m L A S : ℕ} {step : Bool} (h : L ≤ A) :
    safeStep A S m L step = true := by simp [safeStep,h]

lemma follow_ok {A S lo p e D u L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : pN p) (hp0 : 17 ≤ p) (hl : lo ≤ p) (he : 1 ≤ e)
    (ha : D ≤ A) (hu : u ≤ p) (hcap : L ≤ D*115) (hsq : L ≤ D*u^2)
    (large : ∀ {X Y l}, L ≤ X → f X Y l = true)
    (h : L ≤ A*p^e ∨ visitSmall A S lo f = true) :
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
      simpa only [dF (Nat.not_lt.mpr hl), fO] using hh
    exact large (hcap.trans (mB ha (by omega)))
  exact large (hsq.trans (mB ha
    ((pL hu 2).trans (pR hp.pos (by omega)))))

lemma step_ok {step : Bool}
    (ha : 1287 ≤ A) (hd : S < 2*A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (limit : 10^21 ≤ L*((L-720)/10+1)^m) (hs : safeStep A S m L step = true) :
    10*p+720 ≤ A ∧ (L ≤ A ∨ step = true) := by
  by_cases hl : L ≤ A
  · have hp : p < (L-720)/10+1 := by
      by_contra! hn
      exact absurd (limit.trans (mB hl (pL hn m))) (not_le.mpr hc)
    exact ⟨by omega, Or.inl hl⟩
  have hbad : ¬ (L ≤ A ∨ 2*A ≤ S) := by omega
  simp only [safeStep,dF hbad,fO,aT] at hs
  exact ⟨grow_bound ha hc geo hs.1,Or.inr hs.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
lemma small_starts (hm : (x,k) ∈ pairs) :
    visitSmall (first x k 1 1 1) (fS x k 1 1 1) (k+2) safe4 = true := by
  have h : pairs.all (λ z ↦
    visitSmall (first z.1 z.2 1 1 1) (fS z.1 z.2 1 1 1) (z.2+2) safe4) = true := by
    decide +kernel
  exact lT.mp h _ hm

lemma growth_begin
    (hm : (x,k) ∈ pairs) (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : pN p) (hp17 : 17 ≤ p) (hp0 : k+2 ≤ p) (hd : 1 ≤ d) :
    safe4 (first x k i j b*p^d) (fS x k i j b*ψ p d) (p+2) = true := by
  refine follow_ok (L := 110000) hp hp17 hp0 hd (first_min hx0 hk0 hi hj hb)
    hp17 (by decide) (by decide) (λ h ↦ safe_large h) ?_
  have h5 := lP (by omega : i ≠ 0) 5
  have hX := hx0.trans (lP (by omega : j ≠ 0) x)
  have hK := (show 13 ≤ k by omega).trans (lP (by omega : b ≠ 0) k)
  have hp' := hp17.trans (lP (by omega : d ≠ 0) p)
  by_cases hi2 : 2 ≤ i
  · have hz := (pL (by omega : 5 ≤ 5) 2).trans
      (pR (by omega) hi2)
    exact Or.inl ((by decide : 110000 ≤ 3*25*11*13*17).trans
      (mB (mB (mB (mB (le_refl 3) hz) hX) hK) hp'))
  by_cases hj2 : 2 ≤ j
  · have hz := (pL (by omega : 11 ≤ x) 2).trans
      (pR (by omega) hj2)
    exact Or.inl ((by decide : 110000 ≤ 3*5*121*13*17).trans
      (mB (mB (mB (mB (le_refl 3) h5) hz) hK) hp'))
  by_cases hb2 : 2 ≤ b
  · have hz := (pL (by omega : 13 ≤ k) 2).trans
      (pR (by omega) hb2)
    exact Or.inl ((by decide : 110000 ≤ 3*5*11*169*17).trans
      (mB (mB (mB (mB (le_refl 3) h5) hX) hz) hp'))
  right
  rw [show i = 1 by omega,show j = 1 by omega,show b = 1 by omega]
  exact small_starts hm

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
          (hj.le.trans (Nat.add_le_add_left (lR _ hp) _))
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
  simp only [finalTest,dF (nL.mpr hdef),fO] at hh
  have hc := scan_ok hh (i := s-l) (show s-l < 2*A/D+1-l by omega)
  have hz : max (r+2) ((S-t)/(2*A-S)) + (s-l) = s := Nat.add_sub_of_le hl
  have hm : (S-t) % s = 0 := by
    apply mD
    cases g with
    | zero => omega
    | succ g =>
      rw [ψn, mul_add, mul_one] at h
      have he : S-t = 2*A*s^(g+1) - S*(s*ψ s g) := by omega
      rw [he]
      exact Nat.dvd_sub ((dvd_pow_self s (by omega : g+1 ≠ 0)).mul_left _)
        ((dR s _).mul_left _)
  simp only [hz,hm,bF,fO] at hc
  have hx := scan_ok hc (i := g-1) (by omega)
  simp only [sC hg, dT] at hx
  exact hx.elim (nL.mpr hlt) (λ ne ↦ ne h)

lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*ψ p e) t m v = false) :
    S * ψ p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 2600000 in
lemma no_row
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hpMin : max 17 (k+2) ≤ p) (hqMin : max 19 (p+2) ≤ q)
    (hrMin : max 23 (q+2) ≤ r) (hsMin : max 29 (r+2) ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (hdMax : d ≤ 9) (he : 1 ≤ e) (heMax : e ≤ 9)
    (hf : 1 ≤ f) (hfMax : f ≤ 8) (hg : 1 ≤ g) (hgMax : g ≤ 8)
    (hh : 1 ≤ h) (hhMax : h ≤ 8)
    (hrow : row x k i ((q/2+3*p) % c) c A S = true) (ht : t ∈ O (tag x k i))
    (hc5 : A * p^5 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → bl (A) (S) 5 v = false)
    (hc4 : A * p^d * q^4 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → bl (A * p^d) (S * ψ p d) 4 v = false)
    (hc3 : A * p^d * q^e * r^3 < 10^21)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → bl (A * p^d * q^e) (S * ψ p d * ψ q e) 3 v = false)
    (hc2 : A * p^d * q^e * r^f * s^2 < 10^21)
    (g2 : ∀ v, 2 ≤ v → v ≤ s → bl (A * p^d * q^e * r^f) (S * ψ p d * ψ q e * ψ r f) 2 v = false)
    (hd4 : S*ψ p d*ψ q e*ψ r f*ψ s g < 2*(A*p^d*q^e*r^f*s^g))
    (hsize : A*p^d*q^e*r^f*s^g*u^h < 10^21)
    (heq : S*ψ p d*ψ q e*ψ r f*ψ s g*ψ u h =
      2*(A*p^d*q^e*r^f*s^g*u^h)+t)
    (h0 : cut (A) (S) t 5 (max 17 (k+2)) = false)
    (h1 : cut (A * p^d) (S * ψ p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (A * p^d * q^e) (S * ψ p d * ψ q e) t 3 (max 23 (q+2)) = false)
    (h3 : cut (A * p^d * q^e * r^f) (S * ψ p d * ψ q e * ψ r f) t 2 (max 29 (r+2)) = false) : False := by
  have hbr := lT.mp hrow t ht
  simp only [h0,fO] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hcp := expand_ok hbr hp (by omega) hpMin hc5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP,h1,fO] at hcp
  have hq' := next_data (p := q) (by omega) h2
  have hcq := expand_ok hcp hq (by omega) hqMin hc4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ,bF,h2,fO] at hcq
  have hr' := next_data (p := r) (by omega) h3
  have hcr := expand_ok hcq hr (by omega) hrMin hc3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [afterR,g2 _ (by omega) hsMin,h3,fO] at hcr
  have hlast : A*p^d*q^e*r^f*s^g*s < 10^21 := leLt
    (mL _ ((show s ≤ u by omega).trans (lP (by omega : h ≠ 0) _))) hsize
  have hcs := expand_ok hcr hs (by omega) hsMin hc2 (by decide) g2 hg (by omega) hd4
    (by simpa using hlast)
  rw [← mulA 2] at heq
  exact Bool.false_ne_true ((finalTest_false hu hu0 hh hhMax hd4 hsize heq).symm.trans hcs)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 170000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 10*s+720) (he : 2 ∣ S) (hd : S < 2*C)
    (hw : (C*s).Weird) (hbig : 2*(C*s) < S*ψ s 1)
    (htot : σ (C*s) = S*ψ s 1) :
    ∃ t ∈ O w, S*ψ s 1 = 2*(C*s)+t := by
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
  have near : 2*C ≤ S+21 := by
    by_contra! hn
    have hz := mR s (show S+21 ≤ 2*C by omega)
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
    (hx : pN x) (hk : pN k)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s) (hu : pN u)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ z ∈ (first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, z.Deficient) :
    False := by
  let A := first x k i j b
  have B₀ : 2145 ≤ A := first_min hx0 hk0 hi hj hb
  have hpd : p ≤ p^d := lP (by omega) _
  have hp17 := gapP 15 17 hp
  have wp := hp17.trans hpd
  have hpMin := max_le hp17 hp0
  have B₁ : 36465 ≤ A * p^d := mB B₀ wp
  have hpFree : ¬ p ∣ A :=
    (first_free hx hk hx0 hk0 hp (by omega) i j b)
  have hqe : q ≤ q^e := lP (by omega) _
  have hq19 : 19 ≤ q := by omega
  have wq := hq19.trans hqe
  have hqMin := max_le hq19 hq0
  have B₂ : 692835 ≤ A * p^d * q^e := mB B₁ wq
  have hqFree : ¬ q ∣ A * p^d :=
    (ndM hq (first_free hx hk hx0 hk0 hq (by omega) i j b) (ndP hq hp))
  have hrf : r ≤ r^f := lP (by omega) _
  have hr23 := gapP 21 23 hr
  have wr := hr23.trans hrf
  have hrMin := max_le hr23 hr0
  have B₃ : 15935205 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hrFree : ¬ r ∣ A * p^d * q^e :=
    (ndM hr (ndM hr (first_free hx hk hx0 hk0 hr (by omega) i j b) (ndP hr hp)) (ndP hr hq))
  have hsg : s ≤ s^g := lP (by omega) _
  have hs29 := gapP 25 29 hs
  have ws := hs29.trans hsg
  have hsMin := max_le hs29 hs0
  have B₄ : 462120945 ≤ A * p^d * q^e * r^f * s^g := mB B₃ ws
  have hsFree : ¬ s ∣ A * p^d * q^e * r^f :=
    (ndM hs (ndM hs (ndM hs (first_free hx hk hx0 hk0 hs (by omega) i j b) (ndP hs hp)) (ndP hs hq)) (ndP hs hr))
  have huh : u ≤ u^h := lP (by omega) _
  have hu31 : 31 ≤ u := by omega
  have wu := hu31.trans huh
  have huMin := max_le hu31 hu0
  have B₅ : 14325749295 ≤ A * p^d * q^e * r^f * s^g * u^h := mB B₄ wu
  have huFree : ¬ u ∣ A * p^d * q^e * r^f * s^g :=
    (ndM hu (ndM hu (ndM hu (ndM hu (first_free hx hk hx0 hk0 hu (by omega) i j b) (ndP hu hp)) (ndP hu hq)) (ndP hu hr)) (ndP hu hs))
  have htot : σ (A * p^d * q^e * r^f * s^g * u^h) = fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h := by
    rw [sMP hu huFree h, sMP hs hsFree g, sMP hr hrFree f, sMP hq hqFree e, sMP hp hpFree d]
    unfold A
    rw [first_sum hx hk hx0 hk0]
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) < fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by simpa only [A,mulA] using hw
    have hsum := sdS (show 0 < A * p^d * q^e * r^f * s^g * u^h by omega)
    have ha : A * p^d * q^e * r^f * s^g * u^h < ∑ x ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, x := hz.1
    omega
  have hsmall := fourth_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
  have htail := tail_bounds hp hq hr hs hu hp17 hp0 hq0 hr0 hs0 hu0 hd he hf hg hh
  have hminProd : (17 * (19 * (23 * (29 * 31)))) ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := (mB wp (mB wq (mB wr (mB ws wu))))
  have hsize0 := leLt (mL (first x k i j b) hminProd) hlt
  have hsum0 := dfp (show 0 < first x k i j b by change 0 < A; omega)
    (ltLe (by decide : 1 < (17 * (19 * (23 * (29 * 31))))) hminProd)
    (first_sum hx hk hx0 hk0 i j b) hdef
  have htBig : 2*(first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))) < fS x k i j b * (ψ p d * (ψ q e * (ψ r f * (ψ s g * ψ u h)))) := by
    simpa only [A,mulA] using hbig
  obtain ⟨hpr,hcover⟩ := usable_tail hsum0 hlt htBig htail
  obtain ⟨hm,hm2⟩ := selected hx hk hx0 hk0 hsmall (large_ratio hx0 hk0 hcover)
  have hrow := choose p q (searchBlock_ok hm) hx0 hk0 hi hj hb hsize0 hpr
  have hdMax : d ≤ 9 := by
    by_contra! hc
    have hz := (pL hp17 10).trans (pR hp.pos hc)
    have hn := leLt (mB B₀ (mB hz (mB wq (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have heMax : e ≤ 9 := by
    by_contra! hc
    have hz := (pL hq19 10).trans (pR hq.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB hz (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hfMax : f ≤ 8 := by
    by_contra! hc
    have hz := (pL hr23 9).trans (pR hr.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB hz (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hgMax : g ≤ 8 := by
    by_contra! hc
    have hz := (pL hs29 9).trans (pR hs.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB wr (mB hz wu))))) hlt
    exact absurd hn (by decide)
  have hhMax : h ≤ 8 := by
    by_contra! hc
    have hz := (pL hu31 9).trans (pR hu.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB wr (mB ws hz))))) hlt
    exact absurd hn (by decide)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧ fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h = 2*(A * p^d * q^e * r^f * s^g * u^h)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have L₁ : u^1 ≤ u^h := by simpa using huh
  have L₂ := more hsg L₁
  have L₃ := more hrf L₂
  have L₄ := more hqe L₃
  have L₅ := more hpd L₄
  have hc5 : A * p^5 < 10^21 :=
    leLt (mL _ L₅) (by simpa only [A,mulA] using hlt)
  have g5 : ∀ v, 2 ≤ v → v ≤ p → bl (A) (fS x k i j b) 5 v = false := by
    intro v hv hvp
    refine capAdd (cM p d (cM q e (cM r f (cM s g (cL u h hv)))) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have g4 : ∀ v, 2 ≤ v → v ≤ q → bl (A * p^d) (fS x k i j b * ψ p d) 4 v = false := by
    intro v hv hvp
    refine capAdd (cM q e (cM r f (cM s g (cL u h hv))) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have g3 : ∀ v, 2 ≤ v → v ≤ r → bl (A * p^d * q^e) (fS x k i j b * ψ p d * ψ q e) 3 v = false := by
    intro v hv hvp
    refine capAdd (cM r f (cM s g (cL u h hv)) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have g2 : ∀ v, 2 ≤ v → v ≤ s → bl (A * p^d * q^e * r^f) (fS x k i j b * ψ p d * ψ q e * ψ r f) 2 v = false := by
    intro v hv hvp
    refine capAdd (cM s g (cL u h hv) hvp) ht0 ?_
    simpa only [mulA] using hpos
  have htot1 : σ (A * p^d) = fS x k i j b * ψ p d := by
    rw [sMP hp hpFree d]
    unfold A
    rw [first_sum hx hk hx0 hk0]
  have hsum1 := dfp (show 0 < A * p^d by omega)
    (ltLe (by decide : 1 < 19*(23*(29*31))) (mB wq (mB wr (mB ws wu))))
    htot1 (by simpa only [A,mulA] using hdef)
  have h1 := first_covered (startSquare_ok hm) (λ h ↦ startSingle_ok h)
    hm hm2 hx hk hp hx0 hk0 hp0 hq0 hr0 hs0 hu0 hp17 hi hj hb hd hsum0 hsum1 hcover hbig g5
  have safe4ok := growth_begin hm hx0 hk0 hi hj hb hp hp17 hp0 hd
  obtain ⟨hgrow4,hgo3⟩ := step_ok (L := 110000) (by omega)
    hsum1 hc4 g4 (by decide) safe4ok
  have h2 := extend h1 hq hqFree (by omega) hgrow4 e
  have hsum2 := dfp (show 0 < A * p^d * q^e by omega)
    (ltLe (by decide : 1 < (23 * (29 * 31))) (mB wr (mB ws wu)))
    h2.total (by simpa only [A,mulA] using hdef)
  have safe3ok : safe3 (A * p^d * q^e) (fS x k i j b * ψ p d * ψ q e) (q+2) = true := by
    refine follow_ok (L := 2050000) hq (by omega) hq0 he B₁ hq19
      (by decide) (by decide) (λ h ↦ safe_large h) ?_
    exact hgo3.imp_left (λ h ↦ (by decide : 2050000 ≤ 110000*19).trans
      (mB h wq))
  obtain ⟨hgrow3,hgo2⟩ := step_ok (L := 2050000) (by omega)
    hsum2 hc3 g3 (by decide) safe3ok
  have h3 := extend h2 hr hrFree (by omega) hgrow3 f
  have hsum3 := dfp (show 0 < A * p^d * q^e * r^f by omega)
    (ltLe (by decide : 1 < (29 * 31)) (mB ws wu))
    h3.total (by simpa only [A,mulA] using hdef)
  have safe2ok : safe2 (A * p^d * q^e * r^f) (fS x k i j b * ψ p d * ψ q e * ψ r f) (r+2) = true := by
    refine follow_ok (L := 47000000) hr (by omega) hr0 hf B₂ hr23
      (by decide) (by decide) (λ h ↦ safe_large h) ?_
    exact hgo2.imp_left (λ h ↦ (by decide : 47000000 ≤ 2050000*23).trans
      (mB h wr))
  obtain ⟨hgrow2,_⟩ := step_ok (L := 47000000) (by omega)
    hsum3 hc2 g2 (by decide) safe2ok
  have h4 := extend h3 hs hsFree (by omega) hgrow2 g
  have hsize : A * p^d * q^e * r^f * s^g * u^h < 10^21 := by simpa only [A,mulA] using hlt
  have hsumLast := dfp (show 0 < A * p^d * q^e * r^f * s^g by omega)
    (show 1 < u^h by omega) h4.total (by simpa only [A,mulA] using hdef)
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ O (tag x k i),
      fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h = 2*(A * p^d * q^e * r^f * s^g * u^h)+t := by
    by_cases hfit : 10*u+720 ≤ A * p^d * q^e * r^f * s^g
    · have hlast := extend h4 hu huFree (by omega) hfit h
      obtain ⟨t,ht,hex⟩ := small_gap hlast.member hlast.lower hlast.factor
        (by simpa only [A,mulA] using hw) hlast.interval
      exact ⟨t,ht,hlast.total.symm.trans hex⟩
    have hlarge : 16000000 ≤ u := by omega
    have hsingle : h = 1 := by
      by_contra! hc
      have hz := (pL hlarge 2).trans
        (pR hu.pos (by omega : 2 ≤ h))
      exact absurd (leLt (mB B₄ hz) hsize) (by decide)
    have heven : 2 ∣ fS x k i j b * ψ p d * ψ q e * ψ r f * ψ s g := by
      unfold fS
      exact (((((((by decide : 2 ∣ 4).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
    subst h
    rw [pow_one] at hbig htot ⊢
    exact last_gap h4 (by omega) huFree (by omega) heven hsumLast
      (by simpa only [A,mulA,pow_one] using hw) hbig htot
  have htpos := holes_pos ht
  have clean4 := (clP hu (by omega) h)
  have clean3 := clean_mul (clP hs (by omega) g) clean4
  have clean2 := clean_mul (clP hr (by omega) f) clean3
  have clean1 := clean_mul (clP hq (by omega) e) clean2
  have clean0 := clean_mul (clP hp (by omega) d) clean1
  refine no_row hp hq hr hs hu hpMin hqMin hrMin hsMin hu0
    hd hdMax he heMax hf hfMax hg hgMax hh hhMax hrow ht
    hc5 g5 hc4 g4 hc3 g3 hc2 g2 hsumLast hsize heq
    (cut_false (by omega) (first_sum hx hk hx0 hk0 i j b) htpos ((pL hpMin 5).trans L₅) ?_ clean0 ?_ ?_ (by simp [extra]))
    (cut_false h1.lower h1.total htpos ((pL hqMin 4).trans L₄) ?_ clean1 ?_ ?_ (by simp [extra]))
    (cut_false h2.lower h2.total htpos ((pL hrMin 3).trans L₃) ?_ clean2 ?_ ?_ (by simp [extra]))
    (cut_false h3.lower h3.total htpos ((pL hsMin 2).trans L₂) ?_ clean3 ?_ ?_
      (extra_two_false (lo := max 29 (r+2)) hs hu (by omega) hsMin
        (by omega) hg (by omega) hh))
  all_goals
    simp only [A,mulA] at heq ⊢
    assumption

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

lemma foP {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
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

end SingleThreeFiveNine

open SingleThreeFiveNine

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1.H2 := by
  intro n hlt ho ha hdef h3 hc he3 h5 h7
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  have h5m : (5,n.factorization 5) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := pcP n
  generalize hhxs : PC n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨x,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [fC, nnL, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hx,ox,nx,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := foP hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := nxP hpw oz oy
  have h5m' := (iC.mp h5m).resolve_left (by simp)
  have hm5 := foP hpw1.2 h5m' hpw1.1
  have hy5 : y = 5 := (Prod.mk.inj hm5).1
  subst y
  have hpw2 := nxP hpw1.2 oy ox
  have hx0 : 11 ≤ x := by
    have hl : 5+2 ≤ x := hpw2.1
    by_contra! hs
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ z.Prime) x hs hl nx hx
  obtain ⟨hk0,hpw3⟩ := nxP hpw2.2 ox ok
  obtain ⟨hp0,hpw4⟩ := nxP hpw3 ok op
  obtain ⟨hq0,hpw5⟩ := nxP hpw4 op oq
  obtain ⟨hr0,hpw6⟩ := nxP hpw5 oq or
  obtain ⟨hs0,hpw7⟩ := nxP hpw6 or os
  obtain ⟨hu0,hpw8⟩ := nxP hpw7 os ou
  have hfinish : first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,he3]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hx hk hx0 hk0 hi hj hb
    hp hq hr hs hu hp0 hq0 hr0 hs0 hu0 hd he hf hg hh hlt hw hdef
