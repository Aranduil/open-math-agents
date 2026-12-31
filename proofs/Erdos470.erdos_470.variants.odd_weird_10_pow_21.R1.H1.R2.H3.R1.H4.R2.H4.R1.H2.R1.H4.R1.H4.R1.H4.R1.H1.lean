import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1

/-!
Fang, Theorem 1.1. Nine distinct primes, exact exponent 14 at 3, divisible by 7, no factor 5.

Order the nine prime powers and bound the third prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
open Nat renaming Prime → pN, not_le → nL
open Bool renaming and_eq_true → aT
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

namespace WeirdNineAtThree14
-- sigmaPE = ψ, totalD = σ, primeCoordinates = PC, ValidIvs = IV, choices = K, firstSum = fS, seedSum = sS.
open Nat renaming dvd_of_mem_primeFactors → dP
open Finset renaming sum_insert → sI, sdiff_subset → dS

open Bool renaming false_or → fOr, or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, le_mul_of_pos_right → lM, dvd_of_mod_eq_zero → dM

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false
alias leT := le_trans

abbrev σ (n : ℕ) := ∑ d ∈ n.divisors, d

def ψ (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => ψ p e + p ^ (e + 1)

lemma ψlb (p e : ℕ) : p ^ e ≤ ψ p e := by
  cases e <;> simp [ψ]

lemma sigmaPE_eq_sum (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [ψ, Finset.sum_range_succ, *]

lemma sdP {p : ℕ} (hp : p.Prime) (e : ℕ) :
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

lemma sdS {n : ℕ} (hn : 0 < n) :
    σ n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [σ, ← Nat.insert_self_properDivisors hn.ne', sI Nat.self_notMem_properDivisors]
  omega

lemma ppC {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < σ n)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = σ n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sdS hn
  refine ⟨hn, n.properDivisors \ T, dS, ?_⟩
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
    exact validIvs_stepIvs (by simpa using (List.nodup_cons.mp h).1)
      (vss xs (List.nodup_cons.mp h).2)

def ctB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma vct {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : IV S ivs)
    (hc : ctB ivs' ivs = true) : IV S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (lT.mp hc iv hiv)
  simp only [aT, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

lemma combine {A q B : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (λ v ↦ q * v), ?_, ?_⟩
  · intro x hx
    rw [mP]
    rcases Finset.mem_union.mp hx with hx | hx
    · have dx := (Nat.mem_divisors.mp (hU hx)).1.trans hAB
      exact ⟨dx.trans (dvd_mul_left B q),
        (leD hB dx).trans_lt (by simpa using ltR hq.one_lt hB)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have h := mP.mp (hV hv)
      exact ⟨Nat.mul_dvd_mul_left q h.1, ltL h.2 hq.pos⟩
  · have hd : Disjoint U (V.image (λ v ↦ q * v)) := by
      rw [Finset.disjoint_left]
      intro x hx hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact hqA ((dvd_mul_right q v).trans (Nat.mem_divisors.mp (hU hx)).1)
    rw [Finset.sum_union hd, Finset.sum_image
      (λ _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

lemma sMP {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    σ (A * q ^ j) = σ A * ψ q j := by
  rw [sdM
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sdP hq]

/- ### Subset sums grow along a coprime prime power (threshold 87) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 + A ≤ σ A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- Geometric bounds restrict the third prime to this list.
def K : List ℕ := [11,13,17,19,23,29,31,37,41]

def holes : ℕ → List ℕ
  | 11 => [2,5,6,26]
  | 13 => [2,5,6,15,18]
  | 17 => [2,5,6,14,15,23]
  | 19 => [2,5,6,14,15,18,42,45]
  | 23 => [2,5,6,14,15,18]
  | 29 => [2,5,6,14,15,18,23,26]
  | 31 => [2,5,6,14,15,18,23,26,45,54]
  | 37 => [2,5,6,14,15,18,23,26,42]
  | _ => [2,5,6,14,15,18,23,26,86]

def bad (w b : ℕ) : Bool := (holes w).contains b

def shf (b : ℕ) : ℕ := if b = 6 ∨ b = 15 then 2 else 1

def short (w : ℕ) : List ℕ := [1,3,7,9,21,27,63,81,w,3*w,7*w]

def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (λ d ↦ decide (33480783*w % d = 0 ∧ d < 368288613)) &&
    (List.range 87).all (λ b ↦ if bad w b then
      decide (bad w (b-shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2)
    else ctB [(b,b)] (ssI (short w)))

set_option maxHeartbeats 4000000 in
lemma small_table : K.all smallOK = true := by decide +kernel

lemma small_row {w : ℕ} (hw : w ∈ K) :
    ((short w).Nodup ∧ ∀ d ∈ short w, 33480783*w % d = 0 ∧ d < 368288613) ∧
    ∀ b < 87, (if bad w b then
      decide (bad w (b-shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2)
    else ctB [(b,b)] (ssI (short w))) = true := by
  have hx := lT.mp small_table w hw
  simpa only [smallOK,aT,decide_eq_true_eq,lT,
    List.mem_range] using hx

lemma shift_ok {w : ℕ} (hw : w ∈ K) (b : ℕ) (hb : b < 87) (hh : bad w b = true) :
    bad w (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

lemma small_rep {w B b : ℕ} (hw : w ∈ K) (hP0 : 33480783*w ∣ B) (hB : 368288613 ≤ B)
    (hb : b < 87) (hbad : bad w b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ B.properDivisors := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dM h0) hP0, by omega⟩
  have h0 : ctB [(b,b)] (ssI (short w)) = true := by
    simpa [hbad] using ht b hb
  exact vct (validIvs_sub hsub (vss _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma half_core {w A q B : ℕ} (hw : w ∈ K) (hA : 368288613 ≤ A) (hP0 : 33480783*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 173 + A ≤ σ A)
    (h2 : σ A + 174 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 87 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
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
      refine ⟨d-shf d,?_,?_,λ _ ↦ e⟩ <;> rw [Nat.mul_sub] <;> omega
    · exact ⟨d,by omega,by omega,λ u ↦ Bool.eq_false_iff.2 λ e ↦ h ⟨u,e⟩⟩
  obtain ⟨U, hU, hUs⟩ := hPA (t-q*b) (by omega) (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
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

lemma step {w A q : ℕ} (hw : w ∈ K) (hA : 368288613 ≤ A) (hP0 : 33480783*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 173 + A ≤ σ A)
    (h2 : σ A + 174 * q + q * A ≤ q * σ A) :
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
    · exact half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (σ A + q * (σ (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1730/1000 -/

lemma grow' {w A q : ℕ} (hw : w ∈ K) (hA : 368288613 ≤ A) (hP0 : 33480783*w ∣ A) (hP : PP A)
    (hr : 1730 * A ≤ 1000 * σ A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 173 + A ≤ σ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1730 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
  have h2 : σ A + 174 * q + q * A ≤ q * σ A := by
    have k1 : q * (1730 * A) ≤ q * (1000 * σ A) := mL q hr
    have k2 : 13 * σ A ≤ q * σ A := mR _ hlo
    have k3 : q * 368288613 ≤ q * A := mL q hA
    have e1 : q * (1730 * A) = 1730 * (q * A) := by ring
    have e2 : q * (1000 * σ A) = 1000 * (q * σ A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sMP hq hqA e]
  calc 1730 * (A * q ^ e) = (1730 * A) * q ^ e := by ring
    _ ≤ (1000 * σ A) * q ^ e := mR _ hr
    _ ≤ (1000 * σ A) * ψ q e := mL _ (ψlb q e)
    _ = 1000 * (σ A * ψ q e) := by ring

lemma grow {w A q : ℕ} (hw : w ∈ K) (hA : 368288613 ≤ A) (hP0 : 33480783*w ∣ A) (hP : PP A)
    (hr : 1730 * A ≤ 1000 * σ A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 300 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1730 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) :=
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
    refine List.nodup_cons.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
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
    if x ≤ 189 then ctB [(87,high)] (ssI (x::xs))
    else decide (87+x ≤ high-x+1) && bi xs (high-x)

lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : bi xs high = true) :
    ∀ t, 87 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [bi] at hc
  | cons x xs ih =>
    rw [bi] at hc
    split at hc
    · exact vct (vss _ hd) hc _ (List.mem_singleton_self _)
    · rw [aT] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact ssi (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (of_decide_eq_true htouch) t ht (by omega)

def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 174) ||
    bi ((divsS fs).filter (λ d ↦ decide (d < P))) (S - P - 87)) &&
  decide (1730 * P ≤ 1000 * S)

lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : σ P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1730 * P ≤ 1000 * σ P := by
  unfold baseOK at hok
  simp only [aT, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ((divsS fs).filter (λ d ↦ decide (d < P))).toFinset ⊆ P.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (lT.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact mP.mpr ⟨dM h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · obtain ⟨U,hu,hs⟩ := buildInterval_ok ((nodup_of_descB hnd).filter _) hc t ht (by omega)
    exact ⟨U,hu.trans hv,hs⟩

lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndP {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure Covered (w A S : ℕ) : Prop where
  lower : 368288613 ≤ A
  member : w ∈ K
  factor : 33480783*w ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1730 * A ≤ 1000 * σ A

lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (e : ℕ) (hlo : 13 ≤ p := by omega) (hsize : 5*p+300 ≤ A := by omega) :
    Covered w (A * p^e) (S * ψ p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lM _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma small_gap {w n : ℕ} (hc : w ∈ K) (hn : 368288613 ≤ n) (hd : 33480783*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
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
  exact ppC (by omega) (by omega) hU hsum

def wheel : ℕ := 2 * 3 * 5 * 7 * 11

def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 13 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 13 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

set_option maxHeartbeats 750000 in
lemma wide_ok {q : ℕ} (hq : q.Prime) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wide
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 128 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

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

def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || x % t != 0 || (2*A*R+t) % S != 0 ||
    gN wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

def rtB (A S t : ℕ) : Bool :=
  let g := gN (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  let n := (t * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ 128) && (2*A*w % S == t % S) &&
    scan (λ j ↦ reject A S t (S*(j+1)-m)) n)

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clP {p : ℕ} (hp : p.Prime) (i : ℕ) (h : 13 ≤ p := by omega) :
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

lemma residue_false {A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) : rtB A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / gN (2*A) S)
  let m := t*w % S
  have hg : gN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t (t * R) = false := by
    have hcop : gN wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (mL t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      Nat.mod_eq_zero_of_dvd (dvd_mul_right t R), Nat.mod_eq_zero_of_dvd (dvd_mul_right S T),
      decide_eq_false H, fOr, ← h, Nat.mul_div_cancel_left _ hs, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : rtB A S t = true := by simpa using he
  simp only [rtB, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, fOr,
    aT, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := mU ht hr
  have hlim := mL t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp only [this, mul_zero] at hk
    omega
  have hk1 : k ≤ (t * (10^21 / A) + S) / S := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k]
    omega
  have hj := scan_ok hscan (i := k-1) (by omega)
  change reject A S t (S*(k-1+1)-m) = true at hj
  rw [sC hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

def first (i w j k b : ℕ) := 4782969 * 7^i * w^j * k^b
def fS (i w j k b : ℕ) :=
  7174453 * ψ 7 i * ψ w j * ψ k b

def sd (i w j : ℕ) := 4782969 * 7^i * w^j
def sS (i w j : ℕ) := 7174453 * ψ 7 i * ψ w j

def trial (i w j : ℕ) := baseOK (sd i w j) (sS i w j) [(3,14),(7,i),(w,j)]

lemma seed_sum {w : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (i j : ℕ) :
    σ (sd i w j) = sS i w j := by
  have h7 : pN 7 := by decide
  have hnw : ¬ w ∣ 4782969 * 7^i := by
    rw [show (4782969 : ℕ) = 3^14 by decide]
    exact ndvd_mul2 hw (ndP hw (by decide : pN 3) (by omega))
      (ndP hw h7 (by omega))
  have hpow : σ (4782969 : ℕ) = 7174453 := by
    rw [show (4782969 : ℕ) = 3^14 by decide, sdP (by decide : pN 3)]
    decide
  rw [sd, sS, sMP hw hnw j, sMP (A := 4782969) h7 (by decide) i, hpow]

lemma seed_free {w p : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hp : p.Prime)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ sd i w j := by
  unfold sd
  rw [show (4782969 : ℕ) = 3^14 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndP hp (by decide : pN 3) (by omega))
    (ndP hp (by decide : pN 7) (by omega)))
    (ndP hp hw (by omega))

lemma first_sum {w k : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w)
    (hk : k.Prime) (hk0 : w < k) (i j b : ℕ) :
    σ (first i w j k b) = fS i w j k b := by
  change σ (sd i w j * k^b) = sS i w j * ψ k b
  rw [sMP hk (seed_free hw hw0 hk hk0 i j) b, seed_sum hw hw0]

lemma start_covered {i w j : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hmem : w ∈ K)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trial i w j = true) :
    Covered w (sd i w j) (sS i w j) := by
  have hs := seed_sum hw hw0 i j
  have hp := pp_of_baseOK hs ht
  have hd : 33480783*w ∣ sd i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 4782969) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < sd i w j := by unfold sd; positivity
  exact ⟨(mL 33480783 hw0).trans (leD hpos hd),hmem,hd,hs,hp.1,hp.2⟩

def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || rtB A S t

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
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    gN wheel p != 1 || (decide (128 ≤ p) && gN wide p != 1) ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 5)) ((cap+1-l)/2)

def afterQ (t q A S : ℕ) : Bool :=
  cut A S t 3 (q+2) ||
    expand A S 3 (q+2) (λ r X Y ↦ bl X Y 2 (r+2) || cut X Y t 2 (r+2))

def afterP (t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  cut A S t 4 l || expand A S 4 l (afterQ t)

def row (w k A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes w).all (λ t ↦ cut A S t 5 l || expand A S 5 l (afterP t))

def startRow (i w j : ℕ) : Bool :=
  let A := sd i w j
  let S := sS i w j
  decide (10^21 ≤ A * (13*17*19*23*29*31)) ||
    (bl A S 6 256 && expand A S 6 (max 13 (w+2)) (row w))

def rowsFor (w i : ℕ) : Bool :=
  scan (λ j ↦ startRow i w (j+1)) 5

def seedsFor (w i : ℕ) : Bool :=
  scan (λ j ↦ decide (10^21 ≤ sd i w (j+1) * (13*17*19*23*29*31)) || trial i w (j+1)) 5

def seedBlock (w : ℕ) : Bool :=
  scan (λ i ↦ seedsFor w (i+1)) 6

def searchBlock (w : ℕ) : Bool :=
  scan (λ i ↦ rowsFor w (i+1)) 6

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
lemma seedBlock_ok {w : ℕ} (hm : w ∈ K) : seedBlock w = true := by
  simp only [K, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold seedBlock
    apply scan_intro
    intro i hi
    change i < 6 at hi
    interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma searchBlock_ok {w : ℕ} (hm : w ∈ K) : searchBlock w = true := by
  simp only [K, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold searchBlock
    apply scan_intro
    intro i hi
    change i < 6 at hi
    interval_cases i <;> decide +kernel

lemma dfp {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : σ A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dvd_mul_right _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  omega

lemma cut_false {w A S t R T m p : ℕ}
    (hA : Covered w A S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 368288613) hA.lower
  have hdef := dfp hp hR hA.total hd
  have hsplit := sdS hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  have hsm := leLt (mL A hpow) hc
  simp only [cut, decide_eq_false (nL.mpr hsm), decide_eq_false (nL.mpr hdef), hn,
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
      _ ≤ p + ((u-1) * ψ p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * ψ p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mR p ih

def RC (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

lemma capLast (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RC v 1 (p^e) (ψ p e) :=
  ⟨hv, by simpa only [pow_one] using lS (gB hv hp e)⟩

lemma cM (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RC v n N T) :
    RC v (n+1) (p^e * N) (ψ p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mB (lS (gB b.1 hp e)) b.2 using 1 <;> ring

lemma capLt {A S v n N T : ℕ} (b : RC v n N T) (h : 2*A*N < S*T) :
    bl A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (ltM bound))

lemma capAdd {A S v n N T t : ℕ} (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : bl A S n v = false :=
  capLt b (by omega)

lemma lower_ok {A S p e : ℕ} (he : 1 ≤ e)
    (h : S * ψ p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltM
    (leLt (mL S (ψlb p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ ψ p (e+1) := by
      rw [ψ, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact Nat.add_le_add_right (ψlb p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltM hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 13 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 5)
    (hnext : S * ψ p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * ψ p e) = true := by
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, aT] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mL A (pL hvp m)) hs
    simp only [outside, decide_eq_false (nL.mpr hsm), hgeo v hv hvp, orB]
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
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bne_self_eq_false, fOr] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 5 := by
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

-- At 43 or above the geometric bounds for seven consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
lemma first_choices {i w j k b p q r s u d e f g h : ℕ}
    (hw : w.Prime) (hw0 : 11 ≤ w) (hk : k.Prime)
    (hp : p.Prime) (hq : q.Prime) (_hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) <
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) :
    w ∈ K := by
  have hwLimit : w < 43 := by
    by_contra! hz
    have hk47 : 47 ≤ k := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 47 → 45 ≤ n → ¬ pN n) k hl (by omega) hk
    have hp53 : 53 ≤ p := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 53 → 49 ≤ n → ¬ pN n) p hl (by omega) hp
    have hq59 : 59 ≤ q := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 59 → 55 ≤ n → ¬ pN n) q hl (by omega) hq
    have hr61 : 61 ≤ r := by omega
    have hs67 : 67 ≤ s := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 67 → 63 ≤ n → ¬ pN n) s hl (by omega) hs
    have hu71 : 71 ≤ u := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 71 → 69 ≤ n → ¬ pN n) u hl (by omega) hu
    have t7 := lS (gB (by decide : 2 ≤ 7) (by omega : 7 ≤ 7) i)
    have tw := lS (gB (by decide : 2 ≤ 43) (by omega : 43 ≤ w) j)
    have tk := lS (gB (by decide : 2 ≤ 47) (by omega : 47 ≤ k) b)
    have tp := lS (gB (by decide : 2 ≤ 53) (by omega : 53 ≤ p) d)
    have tq := lS (gB (by decide : 2 ≤ 59) (by omega : 59 ≤ q) e)
    have tr := lS (gB (by decide : 2 ≤ 61) (by omega : 61 ≤ r) f)
    have ts := lS (gB (by decide : 2 ≤ 67) (by omega : 67 ≤ s) g)
    have tu := lS (gB (by decide : 2 ≤ 71) (by omega : 71 ≤ u) h)
    have hprod := (mB (mB (mB (mB (mB (mB (mB t7 tw) tk) tp) tq) tr) ts) tu)
    have hupper : 46353283312746009600 * (fS i w j k b * ψ p d * ψ q e *
        ψ r f * ψ s g * ψ u h) ≤
        92096688800957930089 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) := by
      unfold fS first
      convert mL (4782969*7174453) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 43 → 11 ≤ n → n.Prime → n ∈ K) w hwLimit hw0 hw

lemma holes_pos {w t : ℕ} (hw : w ∈ K) (ht : t ∈ holes w) : 0 < t := by
  have h : K.all (λ x ↦ (holes x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (lT.mp (lT.mp h w hw) t ht)

lemma choose {i w j k b : ℕ}
    (hm : w ∈ K) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : k.Prime) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : sd i w j * k^6 < 10^21)
    (hp : first i w j k b * (17*19*23*29*31) < 10^21)
    (hnext : fS i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → bl (sd i w j) (sS i w j) 6 v = false) :
    trial i w j = true ∧ k < 256 ∧ row w k (first i w j k b) (fS i w j k b) = true := by
  have hlim : sd i w j * (13*17*19*23*29*31) < 10^21 := by
    rw [show 13*17*19*23*29*31 = 13*(17*19*23*29*31) by decide, ← mulA]
    exact leLt (mR _ (mL (sd i w j)
      (hks.trans (lP (by omega : b ≠ 0) k)))) hp
  have h7 := lP (by omega : i ≠ 0) 7
  have h11 := hw0.trans (lP (by omega : j ≠ 0) w)
  have hi' : i ≤ 6 := by
    by_contra! h
    have hlow := mB (mL 4782969
      (pR (by decide : 0 < 7) h)) h11
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hj' : j ≤ 5 := by
    by_contra! h
    have hlow := mB (mL 4782969 h7)
      ((pL hw0 6).trans (pR (by omega : 0 < w) h))
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hb' : b ≤ 5 := by
    by_contra! h
    have ha := mB (mL 4782969 h7) h11
    have h13 := (pL hks 6).trans (pR hk.pos h)
    have hm := mR (17*19*23*29*31) (mB ha h13)
    exact absurd (leLt hm hp) (by decide)
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  simp only [sC hi, sC hj, decide_eq_false (nL.mpr hlim),
    fOr] at hs
  have hh := scan_ok (scan_ok (searchBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  rw [sC hi, sC hj] at hh
  simp only [startRow, decide_eq_false (nL.mpr hlim), fOr, aT] at hh
  have hmax : k < 256 := by
    by_contra! h
    exact Bool.false_ne_true ((geo 256 (by decide) h).symm.trans hh.1)
  exact ⟨hs,hmax,expand_ok hh.2 hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩

lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*ψ p e) t m v = false) :
    S * ψ p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
lemma no_row {i w j k b p q r d e f t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : max 17 (k+2) ≤ p) (hq0 : max 19 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 4) (he' : e ≤ 4) (hf' : f ≤ 4)
    (hrow : row w k (first i w j k b) (fS i w j k b) = true) (ht : t ∈ holes w)
    (h5 : first i w j k b * p^5 < 10^21)
    (h4 : first i w j k b * p^d * q^4 < 10^21)
    (h3 : first i w j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → bl (first i w j k b) (fS i w j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → bl (first i w j k b * p^d)
      (fS i w j k b * ψ p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → bl (first i w j k b * p^d * q^e)
      (fS i w j k b * ψ p d * ψ q e) 3 v = false)
    (g2 : bl (first i w j k b * p^d * q^e * r^f)
      (fS i w j k b * ψ p d * ψ q e * ψ r f) 2 (r+2) = false)
    (h0 : cut (first i w j k b) (fS i w j k b) t 5 (max 17 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (fS i w j k b * ψ p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (fS i w j k b * ψ p d * ψ q e) t 3 (q+2) = false)
    (h3' : cut (first i w j k b * p^d * q^e * r^f)
      (fS i w j k b * ψ p d * ψ q e * ψ r f) t 2 (r+2) = false) :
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

lemma more {a b x y n : ℕ} (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

lemma bound {a X p n : ℕ} (m : ℕ) (h : a ≤ X) (c : X * p^n < 10^21)
    (z : 10^21 ≤ a*m^n := by decide) : p < m := by
  by_contra! u
  exact (not_lt.mpr z) (leLt (mB h (pL u n)) c)

set_option maxHeartbeats 5500000 in
lemma ruled_out {i w j k b p q r s u d e f g h : ℕ}
    (hw' : w.Prime) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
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
        | exact ndP (by assumption) (by assumption) (by omega)
        | refine ndvd_mul2 (by assumption) ?_ ?_
  have B₀ : 4787751969 ≤ A := mB (mB (mL 4782969
    (lP (by omega : i ≠ 0) 7)) (hw0.trans (lP (by omega : j ≠ 0) w)))
    (hks.trans (lP (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lP (by omega) _
  have hqe : q ≤ q^e := lP (by omega) _
  have hrf : r ≤ r^f := lP (by omega) _
  have hsg : s ≤ s^g := lP (by omega) _
  have huh : u ≤ u^h := lP (by omega) _
  have hp17 : 17 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 17 → 15 ≤ n → ¬ pN n) p h (by omega) hp
  have hq19 : 19 ≤ q := by omega
  have hr23 : 23 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ pN n) r h (by omega) hr
  have hs29 : 29 ≤ s := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ pN n) s h (by omega) hs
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
  have hcap6 : sd i w j * k^6 < 10^21 := by
    rw [show sd i w j * k^6 = sd i w j * k * k^5 by ring]
    exact leLt (mB (mL _ (lP
      (by omega : b ≠ 0) k)) (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  have htot : σ (A * p^d * q^e * r^f * s^g * u^h) =
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h := by
    rw [sMP hu freeu,
      sMP hs frees,
      sMP hr freer,
      sMP hq freeq,
      sMP hp freep, show A = sd i w j * k^b from rfl,
      sMP hk (seed_free hw' hw0 hk (by omega) i j), seed_sum hw' hw0]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) <
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by
      simpa only [A,mulA] using hw
    have hsum := sdS (show 0 < A * p^d * q^e * r^f * s^g * u^h by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := hu.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g * u^h <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, y := hz.1
    omega
  have hmem := first_choices hw' hw0 hk hp hq hr hs hu hkw hkp hq0 hr0 hs0 hu0 hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → bl (sd i w j) (sS i w j) 6 v = false := by
    intro v hv hvk
    refine capLt (cM k b hvk (cM p d (by omega) (cM q e (by omega) (cM r f (by omega) (cM s g (by omega) (capLast u h hv (by omega))))))) ?_
    simpa only [A,sd,sS,first,fS,mulA] using hbig
  have hminProd : first i w j k b * (17*19*23*29*31) < 10^21 := by
    rw [show (17*19*23*29*31 : ℕ) = 17*(19*(23*(29*31))) by decide]
    exact leLt (mL _ (mB wp
      (mB wq (mB wr (mB ws wu))))) hlt
  have hsum1 := dfp (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact ltLe (by decide : 1 < 17^5)
        ((pL hp17 5).trans L₅))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := leLt (mL (first i w j k b)
    (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  obtain ⟨hor,hk256,hrow⟩ := choose hmem hw0 hkw hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := start_covered hw' hw0 hmem (by omega : 1 ≤ i) hj hor
  have h0 : Covered w A (fS i w j k b) := extend hseed hk (seed_free hw' hw0 hk (by omega) i j) b
    (by omega) (leT (show 5*k+300 ≤ 368288613 by omega) hseed.lower)
  have hdMax : d ≤ 4 := by
    by_contra! hc
    have hz : 17^5 ≤ p^d := (pL (by omega : 17 ≤ p) 5).trans
      (pR hp.pos hc)
    have hn := leLt (mB B₀ (mB hz (mB wq (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc5 : A * p^5 < 10^21 :=
    leLt (mL _ L₅) (by simpa only [A,mulA] using hlt)
  have Mp := bound 2100 B₀ hc5
  have h1 := extend h0 hp freep d
  have B₁ : 81391783473 ≤ A * p^d := mB B₀ wp
  have heMax : e ≤ 4 := by
    by_contra! hc
    have hz : 19^5 ≤ q^e := (pL (by omega : 19 ≤ q) 5).trans
      (pR hq.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB hz (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have Mq := bound 6000 B₁ hc4
  have h2 := extend h1 hq freeq e
  have B₂ : 1546443885987 ≤ A * p^d * q^e := mB B₁ wq
  have hfMax : f ≤ 4 := by
    by_contra! hc
    have hz : 23^5 ≤ r^f := (pL (by omega : 23 ≤ r) 5).trans
      (pR hr.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB hz (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have Mr := bound 30000 B₂ hc3
  have h3 := extend h2 hr freer f
  have B₃ : 35568209377701 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have Ms := bound 800000 B₃ hc2
  have h4 := extend h3 hs frees g
  have B₄ : 1031478071953329 ≤ A * p^d * q^e * r^f * s^g := mB B₃ ws
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    leLt (mL _ L₁) (by simpa only [A,mulA] using hlt)
  have Mu := bound 16000000000 B₄ hc1
  have h5 := extend h4 hu freeu h

  obtain ⟨t,ht,hex⟩ := small_gap h5.member h5.lower h5.factor
    (by simpa only [A,mulA] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := holes_pos hmem ht
  have wsu := clean_mul (clP hs g) (clP hu h)
  have wrsu := clean_mul (clP hr f) wsu
  have wqrsu := clean_mul (clP hq e) wrsu
  have wpqrsu := clean_mul (clP hp d) wqrsu
  refine no_row hp hq hr hp0 hq1 hr0 hd he hf hdMax heMax hfMax hrow ht
    hc5 hc4 hc3
    (λ v hv hvp ↦ capAdd (cM p d hvp (cM q e (by omega) (cM r f (by omega) (cM s g (by omega) (capLast u h hv (by omega)))))) ht0 ?_)
    (λ v hv hvq ↦ capAdd (cM q e hvq (cM r f (by omega) (cM s g (by omega) (capLast u h hv (by omega))))) ht0 ?_)
    (λ v hv hvr ↦ capAdd (cM r f hvr (cM s g (by omega) (capLast u h hv (by omega)))) ht0 ?_)
    (capAdd (cM s g hs0 (capLast u h (by omega) (by omega))) ht0 ?_)
    (cut_false h0 ht0 hmin ?_ wpqrsu ?_ ?_)
    (cut_false h1 ht0 ((pL hq1 4).trans L₄) ?_ wqrsu ?_ ?_)
    (cut_false h2 ht0 ((pL hr0 3).trans L₃) ?_ wrsu ?_ ?_)
    (cut_false h3 ht0 ((pL hs0 2).trans L₂) ?_ wsu ?_ ?_)
  all_goals simp only [A,mulA] at heq ⊢ <;> assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
def PC (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

lemma mPC {n p a : ℕ} :
    (p, a) ∈ PC n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [PC, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

lemma pcP (n : ℕ) :
    (PC n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [PC, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

lemma pcL (n : ℕ) :
    (PC n).length = n.primeFactors.card := by
  simp [PC, Finset.length_sort]

lemma pcPr {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ PC n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mPC.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

lemma pcO {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ PC n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (dP (mPC.mp hx).1)

lemma pcM (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((PC n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [PC, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

lemma pcD {n : ℕ} (hn : n ≠ 0) :
    ((PC n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [pcM]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma nxP {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : (x::y::l).Pairwise (λ u v ↦ u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (λ u v ↦ u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := Nat.odd_iff.mp hx
  have := Nat.odd_iff.mp hy
  exact ⟨by omega,h2⟩

lemma foP {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : (x::l).Pairwise (λ u v ↦ u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases iC.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

lemma data_of_mem {n : ℕ} (ho : Odd n) (h5 : ¬ 5 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ PC n) :
    x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 5 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := pcPr hx
  refine ⟨hp,pcO ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := dP (mPC.mp hx).1
  exact λ heq ↦ h5 (heq ▸ h)

end WeirdNineAtThree14

open WeirdNineAtThree14

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,14) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h7m : (7,n.factorization 7) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0⟩, rfl⟩
  have hlen := (pcL n).trans hc
  have htotal := pcD hn0
  have hdata := data_of_mem ho h5
  have hpw := pcP n
  generalize hhxs : PC n = xs at hdata hlen htotal hpw h3m h7m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [fC, nnL, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := foP hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := nxP hpw oz oy
  have h7y : 7 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h7m' := (iC.mp h7m).resolve_left (by simp)
  have hm7 := foP hpw1.2 h7m' h7y
  have hy7 : y = 7 := (Prod.mk.inj hm7).1
  subst y
  have hpw2 := nxP hpw1.2 oy ol
  have hl0 : 7+2 ≤ l := hpw2.1
  have hpw3 := nxP hpw2.2 ol ok
  have hk0 : l+2 ≤ k := hpw3.1
  have hpw4 := nxP hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := nxP hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := nxP hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := nxP hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hpw8 := nxP hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 9 ≤ z → ¬ z.Prime) l h hl0 hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^14 = 4782969 by decide]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
    hd he hf hg hh hlt hw hdef
