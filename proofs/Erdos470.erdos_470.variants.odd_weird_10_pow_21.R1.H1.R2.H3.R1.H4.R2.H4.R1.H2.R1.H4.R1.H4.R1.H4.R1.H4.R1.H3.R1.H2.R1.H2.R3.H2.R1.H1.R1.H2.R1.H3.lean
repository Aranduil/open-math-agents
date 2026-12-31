import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7ⁱ·17ʲ·19ᵇ·23ᶜ followed by four primes ≥ 25.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of six small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 3213.
open Nat renaming not_le → nL, le_mul_of_pos_right → lR
open Bool renaming and_eq_true → aT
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

open List renaming forall_mem_cons → fC

namespace WeirdAfterTwentyThree
variable {A P i u S j q B a t v n w N b k c p d e R T X U V : ℕ}

open List renaming nodup_cons → nC
open Nat renaming properDivisors → pD, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
-- totalD = σ, sigmaPE = ψ, ValidIvs = IV, firstSum = fS, Covered = CV, seedSum = sS.
open Nat renaming Prime → pN
open Finset renaming sum_insert → sI, sdiff_subset → dS

open List renaming all_eq_true → lT
open Bool renaming false_or → fOr, or_self → orB
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mU, dvd_of_mod_eq_zero → dM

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

lemma ψs (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [ψ, Finset.sum_range_succ, *]

lemma sdP (hp : pN p) (e : ℕ) :
    σ (p ^ e) = ψ p e := by
  rw [σ, Nat.sum_divisors_prime_pow hp, ψs]

lemma ψn (p e : ℕ) :
    ψ p (e + 1) = 1 + p * ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih =>
    conv_lhs => rw [ψ, ih]
    rw [ψ, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sdM (h : Nat.Coprime a b) :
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

def ip (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma vip {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : IV S acc) :
    IV S (ip iv acc) := by
  cases acc with
  | nil => simpa [ip, IV] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [IV, fC] at hacc
    rw [ip]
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
  | fuel + 1, x :: xs, [], acc => imr fuel xs [] (ip x acc)
  | fuel + 1, [], y :: ys, acc => imr fuel [] ys (ip y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then imr fuel xs (y :: ys) (ip x acc)
    else imr fuel (x :: xs) ys (ip y acc)

lemma vimr {S : Finset ℕ} :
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
      apply ih <;> first | assumption | refine vip ?_ ha | skip
    all_goals
      simp only [IV, fC] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (imr (xs.length + ys.length + 1) xs ys []).reverse

lemma vim {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : IV S xs) (hys : IV S ys) :
    IV S (mergeIvs xs ys) :=
  λ j hj ↦ vimr _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma vsub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : IV A ivs) :
    IV B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma vst {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : IV S ivs) :
    IV (insert x S) (stepIvs ivs x) := by
  refine vim (vsub (Finset.subset_insert x S) h) ?_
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
    exact vst (by simpa using (nC.mp h).1)
      (vss xs (nC.mp h).2)

def ctB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma vct {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : IV S ivs)
    (hc : ctB ivs' ivs = true) : IV S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (lT.mp hc iv hiv)
  simp only [aT, decide_eq_true_eq] at h0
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

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ σ A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

def O : List ℕ := [2, 5, 6, 14, 15, 23]

def bad (b : ℕ) : Bool := O.contains b
def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [1, 17]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 3, 17]
  | 22 => [1, 21]
  | 24 => [7, 17]
  | 25 => [1, 7, 17]
  | 26 => [9, 17]
  | _ => []

def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 23 => 1
  | _ => 0

lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3213 % x = 0 ∧ x < 3213 := by decide

lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

lemma small_rep (hP0 : 3213 ∣ B) (hB : 3213 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [mP]
    exact ⟨dvd_trans (dM hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

lemma half_core (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ σ A)
    (h2 : σ A + 54 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨b,hl,hu,hbb⟩ : ∃ b, q*b + 27 ≤ t ∧ t < q*b + 3*q + 27 ∧
      (b < 27 → bad b = false) := by
    generalize (t-27)/q = d at hdm
    by_cases h : d < 27 ∧ bad d = true
    · obtain ⟨e,i,j⟩ := shift_ok _ h.1 h.2
      have := mL q i
      have := mL q j
      refine ⟨d-shf d,?_,?_,λ _ ↦ e⟩ <;> rw [Nat.mul_sub] <;> omega
    · exact ⟨d,by omega,by omega,λ u ↦ Bool.eq_false_iff.2 λ e ↦ h ⟨u,e⟩⟩
  obtain ⟨U, hU, hUs⟩ := hPA (t-q*b) (by omega) (by omega)
  have hV : ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      have g := mL q hmono
      refine Nat.le_of_mul_le_mul_left ?_ hq.pos
      simp only [Nat.mul_add] at g ⊢
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs,hUs,hVsum]; omega⟩

lemma step (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ σ A)
    (h2 : σ A + 54 * q + q * A ≤ q * σ A) :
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
      have := mL (σ A) hXY
      have k2 := mL (σ A - A) hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have := mR (q ^ j) hAσ
      omega
    have hsN := sdS (show 0 < A * q ^ (j + 1) by rw [hN]; exact mU hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    have smallHalf := half_core hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        σ A + q * σ (A * q ^ j)
    · exact smallHalf t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := smallHalf
        (σ A + q * (σ (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

lemma grow (hA : 3213 ≤ A) (hP0 : 3213 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
  have h2 : σ A + 54 * q + q * A ≤ q * σ A := by
    have r := mL q hr
    rw [Nat.mul_left_comm q,Nat.mul_left_comm q] at r
    have := mR (σ A) hlo
    have := mL q hA
    omega
  refine ⟨step hA hP0 hq hqA hP (by omega) h2 e, ?_⟩
  rw [sMP hq hqA e, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact (mR _ hr).trans (mL _ (ψlb q e))

def db : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && db (y :: ys)
  | _ => true

lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, db (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [db, aT, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

lemma dbN : ∀ {l : List ℕ}, db l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine nC.mpr ⟨λ hx ↦ lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [db, aT] at h
      exact dbN h.2

def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  db (divsS fs) &&
  ((divsS fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    ctB [(27, S - P - 27)] (ssI ((divsS fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1790 * P ≤ 1000 * S)

lemma pp_of_baseOK {fs : List (ℕ × ℕ)} (hS : σ P = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1790 * P ≤ 1000 * σ P := by
  unfold baseOK at hok
  simp only [aT, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact ofT hr⟩
  have hv : IV (pD P)
      (ssI ((divsS fs).filter (λ d ↦ decide (d < P)))) := by
    refine vsub ?_ (vss _ ((dbN hnd).filter _))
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
  · exact vct hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

lemma ndM (hq : pN q) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndP (hq : pN q) (hp : pN p) (hne : q ≠ p := by omega) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure CV (A S : ℕ) : Prop where
  lower : 3213 ≤ A
  factor : 3213 ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1790 * A ≤ 1000 * σ A

lemma extend (h : CV A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (e : ℕ) (hlo : 19 ≤ p := by omega) (hsize : 4*p+61 ≤ A := by omega) :
    CV (A * p^e) (S * ψ p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lR _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma small_gap (hn : 3213 ≤ n) (hd : 3213 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ O, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ O := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact ppC (by omega) (by omega) hU hsum

def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29

-- Euclidean coefficient, checked by the congruence in residueTest.
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

lemma wheel_ok (hq : pN q) (hl : 31 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  simp only [wheel, hq.dvd_mul, not_or]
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

def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || gN wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

def rtB (A S t : ℕ) : Bool :=
  let g := gN (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || (decide (t * (10^21 / A) < 2*S) && (2*A*w % S == t % S) &&
    reject A S t (S-m) && reject A S t (2*S-m))

def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clM (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clP (hp : pN p) (i : ℕ) (h : 31 ≤ p := by omega) :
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

lemma residue_false (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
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
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bF,
      dF H, fOr, ← h, Nat.mul_div_cancel_left _ hs]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : rtB A S t = true := by simpa using he
  simp only [rtB, Nat.mod_eq_zero_of_dvd hg, bF, fOr,
    aT, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨hc2, hco⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dR S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change reject A S t (S-m) = true at h1
  change reject A S t (2*S-m) = true at h2
  have hm0 := mU ht hr
  have hlim := mL t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk3 : k < 3 := by
    by_contra! hk'
    have := mL S hk'
    omega
  have hcases : k = 1 ∨ k = 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hk; omega
    omega
  rcases hcases with rfl | rfl
  · rw [show S - m = t * R by omega, hre] at h1
    contradiction
  · rw [show 2 * S - m = t * R by omega, hre] at h2
    contradiction

def first (i a w b k c : ℕ) := 27 * 7^i * 17^a * w^b * k^c
def fS (i a w b k c : ℕ) :=
  40 * ψ 7 i * ψ 17 a * ψ w b * ψ k c

def pairs : List (ℕ × ℕ) :=
  [(19,23)]

def miss (A S t : ℕ) : Bool := decide (2*A ≤ S) || rtB A S t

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
  let cap := max 2 (seek A S m 11 2 16384)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (λ j ↦
    let p := l+2*j
    gN wheel p != 1 ||
      outside A S m p ||
      scan (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 7)) ((cap+1-l)/2)

def afterP (t p A S : ℕ) : Bool :=
  decide (10^21 ≤ A * (p+2)^3) || miss A S t || expand A S 3 (p+2)
      (λ q X Y ↦ decide (10^21 ≤ X * (q+2)^2) || miss X Y t)

def prefixTest (i a w b k c : ℕ) : Bool :=
  let A := first i a w b k c
  let S := fS i a w b k c
  decide (10^21 ≤ A * 64^4) ||
    O.all (λ t ↦ miss A S t || expand A S 4 64 (afterP t))

def checks (i : ℕ) : Bool :=
  pairs.all (λ z ↦ scan (λ a ↦ scan (λ b ↦
    scan (λ c ↦ prefixTest i (a+1) z.1 (b+1) z.2 (c+1)) 7) 7) 9)

def sd (i j : ℕ) := 27 * 7^i * 17^j
def sS (i j : ℕ) := 40 * ψ 7 i * ψ 17 j

def trial (i j : ℕ) := baseOK (sd i j) (sS i j) [(3,3),(7,i),(17,j)]

lemma seed_sum (i j : ℕ) : σ (sd i j) = sS i j := by
  have h7 : pN 7 := by decide
  have h17 : pN 17 := by decide
  have h17' : ¬17 ∣ 27 * 7^i := ndM h17 (by decide) (ndP h17 h7 (by decide))
  have h27 : σ (27 : ℕ) = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sdP (by decide : pN 3)]
    decide
  rw [sd, sS, sMP h17 h17' j, sMP (A := 27) h7 (by decide) i, h27]

lemma sdF (hp : pN p) (hl : 19 ≤ p) (i j : ℕ) :
    ¬ p ∣ sd i j := by
  unfold sd
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndM hp (ndM hp (ndP hp (by decide : pN 3))
    (ndP hp (by decide : pN 7)))
    (ndP hp (by decide : pN 17))

lemma start_covered (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial i j = true) :
    CV (sd i j) (sS i j) := by
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 3213 ∣ sd i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 17 (by omega : j ≠ 0))
  have hpos : 0 < sd i j := by unfold sd; positivity
  exact ⟨leD hpos hd,hd,hs,hp.1,hp.2⟩

def baseChecks (i : ℕ) : Bool :=
  scan (λ a ↦ decide (10^21 ≤ sd i (a+1) * 19 * 23 * 64^4) || trial i (a+1)) 9

-- Use one normalization per exponent to keep the kernel checks small.

set_option maxRecDepth 23000 in
set_option maxHeartbeats 18000000 in
lemma checked (hi : 1 ≤ i) (hi' : i < 12) :
    baseChecks i = true ∧ checks i = true := by
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma first_free (hw : pN w) (hk : pN k) (hp : pN p)
    (hw0 : 19 ≤ w) (hkw : w < k) (hl : k < p) (i a b c : ℕ) :
    ¬ p ∣ first i a w b k c :=
  ndM hp (ndM hp (sdF hp (by omega) i a)
    (ndP hp hw)) (ndP hp hk)

lemma first_covered (hw : pN w) (hk : pN k)
    (hw0 : 19 ≤ w) (hkw : w < k) (hk1 : k ≤ 47)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (ht : trial i a = true) (b c : ℕ) :
    CV (first i a w b k c) (fS i a w b k c) := by
  have h := start_covered hi ha ht
  have h1 := extend h hw (sdF hw (by omega) i a) b
    (by omega)
    (leT (show 4*w+61 ≤ 3213 by omega) h.lower)
  exact extend h1 hk (ndM hk (sdF hk (by omega) i a) (ndP hk hw)) c
    (by omega)
    (leT (show 4*k+61 ≤ 3213 by omega) h1.lower)

lemma first_mono {i a w b k c i' a' b' c' : ℕ}
    (hw : 19 ≤ w) (hk : 23 ≤ k) (hi : i' ≤ i) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    first i' a' 19 b' 23 c' ≤ first i a w b k c :=
  mB (mB (mB (mL 27
    (pR (by decide : 0 < 7) hi))
    (pR (by decide : 0 < 17) ha))
    ((pL hw _).trans (pR (by omega) hb)))
    ((pL hk _).trans (pR (by omega) hc))

lemma prefix_checked (hmem : (w,k) ∈ pairs)
    (hw : 19 ≤ w) (hk : 23 ≤ k) (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : first i a w b k c * 64^4 < 10^21) :
    trial i a = true ∧ prefixTest i a w b k c = true := by
  have hl : 64^4 ≤ (64:ℕ)^4 := le_rfl
  have hi' : i < 12 := by
    by_contra! h
    exact (by decide : ¬ first 12 1 19 1 23 1 * 64^4 < 10^21)
      (leLt (mB (first_mono hw hk h ha hb hc) hl) hlt)
  have ha' : a < 10 := by
    by_contra! h
    exact (by decide : ¬ first 1 10 19 1 23 1 * 64^4 < 10^21)
      (leLt (mB (first_mono hw hk hi h hb hc) hl) hlt)
  have hb' : b < 8 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 19 8 23 1 * 64^4 < 10^21)
      (leLt (mB (first_mono hw hk hi ha h hc) hl) hlt)
  have hc' : c < 8 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 19 1 23 8 * 64^4 < 10^21)
      (leLt (mB (first_mono hw hk hi ha hb h) hl) hlt)
  obtain ⟨hseeds, hchecks⟩ := checked hi hi'
  have h0 := lT.mp hchecks (w,k) hmem
  have h1 := scan_ok h0 (i := a-1) (by omega)
  have h2 := scan_ok h1 (i := b-1) (by omega)
  have h := scan_ok h2 (i := c-1) (by omega)
  rw [sC ha, sC hb,
    sC hc] at h
  have hs := scan_ok hseeds (i := a-1) (by omega)
  have hs' : sd i a * 19 * 23 * 64^4 < 10^21 :=
    leLt (mB (first_mono hw hk (le_refl i) (le_refl a) hb hc) hl) hlt
  simp only [sC ha,
    dF (nL.mpr hs'), fOr] at hs
  exact ⟨hs,h⟩

lemma miss_false (hA : CV A S) (ht : 0 < t) (hR : 1 < R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : miss A S t = false := by
  have hp : 0 < A := ltLe (by decide : 0 < 3213) hA.lower
  have hdef := hd A (mP.mpr ⟨dR _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  simp only [miss, dF (by omega : ¬ 2 * A ≤ S), hn, orB]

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
    below A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact dF (nL.mpr (ltM bound))

lemma capAdd {A S v n N T t : ℕ} (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : below A S n v = false :=
  capLt b (by omega)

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
    (ht : expand A S m lo f = true) (hp : pN p) (hl : 31 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 7)
    (hnext : S * ψ p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * ψ p e) = true := by
  let cap := max 2 (seek A S m 11 2 16384)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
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
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, bF, fOr] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 7 := by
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

set_option maxHeartbeats 2000000 in
lemma ruled_out {i a w b k c p q r s d e f g : ℕ}
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : pN k)
    (hw' : pN w) (hw0 : 19 ≤ w) (hkw : w < k) (hmem : (w,k) ∈ pairs)
    (hk0 : 23 ≤ k) (hk1 : k ≤ 47)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hpk : 64 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hlt : first i a w b k c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).properDivisors,
      x.Deficient) : False := by
  have hp0 : 64 ≤ p := by omega
  let A := first i a w b k c
  have hA : 1404081 ≤ A := first_mono hw0 hk0 hi ha hb hc
  have low2 : (q+2)^2 ≤ r^f * s^g := by
    rw [pow_two]
    exact mB (hr0.trans (lP (by omega) _))
      ((show q+2 ≤ s by omega).trans (lP (by omega) _))
  have low3 : q^3 ≤ q^e * (r^f * s^g) := by
    rw [show q^3 = q*q^2 by ring]
    exact mB (lP (by omega) _) ((pL (by omega : q ≤ q+2) _).trans low2)
  have low4 : p^4 ≤ p^d * (q^e * (r^f * s^g)) := by
    rw [show p^4 = p*p^3 by ring]
    exact mB (lP (by omega) _) ((pL (by omega : p ≤ q) _).trans low3)
  have hcap4 := leLt (mL A low4) hlt
  have hmin : first i a w b k c * 64^4 < 10^21 := leLt (mL A (pL hpk 4)) hcap4
  have E : d + (e + (f + g)) < 10 := by
    by_contra! hc
    have j := pR (by decide : 0 < 39) hc
    simp only [pow_add] at j
    exact absurd (leLt (mB hA (j.trans (by gcongr <;> omega))) hlt) (by decide)
  have hd6 : d ≤ 6 := by omega
  have he6 : e ≤ 6 := by omega
  obtain ⟨htrial,hprefix⟩ := prefix_checked hmem hw0 hk0 hi ha hb hc hmin
  have h0 := first_covered hw' hk hw0 hkw hk1 hi ha htrial b c
  obtain ⟨ndp, ndq, ndr, nds⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) := by
    and_intros
    all_goals
      repeat' first
        | exact first_free hw' hk (by assumption) hw0 hkw (by omega) i a b c
        | exact ndP (by assumption) (by assumption) (by omega)
        | refine ndM (by assumption) ?_ ?_
  -- The lower bounds for successive prefixes give the size hypotheses of grow.
  have D := mB hA (hp0.trans (lP (by omega : d ≠ 0) p))
  have E' := mB D (hp0.trans ((show p ≤ q by omega).trans (lP (by omega : e ≠ 0) q)))
  have F := mB E' (hp0.trans ((show p ≤ r by omega).trans (lP (by omega : f ≠ 0) r)))
  have pmax : p < 100000 := by
    by_contra! b
    exact absurd (leLt (mB hA (pL b 4)) hcap4) (by decide)
  have hcap3 : first i a w b k c * p^d * q^3 < 10^21 :=
    leLt (mL _ low3) (by simpa only [mulA] using hlt)
  have qmax : q < 1000000 := by
    by_contra! b
    exact absurd (leLt (mB D (pL b 3)) hcap3) (by decide)
  have c2 : A * p^d * q^e * (r^f * s^g) < 10^21 := by
    simpa only [mulA] using hlt
  have rmax : r < 10000000 := by
    by_contra! b
    have u := b.trans (lP (by omega : f ≠ 0) r)
    have v := (show 10000000 ≤ s by omega).trans (lP (by omega : g ≠ 0) s)
    exact absurd (leLt (mB E' (mB u v)) c2) (by decide)
  have smax : s < 12000000000 := by
    by_contra! b
    have u := b.trans (lP (by omega : g ≠ 0) s)
    exact absurd (leLt (mB F u) (by simpa only [mulA] using hlt : A * p^d * q^e * r^f * s^g < 10^21)) (by decide)
  have h1 := extend (A:=A) h0 hp ndp d
  have h2 := extend h1 hq ndq e
  have h3 := extend h2 hr ndr f
  have h4 := extend h3 hs nds g
  obtain ⟨t, ht, hh⟩ := small_gap h4.lower h4.factor
    (by simpa only [mulA] using hw) h4.interval
  have hsum := h4.total.symm.trans hh
  simp only [A,mulA] at hsum
  rw [← mulA 2 (first i a w b k c)] at hsum
  have htp : 0 < t := by
    simp only [O, List.mem_cons, List.not_mem_nil, orF] at ht
    omega
  have wrs := clM (clP hr f) (clP hs g)
  have wqrs := clM (clP hq e) wrs
  have hrf : 1 < r^f := ltLe hr.one_lt (lP (by omega) _)
  have hrs : 1 < r^f * s^g := ltLe hrf (lR _ (pow_pos hs.pos _))
  have hqrs : 1 < q^e * (r^f * s^g) :=
    ltLe hrs (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _))
  have hall : 1 < p^d * (q^e * (r^f * s^g)) :=
    ltLe hqrs (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have hh : fS i a w b k c * ψ p d * (ψ q e * (ψ r f * ψ s g)) =
      2 * (first i a w b k c * p^d) * (q^e * (r^f * s^g)) + t := by
    simpa only [mulA] using hsum
  have hlim3 := leLt (mL (first i a w b k c * p^d)
    (pL hq0 3)) hcap3
  have hlim2 : first i a w b k c * p^d * q^e * (q+2)^2 < 10^21 :=
    leLt (mL _ low2) (by simpa only [mulA] using hlt)
  have m0 := miss_false h0 htp hall hlt (clM (clP hp d) wqrs) hsum hdef
  have m1 := miss_false h1 htp hqrs (by simpa only [mulA] using hlt) wqrs hh
    (by simpa only [mulA] using hdef)
  have m2 := miss_false h2 htp hrs (by simpa only [mulA] using hlt) wrs
    (by simpa only [mulA] using hsum) (by simpa only [mulA] using hdef)
  simp only [prefixTest, dF (nL.mpr hmin), fOr] at hprefix
  have hrow := lT.mp hprefix t ht
  rw [m0, fOr] at hrow
  have gp : ∀ v, 2 ≤ v → v ≤ p →
      below (first i a w b k c) (fS i a w b k c) 4 v = false := by
    intro v hv hvp
    exact capAdd (cM p d (cM q e (cM r f (cL s g hv))) hvp) htp hsum
  have gq : ∀ v, 2 ≤ v → v ≤ q →
      below (first i a w b k c * p^d) (fS i a w b k c * ψ p d) 3 v = false := by
    intro v hv hvq
    exact capAdd (cM q e (cM r f (cL s g hv)) hvq) htp hh
  have h1def : fS i a w b k c * ψ p d < 2 * (first i a w b k c * p^d) := by
    simp only [miss, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at m1
    exact m1.1
  have h2def : fS i a w b k c * ψ p d * ψ q e <
      2 * (first i a w b k c * p^d * q^e) := by
    simp only [miss, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at m2
    exact m2.1
  have hp3 := leLt (mL (first i a w b k c * p^d)
    (pL (show p ≤ p+2 by omega) 3)) hlim3
  have hq2 := leLt (mL (first i a w b k c * p^d * q^e)
    (pL (show q ≤ q+2 by omega) 2)) hlim2
  unfold A at m1 m2
  have hpc := expand_ok hrow hp (by omega) hpk hcap4 (by decide) gp hd (by omega) h1def hp3
  simp only [afterP, dF (nL.mpr hlim3), m1, fOr] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 hcap3 (by decide) gq he (by omega) h2def hq2
  simp only [dF (nL.mpr hlim2), m2, fOr, Bool.false_eq_true] at hqc

lemma smaller_sum (ha : 0 < A) (hr : 1 < R)
    (hd : ∀ x ∈ (A * R).properDivisors, x.Deficient) (hx : X ∣ A) :
    σ X < 2*X := by
  have hh : X < A * R := leLt (leD ha hx)
    (by simpa using ltL hr ha)
  have hxdef := hd X (mP.mpr ⟨hx.mul_right R,hh⟩)
  have hsum := sdS (Nat.pos_of_dvd_of_pos hx ha)
  unfold Nat.Deficient at hxdef
  omega

-- Include each of the six primes once. The resulting proper divisor
-- must itself be deficient, which leaves no p below 64.
lemma next_large (hi : 1 ≤ i) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hp : pN p) (hp0 : 25 ≤ p) (hd : 1 ≤ d)
    (hr : 1 < R)
    (hdef : ∀ x ∈ (first i a 19 b 23 c * p^d * R).properDivisors, x.Deficient) :
    64 ≤ p := by
  have h19 : pN 19 := by decide
  have h23 : pN 23 := by decide
  have hX : first 1 1 19 1 23 1 ∣ first i a 19 b 23 c :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (dvd_refl 27) (pow_dvd_pow 7 hi)) (pow_dvd_pow 17 ha)) (pow_dvd_pow 19 hb))
      (pow_dvd_pow 23 hc)
  have hpos : 0 < first i a 19 b 23 c * p^d := by
    have := hp.pos
    unfold first
    positivity
  have hdef' := smaller_sum hpos hr hdef (Nat.mul_dvd_mul hX (pow_dvd_pow p hd))
  have hbase := first_covered h19 h23 le_rfl (by decide) (by decide)
    le_rfl le_rfl (by decide +kernel : trial 1 1 = true) 1 1
  have hndvd := first_free h19 h23 hp le_rfl (by decide) (by omega) 1 1 1 1
  rw [sMP hp hndvd, hbase.total] at hdef'
  have hlin : 2764800*(1+p) < 2*(1404081*p) := by
    simpa only [ψ,Nat.zero_add,pow_one,fS,first] using hdef'
  omega

end WeirdAfterTwentyThree

open WeirdAfterTwentyThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H3 := by
  intro xs ys hm _
  obtain ⟨hx,ht,hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,a⟩,
    _ | ⟨⟨a4,b⟩, _ | ⟨⟨a5,c⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,hi⟩,⟨-,rfl,ha⟩,⟨h19,rfl,hb⟩,⟨h23,rfl,hc⟩⟩ := hx
  subst h1
  rcases ys with _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
    _ | ⟨⟨s,g⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,-⟩ := ht
  suffices H : ∀ n : ℕ, n = first i a 19 b 23 c * (p^d * (q^e * (r^f * s^g))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  rintro n rfl hlt hn hdef
  have hR : 1 < q^e * (r^f * s^g) := ltLe
    (hq.one_lt.trans_le (lP (by omega : e ≠ 0) _))
    (lR _ (Nat.mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)))
  have hp64 := next_large hi ha hb hc hp hp0 hd hR (by simpa only [mulA] using hdef)
  exact ruled_out hi ha hb hc h23 h19 le_rfl (by decide) (by decide) le_rfl (by decide)
    hp hq hr hs hp64 hq0 hr0 hs0 hd he hf hg hlt hn hdef
