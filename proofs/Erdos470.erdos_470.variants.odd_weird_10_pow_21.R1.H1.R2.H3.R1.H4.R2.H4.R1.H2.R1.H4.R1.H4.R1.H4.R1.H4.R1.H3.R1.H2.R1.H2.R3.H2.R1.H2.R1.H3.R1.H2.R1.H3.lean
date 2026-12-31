import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Fang, Theorem 1.1. Prefix 3³·7·11ᵃ·19ᵇ with five more primes ≥ 75.
For residual two-prime cofactors R with sum T, bound their least prime
by 2T/(T−R) and check its divisibility constraints on R and T.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of four small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2079.
open Bool renaming and_eq_true → aT
open Nat renaming
  not_le → nL, le_mul_of_pos_right → lR,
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

namespace WeirdNineteenFive
variable {A P R k u S q B a p v b e n N c T i U j t V m : ℕ}

open List renaming nodup_cons → nC
open Nat renaming properDivisors → pD, mod_eq_zero_of_dvd → mD, add_le_add_right → aR
alias dF := decide_eq_false
alias dR := dvd_mul_right
alias ofT := of_decide_eq_true
alias bF := bne_self_eq_false
alias dT := decide_eq_true_eq
-- totalD = σ, sigmaPE = ψ, ValidIvs = IV, firstSum = fS, Covered = CV.
open Bool renaming false_eq_true → fT
open Nat renaming Prime → pN
open Finset renaming sum_insert → sI, sdiff_subset → dS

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

def im (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (imr (xs.length + ys.length + 1) xs ys []).reverse

lemma vim {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : IV S xs) (hys : IV S ys) :
    IV S (im xs ys) :=
  λ j hj ↦ vimr _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stI (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  im ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma vsub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : IV A ivs) :
    IV B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma vst {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : IV S ivs) :
    IV (insert x S) (stI ivs x) := by
  refine vim (vsub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sI (λ u ↦ hx (hT u)), hs]; omega

def ssI : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stI (ssI xs) x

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
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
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

/- ### Subset sums grow along a coprime prime power (threshold 27) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ σ A → ∃ U ⊆ (pD A), ∑ d ∈ U, d = t

def O : List ℕ := [2, 5, 6, 26]

def bad (b : ℕ) : Bool := O.contains b
def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

lemma srep (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ (pD B), ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [mP]
    exact ⟨dvd_trans (dM hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

lemma halfC (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : pN q) (hqA : ¬ q ∣ A)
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
    · exact srep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      have g := mL q hmono
      refine Nat.le_of_mul_le_mul_left ?_ hq.pos
      simp only [Nat.mul_add] at g ⊢
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs,hUs,hVsum]; omega⟩

lemma step (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : pN q) (hqA : ¬ q ∣ A) (hP : PP A)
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
    have smallHalf := halfC hA hP0 hq hqA (dR A _) hAleB hP ih h1 h2 hmono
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

lemma grow (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * σ A)
    (hq : pN q) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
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

lemma dbLt : ∀ {x : ℕ} {l : List ℕ}, db (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [db, aT, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (dbLt h.2 z hz) h.1

lemma dbN : ∀ {l : List ℕ}, db l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine nC.mpr ⟨λ hx ↦ lt_irrefl x (dbLt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [db, aT] at h
      exact dbN h.2

def md : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: md xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => md (L.map (λ d ↦ d * p ^ (a + 1))) (ppowD p L a)

def ds (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ ppowD pe.1 acc pe.2) [1]

def bOk (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  db (ds fs) &&
  ((ds fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    ctB [(27, S - P - 27)] (ssI ((ds fs).filter (λ d ↦ decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

lemma ppB {fs : List (ℕ × ℕ)} (hS : σ P = S)
    (hok : bOk P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * σ P := by
  unfold bOk at hok
  simp only [aT, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact ofT hr⟩
  have hv : IV (pD P)
      (ssI ((ds fs).filter (λ d ↦ decide (d < P)))) := by
    refine vsub ?_ (vss _ ((dbN hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := ofT (List.all_eq_true.mp hdv d hd)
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

lemma ndP (hq : pN q) (hp : pN p) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure CV (A S : ℕ) : Prop where
  lower : 2079 ≤ A
  factor : 2079 ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * σ A

lemma extC (h : CV A S) (hp : pN p)
    (hnd : ¬ p ∣ A) (e : ℕ) (hlo : 19 ≤ p := by omega) (hsize : 4*p+61 ≤ A := by omega) :
    CV (A * p^e) (S * ψ p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lR _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma sg (hn : 2079 ≤ n) (hd : 2079 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ O, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ (pD n), d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ (pD n), ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply srep hd hn h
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

def whl : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67

-- Euclidean coefficient, checked by the congruence in residueTest.
def cf (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else cf m k y (x % y) v (u + m - (x / y * v) % m)

lemma whOk (hq : pN q) (hl : 69 ≤ q) : whl.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold whl
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 69 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

def sc (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && sc f n

lemma scOk {f : ℕ → Bool} {n : ℕ} (h : sc f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sc, aT] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- An exact two-prime cofactor supplies a small divisor. If its
-- exponent is one, its successor divides the required divisor sum.
def ex2 (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    sc (λ j ↦
      let r := lo+j
      R % r != 0 || (R % (r^2) != 0 && T % (r+1) != 0)) (cap+1-lo)

def rej (lo A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || gN whl R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || ex2 lo R ((2*A*R+t)/S)

def rtB (lo A S t : ℕ) : Bool :=
  let g := gN (2*A) S
  let w := cf S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || ((2*A*w % S == t % S) && decide (t * (10^21 / A) < 2*S) &&
    rej lo A S t (S-m) && rej lo A S t (2*S-m))

def Cl (R T : ℕ) : Prop :=
  whl.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clM (h : Cl R T) (k : Cl U V) :
    Cl (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clP (hp : pN p) (i : ℕ) (h : 69 ≤ p := by omega) :
    Cl (p^i) (ψ p i) := by
  refine ⟨(whOk hp h).pow_right i, ?_⟩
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

lemma rtF {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Cl R T)
    (h : S*T = 2*A*R+t) (hxtra : ex2 lo R T = false) : rtB lo A S t = false := by
  let w := cf S 90 (2*A) S 1 0 * (t / gN (2*A) S)
  let m := t*w % S
  have hg : gN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : rej lo A S t (t * R) = false := by
    have hcop : gN whl R = 1 := hw.1
    have H := Nat.not_lt.mpr (mL t hcap)
    simp only [rej, Nat.mul_div_cancel_left _ ht, hcop, bF,
      dF H, fOr, ← h, Nat.mul_div_cancel_left _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : rtB lo A S t = true := by simpa using he
  simp only [rtB, mD hg, bF, fOr,
    aT, beq_iff_eq, dT] at hx
  obtain ⟨⟨⟨hco, hc2⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dR S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change rej lo A S t (S-m) = true at h1
  change rej lo A S t (2*S-m) = true at h2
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

def first (k a b c : ℕ) := 189 * 11^a * 19^b * k^c
def fS (k a b c : ℕ) := 320 * ψ 11 a * ψ 19 b * ψ k c

def miss (lo A S t : ℕ) : Bool := decide (2*A ≤ S) || rtB lo A S t

def bl (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outB (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || bl A S m n

-- The guess is used only if the bound itself is certified.
def guess (A S m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x =>
    if outB A S m (x/2) then guess A S m fuel (x/2) else x

def xp (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := guess A S m 9 8192
  outB A S m cap && sc (λ j ↦
    let p := lo+j
    gN whl p != 1 || outB A S m p ||
      sc (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1))) 6) (cap-lo)

def aP (t p A S : ℕ) : Bool :=
  decide (10^21 ≤ A * (p+2)^3) || miss 0 A S t || xp A S 3 (p+2)
    (λ q X Y ↦ decide (10^21 ≤ X * (q+2)^2) || miss (q+2) X Y t)

def prefixTest (k A S : ℕ) : Bool :=
  decide (10^21 ≤ A * (k+2)^4) ||
    O.all (λ t ↦ miss 0 A S t || xp A S 4 (k+2) (aP t))

def row (a b : ℕ) : Bool :=
  let A := 189 * 11^a * 19^b
  let S := 320 * ψ 11 a * ψ 19 b
  decide (10^21 ≤ A * 75^5) || xp A S 5 75 prefixTest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
lemma allPrefix :
    sc (λ a ↦ sc (λ b ↦ row (a+1) (b+1)) 7) 9 = true :=
  by decide +kernel

set_option maxRecDepth 6000 in
lemma base_cases : ∀ i, i < 9 →
    bOk (189 * 11^(i+1)) (320 * ψ 11 (i+1)) [(3,3),(7,1),(11,i+1)] = true :=
  by decide +kernel

lemma scV (ha : 1 ≤ a) (ha' : a < 10) :
    CV (189 * 11^a) (320 * ψ 11 a) := by
  have h189 : σ (189 : ℕ) = 320 := by
    rw [show (189 : ℕ) = 3^3 * 7^1 by decide,
      sMP (A := 3^3) (by decide : pN 7) (by decide) 1,
      sdP (by decide : pN 3)]
    decide
  have hs : σ (189 * 11^a) = 320 * ψ 11 a := by
    rw [sMP (A := 189) (by decide : pN 11) (by decide) a, h189]
  have test := base_cases (a-1) (by omega)
  rw [sC ha] at test
  have hp := ppB hs test
  have hd : 2079 ∣ 189 * 11^a :=
    Nat.mul_dvd_mul (dvd_refl 189) (dvd_pow_self 11 (by omega : a ≠ 0))
  exact ⟨leD (mU (by decide) (pow_pos (by decide) _)) hd,
    hd, hs, hp.1, hp.2⟩

lemma start_free (hp : pN p) (hl : 19 ≤ p) (a : ℕ) :
    ¬ p ∣ 189 * 11^a := by
  rw [show (189 : ℕ) = 3^3 * 7^1 by decide]
  exact ndM hp (ndM hp (ndP hp (by decide : pN 3) (by omega))
    (ndP hp (by decide : pN 7) (by omega)))
    (ndP hp (by decide : pN 11) (by omega))

lemma first_free (hk : pN k) (hp : pN p) (hk0 : 37 ≤ k)
    (hl : k < p) (a b c : ℕ) : ¬ p ∣ first k a b c :=
  ndM hp (ndM hp (start_free hp (by omega) a)
    (ndP hp (by decide : pN 19) (by omega)))
    (ndP hp hk (by omega))

lemma first_covered (hk : pN k) (hk0 : 37 ≤ k) (hk1 : k ≤ 2000)
    (ha : 1 ≤ a) (ha' : a < 10) {b : ℕ} (hb : 1 ≤ b) (c : ℕ) : CV (first k a b c) (fS k a b c) := by
  have h := scV ha ha'
  have u : pN 19 := by decide
  have h1 := extC h u (start_free u le_rfl a) b
    (by decide)
    (leT (by decide : 4*19+61 ≤ 2079) h.lower)
  have hmin : 39501 ≤ 189 * 11^a * 19^b :=
    mB (mL 189 (pR (by decide : 0 < 11) ha))
      (pR (by decide : 0 < 19) hb)
  exact extC h1 hk (ndM hk (start_free hk (by omega) a) (ndP hk u (by omega))) c
    (by omega) (show 4*k+61 ≤ 189 * 11^a * 19^b by omega)

lemma first_mono (hk : 37 ≤ k) (ha : i ≤ a)
    (hb : j ≤ b) (hc : m ≤ c) : first 37 i j m ≤ first k a b c :=
  mB (mB (mL _
    (pR (by decide : 0 < 11) ha))
    (pR (by decide : 0 < 19) hb))
    ((pL hk _).trans (pR (by omega) hc))

lemma prefix_checked (hk0 : 37 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : first k a b c * (k+2)^4 < 10^21) : a < 10 ∧ c ≤ 6 ∧ row a b = true := by
  have hl : 39^4 ≤ (k+2)^4 := pL (by omega) _
  have ha' : a < 10 := by
    by_contra! h
    exact (by decide : ¬ first 37 10 1 1 * 39^4 < 10^21)
      (leLt (mB (first_mono hk0 h hb hc) hl) hlt)
  have hb' : b < 8 := by
    by_contra! h
    exact (by decide : ¬ first 37 1 8 1 * 39^4 < 10^21)
      (leLt (mB (first_mono hk0 ha h hc) hl) hlt)
  have hc' : c < 7 := by
    by_contra! h
    exact (by decide : ¬ first 37 1 1 7 * 39^4 < 10^21)
      (leLt (mB (first_mono hk0 ha hb h) hl) hlt)
  have h1 := scOk allPrefix (i := a-1) (by omega)
  have h2 := scOk h1 (i := b-1) (by omega)
  rw [sC ha, sC hb] at h2
  exact ⟨ha',by omega,h2⟩

lemma miss_false {lo A S t R T : ℕ} (hA : CV A S) (ht : 0 < t) (hR : 1 < R)
    (hc : A * R < 10^21) (hw : Cl R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) (hxtra : ex2 lo R T = false) :
    miss lo A S t = false := by
  have hp : 0 < A := ltLe (by decide : 0 < 2079) hA.lower
  have hdef := hd A (mP.mpr ⟨dR _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  rw [hA.total] at hsplit
  have hn := rtF hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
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

lemma cL (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RC v 1 (p^e) (ψ p e) :=
  ⟨hv, by simpa only [pow_one] using lS (gB hv hp e)⟩

lemma cM (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RC v n N T) :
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

lemma cA (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : bl A S n v = false :=
  capLt b (by omega)

lemma xpO {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : xp A S m lo f = true) (hp : pN p) (hl : 69 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 6) : f p (A * p^e) (S * ψ p e) = true := by
  let cap := guess A S m 9 8192
  have hcap2 : 2 ≤ cap := by
    have aux : ∀ n x : ℕ, 2^(n+1) ≤ x → 2 ≤ guess A S m n x := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih =>
        intro x hx
        rw [pow_succ] at hx
        rw [guess]
        split
        · exact ih _ (by omega)
        · have : 0 < (2:ℕ)^(n+1) := by positivity
          omega
    exact aux 9 8192 (by decide)
  simp only [xp, aT] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outB A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mL A (pL hvp m)) hs
    simp only [outB, dF (nL.mpr hsm), hgeo v hv hvp, orB]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scOk ht.2 (i := p-lo) (show p-lo < cap-lo by omega)
  have hw : gN whl p = 1 := whOk hp hl
  simp only [Nat.add_sub_of_le hlo, hout p (by omega) le_rfl,
    hw, bF, fOr] at hx
  have hd := scOk hx (i := e-1) (by omega)
  rwa [sC he] at hd

lemma e2F {lo r s f g : ℕ} (hr : pN r)
    (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) :
    ex2 lo (r^f * s^g) (ψ r f * ψ s g) = false := by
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
  have hh : ex2 lo R T = true := by simpa using h
  simp only [ex2, aT, dT] at hh
  obtain ⟨⟨⟨-,ht⟩,-⟩,hsn⟩ := hh
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hx := scOk hsn (i := r-lo) (by omega)
  simp only [Nat.add_sub_of_le hr0, mD hdiv, bF,
    fOr, aT] at hx
  rcases Nat.eq_or_lt_of_le hf with he | he
  · have hd : r+1 ∣ T := by
      have h1 : ψ r f = r+1 := by rw [← he]; simp [ψ, add_comm]
      unfold T
      rw [h1]
      exact dR _ _
    simpa only [mD hd, bF, fT] using hx.2
  · have hd : r^2 ∣ R := (pow_dvd_pow r he).mul_right _
    simpa only [mD hd, bF, fT] using hx.1

set_option maxHeartbeats 3000000 in
lemma ruled_out {k a b c p q r s d e f g : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : pN k)
    (hk75 : 75 ≤ k)
    (hp : pN p) (hq : pN q) (hr : pN r) (hs : pN s)
    (hpk : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hlt : first k a b c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first k a b c * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first k a b c * (p^d * (q^e * (r^f * s^g)))).properDivisors,
      x.Deficient) : False := by
  have hk0 : 37 ≤ k := by omega
  have hp0 : 39 ≤ p := by omega
  let A := first k a b c
  have hA : 1461537 ≤ A := first_mono hk0 ha hb hc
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
  have hmin : first k a b c * (k+2)^4 < 10^21 := leLt (mL A (pL hpk 4)) hcap4
  have E : d + (e + (f + g)) < 10 := by
    by_contra! hc
    have j := pR (by decide : 0 < 39) hc
    simp only [pow_add] at j
    exact absurd (leLt (mB hA (j.trans (by gcongr <;> omega))) hlt) (by decide)
  have hd6 : d ≤ 6 := by omega
  have he6 : e ≤ 6 := by omega
  let X := 189 * 11^a * 19^b
  let Y := 320 * ψ 11 a * ψ 19 b
  have hlow : 39501 ≤ X :=
    mB (mL 189 (pR (by decide : 0 < 11) ha))
      (pR (by decide : 0 < 19) hb)
  have hcap : X * k^5 < 10^21 := by
    rw [show X*k^5 = X*k*k^4 by ring]
    exact leLt (mB
      (mL X (lP (by omega : c ≠ 0) k))
      (pL (show k ≤ k+2 by omega) 4)) hmin
  have hk1 : k ≤ 2000 := by
    by_contra! h
    exact (by decide : ¬ 39501 * 2001^5 < 10^21)
      (leLt (mB hlow (pL h 5)) hcap)
  obtain ⟨ha',hc6,hrow⟩ := prefix_checked hk0 ha hb hc hmin
  have h0 := first_covered hk hk0 hk1 ha ha' hb c
  obtain ⟨ndp, ndq, ndr, nds⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) := by
    and_intros
    all_goals
      repeat' first
        | exact first_free hk (by assumption) (by omega) (by omega) a b c
        | exact ndP (by assumption) (by assumption) (by omega)
        | refine ndM (by assumption) ?_ ?_
  -- The lower bounds for successive prefixes give the size hypotheses of grow.
  have D := mB hA (hp0.trans (lP (by omega : d ≠ 0) p))
  have E' := mB D (hp0.trans ((show p ≤ q by omega).trans (lP (by omega : e ≠ 0) q)))
  have F := mB E' (hp0.trans ((show p ≤ r by omega).trans (lP (by omega : f ≠ 0) r)))
  have pmax : p < 100000 := by
    by_contra! b
    exact absurd (leLt (mB hA (pL b 4)) hcap4) (by decide)
  have hcap3 : first k a b c * p^d * q^3 < 10^21 :=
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
  have h1 := extC (A:=A) h0 hp ndp d
  have h2 := extC h1 hq ndq e
  have h3 := extC h2 hr ndr f
  have h4 := extC h3 hs nds g
  obtain ⟨t, ht, hh⟩ := sg h4.lower h4.factor
    (by simpa only [mulA] using hw) h4.interval
  have ht0 : 0 < t := by
    simp only [O, List.mem_cons,nnL,orF] at ht
    omega
  have hsmall := leLt (mL X (pL hk75 5)) hcap
  change (decide (10^21 ≤ X * 75^5) || xp X Y 5 75 prefixTest) = true at hrow
  simp only [dF (nL.mpr hsmall), fOr] at hrow
  have hgeo : ∀ v, 2 ≤ v → v ≤ k → bl X Y 5 v = false := by
    intro v hv hvk
    apply cA (cM k c hvk (cM p d (by omega) (cM q e (by omega) (cM r f (by omega) (cL s g hv (by omega)))))) ht0
    simpa only [A,X,Y,first,fS,mulA] using h4.total.symm.trans hh
  have hprefix := xpO hrow hk (by omega) hk75 hcap hgeo hc hc6
  have hsum := h4.total.symm.trans hh
  simp only [A,mulA] at hsum
  rw [← mulA 2 (first k a b c)] at hsum
  have htp : 0 < t := by
    simp only [O, List.mem_cons, nnL, orF] at ht
    omega
  have wrs := clM (clP hr f) (clP hs g)
  have wqrs := clM (clP hq e) wrs
  have hrf : 1 < r^f := ltLe hr.one_lt (lP (by omega) _)
  have hrs : 1 < r^f * s^g := ltLe hrf (lR _ (pow_pos hs.pos _))
  have hqrs : 1 < q^e * (r^f * s^g) :=
    ltLe hrs (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _))
  have hall : 1 < p^d * (q^e * (r^f * s^g)) :=
    ltLe hqrs (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have hh : fS k a b c * ψ p d * (ψ q e * (ψ r f * ψ s g)) =
      2 * (first k a b c * p^d) * (q^e * (r^f * s^g)) + t := by
    simpa only [mulA] using hsum
  have hlim3 := leLt (mL (first k a b c * p^d)
    (pL hq0 3)) hcap3
  have hlim2 : first k a b c * p^d * q^e * (q+2)^2 < 10^21 :=
    leLt (mL _ low2) (by simpa only [mulA] using hlt)
  have m0 := miss_false (lo := 0) h0 htp hall hlt (clM (clP hp d) wqrs) hsum hdef (by simp [ex2])
  have m1 := miss_false (lo := 0) h1 htp hqrs (by simpa only [mulA] using hlt) wqrs hh
    (by simpa only [mulA] using hdef) (by simp [ex2])
  have m2 := miss_false h2 htp hrs (by simpa only [mulA] using hlt) wrs
    (by simpa only [mulA] using hsum) (by simpa only [mulA] using hdef)
    (e2F hr hr0 (by omega) hf)
  change prefixTest k (first k a b c) (fS k a b c) = true at hprefix
  simp only [prefixTest, dF (nL.mpr hmin), fOr] at hprefix
  have hrow := List.all_eq_true.mp hprefix t ht
  rw [m0, fOr] at hrow
  have gp : ∀ v, 2 ≤ v → v ≤ p →
      bl (first k a b c) (fS k a b c) 4 v = false := by
    intro v hv hvp
    exact cA (cM p d hvp (cM q e (by omega) (cM r f (by omega) (cL s g hv (by omega))))) htp hsum
  have gq : ∀ v, 2 ≤ v → v ≤ q →
      bl (first k a b c * p^d) (fS k a b c * ψ p d) 3 v = false := by
    intro v hv hvq
    exact cA (cM q e hvq (cM r f (by omega) (cL s g hv (by omega)))) htp hh
  unfold A at m1 m2
  have hpc := xpO hrow hp (by omega) hpk hcap4 gp hd hd6
  simp only [aP, dF (nL.mpr hlim3), m1, fOr] at hpc
  have hqc := xpO hpc hq (by omega) hq0 hcap3 gq he he6
  simp only [dF (nL.mpr hlim2), m2, fOr, fT] at hqc

end WeirdNineteenFive

open WeirdNineteenFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro xs ys hm _
  obtain ⟨hx,ht,hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,e2⟩, _ | ⟨⟨a3,a⟩,
    _ | ⟨⟨a4,b⟩, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-,rfl,-,h1⟩,⟨-,rfl,-,h2⟩,⟨-,rfl,ha⟩,⟨-,rfl,hb⟩⟩ := hx
  subst h1; subst h2
  rcases ys with _ | ⟨⟨k,c⟩, _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩,
    _ | ⟨⟨r,f⟩, _ | ⟨⟨s,g⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hk0,-,hk,-,hc,hp0,-,hp,-,hd,hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,-⟩ := ht
  suffices H : ∀ n : ℕ, n = first k a b c * (p^d * (q^e * (r^f * s^g))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  rintro n rfl hlt hw hdef
  exact ruled_out ha hb hc hk hk0 hp hq hr hs
    hp0 hq0 hr0 hs0 hd he hf hg hlt hw hdef
