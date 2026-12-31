import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @menelikbaye-digitalmethod (original R1, including two lemmas below)
-- Credit: @Rahpaka and @qwe75983 (prime-free interval bounds)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/daa212ef3c41de751a5dd8f591d56ba561088311/reductions/oeis-a034878.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/daa212ef3c41de751a5dd8f591d56ba561088311/proofs/oeis-a034878.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/daa212ef3c41de751a5dd8f591d56ba561088311/proofs/oeis-a034878.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://oeis.org/A034878

/-!
# Products of consecutive composite integers that are products of factorials

For 2 ≤ k ≤ 15725, if the d ≥ 2 integers ending at k contain no prime
and their product is a product of factorials, the only possibilities
for (k,d) are (9,2), (10,3), (16,2). This proves the original equivalence
through 15725 in `initial` and gives the requested step in particular.

Use the shortest suffix of a range of lengths to force a large factorial,
and the longest to show it cannot divide. The prime that forces the
factorial need never be computed. Removing small prime powers with a gcd
gives a coprime residual whose least prime factor suffices. For fourteen
endpoints above 225 the single test fails. Separate length 2 and apply
the same test starting at length 3. Below 226 a short closure argument
settles three products that pass the necessary divisibility tests.
-/

namespace OMA.FactorialSuffix

/-- Each prime divisor of a product of factorials forces its entire factorial. -/
theorem forced {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (h : p ∣ (l.map Nat.factorial).prod) :
    p.factorial ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h
    exact (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons] at h ⊢
    rcases hp.dvd_mul.mp h with hm|ht
    · exact (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp hm)).trans (dvd_mul_right _ _)
    · exact (ih ht).trans (dvd_mul_left _ _)

private theorem extend (k : ℕ) {d e : ℕ} (h : d ≤ e) :
    k.descFactorial d ∣ k.descFactorial e := by
  rw [← Nat.descFactorial_mul_descFactorial h]
  exact dvd_mul_left _ _

private theorem gcd_trial {x r : ℕ} (hr : 1 ≤ r) (hl : r < x) (hu : x < (r + 1)^2) :
    Nat.gcd x r.factorial = 1 ↔ x.Prime := by
  refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt hl⟩
  have hf := (Nat.coprime_factorial_iff (show x ≠ 1 by omega)).mp hc
  by_contra hn
  have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hn
  exact (Nat.not_le_of_gt hu) ((Nat.pow_le_pow_left hf 2).trans hs)

-- A divisor of the shortest product forces a factorial in the longest.
-- Strip off small prime powers in one gcd. A leftover y > 1 coprime
-- to (t-1)! has a prime factor ≥ t. Only these two facts about y matter.
private def obstruction (x z t : ℕ) : Bool :=
  let f := (t-1).factorial
  let y := x / Nat.gcd x (f^14)
  decide (¬ t.factorial ∣ z) && decide (1 < y) && (Nat.gcd y f == 1)

private def blocks (k lo hi : ℕ) : Bool :=
  [17, 23, 31, 45, 11, 7, 13, 29, 3, 5, 19, 37, 41, 43].any (obstruction (k.descFactorial lo) (k.descFactorial hi))

private theorem exclude {k d lo hi : ℕ}
    (h : blocks k lo hi = true) (hlo : lo ≤ d) (hhi : d ≤ hi)
    (l : List ℕ) (he : k.descFactorial d = (l.map Nat.factorial).prod) : False := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  let x := k.descFactorial lo
  let y := x / Nat.gcd x ((t-1).factorial ^ 14)
  have htest : (decide (¬ t.factorial ∣ k.descFactorial hi) && decide (1 < y) &&
      (Nat.gcd y (t-1).factorial == 1)) = true := ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htest
  obtain ⟨⟨hn, hy⟩, hcy⟩ := htest
  have hy1 : y ≠ 1 := by omega
  have hp := Nat.minFac_prime hy1
  have hgt := (Nat.coprime_factorial_iff hy1).mp hcy
  have hyx : y ∣ x := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hd : y.minFac ∣ k.descFactorial d :=
    (Nat.minFac_dvd y).trans (hyx.trans (extend k hlo))
  rw [he] at hd
  have hf := forced hp l hd
  rw [← he] at hf
  exact hn (((Nat.factorial_dvd_factorial (show t ≤ y.minFac by omega)).trans hf).trans (extend k hhi))

-- If a product of factorials divides one of these three integers then
-- all its partial products do too. The following set is closed under
-- adjoining any possible factorial, but excludes all three integers.
private def partials : List ℕ :=
  [1,2,4,6,8,12,16,24,32,36,48,72,96,120,144,216,240,288,432,480,720,1296,1440,5040,10080]

private theorem stable : partials.all (fun v => Nat.allLTTR 9 (fun a _ =>
    let t := a.factorial*v
    decide ((t ∣ 600 ∨ t ∣ 6480 ∨ t ∣ 50400) → t ∈ partials))) = true := by
  decide +kernel

private theorem smallImpossible (l : List ℕ)
    (h : (l.map Nat.factorial).prod = 600 ∨
         (l.map Nat.factorial).prod = 6480 ∨
         (l.map Nat.factorial).prod = 50400) : False := by
  let z := (l.map Nat.factorial).prod
  have hle : z < Nat.factorial 9 := by
    have : Nat.factorial 9 = 362880 := by decide
    unfold z
    omega
  have mem (w : List ℕ) (hd : (w.map Nat.factorial).prod ∣ z) :
      (w.map Nat.factorial).prod ∈ partials := by
    induction w with
    | nil => exact (by decide : 1 ∈ partials)
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons] at hd ⊢
      have ha : a < 9 := by
        by_contra hn
        have hh := (Nat.factorial_dvd_factorial (Nat.le_of_not_lt hn)).trans
          ((dvd_mul_right _ _).trans hd)
        have hz : 0 < z := by unfold z; omega
        exact hle.not_ge (Nat.le_of_dvd hz hh)
      have hw := ih ((dvd_mul_left _ _).trans hd)
      have aux := Nat.allLTTR_eq_true.mp (List.all_eq_true.mp stable _ hw) a ha
      apply of_decide_eq_true aux
      change z = 600 ∨ z = 6480 ∨ z = 50400 at h
      rcases h with h|h|h
      · exact Or.inl (h ▸ hd)
      · exact Or.inr (Or.inl (h ▸ hd))
      · exact Or.inr (Or.inr (h ▸ hd))
  have hz := mem l (dvd_refl _)
  rcases h with h|h|h <;> rw [h] at hz <;> exact (by decide : ¬ _ ∈ partials) hz

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 11 then decide p.Prime
  else if p ≤ 125 then Nat.gcd p (Nat.factorial 11) == 1
  else Nat.gcd p (Nat.factorial 125) == 1

private theorem primeCheck_sound {p : ℕ} (hu : p < 15876) (h : primeCheck p = true) :
    p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · split at h
    · exact (gcd_trial (by decide : 1 ≤ 11) (by omega : 11 < p) (by omega)).mp (eq_of_beq h)
    · exact (gcd_trial (by decide : 1 ≤ 125) (by omega : 125 < p) (by omega)).mp (eq_of_beq h)

private def prior : ℕ → ℕ → ℕ
  | 0, n => n
  | s+1, n => if primeCheck n then n else prior s (n-1)

private def shortCase (k d : ℕ) : Bool :=
  decide (d < 2 ∨ (k = 9 ∧ d = 2) ∨ (k = 10 ∧ d = 3) ∨ (k = 16 ∧ d = 2) ∨
     k.descFactorial d = 600 ∨ k.descFactorial d = 6480 ∨ k.descFactorial d = 50400) ||
   blocks k d d

private def check (k : ℕ) : Bool :=
  let p := prior 42 k
  decide (p ≤ k ∧ k < 15876) && primeCheck p &&
    (decide (k-p < 2) || blocks k 2 (k-p) ||
     (blocks k 2 2 && blocks k 3 (k-p)) ||
     (decide (k ≤ 225) && Nat.allLTTR (k-p+1) (fun d _ => shortCase k d)))

private theorem sound {k d : ℕ} (hd : 2 ≤ d)
    (gap : ∀ p : ℕ, k-d < p → p ≤ k → ¬ p.Prime)
    (h : check k = true) (l : List ℕ)
    (he : k.descFactorial d = (l.map Nat.factorial).prod) :
    (k = 9 ∧ d = 2) ∨ (k = 10 ∧ d = 3) ∨ (k = 16 ∧ d = 2) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpk,hk⟩,hc⟩, h⟩ := h
  have hp := primeCheck_sound (by omega : prior 42 k < 15876) hc
  have hcut : prior 42 k ≤ k-d := le_of_not_gt fun hl => gap _ hl hpk hp
  have hb : d ≤ k - prior 42 k := by have := hp.pos; omega
  rcases h with ((hs|ha)|⟨hb2,hb3⟩)|⟨_,hf⟩
  · omega
  · exact (exclude ha hd hb l he).elim
  · by_cases ht : d ≤ 2
    · exact (exclude hb2 hd ht l he).elim
    · exact (exclude hb3 (by omega) hb l he).elim
  · have v := Nat.allLTTR_eq_true.mp hf d (by omega)
    simp only [shortCase, Bool.or_eq_true, decide_eq_true_eq] at v
    rcases v with (hv|hv|hv|hv|hv)|hblock
    · omega
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
    · rw [he] at hv
      exact (smallImpossible l hv).elim
    · exact (exclude hblock (le_refl _) (le_refl _) l he).elim

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem tests : Nat.allLTTR 15724 (fun i _ => check (i+2)) = true := by decide +kernel

theorem classify {k d : ℕ} (hk : 2 ≤ k) (hu : k ≤ 15725) (hd : 2 ≤ d)
    (gap : ∀ p : ℕ, k-d < p → p ≤ k → ¬ p.Prime)
    (l : List ℕ) (he : k.descFactorial d = (l.map Nat.factorial).prod) :
    (k = 9 ∧ d = 2) ∨ (k = 10 ∧ d = 3) ∨ (k = 16 ∧ d = 2) := by
  apply sound hd gap _ l he
  have h := Nat.allLTTR_eq_true.mp tests (k-2) (by omega)
  simpa only [Nat.sub_add_cancel hk] using h

end OMA.FactorialSuffix

namespace OMA.FactorialSuffix
open OMA.S_oeis_a034878

-- The next two lemmas are from the original R1 reduction.
private theorem jp_in_sequence {k : ℕ} (hk : 1 ≤ k) (hk₂ : k ≠ 2)
    (hjp : IsJordanPolya k) : InA034878 k := by
  by_cases hk₁ : k = 1
  · subst k
    exact ⟨[], by simp, by decide⟩
  have hk₃ : 3 ≤ k := by omega
  obtain ⟨l, hl⟩ := hjp
  refine ⟨(k - 1) :: l, ?_, ?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have hd : m.factorial ∣ k := by
        rw [← hl]
        exact List.dvd_prod (List.mem_map.mpr ⟨m, hm, rfl⟩)
      have hle := Nat.le_of_dvd (by omega : 0 < k) hd
      by_contra! hkm
      exact (not_lt_of_ge (Nat.le_trans (Nat.factorial_le hkm) hle))
        (Nat.lt_factorial_self hk₃)
  · simp only [List.map_cons, List.prod_cons, hl]
    rw [Nat.mul_comm, Nat.mul_factorial_pred (by omega : k ≠ 0)]

private theorem split_at_prime {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hd : p ∣ (l.map Nat.factorial).prod) :
    ∃ m ∈ l, p ≤ m ∧ ∃ rest : List ℕ,
      (l.map Nat.factorial).prod = m.factorial * (rest.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact ⟨a, by simp, hp.dvd_factorial.mp ha, l, rfl⟩
    · obtain ⟨m, hm, hpm, rest, hrest⟩ := ih ht
      refine ⟨m, List.mem_cons_of_mem _ hm, hpm, a :: rest, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      rw [hrest, Nat.mul_left_comm a.factorial]

/-- The classification yields the original equivalence on an initial interval. -/
theorem initial {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 15725) :
    InA034878 k ↔ (IsJordanPolya k ∧ k ≠ 2) ∨ k = 9 ∨ k = 10 := by
  constructor
  · rintro ⟨l,hl,he⟩
    by_cases h1 : k = 1
    · subst k
      exact Or.inl ⟨⟨[], by decide⟩, by decide⟩
    have hk2 : 2 ≤ k := by omega
    let p := Nat.findGreatest Nat.Prime k
    have hp : p.Prime := Nat.findGreatest_spec hk2 Nat.prime_two
    have hpk : p ≤ k := Nat.findGreatest_le _
    have hd : p ∣ (l.map Nat.factorial).prod := by
      rw [he]
      exact hp.dvd_factorial.mpr hpk
    obtain ⟨m, hm, hpm, rest, hrest⟩ := split_at_prime hp l hd
    have hmk := hl m hm
    have hm2 := hp.two_le
    have hprod : k.descFactorial (k-m) = (rest.map Nat.factorial).prod := by
      have hfac := Nat.factorial_mul_descFactorial (show k-m ≤ k by omega)
      rw [Nat.sub_sub_self hmk.le, ← he, hrest] at hfac
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hfac
    by_cases hlen : k-m = 1
    · rw [hlen, Nat.descFactorial_one] at hprod
      exact Or.inl ⟨⟨rest, hprod.symm⟩, by omega⟩
    have gap : ∀ q : ℕ, k-(k-m) < q → q ≤ k → ¬ q.Prime := by
      intro q hq hqk
      exact Nat.findGreatest_is_greatest (show p < q by omega) hqk
    rcases classify hk2 hu (by omega : 2 ≤ k-m) gap rest hprod with hx|hx|hx
    · exact Or.inr (Or.inl hx.1)
    · exact Or.inr (Or.inr hx.1)
    · rw [hx.1]
      exact Or.inl ⟨⟨[2,2,2,2], by decide⟩, by decide⟩
  · rintro (⟨hjp,h2⟩|rfl|rfl)
    · exact jp_in_sequence hk h2 hjp
    · exact ⟨[7,3,3,2], by decide, by decide⟩
    · exact ⟨[7,6], by decide, by decide⟩

end OMA.FactorialSuffix

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro k d p m hlo hhi _ _ hd _ gap _ _ _ _ _ ⟨l, he⟩
  have h := OMA.FactorialSuffix.classify (k:=k) (by omega) (by omega) hd gap (m :: l)
    (by simpa only [List.map_cons, List.prod_cons] using he)
  omega
