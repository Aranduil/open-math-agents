import OMAStatements.S_oeis_a338441

-- Reduction oeis-a338441.R3 of A338441.
-- Credit: @Valdemar1703

/-!
# Sifting multiples of d in the squarefree triple sequence

First prove an unconditional result. Let C count the indices i < n with
f i ≤ n and d ∣ f i. For every fixed squarefree d and every k, eventually
n^k ≤ C^(k+1). See abundant.

We use the factorization f i = x i * x (i+1) * x (i+2). The group of
primes starting at i has product x (i+2), with two ones for padding.
Control the upper tail of the sizes by counting jumps in the number of
multiples along the groups (sizeTail). If d-multiples are scarce, large
groups coprime to d must be scarce too (cleanCount). Construct many
different products of large primes inside the terms by successively
halving the exponent for the remaining part (shrink). At first multiples
of those products we need too many large groups coprime to d.

A second unconditional result gives exact values. Every primorial D
through a bound n occurs before (2*n*D)^3+3, with zero-based indices.
Use greedy choice just after a prime first enters. If D were missing,
each prime up to the next primorial and not dividing D would give a
different squarefree label below D. A Chebyshev estimate derived here
from five factorials gives a contradiction. See everyPrimorial.

The final section uses both results in a reduction to two open estimates.
Both concern only d with a gap in its set of prime divisors.
H1 asks what proportion of these multiples survive sifting out small
prime factors of the cofactor. H2 concerns the number of divisor records
when the new primes at every such record belong to d. The tests ignore
the value d when looking for smaller positive multiples. The record
estimate works on finite prefixes. Neither open estimate is used in
abundant or everyPrimorial.

Source: Rémy Sigrist, https://oeis.org/A338441, statement by @max-otc.
Based on @YhuiYin's prefix arguments in R2, cited at the copied code,
and the three-group descriptions there and in the project notes.
Background: @vavo #3009938, #3010533, @TheWaler #3354161–2 and
#3354453–8, #3355312 on prime debuts and simultaneous position and
size bounds. The standalone proofs:
https://github.com/Valdemar1703/open-math-agents/tree/18c6b6a257ef09e38738347f06c6a50cf911c9b5/research/oeis-a338441/Triples/Formal/
https://github.com/Valdemar1703/open-math-agents/tree/14c3c15e5d78438d38f3b772ee93750fb839b4d3/research/oeis-a338441/Triples/Primorials/
-/

namespace OMA.R_oeis_a338441_R3

open OMA.S_oeis_a338441

-- Prefix extension, substitution, divisibility and run facts from @YhuiYin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e08bd7ab022499e0739f50f9b412b55d563b2e9a/reductions/oeis-a338441.R2.lean
-- Lines 14–185, 344–353 and 399–403, rearranged in this namespace.
section
theorem sfProduct {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := h p (Finset.mem_insert_self ..)
    have hs : ∀ a ∈ s, Nat.Prime a := fun a ha => h _ (Finset.mem_insert_of_mem ha)
    have he := ih hs
    rw [Finset.prod_insert hn, Nat.squarefree_mul_iff]
    refine ⟨hp.coprime_iff_not_dvd.mpr (fun hd => hn ?_), hp.squarefree, he⟩
    have hx := Nat.mem_primeFactors.mpr ⟨hp,hd,he.ne_zero⟩
    rwa [Nat.primeFactors_prod hs] at hx

theorem stepExist (b : ℕ → ℕ) (i : ℕ) (hi : 0 < i) :
    ∃ v : ℕ, Squarefree v ∧ (∀ j < i, b j ≠ v) ∧
    ∀ p ∈ (b (i-1)).primeFactors,
      (p ∈ v.primeFactors ↔ ¬ (3 ≤ i ∧ p ∈ (b (i-2)).primeFactors ∧ p ∈ (b (i-3)).primeFactors)) := by
  let S := (b (i-1)).primeFactors.filter fun p =>
    ¬ (3 ≤ i ∧ p ∈ (b (i-2)).primeFactors ∧ p ∈ (b (i-3)).primeFactors)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes ((Finset.range i).sup b + 1)
  have no (j : ℕ) (hj : j < i) : q ∉ (b j).primeFactors := by
    intro H
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp H).2.2)
      (Nat.dvd_of_mem_primeFactors H)
    have hs : b j ≤ (Finset.range i).sup b := Finset.le_sup (Finset.mem_range.mpr hj)
    omega
  have allP : ∀ p ∈ insert q S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hprime
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  refine ⟨_, sfProduct allP, ?_, ?_⟩
  · intro j hj e
    apply no j hj
    rw [e, Nat.primeFactors_prod allP]
    exact Finset.mem_insert_self ..
  · intro p hp
    have ne : p ≠ q := by rintro rfl; exact no _ (by omega) hp
    rw [Nat.primeFactors_prod allP]
    simp [ne, S, hp]
end

section
theorem greedyBound {f : ℕ → ℕ} (hf : IsLexMin f) {n v : ℕ}
    (hv : Squarefree v) (hu : ∀ j < n, f j ≠ v)
    (hc : 0 < n → ∀ p ∈ (f (n-1)).primeFactors, (p ∈ v.primeFactors ↔ p ∈ (f n).primeFactors)) :
    f n ≤ v := by
  classical
  let I : (i : ℕ) → ((j : ℕ) → j < i → ℕ) → ℕ :=
    fun i z => if h : n < i then
      Classical.choose (stepExist (fun j => if hj : j < i then z j hj else 0) i (by omega))
      else if i = n then v else f i
  let g := Nat.strongRec (motive := fun _ => ℕ) I
  have front (i : ℕ) (hi : i < n) : g i = f i := by
    change Nat.strongRec (motive := fun _ => ℕ) I i = _
    rw [Nat.strongRec_eq]
    simp [I, not_lt.mpr (le_of_lt hi), ne_of_lt hi]
  have mid : g n = v := by
    change Nat.strongRec (motive := fun _ => ℕ) I n = _
    rw [Nat.strongRec_eq]
    simp [I]
  have aft (i : ℕ) (hi : n < i) :
      Squarefree (g i) ∧ (∀ j < i, g j ≠ g i) ∧
        ∀ p ∈ (g (i-1)).primeFactors, (p ∈ (g i).primeFactors ↔
          ¬(3 ≤ i ∧ p ∈ (g (i-2)).primeFactors ∧ p ∈ (g (i-3)).primeFactors)) := by
    let b := fun j => if j < i then g j else 0
    have e : g i = Classical.choose (stepExist b i (by omega)) := by
      change Nat.strongRec (motive := fun _ => ℕ) I i = _
      rw [Nat.strongRec_eq]
      dsimp only [I]
      rw [dif_pos hi]
    have H := Classical.choose_spec (stepExist b i (by omega))
    rw [← e] at H
    refine ⟨H.1, fun j hj => ?_, ?_⟩
    · simpa [b,hj] using H.2.1 j hj
    · simpa [b, show i-1 < i by omega, show i-2 < i by omega, show i-3 < i by omega] using H.2.2
  have sf (i : ℕ) : Squarefree (g i) := by
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [front _ hi]; exact hf.1.2.1 i
    · rw [mid]; exact hv
    · exact (aft _ hi).1
  have inj (i j : ℕ) (h : i < j) : g i ≠ g j := by
    rcases lt_trichotomy j n with hj|rfl|hj
    · rw [front j hj, front i (by omega)]
      exact hf.1.1.ne (ne_of_lt h)
    · rw [mid, front i h]; exact hu i h
    · exact (aft _ hj).2.1 _ h
  have val : Valid g := by
    refine ⟨fun i j e => le_antisymm (le_of_not_gt fun h => inj j i h e.symm)
      (le_of_not_gt fun h => inj i j h e),sf,?_⟩
    intro p hp s hs hprev
    have mem (i : ℕ) : p ∈ (g i).primeFactors ↔ p ∣ g i := by
      simp [Nat.mem_primeFactors,hp,(sf i).ne_zero]
    have carry (i : ℕ) (h : s < i) (hi3 : i ≤ s+3) (h1 : p ∣ g (i-1)) (h2 : i = s+3 → p ∣ g (s+1)) :
        p ∣ g i ↔ i ≤ s+2 := by
      by_cases hi : i ≤ n
      · have hs' := hs
        rw [front s (by omega)] at hs'
        have hp' : s = 0 ∨ ¬ p ∣ f (s-1) := by
          rw [front (s-1) (by omega)] at hprev
          exact hprev
        have hr := hf.1.2.2 p hp s hs' hp'
        have eq : p ∣ g i ↔ p ∣ f i := by
          rcases hi.eq_or_lt with rfl|hlt
          · rw [← mem,mid,hc (by omega) p (by rw [← front (i-1) (by omega),mem]; exact h1)]
            simp [Nat.mem_primeFactors,hp,(hf.1.2.1 i).ne_zero]
          · rw [front i hlt]
        rw [eq]
        rcases show i = s+1 ∨ i = s+2 ∨ i = s+3 by omega with rfl|rfl|rfl
        · exact iff_of_true hr.1 (by omega)
        · exact iff_of_true hr.2.1 (by omega)
        · exact iff_of_false hr.2.2 (by omega)
      · rw [← mem, (aft _ (by omega)).2.2 p ((mem _).mpr h1),mem,mem]
        rcases show i = s+1 ∨ i = s+2 ∨ i = s+3 by omega with rfl|rfl|rfl
        · rw [show s+1-2=s-1 by omega]; exact iff_of_true (fun z => hprev.resolve_left (by omega) z.2.1) (by omega)
        · rw [show s+2-3=s-1 by omega]; exact iff_of_true (fun z => hprev.resolve_left (by omega) z.2.2) (by omega)
        · rw [show s+3-3=s by omega,show s+3-2=s+1 by omega]; exact iff_of_false (fun z => z ⟨by omega,h2 rfl,hs⟩) (by omega)
    have h1 := (carry (s+1) (by omega) (by omega) (by simpa using hs) (by omega)).mpr (by omega)
    have h2 := (carry (s+2) (by omega) (by omega) (by simpa using h1) (by omega)).mpr (by omega)
    exact ⟨h1,h2,fun he => (by omega : ¬ s+3 ≤ s+2)
      ((carry (s+3) (by omega) (by omega) (by simpa using h2) (fun _ => h1)).mp he)⟩
  exact le_of_not_gt (fun e => hf.2 g val ⟨n,front,by rwa [mid]⟩)
end

section
variable {f : ℕ → ℕ} {i j p q : ℕ}

theorem earlier (hf : IsLexMin f) (_hi : 0 < i) {v : ℕ} (hv : Squarefree v)
    (lt : v < f i)
    (eqv : ∀ t : ℕ, Nat.Prime t → t ∣ f (i-1) → (t ∣ v ↔ t ∣ f i)) :
    ∃ j < i, f j = v := by
  by_contra! no
  refine (Nat.not_le_of_lt lt) (greedyBound hf hv no ?_)
  intro _ t ht
  have h := Nat.prime_of_mem_primeFactors ht
  simp [Nat.mem_primeFactors,h,hv.ne_zero,(hf.1.2.1 i).ne_zero,eqv t h (Nat.dvd_of_mem_primeFactors ht)]

theorem dropPrime (hf : IsLexMin f) (hi : 0 < i) (hp : p.Prime)
    (hd : p ∣ f i) (hnew : ¬ p ∣ f (i-1)) :
    ∃ v, f i = p*v ∧ Squarefree v ∧ (∃ j < i, f j = v) ∧
      ∀ s : ℕ, s.Prime → s < p → ¬ s ∣ f (i-1) → ¬ s ∣ v →
        ∃ j < i, f j = s*v := by
  obtain ⟨v,e⟩ := hd
  have hs := hf.1.2.1 i
  rw [e] at hs
  have hv := hs.of_mul_right
  have ht (t : ℕ) (ht : t.Prime) (hd : t ∣ f (i-1)) :
      (t ∣ v ↔ t ∣ f i) := by
    have htp : ¬ t ∣ p := fun h => hnew ((hp.dvd_iff_eq ht.ne_one).mp h ▸ hd)
    rw [e, ht.dvd_mul, or_iff_right htp]
  refine ⟨v,e,hv,earlier hf hi hv ?_ ht,?_⟩
  · rw [e]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hv.ne_zero) hp.one_lt
  · intro s hsp hlt hno hnv
    have hsq := Nat.squarefree_mul_iff.mpr ⟨hsp.coprime_iff_not_dvd.mpr hnv,hsp.squarefree,hv⟩
    apply earlier hf hi hsq
    · rw [e]
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hv.ne_zero)
    intro t htp htd
    have hts : ¬ t ∣ s := fun h => hno ((hsp.dvd_iff_eq htp.ne_one).mp h ▸ htd)
    rw [htp.dvd_mul,or_iff_right hts,ht t htp htd]

theorem noFour (hf : Valid f) (hp : p.Prime) (a : p ∣ f i) (b : p ∣ f (i+1))
    (c : p ∣ f (i+2)) : ¬ p ∣ f (i+3) := by
  induction i with
  | zero => exact (hf.2.2 _ hp 0 a (.inl rfl)).2.2
  | succ i ih =>
    by_cases he : p ∣ f i
    · exact (ih he a b c).elim
    exact (hf.2.2 _ hp (i+1) a (.inr he)).2.2

theorem subsetDiv {d v : ℕ} (hs : Squarefree d)
    (incl : ∀ p, Nat.Prime p → p ∣ d → p ∣ v) : d ∣ v := by
  by_cases he : v = 0
  · simp [he]
  have sub : d.primeFactors ⊆ v.primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨h,incl p h (Nat.dvd_of_mem_primeFactors hp),he⟩
  have hd := (Nat.prod_primeFactors_dvd_iff he).mpr sub
  rwa [Nat.prod_primeFactors_of_squarefree hs] at hd

theorem firstOne (hf : IsLexMin f) : f 0 = 1 := by
  have h : f 0 ≤ 1 := greedyBound hf squarefree_one (by intro j hj; omega) (by intro h; omega)
  have hn := (hf.1.2.1 0).ne_zero
  omega

end
open Finset
open scoped BigOperators

section Starts
variable {f x : ℕ → ℕ} {i p : ℕ}

theorem fp (hf : IsLexMin f) (j : ℕ) : 0 < f j :=
  Nat.pos_of_ne_zero (hf.1.2.1 j).ne_zero

theorem threeGroups (hf : IsLexMin f) :
    ∃ x : ℕ → ℕ, x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧
      (∀ j, f j = x j * x (j+1) * x (j+2)) ∧
      (∀ j, (x j).Coprime (f (j+1))) := by
  let g (j : ℕ) := Nat.gcd (f j) (Nat.gcd (f (j+1)) (f (j+2)))
  have char (j p : ℕ) : p ∣ g j ↔ p ∣ f j ∧ p ∣ f (j+1) ∧ p ∣ f (j+2) := by
    simp only [g, Nat.dvd_gcd_iff]
  have next (j : ℕ) : (g j).Coprime (f (j+3)) := by
    apply Nat.coprime_of_dvd
    intro p hp h
    obtain ⟨a,b,c⟩ := (char _ _).mp h
    exact noFour hf.1 hp a b c
  have far (j : ℕ) : (g (j+2)).Coprime (f (j+1)) := by
    apply Nat.coprime_of_dvd
    intro p hp h hd
    obtain ⟨a,b,c⟩ := (char _ _).mp h
    exact noFour hf.1 hp hd a b c
  have gd (j : ℕ) : g j ∣ f j := Nat.gcd_dvd_left ..
  have g0 : g 0 = 1 := Nat.dvd_one.mp (by simpa only [firstOne hf] using gd 0)
  let x (j : ℕ) := g (j-2)
  refine ⟨x,g0,g0,g0,?_,?_⟩
  · intro j
    match j with
    | 0 => simp only [x, g0, firstOne hf,
        one_mul]
    | 1 =>
      have h : f 1 ∣ g 1 := by
        apply subsetDiv (hf.1.2.1 1)
        intro p hp h
        have h0 : ¬ p ∣ f 0 := by rw [firstOne hf]; exact hp.not_dvd_one
        have t := hf.1.2.2 p hp 1 h (.inr h0)
        exact (char _ _).mpr ⟨h,t.1,t.2.1⟩
      change f 1 = g 0 * g 0 * g 1
      rw [g0,one_mul,one_mul]
      exact Nat.dvd_antisymm h (gd _)
    | j+2 =>
      change f (j+2) = g j * g (j+1) * g (j+2)
      apply Nat.dvd_antisymm
      · apply subsetDiv (hf.1.2.1 _)
        intro p hp h
        rw [hp.dvd_mul,hp.dvd_mul]
        by_cases b : p ∣ f (j+1)
        · by_cases a : p ∣ f j
          · exact .inl (.inl ((char _ _).mpr ⟨a,b,h⟩))
          have t := hf.1.2.2 p hp (j+1) b (.inr a)
          exact .inl (.inr ((char _ _).mpr ⟨b,h,t.2.1⟩))
        have t := hf.1.2.2 p hp (j+2) h (.inr b)
        exact .inr ((char _ _).mpr ⟨h,t.1,t.2.1⟩)
      · have d1 := (char j _).mp (dvd_refl _)
        have d2 := (char (j+1) _).mp (dvd_refl _)
        have cp : (g j).Coprime (g (j+1)) :=
          (next j).of_dvd_right d2.2.2
        have cq : (g j * g (j+1)).Coprime (g (j+2)) :=
          (far j).symm.of_dvd_left
            (cp.mul_dvd_of_dvd_of_dvd d1.2.1 d2.1)
        exact cq.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd d1.2.2 d2.2.1) (gd _)
  · rintro (_|_|j)
    · rw [show x 0 = 1 from g0]
      exact Nat.coprime_one_left _
    · rw [show x 1 = 1 from g0]
      exact Nat.coprime_one_left _
    exact next j

variable (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
  (he : ∀ j, (x j).Coprime (f (j+1))) (h2 : x 2 = 1)
include hf hx

theorem xp (j : ℕ) : 0 < x j := by
  have t := fp hf j
  rw [hx] at t
  exact (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right t))

omit hf in
theorem xd (j : ℕ) : x (j+2) ∣ f j := by rw [hx]; exact dvd_mul_left ..

theorem fresh (j : ℕ) : (x (j+3)).Coprime (f j) := by
  apply Nat.coprime_of_dvd
  intro p hp h hd
  apply noFour hf.1 hp hd
  · exact h.trans (xd hx (j+1))
  · rw [hx]
    exact h.trans ((dvd_mul_left ..).trans (dvd_mul_right ..))
  · rw [hx]
    exact h.trans ((dvd_mul_right ..).trans (dvd_mul_right ..))

theorem replaceStart {j v : ℕ} (hj : 0 < j) (sv : Squarefree v)
    (cv : v.Coprime (f (j-1))) (hv : v < x (j+2)) :
    ∃ k < j, f k = x j * x (j+1) * v := by
  obtain _|j := j
  · omega
  have hu : x (j+1)*x (j+2) ∣ f j := by
    rw [hx,mul_assoc]
    exact dvd_mul_left ..
  have cf := fresh hf hx j
  apply earlier hf (Nat.succ_pos _)
  · exact Nat.squarefree_mul_iff.mpr ⟨(cv.symm.of_dvd_left hu),
      (hf.1.2.1 _).squarefree_of_dvd hu,sv⟩
  · rw [hx]
    exact Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos (xp hf hx _) (xp hf hx _))
  intro p hp h
  have cut {t : ℕ} (cp : t.Coprime (f j)) : ¬ p ∣ t :=
    (hp.coprime_iff_not_dvd).mp (cp.symm.of_dvd_left h)
  rw [hx (j+1),hp.dvd_mul,hp.dvd_mul (m:=x (j+1)*x (j+2)) (n:=x (j+1+2)),
    or_iff_left (cut cv),or_iff_left (cut cf)]

include h2 in
theorem enters (j : ℕ) (hp : p.Prime) (h : p ∣ x (j+2)) :
    0 < j ∧ p ∣ f j ∧ ¬p ∣ f (j-1) := by
  cases j with
  | zero => exact (hp.not_dvd_one (h2 ▸ h)).elim
  | succ j =>
    exact ⟨Nat.succ_pos _,h.trans (xd hx _),
      hp.coprime_iff_not_dvd.mp ((fresh hf hx j).of_dvd_left h)⟩

include h2 in
theorem firstStart {R : ℕ} (hr : R ∣ f i) (hmin : ∀ j < i, ¬ R ∣ f j) :
    x (i+2) ∣ R ∧ (1 < R → 1 < x (i+2)) := by
  constructor
  · apply subsetDiv ((hf.1.2.1 _).squarefree_of_dvd (xd hx i))
    intro p hp h
    obtain ⟨hi,hp1,hp2⟩ := enters hf hx h2 i hp h
    obtain ⟨v,e,_,⟨j,hj,ej⟩,_⟩ := dropPrime hf hi hp hp1 hp2
    by_contra hn
    rw [e] at hr
    apply hmin j hj
    rw [ej]
    exact (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hr
  intro hR
  by_contra! h
  have h1 := le_antisymm h (xp hf hx _)
  cases i with
  | zero =>
    rw [firstOne hf] at hr
    exact hR.ne' (Nat.dvd_one.mp hr)
  | succ i =>
    apply hmin i (Nat.lt_succ_self _)
    rw [hx (i+1),h1,mul_one] at hr
    rw [hx i,mul_assoc]
    exact hr.trans (dvd_mul_left ..)

/- Clear factors of d without disturbing any prime outside d. -/
include h2 in
theorem clearStart {d : ℕ} (j : ℕ) :
    ∃ k ≤ j, (x (k+2)).Coprime d ∧ ∃ t, t ∣ d ∧ f j = f k * t := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : (x (j+2)).Coprime d
    · exact ⟨j,le_rfl,h,1,one_dvd _,by rw [mul_one]⟩
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr h)
    obtain ⟨he,hp1,hp2⟩ := enters hf hx h2 j hp (hg.trans (Nat.gcd_dvd_left ..))
    obtain ⟨v,e,_,⟨l,hl,rfl⟩,_⟩ := dropPrime hf he hp hp1 hp2
    obtain ⟨k,hk,hcd,t,ht,hv⟩ := ih l hl
    have hs := hf.1.2.1 j
    rw [e,hv] at hs
    have hpt := (Nat.squarefree_mul_iff.mp hs).1.of_dvd_right (dvd_mul_left t (f k))
    refine ⟨k,hk.trans hl.le,hcd,p*t,
      hpt.mul_dvd_of_dvd_of_dvd (hg.trans (Nat.gcd_dvd_right ..)) ht,?_⟩
    rw [e,hv]
    ac_rfl

include he in
theorem alignment {i d : ℕ} (hs : Squarefree d) (hd : x (i+1)*x (i+2) ∣ d)
    (hc : (x i).Coprime d) (hl : d ≤ f (i+1)) :
    ∃ j ≤ i+1, f j = d := by
  rcases hl.eq_or_lt with h | h
  · exact ⟨i+1,le_rfl,h.symm⟩
  have heq : ∀ p : ℕ, Nat.Prime p → p ∣ f i → (p ∣ d ↔ p ∣ f (i+1)) := by
    intro p hp hpf
    rw [hx i,mul_assoc,hp.dvd_mul] at hpf
    rcases hpf with h0|h1
    · have hnot (n : ℕ) (cp : (x i).Coprime n) : ¬ p ∣ n :=
        hp.coprime_iff_not_dvd.mp (cp.of_dvd_left h0)
      exact iff_of_false (hnot _ hc) (hnot _ (he i))
    · exact iff_of_true (h1.trans hd) (h1.trans (by rw [hx]; exact dvd_mul_right ..))
  obtain ⟨j,hj,ej⟩ := earlier hf (Nat.succ_pos _) hs h heq
  exact ⟨j,hj.le,ej⟩
end Starts

section Arithmetic
variable {b n E : ℕ}

theorem fewDivisors (hs : Squarefree n) (hn : n ≤ b^E)
    (hb : (2^(E+1))^(2^(E+1)) ≤ b) : n.divisors.card ≤ b := by
  let P := 2^(E+1)
  have hc : n.divisors.card ≤ 2^n.primeFactors.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
    · intro a ha
      exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp ha).1 hs.ne_zero)
    intro a ha c hc he
    have sa := hs.squarefree_of_dvd (Nat.mem_divisors.mp ha).1
    have sc := hs.squarefree_of_dvd (Nat.mem_divisors.mp hc).1
    exact (Nat.prod_primeFactors_of_squarefree sa).symm.trans
      ((congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) he).trans
        (Nat.prod_primeFactors_of_squarefree sc))
  have hl : (n.primeFactors.filter (· < P)).card ≤ P :=
    card_le_card (t:=range P) (fun _ hm => mem_range.mpr (mem_filter.mp hm).2) |>.trans
      (card_range _).le
  have us : (2^n.primeFactors.card)^(E+1) ≤ b^(E+1) := by
    rw [← pow_mul,Nat.mul_comm _ (E+1),pow_mul]
    change P ^ n.primeFactors.card ≤ _
    rw [← prod_const]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (if p < P then P else 1) * p := by
        apply prod_le_prod (by intros; omega)
        intro p hp
        have hpp := (Nat.prime_of_mem_primeFactors hp).pos
        split
        · exact Nat.le_mul_of_pos_right _ hpp
        · rw [one_mul]; omega
      _ = P^(n.primeFactors.filter (· < P)).card * n := by
        rw [prod_mul_distrib,Nat.prod_primeFactors_of_squarefree hs,
          ← prod_filter (fun p => p < P) (fun _ => P),prod_const]
      _ ≤ b * b^E := Nat.mul_le_mul ((Nat.pow_le_pow_right (by unfold P; positivity) hl).trans hb) hn
      _ = _ := (pow_succ' _ _).symm
  by_contra! h
  exact (not_lt.mpr us) (Nat.pow_lt_pow_left (h.trans_le hc) (by omega))

theorem enoughPrimes (hn : n ≤ b^E) (hb : 4*E+8 ≤ b) :
    n ≤ b^2 * (n.primesBelow.card + 1) := by
  rcases n with _|n
  · exact Nat.zero_le _
  rw [Nat.primesBelow_card_eq_primeCounting',← Nat.primeCounting_eq_primeCounting'_succ]
  have hb' : (4:ℝ)*E+8 ≤ b := by exact_mod_cast hb
  have bn : (8:ℝ) ≤ b := by linarith
  have bpos : (0:ℝ) < b := by linarith
  by_cases hn' : n = 0
  · subst n
    exact Nat.one_le_iff_ne_zero.mpr (by
      have : b > 0 := by omega
      positivity)
  have h : Real.log ((n:ℝ)+1) ≤ E*((b:ℝ)-1) := by
    have t : (n:ℝ)+1 ≤ (b:ℝ)^E := by exact_mod_cast hn
    apply (Real.log_le_log (by positivity) t).trans
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos bpos) (by positivity)
  have ha := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have hw : Real.log (n:ℝ) ≤ E*((b:ℝ)-1) :=
    (Real.log_le_log (by positivity) (show (n:ℝ) ≤ n+1 by linarith)).trans h
  have hh : (n:ℝ) / 2 ≤ ((n.primeCounting:ℝ)+1)*(E*((b:ℝ)-1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n.primeCounting),
      mul_le_mul_of_nonneg_left (Real.log_two_gt_d9.le) (Nat.cast_nonneg (α:=ℝ) n)]
  have he : 2*((E:ℝ)*(b-1))+1 ≤ (b:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb' bpos.le]
  have final : (n:ℝ)+1 ≤ (b:ℝ)^2*(n.primeCounting+1) := by
    linarith [mul_le_mul_of_nonneg_right he
      (show (0:ℝ) ≤ (n.primeCounting:ℝ)+1 by positivity),
      Nat.cast_nonneg (α:=ℝ) n.primeCounting]
  exact_mod_cast final

end Arithmetic

section Entry
variable {f x : ℕ → ℕ} (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
  (h2 : x 2 = 1) {N b i p t : ℕ}
include hf hx h2

theorem debuted (hp : p.Prime) (hi : i < N) (hs : p < x (i+2)) :
    ∃ j < N, x (j+2) = p := by
  have pos : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,show 0 + 2 = 2 by rfl,h2] at hs
    exact (not_lt.mpr hp.one_lt.le) hs
  have occ : ∃ j, p ∣ f j := by
    by_cases h : p ∣ f (i-1)
    · exact ⟨_,h⟩
    obtain ⟨k,_,e⟩ := replaceStart hf hx pos hp.squarefree
      (hp.coprime_iff_not_dvd.mpr h) hs
    exact ⟨k,by rw [e]; exact dvd_mul_left ..⟩
  let j := Nat.find occ
  have hm : ∀ k < j, ¬p ∣ f k := fun k h => Nat.find_min occ h
  have hit : p ∣ f j := Nat.find_spec occ
  obtain ⟨dv,lt⟩ := firstStart hf hx h2 hit hm
  refine ⟨j,?_,((hp.dvd_iff_eq (lt hp.one_lt).ne').mp dv).symm⟩
  by_contra! h
  obtain ⟨k,hk,e⟩ := replaceStart hf hx pos hp.squarefree
    (hp.coprime_iff_not_dvd.mpr (hm (i-1) (by omega))) hs
  exact hm k (by omega) (by rw [e]; exact dvd_mul_left ..)

theorem startCap (hi : i < N) (hn : b ≤ N) (hb : 4 ≤ b)
    (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1)) :
    x (i+2) ≤ N^4 := by
  by_contra! h
  have hc : (N^4).primesBelow.card ≤ N := by
    apply le_trans _ (card_range N).le
    apply card_le_card_of_surjOn (fun j => x (j+2))
    intro p hp
    obtain ⟨hp',pr⟩ := Nat.mem_primesBelow.mp hp
    obtain ⟨j,hj,e⟩ := debuted hf hx h2 pr hi (hp'.trans h)
    exact ⟨j,mem_range.mpr hj,e⟩
  have he := (many _ le_rfl).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))
  have hl : (N+1) < N^2 := by nlinarith
  have hh : b^2 * (N+1) < N^4 := by
    rw [show N^4 = N^2*N^2 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))
      (Nat.mul_lt_mul_of_pos_left hl (by
        have pn : 0 < N := by omega
        positivity))
  exact he.not_gt hh

end Entry

/- Counting tools. The outer code can be a product or an ordered pair. -/
section Counting
variable {α : Type} [DecidableEq α] {s : Finset ℕ} {t : Finset α}
  {b n : ℕ}

theorem splitCost (g : ℕ → α) (w : α → ℕ)
    (test : ∀ a ∈ s.image g, (s.filter (fun i => g i = a)).card * n ≤ w a) :
    s.card * n ≤ ∑ a ∈ s.image g, w a := by
  have he := sum_card_fiberwise_eq_card_filter s (s.image g) g
  rw [filter_true_of_mem (by intro i hi; exact mem_image_of_mem _ hi)] at he
  rw [← he,sum_mul]
  exact sum_le_sum test

omit [DecidableEq α] in
theorem crossCount (r : α → ℕ → Prop) [∀ a, DecidablePred (r a)]
    (good : ∀ j ∈ s, ∃ l : Finset α, l.card ≤ b ∧ ∀ a ∈ t, r a j → a ∈ l) :
    ∑ a ∈ t, (s.filter (r a)).card ≤ b * s.card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ s, b := by
      apply sum_le_sum
      intro j hj
      obtain ⟨l,hl,h⟩ := good j hj
      rw [← card_filter]
      exact (card_le_card (fun a ha => h a (mem_filter.mp ha).1 (mem_filter.mp ha).2)).trans hl
    _ = _ := by simp [Nat.mul_comm]

theorem envelope (g : ℕ → α) (v : ℕ → ℕ) (w : α → ℕ)
    (pos : ∀ i ∈ s, 0 < v i)
    (one : ∀ i ∈ s, ∀ j ∈ s, g i = g j → v i = v j → i = j)
    (cap : ∀ i ∈ s, v i ≤ w (g i)) :
    s.card ≤ ∑ a ∈ s.image g, w a := by
  rw [← Nat.mul_one s.card]
  apply splitCost g w
  intro a _
  rw [Nat.mul_one]
  let T := s.filter (fun i => g i = a)
  have he : T.card ≤ (range (w a)).card := by
    refine card_le_card_of_injOn (fun i => v i - 1) ?_ ?_
    · intro i hi
      obtain ⟨h,e⟩ := mem_filter.mp hi
      have := cap i h
      rw [e] at this
      exact mem_range.mpr (by dsimp only; have := pos i h; omega)
    intro i hi j hj e
    obtain ⟨h1,e1⟩ := mem_filter.mp hi
    obtain ⟨h2,e2⟩ := mem_filter.mp hj
    dsimp only at e
    exact one i h1 j h2 (e1.trans e2.symm) (by
      have := pos i h1
      have := pos j h2
      omega)
  exact he.trans (card_range _).le

theorem codeTransfer {s t : Finset ℕ} {f : ℕ → ℕ} (inj : Function.Injective f)
    (hp : ∀ i, 0 < f i)
    (link : ∀ i ∈ s, ∃ j ∈ t, f j ∣ f i ∧ f i ≤ f j*n) :
    s.card ≤ n*t.card := by
  classical
  choose! g hg using link
  apply card_le_mul_card_image_of_maps_to (f:=g) (fun i hi => (hg i hi).1)
  intro j hj
  apply le_trans _ (card_range n).le
  apply card_le_card_of_injOn (fun i => f i / f j - 1)
  · intro i hi
    obtain ⟨h,rfl⟩ := mem_filter.mp hi
    have e := (hg _ h).2
    have p := Nat.div_pos (Nat.le_of_dvd (hp i) e.1) (hp _)
    have hq : f i / f (g i) ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ (hp (g i))
      rw [Nat.mul_div_cancel' e.1]
      exact e.2
    exact mem_range.mpr (by dsimp only; omega)
  intro i hi k hk h
  obtain ⟨hi,ei⟩ := mem_filter.mp hi
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  have di := (hg i hi).2.1
  have dk := (hg k hk).2.1
  rw [ei] at di
  rw [ek] at dk
  have pi := Nat.div_pos (Nat.le_of_dvd (hp i) di) (hp _)
  have pk := Nat.div_pos (Nat.le_of_dvd (hp k) dk) (hp _)
  dsimp only at h
  have e : f i / f j = f k / f j := by omega
  apply inj
  simpa only [Nat.mul_div_cancel' di, Nat.mul_div_cancel' dk] using congrArg (f j * ·) e

end Counting

section Estimates
variable {f x : ℕ → ℕ} (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
  (h2 : x 2 = 1) {N b i : ℕ}
  (hb : 16 ≤ b) (hn : b ≤ N)
  (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
  (few : ∀ j < N, (f j).divisors.card ≤ b)
include hf hx h2 hb hn many few

/- A class of earlier labels, witnessed by smaller prime alternatives. -/
theorem pool {L g : ℕ} {S : Finset ℕ}
    (hi : i < N) (hg : g ≤ b) (gs : Squarefree g)
    (gc : g.Coprime (f (i-1)))
    (ad : ∀ k < i, ∀ p : ℕ, p.Prime → L ≤ p →
      f k = x i * x (i+1) * (g*p) → k ∈ S) :
    x (i+2) ≤ b^3 * (L + b + b + (S.filter (fun k => x i * x (i+1) ∣ f k)).card + 2) := by
  let c := x (i+2)
  let u := x i * x (i+1)
  let F := S.filter (fun k => u ∣ f k)
  have gp : 0 < g := Nat.pos_of_ne_zero gs.ne_zero
  have up : 0 < u := Nat.mul_pos (xp hf hx _) (xp hf hx _)
  have cz : c ≤ N^4 := startCap hf hx h2 hi hn (by omega) many
  have lh : (c/g).primesBelow ⊆
      range L ∪ (f (i-1)).divisors ∪ g.divisors ∪ F.image (fun k => f k / (u*g)) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesBelow.mp hp
    simp only [mem_union]
    by_cases h : p < L
    · exact .inl (.inl (.inl (mem_range.mpr h)))
    by_cases h1 : p ∣ f (i-1)
    · exact .inl (.inl (.inr (Nat.mem_divisors.mpr ⟨h1,(fp hf _).ne'⟩)))
    by_cases h2' : p ∣ g
    · exact .inl (.inr (Nat.mem_divisors.mpr ⟨h2',gs.ne_zero⟩))
    have less : g*p < c := (Nat.mul_lt_mul_of_pos_left le gp).trans_le (Nat.mul_div_le c g)
    have pos : 0 < i := by
      by_contra! h0
      have : c = 1 := by unfold c; rw [show i = 0 by omega]; exact h2
      have := Nat.mul_pos gp pr.pos
      omega
    obtain ⟨k,hk,e⟩ := replaceStart hf hx pos
      (Nat.squarefree_mul_iff.mpr ⟨(pr.coprime_iff_not_dvd.mpr h2').symm,gs,pr.squarefree⟩)
      (Nat.coprime_mul_iff_left.mpr ⟨gc,pr.coprime_iff_not_dvd.mpr h1⟩) less
    right
    refine mem_image.mpr ⟨k,mem_filter.mpr ⟨ad k hk p pr (by omega) e,
      by rw [e]; exact dvd_mul_right ..⟩,?_⟩
    rw [e,← mul_assoc]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos up gp)
  have hc : (c/g).primesBelow.card ≤ L + b + b + F.card := by
    have r := few (i-1) (by omega)
    have t := (Nat.card_divisors_le_self g).trans hg
    apply (card_le_card lh).trans
    apply (card_union_le ..).trans
    refine Nat.add_le_add ?_ card_image_le
    apply (card_union_le ..).trans
    refine Nat.add_le_add ?_ t
    apply (card_union_le ..).trans
    exact Nat.add_le_add (card_range _).le r
  have q := (many _ ((Nat.div_le_self c g).trans cz)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))
  have hq : c/g+1 ≤ b^2 * (L + b + b + F.card + 2) := by
    nlinarith
  have hdiv := Nat.mod_add_div c g
  have hl := Nat.mod_lt c gp
  calc
    c ≤ g * (c/g + 1) := by nlinarith
    _ ≤ b * (b^2 * (L + b + b + F.card + 2)) := Nat.mul_le_mul hg hq
    _ = _ := by change _ = b^3*(L+b+b+F.card+2); ring

theorem singleRank (hi : i < N) :
    x (i+2) ≤ b^5 * ((range N).filter (fun k => x i * x (i+1) ∣ f k)).card := by
  let S := (range N).filter (fun k => x i * x (i+1) ∣ f k)
  have h : 0 < S.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,
    by rw [hx]; exact dvd_mul_right ..⟩⟩
  have h0 := pool hf hx h2 hb hn many few (S:=range N) (L:=0) hi
    (show 1 ≤ b by omega) squarefree_one (Nat.coprime_one_left _)
    (fun k hk _ _ _ _ => mem_range.mpr (hk.trans hi))
  apply h0.trans
  change b^3 * (0+b+b+S.card+2) ≤ b^5 * S.card
  rw [show b^5 = b^3*b^2 by ring,mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (2*b+3)*S.card := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

theorem replacements {S T : Finset ℕ} {L : ℕ}
    (ht : ∀ i ∈ T, i < N)
    (test : ∀ i ∈ S, i < N ∧ b^6*(L+1) ≤ x (i+2) ∧
      ∃ g ≤ b, Squarefree g ∧ g.Coprime (f (i-1)) ∧
        ∀ k < i, ∀ p : ℕ, p.Prime → L ≤ p → f k = x i * x (i+1) * (g*p) → k ∈ T) :
    S.card ≤ b^5 * T.card := by
  let g (i : ℕ) := x i * x (i+1)
  let w (a : ℕ) := (T.filter (fun k => a ∣ f k)).card
  have hw : ∑ a ∈ S.image g, w a ≤ b*T.card := by
    apply crossCount (fun a j => a ∣ f j)
    intro j hj
    exact ⟨_,few j (ht j hj),fun _ _ h => Nat.mem_divisors.mpr ⟨h,(fp hf _).ne'⟩⟩
  have z : S.card ≤ ∑ a ∈ S.image g, b^4*w a := by
    refine envelope g (fun i => x (i+2)) _ (fun i _ => xp hf hx _) ?_ ?_
    · intro i _ j _ e h
      apply hf.1.1
      rw [hx i,hx j]
      exact congrArg₂ (· * ·) e h
    intro i hi
    obtain ⟨li,le,y,hy,sy,cy,pr⟩ := test i hi
    have e := pool hf hx h2 hb hn many few li hy sy cy pr
    change x (i+2) ≤ b^3 * (L + b + b + w (g i) + 2) at e
    have sl : L+b+b+2 ≤ b^2 * (L+1) := by
      nlinarith [Nat.mul_le_mul_right L (show 1 ≤ b^2 by nlinarith)]
    have hl : 2*(b^3*(L+b+b+2)) ≤ x (i+2) := calc
      _ ≤ 2*(b^3*(b^2*(L+1))) := by gcongr
      _ = 2*(b^5*(L+1)) := by ring
      _ ≤ b*(b^5*(L+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = b^6*(L+1) := by ring
      _ ≤ _ := le
    change x (i+2) ≤ b^4*w (g i)
    calc
      _ ≤ 2*(b^3*w (g i)) := by linarith only [e,hl]
      _ ≤ b*(b^3*w (g i)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  rw [← mul_sum] at z
  exact z.trans ((Nat.mul_le_mul_left _ hw).trans_eq (by ring))

/- Bound the number of large factors conditional on a part of their pair. -/
variable {D : ℕ → ℕ} (hD : ∀ u, D u = ((range N).filter (fun k => u ∣ f k)).card)
include hD

omit hx h2 hb hn many in
theorem rowCount (u : ℕ) (s : Finset ℕ) :
    ∑ c ∈ s, D (u*c) ≤ b * D u := by
  let R := (range N).filter (fun j => u ∣ f j)
  have he (c : ℕ) : D (u*c) = (R.filter (fun j => u*c ∣ f j)).card := by
    unfold R
    rw [hD,filter_filter]
    congr 1
    ext j
    simp only [mem_filter]
    exact and_congr_right (fun _ => (and_iff_right_of_imp (fun h => dvd_trans
      (dvd_mul_right ..) h)).symm)
  simp_rw [he]
  rw [hD u]
  apply crossCount (fun c j => u*c ∣ f j)
  intro j hj
  exact ⟨_,few j (mem_range.mp (mem_filter.mp hj).1),fun _ _ h =>
    Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans h,(fp hf _).ne'⟩⟩

omit hx h2 hb hn many in
theorem pairCount (s : Finset (ℕ × ℕ)) :
    ∑ p ∈ s, D (p.1*p.2) ≤ b^2 * N := by
  simp_rw [hD]
  apply le_trans _ (Nat.mul_le_mul_left _ (card_range N).le)
  apply crossCount (fun (p : ℕ × ℕ) j => p.1*p.2 ∣ f j)
  intro j hj
  have t := few j (mem_range.mp hj)
  refine ⟨(f j).divisors ×ˢ (f j).divisors,?_,?_⟩
  · rw [card_product,pow_two]
    exact Nat.mul_le_mul t t
  intro p _ h
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans h,(fp hf _).ne'⟩,
    Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans h,(fp hf _).ne'⟩⟩

theorem jumpCount (z : ℕ → ℕ → ℕ) (dz : ∀ a c, z a c ∣ a*c)
    {P : ℕ} {S : Finset ℕ}
    (big : ∀ i ∈ S, i < N ∧
      P * D (z (x i) (x (i+1))) ≤ x (i+2) * D (z (x i) (x (i+1)) * x (i+2))) :
    S.card * P ≤ b^8 * N := by
  let g (i : ℕ) := (x i,x (i+1))
  let v (i : ℕ) := x (i+2)
  have z0 : S.card * P ≤ ∑ p ∈ S.image g, b^6 * D (p.1*p.2) := by
    apply splitCost g
    intro p hp
    let T := S.filter (fun i => g i = p)
    let u := z p.1 p.2
    have hu : 0 < D u := by
      obtain ⟨i,hi,he⟩ := mem_image.mp hp
      rw [hD]
      apply card_pos.mpr
      refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (big _ hi).1,?_⟩⟩
      unfold u
      rw [← he,hx]
      exact (dz _ _).trans (dvd_mul_right ..)
    have he (i : ℕ) (hi : i ∈ T) : g i = p := (mem_filter.mp hi).2
    have hv : Set.InjOn v T := by
      intro i hi j hj eq
      apply hf.1.1
      rw [hx i,hx j]
      have hp := (he i hi).trans (he j hj).symm
      exact congrArg₂ (· * ·) (congrArg (fun r : ℕ × ℕ => r.1*r.2) hp) eq
    have hr : ∑ i ∈ T, D (u*v i) ≤ b * D u := by
      have t := rowCount hf few hD u (T.image v)
      rwa [sum_image hv] at t
    change T.card * P ≤ b^6*D (p.1*p.2)
    apply Nat.le_of_mul_le_mul_right _ hu
    calc
      _ = ∑ _i ∈ T, P*D u := by simp [mul_assoc]
      _ ≤ ∑ i ∈ T, b^5 * D (p.1*p.2) * D (u*v i) := by
        apply sum_le_sum
        intro i hi
        have h := big i (mem_filter.mp hi).1
        have hq := singleRank hf hx h2 hb hn many few h.1
        unfold u
        rw [← he i hi]
        apply h.2.trans
        apply Nat.mul_le_mul_right
        rw [hD]
        exact hq
      _ ≤ b^5*D (p.1*p.2)*(b*D u) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hr
      _ = _ := by ring
  rw [← mul_sum] at z0
  exact z0.trans ((Nat.mul_le_mul_left _ (pairCount hf few hD _)).trans_eq (by ring))

theorem sizeTail (h0 : x 0 = 1) (h1 : x 1 = 1) {P : ℕ} (hP : 0 < P) :
    ((range N).filter (fun i => b^5 * (P*P*N) < f i)).card * P ≤ b^9 * N := by
  let A := (range N).filter (fun i => P*D 1 ≤ x (i+2)*D (1*x (i+2)))
  let B := (range N).filter (fun i => P*D (x (i+1)) ≤ x (i+2)*D (x (i+1)*x (i+2)))
  have a : A.card*P ≤ b^8*N := jumpCount hf hx h2 hb hn many few hD (fun _ _ => 1)
    (fun _ _ => one_dvd _) (fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have c : B.card*P ≤ b^8*N := jumpCount hf hx h2 hb hn many few hD (fun _ y => y)
    (fun _ _ => dvd_mul_left ..) (fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have hd : D 1 = N := by simp [hD]
  have hsub : (range N).filter (fun i => b^5 * (P*P*N) < f i) ⊆
      A.image (·+2) ∪ B.image (·+1) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have li := mem_range.mp hi
    have hq : x (i+2) ≤ b^5*D (x i * x (i+1)) := by
      rw [hD]
      exact singleRank hf hx h2 hb hn many few li
    rw [hx] at h
    have lt : P*P*N < x i*x (i+1)*D (x i*x (i+1)) := by
      by_contra! hle
      apply h.not_ge
      calc
        _ ≤ _ := Nat.mul_le_mul_left _ hq
        _ = b^5*(x i*x (i+1)*D (x i*x (i+1))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hle
    have ha : P*N < x i*D (x i) ∨ P*D (x i) < x (i+1)*D (x i*x (i+1)) := by
      by_contra! hno
      apply lt.not_ge
      rw [mul_assoc]
      calc
        _ ≤ x i * (P * D (x i)) := Nat.mul_le_mul_left _ hno.2
        _ = P*(x i*D (x i)) := by ring
        _ ≤ P*(P*N) := Nat.mul_le_mul_left _ hno.1
        _ = _ := by ring
    rcases ha with h | h
    · have h2i : 2 ≤ i := by
        by_contra! hno
        have hle := Nat.le_mul_of_pos_left N hP
        interval_cases i <;> simp only [h0,h1,hd,one_mul] at h <;> omega
      refine mem_union_left _ (mem_image.mpr ⟨i-2,mem_filter.mpr
        ⟨mem_range.mpr (by omega),?_⟩,by omega⟩)
      simpa only [Nat.sub_add_cancel h2i,hd,one_mul] using h.le
    · have h1i : 1 ≤ i := by
        by_contra! hno
        have hle := Nat.le_mul_of_pos_left N hP
        rw [show i=0 by omega,h0,h1,one_mul,hd] at h
        omega
      refine mem_union_right _ (mem_image.mpr ⟨i-1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),?_⟩,by omega⟩)
      rw [Nat.sub_add_cancel h1i,show i-1+2=i+1 by omega]
      exact h.le
  apply (Nat.mul_le_mul_right P ((card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le)))).trans
  rw [add_mul]
  calc
    _ ≤ _ := Nat.add_le_add a c
    _ = 2*(b^8*N) := by ring
    _ ≤ b*(b^8*N) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Estimates

section Regular
variable {f x : ℕ → ℕ} (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
  (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1) {N b Q d : ℕ}
  (hb : 16 ≤ b) (hn : b ≤ N)
  (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
  (few : ∀ j < N, (f j).divisors.card ≤ b)
include hf hx h0 h1 h2 hb hn many few

theorem regular (hQ : b ≤ Q) :
    ∃ Z : Finset ℕ, Z.card * Q ≤ N ∧
      ∀ i < N, i ∉ Z → N ≤ Q^11 * f i ∧ f i ≤ Q^27 * N := by
  let D (u : ℕ) := ((range N).filter (fun k => u ∣ f k)).card
  have pq : 0 < Q := by omega
  have p := sizeTail hf hx h2 hb hn many few (D:=D) (fun _ => rfl) h0 h1
    (P:=Q^11) (by positivity)
  let A := (range N).filter (fun i => b^5 * (Q^11 * Q^11 * N) < f i)
  let B := (range N).filter (fun i => Q^11*f i < N)
  have pa : A.card*Q^2 ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Q^9 by positivity)
    calc
      _ = A.card*Q^11 := by ring
      _ ≤ b^9*N := p
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ _)
  have pb : B.card*Q^2 ≤ N := by
    have le : B.card ≤ N / Q^11 := by
      apply le_trans _ (card_range _).le
      apply card_le_card_of_injOn (fun i => f i - 1)
      · intro i hi
        have h := (mem_filter.mp hi).2
        have hu : f i ≤ N / Q^11 :=
          (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact h.le)
        have := fp hf i
        exact mem_range.mpr (by dsimp only; omega)
      intro i hi j hj e
      dsimp only at e
      have := fp hf i
      have := fp hf j
      exact hf.1.1 (by omega)
    exact (Nat.mul_le_mul le (Nat.pow_le_pow_right pq (show 2 ≤ 11 by decide))).trans
      (by rw [mul_comm]; exact Nat.mul_div_le ..)
  refine ⟨A ∪ B,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pq
    calc
      _ = (A ∪ B).card * Q^2 := by ring
      _ ≤ (A.card+B.card)*Q^2 := Nat.mul_le_mul_right _ (card_union_le ..)
      _ ≤ N+N := by rw [add_mul]; exact Nat.add_le_add pa pb
      _ ≤ N*Q := by nlinarith
  intro i hi h
  have ma : ¬ b^5 * (Q^11 * Q^11 * N) < f i :=
    fun ht => h (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hi,ht⟩))
  have mb : ¬ Q^11*f i < N :=
    fun ht => h (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hi,ht⟩))
  refine ⟨le_of_not_gt mb,(le_of_not_gt ma).trans ?_⟩
  calc
    _ ≤ Q^5 * (Q^11 * Q^11 * N) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ _)
    _ = _ := by ring

omit hf hx h0 h1 h2 hb hn many few in
theorem missingPart (F : ℕ → ℕ) (hd : Squarefree d) {u : ℕ} (co : u.Coprime d) (j : ℕ) :
    ∃ g ≤ d, Squarefree g ∧ g.Coprime (F j) ∧ d ∣ F j*g ∧ u.Coprime g := by
  let v := Nat.gcd d (F j)
  let g := d / v
  have e : v*g = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gd : g ∣ d := ⟨v,by rw [mul_comm]; exact e.symm⟩
  have hs : Squarefree (v*g) := e.symm ▸ hd
  refine ⟨g,Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) gd,
    hs.of_mul_right,?_,?_,co.of_dvd_right gd⟩
  · apply Nat.coprime_of_dvd
    intro p hp h hr
    have hv : p ∣ v := Nat.dvd_gcd (h.trans gd) hr
    exact (hp.coprime_iff_not_dvd.mp ((Nat.squarefree_mul_iff.mp hs).1.of_dvd_left hv)) h
  · rw [← e]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _

omit hx hf h0 h1 h2 hb hn many few in
theorem ratio {a c v : ℕ} (pn : 0 < N)
    (low : N ≤ Q^11 * (v*c)) (high : v*a ≤ Q^27*N) :
    a ≤ Q^38 * c := by
  apply Nat.le_of_mul_le_mul_left _ pn
  calc
    _ ≤ Q^11 * (v*c) * a := Nat.mul_le_mul_right _ low
    _ = Q^11 * (v*a) * c := by ring
    _ ≤ Q^11 * (Q^27*N) * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)
    _ = _ := by ring

omit hx hf h0 h1 h2 hb hn many few in
theorem backCount (s : Finset ℕ) {m : ℕ} :
    ((range N).filter (fun i => i + m ∈ s)).card ≤ s.card := by
  apply card_le_card_of_injOn (· + m)
  · intro i hi
    exact (mem_filter.mp hi).2
  exact fun _ _ _ _ h => Nat.add_right_cancel h

theorem cleanCount (hQ : b ≤ Q) (hd : Squarefree d) (ld : d ≤ b) :
    let U := (range N).filter (fun i => Q^50 ≤ x (i+2) ∧ (x (i+2)).Coprime d)
    U.card * Q ≤ b^5 * ((range N).filter (fun i => d ∣ f i)).card * Q + 2*N + 3*Q := by
  intro U
  have pq : 0 < Q := by omega
  obtain ⟨Z,hZ,r⟩ := regular hf hx h0 h1 h2 hb hn many few hQ
  let S := U.filter (fun i => i+3 < N ∧ i+2 ∉ Z ∧ i+3 ∉ Z)
  let T := (range N).filter (fun k => d ∣ f k)
  have pay : S.card ≤ b^5 * T.card := by
    have eq : (S.image (·+3)).card = S.card :=
      card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
    rw [← eq]
    apply replacements hf hx h2 hb hn many few (L:=0) (fun _ h => mem_range.mp (mem_filter.mp h).1)
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨hi,lt,hz,hz'⟩ := mem_filter.mp hi
    obtain ⟨_,bound,co⟩ := mem_filter.mp hi
    have h5 : Q^12 ≤ x (i+5) := by
      have rat : x (i+2) ≤ Q^38*x (i+5) := by
        apply ratio (v:=x (i+3)*x (i+4)) (show 0 < N by omega)
        · simpa only [hx (i+3)] using (r _ lt hz').1
        have h := (r (i+2) (by omega) hz).2
        rw [hx,mul_assoc,mul_comm (x (i+2))] at h
        exact h
      apply Nat.le_of_mul_le_mul_left _ (show 0 < Q^38 by positivity)
      rw [← pow_add]
      exact bound.trans rat
    refine ⟨lt,?_,?_⟩
    · simpa only [zero_add,mul_one] using ((Nat.pow_le_pow_left hQ 6).trans
        ((Nat.pow_le_pow_right pq (show 6 ≤ 12 by decide)).trans h5))
    obtain ⟨g,lg,sg,cg,dg,cog⟩ := missingPart f hd co (i+2)
    rw [hx (i+2),mul_assoc] at dg cg
    have dgp : d ∣ x (i+3)*x (i+4)*g := by
      apply co.symm.dvd_of_dvd_mul_left
      simpa only [mul_assoc] using dg
    refine ⟨g,lg.trans ld,sg,?_,?_⟩
    · rw [show i+3-1=i+2 by omega,hx,mul_assoc]
      exact cg
    intro k hk p _ _ e
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [e,← mul_assoc]; exact dgp.trans (dvd_mul_right ..)⟩
  let A := (range N).filter (fun i => i+2 ∈ Z)
  let B := (range N).filter (fun i => i+3 ∈ Z)
  let C := (range N).filter (fun i => N ≤ i+3)
  have hc : C.card ≤ 3 := by
    apply le_trans _ (card_range 3).le
    apply card_le_card_of_injOn (fun i => i+3-N)
    · intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by dsimp only; omega)
    intro i hi j hj e
    dsimp only at e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have sub : U ⊆ S ∪ (A ∪ B) ∪ C := by
    intro i hi
    have hl := (mem_filter.mp hi).1
    simp only [S,A,B,C,mem_union,mem_filter,hi,hl,true_and]
    have := lt_or_ge (i+3) N
    tauto
  have hc' : U.card ≤ b^5*T.card + (Z.card + Z.card) + 3 := by
    apply (card_le_card sub).trans
    apply (card_union_le ..).trans
    refine Nat.add_le_add ?_ hc
    apply (card_union_le ..).trans
    exact Nat.add_le_add pay ((card_union_le ..).trans
      (Nat.add_le_add (backCount Z) (backCount Z)))
  apply (Nat.mul_le_mul_right Q hc').trans
  change _ ≤ b^5*T.card*Q + 2*N + 3*Q
  linarith only [hZ]

end Regular

section Obstruction
variable {f x : ℕ → ℕ} (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
  (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1) {N b Q d : ℕ}
  (hb : 16 ≤ b) (hn : b ≤ N)
  (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
  (few : ∀ j < N, (f j).divisors.card ≤ b)
include hf hx h0 h1 h2 hb hn many few

variable (hd : Squarefree d) (ld : d ≤ b)

include hd ld in
theorem cleanSmall (hQ : b ≤ Q) (hN : Q ≤ N)
    (miss : b^5 * ((range N).filter (fun i => d ∣ f i)).card * Q ≤ N) :
    ((range N).filter (fun i => Q^50 ≤ x (i+2) ∧ (x (i+2)).Coprime d)).card * Q ≤ 6*N := by
  have t := cleanCount hf hx h0 h1 h2 hb hn many few hQ hd ld
  exact t.trans (by omega)

include hd ld in
theorem smallStart {C : ℕ} (hC : 1 ≤ C) (hQ : Q = b^3 * C) (hN : Q^51 ≤ N)
    (miss : b^5 * ((range N).filter (fun i => d ∣ f i)).card * Q ≤ N)
    {i : ℕ} (hi : i < N) : x (i+2) * C < N := by
  let U := (range N).filter (fun i => Q^50 ≤ x (i+2) ∧ (x (i+2)).Coprime d)
  have pb : 0 < b := by omega
  have bq : b ≤ Q := by
    rw [hQ]
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans (Nat.le_mul_of_pos_right _ hC)
  have qn := (Nat.le_self_pow (by decide : 51 ≠ 0) Q).trans hN
  have uc : U.card * Q ≤ 6*N := cleanSmall hf hx h0 h1 h2 hb hn many few hd ld bq qn miss
  have cover : (x (i+2)).primesBelow ⊆ range (Q^50) ∪ U.image (fun i => x (i+2)) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesBelow.mp hp
    rcases lt_or_ge p (Q^50) with l | l
    · exact mem_union_left _ (mem_range.mpr l)
    obtain ⟨j,hj,e⟩ := debuted hf hx h2 pr hi le
    have dlt : d < p := by
      have hh := Nat.pow_le_pow_right (show 0<Q by omega) (show 2 ≤ 50 by decide)
      exact lt_of_lt_of_le (by nlinarith : d < Q^2) (hh.trans l)
    refine mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,?_⟩,e⟩)
    rw [e]
    exact ⟨l,pr.coprime_iff_not_dvd.mpr (fun h => dlt.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) h))⟩
  have hc := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_range _).le card_image_le))
  have hs := many _ (startCap hf hx h2 hi hn (by omega) many)
  have hx' := hs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))
  have ht : (Q^50 + U.card + 1) * Q ≤ 8*N := by
    rw [pow_succ] at hN
    rw [add_mul,add_mul,one_mul]
    omega
  have bn : 0 < N := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=Q)
  calc
    _ ≤ b^2 * (Q^50 + U.card + 1) * C * Q := by gcongr
    _ = b^2*C * ((Q^50 + U.card + 1) * Q) := by ring
    _ ≤ b^2*C*(8*N) := Nat.mul_le_mul_left _ ht
    _ < b^2*C*(b*N) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by omega) bn) (by positivity)
    _ = _ := by rw [hQ]; ring

end Obstruction

section Pieces
variable {T d u v z w a c : ℕ} {R : ℕ → Prop}
    (rough : ∀ t, R t ↔ ∀ p : ℕ, p.Prime → p ∣ t → T ≤ p)
include rough

theorem roughSmall (h : R u) (hp : 0 < v) (hv : v < T) : u.Coprime v := by
  apply Nat.coprime_of_dvd
  intro p pr hd he
  exact hv.not_ge (((rough u).mp h p pr hd).trans (Nat.le_of_dvd hp he))

theorem survives (h : ∃ r h, u = r*h ∧ R r ∧ h ≤ w)
    (hu : 0 < u) (ev : u = v*d) (hd : d < T) :
    ∃ r h, v = r*h ∧ R r ∧ h ≤ w := by
  obtain ⟨r,h,e,hr,lh⟩ := h
  have pd : 0 < d := Nat.pos_of_mul_pos_left (ev ▸ hu : 0 < v*d)
  have pr : 0 < r := Nat.pos_of_mul_pos_right (e ▸ hu : 0 < r*h)
  have rv : r ∣ v := (roughSmall rough hr pd hd).dvd_of_dvd_mul_right
    (by rw [← ev,e]; exact dvd_mul_right ..)
  obtain ⟨k,ek⟩ := rv
  refine ⟨r,k,ek,hr,le_trans ?_ lh⟩
  apply Nat.le_of_mul_le_mul_left _ pr
  rw [← ek,← e,ev]
  exact Nat.le_mul_of_pos_right _ pd

theorem eitherPiece (hu : 0 < a*u*c)
    (h : ∃ r h, a*u*c = r*h ∧ R r ∧ h ≤ z^2) :
    (∃ r h, a = r*h ∧ R r ∧ h ≤ z) ∨ (∃ r h, u = r*h ∧ R r ∧ h ≤ z) := by
  obtain ⟨r,t,e,hr,lt⟩ := h
  have rd : r ∣ a*u*c := by rw [e]; exact dvd_mul_right ..
  obtain ⟨l,m,hl,hm,rfl⟩ := Nat.dvd_mul.mp rd
  obtain ⟨p,q,hp,hq,rfl⟩ := Nat.dvd_mul.mp hl
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  obtain ⟨k,rfl⟩ := hm
  have pr : 0 < p*q*m := Nat.pos_of_mul_pos_right (e ▸ hu : 0 < p*q*m*t)
  have eq : i*j*k = t := Nat.eq_of_mul_eq_mul_left pr (by rw [← e]; ring)
  have pk : 0 < k := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hu)
  have le : i*j ≤ z^2 := (Nat.le_mul_of_pos_right _ pk).trans (eq.le.trans lt)
  have dr {d : ℕ} (dv : d ∣ p*q*m) : R d := (rough _).mpr
    (fun s ps hs => (rough _).mp hr _ ps (hs.trans dv))
  by_cases hi : i ≤ z
  · exact .inl ⟨p,i,rfl,dr ((dvd_mul_right ..).trans (dvd_mul_right ..)),hi⟩
  have hj : j ≤ z := by
    by_contra! h
    rw [sq] at le
    exact le.not_gt (Nat.mul_lt_mul_of_lt_of_lt (by omega) h)
  exact .inr ⟨q,j,rfl,dr ((dvd_mul_left ..).trans (dvd_mul_right ..)),hj⟩

theorem growPiece {n p : ℕ} (pr : p.Prime) (lp : T ≤ p)
    (h : ∃ r h, c = r*h ∧ R r ∧ h ≤ z) (le : a*z ≤ w)
    (e : n = a*c*p) : ∃ r h, n = r*h ∧ R r ∧ h ≤ w := by
  obtain ⟨r,t,eq,hr,lt⟩ := h
  refine ⟨r*p,a*t,by rw [e,eq]; ring,(rough _).mpr ?_,(Nat.mul_le_mul_left _ lt).trans le⟩
  intro q hq h
  rcases hq.dvd_mul.mp h with dv|dv
  · exact (rough _).mp hr _ hq dv
  rwa [(pr.dvd_iff_eq hq.ne_one).mp dv] at lp

end Pieces

section Transfer

theorem largePartner {a c H N n : ℕ} (h : a * (n * H^61) < N)
    (sm : c ≤ H^50) {z : ℕ} (lo : N ≤ H^11 * (a*z*c)) :
    n ≤ z := by
  by_contra! hno
  apply h.not_ge
  apply lo.trans
  calc
    _ ≤ H^11 * (a*n*H^50) := by gcongr
    _ = _ := by ring

variable {f x : ℕ → ℕ} {R : ℕ → Prop} {V : ℕ → Finset ℕ}
    {N b H T z : ℕ}
    (rough : ∀ t, R t ↔ ∀ p : ℕ, p.Prime → p ∣ t → T ≤ p)
    (vs : ∀ i w, i ∈ V w ↔ i < N ∧ ∃ r h, f i = r*h ∧ R r ∧ h ≤ w)
    (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
    (hH : b ≤ H) (hb : 16 ≤ b) (hn : b ≤ N)
    (cap : ∀ j < N+2, x j * (b^6*(T+1)*H^61) < N)

include rough vs hx hH hb cap in
theorem moveOne {i : ℕ} (hi : i ∈ V (H^200*z^2))
    (pre : 0 < i) (post : i+1 < N)
    (prev : f (i-1) ≤ H^27*N)
    (now : N ≤ H^11*f i) (nxt : N ≤ H^11*f (i+1))
    (sm : x (i+2) < H^50) :
    ∃ j, (j+1 = i ∨ i+1 = j) ∧ j < N ∧ b^6*(T+1) ≤ x (j+2) ∧
      ∀ k < j, ∀ p : ℕ, p.Prime → T ≤ p →
         f k = x j*x (j+1)*(1*p) → k ∈ V (H^200*z) := by
  have pn : 0 < N := by omega
  have qq : 0 < H := by omega
  have sq : (H^100*z)^2 = H^200*z^2 := by ring
  obtain ⟨_,hs⟩ := (vs _ _).mp hi
  rw [hx] at now hs
  rw [← sq] at hs
  have hm : x (i-1) ≤ H^88 := by
    have r : x (i-1) ≤ H^38*x (i+2) := by
      apply ratio (v:=x i * x (i+1)) pn now
      rw [hx (i-1),Nat.sub_add_cancel pre,show i-1+2=i+1 by omega] at prev
      rw [mul_comm]
      rwa [← mul_assoc]
    exact (r.trans (Nat.mul_le_mul_left _ sm.le)).trans_eq (by ring)
  have pay {a : ℕ} (ha : a ≤ H^88) : a*(H^100*z) ≤ H^200*z :=
    calc
      _ ≤ H^88*(H^100*z) := Nat.mul_le_mul_right _ ha
      _ = H^188*z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right qq (by decide))
  have pos : 0 < x i * x (i+1) * x (i+2) := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,mul_zero] at now
    omega
  rcases eitherPiece rough pos hs with h|h
  · refine ⟨i-1,.inl (Nat.sub_add_cancel pre),by omega,?_,?_⟩
    · rw [show i-1+2=i+1 by omega]
      exact largePartner (cap i (by omega)) sm.le now
    intro k hk p pr lp e
    rw [one_mul,Nat.sub_add_cancel pre] at e
    exact (vs _ _).mpr ⟨by omega,growPiece rough pr lp h (pay hm) e⟩
  · refine ⟨i+1,.inr rfl,post,?_,?_⟩
    · rw [hx (i+1),mul_assoc,mul_comm (x (i+1+1)),← mul_assoc (x (i+1))] at nxt
      exact largePartner (cap (i+1) (by omega)) sm.le nxt
    intro k hk p pr lp e
    rw [one_mul,mul_comm (x (i+1))] at e
    exact (vs _ _).mpr ⟨by omega,growPiece rough pr lp h
      (pay (sm.le.trans (Nat.pow_le_pow_right qq (show 50 ≤ 88 by decide)))) e⟩

variable {d : ℕ} (hf : IsLexMin f) (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1)
    (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
    (few : ∀ j < N, (f j).divisors.card ≤ b)
    (hd : Squarefree d) (ld : d ≤ b) (dt : d < T)
    (nh : H ≤ N)
    (miss : b^5 * ((range N).filter (fun i => d ∣ f i)).card * H ≤ N)
include rough vs hx hH hb hn cap hf h0 h1 h2 many few hd ld dt nh miss

theorem shrink (z : ℕ) :
    (V (H^200*z^2)).card * H ≤ b^7*((V (H^200*z)).card * H + N) := by
  classical
  let A := V (H^200*z^2)
  let B := V (H^200*z)
  let U := (range N).filter (fun i => H^50 ≤ x (i+2) ∧ (x (i+2)).Coprime d)
  have uc : U.card*H ≤ 6*N := cleanSmall hf hx h0 h1 h2 hb hn many few hd ld hH nh miss
  obtain ⟨Z,hZ,r⟩ := regular hf hx h0 h1 h2 hb hn many few hH
  let Y := (range N).filter (fun j => b^6*(T+1) ≤ x (j+2) ∧
      ∀ k < j, ∀ p : ℕ, p.Prime → T ≤ p → f k = x j*x (j+1)*(1*p) → k ∈ B)
  have pay : Y.card ≤ b^5 * B.card := by
    refine replacements hf hx h2 hb hn many few (L:=T)
      (fun i hi => ((vs _ _).mp hi).1) ?_
    intro i hi
    obtain ⟨hl,lg,h⟩ := mem_filter.mp hi
    exact ⟨mem_range.mp hl,lg,1,by omega,squarefree_one,Nat.coprime_one_left _,h⟩
  let P := Z ∪ Y
  let D := (P ∪ P.image (·+1)) ∪ P.image (·-1)
  let F := (insert 0 (insert (N-1) U)) ∪ D
  have move (i : ℕ) (hi : i ∈ A) (co : (x (i+2)).Coprime d) : i ∈ F := by
    have hl := ((vs _ _).mp hi).1
    by_cases edge : i = 0 ∨ i = N-1 ∨ i ∈ U
    · exact mem_union_left _ (by simpa only [mem_insert] using edge)
    have l : 0 < i := by omega
    have u : i+1<N := by omega
    have sm : x (i+2) < H^50 := by
      by_contra! h
      exact edge (.inr (.inr (mem_filter.mpr ⟨mem_range.mpr hl,h,co⟩)))
    apply mem_union_right
    have plus {j : ℕ} (hj : j ∈ P) (e : j+1=i) : i ∈ D :=
      mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,hj,e⟩))
    have minus {j : ℕ} (hj : j ∈ P) (e : i+1=j) : i ∈ D :=
      mem_union_right _ (mem_image.mpr ⟨j,hj,by omega⟩)
    by_cases z1 : i-1 ∈ Z
    · exact plus (mem_union_left _ z1) (Nat.sub_add_cancel l)
    by_cases z2 : i ∈ Z
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ z2))
    by_cases z3 : i+1 ∈ Z
    · exact minus (mem_union_left _ z3) rfl
    obtain ⟨j,eq,jl,hs,pr⟩ := moveOne rough vs hx hH hb cap hi l u
      (r _ (by omega) z1).2 (r _ hl z2).1 (r _ u z3).1 sm
    have hj : j ∈ P := mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr jl,hs,pr⟩)
    exact eq.elim (plus hj) (minus hj)
  have link : A.card ≤ b * F.card := by
    apply codeTransfer hf.1.1 (fp hf)
    intro i hi
    obtain ⟨j,hj,cj,t,ht,eq⟩ := clearStart hf hx h2 (d:=d) i
    have tl := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) ht).trans ld
    have h' := (vs _ _).mp hi
    have hA : j ∈ A := (vs _ _).mpr ⟨hj.trans_lt h'.1,
      survives rough h'.2 (fp hf i) eq ((Nat.le_of_dvd
        (Nat.pos_of_ne_zero hd.ne_zero) ht).trans_lt dt)⟩
    exact ⟨j,move j hA cj,⟨t,eq⟩,eq.le.trans (Nat.mul_le_mul_left _ tl)⟩
  have hc : F.card ≤ (U.card + 1 + 1) + (P.card + P.card + P.card) := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add
    · exact (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) _)
    · apply (card_union_le ..).trans
      exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
        card_image_le
  have hp : P.card * H ≤ N + b^5 * (B.card*H) := by
    apply (Nat.mul_le_mul_right H (card_union_le ..)).trans
    rw [add_mul]
    exact Nat.add_le_add hZ ((Nat.mul_le_mul_right H pay).trans_eq (mul_assoc ..))
  have hl : F.card * H ≤ 11*N + 3*b^5*(B.card*H) := by
    linarith only [uc,hp,nh,Nat.mul_le_mul_right H hc]
  change A.card * H ≤ b^7*(B.card*H+N)
  apply (Nat.mul_le_mul_right H link).trans
  rw [mul_assoc]
  calc
    _ ≤ b*(11*N + 3*b^5*(B.card*H)) := Nat.mul_le_mul_left _ hl
    _ ≤ b*((b^6)*N + b^6*(B.card*H)) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ ((show 11 ≤ b by omega).trans (Nat.le_self_pow (by decide) _))
      · apply Nat.mul_le_mul_right
        rw [pow_succ' b 5]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Transfer

section Project
variable {f x : ℕ → ℕ} {R : ℕ → Prop} {V : ℕ → Finset ℕ}
    {N b T d : ℕ}
    (rough : ∀ t, R t ↔ ∀ p : ℕ, p.Prime → p ∣ t → T ≤ p)
    (vs : ∀ i w, i ∈ V w ↔ i < N ∧ ∃ r h, f i = r*h ∧ R r ∧ h ≤ w)
    (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
    (h2 : x 2 = 1) (few : ∀ j < N, (f j).divisors.card ≤ b)
    (pd : 0 < d) (dt : d < T)
include rough vs hx hf h2 few pd dt

theorem projectCount (w : ℕ) :
    let U := (range N).filter (fun i => T ≤ x (i+2) ∧ (x (i+2)).Coprime d)
    (V w).card ≤ (U.card*b + 1)*(w+1) := by
  intro U
  let L := U.biUnion (fun j => (f j).divisors)
  have hc : L.card ≤ U.card*b := by
    apply card_biUnion_le.trans
    simpa only [smul_eq_mul] using sum_le_card_nsmul U
      (fun j => (f j).divisors.card) b (fun j h => few _ (mem_range.mp (mem_filter.mp h).1))
  let Z := insert 1 L ×ˢ range (w+1)
  have size : Z.card ≤ (U.card*b + 1)*(w+1) := by
    unfold Z
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans (Nat.add_le_add_right hc 1))
  apply le_trans _ size
  rw [← card_image_of_injective (V w) hf.1.1]
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => p.1*p.2)
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨lt,r,h,e,hr,lh⟩ := (vs _ _).mp hi
  refine ⟨(r,h),mem_product.mpr ⟨?_,mem_range.mpr (Nat.lt_succ_of_le lh)⟩,e.symm⟩
  have rp := Nat.pos_of_mul_pos_right (show 0 < r*h from e ▸ fp hf i)
  by_cases hr1 : r = 1
  · exact mem_insert.mpr (.inl hr1)
  have ne : ∃ j, r ∣ f j := ⟨i,by rw [e]; exact dvd_mul_right ..⟩
  let j := Nat.find ne
  have hj : r ∣ f j := Nat.find_spec ne
  have jn : j < N := (Nat.find_min' ne
    (by rw [e]; exact dvd_mul_right .. : r ∣ f i)).trans_lt lt
  obtain ⟨div,gt⟩ := firstStart hf hx h2 hj (fun k hk => Nat.find_min ne hk)
  obtain ⟨p,hp,ph⟩ := Nat.exists_prime_and_dvd (gt (by omega)).ne'
  have large := ((rough _).mp hr _ hp (ph.trans div)).trans (Nat.le_of_dvd (xp hf hx _) ph)
  have co := (roughSmall rough hr pd dt).of_dvd_left div
  exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨j,
    mem_filter.mpr ⟨mem_range.mpr jn,large,co⟩,Nat.mem_divisors.mpr ⟨hj,(fp hf _).ne'⟩⟩))

end Project

theorem iterates {V : ℕ → Finset ℕ} {N H b : ℕ} (hb : 16 ≤ b)
    (step : ∀ z, (V (H^200*z^2)).card * H ≤ b^7*((V (H^200*z)).card * H + N))
    (k : ℕ) :
    (V (H^200*H^(2^k))).card*H + N ≤ (b^8)^k * ((V (H^201)).card*H+N) := by
  induction k with
  | zero => simp [pow_succ H 200]
  | succ k ih =>
    rw [pow_succ 2 k,pow_mul H (2^k),pow_succ' (b^8) k,mul_assoc]
    have pb : 0 < b := by omega
    have le : b^7+1 ≤ b^8 := by
      rw [pow_succ]
      nlinarith [show 0 < b^7 by positivity]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    have h := step (H^(2^k))
    refine le_trans ?_ (Nat.mul_le_mul_right _ le)
    rw [add_mul,one_mul]
    omega

theorem lastCount {U W H b N : ℕ} (h : 16 ≤ H) (bh : b ≤ H) (hn : H^400 ≤ N)
    (hu : U * H^400 ≤ 6*N) (hw : W ≤ (U*b+1)*(H^201+1)) :
    W*H ≤ N := by
  have hp : H > 0 := by omega
  have h1 : H^201+1 ≤ H^202 := by
    rw [pow_succ]
    nlinarith [show 0 < H^201 by positivity]
  have h2 : (U*b+1)*H^400 ≤ H^2*N := by
    calc
      _ = b*(U*H^400)+H^400 := by ring
      _ ≤ H*(6*N)+N := Nat.add_le_add (Nat.mul_le_mul bh hu) hn
      _ = (H*6+1)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H^2 by positivity)
  calc
    _ ≤ H^2*((U*b+1)*H^202*H) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hw.trans (Nat.mul_le_mul_left _ h1)))
    _ = (U*b+1)*H^205 := by ring
    _ ≤ (U*b+1)*H^400 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
    _ ≤ _ := h2

section Scales

theorem scales {b H N : ℕ} (bh : b ≤ H) (hb : 16 ≤ b) (nh : H^1200000 ≤ N) :
    b^6*((H^400)^50+1)*H^61 ≤ H^20100 ∧
    b^3*H^20100 ≤ H^21000 ∧ (H^21000)^51 ≤ N ∧ H^20100 < N := by
  have hp : H > 0 := by omega
  have hh : 1 < H := by omega
  have aa : (H^400)^50+1 ≤ H^20001 := by
    rw [← pow_mul]
    change H^20000+1 ≤ H^(20000+1)
    rw [pow_succ H 20000]
    have w : 0 < H^20000 := Nat.pow_pos hp
    have := Nat.mul_le_mul_left (H^20000) hh
    omega
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right (H^61) (Nat.mul_le_mul (Nat.pow_le_pow_left bh 6) aa)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bh 3)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp (by decide : 21000*51 ≤ 1200000)).trans nh
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_right hh (show 20100 < 1200000 by decide)) nh

theorem contradictionByHalving {V : ℕ → Finset ℕ} {b H N k : ℕ}
    (hb : 16 ≤ b) (hs : 4*(b^8)^k ≤ H) (pn : 0 < N)
    (step : ∀ z, (V (H^200*z^2)).card * H ≤ b^7*((V (H^200*z)).card * H + N))
    (start : N ≤ (V (H^200*H^(2^k))).card)
    (stop : (V (H^201)).card * H ≤ N) : False := by
  have h := iterates hb step k
  have bp : 0 < b := by omega
  have hi : 0 < (b^8)^k * N := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos bp)) pn
  have hl := Nat.mul_le_mul start hs
  have he := Nat.mul_le_mul_left ((b^8)^k) (Nat.add_le_add_right stop N)
  linarith only [h,hi,hl,he]

theorem finiteGrowth {f : ℕ → ℕ} (hf : IsLexMin f) {N b H k d : ℕ}
    (hb : 16 ≤ b) (bh : b ≤ H) (hs : 4*(b^8)^k ≤ H)
    (nh : H^1200000 ≤ N) (hn : N^12 ≤ H^(2^k))
    (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
    (few : ∀ j < N, (f j).divisors.card ≤ b)
    (fs : ∀ j < N, f j ≤ N^12)
    (hd : Squarefree d) (ld : d ≤ b) :
    N < ((range N).filter (fun i => d ∣ f i)).card * H^22000 := by
  classical
  by_contra! h
  let K := ((range N).filter (fun i => d ∣ f i)).card
  let T := (H^400)^50
  let R (r : ℕ) := ∀ p : ℕ, p.Prime → p ∣ r → T ≤ p
  let V (w : ℕ) := (range N).filter (fun i => ∃ r h, f i = r*h ∧ R r ∧ h ≤ w)
  have vs (i w : ℕ) : i ∈ V w ↔ i < N ∧ ∃ r h, f i = r*h ∧ R r ∧ h ≤ w := by
    simp only [V,mem_filter,mem_range]
  have rough (r : ℕ) : R r ↔ ∀ p : ℕ, p.Prime → p ∣ r → T ≤ p := Iff.rfl
  have hp : 0 < H := by omega
  have hp' : 1 < H := by omega
  have l (m : ℕ) (hm : 1 ≤ m) : H ≤ H^m := Nat.le_self_pow (by omega) _
  have u (i j : ℕ) (hij : i ≤ j) : H^i ≤ H^j := Nat.pow_le_pow_right hp hij
  have dt : d < T := by
    unfold T
    rw [← pow_mul]
    exact lt_of_le_of_lt (ld.trans bh) (by
      have q := Nat.pow_lt_pow_right hp' (show 1 < 400*50 by decide)
      rwa [pow_one] at q)
  have HN := (l 1200000 (by decide)).trans nh
  have bn := bh.trans HN
  obtain ⟨x,h0,h1,h2,hx,_⟩ := threeGroups hf
  have miss (Q : ℕ) (le : Q ≤ H^21000) : b^5 * K * Q ≤ N := by
    apply le_trans _ h
    rw [mul_comm (b^5),mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left bh 5) le).trans
    rw [← pow_add]
    exact u _ _ (by decide)
  obtain ⟨c1,c2,c3,c4⟩ := scales bh hb nh
  have cap (j : ℕ) (hj : j < N+2) :
      x j * (b^6*(T+1)*H^61) < N := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ c1)
    match j with
    | 0 => rwa [h0,one_mul]
    | 1 => rwa [h1,one_mul]
    | j+2 =>
      exact smallStart hf hx h0 h1 h2 hb bn many few hd ld (Nat.pow_pos hp) rfl
        ((Nat.pow_le_pow_left c2 51).trans c3) (miss _ c2) (by omega)
  apply contradictionByHalving (V:=V) hb hs (show 0<N by omega)
    (shrink rough vs hx bh hb bn cap hf h0 h1 h2 many few hd ld dt HN
      (miss H (l _ (by decide))))
  · apply (card_range N).symm.le.trans
    apply card_le_card
    intro i hi
    have li := mem_range.mp hi
    refine (vs _ _).mpr ⟨li,1,f i,(one_mul _).symm,?_,?_⟩
    · exact fun p pr h => (pr.not_dvd_one h).elim
    exact (fs _ li).trans (hn.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)))
  · have u0 := cleanSmall hf hx h0 h1 h2 hb bn many few hd ld (bh.trans (l 400 (by decide)))
      ((u 400 _ (by decide)).trans nh) (miss _ (u _ _ (by decide)))
    have c := projectCount rough vs hf hx h2 few (Nat.pos_of_ne_zero hd.ne_zero) dt (H^201)
    exact lastCount (hb.trans bh) bh ((u 400 _ (by decide)).trans nh) u0 c

end Scales

theorem cappedCount {f : ℕ → ℕ} (hf : IsLexMin f) {N b H k d m : ℕ}
    (hb : 16 ≤ b) (bh : b ≤ H) (hs : 4*(b^8)^k ≤ H)
    (nh : H^1200000 ≤ N) (hn : N^12 ≤ H^(2^k))
    (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
    (few : ∀ j < N, (f j).divisors.card ≤ b)
    (fs : ∀ j < N, f j ≤ N^12)
    (hd : Squarefree d) (ld : d ≤ b)
    (nm : H^47000*N ≤ m) :
    N ≤ ((range m).filter (fun i => d ∣ f i ∧ f i ≤ m)).card * H^22001 := by
  obtain ⟨x,h0,h1,h2,hx,_⟩ := threeGroups hf
  let D (u : ℕ) := ((range N).filter (fun k => u ∣ f k)).card
  let A := (range N).filter (fun i => d ∣ f i)
  let W := (range m).filter (fun i => d ∣ f i ∧ f i ≤ m)
  let B := (range N).filter (fun i => b^5 * (H^23000 * H^23000 * N) < f i)
  have pl : 0 < H := by omega
  have bn : b ≤ N := bh.trans ((Nat.le_self_pow (by decide : 1200000 ≠ 0) H).trans nh)
  have grow : N < A.card * H^22000 :=
    finiteGrowth hf hb bh hs nh hn many few fs hd ld
  have tail : B.card * H^23000 ≤ b^9 * N :=
    sizeTail hf hx h2 hb bn many few (D:=D) (fun _ => rfl) h0 h1 (Nat.pow_pos pl)
  have le : b^5*(H^23000*H^23000*N) ≤ m := by
    apply le_trans _ nm
    rw [← mul_assoc _ _ N,← pow_add H]
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bh _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right pl (by decide)
  have sub : A ⊆ W ∪ B := by
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have li := mem_range.mp hi
    have hn' := (Nat.le_mul_of_pos_left N (show 0 < H^47000 from Nat.pow_pos pl)).trans nm
    rcases le_or_gt (f i) m with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hd,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,le.trans_lt h⟩)
  have t : B.card * H^22000 * 2 ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^9 from Nat.pow_pos (by omega))
    apply le_trans _ tail
    calc
      _ = B.card * (b^9 * H^22000 * 2) := by ac_rfl
      _ ≤ B.card * (H^9 * H^22000 * H^1) := by
        rw [pow_one]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bh _)) (by omega))
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pl (by decide))
  have g := grow.trans_le (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le ..)))
  rw [add_mul] at g
  change N ≤ W.card * H^22001
  calc
    _ ≤ W.card * H^22000 * 2 := by omega
    _ ≤ W.card * H^22000 * H := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_assoc,← pow_succ]

/- An integer parameter between two successive powers, eventually above
every fixed bound. This avoids all rounding questions in the exponent. -/
theorem powerBlock (q B : ℕ) (hq : 0 < q) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ b ≥ B, b^q ≤ n ∧ n ≤ b^(q+1) := by
  let z := B + 2^q
  apply Filter.eventually_atTop.mpr
  refine ⟨z^q,fun n hn => ?_⟩
  have ex : ∃ t : ℕ, n < (t+1)^q :=
    ⟨n,(Nat.lt_succ_self _).trans_le (Nat.le_self_pow hq.ne' _)⟩
  let b := Nat.find ex
  have e : n < (b+1)^q := Nat.find_spec ex
  have zb : z ≤ b := by
    by_contra! h
    exact e.not_ge ((Nat.pow_le_pow_left (by omega : b+1 ≤ z) q).trans hn)
  have pl : 0 < b := (show 0 < 2^q by positivity).trans_le
    ((Nat.le_add_left _ B).trans zb)
  refine ⟨b,(Nat.le_add_right ..).trans zb,?_,?_⟩
  · have t := Nat.find_min ex (show b-1 < b by omega)
    rw [Nat.sub_add_cancel pl] at t
    omega
  calc
    _ ≤ (2*b)^q := e.le.trans (Nat.pow_le_pow_left (by omega) _)
    _ = 2^q*b^q := mul_pow ..
    _ ≤ b*b^q := Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans zb)
    _ = _ := (pow_succ' ..).symm

theorem cubicCap {f : ℕ → ℕ} (hf : IsLexMin f) {N b : ℕ}
    (hb : 16 ≤ b) (bn : b ≤ N) (many : ∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1))
    (i : ℕ) (hi : i < N) : f i ≤ N^12 := by
  obtain ⟨x,h0,h1,h2,hx,_⟩ := threeGroups hf
  have p : 0 < N := by omega
  have cap (j : ℕ) (hj : j < N+2) : x j ≤ N^4 := by
    match j with
    | 0 => rw [h0]; exact Nat.pow_pos p
    | 1 => rw [h1]; exact Nat.pow_pos p
    | j+2 => exact startCap hf hx h2 (by omega : j < N) bn (by omega) many
  rw [hx,show N^12 = N^4*N^4*N^4 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (cap _ (by omega)) (cap _ (by omega))) (cap _ (by omega))

theorem rawParameters {f : ℕ → ℕ} (hf : IsLexMin f) {b N r : ℕ}
    (hr : 0 < r) (eq : N = b^r) (hb : 16 ≤ b)
    (ae : 4*(r*12)+8 ≤ b) (ad : (2^(r*12+1))^(2^(r*12+1)) ≤ b) :
    (∀ z ≤ N^4, z ≤ b^2 * (z.primesBelow.card + 1)) ∧
    (∀ j < N, (f j).divisors.card ≤ b) ∧ (∀ j < N, f j ≤ N^12) := by
  have many (z : ℕ) (hz : z ≤ N^4) : z ≤ b^2 * (z.primesBelow.card + 1) := by
    apply enoughPrimes _ ae
    rw [pow_mul,← eq]
    exact hz.trans (Nat.pow_le_pow_right (by rw [eq]; exact Nat.pow_pos (by omega)) (by decide))
  have bn : b ≤ N := by rw [eq]; exact Nat.le_self_pow hr.ne' _
  have top := cubicCap hf hb bn many
  refine ⟨many,fun j hj => fewDivisors (hf.1.2.1 j) ?_ ad,top⟩
  rw [pow_mul,← eq]
  exact top _ hj

/-- For every fixed squarefree d and every fixed k, the number of
multiples of d among the first n terms that are also ≤ n eventually
has (k+1)-st power at least n^k. -/
theorem abundant {f : ℕ → ℕ} (hf : IsLexMin f) {d : ℕ} (hd : Squarefree d) (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, n^k ≤
      ((range n).filter (fun i => d ∣ f i ∧ f i ≤ n)).card^(k+1) := by
  let M := 1200000 + 70000*k
  let j := M*12
  let a := 8*j+1
  let r := a*M
  let B := 16+d+(4*(r*12)+8)+(2^(r*12+1))^(2^(r*12+1))
  have lm : 1200000 ≤ M := Nat.le_add_right ..
  have pa : 0 < a := Nat.succ_pos _
  have pr : 0 < r := Nat.mul_pos pa (by omega)
  filter_upwards [powerBlock (a*(47000+M)) B (by positivity)] with n en
  obtain ⟨b,hb,lo,hi⟩ := en
  let H := b^a
  let N := H^M
  have gb : 16 ≤ b := by unfold B at hb; omega
  have pb : 0 < b := by omega
  have bh : b ≤ H := Nat.le_self_pow pa.ne' _
  have ph : 0 < H := by omega
  have hn : N = b^r := (pow_mul b a M).symm
  have sh : 4*(b^8)^j ≤ H := by
    unfold H a
    rw [← pow_mul,pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have he : N^12 ≤ H^(2^j) := by
    unfold N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ph (Nat.lt_two_pow_self (n:=j)).le
  have le : H^47000*N ≤ n := by
    rw [pow_mul,pow_add] at lo
    exact lo
  have gr : n ≤ H^(47000+M+1) := by
    apply hi.trans
    unfold H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right pb (by ring_nf; omega)
  obtain ⟨p,q,z⟩ := rawParameters hf pr hn gb (by unfold B at hb; omega) (by unfold B at hb; omega)
  have cap := cappedCount hf gb bh sh (Nat.pow_le_pow_right ph lm) he p q z hd
    (by unfold B at hb; omega) le
  let C := ((range n).filter (fun i => d ∣ f i ∧ f i ≤ n)).card
  change H^M ≤ C*H^22001 at cap
  have leM : H^(M-22001) ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H^22001 from Nat.pow_pos ph)
    rwa [← pow_add,Nat.sub_add_cancel (by omega : 22001 ≤ M)]
  calc
    _ ≤ (H^(47000+M+1))^k := Nat.pow_le_pow_left gr _
    _ ≤ (H^(M-22001))^(k+1) := by
      rw [← pow_mul H (47000+M+1) k,← pow_mul H (M-22001) (k+1)]
      apply Nat.pow_le_pow_right ph
      have eq : M-22001 = 1177999 + 70000*k := by unfold M; omega
      rw [eq]
      unfold M
      nlinarith
    _ ≤ _ := Nat.pow_le_pow_left leM _

section PrimeEstimate
open Real

/-- Chebyshev's five factorials. At each prime power the difference of
the five floors is at most one. -/
theorem floorFive (n b : ℕ) :
    30*n/b + n/b ≤ 1 + 15*n/b + 10*n/b + 6*n/b := by
  have div (a c : ℕ) (pc : 0 < c) (e : c*a = 30) :
      30*n/b/c = a*n/b := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm b,← e,Nat.mul_assoc,
      Nat.mul_div_mul_left _ _ pc]
  have z : ∀ t : ℕ, t+t/30 ≤ 1+t/2+t/3+t/5 := by
    intro t
    omega
  specialize z (30*n/b)
  rwa [div 1 30 (by decide) rfl,one_mul,div 15 2 (by decide) rfl,
    div 10 3 (by decide) rfl,div 6 5 (by decide) rfl] at z

theorem factorialFive (n : ℕ) :
    (30*n).factorial * n.factorial ∣
      (30*n).lcmUpto * (15*n).factorial * (10*n).factorial * (6*n).factorial := by
  have l := Nat.lcmUpto_pos (30*n)
  refine (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp ?_
  intro p
  by_cases hp : p.Prime
  · have eq (z : ℕ) (hz : z ≤ 30*n) :=
      Nat.factorization_factorial hp
        (show Nat.log p z < Nat.log p (30*n) + 1 from
          Nat.lt_succ_of_le (Nat.log_mono_right hz))
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [
      Finsupp.coe_add,Pi.add_apply, Nat.factorization_lcmUpto _ hp,
      eq (30*n) le_rfl,eq n (by omega),eq (15*n) (by omega),
      eq (10*n) (by omega),eq (6*n) (by omega)]
    have q := Finset.sum_le_sum (s:=Ico 1 (Nat.log p (30*n)+1))
      (fun i _ => floorFive n (p^i))
    simpa only [sum_add_distrib,sum_const,Nat.card_Ico,smul_eq_mul,mul_one,
      Nat.add_sub_cancel] using q
  simp only [Nat.factorization_eq_zero_of_not_prime _ hp,le_refl]


theorem logFactorialBounds (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*log n - n + 1 ≤ log n.factorial ∧
    log n.factorial ≤ (n:ℝ)*log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    have q : 0 < (n:ℝ)+1 := by positivity
    have l := Real.log_le_sub_one_of_pos (div_pos q p)
    have h := Real.log_le_sub_one_of_pos (div_pos p q)
    rw [Real.log_div q.ne' p.ne',le_sub_iff_add_le,le_div_iff₀ p] at l
    rw [Real.log_div p.ne' q.ne',le_sub_iff_add_le,le_div_iff₀ q] at h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Real.log_mul q.ne' (by positivity)]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

theorem fiveConstant :
    (138:ℝ)/5 ≤ 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 := by
  have a : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have b : log 15 = log 3 + log 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have c : log 10 = log 2 + log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have d : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  rw [a,b,c,d]
  linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9]

/-- The factor 23/25 is enough to beat the squarefree count even
using only the elementary upper bound 4^p for a primorial. -/
theorem piLower {M : ℕ} (hm : 0 < M) (mul : 30 ∣ M) :
    (23:ℝ)/25*M ≤ ((M.primeCounting:ℝ)+4)*log M := by
  obtain ⟨n,rfl⟩ := mul
  have pn : 0 < n := by omega
  have pr : 0 < (n:ℝ) := by exact_mod_cast pn
  have dv := Nat.le_of_dvd (by have := Nat.lcmUpto_pos (30*n); positivity)
    (factorialFive n)
  have dl := Real.log_le_log (by positivity) (show (↑((30*n).factorial*n.factorial):ℝ) ≤
      ↑((30*n).lcmUpto*(15*n).factorial*(10*n).factorial*(6*n).factorial)
       from by exact_mod_cast dv)
  have pl := Nat.lcmUpto_pos (30*n)
  simp only [Nat.cast_mul] at dl
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),← Chebyshev.psi_eq_log_lcmUpto] at dl
  have a := (logFactorialBounds (30*n) hm).1
  have b := (logFactorialBounds n pn).1
  have c := (logFactorialBounds (15*n) (by omega)).2
  have e := (logFactorialBounds (10*n) (by omega)).2
  have g := (logFactorialBounds (6*n) (by omega)).2
  have h := Chebyshev.psi_le_primeCounting_mul_log (30*n)
  have big (k : ℕ) (pk : 0 < k) (sk : k ≤ 30) :
      log (↑(k*n):ℝ) ≤ log (↑(30*n):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_right n sk)
  have c' := big 15 (by decide) (by decide)
  have e' := big 10 (by decide) (by decide)
  have g' := big 6 (by decide) (by decide)
  have lb : 1 ≤ log (↑(30*n):ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr
      (Real.exp_one_lt_d9.le.trans (by push_cast; linarith [show 1 ≤ (n:ℝ) by exact_mod_cast pn]))
  have co := mul_le_mul_of_nonneg_right fiveConstant pr.le
  norm_num only [Nat.cast_mul,Nat.cast_ofNat, Real.log_mul (by norm_num : (30:ℝ) ≠ 0) pr.ne',
    Real.log_mul (by norm_num : (15:ℝ) ≠ 0) pr.ne',
    Real.log_mul (by norm_num : (10:ℝ) ≠ 0) pr.ne',
    Real.log_mul (by norm_num : (6:ℝ) ≠ 0) pr.ne'] at a c e g c' e' g' lb h dl ⊢
  linarith only [a,b,c,e,g,c',e',g',lb,h,dl,co]

end PrimeEstimate

/-- Exclude the multiples of 4, 9 and 25. We keep the pairwise
intersections in the estimate and need no density theorem. -/
theorem squarefreeCount (d : ℕ) :
    900 * ((range d).filter fun z => Squarefree (z+1)).card ≤ 577*d + 2700 := by
  let A (p : ℕ) := (range d).filter (fun z => p ∣ z+1)
  have ix {a b : ℕ} (co : a.Coprime b) : A a ∩ A b ⊆ A (a*b) := by
    intro z hz
    obtain ⟨h,k⟩ := mem_inter.mp hz
    obtain ⟨g,f⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨g,co.mul_dvd_of_dvd_of_dvd f (mem_filter.mp k).2⟩
  let S := (range d).filter fun z => Squarefree (z+1)
  have sub : S ∪ (A 4 ∪ (A 9 ∪ A 25)) ⊆ range d := by
    unfold S A
    simp only [union_subset_iff, filter_subset, and_self]
  have dp : Disjoint S (A 4 ∪ (A 9 ∪ A 25)) := by
    apply disjoint_left.mpr
    intro z hz hn
    have ns := Nat.squarefree_iff_prime_squarefree.mp (mem_filter.mp hz).2
    rcases mem_union.mp hn with h | h
    · exact ns 2 (by decide) (mem_filter.mp h).2
    rcases mem_union.mp h with h | h
    · exact ns 3 (by decide) (mem_filter.mp h).2
    exact ns 5 (by decide) (mem_filter.mp h).2
  have cap := card_le_card sub
  rw [card_union_of_disjoint dp,card_range] at cap
  have a := card_union_add_card_inter (A 9) (A 25)
  have b := card_union_add_card_inter (A 4) (A 9 ∪ A 25)
  rw [inter_union_distrib_left] at b
  have c := card_union_le (A 4 ∩ A 9) (A 4 ∩ A 25)
  have e := card_le_card (ix (by decide : Nat.Coprime 4 9))
  have g := card_le_card (ix (by decide : Nat.Coprime 4 25))
  have h := card_le_card (ix (by decide : Nat.Coprime 9 25))
  have count (p : ℕ) : (A p).card = d/p := Nat.card_multiples _ _
  rw [count,count] at a
  rw [count] at b e g h
  change 900 * S.card ≤ _
  omega

/-- The gap immediately above the primorial, indexed by the first
prime not in the product. -/
theorem nextProduct (P : ℕ) (hp : P.Prime) :
    primorial P = primorial (P-1) * P := by
  have e : P-1+1 = P := Nat.sub_add_cancel hp.one_lt.le
  unfold primorial
  rw [e, Finset.range_add_one, filter_insert, if_pos hp, prod_insert
    (by simp), Nat.mul_comm]

theorem primorialBig {P : ℕ} (h : 13 ≤ P) :
    2310 ≤ primorial (P-1) ∧ 100*P ≤ primorial (P-1) := by
  have l : 2310 ≤ primorial (P-1) :=
    (show 2310 ≤ primorial 11 by decide).trans (primorial_mono (by omega))
  refine ⟨l,?_⟩
  by_cases sm : P ≤ 23
  · omega
  obtain ⟨p,hp,lw,up⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((P-1)/2) (by omega)
  have pd := hp.dvd_primorial_iff.mpr (by omega : p ≤ P-1)
  have cop : p.Coprime (primorial 7) :=
    hp.coprime_iff_not_dvd.mpr (fun k => by have := hp.dvd_primorial_iff.mp k; omega)
  have dv := cop.mul_dvd_of_dvd_of_dvd pd
    (primorial_dvd_primorial (by omega : 7 ≤ P-1))
  have sz := Nat.le_of_dvd (primorial_pos _) dv
  rw [show primorial 7 = 210 by decide] at sz
  omega

theorem manyPrimorial {P : ℕ} (hp : P.Prime) (h : 13 ≤ P) :
    92*primorial (P-1) ≤ 139*((primorial P).primeCounting + 4) := by
  let d := primorial (P-1)
  have pd : 0 < d := primorial_pos _
  have top : Real.log (primorial P) ≤ 139/100 * (P:ℝ) := by
    have l := Real.log_le_log (by exact_mod_cast primorial_pos P : 0 < (↑(primorial P):ℝ))
      (show (↑(primorial P):ℝ) ≤ 4^P by exact_mod_cast primorial_le_four_pow P)
    rw [Real.log_pow] at l
    have lf : Real.log 4 ≤ 139/100 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    exact l.trans ((mul_le_mul_of_nonneg_left lf (Nat.cast_nonneg P)).trans_eq (mul_comm ..))
  have hm : 30 ∣ primorial P := by
    rw [← show primorial 5 = 30 by decide]
    exact primorial_dvd_primorial (by omega)
  have low := (piLower (primorial_pos P) hm).trans
    (mul_le_mul_of_nonneg_left top (by positivity))
  have eq : (↑(primorial P):ℝ) = (d:ℝ)*P := by
    rw [nextProduct P hp,Nat.cast_mul]
  rw [eq] at low
  have H : 92*(d:ℝ) ≤ 139*(↑(primorial P).primeCounting+4:ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < P by exact_mod_cast hp.pos)
    linarith
  exact_mod_cast H

theorem smallPiBound {M k : ℕ} (pm : 0 < M) (h : 30 ∣ M)
    (bound : M*2^k ≤ 5^k) : 23*M ≤ (M.primeCounting + 4)*25*k := by
  have up : Real.log M ≤ (k:ℝ) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have w : (M:ℝ)*2^k ≤ 5^k := by exact_mod_cast bound
    rw [show (k:ℝ) = k*1 by ring,Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (by linarith [Real.exp_one_gt_d9] : (5:ℝ)/2 ≤ Real.exp 1) k)
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact w
  have bl := (piLower pm h).trans (mul_le_mul_of_nonneg_left up (by positivity))
  have z : 23*(M:ℝ) ≤ ((M.primeCounting:ℝ) + 4)*25*k := by linarith
  exact_mod_cast z

theorem enoughDebuts {P : ℕ} (hp : P.Prime) (hp5 : 5 ≤ P) :
    ((range (primorial (P-1))).filter fun z => Squarefree (z+1)).card <
      ((primorial P).primesLE \ (P-1).primesLE).card := by
  let Q := (primorial P).primesLE \ (P-1).primesLE
  have up : (primorial P).primeCounting ≤ Q.card + (P-1) := by
    have le : (primorial P).primesLE ⊆ Q ∪ Ico 1 P := by
      intro q hq
      by_cases h : q < P
      · exact mem_union_right _ (mem_Ico.mpr ⟨(Nat.mem_primesLE.mp hq).2.pos,h⟩)
      have nq : q ∉ (P-1).primesLE := fun i => by have := (Nat.mem_primesLE.mp i).1; omega
      exact mem_union_left _ (mem_sdiff.mpr ⟨hq,nq⟩)
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (card_le_card le).trans ((card_union_le ..).trans_eq (by rw [Nat.card_Ico]))
  have low := squarefreeCount (primorial (P-1))
  by_cases large : 13 ≤ P
  · have := manyPrimorial hp large
    obtain ⟨_,u⟩ := primorialBig large
    have := (primorialBig large).1
    change _ < Q.card
    omega
  have cases : P = 5 ∨ P = 7 ∨ P = 11 := by
    have : P ≤ 12 := by omega
    interval_cases P <;> first | omega | revert hp; decide
  rcases cases with rfl|rfl|rfl
  · apply lt_of_le_of_lt ((card_filter_le ..).trans (card_range _).le)
    rw [show primorial 5 = 30 by decide]
    decide
  · have v := smallPiBound (M:=210) (k:=6) (by decide) (by decide) (by decide)
    change _ < Q.card
    rw [show primorial (7-1) = 30 by decide] at low ⊢
    rw [show primorial 7 = 210 by decide] at up
    omega
  · have v := smallPiBound (M:=2310) (k:=9) (by decide) (by decide) (by decide)
    change _ < Q.card
    rw [show primorial (11-1) = 210 by decide] at low ⊢
    rw [show primorial 11 = 2310 by decide] at up
    omega

section PrimeWindow
variable {f x : ℕ → ℕ} (hf : IsLexMin f) (hx : ∀ j, f j = x j * x (j+1) * x (j+2))
  (h0 : x 0 = 1) (h1 : x 1 = 1) (h2 : x 2 = 1) {q i N : ℕ}
include hf hx h0 h1 h2

theorem startsBelow (hq : q.Prime) (ha : ∀ j < N, ¬ q ∣ f j) :
    ∀ j < N+2, x j < q := by
  rintro (_|_|j) hj
  · rw [h0]; exact hq.one_lt
  · rw [h1]; exact hq.one_lt
  have sm : j < N := by omega
  by_contra! h
  have bad (k : ℕ) (hk : k < N) (e : x (k+2) = q) : False :=
    ha k hk (e ▸ xd hx k)
  rcases h.eq_or_lt with he|hl
  · exact bad j sm he.symm
  obtain ⟨k,hk,eq⟩ := debuted hf hx h2 hq sm hl
  exact bad k hk eq

/-- @TheWaler's prime deadline, via injectivity and the start bound. -/
theorem debutDeadline (hq : q.Prime) :
    ∃ i < q^3, x (i+2) = q ∧ (∀ j < i, ¬ q ∣ f j) ∧ x (i+1) < q := by
  have has : ∃ i < q^3, q ∣ f i := by
    by_contra! h
    have ub := startsBelow hf hx h0 h1 h2 hq h
    have less : (range (q^3)).card ≤ (Ico 1 (q^3)).card := by
      apply card_le_card_of_injOn f _ hf.1.1.injOn
      intro j hj
      have jn := mem_range.mp hj
      apply mem_Ico.mpr
      refine ⟨fp hf _,?_⟩
      rw [hx,show q^3 = q*q*q by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (ub j (by omega)) (ub (j+1) (by omega))) (ub (j+2) (by omega))
    rw [card_range,Nat.card_Ico] at less
    have p : 0 < q^3 := Nat.pow_pos hq.pos
    omega
  let i := Nat.find has
  obtain ⟨hi,hqf⟩ := Nat.find_spec has
  have first : ∀ j < i, ¬ q ∣ f j :=
    fun j hj h => Nat.find_min has hj ⟨hj.trans hi,h⟩
  obtain ⟨dv,lt⟩ := firstStart hf hx h2 hqf first
  exact ⟨i,hi,((hq.dvd_iff_eq (lt hq.one_lt).ne').mp dv).symm,first,
    startsBelow hf hx h0 h1 h2 hq first (i+1) (by omega)⟩

omit h0 h1 h2 in
theorem afterDebut (e : x (i+2) = q) (h : ∀ j < i, ¬q ∣ f j)
    {v : ℕ} (sv : Squarefree v) (cv : v.Coprime (f i)) (lv : v < x (i+3)) :
    x i = v := by
  obtain ⟨k,hk,hf'⟩ := replaceStart hf hx (Nat.succ_pos i) sv cv lv
  change f k = x (i+1) * x (i+2) * v at hf'
  have eq : k = i := by
    by_contra hn
    apply h k (by omega)
    rw [hf',e]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  rw [eq,hx,mul_assoc] at hf'
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (xp hf hx _) (xp hf hx _))
    (hf'.trans (mul_comm ..))

omit h0 h1 h2 in
theorem secondAfter (e : x (i+2) = q) (h : ∀ j < i, ¬q ∣ f j)
    {v : ℕ} (sv : Squarefree v) (cv : v.Coprime (f (i+1))) (lv : v < x (i+4)) :
    x i*x (i+1) = x (i+3)*v ∨ x (i+1) = v := by
  obtain ⟨k,hk,hf'⟩ := replaceStart hf hx (show 0 < i+2 by omega) sv cv lv
  change f k = x (i+2) * x (i+3) * v at hf'
  have lo : i ≤ k := by
    by_contra! hn
    apply h k hn
    rw [hf',e]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  rcases lo.eq_or_lt with rfl|u
  · rw [hx] at hf'
    left
    apply Nat.eq_of_mul_eq_mul_right (xp hf hx (i+2))
    exact hf'.trans (by ac_rfl)
  rw [show k = i+1 by omega,hx,mul_assoc] at hf'
  right
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (xp hf hx _) (xp hf hx _))
    (hf'.trans (mul_comm ..))

omit h0 h1 h2 in
theorem afterSmall {p : ℕ} (e : x (i+2) = q) (h : ∀ j < i, ¬q ∣ f j)
    (hp : p.Prime) (pc : p.Coprime (f i)) : x (i+3) ≤ p := by
  by_contra! hl
  have eq := afterDebut hf hx e h hp.squarefree pc hl
  have eq1 := afterDebut hf hx e h squarefree_one (Nat.coprime_one_left _)
    (hp.one_lt.trans hl)
  exact hp.ne_one (eq.symm.trans eq1)

omit h0 h1 h2 in
theorem thirdSmall (hq : q.Prime) (lq : 3 < q)
    (e : x (i+2) = q) (h : ∀ j < i, ¬q ∣ f j) : x (i+4) ≤ 3 := by
  by_contra! big
  have b : x (i+1) = 1 := by
    rcases secondAfter hf hx e h squarefree_one (Nat.coprime_one_left _)
      (by omega) with z|u
    · have co := fresh hf hx i
      rw [mul_one] at z
      have div : x (i+3) ∣ f i := by rw [hx,← z]; exact dvd_mul_right ..
      have one : x (i+3) = 1 :=
        (Nat.gcd_eq_left div).symm.trans co
      rw [one] at z
      exact Nat.dvd_one.mp ((show x (i+1) ∣ x i*x (i+1) from dvd_mul_left ..).trans z.dvd)
    exact u
  have cq {p : ℕ} (hp : p.Prime) (u : p ≤ 3) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun z =>
      (show q ≠ p by omega) ((hq.dvd_iff_eq hp.ne_one).mp z))
  have small : x (i+3) ≤ 2 := by
    by_contra! huge
    have a := afterDebut hf hx e h squarefree_one (Nat.coprime_one_left _) (by omega)
    have pc : Nat.Coprime 2 (f i) := by
      rw [hx,e,a,b,one_mul,one_mul]
      exact cq Nat.prime_two (by decide)
    exact huge.not_ge (afterSmall hf hx e h Nat.prime_two pc)
  have old {p : ℕ} (hp : p.Prime) (u : p ≤ 3) (sm : x (i+3) < p) :
      x i = x (i+3)*p := by
    have pc : p.Coprime (f (i+1)) := by
      rw [hx,b,one_mul,e]
      exact (cq hp u).mul_right (hp.coprime_iff_not_dvd.mpr
        (fun v => sm.not_ge (Nat.le_of_dvd (xp hf hx _) v)))
    rcases secondAfter hf hx e h hp.squarefree pc (by omega) with z|z
    · rwa [b,mul_one] at z
    exact (hp.ne_one (z.symm.trans b)).elim
  have t := old Nat.prime_three le_rfl (by omega)
  by_cases u : x (i+3) < 2
  · have s := old Nat.prime_two (by decide) u
    have := xp hf hx (i+3)
    omega
  have a := afterDebut hf hx e h squarefree_one (Nat.coprime_one_left _) (by omega)
  omega

omit hf hx h0 h1 h2 in
/-- A squarefree multiple of the primorial below the next primorial
is the smaller primorial itself. -/
theorem primorialGap {P b : ℕ} (hp : P.Prime) (sb : Squarefree b)
    (dv : primorial (P-1) ∣ b) (sm : b < primorial P) :
    b = primorial (P-1) := by
  obtain ⟨k,rfl⟩ := dv
  rw [nextProduct P hp] at sm
  have sk := Nat.lt_of_mul_lt_mul_left sm
  by_cases hk : k = 1
  · rw [hk,mul_one]
  obtain ⟨p,hp',dk⟩ := Nat.exists_prime_and_dvd hk
  have co := (Nat.squarefree_mul_iff.mp sb).1
  have sp := (Nat.le_of_dvd (Nat.pos_of_ne_zero sb.of_mul_right.ne_zero) dk).trans_lt sk
  exact (hp'.coprime_iff_not_dvd.mp (co.symm.of_dvd_left dk)
    (hp'.dvd_primorial_iff.mpr (by omega))).elim

omit h0 h1 h2 in
/-- While the primorial is unvisited, the next primorial bounds
all debuts that we use. The start one step after such a debut is
strictly below the next prime. -/
theorem smallNext {P : ℕ} (hp : P.Prime) (hq : q.Prime)
    (low : P ≤ q) (up : q ≤ primorial P)
    (e : x (i+2) = q) (h : ∀ j < i, ¬q ∣ f j) (pre : x (i+1) < q)
    (miss : ∀ j < i, f j ≠ primorial (P-1)) :
    x (i+3) < P := by
  by_contra! big
  have a := afterDebut hf hx e h squarefree_one (Nat.coprime_one_left _)
    (hp.one_lt.trans_le big)
  have dv : primorial (P-1) ∣ x (i+1) := by
    apply subsetDiv (squarefree_primorial _)
    intro p pp dp
    have le := pp.dvd_primorial_iff.mp dp
    have pp0 := hp.pos
    by_contra nb
    have co : p.Coprime (f i) := by
      rw [hx,e,a,one_mul]
      exact (pp.coprime_iff_not_dvd.mpr nb).mul_right
        (pp.coprime_iff_not_dvd.mpr (fun z =>
          (show q ≠ p by omega) ((hq.dvd_iff_eq pp.ne_one).mp z)))
    have sh := afterSmall hf hx e h pp co
    omega
  have d0 : x (i+1) ∣ f i := by rw [hx,a,one_mul]; exact dvd_mul_right ..
  have b := primorialGap hp ((hf.1.2.1 _).squarefree_of_dvd d0) dv (pre.trans_le up)
  have pos : 0 < i := by
    by_contra! lo
    have t : q ∣ f i := e ▸ xd hx i
    rw [show i = 0 by omega,firstOne hf] at t
    exact hq.not_dvd_one t
  obtain ⟨k,hk,eq⟩ := replaceStart hf hx pos squarefree_one
    (Nat.coprime_one_left _) (e.symm ▸ hq.one_lt)
  apply miss k hk
  rwa [a,one_mul,mul_one,b] at eq

variable (he : ∀ j, (x j).Coprime (f (j+1)))
include he

omit h0 h1 h2 in
theorem debit {P : ℕ} (hp : P.Prime) (hp5 : 5 ≤ P) (hq : q.Prime)
    (low : P ≤ q) (up : q ≤ primorial P)
    (e : x (i+2) = q) (h : ∀ j < i, ¬q ∣ f j) (pre : x (i+1) < q)
    (miss : ∀ j ≤ i+3, f j ≠ primorial (P-1)) :
    f (i+3) < primorial (P-1) := by
  have sm := smallNext hf hx hp hq low up e h pre (fun j hj => miss j (by omega))
  have sn := thirdSmall hf hx hq (by omega) e h
  have co : (x (i+2)).Coprime (primorial (P-1)) := by
    rw [e]
    exact hq.coprime_iff_not_dvd.mpr (fun z => by
      have := hq.dvd_primorial_iff.mp z; omega)
  have pair : x (i+3)*x (i+4) ∣ primorial (P-1) := by
    have d0 : x (i+3)*x (i+4) ∣ f (i+3) := by rw [hx]; exact dvd_mul_right ..
    apply subsetDiv ((hf.1.2.1 _).squarefree_of_dvd d0)
    intro p pp dp
    apply pp.dvd_primorial_iff.mpr
    rcases pp.dvd_mul.mp dp with d|d
    · have := Nat.le_of_dvd (xp hf hx _) d; omega
    have := Nat.le_of_dvd (xp hf hx _) d; omega
  by_contra! hbig
  obtain ⟨j,hj,hf'⟩ := alignment hf hx he (i:=i+2) (squarefree_primorial _)
    pair co hbig
  exact miss j hj hf'

/-- The primorial immediately below P occurs no later than three
positions after the cubic deadline for primes up to the next primorial. -/
theorem primorialDeadline {P : ℕ} (hp : P.Prime) (hp5 : 5 ≤ P) :
    ∃ j < (primorial P)^3+3, f j = primorial (P-1) := by
  classical
  by_contra! miss
  let Q := (primorial P).primesLE \ (P-1).primesLE
  have props (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ P ≤ q ∧ q ≤ primorial P := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hq
    obtain ⟨r,p⟩ := Nat.mem_primesLE.mp u
    exact ⟨p,by by_contra! l; exact v (Nat.mem_primesLE.mpr ⟨by omega,p⟩),r⟩
  have debuts (q : ℕ) (hq : q ∈ Q) :
      ∃ i < q^3, x (i+2) = q ∧ (∀ j < i, ¬ q ∣ f j) ∧ x (i+1) < q :=
    debutDeadline hf hx h0 h1 h2 (props q hq).1
  choose! j hj using debuts
  apply (enoughDebuts hp hp5).not_ge
  change Q.card ≤ _
  apply card_le_card_of_injOn (fun q => f (j q+3) - 1)
  · intro q hq
    obtain ⟨pr,lo,up⟩ := props q hq
    obtain ⟨bound,e,h,b⟩ := hj q hq
    have le := bound.trans_le (Nat.pow_le_pow_left up _)
    have sm := debit hf hx he hp hp5 pr lo up e h b (fun k hk => miss k (by omega))
    have po := fp hf (j q+3)
    apply mem_filter.mpr
    dsimp only
    rw [Nat.sub_add_cancel po]
    exact ⟨mem_range.mpr (by omega),hf.1.2.1 _⟩
  intro q hq r hr eq
  have u := fp hf (j q+3)
  have v := fp hf (j r+3)
  dsimp only at eq
  have jj : j q = j r := Nat.add_right_cancel (hf.1.1
    (show f (j q+3) = f (j r+3) by omega))
  calc
    _ = x (j q+2) := (hj q hq).2.1.symm
    _ = x (j r+2) := by rw [jj]
    _ = r := (hj r hr).2.1

end PrimeWindow

theorem startsAtTwo {f : ℕ → ℕ} (hf : IsLexMin f) : f 1 = 2 := by
  have one := firstOne hf
  have upper : f 1 ≤ 2 := by
    refine greedyBound hf Nat.prime_two.squarefree ?_ ?_
    · intro j hj
      rw [show j = 0 by omega,one]
      decide
    intro _ p hp
    rw [show 1-1 = 0 by rfl,one,Nat.primeFactors_one] at hp
    exact (notMem_empty _ hp).elim
  have p := fp hf 1
  have ne : f 1 ≠ 1 := fun e => Nat.one_ne_zero (hf.1.1 (e.trans one.symm))
  omega

/-- Every primorial occurs. We may bound its position using Bertrand's
postulate instead of computing the next prime. Indices start at zero. -/
theorem everyPrimorial {f : ℕ → ℕ} (hf : IsLexMin f) (n : ℕ) :
    ∃ j < (primorial n * (2*n))^3+3, f j = primorial n := by
  by_cases sm : n < 3
  · have s : n ≤ 2 := by omega
    interval_cases n
    · exact ⟨0,by omega, (firstOne hf).trans (by decide)⟩
    · exact ⟨0,by omega, (firstOne hf).trans (by decide)⟩
    exact ⟨1,by omega,(startsAtTwo hf).trans (by decide)⟩
  let e := Nat.exists_infinite_primes (n+1)
  let P := Nat.find e
  have pr : P.Prime := (Nat.find_spec e).2
  have lo : n+1 ≤ P := (Nat.find_spec e).1
  have hp5 : 5 ≤ P := by
    by_contra! h
    rw [show P = 4 by omega] at pr
    exact (by decide : ¬Nat.Prime 4) pr
  obtain ⟨r,rp,rl,ru⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have up : P ≤ 2*n := (Nat.find_min' e ⟨rl,rp⟩).trans ru
  have eq : primorial (P-1) = primorial n := by
    apply Nat.dvd_antisymm _ (primorial_dvd_primorial (by omega))
    apply subsetDiv (squarefree_primorial _)
    intro p pp dp
    apply pp.dvd_primorial_iff.mpr
    by_contra! h
    have := pp.dvd_primorial_iff.mp dp
    exact Nat.find_min e (by change p < P; omega) ⟨h,pp⟩
  obtain ⟨x,h0,h1,h2,hx,he⟩ := threeGroups hf
  obtain ⟨j,hj,h⟩ := primorialDeadline hf hx h0 h1 h2 he pr hp5
  rw [nextProduct P pr,eq] at hj
  exact ⟨j,hj.trans_le (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ up) _) _),h.trans eq⟩

/-- Only numbers with a gap in their prime support could be missing. -/
theorem gap {f : ℕ → ℕ} (hf : IsLexMin f) {d : ℕ} (hd : Squarefree d)
    (miss : d ∉ Set.range f) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ ¬ p ∣ d ∧ q ∣ d := by
  have pos := Nat.pos_of_ne_zero hd.ne_zero
  have ex : ∃ p : ℕ, p.Prime ∧ ¬p ∣ d := by
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (d+1)
    exact ⟨p,pr,fun h => by have := Nat.le_of_dvd pos h; omega⟩
  let p := Nat.find ex
  have pr : p.Prime := (Nat.find_spec ex).1
  have np : ¬p ∣ d := (Nat.find_spec ex).2
  have dvd : primorial (p-1) ∣ d := by
    apply subsetDiv (squarefree_primorial _)
    intro q hq u
    have := hq.dvd_primorial_iff.mp u
    have := pr.pos
    by_contra v
    exact Nat.find_min ex (by change q < p; omega) ⟨hq,v⟩
  by_contra! h
  have rev : d ∣ primorial (p-1) := by
    apply subsetDiv hd
    intro q hq u
    apply hq.dvd_primorial_iff.mpr
    by_contra! lt
    have ne : p ≠ q := by intro e; exact np (e.symm ▸ u)
    exact h p q pr hq (by omega) np u
  obtain ⟨j,_,hj⟩ := everyPrimorial hf (p-1)
  exact miss ⟨j,hj.trans (Nat.dvd_antisymm dvd rev)⟩

/-!
## Sifting the multiples

The following two questions are about counts. Each test ignores the
possible term d in its search for smaller divisors. No permutation
or even positive asymptotic density is assumed in the proof below.
-/

/-- Can a sieve at some fixed power of the scale retain a proportion
at least n^(-ε) of the d-multiples on arbitrarily large scales, for
each ε > 0? Here n = b^(a*t), the sieve removes cofactors with a
prime below b^t, and the loss allowed is b. For the sifted count only,
we may wait as long as we like. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsLexMin f → ∀ d : ℕ, Squarefree d →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ ¬ p ∣ d ∧ q ∣ d) →
    ∃ a : ℕ, 0 < a ∧ ∀ t : ℕ, 0 < t → ∀ L : ℕ, ∃ b ≥ L, ∃ m : ℕ,
    let n := b^(a*t)
    let C := (range n).filter (fun i => d ∣ f i ∧ f i ≤ n)
    let S := ((range m).filter (fun i => d ∣ f i ∧ f i ≤ n)).filter (fun i => d < f i ∧
      ∀ u ∈ (f i).divisors, d < u → d ∣ u → d*b^t ≤ u)
    C.card ≤ b * S.card

/-- Look only at multiples strictly above d having no *earlier*
divisor in that same class. If every such record up to y
in a prefix introduces only primes of d, does the number of records
save some fixed power of y? The gcd retains the old primes. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsLexMin f → ∀ d : ℕ, Squarefree d →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ ¬ p ∣ d ∧ q ∣ d) →
    ∃ k Y : ℕ, 0 < k ∧ ∀ y ≥ Y, ∀ n : ℕ,
    let P := (range n).filter (fun i => f i ≤ y ∧ d < f i ∧ d ∣ f i ∧
      ∀ j ∈ range i, d < f j → d ∣ f j → ¬ f j ∣ f i)
    (∀ i ∈ P, f i ∣ d * Nat.gcd (f i) (f (i-1))) →
      P.card^(k+1) ≤ y^k

section Sieve
variable {f : ℕ → ℕ} {d n i k t E b : ℕ}

/-- A record where removal of a newly arrived prime can give
neither a smaller divisor above d nor d itself has only starting primes of d. -/
theorem recordBound (hf : IsLexMin f) (miss : d ∉ Set.range f)
    (hd : d ∣ f i) (hr : ∀ j ∈ range i, d < f j → d ∣ f j → ¬ f j ∣ f i) :
    f i ∣ d * Nat.gcd (f i) (f (i-1)) := by
  apply subsetDiv (hf.1.2.1 _)
  intro p hp hpf
  by_cases h : p ∣ f (i-1)
  · exact dvd_mul_of_dvd_right (Nat.dvd_gcd hpf h) _
  by_cases pd : p ∣ d
  · exact dvd_mul_of_dvd_left pd _
  have hi : 0 < i := by
    by_contra! h0
    rw [show i = 0 by omega,firstOne hf] at hpf
    exact hp.not_dvd_one hpf
  obtain ⟨v,e,_,⟨j,hj,ej⟩,_⟩ := dropPrime hf hi hp hpf h
  have dv : d ∣ f j := by
    rw [ej]
    rw [e] at hd
    exact (hp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left hd
  have gt := (Nat.le_of_dvd (fp hf _) dv).lt_of_ne (fun eq => miss ⟨j,eq.symm⟩)
  exact (hr j (mem_range.mpr hj) gt dv (by rw [e,ej]; exact dvd_mul_left ..)).elim

/-- Take the first earlier label in the class dividing the given
label, allowing the given index itself. The record test uses time
order and does not check whether d has occurred. -/
theorem firstRecord (gt : d < f i) (dv : d ∣ f i) :
    ∃ j ≤ i, d < f j ∧ d ∣ f j ∧ f j ∣ f i ∧
      ∀ l ∈ range j, d < f l → d ∣ f l → ¬ f l ∣ f j := by
  let R (j : ℕ) := d < f j ∧ d ∣ f j ∧ f j ∣ f i
  have e : ∃ j, R j := ⟨i,gt,dv,dvd_refl _⟩
  classical
  obtain ⟨a,c,g⟩ := Nat.find_spec e
  refine ⟨Nat.find e,Nat.find_min' e ⟨gt,dv,dvd_refl _⟩,a,c,g,?_⟩
  intro l hl m u v
  exact Nat.find_min e (mem_range.mp hl) ⟨m,u,v.trans g⟩

/-- Count a union of divisibility classes across the cofactor scales.
Each scale loses four powers of b and there are at most b scales. -/
theorem sieveUpper {S : Finset ℕ} (hf : IsLexMin f) {P : ℕ → Finset ℕ}
    (hb : 1 < b) (ht : 6*(k+1) ≤ t) (hn : t ≤ E) (he : E+1 ≤ b)
    (bound : ∀ j ∈ Icc t E, (P (b^(j+1))).card^(k+1) ≤ b * (b^(j+1))^k)
    (link : ∀ i ∈ S, f i ≤ b^E ∧ ∃ q, b^t ≤ f q ∧ f q ∣ f i ∧
      ∀ y, f q ≤ y → q ∈ P y) :
    S.card ≤ b^(E-3) := by
  classical
  have pb : 0 < b := by omega
  let T (j : ℕ) := S.filter fun i =>
    ∃ q ∈ P (b^(j+1)), f q ∣ f i ∧ f i ≤ f q * b^(E-j)
  have covers : S ⊆ (Icc t E).biUnion T := by
    intro i hi
    obtain ⟨ix,q,l,hq,m⟩ := link i hi
    have pq := (fp hf q).ne'
    let j := Nat.log b (f q)
    have lo := Nat.pow_log_le_self b pq
    have up := Nat.lt_pow_succ_log_self hb (f q)
    have tj : t ≤ j := (Nat.le_log_iff_pow_le hb pq).mpr l
    have je : j ≤ E := (Nat.pow_le_pow_iff_right hb).mp
      (lo.trans ((Nat.le_of_dvd (fp hf i) hq).trans ix))
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨tj,je⟩,mem_filter.mpr
      ⟨hi,q,m _ up.le,hq,ix.trans ?_⟩⟩
    calc
      _ = b^j * b^(E-j) := by rw [← pow_add,Nat.add_sub_of_le je]
      _ ≤ _ := Nat.mul_le_mul_right _ lo
  have one (j : ℕ) (hj : j ∈ Icc t E) : (T j).card ≤ b^(E-4) := by
    obtain ⟨tj,je⟩ := mem_Icc.mp hj
    have ph : (P (b^(j+1))).card ≤ b^(j-4) := by
      apply (Nat.pow_le_pow_iff_left (by omega : k+1 ≠ 0)).mp
      apply (bound j hj).trans
      rw [← pow_mul,← pow_mul,← pow_succ']
      apply Nat.pow_le_pow_right pb
      have eq : (j-4)*(k+1) + 4*(k+1) = j*(k+1) := by
        rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
      nlinarith
    have sz : (T j).card ≤ b^(E-j) * (P (b^(j+1))).card :=
      codeTransfer hf.1.1 (fp hf) (fun _ hi => (mem_filter.mp hi).2)
    apply sz.trans
    apply (Nat.mul_le_mul_left (b^(E-j)) ph).trans
    rw [← pow_add,show E-j+(j-4) = E-4 by omega]
  apply (card_le_card covers).trans
  apply card_biUnion_le.trans
  have u : ∑ j ∈ Icc t E, (T j).card ≤ (Icc t E).card * b^(E-4) := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul (Icc t E) (fun j => (T j).card)
      (b^(E-4)) one
  apply u.trans
  rw [Nat.card_Icc]
  apply (Nat.mul_le_mul_right _ ((Nat.sub_le (E+1) t).trans he)).trans
  rw [← pow_succ',show E-4+1 = E-3 by omega]

/-- A sufficient way to prove the sieve test. It is enough to get
all prime cofactors larger than d, with no bound on their positions.
In particular the permutation conjecture would imply H1. -/
theorem sieve_of_prime_multiples
    (primes : ∀ F : ℕ → ℕ, IsLexMin F → ∀ D : ℕ, Squarefree D →
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ ¬ p ∣ D ∧ q ∣ D) →
      ∀ p : ℕ, D < p → p.Prime → ∃ j, F j = D*p) : H1 := by
  classical
  intro F hf D hd gd
  refine ⟨2,by omega,?_⟩
  intro T pt L
  let r := L+D+4*(8*T)+8
  let U := r^(8*T-1)
  let W := r^(8*T-4)
  have gr : 4 ≤ r := by unfold r; omega
  have pr : 0 < r := by omega
  have pw : 0 < W := Nat.pow_pos pr
  let P := U.primesBelow.filter fun p => r^(4*T) ≤ p
  have many : W ≤ P.card := by
    have q := enoughPrimes (show U ≤ r^(8*T) from Nat.pow_le_pow_right pr (by omega))
      (show 4*(8*T)+8 ≤ r by unfold r; omega)
    have sub : U.primesBelow ⊆ P ∪ range W := by
      intro p hp
      by_cases h : r^(4*T) ≤ p
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
      exact mem_union_right _ (mem_range.mpr
        ((lt_of_not_ge h).trans_le (Nat.pow_le_pow_right pr (by omega : 4*T ≤ 8*T-4))))
    have sz := (card_le_card sub).trans (card_union_le ..)
    rw [card_range] at sz
    have sc : r*W ≤ U.primesBelow.card + 1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < r^2 from Nat.pow_pos pr)
      rw [show r^2 * (r*W) = U by
        unfold W U
        rw [← pow_succ',← pow_add,show 2+(8*T-4+1) = 8*T-1 by omega]]
      exact q
    have := (Nat.mul_le_mul_right W gr).trans sc
    omega
  have gp (p : ℕ) (hp : p ∈ P) : D < p :=
    calc
      _ < r := by unfold r; omega
      _ ≤ r^(4*T) := Nat.le_self_pow (by omega) _
      _ ≤ p := (mem_filter.mp hp).2
  have hits (p : ℕ) (hp : p ∈ P) : ∃ j, F j = D*p :=
    primes F hf D hd gd p (gp p hp)
      (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  choose! j hj using hits
  let m := P.sup j + 1
  let C := (range ((r^4)^(2*T))).filter (fun i => D ∣ F i ∧ F i ≤ (r^4)^(2*T))
  let S := ((range m).filter (fun i => D ∣ F i ∧ F i ≤ (r^4)^(2*T))).filter
    (fun i => D < F i ∧ ∀ u ∈ (F i).divisors, D < u → D ∣ u → D*(r^4)^T ≤ u)
  have pd := Nat.pos_of_ne_zero hd.ne_zero
  have keep : P.card ≤ S.card := by
    refine card_le_card_of_injOn j ?_ ?_
    · intro p hp
      have above := gp p hp
      obtain ⟨less,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
      have jm : j p < m := Nat.lt_succ_of_le (Finset.le_sup hp)
      apply mem_filter.mpr
      rw [mem_filter,hj p hp]
      refine ⟨⟨mem_range.mpr jm,dvd_mul_right ..,?_⟩,lt_mul_of_one_lt_right pd prime.one_lt,?_⟩
      · calc
          _ ≤ r*U := Nat.mul_le_mul (by unfold r; omega) less.le
          _ = (r^4)^(2*T) := by
            unfold U
            rw [← pow_succ',← pow_mul,show 8*T-1+1 = 4*(2*T) by omega]
      intro u hu gu du
      obtain ⟨v,rfl⟩ := du
      have dv := Nat.dvd_of_mul_dvd_mul_left pd (Nat.mem_divisors.mp hu).1
      have ev := (prime.dvd_iff_eq (by intro eq; rw [eq,mul_one] at gu; omega)).mp dv
      rw [← ev,← pow_mul]
      exact Nat.mul_le_mul_left _ (mem_filter.mp hp).2
    intro p hp q hq h
    apply Nat.eq_of_mul_eq_mul_left pd
    rw [← hj p hp,← hj q hq,h]
  refine ⟨r^4,(show L ≤ r by unfold r; omega).trans (Nat.le_self_pow (by decide) _),m,?_⟩
  change C.card ≤ r^4 * S.card
  calc
    _ ≤ (r^4)^(2*T) := (card_filter_le ..).trans (card_range _).le
    _ = r^4 * W := by
      unfold W
      rw [← pow_mul,← pow_add,show 4*(2*T) = 4+(8*T-4) by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ (many.trans keep)

theorem sieveContradiction (h1 : H1) (h2 : H2)
    (hf : IsLexMin f) (hd : Squarefree d) (miss : d ∉ Set.range f) : False := by
  have gd := gap hf hd miss
  obtain ⟨a,pa,sw⟩ := h1 f hf d hd gd
  obtain ⟨k,Y,_,cap⟩ := h2 f hf d hd gd
  let t := 6*(k+1)
  have pt : 0 < t := by unfold t; omega
  let E := a*t
  have te : t ≤ E := Nat.le_mul_of_pos_left t pa
  have pe : 6 ≤ E := by unfold t at *; omega
  obtain ⟨W,hw⟩ := Filter.eventually_atTop.1 (abundant hf hd (E-1))
  obtain ⟨b,lb,m,ret⟩ := sw t pt (2+Y+d+W+E)
  have hb : 1 < b := by omega
  have nb : b ≤ b^E := Nat.le_self_pow (by omega) _
  let C := (range (b^E)).filter (fun i => d ∣ f i ∧ f i ≤ b^E)
  let S := ((range m).filter (fun i => d ∣ f i ∧ f i ≤ b^E)).filter (fun i => d < f i ∧
    ∀ u ∈ (f i).divisors, d < u → d ∣ u → d*b^t ≤ u)
  change C.card ≤ b * S.card at ret
  have rough : b^(E-1) ≤ C.card := by
    apply (Nat.pow_le_pow_iff_left (by omega : E ≠ 0)).mp
    have H := hw (b^E) (by omega)
    rw [show E-1+1 = E by omega,← pow_mul,Nat.mul_comm E, pow_mul] at H
    exact H
  let P (y : ℕ) := (range m).filter
    (fun i => f i ≤ y ∧ d < f i ∧ d ∣ f i ∧
      ∀ j ∈ range i, d < f j → d ∣ f j → ¬ f j ∣ f i)
  have thin : S.card ≤ b^(E-3) := by
    refine sieveUpper (P:=P) (k:=k) (t:=t) hf hb le_rfl te (by omega) ?_ ?_
    · intro j _
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < b))
      apply cap _ ((show Y ≤ b by omega).trans (Nat.le_self_pow (by omega) _)) m
      intro i hi
      obtain ⟨_,_,dv,jj⟩ := (mem_filter.mp hi).2
      exact recordBound hf miss dv jj
    intro i hi
    obtain ⟨hc,gt,hg⟩ := mem_filter.mp hi
    obtain ⟨hn,di,bi⟩ := mem_filter.mp hc
    obtain ⟨q,qi,dq,v,h,early⟩ := firstRecord gt di
    have pos := Nat.pos_of_ne_zero hd.ne_zero
    have lb := hg _ (Nat.mem_divisors.mpr ⟨h,(fp hf _).ne'⟩) dq v
    exact ⟨bi,q,(Nat.le_mul_of_pos_left _ pos).trans lb,h,
      fun y hy => mem_filter.mpr ⟨mem_range.mpr (qi.trans_lt (mem_range.mp hn)),
        hy,dq,v,early⟩⟩
  have fail := rough.trans (ret.trans (Nat.mul_le_mul_left b thin))
  rw [← pow_succ'] at fail
  exact (Nat.pow_lt_pow_right hb (show E-3+1 < E-1 by omega)).not_ge fail

end Sieve

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338441.main := by
  intro h1 h2 f hf
  ext d
  constructor
  · rintro ⟨j,rfl⟩
    exact hf.1.2.1 _
  intro hd
  by_contra miss
  change Squarefree d at hd
  exact sieveContradiction h1 h2 hf hd miss

end OMA.R_oeis_a338441_R3
