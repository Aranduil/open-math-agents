import OMAReductions.R_oeis_a356851_R3

-- Reduction oeis-a356851.R3.H1.R1 of step oeis-a356851.R3.H1
-- Credit: @sturdy4days

namespace OMA.R_oeis_a356851_R3_H1_R1

/-
A356851, the first prime square. Use the primes q in (p², 2p²].
The two questions count occurrences of p*q, first without a condition
and then with the requirement that q divides the preceding term.

Why take the difference? If q does not divide the previous term,
p does. The next choice after p*q is therefore at most p² if that
square is missing. It cannot share q, so it is p*j. The products
p, 2p and 3p have already appeared. Distinct occurrences use different
j in [4,p), leaving at most p-4 such transitions before the square.

The bound in mixed_bound applies at every finite horizon T and
requires no upper bound on q. The two hypotheses below are still
open. The special case p = 5 follows by computing the first 18 terms.
-/

open OMA.S_oeis_a356851
open OMA.R_oeis_a356851_R3
  (valid persists pair_gcd adjacent minimum_at shares two_factors
   new_after flank small_products)

-- Credit: @cngilliland
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca212424f98dedda7f19b0b4937fa8f9a608f3ca/reductions/oeis-a356851.R3.lean#L515-L610
-- Use the prime flank and small product theorems of R3.
private lemma split_factor {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : 1 < Nat.gcd (p*q) x) : p ∣ x ∨ q ∣ x := by
  obtain ⟨r, hr, d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have dx := d.trans (Nat.gcd_dvd_right _ _)
  rcases hr.dvd_mul.mp (d.trans (Nat.gcd_dvd_left _ _)) with l | l
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp l ▸ dx)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp l ▸ dx)

private lemma pair_bound {p t : ℕ} (hp : p.Prime)
    (pair : ∀ x ∈ (terms t).take 2, p ∣ x) (miss : p^2 ∉ terms t) :
    «next» (terms t) ≤ p^2 := by
  rw [pow_two] at miss ⊢
  have pos := Nat.mul_pos hp.pos hp.pos
  apply minimum_at t _ pos miss
  rw [two_factors hp hp]
  exact fun x hx => shares hp pos (Nat.dvd_mul_right _ _) (pair x hx)

private lemma next_inj : Function.Injective (fun t => «next» (terms t)) := by
  have aux (i j : ℕ) (lt : i < j) : «next» (terms i) ≠ «next» (terms j) := by
    intro eq
    apply (valid j).2.1
    rw [← eq]
    exact persists (show i + 1 ≤ j from lt) (by rw [terms]; exact List.mem_cons_self)
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun h => aux j i h eq.symm))
    (le_of_not_gt (fun h => aux i j h eq))

private lemma not_seed {x : ℕ} (gt : 4 < x) : x ∉ terms 0 := by
  intro h
  change x ∈ [4,2,1] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> omega

private lemma forced_successor {p q t : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hq : q.Prime) (huge : p^2 < q)
    (e : «next» (terms t) = p*q) (away : ∀ x ∈ (terms t).take 1, ¬q ∣ x)
    (miss : p^2 ∉ terms (t+2)) :
    ∃ j : ℕ, 4 ≤ j ∧ j < p ∧ «next» (terms (t+1)) = p*j := by
  have before : p^2 ∉ terms t := fun h => miss (persists (show t ≤ t+2 by omega) h)
  have m1 : p^2 ∉ terms (t+1) := fun h => miss (persists (show t+1 ≤ t+2 by omega) h)
  have gt : p^2 < «next» (terms t) := by
    rw [e]
    exact huge.trans_le (Nat.le_mul_of_pos_left q hp.pos)
  have dp : ∀ x ∈ (terms t).take 1, p ∣ x := by
    obtain ⟨a,b,r,shape,_⟩ := adjacent t
    have s : terms (t+1) = p*q::a::b::r := by rw [terms,e,shape]
    intro x hx
    have eq : x = a := by simpa [shape] using hx
    subst x
    exact (split_factor hp hq (pair_gcd s)).resolve_right (away a hx)
  have pair : ∀ x ∈ (terms (t+1)).take 2, p ∣ x := by
    intro x hx
    rw [terms,e,List.take_succ_cons,List.mem_cons] at hx
    rcases hx with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact dp x h
  have small : «next» (terms (t+1)) < p^2 := by
    apply lt_of_le_of_ne (pair_bound hp pair m1)
    intro he
    apply miss
    rw [terms, he]
    exact List.mem_cons_self
  -- At the first visit to a p-multiple, p itself becomes a candidate.
  have prev : p ∈ terms t := by
    by_contra h
    have le := minimum_at t p hp.pos h (by
      rw [Nat.primeFactorsList_prime hp]
      exact fun x hx => shares hp hp.pos (dvd_refl _) (dp x hx))
    exact gt.not_ge (le.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left p hp.pos))
  have ni : p ∉ terms 0 := not_seed (by omega)
  obtain ⟨i,_,he⟩ := new_after prev ni
  have ilt : i < t := by
    by_contra! h
    exact (valid i).2.1 (by rw [he]; exact persists h prev)
  have gap : i+2 ≤ t := by
    by_contra! h
    have pre : ∀ x ∈ (terms t).take 2, p ∣ x := by
      rw [show t = i+1 by omega]
      exact (flank p i hp he).1
    exact gt.not_ge (pair_bound hp pre before)
  obtain ⟨double,triple⟩ := small_products p i hp he
  let y := «next» (terms (t+1))
  have step : terms (t+2) = y::p*q::terms t :=
    congrArg (List.cons y) (show terms (t+1) = p*q :: terms t by rw [terms,e])
  have gcd : 1 < Nat.gcd (p*q) y := by rw [Nat.gcd_comm]; exact pair_gcd step
  have pos : 0 < y := (valid _).1
  have pp := (split_factor hp hq gcd).resolve_right
    (fun h => (small.trans huge).not_ge (Nat.le_of_dvd pos h))
  obtain ⟨j,ej⟩ := pp
  have fresh : p*j ∉ terms (t+1) := by rw [←ej]; exact (valid _).2.1
  have nz : j ≠ 0 := by
    intro h
    rw [ej,h,Nat.mul_zero] at pos
    exact lt_irrefl _ pos
  have n1 : j ≠ 1 := by
    intro h
    rw [h,Nat.mul_one] at fresh
    exact fresh (persists (Nat.le_succ _) prev)
  have n2 : j ≠ 2 := by
    intro h
    rw [h] at fresh
    exact fresh (persists (show i+2 ≤ t+1 by omega) double)
  have n3 : j ≠ 3 := by
    intro h
    rw [h] at fresh
    exact fresh (persists (show i+3 ≤ t+1 by omega) triple)
  refine ⟨j,by omega,?_,ej⟩
  apply (Nat.mul_lt_mul_left hp.pos).mp
  rw [←ej,←pow_two]
  exact small

/-- Until the square appears, each product p*q preceded by a nonmultiple
of q uses a distinct successor p*j in a short interval. -/
theorem mixed_bound (p T : ℕ) (hp : p.Prime) (h5 : 5 < p)
    (miss : p^2 ∉ terms (T+1)) (S : Finset ℕ)
    (ok : ∀ q ∈ S, q.Prime ∧ p^2 < q ∧
      ∃ t < T, «next» (terms t) = p*q ∧ ∀ x ∈ (terms t).take 1, ¬q ∣ x) :
    S.card ≤ p-4 := by
  classical
  have data : ∀ q ∈ S, ∃ t j : ℕ, «next» (terms t) = p*q ∧
      4 ≤ j ∧ j < p ∧ «next» (terms (t+1)) = p*j := by
    intro q hq
    obtain ⟨prime,big,t,ht,e,away⟩ := ok q hq
    obtain ⟨j,a,b,c⟩ := forced_successor hp h5 prime big e away
      (fun h => miss (persists (show t+2 ≤ T+1 by omega) h))
    exact ⟨t,j,e,a,b,c⟩
  choose! i j hi hlo hhi hj using data
  have inside : Set.MapsTo j (S : Set ℕ) (Finset.Ico 4 p : Finset ℕ) :=
    fun q hq => Finset.mem_Ico.mpr ⟨hlo q hq,hhi q hq⟩
  have inj : Set.InjOn j (S : Set ℕ) := by
    intro a ha b hb he
    have idx : i a = i b := Nat.succ.inj (next_inj
      (show «next» (terms (i a+1)) = «next» (terms (i b+1)) by rw [hj a ha,hj b hb,he]))
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [←hi a ha,idx,hi b hb]
  simpa only [Nat.card_Ico] using
    Finset.card_le_card_of_injOn (s := S) (t := Finset.Ico 4 p) j inside inj

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6726d946a5c71e5dec98c48223636dbf80acac9/proofs/oeis-a356851.R1.H1.lean#L137-L177
-- The prefix certificate in R1.H1 suggests this step-by-step approach.
-- For this shorter prefix we can check the original predicate directly.
private lemma certify {t k : ℕ} {l : List ℕ} (e : terms t = l)
    (eligible : 0 < k ∧ k ∉ l ∧ ∀ x ∈ l.take k.primeFactorsList.length, 1 < Nat.gcd k x)
    (least : ∀ b < k, ¬ (0 < b ∧ b ∉ l ∧
      ∀ x ∈ l.take b.primeFactorsList.length, 1 < Nat.gcd b x)) :
    terms (t+1) = k::l := by
  rw [← e] at eligible least
  have eq : «next» (terms t) = k :=
    le_antisymm (minimum_at t k eligible.1 eligible.2.1 eligible.2.2)
      (le_of_not_gt fun h => least _ h (valid t))
  rw [terms,eq,e]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma five : 5^2 ∈ terms 15 := by
  have e0 : terms 0 = [4,2,1] := rfl
  have e1 := certify (k := 6) e0 (by decide +kernel) (by decide +kernel)
  have e2 := certify (k := 3) e1 (by decide +kernel) (by decide +kernel)
  have e3 := certify (k := 9) e2 (by decide +kernel) (by decide +kernel)
  have e4 := certify (k := 12) e3 (by decide +kernel) (by decide +kernel)
  have e5 := certify (k := 15) e4 (by decide +kernel) (by decide +kernel)
  have e6 := certify (k := 5) e5 (by decide +kernel) (by decide +kernel)
  have e7 := certify (k := 10) e6 (by decide +kernel) (by decide +kernel)
  have e8 := certify (k := 20) e7 (by decide +kernel) (by decide +kernel)
  have e9 := certify (k := 14) e8 (by decide +kernel) (by decide +kernel)
  have e10 := certify (k := 7) e9 (by decide +kernel) (by decide +kernel)
  have e11 := certify (k := 21) e10 (by decide +kernel) (by decide +kernel)
  have e12 := certify (k := 28) e11 (by decide +kernel) (by decide +kernel)
  have e13 := certify (k := 35) e12 (by decide +kernel) (by decide +kernel)
  have e14 := certify (k := 30) e13 (by decide +kernel) (by decide +kernel)
  have e15 := certify (k := 25) e14 (by decide +kernel) (by decide +kernel)
  change 25 ∈ terms 15
  rw [e15]
  exact List.mem_cons_self

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ∃ (T : ℕ) (S : Finset ℕ),
    2 * (p - 3) ≤ S.card ∧
      ∀ q ∈ S, q.Prime ∧ p^2 < q ∧ q ≤ 2 * p^2 ∧ p*q ∈ terms T

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ∀ S : Finset ℕ,
    (∀ q ∈ S, q.Prime ∧ p^2 < q ∧ q ≤ 2 * p^2 ∧
      ∃ t, «next» (terms t) = p*q ∧ ∃ x ∈ (terms t).take 1, q ∣ x) →
    S.card ≤ p - 3


theorem main : H1 → H2 → OMA.R_oeis_a356851_R3.H1 := by
  classical
  intro A B p hp hp3 _
  by_cases h5 : 5 < p
  · obtain ⟨T,S,hl,hs⟩ := A p hp h5
    refine ⟨T+1,?_⟩
    by_contra miss
    let M := S.filter fun q =>
      ∃ t, «next» (terms t) = p*q ∧ ∃ x ∈ (terms t).take 1, q ∣ x
    have mb : M.card ≤ p-3 := by
      apply B p hp h5 M
      intro q h
      obtain ⟨m,a⟩ := Finset.mem_filter.mp h
      obtain ⟨u,v,w,_⟩ := hs q m
      exact ⟨u,v,w,a⟩
    have ub : (S \ M).card ≤ p-4 := by
      apply mixed_bound p T hp h5 miss
      intro q h
      obtain ⟨sq,nM⟩ := Finset.mem_sdiff.mp h
      obtain ⟨u,v,_,seen⟩ := hs q sq
      have ni : p*q ∉ terms 0 :=
        not_seed (lt_of_lt_of_le (show 4 < p by omega) (Nat.le_mul_of_pos_right p u.pos))
      obtain ⟨t,_,e⟩ := new_after seen ni
      have ht : t < T := by
        by_contra! h
        exact (valid t).2.1 (by rw [e]; exact persists h seen)
      refine ⟨u,v,t,ht,e,?_⟩
      intro x hx d
      exact nM (Finset.mem_filter.mpr ⟨sq,t,e,x,hx,d⟩)
    have card := Finset.card_sdiff_add_card_eq_card (show M ⊆ S from Finset.filter_subset _ _)
    omega
  · have low : p ≤ 5 := le_of_not_gt h5
    interval_cases p
    · exact absurd hp (by decide)
    · exact ⟨15,five⟩

end OMA.R_oeis_a356851_R3_H1_R1
