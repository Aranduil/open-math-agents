import OMAReductions.R_oeis_a227202_R1_H1_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A227202
-- Extends @hafidh561's base through 200 using a common endpoint.
-- All starting primes up to 449, in both residue classes, reach 449.

open OMA.S_oeis_a227202

/-- Starting at exponent i with v = p^i mod q, check that the first
return to 1 from this point occurs exactly k steps later. -/
private def scan (p q : ℕ) : ℕ → ℕ → Bool
  | 0, v => v == 1
  | k+1, v => (v != 1) && scan p q k (v*p%q)

private lemma scan_spec (p q i k : ℕ) (hq : 1 < q)
    (h : scan p q k (p^i%q) = true) :
    (p : ZMod q)^(i+k) = 1 ∧ ∀ m, i ≤ m → m < i+k → (p : ZMod q)^m ≠ 1 := by
  have one (j : ℕ) : (p : ZMod q)^j = 1 ↔ p^j%q = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq]
  induction k generalizing i with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    exact ⟨(one i).mpr h,fun _ lo hi => (not_lt_of_ge lo hi).elim⟩
  | succ k ih =>
    simp only [scan,Bool.and_eq_true,bne_iff_ne,Nat.mod_mul_mod] at h
    have old := ih (i+1) (by rw [pow_succ]; exact h.2)
    rw [show i+(k+1) = i+1+k by omega]
    refine ⟨old.1,fun m lo hi => ?_⟩
    rcases eq_or_lt_of_le lo with rfl|e
    · exact mt (one _).mp h.1
    · exact old.2 m e hi

-- To establish the cut at b there is no need to evaluate the least
-- prime for each p. Any admissible witness q up to b suffices.
private def edge (p q : ℕ) : Bool :=
  decide q.Prime && scan p q (q-2) (p%q)

private def covered (b p : ℕ) : Bool :=
  if p.Prime then (List.range (min (b-p) 44)).any (fun j => edge p (p+1+j)) else true

private lemma advance (b p : ℕ) (hp : p.Prime) (h : covered b p = true) :
    p < next p ∧ (next p).Prime ∧ next p ≤ b := by
  rw [covered, if_pos hp] at h
  obtain ⟨j,hj,hq⟩ := List.any_eq_true.mp h
  replace hj := List.mem_range.mp hj
  let q := p+1+j
  have pq : p < q := by unfold q; omega
  have qb : q ≤ b := by unfold q; omega
  have pr : q.Prime ∧ scan p q (q-2) (p%q) = true := by
    simpa only [edge, Bool.and_eq_true, decide_eq_true_eq] using hq
  have hlo := pr.1.one_lt
  have test := scan_spec p q 1 (q-2) hlo (by rw [pow_one]; exact pr.2)
  rw [show 1+(q-2)=q-1 by omega] at test
  have good : IsPrimitiveRoot (p : ZMod q) (q-1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_iff (by omega)]
    exact ⟨test.1,fun m hi lo => test.2 m lo hi⟩
  let T := {t : ℕ | p < t ∧ t.Prime ∧ IsPrimitiveRoot (p : ZMod t) (t-1)}
  have w : q ∈ T := ⟨pq,pr.1,good⟩
  have best : sInf T ∈ T := Nat.sInf_mem ⟨q,w⟩
  exact ⟨best.1,best.2.1,(Nat.sInf_le w).trans qb⟩

/-- A finite cut closed under the least-successor rule has a single sink. -/
theorem coalescence (b : ℕ)
    (h : ∀ p : ℕ, p < b → p.Prime → p < next p ∧ (next p).Prime ∧ next p ≤ b)
    (p : ℕ) (hp : p.Prime) (hb : p ≤ b) : ∃ k ≤ b-p, next^[k] p = b := by
  suffices go : ∀ d p : ℕ, p.Prime → p ≤ b → b-p ≤ d → ∃ k ≤ b-p, next^[k] p = b from
    go (b-p) p hp hb le_rfl
  intro d
  induction d with
  | zero =>
    intro a _ lo hi
    exact ⟨0,by omega,by rw [Function.iterate_zero_apply]; omega⟩
  | succ d ih =>
    intro a ha lo hi
    rcases eq_or_lt_of_le lo with rfl|lt
    · exact ⟨0,by omega,rfl⟩
    obtain ⟨gt,prime,le⟩ := h a lt ha
    obtain ⟨k,hk,hit⟩ := ih (next a) prime le (by omega)
    exact ⟨k+1,by omega,by rw [Function.iterate_succ_apply,hit]⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private lemma table (i : ℕ) (hi : i < 23) :
    (List.range 20).all (fun j =>
      let p := 20*i+j
      decide (449 ≤ p) || covered 449 p) = true := by
  interval_cases i <;> decide +kernel

theorem reach_449 (p : ℕ) (hp : p.Prime) (le : p ≤ 449) :
    ∃ k ≤ 449-p, next^[k] p = 449 := by
  refine coalescence 449 ?_ p hp le
  intro a ha pr
  have h := List.all_eq_true.mp (table (a/20) (by omega)) (a%20)
    (List.mem_range.mpr (by omega))
  change (decide (449 ≤ 20*(a/20)+a%20) || covered 449 (20*(a/20)+a%20)) = true at h
  rw [show 20*(a/20)+a%20 = a by omega,decide_eq_false (not_le_of_gt ha)] at h
  exact advance 449 a pr (by simpa using h)

theorem OMA.solution : OMA.R_oeis_a227202_R1_H1_R1.H1 := by
  intro r le hr _ _
  obtain ⟨m,_,hm⟩ := reach_449 r hr (by omega)
  obtain ⟨n,_,hn⟩ := reach_449 2 Nat.prime_two (by decide)
  exact ⟨m,n,hm.trans hn.symm⟩
