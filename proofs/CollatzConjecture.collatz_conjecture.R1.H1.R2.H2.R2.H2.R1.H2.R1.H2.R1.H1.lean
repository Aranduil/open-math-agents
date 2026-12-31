import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403401
-- Credit: @aaddbda (collatzStep_even, collatzStep_odd in R1.H1.R2)
-- Source: https://lefttosolve.com/r/18749#reductions/CollatzConjecture.collatz_conjecture.R1.H1.R2.lean
-- Credit: @TheBeems (affine_eval and common-tail certificate method)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372355 (via LTS Wiki)

/-!
The fourteen starting residues in this branch are odd. We discard
every residue assumption and give an actual witness for all even n ≥ 2.
Even when 3 ∣ n the smaller point m must not be divisible by three.

The same quantitative conclusion extends to 1 mod 4 and to 77 odd
classes in the parent search, at modulus 294912. Each of these
has representatives outside both earlier exclusion lists. Of those
classes 32 use direct descent, and 45 use a single step from m.
-/

namespace CollatzShortMeet
open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2
  (collatzStep_even collatzStep_odd)

lemma odd_pair (u : ℕ) (hu : u % 2 = 1) :
    collatzStep (collatzStep u) = (3*u+1)/2 := by
  rw [collatzStep_odd hu, collatzStep_even (n := 3*u+1) (by omega)]

/-- The small point is on the forward orbit. The cost of clearing
a factor of three is at most two extra steps after removing twos. -/
theorem even_drop (n : ℕ) (hn : 2 ≤ n) (he : n%2 = 0) :
    ∃ m i : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ 4*m ≤ 3*n+2 ∧
      2^i ≤ 4*n ∧ collatzStep^[i] n = m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n%3 = 0
    · by_cases h2 : (n/2)%2 = 0
      · obtain ⟨m,i,hm,hlt,hcop,hs,hi,eq⟩ := ih (n/2) (by omega) (by omega) h2
        refine ⟨m,i+1,hm,by omega,hcop,by omega,?_,?_⟩
        · rw [pow_succ]; omega
        · rw [Function.iterate_succ_apply, collatzStep_even he, eq]
      · have ho : (n/2)%2 = 1 := by omega
        refine ⟨(3*(n/2)+1)/2,3,by omega,by omega,by omega,by omega,?_,?_⟩
        · norm_num <;> omega
        · change collatzStep (collatzStep (collatzStep n)) = _
          rw [collatzStep_even he, odd_pair _ ho]
    · refine ⟨n/2,1,by omega,by omega,by omega,by omega,?_,?_⟩
      · norm_num <;> omega
      · exact collatzStep_even he

theorem one_drop (n : ℕ) (hn : 2 ≤ n) (hr : n%4 = 1) :
    ∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 4*m = 3*n+1 ∧ collatzStep^[3] n = m := by
  refine ⟨(3*n+1)/2/2,by omega,by omega,by omega,?_⟩
  change collatzStep (collatzStep (collatzStep n)) = _
  rw [odd_pair n (by omega), collatzStep_even (n := (3*n+1)/2) (by omega)]

-- Credit: @TheBeems
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372355 (via LTS Wiki)
private theorem affine_eval (z t : ℕ) (p : ℕ × ℕ) :
    let f : ℕ × ℕ → ℕ × ℕ := fun a =>
      if a.2 % 2 = 0 then (a.1 / 2, a.2 / 2) else (3*a.1, 3*a.2+1)
    (∀ j : Fin t, ((f^[j.val]) p).1 % 2 = 0) →
    (collatzStep^[t]) (p.1*z+p.2) = ((f^[t]) p).1*z + ((f^[t]) p).2 := by
  intro f h
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    have hp : p.1 % 2 = 0 := by
      simpa using h ⟨0, Nat.zero_lt_succ t⟩
    have hx : (p.1*z+p.2)%2=p.2%2 := by
      rw [Nat.add_mod, Nat.mul_mod, hp]
      simp
    have he : collatzStep (p.1*z+p.2) = (f p).1*z+(f p).2 := by
      by_cases hb : p.2 % 2 = 0
      · have ha : p.1 = 2 * (p.1/2) := by omega
        have hb' : p.2 = 2 * (p.2/2) := by omega
        have hsum : p.1*z+p.2 = 2*(p.1/2*z+p.2/2) := by
          calc
            _ = (2*(p.1/2))*z+2*(p.2/2) := by rw [←ha, ←hb']
            _ = _ := by ring
        rw [collatzStep, if_pos (Nat.even_iff.mpr (hx.trans hb))]
        change (p.1*z+p.2)/2 = (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).1*z +
          (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).2
        rw [if_pos hb, hsum]
        exact Nat.mul_div_cancel_left _ (by decide)
      · rw [collatzStep, if_neg (fun hEven => hb (hx.symm.trans (Nat.even_iff.mp hEven)))]
        change 3*(p.1*z+p.2)+1 = (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).1*z +
          (if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)).2
        rw [if_neg hb]
        simp
        ring
    have hnext : ∀ j : Fin t, ((f^[j.val]) (f p)).1 % 2 = 0 := by
      intro j
      have hh := h ⟨j.val+1, by omega⟩
      simpa only [Function.iterate_succ_apply] using hh
    rw [Function.iterate_succ_apply, he, ih (f p) hnext, Function.iterate_succ_apply]

private theorem certify (r A B i j n : ℕ) (hr : n%294912 = r) :
    let f : ℕ × ℕ → ℕ × ℕ := fun a =>
      if a.2 % 2 = 0 then (a.1 / 2, a.2 / 2) else (3*a.1, 3*a.2+1)
    (i ≤ 24 ∧ j ≤ 1 ∧ 0 < B ∧ 1000*A ≤ 801*294912 ∧ 1000*B ≤ 801*r ∧
      A%3 = 0 ∧ B%3 ≠ 0 ∧
      (∀ l : Fin i, ((f^[l.val]) (294912,r)).1%2 = 0) ∧
      (∀ l : Fin j, ((f^[l.val]) (A,B)).1%2 = 0) ∧
      (f^[i]) (294912,r) = (f^[j]) (A,B)) →
    ∃ m s t : ℕ, 0 < m ∧ 1000*m ≤ 801*n ∧ m%3 ≠ 0 ∧ s ≤ 24 ∧ t ≤ 1 ∧
      collatzStep^[s] n = collatzStep^[t] m := by
  intro f cert
  obtain ⟨hi,hj,hpos,hA,hB,h3A,h3B,hs,ht,hit⟩ := cert
  let z := n/294912
  have he : n = 294912*z + r := by
    have heq := Nat.mod_add_div n 294912
    rw [hr] at heq
    unfold z
    omega
  refine ⟨A*z+B,i,j,by omega,?_,?_,hi,hj,?_⟩
  · rw [he]
    have hz := Nat.mul_le_mul_right z hA
    nlinarith only [hz,hB]
  · rw [Nat.add_mod, Nat.mul_mod, h3A]
    simpa using h3B
  · have h1 := affine_eval z i (294912,r) hs
    have h2 := affine_eval z j (A,B) ht
    change collatzStep^[i] (294912*z+r) = ((f^[i]) (294912,r)).1*z+((f^[i]) (294912,r)).2 at h1
    change collatzStep^[j] (A*z+B) = ((f^[j]) (A,B)).1*z+((f^[j]) (A,B)).2 at h2
    rw [he,h1,h2,hit]

/- All coefficients are checked for every intermediate step.
Equality of both final affine pairs gives orbit coincidence for every
quotient, including zero. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem residual (n : ℕ) (h : n%294912 ∈ ([17735,25583,25691,26267,30767,39551,40955,44447,44735,49055,49991,54815,57947,58271,68351,71807,73319,76271,76991,80879,81455,81563,86063,86639,90095,96251,99455,105467,105503,108959,110111,113819,119327,124007,128615,137327,137831,140783,141935,142151,145967,150107,151151,163967,164255,169151,170015,188519,196079,196511,197447,200795,201263,201839,205403,205979,215807,219263,219839,224447,225311,228335,233519,233663,243707,243815,253211,256667,257135,257567,261275,265307,270491,276071,284351,288671,289391]: List ℕ)) :
    ∃ m s t : ℕ, 0 < m ∧ 1000*m ≤ 801*n ∧ m%3 ≠ 0 ∧ s ≤ 24 ∧ t ≤ 1 ∧
      collatzStep^[s] n = collatzStep^[t] m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact certify 17735 177147 10654 24 0 n h (by decide)
  · exact certify 25583 177147 15368 24 0 n h (by decide)
  · exact certify 25691 177147 15433 24 0 n h (by decide)
  · exact certify 26267 118098 10519 23 1 n h (by decide)
  · exact certify 30767 177147 18482 24 0 n h (by decide)
  · exact certify 39551 177147 23758 24 0 n h (by decide)
  · exact certify 40955 177147 24602 24 0 n h (by decide)
  · exact certify 44447 177147 26699 24 0 n h (by decide)
  · exact certify 44735 177147 26872 24 0 n h (by decide)
  · exact certify 49055 236196 39289 22 1 n h (by decide)
  · exact certify 49991 236196 40039 22 1 n h (by decide)
  · exact certify 54815 177147 32927 24 0 n h (by decide)
  · exact certify 57947 236196 46411 22 1 n h (by decide)
  · exact certify 58271 118098 23335 23 1 n h (by decide)
  · exact certify 68351 236196 54743 22 1 n h (by decide)
  · exact certify 71807 236196 57511 22 1 n h (by decide)
  · exact certify 73319 177147 44042 24 0 n h (by decide)
  · exact certify 76271 177147 45815 24 0 n h (by decide)
  · exact certify 76991 236196 61663 22 1 n h (by decide)
  · exact certify 80879 236196 64777 22 1 n h (by decide)
  · exact certify 81455 177147 48929 24 0 n h (by decide)
  · exact certify 81563 177147 48994 24 0 n h (by decide)
  · exact certify 86063 236196 68929 22 1 n h (by decide)
  · exact certify 86639 177147 52043 24 0 n h (by decide)
  · exact certify 90095 118098 36079 23 1 n h (by decide)
  · exact certify 96251 236196 77089 22 1 n h (by decide)
  · exact certify 99455 118098 39827 23 1 n h (by decide)
  · exact certify 105467 118098 42235 23 1 n h (by decide)
  · exact certify 105503 177147 63374 24 0 n h (by decide)
  · exact certify 108959 118098 43633 23 1 n h (by decide)
  · exact certify 110111 236196 88189 22 1 n h (by decide)
  · exact certify 113819 236196 91159 22 1 n h (by decide)
  · exact certify 119327 118098 47785 23 1 n h (by decide)
  · exact certify 124007 177147 74489 24 0 n h (by decide)
  · exact certify 128615 236196 103009 22 1 n h (by decide)
  · exact certify 137327 177147 82490 24 0 n h (by decide)
  · exact certify 137831 118098 55195 23 1 n h (by decide)
  · exact certify 140783 118098 56377 23 1 n h (by decide)
  · exact certify 141935 236196 113677 22 1 n h (by decide)
  · exact certify 142151 177147 85388 24 0 n h (by decide)
  · exact certify 145967 118098 58453 23 1 n h (by decide)
  · exact certify 150107 177147 90167 24 0 n h (by decide)
  · exact certify 151151 118098 60529 23 1 n h (by decide)
  · exact certify 163967 177147 98492 24 0 n h (by decide)
  · exact certify 164255 177147 98665 24 0 n h (by decide)
  · exact certify 169151 177147 101606 24 0 n h (by decide)
  · exact certify 170015 118098 68083 23 1 n h (by decide)
  · exact certify 188519 118098 75493 23 1 n h (by decide)
  · exact certify 196079 177147 117781 24 0 n h (by decide)
  · exact certify 196511 236196 157387 22 1 n h (by decide)
  · exact certify 197447 236196 158137 22 1 n h (by decide)
  · exact certify 200795 177147 120614 24 0 n h (by decide)
  · exact certify 201263 177147 120895 24 0 n h (by decide)
  · exact certify 201839 118098 80827 23 1 n h (by decide)
  · exact certify 205403 236196 164509 22 1 n h (by decide)
  · exact certify 205979 177147 123728 24 0 n h (by decide)
  · exact certify 215807 236196 172841 22 1 n h (by decide)
  · exact certify 219263 236196 175609 22 1 n h (by decide)
  · exact certify 219839 177147 132053 24 0 n h (by decide)
  · exact certify 224447 236196 179761 22 1 n h (by decide)
  · exact certify 225311 177147 135340 24 0 n h (by decide)
  · exact certify 228335 236196 182875 22 1 n h (by decide)
  · exact certify 233519 236196 187027 22 1 n h (by decide)
  · exact certify 233663 118098 93571 23 1 n h (by decide)
  · exact certify 243707 236196 195187 22 1 n h (by decide)
  · exact certify 243815 177147 146455 24 0 n h (by decide)
  · exact certify 253211 118098 101399 23 1 n h (by decide)
  · exact certify 256667 177147 154175 24 0 n h (by decide)
  · exact certify 257135 177147 154456 24 0 n h (by decide)
  · exact certify 257567 236196 206287 22 1 n h (by decide)
  · exact certify 261275 236196 209257 22 1 n h (by decide)
  · exact certify 265307 118098 106243 23 1 n h (by decide)
  · exact certify 270491 118098 108319 23 1 n h (by decide)
  · exact certify 276071 236196 221107 22 1 n h (by decide)
  · exact certify 284351 118098 113869 23 1 n h (by decide)
  · exact certify 288671 177147 173399 24 0 n h (by decide)
  · exact certify 289391 236196 231775 22 1 n h (by decide)

/-- A uniform contraction for three families. The new orbit needs
at most one step to meet the original one. -/
theorem contract (n : ℕ) (hn : 10 ≤ n)
    (h : n%2 = 0 ∨ n%4 = 1 ∨ n%294912 ∈ ([17735,25583,25691,26267,30767,39551,40955,44447,44735,49055,49991,54815,57947,58271,68351,71807,73319,76271,76991,80879,81455,81563,86063,86639,90095,96251,99455,105467,105503,108959,110111,113819,119327,124007,128615,137327,137831,140783,141935,142151,145967,150107,151151,163967,164255,169151,170015,188519,196079,196511,197447,200795,201263,201839,205403,205979,215807,219263,219839,224447,225311,228335,233519,233663,243707,243815,253211,256667,257135,257567,261275,265307,270491,276071,284351,288671,289391]: List ℕ)) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ 1000*m ≤ 801*n ∧
      (i ≤ 24 ∨ 2^i ≤ 4*n) ∧ j ≤ 1 ∧ collatzStep^[i] n = collatzStep^[j] m := by
  rcases h with he | ho | hr
  · obtain ⟨m,i,hp,hl,h3,hb,hi,eq⟩ := even_drop n (by omega) he
    exact ⟨m,i,0,hp,hl,h3,by omega,.inr hi,by decide,eq⟩
  · obtain ⟨m,hp,h3,hb,eq⟩ := one_drop n (by omega) ho
    exact ⟨m,3,0,hp,by omega,h3,by omega,.inl (by decide),by decide,eq⟩
  · obtain ⟨m,i,j,hp,hb,h3,hi,hj,eq⟩ := residual n hr
    exact ⟨m,i,j,hp,by omega,h3,hb,.inl hi,hj,eq⟩

end CollatzShortMeet

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n he hn _ _ _
  obtain ⟨m,i,j,hp,hl,h3,_,_,_,hit⟩ :=
    CollatzShortMeet.contract n (by omega) (.inl he)
  exact Or.inr ⟨m,i,j,hp,hl,h3,hit⟩
