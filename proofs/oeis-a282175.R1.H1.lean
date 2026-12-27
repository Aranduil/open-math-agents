import OMAReductions.R_oeis_a282175_R1
open Finset

open OMA.S_oeis_a282175

private theorem single (p : ℕ) (hp : p.Prime := by decide) :
    Squarefree p ∧ p.primeFactors.card = 1 :=
  ⟨hp.prime.squarefree, by rw [hp.primeFactors,card_singleton]⟩

private theorem step (p x k : ℕ) 
    (h : Squarefree x ∧ x.primeFactors.card = k) (hp : p.Prime := by decide) (co : p.Coprime x := by decide +kernel) :
    Squarefree (p*x) ∧ (p*x).primeFactors.card = k+1 := by
  refine ⟨Nat.squarefree_mul_iff.2 ⟨co,hp.prime.squarefree,h.1⟩,?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero h.1.ne_zero,
    card_union_of_disjoint ((Nat.disjoint_primeFactors hp.ne_zero h.1.ne_zero).2 co),
    h.2,(single p hp).2,add_comm]

private theorem pair (n x : ℕ)
    (a : Squarefree x ∧ x.primeFactors.card = n)
    (b : Squarefree (x + 2^n) ∧ (x + 2^n).primeFactors.card = n) :
    ∃ M, Good n M := ⟨x,a.1,a.2,b⟩

theorem OMA.solution : OMA.R_oeis_a282175_R1.H1 := by
  intro n hn le
  interval_cases n
  · exact pair 1 3
      (single 3)
      (single 5)
  · exact pair 2 6
      (step 2 3 1
      (single 3))
      (step 2 5 1
      (single 5))
  · exact pair 3 70
      (step 2 35 2
      (step 5 7 1
      (single 7)))
      (step 2 39 2
      (step 3 13 1
      (single 13)))
  · exact pair 4 2030
      (step 2 1015 3
      (step 5 203 2
      (step 7 29 1
      (single 29))))
      (step 2 1023 3
      (step 3 341 2
      (step 11 31 1
      (single 31))))
  · exact pair 5 42978
      (step 2 21489 4
      (step 3 7163 3
      (step 13 551 2
      (step 19 29 1
      (single 29)))))
      (step 2 21505 4
      (step 5 4301 3
      (step 11 391 2
      (step 17 23 1
      (single 23)))))
  · exact pair 6 1788710
      (step 2 894355 5
      (step 5 178871 4
      (step 7 25553 3
      (step 11 2323 2
      (step 23 101 1
      (single 101))))))
      (step 2 894387 5
      (step 3 298129 4
      (step 13 22933 3
      (step 17 1349 2
      (step 19 71 1
      (single 71))))))
  · exact pair 7 63905142
      (step 2 31952571 6
      (step 3 10650857 5
      (step 7 1521551 4
      (step 17 89503 3
      (step 37 2419 2
      (step 41 59 1
      (single 59)))))))
      (step 2 31952635 6
      (step 5 6390527 5
      (step 11 580957 4
      (step 13 44689 3
      (step 23 1943 2
      (step 29 67 1
      (single 67)))))))
