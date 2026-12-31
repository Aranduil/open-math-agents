import OMAReductions.R_oeis_a291123_R1

/-
# A291123(i) via a short sieve for the binary cofactor

Credit: @retiredrats
Source: https://oeis.org/A291123
Representations at two distinct primes suffice. A cofactor b congruent
to one mod four can be tested up to sqrt(b): a larger forbidden prime
would leave a smaller factor congruent to three mod four. Multiplying
by an arbitrary square retains the two-square representation.
-/

namespace OMA.R_oeis_a291123_R1_H1_R1
open OMA.S_oeis_a291123

def H1 : Prop :=
  ∀ n : ℕ, n ∈ ([0,1,2,3,6,9,18,23,44,72] : List ℕ) →
     0 < a n ∧ (a n = 1 ↔ n ∈ ({0,3,6,23,44} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, n < 2097152 → n ∉ ([0,1,2,3,6,9,18,23,44,72] : List ℕ) →
    ∃ x u : ℕ, x ≠ u ∧ (2*x+1).Prime ∧ (2*u+1).Prime ∧
      (∃ j w : ℕ, n=x^2+j*(j+1)+w^2) ∧ ∃ k v : ℕ, n=u^2+k*(k+1)+v^2

def H3 : Prop :=
  ∀ n : ℕ, 2097152 ≤ n → ∀ p : ℕ, p.Prime →
    ∃ q a b : ℕ, q.Prime ∧ q ≠ p ∧ 4*n+1=(q-1)^2+a^2*b ∧ b%4=1 ∧
      ∀ d : ℕ, d.Prime → d%4=3 → d^2 ≤ b → ¬ d ∣ b

theorem three_factor (n : ℕ) (h : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,q,eq⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases k : p%4 = 3
    · exact ⟨p,hp,k,q,eq⟩
    have tq : q % 4 = 3 := by
      rw [eq,Nat.mul_mod] at h
      have hp4 := Nat.mod_lt p (by decide : 0 < 4)
      have hq4 := Nat.mod_lt q (by decide : 0 < 4)
      interval_cases (p%4) <;> interval_cases (q%4) <;> first | rfl | contradiction
    have lt : q < n := by
      rw [eq]
      simpa using (Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < q by omega))
    obtain ⟨r,f,k,dv⟩ := ih q lt tq
    exact ⟨r,f,k,eq.symm ▸ dvd_mul_of_dvd_right dv p⟩

theorem small_test (b : ℕ) (hb : b%4=1)
    (test : ∀ p : ℕ, p.Prime → p%4=3 → p^2 ≤ b → ¬ p ∣ b) :
    ∃ y z : ℕ, b = y^2+z^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hm
  exfalso
  have dv := Nat.dvd_of_mem_primeFactors hp
  by_cases le : p^2 ≤ b
  · exact test p (Nat.prime_of_mem_primeFactors hp) hm le dv
  obtain ⟨q,eq⟩ := dv
  have md : q%4 = 3 := by
    rw [eq,Nat.mul_mod,hm] at hb
    omega
  obtain ⟨r,pr,mr,dr⟩ := three_factor q md
  have lt : q < p := by
    by_contra! ge
    apply le
    rw [eq,pow_two]
    exact Nat.mul_le_mul_left _ ge
  have rq := Nat.le_of_dvd (show 0 < q by omega) dr
  exact test r pr mr (by rw [eq,pow_two];exact Nat.mul_le_mul (by omega) rq)
    (eq.symm ▸ dvd_mul_of_dvd_right dr p)

theorem many {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d : p ≠ q)
    (a₁ : ∃ y z : ℕ, 4*n+1=(p-1)^2+y^2+z^2)
    (a₂ : ∃ y z : ℕ, 4*n+1=(q-1)^2+y^2+z^2) : 1 < a n := by
  have sort (l : ℕ) (h : ∃ y z : ℕ, 4*n+1=(l-1)^2+y^2+z^2) :
      ∃ y z : ℕ, l < 4*n+3 ∧ y < 4*n+3 ∧ z < 4*n+3 ∧ y ≤ z ∧ (l-1)^2+y^2+z^2=4*n+1 := by
    obtain ⟨y,z,e⟩ := h
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (l-1)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have := Nat.le_self_pow (by decide : 2 ≠ 0) z
    rcases le_total y z with h|h
    · exact ⟨y,z,by omega⟩
    · exact ⟨z,y,by omega⟩
  obtain ⟨y,z,i,j,k,l,e⟩ := sort p a₁
  obtain ⟨u,v,r,s,t,m,f⟩ := sort q a₂
  unfold a
  apply Finset.one_lt_card.mpr
  refine ⟨(p,y,z),?_,(q,u,v),?_,fun he => d (congrArg Prod.fst he)⟩
  · simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨i,j,k⟩,hp,l,e⟩
  · simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨r,s,t⟩,hq,m,f⟩

theorem odd_pair {n x : ℕ} (s : ∃ j w : ℕ, n=x^2+j*(j+1)+w^2) :
    ∃ y z : ℕ, 4*n+1=(2*x+1-1)^2+y^2+z^2 := by
  obtain ⟨j,w,h⟩ := s
  exact ⟨2*j+1,2*w,by rw [h,Nat.add_sub_cancel];ring⟩

theorem from_sieve (h : H3) (n : ℕ) (hn : 2097152 ≤ n) :
    1 < a n := by
  have other (p : ℕ) (hp : p.Prime) :
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ∃ y z : ℕ, 4*n+1=(q-1)^2+y^2+z^2 := by
    obtain ⟨q,u,b,hq,d,e,hb,test⟩ := h n hn p hp
    obtain ⟨c,t,eq⟩ := small_test b hb test
    exact ⟨q,hq,d,u*c,u*t,by rw [e,eq];ring⟩
  obtain ⟨p,hp,_,f⟩ := other 2 Nat.prime_two
  obtain ⟨q,hq,d,g⟩ := other p hp
  exact many hq hp d g f

theorem main : H1 → H2 → H3 → OMA.R_oeis_a291123_R1.H1 := by
  intro h1 h2 h3
  have point (n : ℕ) : 0 < a n ∧ (a n = 1 ↔ n ∈ ({0,3,6,23,44} : Finset ℕ)) := by
    by_cases h : n ∈ ([0,1,2,3,6,9,18,23,44,72] : List ℕ)
    · exact h1 n h
    have hgt : 1 < a n := by
      by_cases l : n < 2097152
      · obtain ⟨x,u,d,p,q,f,g⟩ := h2 n l h
        exact many p q (by omega) (odd_pair f) (odd_pair g)
      · exact from_sieve h3 n (by omega)
    simp at h ⊢
    omega
  exact ⟨fun n => (point n).1,fun n => (point n).2⟩

end OMA.R_oeis_a291123_R1_H1_R1
