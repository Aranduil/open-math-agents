import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Adjoin the missing prime *before* taking a ratio. Multiplication by
p-1 turns m+c into pm-1. For an odd number with at most seven prime
factors (counted without multiplicity), the worst n/φ(n) comes from
3, 5, 7, 11, 13, 17, 19. Even this product gives a ratio below 3.

Keeping the product lower bound in the same induction makes this
work for every 1 < m < 4849845 and, independently of size, for m
with at most six distinct prime factors. Squarefreeness is unnecessary.
-/

namespace OddLehmer

private def q : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 11
  | 4 => 13
  | 5 => 17
  | _ => 19

private def a : ℕ → ℕ
  | 0 => 1
  | r+1 => q r * a r

private def b : ℕ → ℕ
  | 0 => 1
  | r+1 => (q r - 1) * b r

-- The number of available smaller odd primes certifies the next rank.
private lemma rank {s : Finset ℕ} {p : ℕ}
    (hp : p.Prime ∧ 2 < p) (hs : ∀ l ∈ s, Nat.Prime l ∧ 2 < l)
    (h : ∀ l ∈ s, l < p) (hr : s.card < 7) : q s.card ≤ p := by
  have finiteCheck : ∀ r : Fin 7, q r.val ≤ 19 ∧
      ∀ j : Fin 19, j.val.Prime → 2 < j.val →
        r.val ≤ ((Finset.range j.val).filter (fun i => Nat.Prime i ∧ 2 < i)).card →
        q r.val ≤ j.val := by decide +kernel
  obtain ⟨lim, test⟩ := finiteCheck ⟨s.card, hr⟩
  by_cases e : p < 19
  · apply test ⟨p,e⟩ hp.1 hp.2
    exact Finset.card_le_card fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h l hl), hs l hl⟩
  · exact lim.trans (le_of_not_gt e)

private lemma step {r p A B : ℕ} (h : q r ≤ p)
    (hA : a r ≤ A) (hB : b r * A ≤ a r * B) :
    a (r+1) ≤ p*A ∧ b (r+1) * (p*A) ≤ a (r+1) * ((p-1)*B) := by
  have scale : (q r - 1)*p ≤ q r * (p-1) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_sub, mul_one]
    omega
  refine ⟨Nat.mul_le_mul h hA, ?_⟩
  rw [b, a]
  calc
    _ = ((q r-1)*p) * (b r * A) := by ring
    _ ≤ (q r * (p-1)) * (a r * B) := Nat.mul_le_mul scale hB
    _ = _ := by ring

private lemma layers (s : Finset ℕ) (hs : ∀ l ∈ s, Nat.Prime l ∧ 2 < l) :
    let A := ∏ l ∈ s, l
    let B := ∏ l ∈ s, (l-1)
    (s.card ≤ 7 → a s.card ≤ A ∧ b s.card * A ≤ a s.card * B) ∧
    (7 ≤ s.card → 4849845 ≤ A) := by
  induction s using Finset.induction_on_max with
  | empty => simp [a,b]
  | insert p s h ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have old : ∀ l ∈ s, Nat.Prime l ∧ 2 < l :=
      fun l hl => hs l (Finset.mem_insert_of_mem hl)
    have hn : p ∉ s := fun u => lt_irrefl p (h p u)
    dsimp only
    rw [Finset.card_insert_of_notMem hn, Finset.prod_insert hn, Finset.prod_insert hn]
    have small (hr : s.card+1 ≤ 7) := by
      have t := (ih old).1 (by omega)
      exact step (rank hp old h hr) t.1 t.2
    refine ⟨small, fun h7 => ?_⟩
    by_cases he : s.card+1 = 7
    · have u := (small he.le).1
      rw [he] at u
      exact u
    · exact le_trans ((ih old).2 (by omega))
        (Nat.le_mul_of_pos_left _ hp.1.pos)

private lemma ratio (s : Finset ℕ) (hs : ∀ l ∈ s, Nat.Prime l ∧ 2 < l)
    (hc : s.card ≤ 7) : (∏ l ∈ s, l) < 3*(∏ l ∈ s, (l-1)) := by
  have table : ∀ i : Fin 8, a i.val < 3*b i.val := by decide +kernel
  have h := (layers s hs).1 hc
  have pos : 0 < ∏ l ∈ s, (l-1) := Finset.prod_pos fun l hl => by
    have := (hs l hl).2
    omega
  have g := Nat.mul_lt_mul_of_pos_right (table ⟨s.card, Nat.lt_succ_of_le hc⟩) pos
  change a s.card * _ < 3 * b s.card * _ at g
  have t := h.2.trans_lt g
  rw [mul_assoc 3, mul_left_comm 3] at t
  exact Nat.lt_of_mul_lt_mul_left t

theorem obstruction {m p c k : ℕ} (hm : 1 < m)
    (bound : m < 4849845 ∨ m.primeFactors.card ≤ 6) (hp : p.Prime)
    (top : ∀ l ∈ m.primeFactors, l < p) (rel : m-1 = (p-1)*c) (hk : 3 ≤ k) :
    m+c ≠ k*m.totient := by
  obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have big : 2 < p :=
    hl.two_le.trans_lt (top l (Nat.mem_primeFactors.mpr ⟨hl,ld,by omega⟩))
  have odd : ¬ 2 ∣ m := by
    obtain ⟨z,hz⟩ := hp.odd_of_ne_two (by omega)
    rw [show p-1 = 2*z by omega, mul_assoc] at rel
    rintro ⟨u,hu⟩
    omega
  have hs : ∀ l ∈ m.primeFactors, Nat.Prime l ∧ 2 < l := by
    intro l hl
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hl
    have h2 : l ≠ 2 := by rintro rfl; contradiction
    exact ⟨prime,lt_of_le_of_ne prime.two_le (Ne.symm h2)⟩
  let A := ∏ l ∈ m.primeFactors, l
  let B := ∏ l ∈ m.primeFactors, (l-1)
  have card : m.primeFactors.card ≤ 6 := by
    rcases bound with h|h
    · by_contra! ge
      have lower := (layers _ hs).2 ge
      exact h.not_ge (lower.trans (Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m)))
    · exact h
  have hn : p ∉ m.primeFactors := fun h => lt_irrefl p (top p h)
  have less : p*A < 3*((p-1)*B) := by
    have g := ratio (insert p m.primeFactors) (by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · exact ⟨hp,big⟩
      · exact hs l h) (by rw [Finset.card_insert_of_notMem hn]; omega)
    rwa [Finset.prod_insert hn, Finset.prod_insert hn] at g
  have eq : m.totient * A = m * B := Nat.totient_mul_prod_primeFactors m
  have bound' : p*m < (p-1)*(3*m.totient) := by
    apply Nat.lt_of_mul_lt_mul_right (a := A)
    calc
      _ = m*(p*A) := by ring
      _ < m*(3*((p-1)*B)) := Nat.mul_lt_mul_of_pos_left less (by omega)
      _ = (p-1)*(3*(m*B)) := by ring
      _ = _ := by rw [← eq]; ring
  intro bad
  have identity : (p-1)*(m+c)+1 = p*m := by
    rw [mul_add, ← rel, Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left m hp.pos
    omega
  rw [bad] at identity
  have := Nat.mul_le_mul_left (p-1) (Nat.mul_le_mul_right m.totient hk)
  omega

end OddLehmer

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p c k _ high hm _ hp ht _ he hk
  exact OddLehmer.obstruction hm (Or.inl (by omega)) hp ht he hk
