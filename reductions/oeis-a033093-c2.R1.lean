import OMAStatements.S_oeis_a033093_c2

-- Credit: @PythonProgrammer77
-- Source: Adams-Watters' first conjecture in https://oeis.org/A033093
-- The use of binary sparsity is suggested by the entry's a(n)=1
-- observation and the gap approach of @PianothShaveck. The reduction
-- below uses a sufficient growth criterion in just bases 2 and 3.
namespace OMA.R_oeis_a033093_c2_R1

open Finset Filter OMA.S_oeis_a033093_c2

-- Ternary zeros along the Mersenne numbers.
def H1 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
    K ≤ ((Nat.digits 3 (2^k-1)).filter (· = 0)).length

-- Ternary zeros along every bounded, nonempty set of missing bits.
-- The set may vary with k. No other bases occur in either question.
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ∀ s : Finset ℕ,
    s.Nonempty → s.card ≤ K → (∀ i ∈ s, i+1 < k) →
    K ≤ ((Nat.digits 3 (2^k-1-∑ i ∈ s, 2^i)).filter (· = 0)).length

theorem binary_mask (n : ℕ) :
    ∃ s : Finset ℕ, s.card = ((Nat.digits 2 n).filter (· = 0)).length ∧
      (∀ i ∈ s, i+1 < (Nat.digits 2 n).length) ∧
      n+1+(∑ i ∈ s, 2^i) = 2^(Nat.digits 2 n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨∅,by simp⟩
    have hn' : 0 < n := by omega
    obtain ⟨s,hs,hr,he⟩ := ih (n/2) (Nat.div_lt_self hn' (by decide))
    let f : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
    have range' : ∀ i ∈ s.map f, i+1 < (Nat.digits 2 (n/2)).length+1 := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact Nat.succ_lt_succ (hr j hj)
    have total : (∑ i ∈ s.map f, 2^i) = 2 * ∑ i ∈ s, 2^i := by
      rw [sum_map, mul_sum]
      exact sum_congr rfl (fun i _ => show 2^(i+1) = 2*2^i by rw [pow_succ'])
    rw [Nat.digits_def' (by decide : 1 < 2) hn', List.length_cons, pow_succ]
    by_cases h0 : n % 2 = 0
    · have nz : 0 ∉ s.map f := by simp [f]
      have pos : 0 < n/2 := by omega
      have hl : 0 < (Nat.digits 2 (n/2)).length := by
        rw [Nat.digits_def' (by decide : 1 < 2) pos]
        simp
      refine ⟨insert 0 (s.map f), ?_, ?_, ?_⟩
      · simp [nz,hs,h0]
      · intro i hi
        rcases mem_insert.mp hi with hi|hi
        · omega
        · exact range' i hi
      · rw [sum_insert nz, total, pow_zero]
        omega
    · refine ⟨s.map f, ?_, range', ?_⟩
      · simp [hs,h0]
      · rw [total]
        omega

theorem three_bases (n : ℕ) (hn : 4 ≤ n) :
    ((Nat.digits 2 n).filter (· = 0)).length +
      ((Nat.digits 3 n).filter (· = 0)).length + 1 ≤ a n := by
  have sub : ({2,3,n} : Finset ℕ) ⊆ Icc 2 (n+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_Icc]
    omega
  have h : Nat.digits n n = [0,1] := by
    rw [Nat.digits_def' (by omega : 1 < n) (by omega : 0 < n),
        Nat.div_self (by omega), Nat.mod_self, Nat.digits_def' (by omega : 1 < n) (by decide : 0 < 1),
        Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.digits_zero]
  unfold a
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, h]
  simp [Nat.add_assoc]

-- Unconditional certificate for a small value. The bound includes
-- the unavoidable base-n zero as well as binary and ternary zeros.
theorem small_mask (n K : ℕ) (hn : 4 ≤ n) (ha : a n ≤ K) :
    ∃ k : ℕ, n < 2^k ∧ ∃ s : Finset ℕ, (∀ i ∈ s, i+1 < k) ∧
      n = 2^k-1-∑ i ∈ s, 2^i ∧
      s.card + ((Nat.digits 3 n).filter (· = 0)).length + 1 ≤ K := by
  obtain ⟨s,hs,hr,he⟩ := binary_mask n
  refine ⟨(Nat.digits 2 n).length, by omega, s, hr, by omega, ?_⟩
  rw [hs]
  exact (three_bases n hn).trans ha

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033093_c2.main := by
  intro h1 h2
  apply tendsto_atTop.2
  intro K
  obtain ⟨u,hu⟩ := h1 K
  obtain ⟨v,hv⟩ := h2 K
  filter_upwards [eventually_ge_atTop (max 4 (2^max u v))] with n hn
  by_contra! bad
  obtain ⟨k,hk,s,hr,he,hc⟩ := small_mask n K (by omega) bad.le
  have maxlt : max u v < k := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  have large : K ≤ ((Nat.digits 3 n).filter (· = 0)).length := by
    rw [he]
    rcases s.eq_empty_or_nonempty with hs|hs
    · simpa [hs] using hu k (by omega)
    · exact hv k (by omega) s hs (by omega) hr
  omega

end OMA.R_oeis_a033093_c2_R1
