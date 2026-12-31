import OMAReductions.R_arxiv_2512_22413_R1

/-! Transfer from gaps after primes to intervals with a prescribed composite left endpoint. -/

namespace OMA.R_arxiv_2512_22413_R1_H2_R1

/-- A finite table of primes in aligned blocks of length thirty. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ 120 → ∃ p : ℕ, p.Prime ∧ 30*b < p ∧ p ≤ 30*(b+1)

/-- A square-root gap bound, required only at primes past the last complete block. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3570 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p - 1)^2 ≤ p

theorem main : H1 → H2 → OMA.R_arxiv_2512_22413_R1.H2 := by
  intro table gap n _ hn i hi _
  let x := n * (n - i)
  have finish (q : ℕ) (hq : q.Prime) (lo : x < q) (up : q ≤ x+n) :
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (x + j).Prime :=
    ⟨q-x, by omega, by omega, by rwa [Nat.add_sub_of_le lo.le]⟩
  by_cases small : x < 3600
  · obtain ⟨q,hq,lo,up⟩ := table (x/30+1) (by omega) (by omega)
    exact finish q hq (by omega) (by omega)
  obtain ⟨r,hr,lr,ur⟩ := table 119 (by decide) (by decide)
  let S := (Finset.range (x+1)).filter Nat.Prime
  have mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
  let p := S.max' ⟨r,mem⟩
  have hp : p ∈ S := Finset.max'_mem _ _
  have rp : r ≤ p := Finset.le_max' _ _ mem
  obtain ⟨px,prime⟩ := Finset.mem_filter.mp hp
  have le : p ≤ x := Nat.le_of_lt_succ (Finset.mem_range.mp px)
  obtain ⟨q,hq,pq,bound⟩ := gap p prime (by omega)
  have lo : x < q := by
    by_contra! bad
    have qm : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    exact pq.not_ge (Finset.le_max' _ _ qm)
  have xs : x < n^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left (by omega : n-i < n) (by omega)
  have short : q-p-1 < n := by
    by_contra! long
    exact xs.not_ge ((Nat.pow_le_pow_left long 2).trans (bound.trans le))
  exact finish q hq lo (by omega)

end OMA.R_arxiv_2512_22413_R1_H2_R1
