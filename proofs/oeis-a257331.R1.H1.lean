import OMAReductions.R_oeis_a257331_R1

-- Step oeis-a257331.R1.H1: hypothesis H1 of reduction oeis-a257331.R1
-- Credit: @PythonProgrammer77
-- H1 := ∃ a : ℕ → ℕ, a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧     ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | OMA.S_oeis_a257331.Eligible a n v} (a n)

open OMA.S_oeis_a257331 Finset

namespace Spiral257331

theorem prime_choice {a : ℕ → ℕ} {n p : ℕ} (hp : p.Prime)
    (lo : ∀ i < n, 1 < a i) (hi : ∀ i < n, a i < p) : Eligible a n p := by
  refine ⟨hp.one_lt,fun i h => (hi i h).ne,fun i h _ => ?_⟩
  exact hp.coprime_iff_not_dvd.mpr fun d =>
    (hi i h).not_ge (Nat.le_of_dvd (Nat.zero_lt_of_lt (lo i h)) d)

theorem available {a : ℕ → ℕ} {n : ℕ} (lo : ∀ i < n, 1 < a i) :
    {v | Eligible a n v}.Nonempty := by
  obtain ⟨p,b,hp⟩ := Nat.exists_infinite_primes ((range n).sup a + 1)
  exact ⟨p,prime_choice hp lo fun i hi =>
    Nat.lt_of_succ_le ((Nat.succ_le_succ (le_sup (f:=a) (mem_range.mpr hi))).trans b)⟩

def seed (n : ℕ) := if n = 0 then 2 else if n = 1 then 3 else if n = 2 then 5 else 7

noncomputable def spiral (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n fun k prev =>
    if k < 4 then seed k else
      sInf {v | Eligible (fun j => if h : j < k then prev j h else 0) k v}

theorem initial {n : ℕ} (h : n < 4) : spiral n = seed n := by
  rw [spiral,Nat.strongRecOn_eq]
  exact if_pos h

theorem rule {n : ℕ} (h : 4 ≤ n) : spiral n = sInf {v | Eligible spiral n v} := by
  conv => lhs; rw [spiral,Nat.strongRecOn_eq]
  change (if n < 4 then seed n else sInf {v |
    Eligible (fun j => if j < n then spiral j else 0) n v}) = _
  rw [if_neg (not_lt.mpr h)]
  congr 1
  ext v
  simp +contextual [Eligible]

theorem valid (n : ℕ) : 1 < spiral n ∧
    (4 ≤ n → IsLeast {v | Eligible spiral n v} (spiral n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · rw [initial h]
      exact ⟨by unfold seed; split_ifs <;> decide, fun g => (h.not_ge g).elim⟩
    · have ex : {v | Eligible spiral n v}.Nonempty :=
        available fun j hj => (ih j hj).1
      rw [rule (by omega : 4 ≤ n)]
      exact ⟨(Nat.sInf_mem ex).1,fun _ => ⟨Nat.sInf_mem ex,fun _ hv => Nat.sInf_le hv⟩⟩

theorem distinct : Function.Injective spiral := by
  have ne (i j : ℕ) (h : i < j) : spiral i ≠ spiral j := by
    by_cases hj : j < 4
    · rw [initial (h.trans hj),initial hj]
      interval_cases j <;> interval_cases i <;> decide
    exact ((valid j).2 (by omega)).1.2.1 i h
  intro i j e
  rcases lt_trichotomy i j with l | r | g
  · exact (ne i j l e).elim
  · exact r
  · exact (ne j i g e.symm).elim

/-- A prime cannot be skipped at the first crossing of its size.
In particular every prime appears, at index at most p-2. -/
theorem prime_coverage {p : ℕ} (hp : p.Prime) :
    ∃ n ≤ p-2, spiral n = p ∧ ∀ j < n, spiral j < p := by
  classical
  have hp2 := hp.two_le
  have ex : ∃ n, p ≤ spiral n := by
    by_contra! lt
    have sub : (range p).image spiral ⊆ Ico 2 p := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_Ico.mpr ⟨(valid i).1,lt i⟩
    have c := card_le_card sub
    rw [card_image_of_injective _ distinct,card_range,Nat.card_Ico] at c
    omega
  let n := Nat.find ex
  have up : p ≤ spiral n := Nat.find_spec ex
  have below : ∀ i < n, spiral i < p := fun i h => lt_of_not_ge (Nat.find_min ex h)
  have sub : (range n).image spiral ⊆ Ico 2 p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨(valid i).1,below i (mem_range.mp hi)⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ distinct,card_range,Nat.card_Ico] at c
  refine ⟨n,c,le_antisymm ?_ up,below⟩
  by_cases hn : 4 ≤ n
  · exact ((valid n).2 hn).2 (prime_choice hp (fun i _ => (valid i).1) below)
  have small : n < 4 := by omega
  rw [initial small] at up ⊢
  have d : ∀ i < n, seed i < p := fun i h => by rw [← initial (h.trans small)];exact below i h
  interval_cases n
  · exact hp2
  · have u := d 0 (by decide)
    norm_num [seed] at u ⊢
    omega
  · have u := d 1 (by decide)
    have ne : p ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
    norm_num [seed] at u ⊢
    omega
  · have u := d 2 (by decide)
    have ne : p ≠ 6 := fun e => absurd (e ▸ hp : Nat.Prime 6) (by decide)
    norm_num [seed] at u ⊢
    omega

end Spiral257331

open Spiral257331 in
theorem OMA.solution : OMA.R_oeis_a257331_R1.H1 := by
  refine ⟨spiral,?_,?_,?_,?_,fun n => (valid n).2⟩
  all_goals rw [initial (by decide)]; rfl
