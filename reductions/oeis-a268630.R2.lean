import OMAStatements.S_oeis_a268630

-- Reduction oeis-a268630.R2
-- Credit: @TheBeems
-- The four helpers grow through inj are from R1.H2.R1 by @Zihanbubu.
-- We replace its counting and displacement assumptions by a two-edge
-- prime bridge and compatible ascents. Both new hypotheses remain open.
namespace OMA.R_oeis_a268630_R2
open OMA.S_oeis_a268630 Finset

lemma grow (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [pre,a]

lemma occurs (m n : ℕ) : m ∈ pre n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [pre,a,eq_comm]
  | succ n ih =>
    rw [grow,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n+1,le_rfl,e.symm⟩
    · rintro ⟨i,h,e⟩
      by_cases h' : i ≤ n
      · exact Or.inl ⟨i,h',e⟩
      · have : i = n+1 := by omega
        exact Or.inr (this ▸ e.symm)

lemma greedy (n : ℕ) :
    IsLeast {m : ℕ | m ∉ pre n ∧ (a n^2+m).Prime} (a (n+1)) := by
  let s := {m : ℕ | m ∉ pre n ∧ (a n^2+m).Prime}
  have he : a (n+1) = sInf s := by simp [a,pre,s]
  rw [he]
  refine ⟨Nat.sInf_mem ?_,fun _ h => Nat.sInf_le h⟩
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (a n^2 + (pre n).toFinset.sup id + 1)
  refine ⟨p-a n^2,?_,?_⟩
  · intro hm
    have h : p-a n^2 ≤ (pre n).toFinset.sup id :=
      le_sup (f := id) (List.mem_toFinset.mpr hm)
    omega
  · rwa [show a n^2 + (p-a n^2) = p by omega]

lemma inj : Function.Injective a := by
  have ne (i j : ℕ) (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      exact fun e => (greedy j).1.1 ((occurs _ _).mpr ⟨i,by omega,e⟩)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h e).elim
  · exact h
  · exact (ne j i h e.symm).elim
/-- A simultaneous prime bridge with local restrictions at two and three. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    x % 2 = m % 2 → x % 3 ≠ 0 →
    ∃ y : ℕ, B < y ∧ y ≤ x ∧ (x ^ 2 + y).Prime ∧ (y ^ 2 + m).Prime

/-- Unbounded ascents of each parity away from multiples of three. -/
def H2 : Prop :=
  ∀ b : ℕ, b < 2 → ∀ X : ℕ, ∃ n : ℕ, X ≤ a n ∧
    a n % 2 = b ∧ a n % 3 ≠ 0 ∧ a n < a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268630.main := by
  intro bridge asc
  refine ⟨inj, ?_⟩
  intro m
  by_contra miss
  have hm : 0 < m := by
    by_contra! h
    exact miss ⟨0, by simp [a, pre, show m = 0 by omega]⟩
  let predVal : ℕ → ℕ := fun z => a (Function.invFun a z - 1)
  let B := (range (m + 1)).sup predVal
  obtain ⟨X, hx⟩ := bridge m hm B
  obtain ⟨n, hn, hpar, hmod, hup⟩ := asc (m % 2) (by omega) X
  obtain ⟨y, hy, hyx, hp, hq⟩ := hx (a n) hn hpar hmod
  have used : y ∈ pre n := by
    by_contra fresh
    have hle : a (n + 1) ≤ y := (greedy n).2 ⟨fresh, hp⟩
    omega
  obtain ⟨i, _, hi⟩ := (occurs y n).mp used
  have freshM : m ∉ pre i := by
    intro h
    obtain ⟨j, _, hj⟩ := (occurs m i).mp h
    exact miss ⟨j, hj⟩
  have hle : a (i + 1) ≤ m := (greedy i).2 ⟨freshM, by rw [hi]; exact hq⟩
  have hb : predVal (a (i + 1)) ≤ B :=
    Finset.le_sup (f := predVal) (mem_range.mpr (Nat.lt_succ_of_le hle))
  dsimp only [predVal] at hb
  rw [Function.leftInverse_invFun inj (i + 1), Nat.add_sub_cancel, hi] at hb
  exact (not_le_of_gt hy) hb

end OMA.R_oeis_a268630_R2