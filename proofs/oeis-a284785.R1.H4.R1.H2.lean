import OMAReductions.R_oeis_a284785_R1_H4_R1

-- Step oeis-a284785.R1.H4.R1.H2: hypothesis H2 of reduction oeis-a284785.R1.H4.R1
-- Credit: @Genbox
-- Source: https://oeis.org/A284785
-- H2 := ∀ f : ℕ → ℕ, 300 < f 0 → IsLexLeast f → ∀ m : ℕ, Squarefree m → Odd m → 1 < m →     (∀ x : ℕ, 0 < x → x.primeFactors ≠ m.primeFactors → x ∈ Set.range f) →     ∀ B : ℕ, ∃ k : ℕ, B < k ∧ m^k ∈ Set.range f

open OMA.S_oeis_a284785

theorem OMA.solution : OMA.R_oeis_a284785_R1_H4_R1.H2 := by
  intro a ha hlex
  let P := Nat.nth Nat.Prime
  have hp (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i
  have hinj : Function.Injective P := Nat.nth_injective Nat.infinite_setOfPred_prime
  let S := fun i : ℕ => (Finset.Icc (i-1) i).image P
  let g := fun i : ℕ => ∏ p ∈ S i, p
  have h0 : g 0 = 2 := by simp [g, S, P]
  have prime (i p : ℕ) (h : p ∈ S i) : p.Prime := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact hp j
  have pos (i : ℕ) : 0 < g i := Finset.prod_pos fun p h => (prime i p h).pos
  have factors (i : ℕ) : (g i).primeFactors = S i := Nat.primeFactors_prod (prime i)
  have locate (p i : ℕ) (h : p.Prime) (hd : p ∣ g i) :
      ∃ j ∈ Finset.Icc (i-1) i, P j = p := by
    have hm : p ∈ S i := by
      rw [← factors i]
      exact Nat.mem_primeFactors.mpr ⟨h, hd, (pos i).ne'⟩
    exact Finset.mem_image.mp hm
  have run (j i : ℕ) : P j ∣ g i ↔ j ≤ i ∧ i ≤ j+1 := by
    constructor
    · intro hd
      obtain ⟨l, hl, he⟩ := locate (P j) i (hp j) hd
      have eq := hinj he
      rw [Finset.mem_Icc] at hl
      omega
    · intro h
      have hm : P j ∈ S i :=
        Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, h.1⟩, rfl⟩
      rw [← factors i] at hm
      exact Nat.dvd_of_mem_primeFactors hm
  have index (i j : ℕ) (h : g i = g j) : i ≤ j := by
    have hd := (run i i).mpr ⟨le_rfl, by omega⟩
    rw [h] at hd
    exact ((run i j).mp hd).1
  have inj : Function.Injective g := fun i j he =>
    le_antisymm (index i j he) (index j i he.symm)
  have valid : Valid g := by
    refine ⟨pos, inj, ?_⟩
    intro p h i hd hs
    obtain ⟨j, _, rfl⟩ := locate p i h hd
    have hj : i = j := by
      have hi := (run j i).mp hd
      by_contra he
      exact (hs.resolve_left (by omega)) ((run j (i-1)).mpr (by omega))
    subst i
    exact ⟨(run j (j+1)).mpr (by omega), fun h => by
      have := (run j (j+2)).mp h
      omega⟩
  exfalso
  rcases hlex.2 g valid with he | ⟨i, hi, hl⟩
  · have := congrFun he 0
    omega
  · by_cases h : i = 0
    · subst i
      omega
    · have := hi 0 (by omega)
      omega

