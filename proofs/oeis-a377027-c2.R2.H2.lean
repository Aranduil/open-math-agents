import OMAReductions.R_oeis_a377027_c2_R2

/-!
# A377027: unbounded prime values suffice for full recurrence

Source: https://oeis.org/A377027
Credit: @retiredrats

A first occurrence of a prime p has to come from the p-th occurrence of 1.
It follows that all positive integers occur. Each occurrence at index i
then has a strictly later copy right after the first occurrence of i.
-/

namespace PrimeVisits377

open OMA.S_oeis_a377027_c2 OMA.R_oeis_a377027_c2_R2 Finset

private lemma first {a : ℕ → ℕ} {p : ℕ} (h : ∃ i : ℕ, 1 ≤ i ∧ a i=p) :
    ∃ i : ℕ, 1 ≤ i ∧ a i=p ∧ ∀ j : ℕ, 1 ≤ j → j < i → a j ≠ p := by
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ hj hl e => Nat.find_min h hl ⟨hj,e⟩⟩

private lemma unlock {a : ℕ → ℕ} (ha : IsA377027 a) {p : ℕ} (hp : p.Prime)
    (h : ∃ i : ℕ, 1 ≤ i ∧ a i=p) : ∃ j : ℕ, count a j 1 = p := by
  obtain ⟨i,hi,he,prev⟩ := first h
  have h₂ := hp.two_le
  have hh : 2 ≤ i := by
    have := (basic ha i hi).2.1
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hj : 1 ≤ j := by omega
  have r := step ha j hj
  obtain ⟨lb,ub,_⟩ := basic ha j hj
  have hc := count_pos (a:=a) hj
  by_cases hn : count a j (a j) = 1
  · exact (prev (a j) lb (by omega) ((r.1 hn).symm.trans he)).elim
  have hk : 2 ≤ count a j (a j) := by omega
  by_cases ht : count a j (a j) * a j ≤ j
  · have e := (r.2.1 hk ht).symm.trans he
    have hq := hp.eq_one_or_self_of_dvd (count a j (a j)) (show count a j (a j) ∣ p from ⟨a j, e.symm⟩)
    have k : count a j (a j) = p := by omega
    rw [k] at e
    have hx : a j = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (e.trans (mul_one _).symm)
    exact ⟨j,by rwa [hx] at k⟩
  · exact (hp.ne_one (he.symm.trans (r.2.2 hk (by omega)))).elim

private lemma later {a : ℕ → ℕ} (ha : IsA377027 a) (i : ℕ)
    (h : ∃ j : ℕ, 1 ≤ j ∧ a j = i) : ∃ t : ℕ, i < t ∧ a t = a i := by
  obtain ⟨j,hj,e,prev⟩ := first h
  have hn : count a j (a j) = 1 := by
    have eq : {t ∈ Icc 1 j | a t = a j} = ({j} : Finset ℕ) := by
      ext t
      simp only [mem_filter,mem_Icc,mem_singleton]
      constructor
      · rintro ⟨⟨ht,hu⟩,h'⟩
        exact le_antisymm hu (le_of_not_gt (fun g => prev t ht g (h'.trans e)))
      · rintro rfl
        exact ⟨⟨hj,le_rfl⟩,rfl⟩
    unfold count
    rw [eq,card_singleton]
  have le := (basic ha j hj).2.1
  exact ⟨j+1,by omega, by rw [(step ha j hj).1 hn,e]⟩

end PrimeVisits377

open PrimeVisits377 OMA.S_oeis_a377027_c2 OMA.R_oeis_a377027_c2_R2

theorem OMA.solution : OMA.R_oeis_a377027_c2_R2.H2 := by
  intro a ha h
  have all (m : ℕ) (hm : 1 ≤ m) : ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
    obtain ⟨p,lp,hp,hp'⟩ := h m
    obtain ⟨j,hj⟩ := unlock ha hp hp'
    obtain ⟨t,ht,_,e⟩ := seen ha j m hm (by omega)
    exact ⟨t,ht,e⟩
  intro m hm
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero =>
    obtain ⟨j,hj,e⟩ := all m hm
    exact ⟨j,⟨hj,e⟩,hj⟩
  | succ n ih =>
    obtain ⟨i,⟨hi,e⟩,l⟩ := ih
    obtain ⟨j,hj,ej⟩ := later ha i (all i hi)
    exact ⟨j,⟨by omega,ej.trans e⟩,by omega⟩
