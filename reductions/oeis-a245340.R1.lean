import OMAStatements.S_oeis_a245340

-- Reduction oeis-a245340.R1 of A245340: Smallest m such that A125717(m) = n, or -1 if n never appears.
-- Credit: @HoganV
/-!
# A two-step descent for Quet's greedy sequence

Write `b = A125717`. Call an offset `r` recurrent if `b n = 3*n + r` for
arbitrarily large `n`. The two open questions concern the distribution of
these returns and collisions with two specific earlier values.

At a return with offset `d+4`, the middle candidate `2*n+d+4` has already
been used, since it was skipped at time `n`. It is still the middle candidate
two steps later. If the two outside candidates are fresh, a sufficiently late
return therefore forces the quotients 1 and 3, with new offset `d`. The two
least candidates `d+1` and `d` must already have appeared. This gives a
downward closure principle without any assumption about which small values
have occurred or any global growth bound on the quotients.

Sources: https://oeis.org/A245340 and https://oeis.org/A125717.
-/

namespace OMA.R_oeis_a245340_R1

open OMA.S_oeis_a245340
open Filter

/-- In each of the two even classes modulo four there are arbitrarily
large recurrent offsets. The offset is fixed before the time threshold. -/
def H1 : Prop :=
  ∀ b : ℕ, b < 2 → ∀ L : ℕ, ∃ j ≥ L, ∀ N : ℕ, ∃ n ≥ N,
    A125717 n = 3*n + 2*(2*j+b)

/-- For a recurrent even offset at least four, the two outside positions
are simultaneously vacant at arbitrarily late returns. -/
def H2 : Prop :=
  ∀ k : ℕ, (∀ N : ℕ, ∃ n ≥ N, A125717 n = 3*n + 2*(k+2)) →
    ∀ N : ℕ, ∃ n ≥ N, A125717 n = 3*n + 2*(k+2) ∧
      n + 2*k + 2 ∉ pre n ∧ 3*n + 2*k + 6 ∉ pre n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/oeis-a365861.R1.H1.R1.lean#L29-L32 (via LTS Wiki)
lemma next_eq (n : ℕ) : A125717 (n+1) =
    sInf {v : ℕ | v ∉ pre n ∧ v ≡ A125717 n [MOD n+1]} := by
  simp [A125717, pre]

lemma extend (n : ℕ) : pre (n+1) = pre n ++ [A125717 (n+1)] := by
  rw [next_eq, pre]
  rfl

lemma mem_pre_iff (v n : ℕ) : v ∈ pre n ↔ ∃ i ≤ n, A125717 i = v := by
  induction n with
  | zero => simp [pre, A125717, eq_comm]
  | succ n ih =>
    rw [extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, he⟩ | h)
      · exact ⟨i, by omega, he⟩
      · exact ⟨n+1, le_rfl, h.symm⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact .inr he.symm
      · exact .inl ⟨i, by omega, he⟩

lemma greedy (n : ℕ) :
    A125717 (n+1) ∉ pre n ∧ A125717 (n+1) ≡ A125717 n [MOD n+1] ∧
    ∀ v : ℕ, v ∉ pre n → v ≡ A125717 n [MOD n+1] → A125717 (n+1) ≤ v := by
  let S := {v : ℕ | v ∉ pre n ∧ v ≡ A125717 n [MOD n+1]}
  have ne : S.Nonempty := by
    refine ⟨(n+1) * ((pre n).sum+1) + A125717 n, ?_, Nat.ModEq.modulus_mul_add⟩
    intro h
    have := List.le_sum_of_mem h
    rw [Nat.succ_mul] at this
    omega
  rw [next_eq]
  have hm : sInf S ∈ S := Nat.sInf_mem ne
  exact ⟨hm.1, hm.2, fun v hv he => Nat.sInf_le (s := S) (m := v) ⟨hv, he⟩⟩

lemma injective : Function.Injective A125717 := by
  have sep : ∀ i j : ℕ, i < j → A125717 i ≠ A125717 j := by
    rintro i (_ | j) hij h
    · omega
    · exact (greedy j).1 ((mem_pre_iff _ _).mpr ⟨i, by omega, h⟩)
  intro i j h
  exact le_antisymm (le_of_not_gt fun hg => sep j i hg h.symm)
    (le_of_not_gt fun hg => sep i j hg h)

lemma skipped {n v : ℕ} (lt : v < A125717 (n+1))
    (cong : v ≡ A125717 (n+1) [MOD n+1]) : v ∈ pre n := by
  by_contra hv
  exact lt.not_ge ((greedy n).2.2 v hv (cong.trans (greedy n).2.1))

/-- A single clean return propagates two steps, provided neither new
value is small. The hypotheses about size hold eventually by injectivity. -/
lemma propagate (n d : ℕ) (hn : 0 < n) (h : A125717 n = 3*n + (d+4))
    (hl : n+d+2 ∉ pre n) (hr : 3*n+d+6 ∉ pre n)
    (ha : d+4 < A125717 (n+1)) (hb : d+4 < A125717 (n+2)) :
    A125717 (n+2) = 3*(n+2)+d ∧ d ∈ pre (n+1) ∧ d+1 ∈ pre n := by
  have middle : 2*n+d+4 ∈ pre n := by
    cases n with
    | zero => omega
    | succ i =>
      rw [extend]
      apply List.mem_append.mpr
      left
      apply skipped (by omega)
      rw [show A125717 (i+1) = (2*(i+1)+d+4) + (i+1) by omega]
      exact Nat.add_modEq_right.symm
  have c : A125717 n ≡ d+1 [MOD n+1] := by
    rw [show A125717 n = (n+1)*3+(d+1) by omega]
    exact Nat.ModEq.modulus_mul_add
  have ca := (greedy n).2.1.trans c
  have first : A125717 (n+1) = n+d+2 := by
    have low := ca.symm.add_le_of_lt (by omega)
    refine le_antisymm ((greedy n).2.2 _ hl ?_) (by omega)
    rw [show n+d+2 = (d+1)+(n+1) by omega]
    exact Nat.add_modEq_right.trans c.symm
  have c' : A125717 (n+1) ≡ d [MOD n+2] := by
    rw [show A125717 (n+1) = d+(n+2) by omega]
    exact Nat.add_modEq_right
  have idx : A125717 (n+1+1) = A125717 (n+2) := rfl
  have cb := (greedy (n+1)).2.1.trans c'
  refine ⟨?_, skipped (by omega) cb.symm, skipped (by omega) ca.symm⟩
  have fresh := (greedy (n+1)).1
  rw [extend, List.mem_append, List.mem_singleton, first] at fresh
  have low := cb.symm.add_le_of_lt (by omega)
  have low' := (Nat.add_modEq_right.trans cb.symm).add_le_of_lt (by omega)
  have avoid : A125717 (n+2) ≠ 2*n+d+4 := by
    intro e
    exact fresh (.inl (e.symm ▸ middle))
  have low'' := (Nat.add_modEq_right.trans (Nat.add_modEq_right.trans cb.symm)).add_le_of_lt
    (by omega)
  have vacant : 3*n+d+6 ∉ pre (n+1) := by
    rw [extend, List.mem_append, List.mem_singleton, first]
    exact fun h' => h'.elim hr (by omega)
  have high := (greedy (n+1)).2.2 _ vacant (by
    rw [show 3*n+d+6 = (n+2)*3+d by omega]
    exact Nat.ModEq.modulus_mul_add.trans c'.symm)
  omega

lemma descend (h2 : H2) (k : ℕ)
    (ret : ∀ N : ℕ, ∃ n ≥ N, A125717 n = 3*n + 2*(k+2)) (N : ℕ) :
    ∃ n ≥ N, A125717 (n+2) = 3*(n+2) + 2*k ∧
      2*k ∈ pre (n+1) ∧ 2*k+1 ∈ pre n := by
  obtain ⟨B, bound⟩ := eventually_atTop.1
    (injective.nat_tendsto_atTop.eventually (eventually_gt_atTop (2*k+4)))
  obtain ⟨n, hn, h, hl, hr⟩ := h2 k ret (N+B+1)
  exact ⟨n, by omega, propagate n (2*k) (by omega) (by omega) hl hr
    (bound _ (by omega)) (bound _ (by omega))⟩

/-- Every even offset recurs, by descending in its phase from a seed. -/
lemma all_even (h1 : H1) (h2 : H2) (k : ℕ) :
    ∀ N : ℕ, ∃ n ≥ N, A125717 n = 3*n + 2*k := by
  obtain ⟨j, hj, seed⟩ := h1 (k%2) (by omega) (k/2)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 2*j+k%2 = k+2*s := ⟨j-k/2, by omega⟩
  rw [hs] at seed
  clear hs
  induction s with
  | zero => simpa using seed
  | succ s ih =>
    rw [show k+2*(s+1) = (k+2*s)+2 by omega] at seed
    apply ih
    intro N
    obtain ⟨n, hn, he, _⟩ := descend h2 (k+2*s) seed N
    exact ⟨n+2, by omega, he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245340.main := by
  intro h1 h2 v
  obtain ⟨n, _, _, he, ho⟩ := descend h2 (v/2) (all_even h1 h2 (v/2+2)) 0
  have hit : ∃ i, A125717 i = v := by
    rcases (show v = 2*(v/2) ∨ v = 2*(v/2)+1 by omega) with h | h
    · obtain ⟨i, _, hi⟩ := (mem_pre_iff _ _).mp he
      exact ⟨i, hi.trans h.symm⟩
    · obtain ⟨i, _, hi⟩ := (mem_pre_iff _ _).mp ho
      exact ⟨i, hi.trans h.symm⟩
  unfold a
  rw [dif_pos hit]
  omega

end OMA.R_oeis_a245340_R1
