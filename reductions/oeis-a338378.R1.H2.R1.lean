import OMAReductions.R_oeis_a338378_R1

-- Reduction oeis-a338378.R1.H2.R1 of step oeis-a338378.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a338378_R1_H2_R1

open OMA.S_oeis_a338378
open scoped Classical

/-- The visited neighbors of any omitted semiprime can be covered by at most
as many values as there are strictly smaller semiprimes. Proved below. -/
def H1 : Prop :=
  ∀ m, IsSemiprime m → (¬ ∃ i, 1 ≤ i ∧ a i = m) →
    ∃ B : Finset ℕ, B.card ≤ ((Finset.range m).filter IsSemiprime).card ∧
      ∀ i, 1 ≤ i → IsBrilliant (a i + m) → a i ∈ B

/-- Static supply on the even side for each odd target. -/
def H2 : Prop :=
  ∀ m, IsSemiprime m → m % 2 = 1 → ∀ C : ℕ, ∃ N : ℕ, ∀ X, N ≤ X →
    ∃ P : Finset ℕ, C < P.card ∧
      ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ 2 * X ∧ IsBrilliant (2 * p + m)

/-- Static supply on the odd side for each even target. -/
def H3 : Prop :=
  ∀ m, IsSemiprime m → m % 2 = 0 → ∀ X : ℕ, ∃ y, X ≤ y ∧
    IsSemiprime y ∧ y % 2 = 1 ∧ IsBrilliant (y + m)

/-- Arbitrarily remote dyadic intervals of primes whose doubles occur,
with a uniformly bounded number of exceptions. -/
def H4 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ ∃ F : Finset ℕ, F.card ≤ C ∧
    ∀ p : ℕ, p.Prime → X ≤ p → p ≤ 2 * X → p ∉ F → ∃ i, 1 ≤ i ∧ a i = 2 * p

theorem prefix_iff (k x : ℕ) :
    x ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = x := by
  induction k with
  | zero =>
    rw [terms, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hi, h, rfl⟩
      obtain rfl : i = 1 := by omega
      rfl
  | succ k ih =>
    rw [terms, List.mem_cons, ih]
    change x = a (k + 2) ∨ _ ↔ _
    constructor
    · rintro (rfl | ⟨i, hi, h, e⟩)
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, e⟩
    · rintro ⟨i, hi, h, rfl⟩
      by_cases e : i = k + 2
      · exact Or.inl (congrArg a e)
      · exact Or.inr ⟨i, hi, by omega, rfl⟩

theorem eligible_step (k m : ℕ) (hm : IsSemiprime m) (hu : m ∉ terms k)
    (hb : IsBrilliant (a (k + 1) + m)) :
    IsSemiprime (a (k + 2)) ∧ a (k + 2) ∉ terms k ∧ a (k + 2) ≤ m := by
  let S := {y : ℕ | IsSemiprime y ∧ y ∉ terms k ∧ IsBrilliant (a (k + 1) + y)}
  have mem : m ∈ S := ⟨hm, hu, hb⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨m, mem⟩)
  exact ⟨hs.1, hs.2.1, Nat.sInf_le mem⟩

/-- Even if the candidate set could be empty, only the junk value zero
could repeat. This argument requires no number-theoretic supply. -/
theorem unique_hit {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (eq : a i = a j) (hs : IsSemiprime (a i)) : i = j := by
  have sep : ∀ u v, 1 ≤ u → u < v → a u = a v → IsSemiprime (a v) → False := by
    intro u v hu huv e hv
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
    let S := {y : ℕ | IsSemiprime y ∧ y ∉ terms k ∧ IsBrilliant (a (k + 1) + y)}
    rcases Set.eq_empty_or_nonempty S with h | h
    · change IsSemiprime (sInf S) at hv
      rw [h, Nat.sInf_empty] at hv
      simp [IsSemiprime] at hv
    · exact (Nat.sInf_mem h).2.1 ((prefix_iff k _).2 ⟨u, hu, by omega, e⟩)
  rcases lt_trichotomy i j with h | h | h
  · exact (sep i j hi h eq (eq ▸ hs)).elim
  · exact h
  · exact (sep j i hj h eq.symm hs).elim

theorem obstruction : H1 := by
  intro m hm miss
  have pred : ∀ y : ℕ, ∃ x : ℕ, ∀ k, IsSemiprime y → a (k + 2) = y → a (k + 1) = x := by
    intro y
    by_cases h : ∃ k, a (k + 2) = y
    · obtain ⟨k, hk⟩ := h
      refine ⟨a (k + 1), ?_⟩
      intro l hy hl
      have he := unique_hit (by omega : 1 ≤ l + 2) (by omega : 1 ≤ k + 2)
        (hl.trans hk.symm) (hl.symm ▸ hy)
      rw [show l = k by omega]
    · exact ⟨0, fun k _ hk => (h ⟨k, hk⟩).elim⟩
  choose f hf using pred
  let T := (Finset.range m).filter IsSemiprime
  refine ⟨T.image f, Finset.card_image_le, ?_⟩
  intro i hi hb
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hu : m ∉ terms k := by
    intro h
    obtain ⟨j, hj, _, e⟩ := (prefix_iff k _).1 h
    exact miss ⟨j, hj, e⟩
  obtain ⟨hs, _, hle⟩ := eligible_step k m hm hu hb
  have lt := lt_of_le_of_ne hle (fun e => miss ⟨k + 2, by omega, e⟩)
  exact Finset.mem_image.mpr ⟨a (k + 2),
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, hs⟩, (hf _ k hs rfl).symm⟩

theorem double_prime {p : ℕ} (hp : p.Prime) : IsSemiprime (2 * p) := by
  unfold IsSemiprime
  rw [(Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) hp.ne_zero).length_eq,
    Nat.primeFactorsList_two, Nat.primeFactorsList_prime hp]
  rfl

theorem supply (evenSide : H2) (oddSide : H3) {m : ℕ} (hm : IsSemiprime m)
    (X : ℕ) : ∃ y, X ≤ y ∧ IsSemiprime y ∧ IsBrilliant (m + y) := by
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · obtain ⟨y, hy, hs, _, hb⟩ := oddSide m hm he X
    exact ⟨y, hy, hs, by rwa [add_comm]⟩
  · obtain ⟨N, hN⟩ := evenSide m hm ho 0
    obtain ⟨P, hP, h⟩ := hN (N + X) (by omega)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
    obtain ⟨pr, lb, _, hb⟩ := h p hp
    exact ⟨2 * p, by omega, double_prime pr, by rwa [add_comm]⟩

theorem no_stall (evenSide : H2) (oddSide : H3) (i : ℕ) (hi : 1 ≤ i) :
    IsSemiprime (a i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  clear hi
  induction k with
  | zero => exact double_prime Nat.prime_two
  | succ k ih =>
    obtain ⟨y, hy, hs, hb⟩ :=
      supply evenSide oddSide ih ((terms k).toFinset.sup id + 1)
    have hu : y ∉ terms k := by
      intro mem
      have le : y ≤ (terms k).toFinset.sup id :=
        Finset.le_sup (f := id) (List.mem_toFinset.mpr mem)
      omega
    exact (eligible_step k y hs hu hb).1

/-- The bounded exceptions can all be avoided in a single interval
starting beyond all members of the obstruction. -/
theorem odd_hits (bound : H1) (evenSide : H2) (blocks : H4) (m : ℕ)
    (hm : IsSemiprime m) (ho : m % 2 = 1) : ∃ i, 1 ≤ i ∧ a i = m := by
  by_contra miss
  obtain ⟨B, _, cover⟩ := bound m hm miss
  obtain ⟨C, hC⟩ := blocks
  obtain ⟨N, hN⟩ := evenSide m hm ho C
  obtain ⟨X, hX, F, hF, hits⟩ := hC (N + B.sup id + 1)
  obtain ⟨P, hP, good⟩ := hN X (by omega)
  obtain ⟨p, hp, out⟩ := Finset.exists_mem_notMem_of_card_lt_card (hF.trans_lt hP)
  obtain ⟨pr, lb, ub, hb⟩ := good p hp
  obtain ⟨i, hi, e⟩ := hits p pr lb ub out
  have le : a i ≤ B.sup id := Finset.le_sup (f := id) (cover i hi (by rwa [e]))
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a338378_R1.H2 := by
  intro bound evenSide oddSide blocks
  refine ⟨fun i hi => no_stall evenSide oddSide i hi, ?_, ?_⟩
  · intro i hi j hj eq
    exact unique_hit hi hj eq (no_stall evenSide oddSide i hi)
  · intro m hm
    change ∃ i, 1 ≤ i ∧ a i = m
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · by_contra miss
      obtain ⟨B, _, cover⟩ := bound m hm miss
      obtain ⟨y, hy, hs, hodd, hb⟩ := oddSide m hm he (B.sup id + 1)
      obtain ⟨i, hi, e⟩ := odd_hits bound evenSide blocks y hs hodd
      have le : a i ≤ B.sup id := Finset.le_sup (f := id) (cover i hi (by rwa [e]))
      omega
    · exact odd_hits bound evenSide blocks m hm ho

/-- Once the two static supply questions are settled, the only dynamical
condition left is precisely the prime block condition. -/
theorem blocks_iff (evenSide : H2) (oddSide : H3) :
    OMA.R_oeis_a338378_R1.H2 ↔ H4 := by
  refine ⟨?_, main obstruction evenSide oddSide⟩
  intro h
  refine ⟨0, fun N => ⟨N, le_rfl, ∅, by simp, ?_⟩⟩
  intro p hp _ _ _
  exact h.2.2 (show 2 * p ∈ {m | IsSemiprime m} from double_prime hp)

end OMA.R_oeis_a338378_R1_H2_R1
