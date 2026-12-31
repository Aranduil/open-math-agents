import OMAStatements.S_mo_338528

-- Reduction mo-338528.R3 of On the first sequence without collinear triple
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Source: https://mathoverflow.net/questions/338528 and https://oeis.org/A236266
-- Credit: @bigdegenenergy for the R2 recurrence and two-visit lemmas.
-- Credit: @jh005479-sudo for the R1 projection fiber argument.
-- The paper proof of the uniform growth step is in desk notes
-- 3356640, 3356654, 3356662. The tail estimate remains open.

namespace OMA.R_mo_338528_R3
open OMA.S_mo_338528 Finset

private theorem prefix_bound (n : ℕ) : ∃ b : ℕ, ∀ i < n, u i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (u n), fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      exact le_max_right _ _
    · exact (hb i (by omega)).trans (le_max_left _ _)

/-- At each index the recursion takes the least *admissible* height. To see that
an admissible height exists, choose one high enough above the entire prefix. -/
private theorem greedy (n : ℕ) : IsLeast
    {m : ℕ | ∀ j < n, ∀ i < j,
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((m : ℤ) - u j) * ((j : ℤ) - i)}
    (u n) := by
  rw [u.eq_def n]
  refine ⟨Nat.sInf_mem ?_, fun m hm => Nat.sInf_le hm⟩
  obtain ⟨b, hb⟩ := prefix_bound n
  refine ⟨b + b * n + 1, ?_⟩
  intro j hj i hi
  have hb' : (u j : ℤ) ≤ b := by exact_mod_cast hb j hj
  have hd : 0 ≤ (n : ℤ) - j := by omega
  have he : 1 ≤ (j : ℤ) - i := by omega
  have hz : 0 ≤ (b : ℤ) + (b : ℤ) * n + 1 - u j := by
    have := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show (0 : ℤ) ≤ n by positivity)
    linarith
  push_cast
  apply ne_of_lt
  calc
    ((u j : ℤ) - u i) * ((n : ℤ) - j) ≤ (b : ℤ) * ((n : ℤ) - j) :=
      mul_le_mul_of_nonneg_right (by omega) hd
    _ ≤ (b : ℤ) * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ < ((b : ℤ) + (b : ℤ) * n + 1 - u j) * 1 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hz

private theorem not_three {i j n v : ℕ} (hij : i < j) (hjn : j < n)
    (hi : u i = v) (hj : u j = v) (hn : u n = v) : False := by
  have h := (greedy n).1 j hjn i hij
  exact h (by rw [hi, hj, hn, sub_self, zero_mul, zero_mul])

private theorem pair_ncard {v i j : ℕ} (hij : i < j) (hi : u i = v) (hj : u j = v) :
    Set.ncard {n : ℕ | u n = v} = 2 := by
  refine Set.ncard_eq_two.mpr ⟨i, j, hij.ne, ?_⟩
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    by_contra! h
    by_cases hni : n < i
    · exact not_three hni hij hn hi hj
    · by_cases hnj : n < j
      · exact not_three (by omega) hnj hi hn hj
      · exact not_three hij (by omega) hi hj hn
  · rintro (rfl | rfl) <;> assumption

private theorem small_of_no_three (s : Set ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → False) :
    s.Finite ∧ s.ncard ≤ 2 := by
  classical
  by_cases hs : s.Nonempty
  · let i := sInf s
    have hi : i ∈ s := Nat.sInf_mem hs
    let rest := s \ {i}
    by_cases hr : rest.Nonempty
    · let j := sInf rest
      have hj : j ∈ rest := Nat.sInf_mem hr
      have hij : i < j := lt_of_le_of_ne (Nat.sInf_le hj.1) (Ne.symm hj.2)
      have sub : s ⊆ {i, j} := by
        intro k hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra! hne
        have hkr : k ∈ rest := ⟨hk, hne.1⟩
        exact h i hi j hj.1 k hk hij (lt_of_le_of_ne (Nat.sInf_le hkr) hne.2.symm)
      exact ⟨(Set.toFinite _).subset sub,
        (Set.ncard_le_ncard sub).trans (by simp [Set.ncard_pair hij.ne])⟩
    · have sub : s ⊆ {i} := by
        intro k hk
        by_contra hn
        exact hr ⟨k, hk, hn⟩
      exact ⟨(Set.finite_singleton i).subset sub, (Set.ncard_le_ncard sub).trans (by simp)⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

private lemma low (b : ℕ) :
    ∃ J : Finset ℕ, J.card ≤ b*2 ∧ ∀ j, u j < b → j ∈ J := by
  classical
  have h (v : ℕ) : {n : ℕ | u n = v}.Finite ∧ {n : ℕ | u n = v}.ncard ≤ 2 :=
    small_of_no_three _ (fun _ hi _ hj _ hk hij hjk => not_three hij hjk hi hj hk)
  let row := fun v => (h v).1.toFinset
  refine ⟨(range b).biUnion row,?_,?_⟩
  · calc
      _ ≤ ∑ v ∈ range b, (row v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ range b, 2 := sum_le_sum (fun v _ => by
        simpa [row,Set.ncard_eq_toFinset_card _ (h v).1] using (h v).2)
      _ = b*2 := by simp
  · intro j hj
    exact mem_biUnion.mpr ⟨u j,mem_range.mpr hj,(h (u j)).1.mem_toFinset.mpr rfl⟩

/-- All secants hitting v from an early left endpoint use one of just
    r times 2b possible pairs, even if the second index is unbounded. -/
private lemma escape_count {v b r : ℕ} {S : Finset ℕ}
    (hv : v < b) (hsmall : ∀ i < r, u i < b)
    (hits : ∀ n ∈ S, ∃ i j : ℕ, i < j ∧ j < n ∧ i < r ∧ u i ≠ u j ∧
      ((u j : ℤ) - u i) * ((n : ℤ) - j) = ((v : ℤ) - u j) * ((j : ℤ) - i)) :
    S.card ≤ r * (b*2) := by
  classical
  obtain ⟨J,hJ,hj⟩ := low b
  choose! i j h using hits
  have ho : Set.MapsTo (fun n => (i n,j n)) (↑S : Set ℕ)
      (↑(range r ×ˢ J) : Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨hij,hjn,hir,_,he⟩ := h n hn
    refine mem_product.mpr ⟨mem_range.mpr hir,hj (j n) ?_⟩
    have := hsmall (i n) hir
    by_contra! hn'
    have left : (0 : ℤ) < ((u (j n) : ℤ) - u (i n)) * ((n : ℤ) - j n) :=
      mul_pos (by omega) (by omega)
    rw [he] at left
    exact left.not_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
  have hi : Set.InjOn (fun n => (i n,j n)) (↑S : Set ℕ) := by
    intro n hn m hm he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    have hx := (h n hn).2.2.2.2
    rw [hi,hj,← (h m hm).2.2.2.2] at hx
    have ne : (u (j m) : ℤ) - u (i m) ≠ 0 := by
      have := (h m hm).2.2.2.1
      omega
    have := mul_left_cancel₀ ne hx
    omega
  exact (card_le_card_of_injOn _ ho hi).trans (by
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left r hJ)

/-- Uniform subquadratic growth of the initial segment, also allowing
    inclusion of any fixed height v in the bound b. -/
def H1 : Prop :=
  ∀ C v : ℕ, ∃ N : ℕ, ∀ r ≥ N, ∃ b : ℕ, v < b ∧ C*b < r^2 ∧ ∀ i < r, u i < b

/-- Count columns avoiding descending secants through v when the first r
    indices are discarded. The columns can be arbitrarily far apart. -/
def H2 : Prop :=
  ∀ v : ℕ, ∃ C : ℕ, ∀ N : ℕ, ∃ r ≥ N, ∃ S : Finset ℕ, r^3 ≤ C*S.card ∧
    ∀ n ∈ S, r ≤ n ∧ ∀ i j : ℕ, r ≤ i → i < j → j < n → v < u j → u j < u i →
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_338528.main := by
  intro h1 h2 v
  by_cases hp : ∃ i j : ℕ, i < j ∧ u i = v ∧ u j = v
  · obtain ⟨i,j,hij,hi,hj⟩ := hp
    exact pair_ncard hij hi hj
  exfalso
  obtain ⟨C,hC⟩ := h2 v
  obtain ⟨N,hN⟩ := h1 (2*C) v
  obtain ⟨J,_,hJ⟩ := low (v+1)
  obtain ⟨r,hr,S,hS,havoid⟩ := hC (N + J.sup id + 1)
  obtain ⟨b,hv,hb,hsmall⟩ := hN r (by omega)
  have late (i : ℕ) (hi : r ≤ i) : v < u i := by
    by_contra! hle
    have : i ≤ J.sup id := le_sup (f := id) (hJ i (by omega))
    omega
  have hcard : S.card ≤ r * (b*2) := by
    apply escape_count hv hsmall
    intro n hn
    obtain ⟨hrn,ha⟩ := havoid n hn
    have ht := late n hrn
    have hbad : ¬ ∀ j < n, ∀ i < j,
        ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i) :=
      fun h => ht.not_ge ((greedy n).2 h)
    push Not at hbad
    obtain ⟨j,hjn,i,hij,he⟩ := hbad
    have hne : u i ≠ u j := by
      intro eq
      rw [eq,sub_self,zero_mul] at he
      have := (mul_eq_zero.mp he.symm).resolve_right (by omega)
      exact hp ⟨i,j,hij,by omega,by omega⟩
    refine ⟨i,j,hij,hjn,?_,hne,he⟩
    by_contra! hri
    have hju := late j (by omega)
    have hlt : u j < u i := by
      by_contra! h
      have ht' : ((v : ℤ) - u j) * ((j : ℤ) - i) < 0 :=
        mul_neg_of_neg_of_pos (by omega) (by omega)
      rw [← he] at ht'
      exact ht'.not_ge (mul_nonneg (by omega) (by omega))
    exact ha i j hri hij hjn hju hlt he
  apply lt_irrefl (r^3)
  calc
    r^3 ≤ C * S.card := hS
    _ ≤ C * (r*(b*2)) := Nat.mul_le_mul_left _ hcard
    _ = r * (2*C*b) := by ring
    _ < r * r^2 := Nat.mul_lt_mul_of_pos_left hb (by omega)
    _ = r^3 := by ring

end OMA.R_mo_338528_R3
