import OMAStatements.S_oeis_a354727_c2

-- Credit: @YutaViriato
/-!
# A354727. Comparing visits to multiples of p with downward steps divisible by p

For each prime p compare two counts on the same N transitions, beginning
with a(2) → a(3). A missing multiple m forces the first count to exceed
the second by at most 2m. Thus any unbounded excess suffices. H1 and H2
separate the two estimates at explicit rates with a strict gap.
The estimates are open. The finite-prefix inequality is unconditional.
-/

namespace OMA.R_oeis_a354727_c2_R1

open OMA.S_oeis_a354727_c2 Finset

/-- Arbitrarily late prefixes with at least 3N/(4p) visits to multiples of p. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ N ≥ B,
    3*N ≤ 4*(p*((range N).filter (fun i => p ∣ a (i+2))).card)

/-- Eventually at most 2N/(3p) drops of size divisible by p. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ N ≥ B,
    3*(p*((range N).filter (fun i => a (i+1+2) < a (i+2) ∧ p ∣ a (i+2) - a (i+1+2))).card) ≤ 2*N

theorem x_eq (i : ℕ) : a (i + 2) = (terms i).headD 0 := by
  have len (k : ℕ) : (terms k).length = k+2 := by induction k <;> simp_all [terms]
  simp only [a, Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse' (j := 2) (by rw [len]; omega)]
  cases i <;> simp [terms]

theorem x_step (i : ℕ) : (terms (i+1)).headD 0 = OMA.S_oeis_a354727_c2.next (terms i) := rfl

theorem shared {d m n : ℕ} (hd : 1 < d) (hm : d ∣ m) (hn : d ∣ n) (hp : 0 < m) :
    1 < Nat.gcd m n :=
  lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp) (Nat.dvd_gcd hm hn))

-- Adapted from @csjune (different gcd condition and initial pair).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe2c8b74d5db61135e73ce200ab54549c41d3861/reductions/oeis-a354575.R1.H2.R1.lean#L8-L72 (via LTS Wiki)
private theorem step_spec (i : ℕ) (hh : 1 < (terms i).headD 0) :
    0 < (terms (i+1)).headD 0 ∧ (terms (i+1)).headD 0 ∉ terms i ∧ 1 < Nat.gcd ((terms (i+1)).headD 0) ((terms i).headD 0) ∧
    ((terms (i+1)).headD 0 : ℤ) - (terms i).headD 0 ∉ diffs (terms i) := by
  let L := terms i
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m ((terms i).headD 0) ∧
    (m : ℤ) - (terms i).headD 0 ∉ diffs L}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  obtain ⟨A, hA⟩ := L.toFinset.finite_toSet.bddAbove
  obtain ⟨D, hD⟩ := (diffs L).toFinset.finite_toSet.bddAbove
  let m := (A + (terms i).headD 0 + D.toNat + 1) * (terms i).headD 0
  have hb : A + (terms i).headD 0 + D.toNat + 1 ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨m, by omega, ?_, shared hh (dvd_mul_left _ _) dvd_rfl (by omega), ?_⟩
  · intro h
    have := hA (List.mem_toFinset.mpr h)
    omega
  · intro h
    have := hD (List.mem_toFinset.mpr h)
    omega

theorem large (i : ℕ) : 1 < (terms i).headD 0 := by
  induction i with
  | zero => exact Nat.lt_succ_self 1
  | succ i ih =>
    obtain ⟨hp, -, hg, -⟩ := step_spec i ih
    exact lt_of_lt_of_le hg (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))

theorem history (m i : ℕ) : m ∈ terms i ↔ m = 1 ∨ ∃ j ≤ i, (terms j).headD 0 = m := by
  induction i with
  | zero => simp [terms, or_comm, eq_comm]
  | succ i ih =>
    rw [terms, List.mem_cons, ih, ← x_step]
    constructor
    · rintro (h | h | ⟨j,hj,he⟩)
      · exact Or.inr ⟨i+1,le_rfl,h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, he⟩
    · rintro (h | ⟨j,hj,he⟩)
      · exact Or.inr (Or.inl h)
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact Or.inl he.symm
      · exact Or.inr (Or.inr ⟨j, by omega, he⟩)

theorem distinct {i j : ℕ} (h : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  exact (step_spec k (large k)).2.1 ((history _ k).mpr (Or.inr ⟨i, by omega, he⟩))

theorem inj : Function.Injective (fun i => (terms i).headD 0) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct h he).elim
  · exact h
  · exact (distinct h he.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe2c8b74d5db61135e73ce200ab54549c41d3861/proofs/oeis-a354575.R1.H2.R1.H1.lean#L8-L24 (via LTS Wiki)
private theorem diff_is_edge {d : ℤ} {n : ℕ} (hd : d ∈ diffs (terms n)) :
    d = 1 ∨ ∃ i < n, d = ((terms (i+1)).headD 0 : ℤ) - (terms i).headD 0 := by
  induction n with
  | zero =>
    change d ∈ [(1 : ℤ)] at hd
    simpa using hd
  | succ n ih =>
    have hn : terms n ≠ [] := by cases n <;> simp [terms]
    have aux (m : ℕ) (l : List ℕ) (h : l ≠ []) :
        diffs (m :: l) = ((m : ℤ) - l.headD 0) :: diffs l := by
      cases l with
      | nil => contradiction
      | cons => rfl
    rw [terms, aux _ _ hn, List.mem_cons, ← x_step] at hd
    rcases hd with h | h
    · exact Or.inr ⟨n,by omega,h⟩
    rcases ih h with h | ⟨i,hi,he⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,he⟩

/-- If m is still missing, each p-multiple source above m whose successor is
above m gives a previous drop of size source - m. Distinct sources give
distinct sizes. The two exceptional sets cost at most m each. -/
theorem deficit {m p N : ℕ} (hm : 1 < m) (hp : 1 < p) (hd : p ∣ m)
    (miss : ∀ i < N, (terms i).headD 0 ≠ m) :
    ((range N).filter (fun i => p ∣ (terms i).headD 0)).card ≤
      ((range N).filter (fun i => (terms (i+1)).headD 0 < (terms i).headD 0 ∧ p ∣ (terms i).headD 0 - (terms (i+1)).headD 0)).card + 2*m := by
  let V := (range N).filter (fun i => p ∣ (terms i).headD 0)
  let D := (range N).filter (fun i => (terms (i+1)).headD 0 < (terms i).headD 0 ∧ p ∣ (terms i).headD 0 - (terms (i+1)).headD 0)
  let S := (range N).filter (fun i => (terms (i+1)).headD 0 ≤ m)
  have short : S.card ≤ m := by
    let f := fun i => (terms (i+1)).headD 0 - 1
    have hs : S.image f ⊆ range m := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have := (mem_filter.mp hi).2
      rw [mem_range]
      unfold f
      omega
    have hf : Function.Injective f := by
      intro i j he
      have h₁ := large (i+1)
      have h₂ := large (j+1)
      unfold f at he
      exact Nat.succ.inj (inj (show (terms (i+1)).headD 0 = (terms (j+1)).headD 0 by omega))
    simpa [card_image_of_injective _ hf] using card_le_card hs
  let g := fun j => m + ((terms j).headD 0 - (terms (j+1)).headD 0)
  have sub : V.image (fun i => (terms i).headD 0) ⊆ (D.image g ∪ range m) ∪ S.image (fun i => (terms i).headD 0) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hl,hdx⟩ := mem_filter.mp hi
    have hiN := mem_range.mp hl
    by_cases hsmall : (terms (i+1)).headD 0 ≤ m
    · exact mem_union_right _ (mem_image_of_mem (fun i => (terms i).headD 0) (show i ∈ S from mem_filter.mpr ⟨hl,hsmall⟩))
    apply mem_union_left
    rcases lt_or_ge ((terms i).headD 0) m with ht|ht
    · exact mem_union_right _ (mem_range.mpr ht)
    have hlt : m < (terms i).headD 0 := lt_of_le_of_ne ht (Ne.symm (miss i hiN))
    have hstep : (m : ℤ) - (terms i).headD 0 ∈ diffs (terms i) := by
      by_contra hf
      have ha : m ∉ terms i := by
        intro he
        rcases (history _ _).mp he with he | ⟨j,hj,hje⟩
        · omega
        exact miss j (by omega) hje
      apply hsmall
      rw [x_step]
      exact Nat.sInf_le ⟨by omega,ha,shared hp hd hdx (by omega),hf⟩
    rcases diff_is_edge hstep with h | ⟨j,hj,he⟩
    · omega
    have heq : (terms j).headD 0 - (terms (j+1)).headD 0 = (terms i).headD 0 - m := by omega
    apply mem_union_left
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩,?_⟩
    · rw [heq]
      exact Nat.dvd_sub hdx hd
    · unfold g
      omega
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj, card_image_of_injective _ inj] at hc
  have h₁ := card_union_le (D.image g) (range m)
  rw [card_range] at h₁
  have h₂ : (D.image g).card ≤ D.card := card_image_le
  change V.card ≤ D.card + 2*m
  omega

theorem hit (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : 1 < m) : ∃ i, (terms i).headD 0 = m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  obtain ⟨B,hB⟩ := h₂ p hp
  obtain ⟨N,hN,hv⟩ := h₁ p hp (B + 12*(p*(2*m)) + 1)
  have hD := hB N (by omega)
  simp only [x_eq] at hv hD
  by_contra! h
  have hb := Nat.mul_le_mul_left p (deficit (N := N) hm hp.one_lt hd (fun i _ => h i))
  rw [Nat.mul_add] at hb
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354727_c2.main := by
  intro hv hd
  have h₁ : a 1 = 1 := rfl
  have split (t : ℕ) (ht : 1 ≤ t) : t = 1 ∨ ∃ k, t = k+2 := by
    by_cases he : t = 1
    · exact Or.inl he
    exact Or.inr ⟨t-2, by omega⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain rfl|⟨k,rfl⟩ := split n hn
    · omega
    rw [x_eq]
    exact (large k).le
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain rfl|⟨k,rfl⟩ := split i hi
    · obtain rfl|⟨l,rfl⟩ := split j hj
      · rfl
      rw [x_eq] at he
      have := large l
      omega
    obtain rfl|⟨l,rfl⟩ := split j hj
    · rw [x_eq] at he
      have := large k
      omega
    rw [x_eq,x_eq] at he
    rw [inj he]
  · intro m hm
    change 1 ≤ m at hm
    rcases Nat.eq_or_lt_of_le hm with rfl | h
    · exact ⟨1,show 1 ≤ (1 : ℕ) from le_rfl,h₁⟩
    obtain ⟨i,he⟩ := hit hv hd h
    exact ⟨i+2,show 1 ≤ i+2 by omega,(x_eq i).trans he⟩

end OMA.R_oeis_a354727_c2_R1
