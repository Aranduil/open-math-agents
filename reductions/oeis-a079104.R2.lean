import OMAStatements.S_oeis_a079104

/-!
Single-deletion averaging for Myers’ monotone four-subsequence conjecture.
A four-point witness survives exactly n-4 deletions. When both orientations
occur and n>8, at least one deletion preserves both. The balanced benchmark
has exactly the same deletion average at multiples of three.
-/

namespace OMA.R_oeis_a079104_R2

open OMA.S_oeis_a079104
open Finset

/-- Delete a point and standardize. The resulting deck counts each four-set
exactly n-4 times and detects mixed orientations above size eight. -/
private theorem deletion_deck (m : ℕ) :
    ∃ del : Equiv.Perm (Fin (m+1)) → Fin (m+1) → Equiv.Perm (Fin m),
      (∀ σ, ∑ p, mono4 (del σ p) = (m+1-4)*mono4 σ) ∧
      (8 < m+1 → ∀ σ, ¬ Constr σ → ∃ p, ¬ Constr (del σ p)) := by
  let erasePos {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1)) :
      Equiv.Perm (Fin n) :=
    ((finSuccAboveEquiv p).trans (σ.subtypeEquiv (fun i => by
      change (i ≠ p) ↔ (σ i ≠ σ p)
      simp))).trans (finSuccAboveEquiv (σ p)).symm

  have erase_square {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+1)) (i : Fin n) :
      (σ p).succAbove (erasePos σ p i) = σ (p.succAbove i) := by
    exact congrArg Subtype.val ((finSuccAboveEquiv (σ p)).apply_symm_apply _)

  let family {n : ℕ} (σ : Equiv.Perm (Fin n)) (down : Bool)
      (positions : Finset (Fin n)) := (positions.powersetCard 4).filter
    (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j →
      if down then σ j < σ i else σ i < σ j)

  have family_map {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+1))
      (d : Bool) :
      family σ d (univ.map p.succAboveOrderEmb.toEmbedding) =
        (family (erasePos σ p) d univ).map
          (mapEmbedding p.succAboveOrderEmb.toEmbedding).toEmbedding := by
    classical
    dsimp only [family]
    rw [powersetCard_map, filter_map]
    congr 1
    apply filter_congr
    intro S _
    change (∀ i ∈ S.map _, ∀ j ∈ S.map _, i < j → _) ↔ _
    simp only [Finset.forall_mem_map, RelEmbedding.coe_toEmbedding,
      OrderEmbedding.lt_iff_lt]
    have transport (i j : Fin n) :
        σ (p.succAbove i) < σ (p.succAbove j) ↔
          erasePos σ p i < erasePos σ p j := by
      rw [← erase_square σ p i, ← erase_square σ p j]
      exact (σ p).succAboveOrderEmb.lt_iff_lt
    cases d <;> simp [transport]

  have map_univ {n : ℕ} (p : Fin (n+1)) :
      univ.map p.succAboveOrderEmb.toEmbedding = univ.erase p := by
    ext i
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true]
    change i ∈ Set.range p.succAboveOrderEmb ↔ _
    rw [Fin.range_succAboveOrderEmb]
    rfl

  have family_erase {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n) (d : Bool) :
      family σ d (univ.erase p) = (family σ d univ).filter (p ∉ ·) := by
    classical
    ext S
    simp only [family, mem_filter, mem_powersetCard, subset_univ, true_and]
    have : S ⊆ univ.erase p ↔ p ∉ S := by simp [subset_iff]
    rw [this]
    tauto

  have erase_family_card {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+1))
      (d : Bool) : (family (erasePos σ p) d univ).card =
      ((family σ d univ).filter (p ∉ ·)).card := by
    rw [← family_erase, ← map_univ, family_map, card_map]

  have family_sum {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (d : Bool) :
      (∑ p, (family (erasePos σ p) d univ).card) =
          (n+1-4) * (family σ d univ).card := by
    classical
    simp_rw [erase_family_card]
    change (∑ p ∈ univ, ((family σ d univ).bipartiteAbove (fun x S => x ∉ S) p).card) = _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    have one (S : Finset (Fin (n+1))) (hS : S ∈ family σ d univ) :
        (univ.bipartiteBelow (fun x T => x ∉ T) S).card = n+1-4 := by
      have h4 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      have hc : univ.bipartiteBelow (fun x T => x ∉ T) S = Sᶜ := by
        ext x
        simp [bipartiteBelow]
      rw [hc]
      simp [card_compl, h4]
    rw [sum_congr rfl one]
    simp [Nat.mul_comm]

  have family_inc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
      (family σ false univ).card = inc4 σ := by simp [family, inc4]

  have family_dec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
      (family σ true univ).card = dec4 σ := by simp [family, dec4]

  have deletion_sum {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
      ∑ p, mono4 (erasePos σ p) = (n+1-4) * mono4 σ := by
    simp only [mono4, ← family_inc, ← family_dec, sum_add_distrib, family_sum, Nat.mul_add]


  have survives {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (hn : 8 < n+1)
      (hm : ¬ Constr σ) : ∃ p, ¬ Constr (erasePos σ p) := by
    classical
    obtain ⟨A, hA⟩ : (family σ false univ).Nonempty := by
      apply card_pos.mp
      rw [family_inc]
      exact Nat.pos_of_ne_zero (fun h => hm (Or.inl h))
    obtain ⟨B, hB⟩ : (family σ true univ).Nonempty := by
      apply card_pos.mp
      rw [family_dec]
      exact Nat.pos_of_ne_zero (fun h => hm (Or.inr h))
    have hA4 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hB4 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    have hsmall : (A ∪ B).card < (univ : Finset (Fin (n+1))).card := by
      have h := card_union_le A B
      simpa only [card_univ, Fintype.card_fin] using (show (A ∪ B).card < n+1 by omega)
    obtain ⟨p, _, hout⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have outside := not_or.mp (fun h => hout (mem_union.mpr h))
    refine ⟨p, ?_⟩
    have pos (d : Bool) (S : Finset (Fin (n+1))) (hS : S ∈ family σ d univ) (hp : p ∉ S) :
        0 < (family (erasePos σ p) d univ).card := by
      rw [erase_family_card]
      exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, hp⟩⟩
    have up := pos false A hA outside.1
    have dn := pos true B hB outside.2
    rw [family_inc] at up
    rw [family_dec] at dn
    exact fun h => h.elim (Nat.ne_of_gt up) (Nat.ne_of_gt dn)
  exact ⟨erasePos, deletion_sum, fun hn σ => survives σ hn⟩

/-- Reverse each of three successive intervals. Increasing four-sets are impossible
and every decreasing four-set lies in a single interval. -/
private theorem competitor (a b c : ℕ) :
    ∃ σ : Equiv.Perm (Fin (a+b+c)), mono4 σ ≤ a.choose 4+b.choose 4+c.choose 4 := by
  classical
  let tag (i : Fin (a+b+c)) : ℕ := if i.val < a then 0 else if i.val < a+b then 1 else 2
  let reflect (i : Fin (a+b+c)) : Fin (a+b+c) :=
    ⟨if i.val < a then a-1-i.val else if i.val < a+b then a+(a+b-1-i.val)
        else a+b+(a+b+c-1-i.val), by split_ifs <;> omega⟩
  have inv (i) : reflect (reflect i) = i := by
    apply Fin.ext
    simp only [reflect]
    split_ifs <;> omega
  let σ : Equiv.Perm (Fin (a+b+c)) := ⟨reflect, reflect, inv, inv⟩
  have order_rule (i j : Fin (a+b+c)) (h : i < j) :
      (σ i < σ j ↔ tag i < tag j) ∧ (σ j < σ i ↔ tag i = tag j) := by
    change ((reflect i).val < (reflect j).val ↔ _) ∧ ((reflect j).val < (reflect i).val ↔ _)
    change i.val < j.val at h
    simp only [reflect, tag]
    split_ifs <;> norm_num <;> omega
  have taglt (i) : tag i < 3 := by simp only [tag]; split_ifs <;> decide
  have hinc : inc4 σ = 0 := by
    unfold inc4
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hSc, hmono⟩ := mem_filter.mp hS
    have hinj : Set.InjOn tag (↑S) := by
      intro i hi j hj he
      rcases lt_trichotomy i j with hij | hij | hji
      · exact False.elim ((Nat.ne_of_lt ((order_rule i j hij).1.mp (hmono i hi j hj hij))) he)
      · exact hij
      · exact False.elim ((Nat.ne_of_lt ((order_rule j i hji).1.mp (hmono j hj i hi hji))) he.symm)
    have small := card_le_card_of_injOn (t := range 3) tag (fun i _ => mem_range.mpr (taglt i)) hinj
    rw [card_range, (mem_powersetCard.mp hSc).2] at small
    omega
  let fiber (d : ℕ) := (univ : Finset (Fin (a+b+c))).filter (fun i => tag i = d)
  have bound (d m off : ℕ) (hr : ∀ i : Fin (a+b+c), tag i = d → off ≤ i.val ∧ i.val < off+m) :
      (fiber d).card ≤ m := by
    have hc := card_le_card_of_injOn (s := fiber d) (t := range m) (fun i => i.val-off)
      (by intro i hi; have h := hr i (mem_filter.mp hi).2; exact mem_range.mpr (show i.val-off < m by omega))
      (by intro i hi j hj eq; have h := hr i (mem_filter.mp hi).2; have h' := hr j (mem_filter.mp hj).2
          apply Fin.ext; change i.val-off = j.val-off at eq; omega)
    simpa using hc
  have c0 := bound 0 a 0 (by intro i hi; simp only [tag] at hi; split_ifs at hi <;> first | contradiction | omega)
  have c1 := bound 1 b a (by intro i hi; simp only [tag] at hi; split_ifs at hi <;> first | contradiction | omega)
  have c2 := bound 2 c (a+b) (by intro i hi; simp only [tag] at hi; split_ifs at hi <;> first | contradiction | omega)
  let F := fun d => (fiber d).powersetCard 4
  have hdec : dec4 σ ≤ ((F 0 ∪ F 1) ∪ F 2).card := by
    apply card_le_card
    intro S hS
    obtain ⟨h4,hd⟩ := mem_filter.mp hS
    have hc := (mem_powersetCard.mp h4).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have same (j) (hj : j ∈ S) : tag j = tag i := by
      rcases lt_trichotomy j i with lt|eq|gt
      · exact (order_rule j i lt).2.mp (hd j hj i hi lt)
      · rw [eq]
      · exact ((order_rule i j gt).2.mp (hd i hi j hj gt)).symm
    have hf : S ∈ F (tag i) := mem_powersetCard.mpr ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,same j hj⟩,hc⟩
    have ht := taglt i
    have hh : tag i = 0 ∨ tag i = 1 ∨ tag i = 2 := by omega
    rcases hh with h|h|h <;> rw [h] at hf <;> simp [hf]
  have h01 := card_union_le (F 0) (F 1)
  have h012 := card_union_le (F 0 ∪ F 1) (F 2)
  have size (d) : (F d).card = (fiber d).card.choose 4 := card_powersetCard 4 _
  simp only [size] at h01 h012
  have w0 := Nat.choose_le_choose 4 c0
  have w1 := Nat.choose_le_choose 4 c1
  have w2 := Nat.choose_le_choose 4 c2
  exact ⟨σ, by unfold mono4; rw [hinc]; omega⟩

/-- Nonmultiples of three, with all monotone four-sets in one direction. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → n % 3 ≠ 0 → ∀ σ : Equiv.Perm (Fin n),
  Constr σ → ((n/3).choose 4 + ((n+1)/3).choose 4 + ((n+2)/3).choose 4) ≤ mono4 σ

/-- Nonmultiples of three, with four-sets in both directions. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n → n % 3 ≠ 0 → ∀ σ : Equiv.Perm (Fin n),
  ¬ Constr σ → ((n/3).choose 4 + ((n+1)/3).choose 4 + ((n+2)/3).choose 4) < mono4 σ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079104.main := by
  intro lower mixed
  let benchmark (n : ℕ) := (n/3).choose 4 + ((n+1)/3).choose 4 + ((n+2)/3).choose 4

  have balanced_average (k : ℕ) (hk : 4 ≤ k) :
      (3*(k+1)-4) * benchmark (3*(k+1)) =
        (3*(k+1)) * benchmark (3*k+2) := by
    dsimp only [benchmark]
    have a : 3*(k+1)/3 = k+1 := by omega
    have b : (3*(k+1)+1)/3 = k+1 := by omega
    have c : (3*(k+1)+2)/3 = k+1 := by omega
    have e : (3*k+2)/3 = k := by omega
    have f : (3*k+2+1)/3 = k+1 := by omega
    have g : (3*k+2+2)/3 = k+1 := by omega
    rw [a,b,c,e,f,g]
    have h := Nat.choose_mul_succ_eq k 4
    zify [show 4 ≤ 3*(k+1) by omega, show 4 ≤ k+1 by omega] at h ⊢
    linear_combination -3 * h

  let Sharp (n : ℕ) : Prop := ∀ σ : Equiv.Perm (Fin n),
    benchmark n ≤ mono4 σ ∧ (¬ Constr σ → benchmark n < mono4 σ)

  have lift_sharp {n : ℕ} (hn : 8 < n+1)
      (hav : (n+1-4)*benchmark (n+1) = (n+1)*benchmark n)
      (h : Sharp n) : Sharp (n+1) := by
    classical
    obtain ⟨erasePos, deletion_sum, survives⟩ := deletion_deck n
    intro σ
    have lo (p : Fin (n+1)) := (h (erasePos σ p)).1
    constructor
    · have hs := sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun p _ => lo p)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, deletion_sum] at hs
      rw [← hav] at hs
      exact Nat.le_of_mul_le_mul_left hs (by omega)
    · intro hm
      obtain ⟨p, hp⟩ := survives hn σ hm
      have hs := sum_lt_sum (s := (univ : Finset (Fin (n+1)))) (fun q _ => lo q)
        ⟨p, mem_univ _, (h (erasePos σ p)).2 hp⟩
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, deletion_sum] at hs
      rw [← hav] at hs
      exact Nat.lt_of_mul_lt_mul_left hs

  have minimizer_counts {n : ℕ} (h : Sharp n)
      (ex : ∃ σ : Equiv.Perm (Fin n), mono4 σ ≤ benchmark n) : a n = b n := by
    classical
    obtain ⟨τ,hτ⟩ := ex
    have forced (π : Equiv.Perm (Fin n)) (hp : mono4 π ≤ benchmark n) : Constr π := by
      by_contra hz
      exact (Nat.not_lt_of_ge hp) ((h π).2 hz)
    unfold a b
    congr 1
    apply filter_congr
    intro π _
    constructor
    · intro hg
      exact ⟨forced π ((hg τ).trans hτ), fun ρ _ => hg ρ⟩
    · rintro ⟨_,hc⟩ ρ
      exact (hc τ (forced τ hτ)).trans (hτ.trans (h ρ).1)
  have sharpOff (n : ℕ) (hn : 17 ≤ n) (hr : n % 3 ≠ 0) : Sharp n := by
    intro σ
    by_cases hc : Constr σ
    · exact ⟨lower n hn hr σ hc, fun h => (h hc).elim⟩
    · exact ⟨(mixed n hn hr σ hc).le, fun _ => mixed n hn hr σ hc⟩
  intro n hn
  apply minimizer_counts
  swap
  · have hsize : n/3 + (n+1)/3 + (n+2)/3 = n := by omega
    have atSize (m a b c : ℕ) (he : a+b+c=m) :
        ∃ σ : Equiv.Perm (Fin m), mono4 σ ≤ a.choose 4+b.choose 4+c.choose 4 := by
      subst m
      exact competitor a b c
    exact atSize n _ _ _ hsize
  by_cases h : n % 3 = 0
  · obtain ⟨k,hk⟩ : ∃ k, n = 3*(k+1) := ⟨n/3-1, by omega⟩
    subst n
    apply lift_sharp (n := 3*k+2) (by omega)
    · exact balanced_average k (by omega)
    · exact sharpOff (3*k+2) (by omega) (by omega)
  · exact sharpOff n hn h

end OMA.R_oeis_a079104_R2
