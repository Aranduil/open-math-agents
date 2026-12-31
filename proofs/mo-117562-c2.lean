import OMAStatements.S_mo_117562_c2

open OMA.S_mo_117562_c2

open Equiv Equiv.Perm

private abbrev Cycles {n : ℕ} (p : Perm (Fin n)) := Quotient (cycleSetoid p)

private def cycleClass {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : Cycles p :=
  Quotient.mk _ x

private theorem class_surj {n : ℕ} (p : Perm (Fin n)) :
    Function.Surjective (cycleClass p) :=
  Quotient.mk_surjective

private theorem class_eq {n : ℕ} (p : Perm (Fin n)) (x y : Fin n) :
    cycleClass p x = cycleClass p y ↔ p.SameCycle x y :=
  Quotient.eq

private noncomputable def merge {α : Type*} (a b : α) (z : α) : α :=
  open Classical in if z = b then a else z

private theorem merge_pair {α : Type*} (a b : α) : merge a b a = merge a b b := by
  classical
  by_cases h : a = b <;> simp [merge, h]

open Classical in
private theorem merge_card {α : Type*} [Finite α] (a b : α) :
    Nat.card (Set.range (merge a b)) = Nat.card α - if a = b then 0 else 1 := by
  classical
  letI := Fintype.ofFinite α
  by_cases h : a = b
  · subst b
    have hr : Set.range (merge a a) = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true, Set.mem_range]
      exact ⟨z, by by_cases hz : z = a <;> simp [merge, hz]⟩
    rw [if_pos rfl, Nat.sub_zero, hr]
    exact Nat.card_congr (Equiv.Set.univ α)
  · have hr : Set.range (merge a b) = {z | z ≠ b} := by
      ext z
      change (∃ w, merge a b w = z) ↔ z ≠ b
      constructor
      · rintro ⟨w, rfl⟩
        by_cases hw : w = b <;> simp [merge, hw, h]
      · intro hz
        exact ⟨z, by simp [merge, hz]⟩
    rw [if_neg h, hr]
    change Nat.card {z // ¬ z = b} = Nat.card α - 1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem merge_invariant {n : ℕ} {β : Type*} {p : Perm (Fin n)}
    {f : Fin n → β} (h : ∀ z, f (p z) = f z) {u v : Fin n} (hc : p.SameCycle u v) :
    f u = f v := by
  obtain ⟨k, rfl⟩ := hc
  symm
  refine zpow_induction_left (P := fun t : Perm (Fin n) => f (t u) = f u) (by simp) ?_ ?_ k
  · intro t ht
    exact (h (t u)).trans ht
  · intro t ht
    exact (by simpa using (h (p⁻¹ (t u))).symm : f (p⁻¹ (t u)) = f (t u)) |>.trans ht

private theorem merge_ker_le {n : ℕ} (p : Perm (Fin n)) (x y : Fin n) :
    Setoid.ker (merge (cycleClass (p * swap x y) x) (cycleClass (p * swap x y) y) ∘
      cycleClass (p * swap x y)) ≤ Setoid.ker (merge (cycleClass p x) (cycleClass p y) ∘
      cycleClass p) := by
  classical
  let f := merge (cycleClass p x) (cycleClass p y) ∘ cycleClass p
  have hxy : f x = f y := merge_pair _ _
  have hs (z : Fin n) : f (swap x y z) = f z := by
    by_cases hx : z = x
    · subst z
      simpa using hxy.symm
    · by_cases hy : z = y
      · subst z
        simpa using hxy
      · simp [swap_apply_of_ne_of_ne hx hy]
  have hp (z : Fin n) : f (p z) = f z := by
    exact congrArg (merge (cycleClass p x) (cycleClass p y))
      ((class_eq p _ _).2 ((SameCycle.refl p z).apply_left))
  have hc {u v : Fin n} (h : cycleClass (p * swap x y) u = cycleClass (p * swap x y) v) :
      f u = f v :=
    merge_invariant (p := p * swap x y) (fun z => (hp _).trans (hs z)) ((class_eq _ _ _).1 h)
  intro u v huv
  change f u = f v
  change merge _ _ _ = merge _ _ _ at huv
  by_cases hu : cycleClass (p * swap x y) u = cycleClass (p * swap x y) y <;>
    by_cases hv : cycleClass (p * swap x y) v = cycleClass (p * swap x y) y
  · exact (hc hu).trans (hc hv).symm
  · rw [merge, if_pos hu, merge, if_neg hv] at huv
    exact (hc hu).trans (hxy.symm.trans (hc huv))
  · rw [merge, if_neg hu, merge, if_pos hv] at huv
    exact (hc huv).trans (hxy.trans (hc hv).symm)
  · rw [merge, if_neg hu, merge, if_neg hv] at huv
    exact hc huv

open Classical in
private theorem cycle_step {n : ℕ} (p : Perm (Fin n)) (x y : Fin n) :
    numCycles p - (if cycleClass p x = cycleClass p y then 0 else 1) =
    numCycles (p * swap x y) -
      (if cycleClass (p * swap x y) x = cycleClass (p * swap x y) y then 0 else 1) := by
  let q := p * swap x y
  let f := merge (cycleClass p x) (cycleClass p y) ∘ cycleClass p
  let g := merge (cycleClass q x) (cycleClass q y) ∘ cycleClass q
  have back : q * swap x y = p := by simp [q, mul_assoc]
  have h : Setoid.ker g = Setoid.ker f := le_antisymm (merge_ker_le p x y) (by
    have h := merge_ker_le q x y
    rw [back] at h
    exact h)
  have range_eq (r : Perm (Fin n)) :
      Set.range (merge (cycleClass r x) (cycleClass r y) ∘ cycleClass r) =
        Set.range (merge (cycleClass r x) (cycleClass r y)) := by
    rw [Set.range_comp, (class_surj r).range_eq, Set.image_univ]
  have eqCard := Nat.card_congr ((Setoid.quotientKerEquivRange g).symm.trans
    ((Equiv.cast (congrArg Quotient h)).trans (Setoid.quotientKerEquivRange f)))
  change Nat.card (Set.range (merge (cycleClass q x) (cycleClass q y) ∘ cycleClass q)) =
    Nat.card (Set.range (merge (cycleClass p x) (cycleClass p y) ∘ cycleClass p)) at eqCard
  rw [range_eq, range_eq, merge_card, merge_card] at eqCard
  dsimp only [q] at eqCard
  by_cases hp : cycleClass p x = cycleClass p y <;>
    by_cases hq : cycleClass (p * swap x y) x = cycleClass (p * swap x y) y <;>
    simpa only [numCycles, hp, hq, if_true, if_false] using eqCard.symm

private theorem cycles_le {n : ℕ} (p : Perm (Fin n)) : numCycles p ≤ n := by
  unfold numCycles
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective _ (class_surj p)

private theorem cycles_one (n : ℕ) : numCycles (1 : Perm (Fin n)) = n := by
  have hi : Function.Injective (cycleClass (1 : Perm (Fin n))) := by
    intro x y h
    simpa using (class_eq _ _ _).1 h
  unfold numCycles
  simpa only [Nat.card_fin] using (Nat.card_congr (Equiv.ofBijective _ ⟨hi, class_surj (1 : Perm (Fin n))⟩)).symm

private theorem upper_walk {n : ℕ} (s t : Perm (Fin n)) :
    ∃ w : (transpositionGraph n).Walk s t, w.length = n - numCycles (s⁻¹ * t) := by
  generalize hk : n - numCycles (s⁻¹ * t) = k
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases hst : t = s
    · subst t
      simp [cycles_one] at hk
      exact ⟨.nil, hk⟩
    let p := s⁻¹ * t
    obtain ⟨x, hx⟩ : ∃ x, p x ≠ x := by
      by_contra! hf
      have hp : p = 1 := Equiv.ext hf
      exact hst (by simpa [p, ← mul_assoc] using congrArg (s * ·) hp)
    let y := p⁻¹ x
    have hy : x ≠ y := by
      intro he
      apply hx
      exact (congrArg (fun z => p z) he).trans (p.apply_symm_apply x)
    have hxy : p.SameCycle x y := (SameCycle.refl p x).symm_apply_right
    let u := t * swap x y
    let q := p * swap x y
    have hsu : s⁻¹ * u = q := (mul_assoc _ _ _).symm
    have hfix : q x = x := by simp [q, y, mul_apply]
    have hne : cycleClass q x ≠ cycleClass q y :=
      fun h => hy (((class_eq _ _ _).1 h).eq_of_left hfix)
    have hc := cycle_step p x y
    rw [if_pos ((class_eq _ _ _).2 hxy), if_neg hne] at hc
    have hq := cycles_le q
    have hp := cycles_le p
    have hdiff : numCycles q = numCycles p + 1 := by
      letI : Nonempty (Cycles p) := ⟨cycleClass p x⟩
      have hpos : 0 < numCycles p := Nat.card_pos (α := Cycles p)
      change numCycles p - 0 = numCycles q - 1 at hc
      omega
    have hlt : n - numCycles (s⁻¹ * u) < k := by
      rw [hsu]
      change n - numCycles p = k at hk
      omega
    obtain ⟨w, hw⟩ := ih _ hlt u rfl
    have hadj : (transpositionGraph n).Adj t u := ⟨x, y, hy, rfl⟩
    refine ⟨w.concat hadj.symm, ?_⟩
    rw [SimpleGraph.Walk.length_concat, hw, hsu]
    change n - numCycles p = k at hk
    omega

private theorem lower_walk {n : ℕ} (a : Perm (Fin n)) {s t : Perm (Fin n)}
    (w : (transpositionGraph n).Walk s t) :
    n - numCycles (a⁻¹ * t) ≤ n - numCycles (a⁻¹ * s) + w.length := by
  induction w with
  | nil => simp
  | @cons u v z h w ih =>
    rw [SimpleGraph.Walk.length_cons]
    obtain ⟨x, y, _, rfl⟩ := h
    have he := cycle_step (a⁻¹ * u) x y
    rw [← mul_assoc] at ih
    split at he <;> split at he <;> omega

private theorem graph_dist {n : ℕ} (s t : Perm (Fin n)) :
    (transpositionGraph n).dist s t = n - numCycles (s⁻¹ * t) := by
  obtain ⟨w, hw⟩ := upper_walk s t
  obtain ⟨v, hv⟩ := w.reachable.exists_walk_length_eq_dist
  refine le_antisymm ((SimpleGraph.dist_le w).trans_eq hw) ?_
  simpa [hv, cycles_one] using lower_walk s v

private theorem degree_count (n : ℕ) (s : Perm (Fin n)) :
    haveI := Classical.decRel (transpositionGraph n).Adj
    (Finset.univ.filter fun t => (transpositionGraph n).Adj s t).card = n.choose 2 := by
  classical
  let U := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
  let A := U.filter (fun z => z.1 < z.2)
  have hA : A.card = n.choose 2 := by
    simpa [A, U] using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  rw [← hA]
  symm
  refine Finset.card_nbij (fun z : Fin n × Fin n => s * swap z.1 z.2) ?_ ?_ ?_
  · intro z hz
    have h : z.1 < z.2 := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1, z.2, h.ne, rfl⟩
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb he
    have hij : i < j := (Finset.mem_filter.mp ha).2
    have hkl : k < l := (Finset.mem_filter.mp hb).2
    have hs := congrArg support (mul_left_cancel he)
    rw [support_swap hij.ne, support_swap hkl.ne] at hs
    have hi : i = k ∨ i = l := by
      have hm : i ∈ ({i,j} : Finset (Fin n)) := by simp
      rwa [hs, Finset.mem_insert, Finset.mem_singleton] at hm
    have hk : k = i ∨ k = j := by
      have hm : k ∈ ({k,l} : Finset (Fin n)) := by simp
      rwa [← hs, Finset.mem_insert, Finset.mem_singleton] at hm
    have hj : j = k ∨ j = l := by
      have hm : j ∈ ({i,j} : Finset (Fin n)) := by simp
      rwa [hs, Finset.mem_insert, Finset.mem_singleton] at hm
    exact Prod.ext (by omega : i = k) (by omega : j = l)
  · intro t ht
    obtain ⟨i, j, hij, rfl⟩ := (Finset.mem_filter.mp ht).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i,j), Finset.mem_filter.mpr ⟨by simp [U], h⟩, rfl⟩
    · exact ⟨(j,i), Finset.mem_filter.mpr ⟨by simp [U], h⟩, by simpa only [Prod.fst, Prod.snd] using congrArg (s * ·) (swap_comm j i)⟩

theorem OMA.solution : type_of% @OMA.S_mo_117562_c2.main := by
  classical
  have leftAdj (n : ℕ) (g s t : Equiv.Perm (Fin n)) :
      (transpositionGraph n).Adj (g * s) (g * t) ↔ (transpositionGraph n).Adj s t := by
    change (∃ i j : Fin n, i ≠ j ∧ g * t = (g * s) * Equiv.swap i j) ↔ _
    constructor
    · rintro ⟨i, j, hij, h⟩
      exact ⟨i, j, hij, mul_left_cancel (by simpa only [mul_assoc] using h)⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, hij, (mul_assoc _ _ _).symm⟩
  have signAdj (n : ℕ) (s t : Equiv.Perm (Fin n))
      (h : (transpositionGraph n).Adj s t) : Equiv.Perm.sign t = -Equiv.Perm.sign s := by
    obtain ⟨i, j, hij, rfl⟩ := h
    simp [Equiv.Perm.sign_swap hij]
  refine ⟨degree_count, leftAdj, signAdj, ?_, ?_, fun _ => graph_dist, ?_, ?_⟩
  · rintro n s t u ⟨hst, htu, hus⟩
    have hs := signAdj n u s hus
    rw [signAdj n t u htu, signAdj n s t hst, neg_neg] at hs
    have hh := congrArg (fun z : ℤˣ => (z : ℤ)) hs
    simp at hh
    have hn := Units.ne_zero (Equiv.Perm.sign s)
    omega
  · intro n
    exact { preconnected := fun s t => ⟨(upper_walk s t).choose⟩, nonempty := ⟨1⟩ }
  · intro n hn
    have x : Fin n := ⟨0, by omega⟩
    constructor
    · intro s t
      rw [graph_dist]
      letI : Nonempty (Cycles (s⁻¹ * t)) := ⟨cycleClass _ x⟩
      exact Nat.sub_le_sub_left (Nat.card_pos (α := Cycles (s⁻¹ * t))) n
    · by_cases h : 2 ≤ n
      · refine ⟨1, finRotate n, ?_⟩
        rw [graph_dist, inv_one, one_mul]
        have hm (y : Fin n) : finRotate n y ≠ y := by
          have hy : y ∈ (finRotate n).support := by rw [support_finRotate_of_le h]; simp
          exact mem_support.mp hy
        haveI : Subsingleton (Cycles (finRotate n)) := ⟨fun a b =>
          Quotient.inductionOn₂ a b (fun i j => (class_eq _ _ _).2
            ((isCycle_finRotate_of_le h).exists_zpow_eq (hm i) (hm j)))⟩
        rw [numCycles, Nat.card_of_subsingleton (cycleClass _ x)]
      · have hn' : n = 1 := by omega
        subst n
        exact ⟨1, 1, by simp⟩
  · intro n hn
    have h := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 2) (by omega)
    have h₁ := Nat.factorial_le (show 2 ≤ n - 2 by omega)
    have h₂ := Nat.choose_pos (n := n) (k := 2) (by omega)
    norm_num at h h₁
    have hh := Nat.mul_le_mul_left (n.choose 2 * 2) h₁
    rw [h] at hh
    omega
