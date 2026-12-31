import OMAStatements.S_mo_366788_c2

namespace OMA_MO366788_C2_Proof

open OMA.S_mo_366788_c2

private def genPerm (N : ℕ) (t : Gen N) : Equiv.Perm (Fin N) :=
  blockPerm t.1.1 t.1.2.1 t.1.2.2 t.2

private def cycPerm {N : ℕ} (i : ℕ) (hi : i + 1 < N) : Equiv.Perm (Fin N) :=
  blockPerm i (N - 1 - i) 1 (by omega)

private lemma blockPerm_apply_val {N i j k : ℕ} (h : i + j + k = N) (x : Fin N) :
    (blockPerm i j k h x).val =
      if x.val < i then x.val
      else if x.val < i + j then x.val + k
      else x.val - j := by
  change (if h1 : x.val < i then x
    else if h2 : x.val < i + j then ⟨x.val + k, by omega⟩
    else ⟨x.val - j, by omega⟩).val = _
  split_ifs <;> rfl

private lemma blockPerm_inv_apply_val {N i j k : ℕ} (h : i + j + k = N) (x : Fin N) :
    ((blockPerm i j k h)⁻¹ x).val =
      if x.val < i then x.val
      else if x.val < i + k then x.val + j
      else x.val - k := by
  change (if h1 : x.val < i then x
    else if h2 : x.val < i + k then ⟨x.val + j, by omega⟩
    else ⟨x.val - k, by omega⟩).val = _
  split_ifs <;> rfl

private lemma blockPerm_eq_one_of_zero {N i j k : ℕ} (h : i + j + k = N) (hz : j = 0 ∨ k = 0) :
    blockPerm i j k h = 1 := by
  ext x
  have hx := x.isLt
  rw [blockPerm_apply_val]
  simp only [Equiv.Perm.one_apply]
  split_ifs <;> omega

private lemma cycPerm_pow_apply_val {N i : ℕ} (hi : i + 1 < N) :
    ∀ (k : ℕ), k ≤ N - i → ∀ x : Fin N,
      (((cycPerm i hi) ^ k) x).val =
        if x.val < i then x.val
        else if x.val + k < N then x.val + k
        else x.val + k - (N - i) := by
  intro k
  induction k with
  | zero =>
    intro _ x
    have hx := x.isLt
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero]
    split_ifs <;> omega
  | succ k ih =>
    intro hk x
    have hx := x.isLt
    have hih := ih (by omega) x
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (blockPerm i (N - 1 - i) 1 (by omega) ((cycPerm i hi ^ k) x)).val = _
    rw [blockPerm_apply_val, hih]
    split_ifs <;> omega

private lemma blockPerm_eq_cycPerm_pow {N i j k : ℕ} (h : i + j + k = N) (hi : i + 1 < N) :
    blockPerm i j k h = (cycPerm i hi) ^ k := by
  ext x
  have hx := x.isLt
  rw [blockPerm_apply_val, cycPerm_pow_apply_val hi k (by omega) x]
  split_ifs <;> omega

private lemma lift_cycWord {N i : ℕ} (hi : i + 1 < N) :
    FreeGroup.lift (genPerm N) (cycWord N i hi) = cycPerm i hi :=
  FreeGroup.lift_apply_of

private lemma lift_adjWord {N i : ℕ} (hi : i + 1 < N) :
    FreeGroup.lift (genPerm N) (adjWord N i hi) = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  ext x
  have hx := x.isLt
  unfold adjWord
  split_ifs with h2
  · rw [map_mul, map_inv, lift_cycWord, lift_cycWord, Equiv.Perm.mul_apply,
      cycPerm, cycPerm, blockPerm_apply_val, blockPerm_inv_apply_val]
    simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff]
    split_ifs <;> omega
  · rw [lift_cycWord, cycPerm, blockPerm_apply_val]
    simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff]
    split_ifs <;> omega

private lemma swap_braid_cube {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) ^ 3 = 1 := by
  ext x
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases h1 : x = a
  · subst h1
    rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_right]
  · by_cases h2 : x = b
    · subst h2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · by_cases h3 : x = c
      · subst h3
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [Equiv.swap_apply_def, h1, h2, h3]

private lemma swap_mul_comm_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = a
  · subst h1
    rw [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · by_cases h2 : x = b
    · subst h2
      rw [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac had]
    · by_cases h3 : x = c
      · subst h3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
          Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left]
      · by_cases h4 : x = d
        · subst h4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_def, h1, h2, h3, h4]

private lemma eval_rels (N : ℕ) :
    ∀ r ∈ rels N, FreeGroup.lift (genPerm N) r = 1 := by
  intro r hr
  rcases hr with
    ⟨i, j, k, h, hz, rfl⟩ |
    ⟨i, j, k, h, hi, rfl⟩ |
    ⟨i, hi, rfl⟩ |
    ⟨i, hi, hi', rfl⟩ |
    ⟨i, m, hi, hm, him, rfl⟩
  · change blockPerm i j k h = 1
    exact blockPerm_eq_one_of_zero h hz
  · rw [map_mul, map_inv, map_pow, lift_cycWord]
    change blockPerm i j k h * ((cycPerm i hi) ^ k)⁻¹ = 1
    rw [blockPerm_eq_cycPerm_pow h hi, mul_inv_cancel]
  · rw [map_pow, lift_adjWord, pow_two, Equiv.swap_mul_self]
  · rw [map_pow, map_mul, lift_adjWord, lift_adjWord]
    exact swap_braid_cube
      (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega)
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, lift_adjWord, lift_adjWord]
    have hcomm :
        Equiv.swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, hi⟩ * Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩ =
          Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩ * Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ :=
      swap_mul_comm_of_disjoint
        (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)
    rw [hcomm, mul_assoc (Equiv.swap (⟨m, by omega⟩ : Fin N) ⟨m + 1, hm⟩),
      mul_inv_cancel, mul_one, mul_inv_cancel]

private def evalHom (N : ℕ) : PresentedGroup (rels N) →* Equiv.Perm (Fin N) :=
  PresentedGroup.toGroup (eval_rels N)

private lemma evalHom_of (N i j k : ℕ) (h : i + j + k = N) :
    evalHom N (PresentedGroup.of ⟨(i, j, k), h⟩) = blockPerm i j k h :=
  PresentedGroup.toGroup.of (eval_rels N)

private def cycG (N i : ℕ) (hi : i + 1 < N) : PresentedGroup (rels N) :=
  PresentedGroup.mk (rels N) (cycWord N i hi)

private def adjG (N i : ℕ) (hi : i + 1 < N) : PresentedGroup (rels N) :=
  PresentedGroup.mk (rels N) (adjWord N i hi)

private lemma evalHom_mk (N : ℕ) (w : FreeGroup (Gen N)) :
    evalHom N (PresentedGroup.mk (rels N) w) = FreeGroup.lift (genPerm N) w := rfl

private lemma evalHom_adjG (N i : ℕ) (hi : i + 1 < N) :
    evalHom N (adjG N i hi) = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  rw [adjG, evalHom_mk, lift_adjWord]

private lemma of_eq_one_of_zero {N i j k : ℕ} (h : i + j + k = N) (hz : j = 0 ∨ k = 0) :
    PresentedGroup.of (rels := rels N) ⟨(i, j, k), h⟩ = 1 :=
  PresentedGroup.one_of_mem (Or.inl ⟨i, j, k, h, hz, rfl⟩)

private lemma of_eq_cycG_pow {N i j k : ℕ} (h : i + j + k = N) (hi : i + 1 < N) :
    PresentedGroup.of (rels := rels N) ⟨(i, j, k), h⟩ = (cycG N i hi) ^ k := by
  have hrel := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels N)
    (Or.inr (Or.inl ⟨i, j, k, h, hi, rfl⟩))
  simpa [PresentedGroup.of, genWord, cycG, map_pow] using hrel

private lemma adjG_mul_self (N i : ℕ) (hi : i + 1 < N) :
    adjG N i hi * adjG N i hi = 1 := by
  have hsq : (adjG N i hi) ^ 2 = 1 := by
    have hrel := PresentedGroup.one_of_mem (rels := rels N)
      (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
    simpa [adjG, map_pow] using hrel
  simpa [pow_two] using hsq

private lemma adjG_inv (N i : ℕ) (hi : i + 1 < N) :
    (adjG N i hi)⁻¹ = adjG N i hi :=
  inv_eq_of_mul_eq_one_right (adjG_mul_self N i hi)

private lemma adjG_braid (N i : ℕ) (hi : i + 1 < N) (hi' : i + 2 < N) :
    adjG N (i + 1) hi' * adjG N i hi * adjG N (i + 1) hi' =
      adjG N i hi * adjG N (i + 1) hi' * adjG N i hi := by
  set a := adjG N i hi
  set b := adjG N (i + 1) hi'
  have ha : a * a = 1 := adjG_mul_self N i hi
  have hb : b * b = 1 := adjG_mul_self N (i + 1) hi'
  have h3 : (a * b) ^ 3 = 1 := by
    have hrel := PresentedGroup.one_of_mem (rels := rels N)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, hi', rfl⟩))))
    simpa [a, b, adjG, map_pow, map_mul] using hrel
  have h1 : a * (b * (a * (b * (a * b)))) = 1 := by
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using h3
  calc b * a * b
      = 1 * (b * (a * b)) := by simp only [one_mul, mul_assoc]
    _ = a * (b * (a * (b * (a * b)))) * (b * (a * b)) := by rw [h1]
    _ = a * (b * (a * (b * (a * ((b * b) * (a * b)))))) := by simp only [mul_assoc]
    _ = a * (b * (a * (b * ((a * a) * b)))) := by rw [hb, one_mul]; simp only [mul_assoc]
    _ = a * (b * (a * (b * b))) := by rw [ha, one_mul]
    _ = a * b * a := by rw [hb, mul_one, ← mul_assoc]

private lemma adjG_comm (N i m : ℕ) (hi : i + 1 < N) (hm : m + 1 < N) (him : i + 2 ≤ m) :
    adjG N i hi * adjG N m hm = adjG N m hm * adjG N i hi := by
  have hrel := PresentedGroup.one_of_mem (rels := rels N)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, m, hi, hm, him, rfl⟩))))
  have h1 : adjG N i hi * adjG N m hm * (adjG N i hi)⁻¹ * (adjG N m hm)⁻¹ = 1 := by
    simpa [adjG, map_mul, map_inv] using hrel
  calc adjG N i hi * adjG N m hm
      = (adjG N i hi * adjG N m hm * (adjG N i hi)⁻¹ * (adjG N m hm)⁻¹) *
          adjG N m hm * adjG N i hi := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = adjG N m hm * adjG N i hi := by rw [h1, one_mul]

private lemma cycG_eq_adjG_of_ge (N i : ℕ) (hi : i + 1 < N) (h2 : ¬ i + 2 < N) :
    cycG N i hi = adjG N i hi := by
  simp [adjG, cycG, adjWord, h2]

private lemma cycG_eq_adjG_mul (N i : ℕ) (hi : i + 1 < N) (h2 : i + 2 < N) :
    cycG N i hi = adjG N i hi * cycG N (i + 1) h2 := by
  have hdef : adjG N i hi = cycG N i hi * (cycG N (i + 1) h2)⁻¹ := by
    simp [adjG, cycG, adjWord, h2, map_mul, map_inv]
  rw [hdef, mul_assoc, inv_mul_cancel, mul_one]

private def adjSet (N : ℕ) : Set (PresentedGroup (rels N)) :=
  { g | ∃ (i : ℕ) (hi : i + 1 < N), g = adjG N i hi }

private lemma cycG_mem_closure (N : ℕ) :
    ∀ (d i : ℕ) (hi : i + 1 < N), N - i = d → cycG N i hi ∈ Subgroup.closure (adjSet N) := by
  intro d
  induction d with
  | zero =>
    intro i hi hd
    omega
  | succ d ih =>
    intro i hi hd
    by_cases h2 : i + 2 < N
    · rw [cycG_eq_adjG_mul N i hi h2]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨i, hi, rfl⟩)
        (ih (i + 1) h2 (by omega))
    · rw [cycG_eq_adjG_of_ge N i hi h2]
      exact Subgroup.subset_closure ⟨i, hi, rfl⟩

private lemma mem_closure_adjSet (N : ℕ) (x : PresentedGroup (rels N)) :
    x ∈ Subgroup.closure (adjSet N) := by
  refine PresentedGroup.generated_by (rels N) (Subgroup.closure (adjSet N)) ?_ x
  rintro ⟨⟨i, j, k⟩, h⟩
  dsimp only at h
  by_cases hz : j = 0 ∨ k = 0
  · rw [of_eq_one_of_zero h hz]
    exact one_mem _
  · have hi : i + 1 < N := by omega
    rw [of_eq_cycG_pow h hi]
    exact Subgroup.pow_mem _ (cycG_mem_closure N (N - i) i hi rfl) k

private lemma mem_of_right_mul_adjG (N : ℕ) (S : Set (PresentedGroup (rels N)))
    (h1 : (1 : PresentedGroup (rels N)) ∈ S)
    (hmul : ∀ g ∈ S, ∀ (i : ℕ) (hi : i + 1 < N), g * adjG N i hi ∈ S) :
    ∀ x : PresentedGroup (rels N), x ∈ S := by
  have hact : ∀ x ∈ Subgroup.closure (adjSet N),
      (∀ g ∈ S, g * x ∈ S) ∧ (∀ g ∈ S, g * x⁻¹ ∈ S) := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun x _ => (∀ g ∈ S, g * x ∈ S) ∧ (∀ g ∈ S, g * x⁻¹ ∈ S))
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i, hi, rfl⟩
      refine ⟨fun g hg => hmul g hg i hi, fun g hg => ?_⟩
      rw [adjG_inv]
      exact hmul g hg i hi
    · exact ⟨fun g hg => by simpa using hg, fun g hg => by simpa using hg⟩
    · intro y z _ _ hy hz
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · rw [← mul_assoc]
        exact hz.1 _ (hy.1 g hg)
      · rw [mul_inv_rev, ← mul_assoc]
        exact hy.2 _ (hz.2 g hg)
    · intro y _ hy
      exact ⟨hy.2, fun g hg => by simpa using hy.1 g hg⟩
  intro x
  have h := (hact x (mem_closure_adjSet N x)).1 1 h1
  simpa using h

private lemma swap_conj_eq {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = a
  · subst h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab,
      Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases h2 : x = b
    · subst h2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac hab]
    · by_cases h3 : x = c
      · subst h3
        rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_def, h1, h2, h3]

private lemma adjSwap_mem_evalHom_range (N : ℕ) (a b : Fin N) (h : b.val = a.val + 1) :
    Equiv.swap a b ∈ (evalHom N).range := by
  have hi : a.val + 1 < N := by omega
  have hmem : Equiv.swap (⟨a.val, by omega⟩ : Fin N) ⟨a.val + 1, hi⟩ ∈ (evalHom N).range :=
    ⟨adjG N a.val hi, evalHom_adjG N a.val hi⟩
  have ha : (⟨a.val, by omega⟩ : Fin N) = a := Fin.ext rfl
  have hb : (⟨a.val + 1, hi⟩ : Fin N) = b := Fin.ext h.symm
  rwa [ha, hb] at hmem

private lemma swap_mem_evalHom_range_of_le (N : ℕ) :
    ∀ (d : ℕ) (a b : Fin N), a.val ≤ b.val → b.val - a.val = d →
      Equiv.swap a b ∈ (evalHom N).range := by
  intro d
  induction d with
  | zero =>
    intro a b hab hd
    have hEq : a = b := Fin.ext (by omega)
    rw [hEq, Equiv.swap_self]
    exact one_mem _
  | succ d ih =>
    intro a b hab hd
    cases d with
    | zero =>
      exact adjSwap_mem_evalHom_range N a b (by omega)
    | succ d =>
      let c : Fin N := ⟨b.val - 1, by omega⟩
      have hab' : a ≠ b := by intro h; rw [Fin.ext_iff] at h; omega
      have hac' : a ≠ c := by intro h; rw [Fin.ext_iff] at h; dsimp [c] at h; omega
      have hbc' : b ≠ c := by intro h; rw [Fin.ext_iff] at h; dsimp [c] at h; omega
      rw [swap_conj_eq hab' hac' hbc']
      have hcb : Equiv.swap c b ∈ (evalHom N).range :=
        adjSwap_mem_evalHom_range N c b (by dsimp [c]; omega)
      have hac : Equiv.swap a c ∈ (evalHom N).range :=
        ih a c (by dsimp [c]; omega) (by dsimp [c]; omega)
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hcb hac) hcb

private lemma evalHom_surjective (N : ℕ) : Function.Surjective (evalHom N) := by
  intro π
  suffices h : π ∈ (evalHom N).range from h
  refine π.swap_induction_on (one_mem _) ?_
  intro σ x y _ hσ
  have hxy : Equiv.swap x y ∈ (evalHom N).range := by
    by_cases hle : x.val ≤ y.val
    · exact swap_mem_evalHom_range_of_le N (y.val - x.val) x y hle rfl
    · rw [Equiv.swap_comm]
      exact swap_mem_evalHom_range_of_le N (x.val - y.val) y x (by omega) rfl
  exact Subgroup.mul_mem _ hxy hσ

private def descSeg (N : ℕ) : (a b : ℕ) → a < N → PresentedGroup (rels N)
  | 0, _, _ => 1
  | a + 1, b, ha =>
    if b ≤ a then adjG N a ha * descSeg N a b (by omega)
    else 1

private lemma descSeg_of_le (N : ℕ) :
    ∀ (a b : ℕ) (ha : a < N), a ≤ b → descSeg N a b ha = 1 := by
  intro a b ha hab
  cases a with
  | zero => rfl
  | succ a =>
    have hnot : ¬ b ≤ a := by omega
    simp [descSeg, hnot]

private lemma descSeg_split (N : ℕ) :
    ∀ (a c b : ℕ) (ha : a < N) (_hbc : b ≤ c) (hca : c ≤ a),
      descSeg N a b ha = descSeg N a c ha * descSeg N c b (by omega) := by
  intro a
  induction a with
  | zero =>
    intro c b ha hbc hca
    have hc : c = 0 := by omega
    subst hc
    simp [descSeg]
  | succ a ih =>
    intro c b ha hbc hca
    by_cases hca' : c = a + 1
    · subst hca'
      rw [descSeg_of_le N (a + 1) (a + 1) ha le_rfl, one_mul]
    · have hle : c ≤ a := by omega
      have hble : b ≤ a := by omega
      simp only [descSeg, hle, hble, ite_true]
      rw [mul_assoc, ih c b (by omega) hbc hle]

private lemma descSeg_succ_bottom (N : ℕ) (a b : ℕ) (ha : a < N) (hba : b < a) :
    descSeg N a b ha = descSeg N a (b + 1) ha * adjG N b (by omega) := by
  rw [descSeg_split N a (b + 1) b ha (by omega) (by omega)]
  have hstep : descSeg N (b + 1) b (by omega) = adjG N b (by omega) := by
    simp [descSeg, descSeg_of_le N b b (by omega) le_rfl]
  rw [hstep]

private lemma descSeg_mul_adjG_of_lt (N : ℕ) :
    ∀ (a b : ℕ) (ha : a < N) (i : ℕ) (hi : i + 1 < N), i + 1 < b →
      descSeg N a b ha * adjG N i hi = adjG N i hi * descSeg N a b ha := by
  intro a
  induction a with
  | zero =>
    intro b ha i hi _
    simp [descSeg]
  | succ a ih =>
    intro b ha i hi hib
    by_cases hba : b ≤ a
    · simp only [descSeg, hba, ite_true]
      rw [mul_assoc, ih b (by omega) i hi hib, ← mul_assoc,
        ← adjG_comm N i a hi ha (by omega), mul_assoc]
    · simp [descSeg, hba]

private lemma descSeg_mul_adjG_of_top_lt (N : ℕ) :
    ∀ (a b : ℕ) (ha : a < N) (i : ℕ) (hi : i + 1 < N), a < i →
      descSeg N a b ha * adjG N i hi = adjG N i hi * descSeg N a b ha := by
  intro a
  induction a with
  | zero =>
    intro b ha i hi _
    simp [descSeg]
  | succ a ih =>
    intro b ha i hi hai
    by_cases hba : b ≤ a
    · simp only [descSeg, hba, ite_true]
      rw [mul_assoc, ih b (by omega) i hi (by omega), ← mul_assoc,
        adjG_comm N a i ha hi (by omega), mul_assoc]
    · simp [descSeg, hba]

private lemma descSeg_mul_adjG_of_gt (N m j k : ℕ) (hm : m < N) (hjk : j ≤ k) (hkm : k + 2 ≤ m) :
    descSeg N m j hm * adjG N (k + 1) (by omega) = adjG N k (by omega) * descSeg N m j hm := by
  have hs1 : descSeg N m j hm =
      descSeg N m (k + 2) hm * descSeg N (k + 2) j (by omega) :=
    descSeg_split N m (k + 2) j hm (by omega) hkm
  have hs2 : descSeg N (k + 2) j (by omega) =
      descSeg N (k + 2) k (by omega) * descSeg N k j (by omega) :=
    descSeg_split N (k + 2) k j (by omega) hjk (by omega)
  have hpair : descSeg N (k + 2) k (by omega) =
      adjG N (k + 1) (by omega) * adjG N k (by omega) := by
    have hk0 : descSeg N k k (by omega) = 1 := descSeg_of_le N k k (by omega) le_rfl
    simp [descSeg, hk0]
  have hright : descSeg N k j (by omega) * adjG N (k + 1) (by omega) =
      adjG N (k + 1) (by omega) * descSeg N k j (by omega) :=
    descSeg_mul_adjG_of_top_lt N k j (by omega) (k + 1) (by omega) (by omega)
  have hleft : descSeg N m (k + 2) hm * adjG N k (by omega) =
      adjG N k (by omega) * descSeg N m (k + 2) hm :=
    descSeg_mul_adjG_of_lt N m (k + 2) hm k (by omega) (by omega)
  have hbraid : adjG N (k + 1) (by omega) * adjG N k (by omega) * adjG N (k + 1) (by omega) =
      adjG N k (by omega) * adjG N (k + 1) (by omega) * adjG N k (by omega) :=
    adjG_braid N k (by omega) (by omega)
  calc descSeg N m j hm * adjG N (k + 1) (by omega)
      = descSeg N m (k + 2) hm *
          ((adjG N (k + 1) (by omega) * adjG N k (by omega)) *
            (descSeg N k j (by omega) * adjG N (k + 1) (by omega))) := by
        rw [hs1, hs2, hpair]; simp only [mul_assoc]
    _ = descSeg N m (k + 2) hm *
          ((adjG N (k + 1) (by omega) * adjG N k (by omega) * adjG N (k + 1) (by omega)) *
            descSeg N k j (by omega)) := by
        rw [hright]; simp only [mul_assoc]
    _ = (descSeg N m (k + 2) hm * adjG N k (by omega)) *
          ((adjG N (k + 1) (by omega) * adjG N k (by omega)) * descSeg N k j (by omega)) := by
        rw [hbraid]; simp only [mul_assoc]
    _ = adjG N k (by omega) * descSeg N m j hm := by
        rw [hleft, hs1, hs2, hpair]; simp only [mul_assoc]

private def NFType : ℕ → Type
  | 0 => Unit
  | m + 1 => NFType m × Fin (m + 1)

private instance nfFintype : (m : ℕ) → Fintype (NFType m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => @instFintypeProd (NFType m) (Fin (m + 1)) (nfFintype m) inferInstance

private lemma card_nfType : ∀ m : ℕ, Fintype.card (NFType m) = m.factorial
  | 0 => rfl
  | m + 1 => by
    change Fintype.card (NFType m × Fin (m + 1)) = (m + 1).factorial
    rw [Fintype.card_prod, Fintype.card_fin, card_nfType m, Nat.factorial_succ, mul_comm]

private def nfEval (N : ℕ) : (m : ℕ) → m ≤ N → NFType m → PresentedGroup (rels N)
  | 0, _, _ => 1
  | m + 1, hm, (p, j) => nfEval N m (by omega) p * descSeg N m j.val (by omega)

private lemma one_mem_range_nfEval (N : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N), ∃ p : NFType m, nfEval N m hm p = 1 := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨(), rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, hp⟩ := ih (by omega)
    refine ⟨(p, ⟨m, Nat.lt_succ_self m⟩), ?_⟩
    simp [nfEval, hp, descSeg_of_le N m m (by omega) le_rfl]

private lemma nfEval_mul_adjG (N : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N) (p : NFType m) (i : ℕ) (hi : i + 1 < m),
      ∃ q : NFType m, nfEval N m hm p * adjG N i (by omega) = nfEval N m hm q := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ hi
    omega
  | succ m ih =>
    intro hm ⟨p, j⟩ i hi
    have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    by_cases h1 : i + 1 < j.val
    · obtain ⟨q, hq⟩ := ih (by omega) p i (by omega)
      refine ⟨(q, j), ?_⟩
      simp only [nfEval, mul_assoc]
      rw [descSeg_mul_adjG_of_lt N m j.val (by omega) i (by omega) h1, ← mul_assoc, hq]
    · by_cases h2 : i + 1 = j.val
      · refine ⟨(p, ⟨i, by omega⟩), ?_⟩
        simp only [nfEval, mul_assoc]
        rw [← h2, ← descSeg_succ_bottom N m i (by omega) (by omega)]
      · by_cases h3 : i = j.val
        · refine ⟨(p, ⟨i + 1, by omega⟩), ?_⟩
          simp only [nfEval, mul_assoc]
          rw [← h3, descSeg_succ_bottom N m i (by omega) (by omega),
            mul_assoc, adjG_mul_self, mul_one]
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          obtain ⟨q, hq⟩ := ih (by omega) p k (by omega)
          refine ⟨(q, j), ?_⟩
          simp only [nfEval, mul_assoc]
          rw [descSeg_mul_adjG_of_gt N m j.val k (by omega) (by omega) (by omega),
            ← mul_assoc, hq]

private lemma nfEval_surjective (N : ℕ) : Function.Surjective (nfEval N N le_rfl) := by
  intro x
  refine mem_of_right_mul_adjG N (Set.range (nfEval N N le_rfl)) ?_ ?_ x
  · exact one_mem_range_nfEval N N le_rfl
  · rintro g ⟨p, rfl⟩ i hi
    obtain ⟨q, hq⟩ := nfEval_mul_adjG N N le_rfl p i hi
    exact ⟨q, hq.symm⟩

private lemma evalHom_bijective (N : ℕ) : Function.Bijective (evalHom N) := by
  have hsurjNF : Function.Surjective (nfEval N N le_rfl) := nfEval_surjective N
  have : Finite (PresentedGroup (rels N)) := Finite.of_surjective _ hsurjNF
  let : Fintype (PresentedGroup (rels N)) := Fintype.ofFinite _
  have hle1 : Fintype.card (PresentedGroup (rels N)) ≤ Fintype.card (NFType N) :=
    Fintype.card_le_of_surjective _ hsurjNF
  have hsurjEval : Function.Surjective (evalHom N) := evalHom_surjective N
  have hle2 : Fintype.card (Equiv.Perm (Fin N)) ≤ Fintype.card (PresentedGroup (rels N)) :=
    Fintype.card_le_of_surjective _ hsurjEval
  have hcard_nf : Fintype.card (NFType N) = N.factorial := card_nfType N
  have hcard_perm : Fintype.card (Equiv.Perm (Fin N)) = N.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hcard_eq : Fintype.card (PresentedGroup (rels N)) = Fintype.card (Equiv.Perm (Fin N)) :=
    le_antisymm (hle1.trans (by rw [hcard_nf, hcard_perm])) hle2
  exact (Fintype.bijective_iff_surjective_and_card (evalHom N)).mpr ⟨hsurjEval, hcard_eq⟩

private noncomputable def mainEquiv (N : ℕ) :
    PresentedGroup (rels N) ≃* Equiv.Perm (Fin N) :=
  MulEquiv.ofBijective (evalHom N) (evalHom_bijective N)

end OMA_MO366788_C2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_366788_c2.main := by
  intro N
  refine ⟨OMA_MO366788_C2_Proof.mainEquiv N, ?_⟩
  intro i j k h
  exact OMA_MO366788_C2_Proof.evalHom_of N i j k h
