import OMAReductions.R_mo_406469_R1

/-!
# Total walk weight identity for `mo-406469` (`R1.H2`)

Proves by structural induction on remaining steps `r` that `(totals N kinetic r t p visited marbles).1`
equals the sum of `sufWeight` over all self-avoiding continuations of length `r` from `(p, visited)`.
Specializing to `t = 0`, `p = (0, 0)`, `visited = {(0, 0)}`, `marbles = ∅` yields `H2`.
-/

-- Step mo-406469.R1.H2: hypothesis H2 of reduction mo-406469.R1
-- Credit: @Matrikzin

open scoped BigOperators
open OMA.S_mo_406469

private lemma displacement_injective : Function.Injective displacement := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [displacement] at h ⊢

private lemma position_zero {n : ℕ} (w : Fin n → Fin 4) : position w 0 = (0, 0) := by
  simp [position]; rfl

private lemma position_succ {n : ℕ} (w : Fin n → Fin 4) {t : ℕ} (ht : t < n) :
    position w (t + 1) = position w t + displacement (w ⟨t, ht⟩) := by
  unfold position
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin n => j.val < t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert]
  · rw [add_comm]
  · simp

private lemma position_cons_succ {r : ℕ} (j : Fin 4) (u : Fin r → Fin 4) (s : ℕ) :
    position (Fin.cons j u) (s + 1) = displacement j + position u s := by
  unfold position
  have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => i.val < s + 1) =
      insert (0 : Fin (r + 1))
        ((Finset.univ.filter (fun i : Fin r => i.val < s)).image Fin.succ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hi
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ k =>
        refine Or.inr ⟨k, ?_, rfl⟩
        simpa using hi
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · simp
      · simpa using hk
  rw [hfilt, Finset.sum_insert]
  · rw [Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    simp [Fin.cons_zero, Fin.cons_succ]
  · simp

private def sufPos {r : ℕ} (p : Point) (u : Fin r → Fin 4) (s : ℕ) : Point :=
  p + position u s

private lemma sufPos_zero {r : ℕ} (p : Point) (u : Fin r → Fin 4) : sufPos p u 0 = p := by
  simp [sufPos, position_zero]

private lemma sufPos_cons_succ {r : ℕ} (p : Point) (j : Fin 4) (u : Fin r → Fin 4) (s : ℕ) :
    sufPos p (Fin.cons j u) (s + 1) = sufPos (p + displacement j) u s := by
  simp only [sufPos, position_cons_succ, add_assoc]

private def sufSeen {r : ℕ} (p : Point) (visited : Finset Point) (u : Fin r → Fin 4) (s : ℕ) :
    Finset Point :=
  visited ∪ (Finset.range (s + 1)).image (sufPos p u)

private lemma sufSeen_zero {r : ℕ} (p : Point) (visited : Finset Point) (hp : p ∈ visited)
    (u : Fin r → Fin 4) : sufSeen p visited u 0 = visited := by
  ext x
  simp only [sufSeen, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (hx | ⟨k, hk, rfl⟩)
    · exact hx
    · have hk0 : k = 0 := by omega
      subst hk0
      rwa [sufPos_zero]
  · exact Or.inl

private lemma sufSeen_cons_succ {r : ℕ} (p : Point) (visited : Finset Point) (hp : p ∈ visited)
    (j : Fin 4) (u : Fin r → Fin 4) (s : ℕ) :
    sufSeen p visited (Fin.cons j u) (s + 1) =
      sufSeen (p + displacement j) (insert (p + displacement j) visited) u s := by
  ext x
  simp only [sufSeen, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inr hx)
    · cases k with
      | zero =>
        rw [sufPos_zero]
        exact Or.inl (Or.inr hp)
      | succ k' =>
        rw [sufPos_cons_succ]
        exact Or.inr ⟨k', by omega, rfl⟩
  · rintro ((rfl | hx) | ⟨k, hk, rfl⟩)
    · refine Or.inr ⟨1, by omega, ?_⟩
      rw [sufPos_cons_succ, sufPos_zero]
    · exact Or.inl hx
    · refine Or.inr ⟨k + 1, by omega, ?_⟩
      rw [sufPos_cons_succ]

private noncomputable def validSuffixes (r : ℕ) (p : Point) (visited : Finset Point) :
    Finset (Fin r → Fin 4) := by
  classical
  exact Finset.univ.filter fun u =>
    (∀ s : Fin r, sufPos p u (s.val + 1) ∉ visited) ∧
    Function.Injective fun s : Fin r => sufPos p u (s.val + 1)

private def sufWeight {r : ℕ} (kinetic : Bool) (p : Point) (visited : Finset Point)
    (u : Fin r → Fin 4) : ℚ :=
  ∏ s ∈ Finset.range r, stepWeight kinetic (options (sufPos p u s) (sufSeen p visited u s))

private lemma sufWeight_cons {r : ℕ} (kinetic : Bool) (p : Point) (visited : Finset Point)
    (hp : p ∈ visited) (j : Fin 4) (u : Fin r → Fin 4) :
    sufWeight kinetic p visited (Fin.cons j u) =
      stepWeight kinetic (options p visited) *
        sufWeight kinetic (p + displacement j) (insert (p + displacement j) visited) u := by
  unfold sufWeight
  rw [Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  · rw [sufPos_zero, sufSeen_zero p visited hp]
  · apply Finset.prod_congr rfl
    intro s _
    rw [sufPos_cons_succ, sufSeen_cons_succ p visited hp]

private lemma mem_options_iff (p : Point) (visited : Finset Point) (v : Point) :
    v ∈ options p visited ↔ ∃ j : Fin 4, p + displacement j = v ∧ v ∉ visited := by
  simp only [options, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, rfl⟩, hv⟩
    exact ⟨j, rfl, hv⟩
  · rintro ⟨j, rfl, hv⟩
    exact ⟨⟨j, rfl⟩, hv⟩

private lemma validSuffixes_succ_mem {r : ℕ} (p : Point) (visited : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) :
    Fin.cons j u ∈ validSuffixes (r + 1) p visited ↔
      p + displacement j ∈ options p visited ∧
      u ∈ validSuffixes r (p + displacement j) (insert (p + displacement j) visited) := by
  classical
  simp only [validSuffixes, Finset.mem_filter, Finset.mem_univ, true_and, mem_options_iff]
  constructor
  · rintro ⟨havoid, hinj⟩
    have h0 : p + displacement j ∉ visited := by
      have := havoid 0
      simpa [sufPos_cons_succ, sufPos_zero] using this
    refine ⟨⟨j, rfl, h0⟩, ?_, ?_⟩
    · intro s hmem
      rcases Finset.mem_insert.mp hmem with heq | hvis
      · have hEq : sufPos p (Fin.cons j u) (s.succ.val + 1) = sufPos p (Fin.cons j u) (0 + 1) := by
          simpa [sufPos_cons_succ, sufPos_zero] using heq
        exact Fin.succ_ne_zero s (hinj hEq)
      · have := havoid s.succ
        rw [show s.succ.val + 1 = (s.val + 1) + 1 from rfl, sufPos_cons_succ] at this
        exact this hvis
    · intro s₁ s₂ heq
      have hEq : sufPos p (Fin.cons j u) (s₁.succ.val + 1) =
          sufPos p (Fin.cons j u) (s₂.succ.val + 1) := by
        simpa [sufPos_cons_succ] using heq
      exact Fin.succ_injective _ (hinj hEq)
  · rintro ⟨⟨j', hj', hnot⟩, havoid, hinj⟩
    have h0 : p + displacement j ∉ visited := hnot
    refine ⟨?_, ?_⟩
    · intro s
      cases s using Fin.cases with
      | zero => simpa [sufPos_cons_succ, sufPos_zero] using h0
      | succ k =>
        have hk := havoid k
        rw [Finset.mem_insert, not_or] at hk
        simpa [sufPos_cons_succ] using hk.2
    · intro s₁ s₂ heq
      cases s₁ using Fin.cases with
      | zero =>
        cases s₂ using Fin.cases with
        | zero => rfl
        | succ k₂ =>
          exfalso
          have hk := havoid k₂
          rw [Finset.mem_insert, not_or] at hk
          have heq' : p + displacement j = sufPos (p + displacement j) u (k₂.val + 1) := by
            simpa [sufPos_cons_succ, sufPos_zero] using heq
          exact hk.1 heq'.symm
      | succ k₁ =>
        cases s₂ using Fin.cases with
        | zero =>
          exfalso
          have hk := havoid k₁
          rw [Finset.mem_insert, not_or] at hk
          have heq' : sufPos (p + displacement j) u (k₁.val + 1) = p + displacement j := by
            simpa [sufPos_cons_succ, sufPos_zero] using heq
          exact hk.1 heq'
        | succ k₂ =>
          congr 1
          apply hinj
          simpa [sufPos_cons_succ] using heq

private lemma totals_fst_eq (N : ℕ) (kinetic : Bool) :
    ∀ (r t : ℕ) (p : Point) (visited marbles : Finset Point), p ∈ visited →
      (totals N kinetic r t p visited marbles).1 =
        ∑ u ∈ validSuffixes r p visited, sufWeight kinetic p visited u
  | 0, t, p, visited, marbles, _ => by
    classical
    have hval : validSuffixes 0 p visited = {Fin.elim0} := by
      ext u
      simp only [validSuffixes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [totals, hval, sufWeight]
  | r + 1, t, p, visited, marbles, hp => by
    classical
    rw [totals, Prod.fst_sum]
    have hstep : ∀ v ∈ options p visited,
        (stepWeight kinetic (options p visited) *
          (totals N kinetic r (t + 1) v (insert v visited)
            (if N ∣ t + 1 then insert v marbles else marbles)).1) =
        ∑ u ∈ validSuffixes r v (insert v visited),
          stepWeight kinetic (options p visited) * sufWeight kinetic v (insert v visited) u := by
      intro v _
      rw [totals_fst_eq N kinetic r (t + 1) v (insert v visited) _ (Finset.mem_insert_self v visited),
        Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep]
    let optDirs : Finset (Fin 4) := Finset.univ.filter fun j => p + displacement j ∉ visited
    have hopt_img : options p visited = optDirs.image (fun j => p + displacement j) := by
      ext v
      simp only [mem_options_iff, Finset.mem_image, optDirs, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨j, rfl, hv⟩; exact ⟨j, hv, rfl⟩
      · rintro ⟨j, hv, rfl⟩; exact ⟨j, rfl, hv⟩
    have hinj_disp : Function.Injective (fun j : Fin 4 => p + displacement j) := by
      intro a b h
      exact displacement_injective (add_left_cancel h)
    rw [hopt_img, Finset.sum_image (fun _ _ _ _ h => hinj_disp h)]
    have hbi : validSuffixes (r + 1) p visited =
        optDirs.biUnion (fun j =>
          (validSuffixes r (p + displacement j) (insert (p + displacement j) visited)).image
            (Fin.cons j)) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_image, optDirs, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hu
        have hu' : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
        rw [← hu'] at hu
        have ⟨hopt, htail⟩ := (validSuffixes_succ_mem p visited (u 0) (Fin.tail u)).mp hu
        have hnot : p + displacement (u 0) ∉ visited :=
          (Finset.mem_sdiff.mp hopt).2
        exact ⟨u 0, hnot, Fin.tail u, htail, hu'⟩
      · rintro ⟨j, hj, u', hu', rfl⟩
        apply (validSuffixes_succ_mem p visited j u').mpr
        refine ⟨(mem_options_iff p visited _).mpr ⟨j, rfl, hj⟩, hu'⟩
    rw [hbi, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => by
        have := congrArg Fin.tail h
        simpa using this)]
      apply Finset.sum_congr rfl
      intro u _
      rw [← hopt_img]
      exact (sufWeight_cons kinetic p visited hp j u).symm
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨u₂, _, heq⟩
      have h0 := congrArg (fun f : Fin (r + 1) → Fin 4 => f 0) heq
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

private lemma origin_add (p : Point) : (0, 0) + p = p := by
  ext <;> simp

private lemma validSuffixes_eq_completedWalks (n : ℕ) :
    validSuffixes n (0, 0) {(0, 0)} = completedWalks n := by
  classical
  ext w
  simp only [validSuffixes, completedWalks, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, sufPos, origin_add]
  constructor
  · rintro ⟨h0, hinj⟩ t₁ t₂ heq
    cases t₁ using Fin.cases with
    | zero =>
      cases t₂ using Fin.cases with
      | zero => rfl
      | succ k₂ =>
        exfalso
        exact h0 k₂ (by simpa [position_zero] using heq.symm)
    | succ k₁ =>
      cases t₂ using Fin.cases with
      | zero =>
        exfalso
        exact h0 k₁ (by simpa [position_zero] using heq)
      | succ k₂ =>
        congr 1
        exact hinj (by simpa using heq)
  · intro hinj
    refine ⟨?_, ?_⟩
    · intro s hs
      have hEq : position w s.succ.val = position w (0 : Fin (n + 1)).val := by
        simpa [position_zero] using hs
      exact Fin.succ_ne_zero s (hinj hEq)
    · intro s₁ s₂ heq
      exact Fin.succ_injective _ (hinj (by simpa using heq))

private lemma sufSeen_origin {n : ℕ} (w : Fin n → Fin 4) (s : ℕ) :
    sufSeen (0, 0) {(0, 0)} w s = seen w s := by
  ext x
  simp only [sufSeen, seen, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, sufPos, origin_add]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨0, Nat.succ_pos s, position_zero w⟩
    · exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact Or.inr ⟨k, hk, rfl⟩

private lemma sufWeight_origin {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4) :
    sufWeight kinetic (0, 0) {(0, 0)} w = walkWeight kinetic w := by
  unfold sufWeight walkWeight
  apply Finset.prod_congr rfl
  intro s _
  rw [sufSeen_origin]
  simp [sufPos, origin_add]

theorem OMA.solution : OMA.R_mo_406469_R1.H2 := by
  intro N K _ _ kinetic
  dsimp only
  rw [totals_fst_eq N kinetic (N * K) 0 (0, 0) {(0, 0)} ∅ (Finset.mem_singleton_self _),
    validSuffixes_eq_completedWalks]
  apply Finset.sum_congr rfl
  intro w _
  exact sufWeight_origin kinetic w
