import OMAStatements.S_mo_411862_c2

/-!
# Proof of the dimension formula for `Inv_r(n)` (`mo-411862-c2`)

We prove `dim Inv_r(n) = sum_{i=0}^n C(r - 1, i)` for all `r >= 1`, `n >= 2` over any
characteristic-zero field `K`, together with `dim Inv_r(0) = 1`, `dim Inv_r(1) = r - 1`,
and the parent ring identity.

1. **Lower bound.** For every strictly increasing odd-length tuple `tup = (a_0, b_1, c_1,
   ..., b_k, c_k)` in `Fin r` with `tup.length <= n` or (`tup.length = n + 1` and
   `a_0 = 0`), define `bCoeff a_0 pairs w` deterministically matching `{a_0, t}^* (b_1 |
   c_1) {c_1, t}^* ...` with sign `(-1)^{#c_j chosen}`.
   - Summing over head substitutions `m in Fin r` cancels `m = b_1` against `m = c_1` and
     keeps `m = a_0`, so `(shiftWordLin (bPoly)) u = bCoeff u`.
   - Erasing any `t = Fin.last r` preserves `bCoeff`, so the `j`-th `t`-degree layer
     satisfies `t ш bLayer (n - 1) (j - 1) = j * bLayer n j` for `j >= 1`, placing
     `shiftDiff (bPoly)` in `properShuffleSubspace K r`.
   - Selecting `pivotWord tup n = a_0^{n - 2k} b_1 c_1 ... b_k c_k` (for `|tup| <= n`)
     or `b_1 c_1 ... b_k c_k` (for `|tup| = n + 1`), support containment forces linear
     independence in decreasing order of `tup.length`.
   - Bijection with `{I : Finset (Fin (r - 1)) | I.card <= n}` gives the count
     `sum_{i=0}^n C(r - 1, i)`.

2. **Upper bound.** Using the unshuffle coproduct `unshuf`, every Lie element
   `L = ad_L(u) (ad_R(v) ([x_b, t]))` is primitive and pairs to zero with all proper
   shuffles. Evaluating `t -> sum_m x_m` yields a functional `S` vanishing on `Inv_r(n)`.
   - Define `freeWords r n` as `{0^n}` together with all words `b_1 < ... < b_m < c^{n-m}`
     in `{1, ..., r - 1}` (`|freeWords r n| = sum_{i=0}^n C(r - 1, i)`).
   - If `Q` in `Inv_r(n)` vanishes on `freeWords r n`, then for every non-free ordered
     word `z` we split `z = u ++ [a, b] ++ v` with `a < b` and `(u = [] /\ a = 0) \/
     u.getLast = a`, and pair `Q` against `substT (ad_L(u) (ad_R(v) ([x_b, t])))`.
     Its unique ordered term `<=_{lex} z` is `-z`, so reverse-lex induction gives `Q = 0`.
-/

namespace MO411862C2Proof

open OMA.S_mo_411862_c2

private abbrev NCP (K : Type*) [Semiring K] (α : Type*) := List α →₀ K

section BasicOps

variable {K : Type*} {α : Type*}

private noncomputable def concatWord [Semiring K] [DecidableEq α]
    (u : List α) : NCP K α →ₗ[K] NCP K α :=
  Finsupp.lmapDomain K K (u ++ ·)

private noncomputable def ncMul [Semiring K] [DecidableEq α]
    (f g : NCP K α) : NCP K α :=
  f.sum fun u a => a • concatWord u g

private noncomputable def ncBracket [Ring K] [DecidableEq α]
    (f g : NCP K α) : NCP K α :=
  ncMul f g - ncMul g f

private noncomputable def ncPair [Semiring K] (f g : NCP K α) : K :=
  f.sum fun w a => a * g w

private lemma ncMul_single_left [Semiring K] [DecidableEq α]
    (u : List α) (a : K) (g : NCP K α) :
    ncMul (Finsupp.single u a) g = a • concatWord u g := by
  unfold ncMul
  rw [Finsupp.sum_single_index]
  simp

private lemma ncMul_single [Semiring K] [DecidableEq α]
    (u v : List α) (a b : K) :
    ncMul (Finsupp.single u a) (Finsupp.single v b) = Finsupp.single (u ++ v) (a * b) := by
  rw [ncMul_single_left]
  simp [concatWord, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]

private lemma ncMul_add_left [Semiring K] [DecidableEq α] (f₁ f₂ g : NCP K α) :
    ncMul (f₁ + f₂) g = ncMul f₁ g + ncMul f₂ g := by
  unfold ncMul
  rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_smul]

private lemma ncMul_add_right [Semiring K] [DecidableEq α] (f g₁ g₂ : NCP K α) :
    ncMul f (g₁ + g₂) = ncMul f g₁ + ncMul f g₂ := by
  unfold ncMul
  simp [Finsupp.sum_add, map_add, smul_add]

private lemma ncMul_sub_left [Ring K] [DecidableEq α] (f₁ f₂ g : NCP K α) :
    ncMul (f₁ - f₂) g = ncMul f₁ g - ncMul f₂ g := by
  unfold ncMul
  rw [Finsupp.sum_sub_index]
  · intros; simp [sub_smul]

private lemma ncMul_sub_right [Ring K] [DecidableEq α] (f g₁ g₂ : NCP K α) :
    ncMul f (g₁ - g₂) = ncMul f g₁ - ncMul f g₂ := by
  unfold ncMul
  simp [Finsupp.sum_sub, map_sub, smul_sub]

private lemma ncMul_zero_left [Semiring K] [DecidableEq α] (g : NCP K α) :
    ncMul (0 : NCP K α) g = 0 := by simp [ncMul]

private lemma ncMul_zero_right [Semiring K] [DecidableEq α] (f : NCP K α) :
    ncMul f (0 : NCP K α) = 0 := by simp [ncMul]

private lemma ncMul_assoc [Semiring K] [DecidableEq α] (f g h : NCP K α) :
    ncMul (ncMul f g) h = ncMul f (ncMul g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ncMul_zero_left]
  | add f₁ f₂ h₁ h₂ => simp [ncMul_add_left, h₁, h₂]
  | single u a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [ncMul_zero_left, ncMul_zero_right]
    | add g₁ g₂ h₁ h₂ => simp [ncMul_add_left, ncMul_add_right, h₁, h₂]
    | single v b =>
      induction h using Finsupp.induction_linear with
      | zero => simp [ncMul_zero_right]
      | add h₁ h₂ ih₁ ih₂ => simp [ncMul_add_right, ih₁, ih₂]
      | single w c =>
        rw [ncMul_single, ncMul_single, ncMul_single, ncMul_single, List.append_assoc, mul_assoc]

private lemma ncMul_sum_right [Semiring K] [DecidableEq α] {ι : Type*}
    (s : Finset ι) (f : NCP K α) (g : ι → NCP K α) :
    ncMul f (∑ i ∈ s, g i) = ∑ i ∈ s, ncMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ncMul_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, ncMul_add_right, ih]

private lemma ncMul_apply [CommSemiring K] [DecidableEq α]
    (f g : NCP K α) (w : List α) :
    ncMul f g w = ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ncMul_zero_left]
  | add f₁ f₂ h₁ h₂ =>
    simp [ncMul_add_left, h₁, h₂, add_mul, Finset.sum_add_distrib]
  | single u a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [ncMul_zero_right]
    | add g₁ g₂ h₁ h₂ =>
      simp [ncMul_add_right, h₁, h₂, mul_add, Finset.sum_add_distrib]
    | single v b =>
      rw [ncMul_single, Finsupp.single_apply]
      by_cases h : u ++ v = w
      · subst h
        rw [if_pos rfl]
        have hi_mem : u.length ∈ Finset.range ((u ++ v).length + 1) := by simp
        rw [Finset.sum_eq_single u.length]
        · simp
        · intro i hi hne
          have h1 : (u ++ v).take i ≠ u := by
            intro heq; have hl := congrArg List.length heq; simp at hl hi; omega
          simp [Finsupp.single_eq_of_ne h1]
        · intro hnot; exact (hnot hi_mem).elim
      · rw [if_neg h]; symm
        apply Finset.sum_eq_zero; intro i _
        by_cases h1 : w.take i = u
        · have h2 : w.drop i ≠ v := by
            intro heq; apply h; rw [← h1, ← heq, List.take_append_drop]
          simp [Finsupp.single_eq_of_ne h2]
        · simp [Finsupp.single_eq_of_ne h1]

private lemma ncMul_single_letter_left_apply [CommSemiring K] [DecidableEq α]
    (x : α) (f : NCP K α) (w : List α) :
    ncMul (Finsupp.single [x] (1 : K)) f w =
      match w with
      | [] => 0
      | y :: ys => if x = y then f ys else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => cases w <;> simp [ncMul_zero_right]
  | add f₁ f₂ h₁ h₂ =>
    rw [ncMul_add_right, Finsupp.add_apply, h₁, h₂]
    cases w with
    | nil => simp
    | cons y ys => by_cases h : x = y <;> simp [h]
  | single v b =>
    rw [ncMul_single, one_mul, Finsupp.single_apply]
    cases w with
    | nil => simp
    | cons y ys =>
      by_cases h : x = y
      · subst h; simp [Finsupp.single_apply]
      · simp [h]

private lemma ncMul_single_letter_right_apply [CommSemiring K] [DecidableEq α]
    (f : NCP K α) (x : α) (w : List α) :
    ncMul f (Finsupp.single [x] (1 : K)) w =
      match w.reverse with
      | [] => 0
      | y :: ys => if y = x then f ys.reverse else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => cases w.reverse <;> simp [ncMul_zero_left]
  | add f₁ f₂ h₁ h₂ =>
    rw [ncMul_add_left, Finsupp.add_apply, h₁, h₂]
    cases w.reverse with
    | nil => simp
    | cons y ys => by_cases h : y = x <;> simp [h]
  | single u a =>
    rw [ncMul_single, mul_one, Finsupp.single_apply]
    cases hr : w.reverse with
    | nil =>
      have hw : w = [] := List.reverse_eq_nil_iff.mp hr
      subst hw; simp
    | cons y ys =>
      have hw : w = ys.reverse ++ [y] := by
        have := congrArg List.reverse hr; simpa using this
      rw [hw]
      by_cases hy : y = x
      · subst hy; simp [Finsupp.single_apply]
      · simp only [if_neg hy]
        have hne : u ++ [x] ≠ ys.reverse ++ [y] := by
          intro h; have := congrArg List.getLast? h; simp at this; exact hy this.symm
        exact if_neg hne

private lemma ncPair_single_left [Semiring K] (w : List α) (a : K) (g : NCP K α) :
    ncPair (Finsupp.single w a) g = a * g w := by simp [ncPair]

private lemma ncPair_add_left [Semiring K] (f₁ f₂ g : NCP K α) :
    ncPair (f₁ + f₂) g = ncPair f₁ g + ncPair f₂ g := by
  unfold ncPair; rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_mul]

private lemma ncPair_sub_left [Ring K] (f₁ f₂ g : NCP K α) :
    ncPair (f₁ - f₂) g = ncPair f₁ g - ncPair f₂ g := by
  unfold ncPair; rw [Finsupp.sum_sub_index]
  · intros; simp [sub_mul]

private lemma ncPair_smul_left [Semiring K] (c : K) (f g : NCP K α) :
    ncPair (c • f) g = c * ncPair f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ncPair]
  | add f₁ f₂ h₁ h₂ => simp [smul_add, ncPair_add_left, h₁, h₂, mul_add]
  | single w a =>
    rw [Finsupp.smul_single, smul_eq_mul, ncPair_single_left, ncPair_single_left, mul_assoc]

private lemma ncPair_zero_left [Semiring K] (g : NCP K α) :
    ncPair (0 : NCP K α) g = 0 := by simp [ncPair]

private lemma ncPair_list_sum_left [Semiring K] (l : List (NCP K α)) (g : NCP K α) :
    ncPair l.sum g = (l.map fun f => ncPair f g).sum := by
  induction l with
  | nil => simp [ncPair_zero_left]
  | cons a l ih => simp [ncPair_add_left, ih]

private lemma ncPair_shufflePoly [Semiring K] [DecidableEq α]
    (u v : List α) (g : NCP K α) :
    ncPair (shufflePoly K u v) g = ((shuffleList u v).map fun w => g w).sum := by
  unfold shufflePoly
  rw [ncPair_list_sum_left, List.map_map]
  simp [Function.comp_def, ncPair_single_left]

private lemma list_map_sum_eq_sum_count [CommSemiring K] [DecidableEq α]
    (l : List α) (f : α → K) :
    (l.map f).sum = ∑ x ∈ l.toFinset, (l.count x : K) * f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.toFinset_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.add_sum_erase l.toFinset (fun x => ((a :: l).count x : K) * f x) ha]
      rw [← Finset.add_sum_erase l.toFinset (fun x => (l.count x : K) * f x) ha]
      have heq : ∑ x ∈ l.toFinset.erase a, ((a :: l).count x : K) * f x =
          ∑ x ∈ l.toFinset.erase a, (l.count x : K) * f x := by
        apply Finset.sum_congr rfl; intro x hx
        rw [List.count_cons_of_ne (Finset.mem_erase.mp hx).1.symm]
      rw [heq, List.count_cons_self]; push_cast; ring
    · rw [Finset.sum_insert ha]
      have hcnt : l.count a = 0 := List.count_eq_zero.mpr (by simpa using ha)
      have heq : ∑ x ∈ l.toFinset, ((a :: l).count x : K) * f x =
          ∑ x ∈ l.toFinset, (l.count x : K) * f x := by
        apply Finset.sum_congr rfl; intro x hx
        rw [List.count_cons_of_ne (fun h => ha (by subst h; exact hx))]
      rw [heq, List.count_cons_self, hcnt]; simp

private lemma ncPair_eq_zero_of_support_disjoint [Semiring K] (f g : NCP K α)
    (h : ∀ w ∈ f.support, g w = 0) : ncPair f g = 0 := by
  unfold ncPair Finsupp.sum
  apply Finset.sum_eq_zero; intro w hw; simp [h w hw]

private lemma ncPair_sum_of_support_subset [Semiring K] [DecidableEq α]
    (s : Finset (List α)) (f g : NCP K α) (h : f.support ⊆ s) :
    ncPair f g = ∑ w ∈ s, f w * g w := by
  unfold ncPair Finsupp.sum
  exact Finset.sum_subset h fun w _ hw => by simp [Finsupp.notMem_support_iff.mp hw]

end BasicOps

section UnshuffleAndPrimitivity

variable {K : Type*} {α : Type*}

/-- All unshufflings (with multiplicity) of a word into a pair of subsequences. -/
private def unshuf : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: w =>
    (unshuf w).map (fun p => (a :: p.1, p.2)) ++
      (unshuf w).map (fun p => (p.1, a :: p.2))

private lemma count_unshuf_nil_nil [DecidableEq α] (w : List α) :
    (unshuf w).count ([], []) = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [unshuf]
  | cons c w =>
    simp [unshuf]
    have h1 : ((unshuf w).map fun p => (c :: p.1, p.2)).count ([], []) = 0 := by
      rw [List.count_eq_zero]; simp
    have h2 : ((unshuf w).map fun p => (p.1, c :: p.2)).count ([], []) = 0 := by
      rw [List.count_eq_zero]; simp
    simp [h1, h2]

private lemma count_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) {f : α → β} (hf : Function.Injective f) (a : α) :
    (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = a
    · subst h; simp
    · simp [h, hf.ne h]

private lemma count_map_inj_prod {α : Type*} [DecidableEq α]
    (l : List (List α × List α)) {f : List α × List α → List α × List α}
    (hf : Function.Injective f) (a : List α × List α) :
    (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = a
    · subst h; simp
    · have hb1 : (x == a) = false := by simp [h]
      have hb2 : (f x == f a) = false := by simp [hf.ne h]
      rw [hb1, hb2]

private lemma mapDomain_cons_apply {K : Type*} [Semiring K] {α : Type*} [DecidableEq α]
    (a : α) (f : NCP K α) (u : List α) :
    f.mapDomain (a :: ·) u =
      match u with
      | [] => 0
      | x :: xs => if a = x then f xs else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => cases u <;> simp
  | add f₁ f₂ h₁ h₂ =>
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, h₁, h₂]
    cases u with
    | nil => simp
    | cons x xs => dsimp only; split_ifs <;> simp
  | single v b =>
    rw [Finsupp.mapDomain_single]
    cases u with
    | nil => simp
    | cons x xs =>
      by_cases hax : a = x
      · subst hax; simp [Finsupp.single_apply]
      · simp [hax]

private lemma count_shuffleList_nil_right [DecidableEq α] (u w : List α) :
    (shuffleList u []).count w = (unshuf w).count (u, []) := by
  induction w generalizing u with
  | nil => cases u <;> simp [shuffleList, unshuf]
  | cons c w ih =>
    cases u with
    | nil =>
      simp only [shuffleList, count_unshuf_nil_nil]
      simp
    | cons a u =>
      simp only [shuffleList, unshuf, List.count_append]
      have h2 : ((unshuf w).map fun p => (p.1, c :: p.2)).count (a :: u, []) = 0 := by
        rw [List.count_eq_zero]; simp
      rw [h2, add_zero]
      have h1 : ((unshuf w).map fun p => (c :: p.1, p.2)).count (a :: u, []) =
          if c = a then (unshuf w).count (u, []) else 0 := by
        by_cases hca : c = a
        · subst hca; rw [if_pos rfl]
          have hinj : Function.Injective (fun p : List α × List α => (c :: p.1, p.2)) := by
            intro p q h; cases p; cases q; simpa using h
          exact count_map_inj_prod (unshuf w) hinj (u, [])
        · rw [if_neg hca, List.count_eq_zero]
          intro hmem; rcases List.mem_map.mp hmem with ⟨p, _, hp⟩
          simp at hp; exact hca hp.1.1
      rw [h1]
      have hsh : [a :: u].count (c :: w) = if c = a then [u].count w else 0 := by
        by_cases hca : c = a
        · subst hca; simp [List.count_singleton]
        · rw [if_neg hca, List.count_singleton]; simp [Ne.symm hca]
      rw [hsh, ← ih u]
      have hsu : shuffleList u [] = [u] := by cases u <;> simp [shuffleList]
      rw [hsu]

private lemma count_shuffleList_eq_count_unshuf [DecidableEq α] (u v w : List α) :
    (shuffleList u v).count w = (unshuf w).count (u, v) := by
  induction w generalizing u v with
  | nil =>
    cases u with
    | nil => cases v <;> simp [shuffleList, unshuf]
    | cons a u =>
      cases v with
      | nil => simp [shuffleList, unshuf]
      | cons b v =>
        simp only [shuffleList, unshuf, List.count_append, List.count_singleton]
        have h1 : ((shuffleList u (b :: v)).map (a :: ·)).count [] = 0 := by
          rw [List.count_eq_zero]; simp
        have h2 : ((shuffleList (a :: u) v).map (b :: ·)).count [] = 0 := by
          rw [List.count_eq_zero]; simp
        simp [h1, h2]
  | cons c w ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [shuffleList, count_unshuf_nil_nil]
      | cons b v =>
        simp only [shuffleList, unshuf, List.count_append]
        have h1 : ((unshuf w).map fun p => (c :: p.1, p.2)).count ([], b :: v) = 0 := by
          rw [List.count_eq_zero]; simp
        rw [h1, zero_add]
        have h2 : ((unshuf w).map fun p => (p.1, c :: p.2)).count ([], b :: v) =
            if c = b then (unshuf w).count ([], v) else 0 := by
          by_cases hcb : c = b
          · subst hcb; rw [if_pos rfl]
            have hinj : Function.Injective (fun p : List α × List α => (p.1, c :: p.2)) := by
              intro p q h; cases p; cases q; simpa using h
            exact count_map_inj_prod (unshuf w) hinj ([], v)
          · rw [if_neg hcb, List.count_eq_zero]
            intro hmem; rcases List.mem_map.mp hmem with ⟨p, _, hp⟩
            simp at hp; exact hcb hp.2.1
        rw [h2, ← ih [] v]
        by_cases hcb : c = b
        · subst hcb; simp [shuffleList, List.count_cons]
        · rw [if_neg hcb]
          simp [shuffleList, List.count_cons]
          exact fun h => absurd h.symm hcb
    | cons a u =>
      cases v with
      | nil => exact count_shuffleList_nil_right (a :: u) (c :: w)
      | cons b v =>
        simp only [shuffleList, unshuf, List.count_append]
        have hL : ((shuffleList u (b :: v)).map (a :: ·)).count (c :: w) =
            if c = a then (shuffleList u (b :: v)).count w else 0 := by
          by_cases hca : c = a
          · subst hca; rw [if_pos rfl]
            convert count_map_inj (shuffleList u (b :: v)) (f := (c :: ·)) (fun _ _ h => by simpa using h) w
          · rw [if_neg hca, List.count_eq_zero]
            intro hmem; rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
            simp at hx; exact hca hx.1.symm
        have hR : ((shuffleList (a :: u) v).map (b :: ·)).count (c :: w) =
            if c = b then (shuffleList (a :: u) v).count w else 0 := by
          by_cases hcb : c = b
          · subst hcb; rw [if_pos rfl]
            convert count_map_inj (shuffleList (a :: u) v) (f := (c :: ·)) (fun _ _ h => by simpa using h) w
          · rw [if_neg hcb, List.count_eq_zero]
            intro hmem; rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
            simp at hx; exact hcb hx.1.symm
        have rL : ((unshuf w).map fun p => (c :: p.1, p.2)).count (a :: u, b :: v) =
            if c = a then (unshuf w).count (u, b :: v) else 0 := by
          by_cases hca : c = a
          · subst hca; rw [if_pos rfl]
            have hinj : Function.Injective (fun p : List α × List α => (c :: p.1, p.2)) := by
              intro p q h; cases p; cases q; simpa using h
            exact count_map_inj_prod (unshuf w) hinj (u, b :: v)
          · rw [if_neg hca, List.count_eq_zero]
            intro hmem; rcases List.mem_map.mp hmem with ⟨p, _, hp⟩
            simp at hp; exact hca hp.1.1
        have rR : ((unshuf w).map fun p => (p.1, c :: p.2)).count (a :: u, b :: v) =
            if c = b then (unshuf w).count (a :: u, v) else 0 := by
          by_cases hcb : c = b
          · subst hcb; rw [if_pos rfl]
            have hinj : Function.Injective (fun p : List α × List α => (p.1, c :: p.2)) := by
              intro p q h; cases p; cases q; simpa using h
            exact count_map_inj_prod (unshuf w) hinj (a :: u, v)
          · rw [if_neg hcb, List.count_eq_zero]
            intro hmem; rcases List.mem_map.mp hmem with ⟨p, _, hp⟩
            simp at hp; exact hcb hp.2.1
        rw [hL, hR, rL, rR, ih u (b :: v), ih (a :: u) v]

private noncomputable def unshufCoeff [CommSemiring K] [DecidableEq α]
    (u v : List α) (f : NCP K α) : K :=
  f.sum fun w a => a * ((unshuf w).count (u, v) : K)

private lemma unshufCoeff_single [CommSemiring K] [DecidableEq α]
    (u v w : List α) (a : K) :
    unshufCoeff u v (Finsupp.single w a) = a * ((unshuf w).count (u, v) : K) := by
  simp [unshufCoeff]

private lemma unshufCoeff_add [CommSemiring K] [DecidableEq α]
    (u v : List α) (f g : NCP K α) :
    unshufCoeff u v (f + g) = unshufCoeff u v f + unshufCoeff u v g := by
  unfold unshufCoeff; rw [Finsupp.sum_add_index'] <;> intros <;> simp [add_mul]

private lemma unshufCoeff_sub [CommRing K] [DecidableEq α]
    (u v : List α) (f g : NCP K α) :
    unshufCoeff u v (f - g) = unshufCoeff u v f - unshufCoeff u v g := by
  unfold unshufCoeff; rw [Finsupp.sum_sub_index] <;> intros <;> simp [sub_mul]

private lemma unshufCoeff_zero [CommSemiring K] [DecidableEq α] (u v : List α) :
    unshufCoeff u v (0 : NCP K α) = 0 := by simp [unshufCoeff]

private lemma unshufCoeff_nil_nil [CommSemiring K] [DecidableEq α] (f : NCP K α) :
    unshufCoeff [] [] f = f [] := by
  induction f using Finsupp.induction_linear with
  | zero => simp [unshufCoeff_zero]
  | add f₁ f₂ h₁ h₂ => simp [unshufCoeff_add, h₁, h₂]
  | single w a =>
    rw [unshufCoeff_single, count_unshuf_nil_nil, Finsupp.single_apply]
    by_cases h : w = [] <;> simp [h]

private lemma ncPair_shufflePoly_eq_unshufCoeff [CommSemiring K] [DecidableEq α]
    (u v : List α) (g : NCP K α) :
    ncPair (shufflePoly K u v) g = unshufCoeff u v g := by
  rw [ncPair_shufflePoly, list_map_sum_eq_sum_count]
  unfold unshufCoeff Finsupp.sum
  rw [← Finset.sum_subset (s₁ := (shuffleList u v).toFinset ∩ g.support)
    (s₂ := (shuffleList u v).toFinset)]
  · rw [← Finset.sum_subset (s₁ := (shuffleList u v).toFinset ∩ g.support)
      (s₂ := g.support)]
    · apply Finset.sum_congr rfl; intro w _
      dsimp only
      have hc : (List.count w (shuffleList u v) : K) = (List.count (u, v) (unshuf w) : K) := by
        congr 1; convert count_shuffleList_eq_count_unshuf u v w
      rw [mul_comm (g w)]; convert congrArg (· * g w) hc
    · exact Finset.inter_subset_right
    · intro w hw hnot
      have hnm : w ∉ (shuffleList u v).toFinset := fun h => hnot (Finset.mem_inter.mpr ⟨h, hw⟩)
      have h0 : (unshuf w).count (u, v) = 0 := by
        rw [← count_shuffleList_eq_count_unshuf, List.count_eq_zero]; simpa using hnm
      simp [h0]
  · exact Finset.inter_subset_left
  · intro w hw hnot
    simp [Finsupp.notMem_support_iff.mp fun h => hnot (Finset.mem_inter.mpr ⟨hw, h⟩)]

private lemma unshuf_append (w₁ w₂ : List α) :
    unshuf (w₁ ++ w₂) =
      (unshuf w₁).flatMap fun p =>
        (unshuf w₂).map fun q => (p.1 ++ q.1, p.2 ++ q.2) := by
  induction w₁ with
  | nil => simp [unshuf]
  | cons a w₁ ih =>
    simp only [List.cons_append, unshuf, ih, List.map_flatMap, List.flatMap_append,
      List.flatMap_map, List.map_map, Function.comp_def]

private lemma count_unshuf_append [DecidableEq α] (w₁ w₂ u v : List α) :
    (unshuf (w₁ ++ w₂)).count (u, v) =
      ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
        (unshuf w₁).count (u.take i, v.take j) *
          (unshuf w₂).count (u.drop i, v.drop j) := by
  rw [unshuf_append]
  have hcount : ∀ (l₁ l₂ : List (List α × List α)),
      (l₁.flatMap fun p => l₂.map fun q => (p.1 ++ q.1, p.2 ++ q.2)).count (u, v) =
        ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
          l₁.count (u.take i, v.take j) * l₂.count (u.drop i, v.drop j) := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons p l₁ ih =>
      simp only [List.flatMap_cons, List.count_append, ih]
      have hterm :
          (l₂.map fun q => (p.1 ++ q.1, p.2 ++ q.2)).count (u, v) =
            ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
              (if p = (u.take i, v.take j) then 1 else 0) * l₂.count (u.drop i, v.drop j) := by
        by_cases hpre : p.1 <+: u ∧ p.2 <+: v
        · rcases hpre with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
          have hi_mem : p.1.length ∈ Finset.range (u.length + 1) := by rw [← hr₁]; simp
          have hj_mem : p.2.length ∈ Finset.range (v.length + 1) := by rw [← hr₂]; simp
          rw [Finset.sum_eq_single p.1.length]
          · rw [Finset.sum_eq_single p.2.length]
            · have ht1 : u.take p.1.length = p.1 := by rw [← hr₁]; simp
              have ht2 : v.take p.2.length = p.2 := by rw [← hr₂]; simp
              have hd1 : u.drop p.1.length = r₁ := by rw [← hr₁]; simp
              have hd2 : v.drop p.2.length = r₂ := by rw [← hr₂]; simp
              rw [ht1, ht2, hd1, hd2, if_pos rfl, one_mul, hr₁.symm, hr₂.symm]
              clear hr₁ hr₂ ht1 ht2 hd1 hd2 hi_mem hj_mem
              exact count_map_inj_prod l₂ (f := fun q => (p.1 ++ q.1, p.2 ++ q.2))
                (fun q₁ q₂ h => by cases q₁; cases q₂; simpa using h) (r₁, r₂)
            · intro j hj hne
              have : p ≠ (u.take p.1.length, v.take j) := by
                intro heq; have hl := congrArg (fun x => x.2.length) heq; simp at hl hj; omega
              simp [this]
            · intro h; exact (h hj_mem).elim
          · intro i hi hne
            apply Finset.sum_eq_zero; intro j _
            have : p ≠ (u.take i, v.take j) := by
              intro heq; have hl := congrArg (fun x => x.1.length) heq; simp at hl hi; omega
            simp [this]
          · intro h; exact (h hi_mem).elim
        · have hlhs : (l₂.map fun q => (p.1 ++ q.1, p.2 ++ q.2)).count (u, v) = 0 := by
            rw [List.count_eq_zero]; intro hmem
            rcases List.mem_map.mp hmem with ⟨q, _, hq⟩
            simp at hq; exact hpre ⟨⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩⟩
          rw [hlhs]; symm
          apply Finset.sum_eq_zero; intro i _
          apply Finset.sum_eq_zero; intro j _
          have : p ≠ (u.take i, v.take j) := by
            intro heq; apply hpre; rw [heq]; exact ⟨List.take_prefix i u, List.take_prefix j v⟩
          simp [this]
      rw [hterm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [List.count_cons, ← add_mul, add_comm (if p = _ then 1 else 0)]
      by_cases hp : p = (u.take i, v.take j)
      · subst hp; simp
      · simp [hp, Ne.symm hp]
  exact hcount (unshuf w₁) (unshuf w₂)

private lemma unshufCoeff_ncMul [CommSemiring K] [DecidableEq α]
    (u v : List α) (f g : NCP K α) :
    unshufCoeff u v (ncMul f g) =
      ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
        unshufCoeff (u.take i) (v.take j) f * unshufCoeff (u.drop i) (v.drop j) g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ncMul_zero_left, unshufCoeff_zero]
  | add f₁ f₂ h₁ h₂ =>
    simp [ncMul_add_left, unshufCoeff_add, h₁, h₂, add_mul, Finset.sum_add_distrib]
  | single w₁ a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [ncMul_zero_right, unshufCoeff_zero]
    | add g₁ g₂ h₁ h₂ =>
      simp [ncMul_add_right, unshufCoeff_add, h₁, h₂, mul_add, Finset.sum_add_distrib]
    | single w₂ b =>
      rw [ncMul_single, unshufCoeff_single, count_unshuf_append]
      simp only [unshufCoeff_single, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring

private def IsPrim (K : Type*) [CommRing K] [DecidableEq α] (f : NCP K α) : Prop :=
  f [] = 0 ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → unshufCoeff u v f = 0

private lemma isPrim_single [CommRing K] [DecidableEq α] (x : α) (c : K) :
    IsPrim K (Finsupp.single [x] c) := by
  refine ⟨by simp, fun u v hu hv => ?_⟩
  rw [unshufCoeff_single]
  have h0 : (unshuf [x]).count (u, v) = 0 := by
    rw [List.count_eq_zero]; simp only [unshuf, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, h⟩ => hv h, fun ⟨h, _⟩ => hu h⟩
  simp [h0]

private lemma isPrim_ncBracket [CommRing K] [DecidableEq α] {f g : NCP K α}
    (hf : IsPrim K f) (hg : IsPrim K g) :
    IsPrim K (ncBracket f g) := by
  refine ⟨?_, fun u v hu hv => ?_⟩
  · unfold ncBracket; rw [Finsupp.sub_apply, ncMul_apply, ncMul_apply]; simp [hf.1, hg.1]
  · unfold ncBracket
    rw [unshufCoeff_sub, unshufCoeff_ncMul, unshufCoeff_ncMul]
    have hsplit : ∀ (p q : NCP K α), IsPrim K p → IsPrim K q →
        ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
          unshufCoeff (u.take i) (v.take j) p * unshufCoeff (u.drop i) (v.drop j) q =
          unshufCoeff [] v p * unshufCoeff u [] q +
            unshufCoeff u [] p * unshufCoeff [] v q := by
      intro p q hp hq
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
      have hterm : ∀ i ∈ Finset.range (u.length + 1), ∀ j ∈ Finset.range (v.length + 1),
          unshufCoeff (u.take i) (v.take j) p * unshufCoeff (u.drop i) (v.drop j) q =
            if i = 0 ∧ j = v.length then unshufCoeff [] v p * unshufCoeff u [] q
            else if i = u.length ∧ j = 0 then unshufCoeff u [] p * unshufCoeff [] v q
            else 0 := by
        intro i hi j hj
        have hiu : i ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hjv : j ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases h1 : i = 0 ∧ j = v.length
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · rw [if_neg h1]
          by_cases h2 : i = u.length ∧ j = 0
          · rcases h2 with ⟨rfl, rfl⟩; simp
          · rw [if_neg h2]
            by_cases hi0 : i = 0
            · subst hi0
              by_cases hj0 : j = 0
              · subst hj0; simp [unshufCoeff_nil_nil, hp.1]
              · have hjd : v.drop j ≠ [] := by
                  intro h; have := congrArg List.length h; simp at this
                  have : j ≠ v.length := fun he => h1 ⟨rfl, he⟩
                  omega
                simp [hq.2 u (v.drop j) hu hjd]
            · by_cases hiL : i = u.length
              · subst hiL
                by_cases hjL : j = v.length
                · subst hjL; simp [unshufCoeff_nil_nil, hq.1]
                · have hjt : v.take j ≠ [] := by
                    intro h; have := congrArg List.length h
                    rw [List.length_take, Nat.min_eq_left hjv] at this
                    simp at this; omega
                  have hut : u.take u.length ≠ [] := by simpa using hu
                  rw [hp.2 (u.take u.length) (v.take j) hut hjt, zero_mul]
              · have hut : u.take i ≠ [] := by
                  intro h; have := congrArg List.length h
                  rw [List.length_take, Nat.min_eq_left hiu] at this
                  simp at this; omega
                have hud : u.drop i ≠ [] := by
                  intro h; have := congrArg List.length h; simp at this; omega
                by_cases hj0 : j = 0
                · subst hj0; simp [hq.2 (u.drop i) v hud hv]
                · have hjt : v.take j ≠ [] := by
                    intro h; have := congrArg List.length h
                    rw [List.length_take, Nat.min_eq_left hjv] at this
                    simp at this; omega
                  simp [hp.2 (u.take i) (v.take j) hut hjt]
      calc ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
              unshufCoeff (u.take i) (v.take j) p * unshufCoeff (u.drop i) (v.drop j) q
          = ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
              (if i = 0 ∧ j = v.length then unshufCoeff [] v p * unshufCoeff u [] q
               else if i = u.length ∧ j = 0 then unshufCoeff u [] p * unshufCoeff [] v q
               else 0) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = ∑ i ∈ Finset.range (u.length + 1),
              ((if i = 0 then unshufCoeff [] v p * unshufCoeff u [] q else 0) +
               (if i = u.length then unshufCoeff u [] p * unshufCoeff [] v q else 0)) := by
            apply Finset.sum_congr rfl; intro i _
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos rfl, if_neg (show (0 : ℕ) ≠ u.length by omega), add_zero]
              rw [Finset.sum_eq_single v.length]
              · simp
              · intro j _ hne; simp [hne, show (0 : ℕ) ≠ u.length by omega]
              · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
            · by_cases hiL : i = u.length
              · subst hiL
                rw [if_neg hi0, if_pos rfl, zero_add]
                rw [Finset.sum_eq_single 0]
                · simp [hi0]
                · intro j _ hne; simp [hi0, hne]
                · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
              · simp [hi0, hiL]
        _ = unshufCoeff [] v p * unshufCoeff u [] q +
              unshufCoeff u [] p * unshufCoeff [] v q := by
            simp [Finset.sum_add_distrib]
    rw [hsplit f g hf hg, hsplit g f hg hf]
    ring

private lemma ncPair_properShuffle_eq_zero [CommRing K] {r : ℕ}
    {P : NCP K (Fin (r + 1))} (hP : P ∈ properShuffleSubspace K r)
    {L : NCP K (Fin (r + 1))} (hL : IsPrim K L) :
    ncPair P L = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    rw [ncPair_shufflePoly_eq_unshufCoeff]
    exact hL.2 u v hu hv
  · exact ncPair_zero_left L
  · intro x y _ _ hx hy; rw [ncPair_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [ncPair_smul_left, hx, mul_zero]

end UnshuffleAndPrimitivity

section UpperBound

variable {K : Type*}

private noncomputable def adL [Ring K] {α : Type*} [DecidableEq α]
    (u : List α) (f : NCP K α) : NCP K α :=
  u.foldr (fun x acc => ncBracket (Finsupp.single [x] 1) acc) f

private noncomputable def adR [Ring K] {α : Type*} [DecidableEq α]
    (v : List α) (f : NCP K α) : NCP K α :=
  v.foldl (fun acc x => ncBracket acc (Finsupp.single [x] 1)) f

private lemma adR_append_singleton [Ring K] {α : Type*} [DecidableEq α]
    (v : List α) (x : α) (f : NCP K α) :
    adR (v ++ [x]) f = ncBracket (adR v f) (Finsupp.single [x] 1) := by
  simp [adR]

private lemma isPrim_adL [CommRing K] {α : Type*} [DecidableEq α]
    (u : List α) {f : NCP K α} (hf : IsPrim K f) : IsPrim K (adL u f) := by
  induction u with
  | nil => exact hf
  | cons x u ih => exact isPrim_ncBracket (isPrim_single x 1) ih

private lemma isPrim_adR [CommRing K] {α : Type*} [DecidableEq α]
    (v : List α) {f : NCP K α} (hf : IsPrim K f) : IsPrim K (adR v f) := by
  induction v using List.reverseRecOn with
  | nil => exact hf
  | append_singleton v x ih =>
    rw [adR_append_singleton]; exact isPrim_ncBracket ih (isPrim_single x 1)

private lemma mem_of_ncBracket_single_left_ne_zero [CommRing K] {α : Type*} [DecidableEq α]
    {x a : α} {f : NCP K α} (hf : ∀ y, f y ≠ 0 → a ∈ y) {w : List α}
    (hw : ncBracket (Finsupp.single [x] (1 : K)) f w ≠ 0) : a ∈ w := by
  unfold ncBracket at hw
  rw [Finsupp.sub_apply] at hw
  by_cases h1 : ncMul (Finsupp.single [x] (1 : K)) f w ≠ 0
  · rw [ncMul_single_letter_left_apply] at h1
    cases w with
    | nil => simp at h1
    | cons y ys =>
      by_cases hxy : x = y
      · simp [hxy] at h1; exact List.mem_cons_of_mem y (hf ys h1)
      · simp [hxy] at h1
  · push Not at h1
    rw [h1, zero_sub, neg_ne_zero] at hw
    rw [ncMul_single_letter_right_apply] at hw
    cases hr : w.reverse with
    | nil => simp [hr] at hw
    | cons y ys =>
      simp [hr] at hw
      have ha : a ∈ ys.reverse := hf ys.reverse hw.2
      have hweq : w = ys.reverse ++ [y] := by
        have := congrArg List.reverse hr; simpa using this
      rw [hweq]; exact List.mem_append_left _ ha

private lemma mem_of_ncBracket_single_right_ne_zero [CommRing K] {α : Type*} [DecidableEq α]
    {x a : α} {f : NCP K α} (hf : ∀ y, f y ≠ 0 → a ∈ y) {w : List α}
    (hw : ncBracket f (Finsupp.single [x] (1 : K)) w ≠ 0) : a ∈ w := by
  have : ncBracket (Finsupp.single [x] (1 : K)) f w ≠ 0 := by
    unfold ncBracket at hw ⊢
    rw [Finsupp.sub_apply] at hw ⊢
    intro h; apply hw; linear_combination -h
  exact mem_of_ncBracket_single_left_ne_zero hf this

private lemma mem_of_adL_adR_ne_zero [CommRing K] {α : Type*} [DecidableEq α]
    (u v : List α) {a : α} {f : NCP K α} (hf : ∀ y, f y ≠ 0 → a ∈ y) {w : List α}
    (hw : adL u (adR v f) w ≠ 0) : a ∈ w := by
  have hR : ∀ (v' : List α) (y : List α), adR v' f y ≠ 0 → a ∈ y := by
    intro v'
    induction v' using List.reverseRecOn with
    | nil => exact hf
    | append_singleton v' x ih =>
      intro y hy; rw [adR_append_singleton] at hy
      exact mem_of_ncBracket_single_right_ne_zero ih hy
  induction u generalizing w with
  | nil => exact hR v w hw
  | cons x u ih =>
    exact mem_of_ncBracket_single_left_ne_zero (fun y hy => ih hy) hw

private lemma letter_ge_of_ncBracket_single_left [CommRing K] {r : ℕ}
    {x b : Fin r} {f : NCP K (Fin r)} (hx : b ≤ x)
    (hf : ∀ y, f y ≠ 0 → ∀ c ∈ y, b ≤ c) {w : List (Fin r)}
    (hw : ncBracket (Finsupp.single [x] (1 : K)) f w ≠ 0) : ∀ c ∈ w, b ≤ c := by
  unfold ncBracket at hw; rw [Finsupp.sub_apply] at hw
  by_cases h1 : ncMul (Finsupp.single [x] (1 : K)) f w ≠ 0
  · rw [ncMul_single_letter_left_apply] at h1
    cases w with
    | nil => simp at h1
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; simp at h1
        intro c hc; rcases List.mem_cons.mp hc with rfl | hmem
        · exact hx
        · exact hf ys h1 c hmem
      · simp [hxy] at h1
  · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hw
    rw [ncMul_single_letter_right_apply] at hw
    cases hr : w.reverse with
    | nil => simp [hr] at hw
    | cons y ys =>
      simp [hr] at hw
      have hweq : w = ys.reverse ++ [y] := by
        have := congrArg List.reverse hr; simpa using this
      rw [hweq]; intro c hc
      rcases List.mem_append.mp hc with hm | hm
      · exact hf ys.reverse hw.2 c hm
      · simp at hm; rw [hm, hw.1]; exact hx

private lemma letter_ge_of_adR [CommRing K] {r : ℕ}
    (v : List (Fin r)) {b : Fin r} {f : NCP K (Fin r)}
    (hv : ∀ x ∈ v, b ≤ x) (hf : ∀ y, f y ≠ 0 → ∀ c ∈ y, b ≤ c) {w : List (Fin r)}
    (hw : adR v f w ≠ 0) : ∀ c ∈ w, b ≤ c := by
  induction v using List.reverseRecOn generalizing w with
  | nil => exact hf w hw
  | append_singleton v x ih =>
    rw [adR_append_singleton] at hw
    have : ncBracket (Finsupp.single [x] (1 : K)) (adR v f) w ≠ 0 := by
      unfold ncBracket at hw ⊢; rw [Finsupp.sub_apply] at hw ⊢
      intro h; apply hw; linear_combination -h
    exact letter_ge_of_ncBracket_single_left (hv x (by simp))
      (fun y hy => ih (fun z hz => hv z (by simp [hz])) hy) this

private lemma not_pairwise_of_ncBracket_single_left [CommRing K] {r : ℕ}
    {x : Fin r} {f : NCP K (Fin r)}
    (hf : ∀ y, f y ≠ 0 → ¬ y.Pairwise (· ≤ ·)) {w : List (Fin r)}
    (hw : ncBracket (Finsupp.single [x] (1 : K)) f w ≠ 0) : ¬ w.Pairwise (· ≤ ·) := by
  unfold ncBracket at hw; rw [Finsupp.sub_apply] at hw
  by_cases h1 : ncMul (Finsupp.single [x] (1 : K)) f w ≠ 0
  · rw [ncMul_single_letter_left_apply] at h1
    cases w with
    | nil => simp at h1
    | cons y ys =>
      by_cases hxy : x = y
      · simp [hxy] at h1; intro hp; exact hf ys h1 (List.pairwise_cons.mp hp).2
      · simp [hxy] at h1
  · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hw
    rw [ncMul_single_letter_right_apply] at hw
    cases hr : w.reverse with
    | nil => simp [hr] at hw
    | cons y ys =>
      simp [hr] at hw
      have hweq : w = ys.reverse ++ [y] := by
        have := congrArg List.reverse hr; simpa using this
      rw [hweq]; intro hp
      exact hf ys.reverse hw.2 (List.pairwise_append.mp hp).1

private lemma not_pairwise_of_adL_adR [CommRing K] {r : ℕ}
    (u v : List (Fin r)) {f : NCP K (Fin r)}
    (hf : ∀ y, f y ≠ 0 → ¬ y.Pairwise (· ≤ ·)) {w : List (Fin r)}
    (hw : adL u (adR v f) w ≠ 0) : ¬ w.Pairwise (· ≤ ·) := by
  have hR : ∀ (v' : List (Fin r)) (y : List (Fin r)),
      adR v' f y ≠ 0 → ¬ y.Pairwise (· ≤ ·) := by
    intro v'
    induction v' using List.reverseRecOn with
    | nil => exact hf
    | append_singleton v' x ih =>
      intro y hy; rw [adR_append_singleton] at hy
      have : ncBracket (Finsupp.single [x] (1 : K)) (adR v' f) y ≠ 0 := by
        unfold ncBracket at hy ⊢; rw [Finsupp.sub_apply] at hy ⊢
        intro h; apply hy; linear_combination -h
      exact not_pairwise_of_ncBracket_single_left ih this
  induction u generalizing w with
  | nil => exact hR v w hw
  | cons x u ih =>
    exact not_pairwise_of_ncBracket_single_left (fun y hy => ih hy) hw

private lemma ncBracket_single_left_ord_apply [CommRing K] {r : ℕ}
    {x : Fin r} {f : NCP K (Fin r)}
    (hf : ∀ y, f y ≠ 0 → ∃ c ∈ y, x < c)
    {w : List (Fin r)} (hw : w.Pairwise (· ≤ ·)) :
    ncBracket (Finsupp.single [x] (1 : K)) f w =
      match w with
      | [] => 0
      | y :: ys => if x = y then f ys else 0 := by
  unfold ncBracket; rw [Finsupp.sub_apply, ncMul_single_letter_left_apply]
  have h2 : ncMul f (Finsupp.single [x] (1 : K)) w = 0 := by
    rw [ncMul_single_letter_right_apply]
    cases hr : w.reverse with
    | nil => rfl
    | cons y ys =>
      by_cases hyx : y = x
      · subst hyx; dsimp only; rw [if_pos rfl]
        by_contra hne
        rcases hf ys.reverse hne with ⟨c, hc, hxc⟩
        have hweq : w = ys.reverse ++ [y] := by
          have := congrArg List.reverse hr; simpa using this
        rw [hweq] at hw
        exact not_lt_of_ge ((List.pairwise_append.mp hw).2.2 c hc y (by simp)) hxc
      · dsimp only; rw [if_neg hyx]
  rw [h2, sub_zero]
  cases w <;> simp [eq_comm]

private lemma ncBracket_single_right_ord_apply [CommRing K] {r : ℕ}
    {x : Fin r} {f : NCP K (Fin r)}
    (hf : ∀ y, f y ≠ 0 → ∃ c ∈ y, c < x)
    {w : List (Fin r)} (hw : w.Pairwise (· ≤ ·)) :
    ncBracket f (Finsupp.single [x] (1 : K)) w =
      match w.reverse with
      | [] => 0
      | y :: ys => if y = x then f ys.reverse else 0 := by
  unfold ncBracket; rw [Finsupp.sub_apply, ncMul_single_letter_right_apply]
  have h2 : ncMul (Finsupp.single [x] (1 : K)) f w = 0 := by
    rw [ncMul_single_letter_left_apply]
    cases w with
    | nil => rfl
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; dsimp only; rw [if_pos rfl]
        by_contra hne
        rcases hf ys hne with ⟨c, hc, hcx⟩
        exact not_lt_of_ge ((List.pairwise_cons.mp hw).1 c hc) hcx
      · dsimp only; rw [if_neg hxy]
  rw [h2, sub_zero]
  cases w.reverse <;> simp [eq_comm]

private lemma adL_ord_apply [CommRing K] {r : ℕ}
    (u : List (Fin r)) {b : Fin r} {f : NCP K (Fin r)}
    (hu : ∀ x ∈ u, x < b) (hf : ∀ y, f y ≠ 0 → b ∈ y)
    {w : List (Fin r)} (hw : w.Pairwise (· ≤ ·)) :
    adL u f w = if u <+: w then f (w.drop u.length) else 0 := by
  induction u generalizing w with
  | nil => simp [adL]
  | cons x u ih =>
    change ncBracket (Finsupp.single [x] (1 : K)) (adL u f) w = _
    have hmem : ∀ y, adL u f y ≠ 0 → b ∈ y := fun y hy =>
      mem_of_adL_adR_ne_zero u [] hf hy
    have hlt : ∀ y, adL u f y ≠ 0 → ∃ c ∈ y, x < c := fun y hy =>
      ⟨b, hmem y hy, hu x (by simp)⟩
    rw [ncBracket_single_left_ord_apply hlt hw]
    cases w with
    | nil => simp
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        simp only [if_pos rfl, List.cons_prefix_cons, true_and, List.length_cons,
          List.drop_succ_cons]
        exact ih (fun z hz => hu z (by simp [hz])) (List.pairwise_cons.mp hw).2
      · simp only [if_neg hxy]
        have hnp : ¬ (x :: u <+: y :: ys) := by
          rintro ⟨t, ht⟩; simp at ht; exact hxy ht.1
        rw [if_neg hnp]

private lemma adR_ord_apply [CommRing K] {r : ℕ}
    (v : List (Fin r)) {m : Fin r} {f : NCP K (Fin r)}
    (hv : ∀ x ∈ v, m < x) (hf : ∀ y, f y ≠ 0 → m ∈ y)
    {w : List (Fin r)} (hw : w.Pairwise (· ≤ ·)) :
    adR v f w = if v <:+ w then f (w.take (w.length - v.length)) else 0 := by
  induction v using List.reverseRecOn generalizing w with
  | nil => simp [adR]
  | append_singleton v x ih =>
    rw [adR_append_singleton]
    have hmem : ∀ y, adR v f y ≠ 0 → m ∈ y := fun y hy =>
      mem_of_adL_adR_ne_zero [] v hf hy
    have hlt : ∀ y, adR v f y ≠ 0 → ∃ c ∈ y, c < x := fun y hy =>
      ⟨m, hmem y hy, hv x (by simp)⟩
    rw [ncBracket_single_right_ord_apply hlt hw]
    cases hr : w.reverse with
    | nil =>
      have hw0 : w = [] := List.reverse_eq_nil_iff.mp hr
      subst hw0; simp
    | cons y ys =>
      have hweq : w = ys.reverse ++ [y] := by
        have := congrArg List.reverse hr; simpa using this
      rw [hweq] at hw ⊢
      have hys_pw : ys.reverse.Pairwise (· ≤ ·) := (List.pairwise_append.mp hw).1
      by_cases hyx : y = x
      · subst hyx
        dsimp only
        rw [if_pos rfl, ih (fun z hz => hv z (by simp [hz])) hys_pw]
        have hsuf : (v ++ [y] <:+ ys.reverse ++ [y]) ↔ (v <:+ ys.reverse) := by
          constructor
          · rintro ⟨t, ht⟩; refine ⟨t, ?_⟩
            rw [← List.append_assoc] at ht; exact List.append_cancel_right ht
          · rintro ⟨t, ht⟩; refine ⟨t, ?_⟩
            rw [← List.append_assoc, ht]
        simp only [hsuf, List.length_append, List.length_singleton]
        by_cases hvs : v <:+ ys.reverse
        · rw [if_pos hvs, if_pos hvs]
          have hlen : v.length ≤ ys.reverse.length := hvs.length_le
          congr 1
          rw [show ys.reverse.length + 1 - (v.length + 1) = ys.reverse.length - v.length by omega]
          rw [List.take_append_of_le_length (by omega)]
        · rw [if_neg hvs, if_neg hvs]
      · dsimp only
        rw [if_neg hyx]
        have hnsuf : ¬ (v ++ [x] <:+ ys.reverse ++ [y]) := by
          rintro ⟨t, ht⟩
          have := congrArg List.getLast? ht; simp at this; exact hyx this.symm
        rw [if_neg hnsuf]

private noncomputable def evalTLetter (K : Type*) [CommRing K] (r : ℕ) (x : Fin (r + 1)) : NCP K (Fin r) :=
  Fin.lastCases (∑ m : Fin r, Finsupp.single [m] 1) (fun a => Finsupp.single [a] 1) x

private noncomputable def evalTWord (K : Type*) [CommRing K] (r : ℕ) :
    List (Fin (r + 1)) → NCP K (Fin r)
  | [] => Finsupp.single [] 1
  | x :: xs => ncMul (evalTLetter K r x) (evalTWord K r xs)

private noncomputable def evalT (K : Type*) [CommRing K] (r : ℕ) :
    NCP K (Fin (r + 1)) →ₗ[K] NCP K (Fin r) :=
  Finsupp.linearCombination K (evalTWord K r)

private lemma evalTWord_append [CommRing K] (r : ℕ) (u v : List (Fin (r + 1))) :
    evalTWord K r (u ++ v) = ncMul (evalTWord K r u) (evalTWord K r v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, evalTWord]
    symm
    induction evalTWord K r v using Finsupp.induction_linear with
    | zero => simp [ncMul_zero_right]
    | add f₁ f₂ h₁ h₂ => simp [ncMul_add_right, h₁, h₂]
    | single w a => simp [ncMul_single]
  | cons x u ih =>
    simp only [List.cons_append, evalTWord, ih, ncMul_assoc]

private lemma evalT_single [CommRing K] (r : ℕ) (u : List (Fin (r + 1))) (a : K) :
    evalT K r (Finsupp.single u a) = a • evalTWord K r u := by
  simp [evalT, Finsupp.linearCombination_single]

private lemma evalT_ncMul [CommRing K] (r : ℕ) (f g : NCP K (Fin (r + 1))) :
    evalT K r (ncMul f g) = ncMul (evalT K r f) (evalT K r g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ncMul_zero_left]
  | add f₁ f₂ h₁ h₂ => simp [ncMul_add_left, map_add, h₁, h₂]
  | single u a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [ncMul_zero_right]
    | add g₁ g₂ h₁ h₂ => simp [ncMul_add_right, map_add, h₁, h₂]
    | single v b =>
      rw [ncMul_single, evalT_single, evalT_single, evalT_single, evalTWord_append]
      have h1 : ∀ (p q : NCP K (Fin r)), ncMul (a • p) q = a • ncMul p q := fun p q => by
        induction p using Finsupp.induction_linear with
        | zero => simp [ncMul_zero_left]
        | add p₁ p₂ h₁ h₂ => rw [smul_add, ncMul_add_left, ncMul_add_left, h₁, h₂, smul_add]
        | single w c =>
          rw [Finsupp.smul_single, smul_eq_mul, ncMul_single_left, ncMul_single_left,
            mul_smul]
      have h2 : ∀ (p q : NCP K (Fin r)), ncMul p (b • q) = b • ncMul p q := fun p q => by
        induction p using Finsupp.induction_linear with
        | zero => simp [ncMul_zero_left]
        | add p₁ p₂ h₁ h₂ => rw [ncMul_add_left, ncMul_add_left, h₁, h₂, smul_add]
        | single w c =>
          rw [ncMul_single_left, ncMul_single_left, map_smul, smul_comm]
      rw [h1, h2, smul_smul]

private lemma evalT_ncBracket [CommRing K] (r : ℕ) (f g : NCP K (Fin (r + 1))) :
    evalT K r (ncBracket f g) = ncBracket (evalT K r f) (evalT K r g) := by
  simp [ncBracket, map_sub, evalT_ncMul]

private lemma evalT_adL_adR [CommRing K] (r : ℕ) (u v : List (Fin r))
    (f : NCP K (Fin (r + 1))) :
    evalT K r (adL (u.map Fin.castSucc) (adR (v.map Fin.castSucc) f)) =
      adL u (adR v (evalT K r f)) := by
  have hR : ∀ (v : List (Fin r)),
      evalT K r (adR (v.map Fin.castSucc) f) = adR v (evalT K r f) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => simp [adR]
    | append_singleton v x ih =>
      rw [List.map_append, List.map_singleton, adR_append_singleton, adR_append_singleton,
        evalT_ncBracket, ih, evalT_single, one_smul]
      simp [evalTWord, evalTLetter, ncMul_single]
  induction u with
  | nil => exact hR v
  | cons x u ih =>
    simp only [List.map_cons, adL, List.foldr_cons, evalT_ncBracket]
    rw [show List.foldr (fun x acc => ncBracket (Finsupp.single [x] 1) acc)
        (adR (List.map Fin.castSucc v) f) (List.map Fin.castSucc u) =
        adL (u.map Fin.castSucc) (adR (v.map Fin.castSucc) f) from rfl, ih]
    rw [evalT_single, one_smul]
    simp [evalTWord, evalTLetter, ncMul_single]; rfl

private lemma shiftWord_apply_eq_evalTWord_apply [CommRing K] (r : ℕ)
    (w : List (Fin r)) (u : List (Fin (r + 1))) :
    shiftWord K w u = evalTWord K r u w := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => simp [shiftWord, evalTWord]
    | cons x xs =>
      simp only [shiftWord, evalTWord, evalTLetter]
      refine Fin.lastCases ?_ ?_ x
      · simp only [Fin.lastCases_last, Finsupp.single_apply, List.cons_ne_nil, ↓reduceIte]
        symm
        calc ncMul (∑ m : Fin r, Finsupp.single [m] (1 : K)) (evalTWord K r xs) []
            = ∑ m : Fin r, ncMul (Finsupp.single [m] (1 : K)) (evalTWord K r xs) [] := by
                have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → NCP K (Fin r)),
                    ncMul (∑ i ∈ s, f i) (evalTWord K r xs) =
                      ∑ i ∈ s, ncMul (f i) (evalTWord K r xs) := fun s f => by
                  classical
                  induction s using Finset.induction_on with
                  | empty => simp [ncMul_zero_left]
                  | insert a s ha ih => simp [Finset.sum_insert ha, ncMul_add_left, ih]
                rw [hsum, Finsupp.finsetSum_apply]
          _ = 0 := Finset.sum_eq_zero fun m _ => by simp [ncMul_single_letter_left_apply]
      · intro a
        simp [ncMul_single_letter_left_apply]
  | cons a w ih =>
    cases u with
    | nil =>
      simp only [shiftWord, evalTWord, Finsupp.add_apply, Finsupp.single_apply,
        reduceCtorEq, ↓reduceIte, mapDomain_cons_apply]
      simp
    | cons x xs =>
      simp only [shiftWord, evalTWord, evalTLetter, Finsupp.add_apply, mapDomain_cons_apply]
      refine Fin.lastCases ?_ ?_ x
      · simp only [Fin.lastCases_last, Fin.castSucc_ne_last, ↓reduceIte, zero_add]
        rw [ih xs]
        symm
        have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → NCP K (Fin r)),
            ncMul (∑ i ∈ s, f i) (evalTWord K r xs) =
              ∑ i ∈ s, ncMul (f i) (evalTWord K r xs) := fun s f => by
          classical
          induction s using Finset.induction_on with
          | empty => simp [ncMul_zero_left]
          | insert m s hm ihs => simp [Finset.sum_insert hm, ncMul_add_left, ihs]
        rw [hsum, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single a]
        · simp [ncMul_single_letter_left_apply]
        · intro m _ hne; simp [ncMul_single_letter_left_apply, hne]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · intro b
        simp only [Fin.lastCases_castSucc, (Fin.castSucc_ne_last b).symm, ↓reduceIte, add_zero,
          ncMul_single_letter_left_apply]
        by_cases hba : b = a
        · subst hba; simp [ih xs]
        · simp [hba, show a.castSucc ≠ b.castSucc from fun h => hba (Fin.castSucc_injective r h).symm]

private lemma ncPair_shiftWordLin_eq_ncPair_evalT [CommRing K] (r : ℕ)
    (Q : NCP K (Fin r)) (L : NCP K (Fin (r + 1))) :
    ncPair (Finsupp.linearCombination K (shiftWord K) Q) L =
      ncPair Q (evalT K r L) := by
  induction Q using Finsupp.induction_linear with
  | zero => simp [ncPair_zero_left]
  | add Q₁ Q₂ h₁ h₂ => simp [map_add, ncPair_add_left, h₁, h₂]
  | single w c =>
    rw [Finsupp.linearCombination_single, ncPair_smul_left, ncPair_single_left]
    congr 1
    induction L using Finsupp.induction_linear with
    | zero => simp [ncPair, evalT]
    | add L₁ L₂ h₁ h₂ =>
      have hadd : ∀ (p : NCP K (Fin (r + 1))) (q₁ q₂ : NCP K (Fin (r + 1))),
          ncPair p (q₁ + q₂) = ncPair p q₁ + ncPair p q₂ := fun p q₁ q₂ => by
        unfold ncPair; simp [Finsupp.sum_add, mul_add]
      rw [hadd, map_add, Finsupp.add_apply, h₁, h₂]
    | single u d =>
      have hsr : ∀ f : NCP K (Fin (r + 1)),
          ncPair f (Finsupp.single u d) = f u * d := fun f => by
        induction f using Finsupp.induction_linear with
        | zero => simp [ncPair_zero_left]
        | add f₁ f₂ h₁ h₂ => rw [ncPair_add_left, h₁, h₂, Finsupp.add_apply, add_mul]
        | single v e =>
          rw [ncPair_single_left, Finsupp.single_apply, Finsupp.single_apply]
          by_cases h : v = u
          · subst h; simp
          · simp [h, Ne.symm h]
      rw [hsr, evalT_single, Finsupp.smul_apply, smul_eq_mul,
        shiftWord_apply_eq_evalTWord_apply, mul_comm]

private lemma lex_append_of_lt {α : Type*} [LT α] (u r₁ r₂ : List α) {a b : α}
    (h : a < b) : List.Lex (· < ·) (u ++ a :: r₁) (u ++ b :: r₂) := by
  induction u with
  | nil => exact List.Lex.rel h
  | cons x u ih => exact List.Lex.cons ih

private lemma lex_antisymm {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : List.Lex (· < ·) l₁ l₂) (h2 : List.Lex (· < ·) l₂ l₁) : False :=
  lt_asymm (show l₁ < l₂ from h1) (show l₂ < l₁ from h2)

/-- The canonical functional `S(u, b, v)` kills every ordered word `<_{lex} u ++ [a, b] ++ v`,
    equals `-1` at `u ++ [a, b] ++ v`, and vanishes on `Inv_r(n)`. -/
private lemma upper_bound_step [CommRing K] {r n : ℕ}
    {Q : NCP K (Fin r)} (hQ : Q ∈ invSubspace K r n)
    (u v : List (Fin r)) (a b : Fin r)
    (hlen : u.length + 2 + v.length = n)
    (hu_pw : u.Pairwise (· ≤ ·)) (hv_pw : v.Pairwise (· ≤ ·))
    (hu_le : ∀ x ∈ u, x ≤ a) (hab : a < b) (hv_ge : ∀ x ∈ v, b ≤ x)
    (hlast : (u = [] ∧ a.val = 0) ∨ ∃ u', u = u' ++ [a])
    (hIH : ∀ w' : List (Fin r), w'.length = n → w'.Pairwise (· ≤ ·) →
      List.Lex (· < ·) (u ++ a :: b :: v) w' → Q w' = 0) :
    Q (u ++ a :: b :: v) = 0 := by
  let L : NCP K (Fin (r + 1)) :=
    adL (u.map Fin.castSucc) (adR (v.map Fin.castSucc)
      (ncBracket (Finsupp.single [b.castSucc] 1) (Finsupp.single [Fin.last r] 1)))
  have hL_prim : IsPrim K L :=
    isPrim_adL _ (isPrim_adR _ (isPrim_ncBracket (isPrim_single _ _) (isPrim_single _ _)))
  have hL_has_t : ∀ w, L w ≠ 0 → Fin.last r ∈ w := fun w hw =>
    mem_of_adL_adR_ne_zero _ _ (fun y hy =>
      mem_of_ncBracket_single_left_ne_zero (fun z hz => by
        by_contra hnm
        have hne : z ≠ [Fin.last r] := fun he => hnm (by simp [he])
        exact hz (Finsupp.single_eq_of_ne hne)) hy) hw
  have hpair_diff : ncPair (shiftDiff K r Q) L = 0 :=
    ncPair_properShuffle_eq_zero hQ.2 hL_prim
  have hpair_emb : ncPair (Finsupp.linearCombination K
      (fun w => Finsupp.single (w.map Fin.castSucc) (1 : K)) Q) L = 0 := by
    have hgen : ∀ P : NCP K (Fin r),
        ncPair (Finsupp.linearCombination K
          (fun w => Finsupp.single (w.map Fin.castSucc) (1 : K)) P) L = 0 := fun P => by
      induction P using Finsupp.induction_linear with
      | zero => simp [ncPair_zero_left]
      | add P₁ P₂ h₁ h₂ => simp [map_add, ncPair_add_left, h₁, h₂]
      | single w c =>
        rw [Finsupp.linearCombination_single, ncPair_smul_left, ncPair_single_left]
        have h0 : L (w.map Fin.castSucc) = 0 := by
          by_contra hne
          have hmem := hL_has_t _ hne
          rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        simp [h0]
    exact hgen Q
  have hpair_shift : ncPair (Finsupp.linearCombination K (shiftWord K) Q) L = 0 := by
    have heq : shiftDiff K r Q =
        Finsupp.linearCombination K (shiftWord K) Q -
          Finsupp.linearCombination K
            (fun w => Finsupp.single (w.map Fin.castSucc) (1 : K)) Q := by
      have hgen : ∀ P : NCP K (Fin r), shiftDiff K r P =
          Finsupp.linearCombination K (shiftWord K) P -
            Finsupp.linearCombination K
              (fun w => Finsupp.single (w.map Fin.castSucc) (1 : K)) P := fun P => by
        unfold shiftDiff
        induction P using Finsupp.induction_linear with
        | zero => simp
        | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]; abel
        | single w c => simp [Finsupp.linearCombination_single, smul_sub]
      exact hgen Q
    rw [heq, ncPair_sub_left, hpair_emb, sub_zero] at hpair_diff
    exact hpair_diff
  rw [ncPair_shiftWordLin_eq_ncPair_evalT] at hpair_shift
  have hS : evalT K r L =
      ∑ m : Fin r, adL u (adR v
        (ncBracket (Finsupp.single [b] (1 : K)) (Finsupp.single [m] (1 : K)))) := by
    have hL_eval := evalT_adL_adR (K := K) r u v
      (ncBracket (Finsupp.single [b.castSucc] 1) (Finsupp.single [Fin.last r] 1))
    rw [show evalT K r L = _ from hL_eval]
    have hbr : evalT K r (ncBracket (Finsupp.single [b.castSucc] (1 : K))
        (Finsupp.single [Fin.last r] (1 : K))) =
        ∑ m : Fin r, ncBracket (Finsupp.single [b] (1 : K)) (Finsupp.single [m] (1 : K)) := by
      rw [evalT_ncBracket, evalT_single, evalT_single, one_smul, one_smul]
      simp only [evalTWord, evalTLetter, Fin.lastCases_castSucc, Fin.lastCases_last,
        ncMul_single, List.append_nil, mul_one]
      have hunitL : ∀ f : NCP K (Fin r), ncMul f (Finsupp.single [] (1 : K)) = f := fun f => by
        induction f using Finsupp.induction_linear with
        | zero => simp [ncMul_zero_left]
        | add f₁ f₂ h₁ h₂ => simp [ncMul_add_left, h₁, h₂]
        | single w c => simp [ncMul_single]
      rw [hunitL]
      unfold ncBracket
      have hmulR : ncMul (Finsupp.single [b] (1 : K)) (∑ m : Fin r, Finsupp.single [m] (1 : K)) =
          ∑ m : Fin r, ncMul (Finsupp.single [b] (1 : K)) (Finsupp.single [m] (1 : K)) :=
        ncMul_sum_right _ _ _
      have hmulL : ncMul (∑ m : Fin r, Finsupp.single [m] (1 : K)) (Finsupp.single [b] (1 : K)) =
          ∑ m : Fin r, ncMul (Finsupp.single [m] (1 : K)) (Finsupp.single [b] (1 : K)) := by
        have hsum : ∀ (s : Finset (Fin r)),
            ncMul (∑ m ∈ s, Finsupp.single [m] (1 : K)) (Finsupp.single [b] (1 : K)) =
              ∑ m ∈ s, ncMul (Finsupp.single [m] (1 : K)) (Finsupp.single [b] (1 : K)) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp [ncMul_zero_left]
          | insert m s hm ihs => simp [Finset.sum_insert hm, ncMul_add_left, ihs]
        exact hsum Finset.univ
      rw [hmulR, hmulL, ← Finset.sum_sub_distrib]
    have hlin_adL : ∀ (u' : List (Fin r)) (s : Finset (Fin r)) (f : Fin r → NCP K (Fin r)),
        adL u' (∑ m ∈ s, f m) = ∑ m ∈ s, adL u' (f m) := by
      intro u' s f
      induction u' with
      | nil => simp [adL]
      | cons x u' ihu =>
        change ncBracket _ (adL u' (∑ m ∈ s, f m)) = _
        rw [ihu]; unfold ncBracket
        rw [ncMul_sum_right]
        have hsumL : ∀ (s' : Finset (Fin r)),
            ncMul (∑ m ∈ s', adL u' (f m)) (Finsupp.single [x] (1 : K)) =
              ∑ m ∈ s', ncMul (adL u' (f m)) (Finsupp.single [x] (1 : K)) := by
          intro s'; classical
          induction s' using Finset.induction_on with
          | empty => simp [ncMul_zero_left]
          | insert m s' hm ihs => simp [Finset.sum_insert hm, ncMul_add_left, ihs]
        rw [hsumL, ← Finset.sum_sub_distrib]
        rfl
    have hlin_adR : ∀ (v' : List (Fin r)) (s : Finset (Fin r)) (f : Fin r → NCP K (Fin r)),
        adR v' (∑ m ∈ s, f m) = ∑ m ∈ s, adR v' (f m) := by
      intro v' s f
      induction v' using List.reverseRecOn with
      | nil => simp [adR]
      | append_singleton v' x ihv =>
        rw [adR_append_singleton, ihv]; unfold ncBracket
        have hsumL : ∀ (s' : Finset (Fin r)),
            ncMul (∑ m ∈ s', adR v' (f m)) (Finsupp.single [x] (1 : K)) =
              ∑ m ∈ s', ncMul (adR v' (f m)) (Finsupp.single [x] (1 : K)) := by
          intro s'; classical
          induction s' using Finset.induction_on with
          | empty => simp [ncMul_zero_left]
          | insert m s' hm ihs => simp [Finset.sum_insert hm, ncMul_add_left, ihs]
        rw [hsumL, ncMul_sum_right, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro m _
        rw [adR_append_singleton]; rfl
    rw [hbr, hlin_adR, hlin_adL]
  rw [hS] at hpair_shift
  set z := u ++ a :: b :: v with hz_def
  have hz_len : z.length = n := by simp [hz_def]; omega
  have hz_pw : z.Pairwise (· ≤ ·) := by
    rw [hz_def, List.pairwise_append]
    refine ⟨hu_pw, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, fun y hy => hv_ge y hy, hv_pw⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact le_of_lt hab
      · exact le_trans (le_of_lt hab) (hv_ge y hmem)
    · intro x hx y hy
      have hxa := hu_le x hx
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxa
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact le_trans hxa (le_of_lt hab)
        · exact le_trans hxa (le_trans (le_of_lt hab) (hv_ge y hy''))
  have hQ_supp : ∀ w ∈ Q.support, w.length = n ∧ w.Pairwise (· ≤ ·) := by
    have hmem : Q ∈ orderedSubspace K r n := hQ.1
    intro w hw
    have : ∀ P ∈ orderedSubspace K r n, ∀ w ∈ P.support, w.length = n ∧ w.Pairwise (· ≤ ·) := by
      intro P hP
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
      · rintro _ ⟨w₀, hl, hp, rfl⟩ w hw
        have : w = w₀ := by
          by_contra hne; exact Finsupp.mem_support_iff.mp hw (Finsupp.single_eq_of_ne hne)
        exact this ▸ ⟨hl, hp⟩
      · intro w hw; simp at hw
      · intro p q _ _ hp hq w hw
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
        · exact hp w h
        · exact hq w h
      · intro c p _ hp w hw
        exact hp w (Finsupp.support_smul hw)
    exact this Q hmem w hw
  have heval_term : ∀ (m : Fin r) (w : List (Fin r)),
      w.Pairwise (· ≤ ·) → ¬ List.Lex (· < ·) z w →
      adL u (adR v (ncBracket (Finsupp.single [b] (1 : K)) (Finsupp.single [m] (1 : K)))) w =
        if m = a ∧ w = z then (-1 : K) else 0 := by
    intro m w hwpw hnotlex
    have hbr_eq : ncBracket (Finsupp.single [b] (1 : K)) (Finsupp.single [m] (1 : K)) =
        Finsupp.single [b, m] (1 : K) - Finsupp.single [m, b] (1 : K) := by
      simp [ncBracket, ncMul_single]
    rw [hbr_eq]
    by_cases hmb : m = b
    · subst hmb
      simp only [sub_self, show m ≠ a from ne_of_gt hab, false_and, ↓reduceIte]
      have h0 : ∀ v', adR v' (0 : NCP K (Fin r)) = 0 := fun v' => by
        induction v' using List.reverseRecOn with
        | nil => simp [adR]
        | append_singleton v' x ih =>
          rw [adR_append_singleton, ih]; simp [ncBracket, ncMul_zero_left, ncMul_zero_right]
      have h0L : ∀ u', adL u' (0 : NCP K (Fin r)) = 0 := fun u' => by
        induction u' with
        | nil => simp [adL]
        | cons x u' ih =>
          change ncBracket _ (adL u' 0) = 0; rw [ih]; simp [ncBracket, ncMul_zero_left, ncMul_zero_right]
      rw [h0, h0L]; simp
    · have hlin_sub : ∀ (f g : NCP K (Fin r)),
          adL u (adR v (f - g)) = adL u (adR v f) - adL u (adR v g) := fun f g => by
        have hR : ∀ v', adR v' (f - g) = adR v' f - adR v' g := fun v' => by
          induction v' using List.reverseRecOn with
          | nil => simp [adR]
          | append_singleton v' x ih =>
            rw [adR_append_singleton, adR_append_singleton, adR_append_singleton, ih]
            simp only [ncBracket, ncMul_sub_left, ncMul_sub_right]; abel
        have hL : ∀ u' : List (Fin r),
            adL u' (adR v (f - g)) = adL u' (adR v f) - adL u' (adR v g) := fun u' => by
          induction u' with
          | nil => exact hR v
          | cons x u' ih =>
            change ncBracket _ (adL u' (adR v (f - g))) =
              ncBracket _ (adL u' (adR v f)) - ncBracket _ (adL u' (adR v g))
            rw [ih]; unfold ncBracket
            rw [ncMul_sub_right, ncMul_sub_left]; abel
        exact hL u
      rw [hlin_sub, Finsupp.sub_apply]
      rcases lt_or_gt_of_ne hmb with hm_lt_b | hb_lt_m
      · -- Case m < b: [b, m] is not pairwise, so vanishes on w; [m, b] gives -1 at u ++ [m, b] ++ v
        have h1 : adL u (adR v (Finsupp.single [b, m] (1 : K))) w = 0 := by
          by_contra hne
          exact not_pairwise_of_adL_adR u v (fun y hy => by
            have hy_eq : y = [b, m] := by
              by_contra h; exact hy (Finsupp.single_eq_of_ne h)
            rw [hy_eq]; simp; exact hm_lt_b) hne hwpw
        rw [h1, zero_sub]
        clear h1
        have hterm2 : adL u (adR v (Finsupp.single [m, b] (1 : K))) w =
            if w = u ++ m :: b :: v then 1 else 0 := by
          have hL := adL_ord_apply u (fun x hx => lt_of_le_of_lt (hu_le x hx) hab)
            (fun y hy => mem_of_adL_adR_ne_zero [] v
              (fun z hz => by
                have : z = [m, b] := by
                  by_contra h; exact hz (Finsupp.single_eq_of_ne (b := (1 : K)) h)
                simp [this]) hy) hwpw
          change (adL u (adL [] (adR v (Finsupp.single [m, b] (1 : K))))) w = _
          rw [hL]
          by_cases hpre : u <+: w
          · rw [if_pos hpre]
            have hdrop_pw : (w.drop u.length).Pairwise (· ≤ ·) :=
              hwpw.sublist (List.drop_sublist _ _)
            have hR := adR_ord_apply v (fun x hx => lt_of_lt_of_le hm_lt_b (hv_ge x hx))
              (fun y hy => by
                have : y = [m, b] := by
                  by_contra h; exact hy (Finsupp.single_eq_of_ne (b := (1 : K)) h)
                simp [this]) hdrop_pw
            change (adR v (Finsupp.single [m, b] (1 : K))) (w.drop u.length) = _
            rw [hR]
            by_cases hsuf : v <:+ w.drop u.length
            · rw [if_pos hsuf, Finsupp.single_apply]
              rcases hpre with ⟨t₁, ht₁⟩
              rcases hsuf with ⟨t₂, ht₂⟩
              have ht₁_eq : w.drop u.length = t₁ := by rw [← ht₁]; simp
              have hweq : w = u ++ t₂ ++ v := by
                rw [← ht₁, ← ht₁_eq, ← ht₂, List.append_assoc]
              have htake : (w.drop u.length).take ((w.drop u.length).length - v.length) = t₂ := by
                rw [← ht₂]; simp
              rw [htake]
              by_cases ht2 : t₂ = [m, b]
              · subst ht2; rw [if_pos rfl, if_pos (by simp [hweq])]
              · rw [if_neg (Ne.symm ht2), if_neg (by
                  intro heq; apply ht2
                  rw [hweq, List.append_assoc] at heq
                  have h1 := List.append_cancel_left heq
                  have h2 := List.append_cancel_right (show t₂ ++ v = [m, b] ++ v by simpa using h1)
                  exact h2)]
            · rw [if_neg hsuf, if_neg]
              intro heq; apply hsuf
              rw [heq, List.drop_left]; exact ⟨[m, b], rfl⟩
          · rw [if_neg hpre, if_neg]
            intro heq; apply hpre; rw [heq]; exact ⟨m :: b :: v, rfl⟩
        rw [hterm2]
        by_cases hma : m = a
        · subst hma
          by_cases hwz : w = z
          · rw [if_pos (show w = u ++ m :: b :: v by simpa [hz_def] using hwz), if_pos ⟨rfl, hwz⟩]
          · rw [if_neg (show w ≠ u ++ m :: b :: v by simpa [hz_def] using hwz),
              if_neg (fun h => hwz h.2), neg_zero]
        · simp only [show ¬(m = a ∧ w = z) from fun h => hma h.1, ↓reduceIte]
          rcases lt_or_gt_of_ne hma with hm_lt_a | ha_lt_m
          · -- m < a: u must end in a, so u ++ m :: b :: v is NOT pairwise!
            rcases hlast with ⟨_, ha0⟩ | ⟨u', rfl⟩
            · exact (Nat.not_lt_zero m.val (by rw [← ha0]; exact hm_lt_a)).elim
            · have hnot : w ≠ u' ++ [a] ++ m :: b :: v := by
                intro heq; rw [heq] at hwpw
                rw [List.pairwise_append] at hwpw
                have : a ≤ m := hwpw.2.2 a (by simp) m (by simp)
                exact not_lt_of_ge this hm_lt_a
              simp only [hnot, ↓reduceIte, neg_zero]
          · -- a < m < b: z <_{lex} u ++ m :: b :: v, contradicting hnotlex!
            have hnot : w ≠ u ++ m :: b :: v := by
              intro heq; apply hnotlex; rw [hz_def, heq]
              exact lex_append_of_lt u (b :: v) (b :: v) ha_lt_m
            simp only [hnot, ↓reduceIte, neg_zero]
      · -- Case b < m: [m, b] is not pairwise; every pairwise word from [b, m] starts with u ++ [b], >_{lex} z!
        have h2 : adL u (adR v (Finsupp.single [m, b] (1 : K))) w = 0 := by
          by_contra hne
          exact not_pairwise_of_adL_adR u v (fun y hy => by
            have : y = [m, b] := by
              by_contra h; exact hy (Finsupp.single_eq_of_ne h)
            rw [this]; simp; exact hb_lt_m) hne hwpw
        rw [h2, sub_zero, if_neg (by simp [ne_of_gt (lt_trans hab hb_lt_m)])]
        have hL := adL_ord_apply u (fun x hx => lt_of_le_of_lt (hu_le x hx) hab)
          (fun y hy => mem_of_adL_adR_ne_zero [] v
            (fun z hz => by
              have : z = [b, m] := by
                by_contra h; exact hz (Finsupp.single_eq_of_ne (b := (1 : K)) h)
              simp [this]) hy) hwpw
        change (adL u (adL [] (adR v (Finsupp.single [b, m] (1 : K))))) w = _
        rw [hL]
        by_cases hpre : u <+: w
        · rw [if_pos hpre]
          by_contra hne
          have hge : ∀ c ∈ w.drop u.length, b ≤ c :=
            letter_ge_of_adR v hv_ge (fun y hy c hc => by
              have : y = [b, m] := by
                by_contra h; exact hy (Finsupp.single_eq_of_ne (b := (1 : K)) h)
              rw [this] at hc; rcases List.mem_cons.mp hc with rfl | hc'
              · exact le_rfl
              · simp at hc'; rw [hc']; exact le_of_lt hb_lt_m) hne
          have hne_nil : w.drop u.length ≠ [] := by
            intro hnil
            have hmb_mem : m ∈ w.drop u.length :=
              mem_of_adL_adR_ne_zero [] v (fun z hz => by
                have : z = [b, m] := by
                  by_contra h; exact hz (Finsupp.single_eq_of_ne (b := (1 : K)) h)
                simp [this]) hne
            simp [hnil] at hmb_mem
          cases hd : w.drop u.length with
          | nil => exact hne_nil hd
          | cons c cs =>
            have hbc : b ≤ c := hge c (by simp [hd])
            have hweq : w = u ++ c :: cs := by
              rcases hpre with ⟨t, ht⟩
              have ht' : t = c :: cs := by rw [← hd, ← ht]; simp
              rw [← ht, ht']
            apply hnotlex; rw [hz_def, hweq]
            exact lex_append_of_lt u (b :: v) cs (lt_of_lt_of_le hab hbc)
        · rw [if_neg hpre]
  rw [ncPair_sum_of_support_subset (Finset.univ.image fun f : Fin n → Fin r => List.ofFn f) Q _] at hpair_shift
  swap
  · intro w hw
    have hl := (hQ_supp w hw).1
    exact Finset.mem_image.mpr ⟨fun i => w.get (i.cast hl.symm), Finset.mem_univ _, by
      apply List.ext_getElem <;> simp [hl]⟩
  rw [Finset.sum_eq_single z] at hpair_shift
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a] at hpair_shift
    · rw [heval_term a z hz_pw (fun h => lex_antisymm h h)] at hpair_shift
      simpa using hpair_shift
    · intro m _ hne
      rw [heval_term m z hz_pw (fun h => lex_antisymm h h)]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · intro w hw hne
    by_cases hQ0 : Q w = 0
    · simp [hQ0]
    · have ⟨hwl, hwpw⟩ := hQ_supp w (Finsupp.mem_support_iff.mpr hQ0)
      by_cases hlex : List.Lex (· < ·) z w
      · simp [hIH w hwl hwpw hlex]
      · rw [Finsupp.finsetSum_apply]
        have : ∑ m : Fin r, adL u (adR v
            (ncBracket (Finsupp.single [b] (1 : K)) (Finsupp.single [m] (1 : K)))) w = 0 :=
          Finset.sum_eq_zero fun m _ => by
            rw [heval_term m w hwpw hlex]; simp [hne]
        simp [this]
  · intro hnot
    exfalso; apply hnot
    exact Finset.mem_image.mpr ⟨fun i => z.get (i.cast hz_len.symm), Finset.mem_univ _, by
      apply List.ext_getElem <;> simp [hz_len]⟩

/-- The `sum_{i=0}^n C(r - 1, i)` free ordered words: `0^n` together with `b_1 < ... < b_m < c^{n-m}`
    in `{1, ..., r - 1}`. -/
private def IsFreeWord (r n : ℕ) (w : List (Fin r)) : Prop :=
  w.length = n ∧ w.Pairwise (· ≤ ·) ∧
    ((∀ x ∈ w, x.val = 0) ∨
     ((∀ x ∈ w, 0 < x.val) ∧
      ∀ (i : ℕ) (hi : i + 1 < w.length), w[i] = w[i + 1] →
        ∀ (j : ℕ) (hj : j < w.length), i ≤ j → w[j] = w[i]))

private lemma split_nonfree_word {r n : ℕ} (hn : 2 ≤ n) (w : List (Fin r))
    (hl : w.length = n) (hpw : w.Pairwise (· ≤ ·)) (hnf : ¬ IsFreeWord r n w) :
    ∃ (u v : List (Fin r)) (a b : Fin r),
      w = u ++ a :: b :: v ∧
      u.length + 2 + v.length = n ∧
      u.Pairwise (· ≤ ·) ∧ v.Pairwise (· ≤ ·) ∧
      (∀ x ∈ u, x ≤ a) ∧ a < b ∧ (∀ x ∈ v, b ≤ x) ∧
      ((u = [] ∧ a.val = 0) ∨ ∃ u', u = u' ++ [a]) := by
  have hwne : w ≠ [] := by intro h; subst h; simp at hl; omega
  have hle_idx : ∀ i j (hi : i < w.length) (hj : j < w.length), i ≤ j → w[i] ≤ w[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
  by_cases hz : (w[0]'(by omega)).val = 0
  · -- Case 1: w starts with 0 and is not all 0s
    have hnotall : ∃ i, ∃ hi : i < w.length, 0 < (w[i]'hi).val := by
      by_contra hall; push Not at hall
      exact hnf ⟨hl, hpw, Or.inl fun x hx => by
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        exact Nat.eq_zero_of_le_zero (hall i hi)⟩
    let S : Finset ℕ := (Finset.range w.length).filter fun i =>
      if hi : i < w.length then (w[i]'hi).val = 0 else False
    have h0S : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by
        change (if hi : 0 < w.length then (w[0]'hi).val = 0 else False)
        rw [dif_pos (by omega)]; exact hz⟩
    let k := S.max' ⟨0, h0S⟩
    have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hk_lt : k < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
    have hwk0 : (w[k]'hk_lt).val = 0 := by
      have hf : (if hi : k < w.length then (w[k]'hi).val = 0 else False) :=
        (Finset.mem_filter.mp hkS).2
      rwa [dif_pos hk_lt] at hf
    have hk1_lt : k + 1 < w.length := by
      rcases hnotall with ⟨i, hi, hpos⟩
      have hik : k < i := by
        by_contra hle; push Not at hle
        have := hle_idx i k hi hk_lt hle
        have : (w[i]'hi).val ≤ (w[k]'hk_lt).val := this
        omega
      omega
    have hwk1_pos : 0 < (w[k + 1]'hk1_lt).val := by
      by_contra h0; push Not at h0
      have hk1S : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, by
        simp [hk1_lt]; omega⟩
      exact absurd (Finset.le_max' S (k + 1) hk1S) (by omega)
    have hprev : k = 0 ∨ w[k - 1]'(by omega) = w[k]'hk_lt := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        have hle := hle_idx (k - 1) k (by omega) hk_lt (by omega)
        exact Fin.ext (by
          have : (w[k - 1]'(by omega)).val ≤ (w[k]'hk_lt).val := hle
          omega)
    have hprev' : ∀ (hk0 : k ≠ 0), w[k - 1]'(by omega) = w[k]'hk_lt := fun hk0 =>
      hprev.resolve_left hk0
    by_cases hk0 : k = 0
    · have hw1_pos : 0 < (w[1]'(by omega)).val := by
        have h1 : w[k + 1]'hk1_lt = w[1]'(by omega) := by congr 1; simp [hk0]
        rwa [← h1]
      refine ⟨[], w.drop 2, w[0], w[1], ?_, ?_, by simp, hpw.sublist (List.drop_sublist _ _),
        by simp, by show (w[0]'(by omega)).val < (w[1]'(by omega)).val; omega,
        ?_, Or.inl ⟨rfl, hz⟩⟩
      · have h1 : w = w[0]'(by omega) :: w.drop 1 := by
          simpa using List.drop_eq_getElem_cons (l := w) (i := 0) (by omega)
        have h2 : w.drop 1 = w[1]'(by omega) :: w.drop 2 :=
          List.drop_eq_getElem_cons (l := w) (i := 1) (by omega)
        rw [h2] at h1; exact h1
      · simp [hl]; omega
      · intro x hx; rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        rw [List.getElem_drop]; exact hle_idx 1 (2 + i) (by omega) (by simp at hi; omega) (by omega)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      refine ⟨w.take k, w.drop (k + 2), w[k], w[k + 1], ?_, ?_,
        hpw.sublist (List.take_sublist _ _), hpw.sublist (List.drop_sublist _ _),
        ?_, show w[k] < w[k + 1] by simp [Fin.lt_def, hwk0, hwk1_pos], ?_, ?_⟩
      · conv_lhs => rw [← List.take_append_drop k w]
        have h2 : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
        have h3 : w.drop (k + 1) = w[k + 1] :: w.drop (k + 2) := List.drop_eq_getElem_cons hk1_lt
        rw [h2, h3]
      · simp [hl]; omega
      · intro x hx; rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        simp only [List.length_take] at hi; rw [List.getElem_take]
        exact hle_idx i k (by omega) hk_lt (by omega)
      · intro x hx; rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        rw [List.getElem_drop]; exact hle_idx (k + 1) (k + 2 + i) hk1_lt (by simp at hi; omega) (by omega)
      · right; refine ⟨w.take (k - 1), ?_⟩
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [List.take_succ_eq_append_getElem (by omega)]
        congr 2; exact hprev' hk0
  · -- Case 2: all letters are > 0, and there is a repeated letter before the last value
    have hallpos : ∀ x ∈ w, 0 < x.val := by
      intro x hx; rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      have := hle_idx 0 i (by omega) hi (Nat.zero_le i)
      have h0 : 0 < (w[0]'(by omega)).val := Nat.pos_of_ne_zero hz
      have : (w[0]'(by omega)).val ≤ (w[i]'hi).val := this
      omega
    have hbad : ∃ i, ∃ hi : i + 1 < w.length, w[i] = w[i + 1] ∧
        ∃ j, ∃ hj : j < w.length, i < j ∧ w[i] < w[j] := by
      by_contra hnone; push Not at hnone
      refine hnf ⟨hl, hpw, Or.inr ⟨hallpos, fun i hi heq j hj hij => ?_⟩⟩
      rcases eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · exact le_antisymm (hnone i hi heq j hj hlt) (hle_idx i j (by omega) hj hij)
    let T : Finset ℕ := (Finset.range w.length).filter fun i =>
      if hi : i + 1 < w.length then
        w[i] = w[i + 1] ∧ w[i] < w[w.length - 1]'(by omega)
      else False
    have hTne : T.Nonempty := by
      rcases hbad with ⟨i, hi, heq, j, hj, _, hlt⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hi, ↓reduceDIte]
      exact ⟨heq, lt_of_lt_of_le hlt (hle_idx j (w.length - 1) hj (by omega) (by omega))⟩
    let i := T.max' hTne
    have hiT : i ∈ T := Finset.max'_mem T hTne
    have hi_prop : ∃ hi : i + 1 < w.length,
        w[i] = w[i + 1] ∧ w[i] < w[w.length - 1]'(by omega) := by
      have := (Finset.mem_filter.mp hiT).2
      split_ifs at this with h
      · exact ⟨h, this⟩
    rcases hi_prop with ⟨hi1, heqi, hlt_last⟩
    have hi2 : i + 2 < w.length := by
      by_contra hge; push Not at hge
      have : i + 1 = w.length - 1 := by omega
      have hweq : w[i + 1]'hi1 = w[w.length - 1]'(by omega) := by congr 1
      rw [heqi, hweq] at hlt_last
      exact lt_irrefl _ hlt_last
    have hlt_next : w[i + 1]'hi1 < w[i + 2]'hi2 := by
      rcases eq_or_lt_of_le (hle_idx (i + 1) (i + 2) hi1 hi2 (by omega)) with heq2 | hlt2
      · exfalso
        have hi1T : i + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, by
          simp only [hi2, ↓reduceDIte]; exact ⟨heq2, by rwa [← heqi]⟩⟩
        exact absurd (Finset.le_max' T (i + 1) hi1T) (by omega)
      · exact hlt2
    refine ⟨w.take (i + 1), w.drop (i + 3), w[i + 1], w[i + 2], ?_, ?_,
      hpw.sublist (List.take_sublist _ _), hpw.sublist (List.drop_sublist _ _),
      ?_, hlt_next, ?_, ?_⟩
    · have h1 : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop (i + 1) w).symm
      have h2 : w.drop (i + 1) = w[i + 1] :: w.drop (i + 2) := List.drop_eq_getElem_cons hi1
      have h3 : w.drop (i + 2) = w[i + 2] :: w.drop (i + 3) := List.drop_eq_getElem_cons hi2
      conv_lhs => rw [h1, h2, h3]
    · simp [hl]; omega
    · intro x hx; rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      simp only [List.length_take] at hj; rw [List.getElem_take]
      exact hle_idx j (i + 1) (by omega) hi1 (by omega)
    · intro x hx; rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      exact hle_idx (i + 2) (i + 3 + j) hi2 (by simp at hj; omega) (by omega)
    · right; refine ⟨w.take i, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), heqi]

private lemma card_subsets_le (m n : ℕ) :
    ((Finset.univ : Finset (Fin m)).powerset.filter fun s => s.card ≤ n).card =
      ∑ i ∈ Finset.range (n + 1), m.choose i := by
  have heq : (Finset.univ : Finset (Fin m)).powerset.filter (fun s => s.card ≤ n) =
      (Finset.range (n + 1)).biUnion fun i => (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨s.card, by omega, rfl⟩, fun ⟨i, hi, hc⟩ => by omega⟩
  rw [heq, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro i _; simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro s hsi hsj
    exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

private lemma sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hp := Finset.pairwise_sort s (· ≤ ·)
  have hnd := Finset.sort_nodup s (· ≤ ·)
  exact (List.pairwise_and_iff.mpr ⟨hp, hnd⟩).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne

private lemma eq_of_perm_pairwise_le {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ => le_antisymm) h1 h2

private lemma card_freeWords {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    [DecidablePred (IsFreeWord r n)] :
    ((Finset.univ.image fun f : Fin n → Fin r => List.ofFn f).filter
      (IsFreeWord r n)).card = ∑ i ∈ Finset.range (n + 1), (r - 1).choose i := by
  rw [← card_subsets_le (r - 1) n]
  let φ : Finset (Fin (r - 1)) → List (Fin r) := fun s =>
    if hs : s.Nonempty then
      (s.sort (· ≤ ·)).map (fun i => ⟨i.val + 1, by omega⟩) ++
        List.replicate (n - s.card) ⟨(s.max' hs).val + 1, by omega⟩
    else List.replicate n ⟨0, hr⟩
  have hmem_im : ∀ s ∈ (Finset.univ : Finset (Fin (r - 1))).powerset.filter (fun s => s.card ≤ n),
      φ s ∈ (Finset.univ.image fun f : Fin n → Fin r => List.ofFn f).filter (IsFreeWord r n) := by
    intro s hs
    have hcard : s.card ≤ n := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have hlen : (φ s).length = n := by
        dsimp [φ]; split_ifs with hne
        · simp [Finset.length_sort]; omega
        · simp
      exact Finset.mem_image.mpr ⟨fun i => (φ s).get (i.cast hlen.symm), Finset.mem_univ _, by
        apply List.ext_getElem <;> simp [hlen]⟩
    · dsimp [φ]; split_ifs with hne
      · set l := (s.sort (· ≤ ·)).map (fun i => (⟨i.val + 1, by omega⟩ : Fin r))
        set c : Fin r := ⟨(s.max' hne).val + 1, by omega⟩
        have hl_len : l.length = s.card := by simp [l, Finset.length_sort]
        have hl_pw : l.Pairwise (· ≤ ·) :=
          (Finset.pairwise_sort s (· ≤ ·)).map _ (fun {a b} h => by
            show a.val + 1 ≤ b.val + 1; exact Nat.add_le_add_right h 1)
        have hl_le_c : ∀ x ∈ l, x ≤ c := by
          intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          show i.val + 1 ≤ (s.max' hne).val + 1
          exact Nat.add_le_add_right (Finset.le_max' s i ((Finset.mem_sort (· ≤ ·)).mp hi)) 1
        refine ⟨by simp [hl_len]; omega, ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [List.pairwise_append]
          exact ⟨hl_pw, List.pairwise_replicate.mpr (Or.inr le_rfl),
            fun x hx y hy => by rw [List.eq_of_mem_replicate hy]; exact hl_le_c x hx⟩
        · intro x hx; rcases List.mem_append.mp hx with h | h
          · rcases List.mem_map.mp h with ⟨i, _, rfl⟩; exact Nat.succ_pos _
          · rw [List.eq_of_mem_replicate h]; exact Nat.succ_pos _
        · intro i hi heq j hj hij
          have hl_strict : l.Pairwise (· < ·) :=
            (sort_pairwise_lt s).map _ (fun {a b} h => by
              show a.val + 1 < b.val + 1; exact Nat.add_lt_add_right h 1)
          have hi_ge : l.length - 1 ≤ i := by
            by_contra hlt; push Not at hlt
            have h1 : (l ++ List.replicate (n - s.card) c)[i] = l[i] :=
              List.getElem_append_left (by omega)
            have h2 : (l ++ List.replicate (n - s.card) c)[i + 1] = l[i + 1] :=
              List.getElem_append_left (by omega)
            rw [h1, h2] at heq
            exact ne_of_lt (List.pairwise_iff_getElem.mp hl_strict i (i + 1) (by omega) (by omega) (by omega)) heq
          have hget_c : ∀ t (ht : t < (l ++ List.replicate (n - s.card) c).length),
              l.length - 1 ≤ t → (l ++ List.replicate (n - s.card) c)[t]'ht = c := by
            intro t ht htge
            by_cases htl : t < l.length
            · have ht_eq : t = l.length - 1 := by omega
              subst ht_eq
              rw [List.getElem_append_left (by omega)]
              have hlast_s : (s.sort (· ≤ ·)).getLast (by
                  intro h0; have := congrArg List.length h0; simp [Finset.length_sort] at this
                  exact hne.ne_empty this) = s.max' hne := by
                have hsort_ne : s.sort (· ≤ ·) ≠ [] := by
                  intro h0; have := congrArg List.length h0; simp [Finset.length_sort] at this
                  exact hne.ne_empty this
                apply le_antisymm
                · exact Finset.le_max' s _ ((Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hsort_ne))
                · have hmem : s.max' hne ∈ s.sort (· ≤ ·) :=
                    (Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem s hne)
                  rcases List.getElem_of_mem hmem with ⟨p, hp, hpeq⟩
                  rw [List.getLast_eq_getElem]
                  rw [← hpeq]
                  rcases eq_or_lt_of_le (show p ≤ (s.sort (· ≤ ·)).length - 1 by omega) with rfl | hplt
                  · exact le_rfl
                  · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) p _ hp (by omega) hplt
              have : l[l.length - 1]'(by omega) =
                  ⟨((s.sort (· ≤ ·))[l.length - 1]'(by rw [hl_len, Finset.length_sort]; exact Nat.sub_lt (Finset.card_pos.mpr hne) Nat.one_pos)).val + 1, by omega⟩ := by
                simp [l]
              rw [this]
              have hidx : ((s.sort (· ≤ ·))[l.length - 1]'(by rw [hl_len, Finset.length_sort]; exact Nat.sub_lt (Finset.card_pos.mpr hne) Nat.one_pos)) = s.max' hne := by
                have hlen_eq : l.length - 1 = (s.sort (· ≤ ·)).length - 1 := by simp [hl_len, Finset.length_sort]
                simpa [hlen_eq, List.getLast_eq_getElem] using hlast_s
              ext; simp [c, hidx]
            · rw [List.getElem_append_right (by omega), List.getElem_replicate]
          rw [hget_c j hj (by omega), hget_c i (by omega) hi_ge]
      · refine ⟨by simp, List.pairwise_replicate.mpr (Or.inr le_rfl),
          Or.inl fun x hx => by rw [List.eq_of_mem_replicate hx]⟩
  have htoFinset_φ : ∀ s : Finset (Fin (r - 1)), s.card ≤ n →
      (φ s).toFinset = if s.Nonempty then s.image (fun i => ⟨i.val + 1, by omega⟩) else {⟨0, hr⟩} := by
    intro s hcard; dsimp [φ]
    split_ifs with hne
    · ext x
      simp only [List.mem_toFinset, List.mem_append, List.mem_map, Finset.mem_sort,
        List.mem_replicate, Finset.mem_image]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨_, rfl⟩)
        · exact ⟨i, hi, rfl⟩
        · exact ⟨s.max' hne, Finset.max'_mem s hne, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact Or.inl ⟨i, hi, rfl⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_replicate, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hinj : Set.InjOn φ ↑((Finset.univ : Finset (Fin (r - 1))).powerset.filter fun s => s.card ≤ n) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hc1 : s₁.card ≤ n := (Finset.mem_filter.mp hs₁).2
    have hc2 : s₂.card ≤ n := (Finset.mem_filter.mp hs₂).2
    have hf := congrArg List.toFinset heq
    rw [htoFinset_φ s₁ hc1, htoFinset_φ s₂ hc2] at hf
    by_cases h1 : s₁.Nonempty <;> by_cases h2 : s₂.Nonempty
    · rw [if_pos h1, if_pos h2] at hf
      ext i
      have : (⟨i.val + 1, by omega⟩ : Fin r) ∈ s₁.image (fun j : Fin (r - 1) => (⟨j.val + 1, by omega⟩ : Fin r)) ↔
          (⟨i.val + 1, by omega⟩ : Fin r) ∈ s₂.image (fun j : Fin (r - 1) => (⟨j.val + 1, by omega⟩ : Fin r)) := by
        rw [hf]
      simp only [Finset.mem_image, Fin.ext_iff] at this
      constructor <;> intro hi
      · rcases this.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hv⟩
        exact (Fin.ext (Nat.add_right_cancel hv) : j = i) ▸ hj
      · rcases this.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hv⟩
        exact (Fin.ext (Nat.add_right_cancel hv) : j = i) ▸ hj
    · rw [if_pos h1, if_neg h2] at hf
      have hmem : (⟨(s₁.max' h1).val + 1, by omega⟩ : Fin r) ∈
          ({⟨0, hr⟩} : Finset (Fin r)) := by
        rw [← hf]; exact Finset.mem_image.mpr ⟨s₁.max' h1, Finset.max'_mem s₁ h1, rfl⟩
      simp [Fin.ext_iff] at hmem
    · rw [if_neg h1, if_pos h2] at hf
      have hmem : (⟨(s₂.max' h2).val + 1, by omega⟩ : Fin r) ∈
          ({⟨0, hr⟩} : Finset (Fin r)) := by
        rw [hf]; exact Finset.mem_image.mpr ⟨s₂.max' h2, Finset.max'_mem s₂ h2, rfl⟩
      simp [Fin.ext_iff] at hmem
    · exact (Finset.not_nonempty_iff_eq_empty.mp h1).trans (Finset.not_nonempty_iff_eq_empty.mp h2).symm
  have hsurj : ∀ w ∈ (Finset.univ.image fun f : Fin n → Fin r => List.ofFn f).filter (IsFreeWord r n),
      ∃ s ∈ (Finset.univ : Finset (Fin (r - 1))).powerset.filter (fun s => s.card ≤ n), φ s = w := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hl, hpw, hcase⟩
    rcases hcase with hall0 | ⟨hallpos, hrep⟩
    · refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le n⟩, ?_⟩
      simp only [φ, Finset.not_nonempty_empty, ↓reduceDIte]
      apply List.ext_getElem (by simp [hl])
      intro i hi₁ hi₂; rw [List.getElem_replicate]
      exact Fin.ext (hall0 _ (List.getElem_mem hi₂)).symm
    · let s : Finset (Fin (r - 1)) :=
        w.toFinset.biUnion fun x => if hx : 0 < x.val then {⟨x.val - 1, by omega⟩} else ∅
      have hmem_s : ∀ i : Fin (r - 1), i ∈ s ↔ (⟨i.val + 1, by omega⟩ : Fin r) ∈ w := by
        intro i; simp only [s, Finset.mem_biUnion, List.mem_toFinset]
        constructor
        · rintro ⟨x, hxw, hx⟩
          split_ifs at hx with hpos
          · simp only [Finset.mem_singleton, Fin.ext_iff] at hx
            have hxlt := x.isLt; have hi := i.isLt
            have : x = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp at hx ⊢; omega)
            exact this ▸ hxw
          · exact False.elim (Finset.notMem_empty _ hx)
        · intro hw'
          exact ⟨⟨i.val + 1, by omega⟩, hw', by simp⟩
      have hsne : s.Nonempty := by
        have h0pos := hallpos (w[0]'(by omega)) (List.getElem_mem (by omega))
        have h0lt := (w[0]'(by omega)).isLt
        exact ⟨⟨(w[0]'(by omega)).val - 1, by omega⟩,
          (hmem_s _).mpr (by
            have : (⟨(w[0]'(by omega)).val - 1 + 1, by omega⟩ : Fin r) = w[0]'(by omega) :=
              Fin.ext (by dsimp; omega)
            rw [this]; exact List.getElem_mem (by omega))⟩
      have hscard : s.card ≤ n := by
        have hcard_le : s.card ≤ w.toFinset.card := by
          have : s.image (fun i : Fin (r - 1) => (⟨i.val + 1, by omega⟩ : Fin r)) ⊆ w.toFinset := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
            exact List.mem_toFinset.mpr ((hmem_s i).mp hi)
          have hcard_im : (s.image (fun i : Fin (r - 1) => (⟨i.val + 1, by omega⟩ : Fin r))).card = s.card :=
            Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))
          rw [← hcard_im]; exact Finset.card_le_card this
        exact le_trans hcard_le (by rw [← hl]; exact List.toFinset_card_le w)
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hscard⟩, ?_⟩
      dsimp [φ]; rw [dif_pos hsne]
      set l := (s.sort (· ≤ ·)).map (fun i => (⟨i.val + 1, by omega⟩ : Fin r))
      set c : Fin r := ⟨(s.max' hsne).val + 1, by omega⟩
      have hl_len : l.length = s.card := by simp [l, Finset.length_sort]
      have hsame_set : ∀ x : Fin r, x ∈ l ↔ x ∈ w := by
        intro x; simp only [l, List.mem_map, Finset.mem_sort]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact (hmem_s i).mp hi
        · intro hxw
          have hpos := hallpos x hxw
          have hxlt := x.isLt
          refine ⟨⟨x.val - 1, by omega⟩, (hmem_s _).mpr ?_, Fin.ext (by dsimp; omega)⟩
          have : (⟨x.val - 1 + 1, by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          rwa [this]
      have hl_strict : l.Pairwise (· < ·) :=
        (sort_pairwise_lt s).map _ (fun {a b} h => by
          show a.val + 1 < b.val + 1; exact Nat.add_lt_add_right h 1)
      have hc_max : ∀ x ∈ w, x ≤ c := by
        intro x hxw
        have hpos := hallpos x hxw
        have hxlt := x.isLt
        have hi : (⟨x.val - 1, by omega⟩ : Fin (r - 1)) ∈ s :=
          (hmem_s _).mpr (by
            have : (⟨x.val - 1 + 1, by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
            rwa [this])
        have hle := Finset.le_max' s _ hi
        show x.val ≤ (s.max' hsne).val + 1
        have : x.val - 1 ≤ (s.max' hsne).val := hle
        omega
      have hl_le_w : l.length ≤ w.length := by rw [hl_len, hl]; exact hscard
      have hfirst_strict : ∀ p (hp : p < l.length), w[p]'(lt_of_lt_of_le hp hl_le_w) = l[p]'hp := by
        intro p hp
        induction p using Nat.strongRecOn with
        | ind p ihp =>
          have hpw_lt : p < w.length := lt_of_lt_of_le hp hl_le_w
          have hle1 : l[p]'hp ≤ w[p]'hpw_lt := by
            have hmem_l : w[p]'hpw_lt ∈ l := (hsame_set _).mpr (List.getElem_mem hpw_lt)
            rcases List.getElem_of_mem hmem_l with ⟨q, hq, hqeq⟩
            by_cases hqp : p ≤ q
            · rcases eq_or_lt_of_le hqp with rfl | hlt
              · exact le_of_eq hqeq
              · exact le_of_lt (hqeq ▸ List.pairwise_iff_getElem.mp hl_strict p q hp hq hlt)
            · exfalso
              have hqp_lt : q < p := by omega
              have hqw_lt : q < w.length := lt_of_lt_of_le hq hl_le_w
              have hqeq' : w[q]'hqw_lt = l[q]'hq := ihp q hqp_lt hq
              have hwq_eq_wp : w[q]'hqw_lt = w[p]'hpw_lt := hqeq'.trans hqeq
              have hqq1 : w[q]'hqw_lt = w[q + 1]'(by omega) := by
                apply le_antisymm
                · exact List.pairwise_iff_getElem.mp hpw q (q + 1) hqw_lt (by omega) (by omega)
                · rw [hwq_eq_wp]
                  rcases eq_or_lt_of_le (show q + 1 ≤ p by omega) with rfl | hlt2
                  · exact le_rfl
                  · exact List.pairwise_iff_getElem.mp hpw (q + 1) p (by omega) hpw_lt hlt2
              have hall_ge_eq := hrep q (by omega) hqq1
              have hlp_in_w : l[p]'hp ∈ w := (hsame_set _).mp (List.getElem_mem hp)
              rcases List.getElem_of_mem hlp_in_w with ⟨t, ht, hteq⟩
              have hlt_q_p : l[q]'hq < l[p]'hp :=
                List.pairwise_iff_getElem.mp hl_strict q p hq hp hqp_lt
              by_cases hqt : q ≤ t
              · have := hall_ge_eq t ht hqt
                rw [hteq, hqeq'] at this
                exact ne_of_lt hlt_q_p this.symm
              · have hle_tq : w[t]'ht ≤ w[q]'hqw_lt :=
                  List.pairwise_iff_getElem.mp hpw t q ht hqw_lt (by omega)
                rw [hteq, hqeq'] at hle_tq
                exact not_lt_of_ge hle_tq hlt_q_p
          have hle2 : w[p]'hpw_lt ≤ l[p]'hp := by
            have hlp_in_w : l[p]'hp ∈ w := (hsame_set _).mp (List.getElem_mem hp)
            rcases List.getElem_of_mem hlp_in_w with ⟨q, hq, hqeq⟩
            by_cases hqp : p ≤ q
            · rcases eq_or_lt_of_le hqp with rfl | hlt
              · exact le_of_eq hqeq
              · exact hqeq ▸ List.pairwise_iff_getElem.mp hpw p q hpw_lt hq hlt
            · exfalso
              have hql : q < l.length := by omega
              have hqeq' : w[q]'hq = l[q]'hql := ihp q (by omega) hql
              have : l[q]'(by omega) = l[p]'hp := hqeq'.symm.trans hqeq
              exact ne_of_lt (List.pairwise_iff_getElem.mp hl_strict q p hql hp (by omega)) this
          exact le_antisymm hle2 hle1
      have hw_tail_eq : ∀ j (hj : j < w.length), l.length - 1 ≤ j → w[j]'hj = c := by
        intro j hj hjge
        have hlpos : 0 < l.length := by rw [hl_len]; exact Finset.card_pos.mpr hsne
        have hlast_l : l[l.length - 1]'(by omega) = c := by
          apply le_antisymm
          · exact hc_max _ ((hsame_set _).mp (List.getElem_mem (by omega)))
          · have hcm : c ∈ l := (hsame_set c).mpr ((hmem_s (s.max' hsne)).mp (Finset.max'_mem s hsne))
            rcases List.getElem_of_mem hcm with ⟨q, hq, hqeq⟩
            rw [← hqeq]
            rcases eq_or_lt_of_le (show q ≤ l.length - 1 by omega) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hl_strict q _ hq (by omega) hlt)
        have hlast_w : w[l.length - 1]'(by omega) = c := (hfirst_strict (l.length - 1) (by omega)).trans hlast_l
        rw [← hlast_w]
        apply le_antisymm
        · exact hlast_w ▸ hc_max _ (List.getElem_mem hj)
        · rcases eq_or_lt_of_le hjge with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hpw (l.length - 1) j (by omega) hj hlt
      apply List.ext_getElem (by simp [hl, hl_len]; omega)
      intro j hj₁ hj₂
      by_cases hjl : j < l.length
      · rw [List.getElem_append_left hjl]
        exact (hfirst_strict j hjl).symm
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        exact (hw_tail_eq j hj₂ (by
          have hlpos : 0 < l.length := by rw [hl_len]; exact Finset.card_pos.mpr hsne
          omega)).symm
  exact (Finset.card_bij (fun s _ => φ s) hmem_im hinj (fun w hw => let ⟨s, hs, he⟩ := hsurj w hw; ⟨s, hs, he⟩)).symm

private lemma finrank_le_upper {K : Type} [Field K] {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    Module.finrank K (invSubspace K r n) ≤ ∑ i ∈ Finset.range (n + 1), (r - 1).choose i := by
  classical
  let allW : Finset (List (Fin r)) := Finset.univ.image fun f : Fin n → Fin r => List.ofFn f
  let freeW : Finset (List (Fin r)) := allW.filter (IsFreeWord r n)
  let res : invSubspace K r n →ₗ[K] (freeW → K) :=
    { toFun := fun Q w => Q.val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker res = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨Q, hQ⟩ hres
    ext w
    change Q w = 0
    have hQ_supp : ∀ x ∈ Q.support, x.length = n ∧ x.Pairwise (· ≤ ·) := by
      have hmem : Q ∈ orderedSubspace K r n := hQ.1
      intro x hx
      have : ∀ P ∈ orderedSubspace K r n, ∀ y ∈ P.support, y.length = n ∧ y.Pairwise (· ≤ ·) := by
        intro P hP
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
        · rintro _ ⟨w₀, hl, hp, rfl⟩ y hy
          have : y = w₀ := by
            by_contra hne; exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne hne)
          exact this ▸ ⟨hl, hp⟩
        · intro y hy; simp at hy
        · intro p q _ _ hp hq y hy
          rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
          · exact hp y h
          · exact hq y h
        · intro c p _ hp y hy; exact hp y (Finsupp.support_smul hy)
      exact this Q hmem x hx
    by_cases hcond : w.length = n ∧ w.Pairwise (· ≤ ·)
    · -- Reverse-lex strong induction over finite set allW!
      have hind : ∀ (m : ℕ) (x : List (Fin r)),
          x.length = n → x.Pairwise (· ≤ ·) →
          (allW.filter fun y => List.Lex (· < ·) x y).card = m → Q x = 0 := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro x hxl hxpw hcard
          by_cases hfx : IsFreeWord r n x
          · have hxmem : x ∈ freeW := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨fun i => x.get (i.cast hxl.symm), Finset.mem_univ _, by
                apply List.ext_getElem <;> simp [hxl]⟩, hfx⟩
            exact congrFun hres ⟨x, hxmem⟩
          · rcases split_nonfree_word hn x hxl hxpw hfx with
              ⟨u, v, a, b, rfl, hlen, hupw, hvpw, hule, hab, hvge, hlast⟩
            refine upper_bound_step hQ u v a b hlen hupw hvpw hule hab hvge hlast ?_
            intro y hyl hypw hlex
            have hss : (allW.filter fun z => List.Lex (· < ·) y z) ⊂
                (allW.filter fun z => List.Lex (· < ·) (u ++ a :: b :: v) z) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro z hz
                rw [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, lt_trans (show u ++ a :: b :: v < y from hlex) (show y < z from hz.2)⟩
              · intro heq
                have hym : y ∈ allW.filter fun z => List.Lex (· < ·) (u ++ a :: b :: v) z :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                    ⟨fun i => y.get (i.cast hyl.symm), Finset.mem_univ _, by
                      apply List.ext_getElem <;> simp [hyl]⟩, hlex⟩
                rw [← heq, Finset.mem_filter] at hym
                exact lex_antisymm hym.2 hym.2
            exact ih _ (hcard ▸ Finset.card_lt_card hss) y hyl hypw rfl
      exact hind _ w hcond.1 hcond.2 rfl
    · by_contra hne
      exact hcond (hQ_supp w (Finsupp.mem_support_iff.mpr hne))
  have hinj : Function.Injective res := by
    intro x y hxy
    exact sub_eq_zero.mp (LinearMap.ker_eq_bot'.mp hker (x - y) (by
      funext w; change x.val w.val - y.val w.val = 0; exact sub_eq_zero.mpr (congrFun hxy w)))
  have hcard : Fintype.card freeW = ∑ i ∈ Finset.range (n + 1), (r - 1).choose i := by
    rw [Fintype.card_coe]; exact card_freeWords hr (by omega)
  have hfin : Module.Finite K (invSubspace K r n) :=
    Module.Finite.of_injective res hinj
  calc Module.finrank K (invSubspace K r n)
      ≤ Module.finrank K (freeW → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card freeW := Module.finrank_pi K
    _ = ∑ i ∈ Finset.range (n + 1), (r - 1).choose i := hcard

end UpperBound

section LowerBound

private def bCoeff {r : ℕ} (a : Fin r) : List (Fin r × Fin r) → List (Fin (r + 1)) → ℤ
  | [], [] => 1
  | [], x :: xs => if x = a.castSucc ∨ x = Fin.last r then bCoeff a [] xs else 0
  | (b, c) :: rest, [] => 0
  | (b, c) :: rest, x :: xs =>
    if x = a.castSucc ∨ x = Fin.last r then bCoeff a ((b, c) :: rest) xs
    else if x = b.castSucc then bCoeff c rest xs
    else if x = c.castSucc then - bCoeff c rest xs
    else 0

private def pairsToList {α : Type*} : List (α × α) → List α
  | [] => []
  | (b, c) :: rest => b :: c :: pairsToList rest

private def pairsOf {α : Type*} : List α → List (α × α)
  | b :: c :: rest => (b, c) :: pairsOf rest
  | _ => []

private lemma pairsToList_pairsOf {α : Type*} : ∀ (l : List α), Even l.length → pairsToList (pairsOf l) = l
  | [], _ => rfl
  | [_], h => by simp at h
  | b :: c :: rest, h => by
    have hr : Even rest.length := by
      rcases h with ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; simp at hk; omega
    simp [pairsOf, pairsToList, pairsToList_pairsOf rest hr]

private lemma bCoeff_ne_zero_mem {r : ℕ} (a : Fin r) (pairs : List (Fin r × Fin r))
    (u : List (Fin (r + 1))) (hne : bCoeff a pairs u ≠ 0) :
    ∀ x ∈ u, x = Fin.last r ∨ ∃ y : Fin r, x = y.castSucc ∧ y ∈ a :: pairsToList pairs := by
  induction u generalizing a pairs with
  | nil => simp
  | cons z zs ih =>
    intro x hx
    cases pairs with
    | nil =>
      simp only [bCoeff] at hne
      split_ifs at hne with hz
      · rcases List.mem_cons.mp hx with rfl | hm
        · rcases hz with rfl | rfl
          · exact Or.inr ⟨a, rfl, by simp⟩
          · exact Or.inl rfl
        · exact ih a [] hne x hm
      · exact (hne rfl).elim
    | cons p rest =>
      rcases p with ⟨b, c⟩
      simp only [bCoeff] at hne
      by_cases hz : z = a.castSucc ∨ z = Fin.last r
      · rw [if_pos hz] at hne
        rcases List.mem_cons.mp hx with rfl | hm
        · rcases hz with rfl | rfl
          · exact Or.inr ⟨a, rfl, by simp⟩
          · exact Or.inl rfl
        · exact ih a ((b, c) :: rest) hne x hm
      · rw [if_neg hz] at hne
        by_cases hzb : z = b.castSucc
        · rw [if_pos hzb] at hne
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Or.inr ⟨b, hzb, by simp [pairsToList]⟩
          · rcases ih c rest hne x hm with h | ⟨y, hy, hmem⟩
            · exact Or.inl h
            · exact Or.inr ⟨y, hy, by simp [pairsToList] at hmem ⊢; exact Or.inr (Or.inr hmem)⟩
        · rw [if_neg hzb] at hne
          by_cases hzc : z = c.castSucc
          · rw [if_pos hzc, neg_ne_zero] at hne
            rcases List.mem_cons.mp hx with rfl | hm
            · exact Or.inr ⟨c, hzc, by simp [pairsToList]⟩
            · rcases ih c rest hne x hm with h | ⟨y, hy, hmem⟩
              · exact Or.inl h
              · exact Or.inr ⟨y, hy, by simp [pairsToList] at hmem ⊢; exact Or.inr (Or.inr hmem)⟩
          · rw [if_neg hzc] at hne; exact (hne rfl).elim

private lemma bCoeff_ne_zero_ge {r : ℕ} (a : Fin r) (pairs : List (Fin r × Fin r))
    (hs : (a :: pairsToList pairs).Pairwise (· < ·))
    (w : List (Fin r)) (hne : bCoeff a pairs (w.map Fin.castSucc) ≠ 0) :
    ∀ y ∈ w, a ≤ y := by
  intro y hy
  rcases bCoeff_ne_zero_mem a pairs (w.map Fin.castSucc) hne y.castSucc
      (List.mem_map.mpr ⟨y, hy, rfl⟩) with hlast | ⟨z, hz, hmem⟩
  · exact (Fin.castSucc_ne_last y hlast).elim
  · have hzy : z = y := Fin.castSucc_injective r hz.symm
    subst hzy
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hs).1 z hm)

private lemma bCoeff_ne_zero_pairwise {r : ℕ} (a : Fin r) (pairs : List (Fin r × Fin r))
    (hs : (a :: pairsToList pairs).Pairwise (· < ·))
    (w : List (Fin r)) (hne : bCoeff a pairs (w.map Fin.castSucc) ≠ 0) :
    w.Pairwise (· ≤ ·) := by
  induction w generalizing a pairs with
  | nil => simp
  | cons x xs ih =>
    cases pairs with
    | nil =>
      simp only [List.map_cons, bCoeff] at hne
      split_ifs at hne with hx
      · rcases hx with hxa | hlast
        · have hxa' : x = a := Fin.castSucc_injective r hxa
          subst hxa'
          refine List.pairwise_cons.mpr ⟨fun y hy => bCoeff_ne_zero_ge x [] hs xs hne y hy,
            ih x [] hs hne⟩
        · exact (Fin.castSucc_ne_last x hlast).elim
      · exact (hne rfl).elim
    | cons p rest =>
      rcases p with ⟨b, c⟩
      simp only [List.map_cons, bCoeff] at hne
      have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp [pairsToList])
      have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp [pairsToList])
      have hcs : (c :: pairsToList rest).Pairwise (· < ·) :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
      by_cases hx : x.castSucc = a.castSucc ∨ x.castSucc = Fin.last r
      · rw [if_pos hx] at hne
        rcases hx with hxa | hlast
        · have hxa' : x = a := Fin.castSucc_injective r hxa
          subst hxa'
          exact List.pairwise_cons.mpr
            ⟨fun y hy => bCoeff_ne_zero_ge x ((b, c) :: rest) hs xs hne y hy,
             ih x ((b, c) :: rest) hs hne⟩
        · exact (Fin.castSucc_ne_last x hlast).elim
      · rw [if_neg hx] at hne
        by_cases hxb : x.castSucc = b.castSucc
        · rw [if_pos hxb] at hne
          have hxb' : x = b := Fin.castSucc_injective r hxb
          subst hxb'
          exact List.pairwise_cons.mpr
            ⟨fun y hy => le_trans (le_of_lt hbc) (bCoeff_ne_zero_ge c rest hcs xs hne y hy),
             ih c rest hcs hne⟩
        · rw [if_neg hxb] at hne
          by_cases hxc : x.castSucc = c.castSucc
          · rw [if_pos hxc, neg_ne_zero] at hne
            have hxc' : x = c := Fin.castSucc_injective r hxc
            subst hxc'
            exact List.pairwise_cons.mpr
              ⟨fun y hy => bCoeff_ne_zero_ge x rest hcs xs hne y hy,
               ih x rest hcs hne⟩
          · rw [if_neg hxc] at hne; exact (hne rfl).elim

private lemma bCoeff_sum_head {r : ℕ} (a : Fin r) (pairs : List (Fin r × Fin r))
    (hs : (a :: pairsToList pairs).Pairwise (· < ·)) (xs : List (Fin (r + 1))) :
    ∑ m : Fin r, bCoeff a pairs (m.castSucc :: xs) = bCoeff a pairs (Fin.last r :: xs) := by
  cases pairs with
  | nil =>
    simp only [bCoeff, or_true, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro m _ hne
      have hnot : ¬ (m.castSucc = a.castSucc ∨ m.castSucc = Fin.last r) := by
        rintro (h | h)
        · exact hne (Fin.castSucc_injective r h)
        · exact Fin.castSucc_ne_last m h
      simp only [bCoeff, hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ a)).elim
  | cons p rest =>
    rcases p with ⟨b, c⟩
    have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp [pairsToList])
    have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp [pairsToList])
    have hac : a < c := lt_trans hab hbc
    have hsupp : ∀ m : Fin r, m ≠ a → m ≠ b → m ≠ c →
        bCoeff a ((b, c) :: rest) (m.castSucc :: xs) = 0 := by
      intro m hma hmb hmc
      simp only [bCoeff]
      rw [if_neg (by rintro (h | h); exact hma (Fin.castSucc_injective r h); exact Fin.castSucc_ne_last m h)]
      rw [if_neg (fun h => hmb (Fin.castSucc_injective r h))]
      rw [if_neg (fun h => hmc (Fin.castSucc_injective r h))]
    rw [← Finset.sum_subset (s₁ := ({a, b, c} : Finset (Fin r))) (s₂ := Finset.univ)]
    · rw [Finset.sum_insert (by simp [ne_of_lt hab, ne_of_lt hac]),
        Finset.sum_insert (by simp [ne_of_lt hbc]), Finset.sum_singleton]
      have hca : ¬ (c.castSucc = a.castSucc ∨ c.castSucc = Fin.last r) := by
        rintro (h | h)
        · exact ne_of_gt hac (Fin.castSucc_injective r h)
        · exact Fin.castSucc_ne_last c h
      have hcb : c.castSucc ≠ b.castSucc := fun h => ne_of_gt hbc (Fin.castSucc_injective r h)
      have hba : ¬ (b.castSucc = a.castSucc ∨ b.castSucc = Fin.last r) := by
        rintro (h | h)
        · exact ne_of_gt hab (Fin.castSucc_injective r h)
        · exact Fin.castSucc_ne_last b h
      simp only [bCoeff, true_or, or_true, ↓reduceIte, hba, hca, hcb]
      ring
    · exact Finset.subset_univ _
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hsupp m hm.1 hm.2.1 hm.2.2

private lemma bCoeff_sum_eraseIdx_last {r : ℕ} (a : Fin r) (pairs : List (Fin r × Fin r))
    (u : List (Fin (r + 1))) :
    ∑ i ∈ Finset.range u.length,
      (if h : i < u.length then
        if u[i]'h = Fin.last r then bCoeff a pairs (u.eraseIdx i) else 0
       else 0) =
      (u.count (Fin.last r) : ℤ) * bCoeff a pairs u := by
  induction u generalizing a pairs with
  | nil => simp
  | cons x xs ih =>
    have hl_cons : (x :: xs).length = xs.length + 1 := rfl
    conv_lhs => arg 1; arg 1; rw [hl_cons]
    rw [Finset.sum_range_succ']
    have htail : ∀ (a' : Fin r) (ps : List (Fin r × Fin r)),
        (∀ y, bCoeff a' ps (x :: y) = bCoeff a' ps y) ∨
        (∃ a'' ps' sgn, sgn ∈ ({(0 : ℤ), 1, -1} : Set ℤ) ∧ ∀ y, bCoeff a' ps (x :: y) = sgn * bCoeff a'' ps' y) := by
      intro a' ps
      cases ps with
      | nil =>
        by_cases hx : x = a'.castSucc ∨ x = Fin.last r
        · left; intro y; simp [bCoeff, hx]
        · right; exact ⟨a', [], 0, by simp, fun y => by simp [bCoeff, hx]⟩
      | cons p rest =>
        rcases p with ⟨b, c⟩
        by_cases hx : x = a'.castSucc ∨ x = Fin.last r
        · left; intro y; simp [bCoeff, hx]
        · by_cases hxb : x = b.castSucc
          · right; exact ⟨c, rest, 1, by simp, fun y => by rw [bCoeff, if_neg hx, if_pos hxb, one_mul]⟩
          · by_cases hxc : x = c.castSucc
            · right; exact ⟨c, rest, -1, by simp, fun y => by rw [bCoeff, if_neg hx, if_neg hxb, if_pos hxc, neg_one_mul]⟩
            · right; exact ⟨a', (b, c) :: rest, 0, by simp, fun y => by rw [bCoeff, if_neg hx, if_neg hxb, if_neg hxc, zero_mul]⟩
    have hsum_tail : ∑ i ∈ Finset.range xs.length,
        (if h : i + 1 < (x :: xs).length then
          if (x :: xs)[i + 1]'h = Fin.last r then bCoeff a pairs ((x :: xs).eraseIdx (i + 1)) else 0
         else 0) =
        (xs.count (Fin.last r) : ℤ) * bCoeff a pairs (x :: xs) := by
      rcases htail a pairs with hsame | ⟨a'', ps', sgn, _, hscale⟩
      · calc ∑ i ∈ Finset.range xs.length,
              (if h : i + 1 < (x :: xs).length then
                if (x :: xs)[i + 1]'h = Fin.last r then bCoeff a pairs ((x :: xs).eraseIdx (i + 1)) else 0
               else 0)
            = ∑ i ∈ Finset.range xs.length,
              (if h : i < xs.length then
                if xs[i]'h = Fin.last r then bCoeff a pairs (xs.eraseIdx i) else 0
               else 0) := by
                apply Finset.sum_congr rfl; intro i hi
                have hilt : i < xs.length := Finset.mem_range.mp hi
                simp [hilt, hsame]
          _ = (xs.count (Fin.last r) : ℤ) * bCoeff a pairs xs := ih a pairs
          _ = (xs.count (Fin.last r) : ℤ) * bCoeff a pairs (x :: xs) := by rw [hsame]
      · calc ∑ i ∈ Finset.range xs.length,
              (if h : i + 1 < (x :: xs).length then
                if (x :: xs)[i + 1]'h = Fin.last r then bCoeff a pairs ((x :: xs).eraseIdx (i + 1)) else 0
               else 0)
            = sgn * ∑ i ∈ Finset.range xs.length,
              (if h : i < xs.length then
                if xs[i]'h = Fin.last r then bCoeff a'' ps' (xs.eraseIdx i) else 0
               else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
                have hilt : i < xs.length := Finset.mem_range.mp hi
                simp [hilt, hscale]
          _ = sgn * ((xs.count (Fin.last r) : ℤ) * bCoeff a'' ps' xs) := by rw [ih a'' ps']
          _ = (xs.count (Fin.last r) : ℤ) * (sgn * bCoeff a'' ps' xs) := by ring
          _ = (xs.count (Fin.last r) : ℤ) * bCoeff a pairs (x :: xs) := by rw [hscale]
    rw [hsum_tail]
    simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
      List.eraseIdx_zero, List.tail_cons]
    by_cases hxt : x = Fin.last r
    · subst hxt
      have hself : bCoeff a pairs (Fin.last r :: xs) = bCoeff a pairs xs := by
        cases pairs <;> simp [bCoeff]
      rw [if_pos rfl, hself, List.count_cons_self]
      push_cast; ring
    · rw [if_neg hxt, List.count_cons_of_ne hxt, add_zero]

private lemma count_shuffleList_singleton {α : Type*} [DecidableEq α]
    (t : α) (u w : List α) :
    (shuffleList [t] u).count w =
      ∑ i ∈ Finset.range w.length,
        if h : i < w.length then
          if w[i]'h = t ∧ w.eraseIdx i = u then 1 else 0
        else 0 := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil =>
      simp only [shuffleList, List.length_nil, Finset.range_zero, Finset.sum_empty]
      exact List.count_eq_zero.mpr (by simp)
    | cons x xs =>
      simp only [shuffleList, List.length_cons, Finset.sum_range_succ']
      cases xs with
      | nil =>
        rw [List.count_singleton]
        by_cases hxt : x = t
        · subst hxt; simp
        · simp [hxt, Ne.symm hxt]
      | cons y ys =>
        rw [List.count_singleton, Finset.sum_eq_zero]
        · simp
        · intro i hi; split_ifs with h h2
          · exfalso; have := congrArg List.length h2.2; simp at this
          · rfl
          · rfl
  | cons a u ih =>
    cases w with
    | nil =>
      simp only [shuffleList, List.length_nil, Finset.range_zero, Finset.sum_empty]
      exact List.count_eq_zero.mpr (by simp)
    | cons x xs =>
      simp only [shuffleList, List.map_cons, List.length_cons,
        Finset.sum_range_succ']
      have htail : ∑ i ∈ Finset.range xs.length,
          (if h : i + 1 < xs.length + 1 then
            if (x :: xs)[i + 1]'h = t ∧ (x :: xs).eraseIdx (i + 1) = a :: u then 1 else 0
          else 0) =
          if x = a then (shuffleList [t] u).count xs else 0 := by
        by_cases hxa : x = a
        · subst hxa; rw [if_pos rfl, ih xs]
          apply Finset.sum_congr rfl; intro i hi
          have hilt : i < xs.length := Finset.mem_range.mp hi
          simp [hilt]
        · rw [if_neg hxa]
          apply Finset.sum_eq_zero; intro i hi
          have hilt : i < xs.length := Finset.mem_range.mp hi
          rw [dif_pos (Nat.add_lt_add_right hilt 1)]
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
          by_cases h2 : xs[i]'hilt = t ∧ x :: xs.eraseIdx i = a :: u
          · exfalso; exact hxa (by simpa using congrArg List.head? h2.2)
          · exact if_neg h2
      rw [htail]
      have hhead : ((shuffleList [t] u).map (a :: ·)).count (x :: xs) =
          if x = a then (shuffleList [t] u).count xs else 0 := by
        by_cases hxa : x = a
        · subst hxa; rw [if_pos rfl]
          convert count_map_inj (shuffleList [t] u) (f := (x :: ·)) (fun _ _ h => by simpa using h) xs
        · rw [if_neg hxa, List.count_eq_zero]
          intro hm; rcases List.mem_map.mp hm with ⟨y, _, hy⟩
          simp at hy; exact hxa hy.1.symm
      simp only [List.map_nil, List.cons_append, List.nil_append, List.count_cons]
      have hhead' : List.count (x :: xs) (List.map (fun y => a :: y) (shuffleList [t] u)) =
          if x = a then List.count xs (shuffleList [t] u) else 0 := by convert hhead
      rw [hhead']
      by_cases h0 : x = t ∧ xs = a :: u
      · rcases h0 with ⟨rfl, rfl⟩
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
          List.eraseIdx_zero, List.tail_cons, and_self, ↓reduceIte, beq_self_eq_true]
      · have hne : t :: a :: u ≠ x :: xs := fun heq => by
          simp at heq; exact h0 ⟨heq.1.symm, heq.2.symm⟩
        simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
          List.eraseIdx_zero, List.tail_cons, beq_eq_false_iff_ne.mpr hne, h0, ↓reduceIte,
          Bool.false_eq_true, add_zero]

private noncomputable def bPoly (K : Type*) [Ring K] {r : ℕ}
    (a : Fin r) (pairs : List (Fin r × Fin r)) (n : ℕ) : NCP K (Fin r) :=
  ∑ f : Fin n → Fin r,
    Finsupp.single (List.ofFn f) (bCoeff a pairs ((List.ofFn f).map Fin.castSucc) : K)

private noncomputable def bLayer (K : Type*) [Ring K] {r : ℕ}
    (a : Fin r) (pairs : List (Fin r × Fin r)) (d j : ℕ) : NCP K (Fin (r + 1)) :=
  ∑ f : Fin d → Fin (r + 1),
    if (List.ofFn f).count (Fin.last r) = j then
      Finsupp.single (List.ofFn f) (bCoeff a pairs (List.ofFn f) : K)
    else 0

private lemma bPoly_apply [Ring K] {r : ℕ}
    (a : Fin r) (pairs : List (Fin r × Fin r)) (n : ℕ) (w : List (Fin r)) :
    bPoly K a pairs n w =
      if w.length = n then (bCoeff a pairs (w.map Fin.castSucc) : K) else 0 := by
  unfold bPoly
  rw [Finsupp.finsetSum_apply]
  by_cases hl : w.length = n
  · rw [if_pos hl]
    let f₀ : Fin n → Fin r := fun i => w.get (i.cast hl.symm)
    have hf₀ : List.ofFn f₀ = w := by apply List.ext_getElem <;> simp [f₀, hl]
    rw [Finset.sum_eq_single f₀]
    · simp [hf₀]
    · intro f _ hne
      have : List.ofFn f ≠ w := fun he => hne (List.ofFn_injective (he.trans hf₀.symm))
      simp [Finsupp.single_eq_of_ne this.symm]
    · intro h; exact (h (Finset.mem_univ f₀)).elim
  · rw [if_neg hl]
    apply Finset.sum_eq_zero; intro f _
    have : List.ofFn f ≠ w := fun he => hl (by rw [← he]; simp)
    simp [Finsupp.single_eq_of_ne this.symm]

private lemma bLayer_apply [Ring K] {r : ℕ}
    (a : Fin r) (pairs : List (Fin r × Fin r)) (d j : ℕ) (u : List (Fin (r + 1))) :
    bLayer K a pairs d j u =
      if u.length = d ∧ u.count (Fin.last r) = j then (bCoeff a pairs u : K) else 0 := by
  unfold bLayer
  rw [Finsupp.finsetSum_apply]
  by_cases hcond : u.length = d ∧ u.count (Fin.last r) = j
  · rcases hcond with ⟨hl, hc⟩
    rw [if_pos ⟨hl, hc⟩]
    let f₀ : Fin d → Fin (r + 1) := fun i => u.get (i.cast hl.symm)
    have hf₀ : List.ofFn f₀ = u := by apply List.ext_getElem <;> simp [f₀, hl]
    rw [Finset.sum_eq_single f₀]
    · simp [hf₀, hc]
    · intro f _ hne
      split_ifs
      · have : List.ofFn f ≠ u := fun he => hne (List.ofFn_injective (he.trans hf₀.symm))
        simp [Finsupp.single_eq_of_ne this.symm]
      · rfl
    · intro h; exact (h (Finset.mem_univ f₀)).elim
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero; intro f _
    by_cases hlf : List.ofFn f = u
    · rw [hlf]
      have hne : u.count (Fin.last r) ≠ j := fun hc => hcond ⟨by rw [← hlf]; simp, hc⟩
      rw [if_neg hne]; rfl
    · split_ifs
      · simp [Finsupp.single_eq_of_ne (Ne.symm hlf)]
      · rfl

private lemma sum_shiftWord_bCoeff [CommRing K] {r : ℕ}
    (a : Fin r) (pairs : List (Fin r × Fin r))
    (hs : (a :: pairsToList pairs).Pairwise (· < ·)) (n : ℕ)
    (u : List (Fin (r + 1))) (hu : u.length = n) :
    ∑ f : Fin n → Fin r,
      (bCoeff a pairs ((List.ofFn f).map Fin.castSucc) : K) * shiftWord K (List.ofFn f) u =
      (bCoeff a pairs u : K) := by
  induction u generalizing a pairs n with
  | nil =>
    have hn0 : n = 0 := by simpa using hu.symm
    subst hn0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [shiftWord]
    · intro f _ hne; exact (hne (Subsingleton.elim f Fin.elim0)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cons x xs ih =>
    have hn_pos : ∃ m, n = m + 1 := ⟨xs.length, by simpa using hu.symm⟩
    rcases hn_pos with ⟨m, rfl⟩
    have hxs : xs.length = m := by simpa using hu
    let e : (Fin r × (Fin m → Fin r)) ≃ (Fin (m + 1) → Fin r) :=
      (Fin.consEquiv (fun _ : Fin (m + 1) => Fin r)).symm.symm
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hofFn_cons : ∀ (y : Fin r) (g : Fin m → Fin r),
        List.ofFn (e (y, g)) = y :: List.ofFn g := fun y g => by
      simp [e, List.ofFn_succ]
    simp_rw [hofFn_cons, List.map_cons]
    refine Fin.lastCases ?_ ?_ x
    · -- x = Fin.last r
      have hsw : ∀ (y : Fin r) (g : Fin m → Fin r),
          shiftWord K (y :: List.ofFn g) (Fin.last r :: xs) = shiftWord K (List.ofFn g) xs := by
        intro y g
        simp only [shiftWord, Finsupp.add_apply]
        have h1 : (shiftWord K (List.ofFn g)).mapDomain (y.castSucc :: ·) (Fin.last r :: xs) = 0 := by
          rw [mapDomain_cons_apply]; simp [Fin.castSucc_ne_last]
        have h2 : (shiftWord K (List.ofFn g)).mapDomain (Fin.last r :: ·) (Fin.last r :: xs) =
            shiftWord K (List.ofFn g) xs := by
          rw [mapDomain_cons_apply]; simp
        rw [h1, h2, zero_add]
      simp_rw [hsw]
      rw [Finset.sum_comm]
      have hinner : ∀ (g : Fin m → Fin r),
          ∑ y : Fin r, (bCoeff a pairs (y.castSucc :: (List.ofFn g).map Fin.castSucc) : K) *
            shiftWord K (List.ofFn g) xs =
          (bCoeff a pairs (Fin.last r :: (List.ofFn g).map Fin.castSucc) : K) *
            shiftWord K (List.ofFn g) xs := by
        intro g
        rw [← Finset.sum_mul, ← Int.cast_sum, bCoeff_sum_head a pairs hs]
      simp_rw [hinner]
      cases pairs with
      | nil =>
        have hbf : ∀ g : Fin m → Fin r,
            bCoeff a [] (Fin.last r :: (List.ofFn g).map Fin.castSucc) =
              bCoeff a [] ((List.ofFn g).map Fin.castSucc) := fun g => by simp [bCoeff]
        simp_rw [hbf]
        exact (ih a [] hs m hxs).trans (by simp [bCoeff])
      | cons p rest =>
        rcases p with ⟨b, c⟩
        have hbf : ∀ g : Fin m → Fin r,
            bCoeff a ((b, c) :: rest) (Fin.last r :: (List.ofFn g).map Fin.castSucc) =
              bCoeff a ((b, c) :: rest) ((List.ofFn g).map Fin.castSucc) := fun g => by simp [bCoeff]
        simp_rw [hbf]
        exact (ih a ((b, c) :: rest) hs m hxs).trans (by simp [bCoeff])
    · -- x = b₀.castSucc
      intro b₀
      have hsw : ∀ (y : Fin r) (g : Fin m → Fin r),
          shiftWord K (y :: List.ofFn g) (b₀.castSucc :: xs) =
            if y = b₀ then shiftWord K (List.ofFn g) xs else 0 := by
        intro y g
        simp only [shiftWord, Finsupp.add_apply, mapDomain_cons_apply]
        have hlast_ne : Fin.last r ≠ b₀.castSucc := (Fin.castSucc_ne_last b₀).symm
        simp only [hlast_ne, ↓reduceIte, add_zero]
        by_cases hy : y = b₀
        · subst hy; simp
        · simp [hy, show y.castSucc ≠ b₀.castSucc from fun h => hy (Fin.castSucc_injective r h)]
      simp_rw [hsw]
      rw [Finset.sum_eq_single b₀]
      · simp only [↓reduceIte]
        cases pairs with
        | nil =>
          by_cases hcond : b₀.castSucc = a.castSucc ∨ b₀.castSucc = Fin.last r
          · have hbf : ∀ g : Fin m → Fin r,
                bCoeff a [] (b₀.castSucc :: (List.ofFn g).map Fin.castSucc) =
                  bCoeff a [] ((List.ofFn g).map Fin.castSucc) := fun g => by
              simp only [bCoeff, hcond, ↓reduceIte]
            simp_rw [hbf]
            exact (ih a [] hs m hxs).trans (by simp only [bCoeff, hcond, ↓reduceIte])
          · have hbf : ∀ g : Fin m → Fin r,
                bCoeff a [] (b₀.castSucc :: (List.ofFn g).map Fin.castSucc) = 0 := fun g => by
              simp only [bCoeff, hcond, ↓reduceIte]
            simp_rw [hbf]; simp only [zero_mul, Finset.sum_const_zero, bCoeff, hcond, ↓reduceIte, Int.cast_zero]
        | cons p rest =>
          rcases p with ⟨b, c⟩
          have hcs : (c :: pairsToList rest).Pairwise (· < ·) :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
          by_cases h1 : b₀.castSucc = a.castSucc ∨ b₀.castSucc = Fin.last r
          · have hbf : ∀ g : Fin m → Fin r,
                bCoeff a ((b, c) :: rest) (b₀.castSucc :: (List.ofFn g).map Fin.castSucc) =
                  bCoeff a ((b, c) :: rest) ((List.ofFn g).map Fin.castSucc) := fun g => by
              simp only [bCoeff, h1, ↓reduceIte]
            simp_rw [hbf]
            exact (ih a ((b, c) :: rest) hs m hxs).trans (by simp only [bCoeff, h1, ↓reduceIte])
          · by_cases h2 : b₀.castSucc = b.castSucc
            · have hbf : ∀ g : Fin m → Fin r,
                  bCoeff a ((b, c) :: rest) (b₀.castSucc :: (List.ofFn g).map Fin.castSucc) =
                    bCoeff c rest ((List.ofFn g).map Fin.castSucc) := fun g => by
                rw [bCoeff, if_neg h1, if_pos h2]
              simp_rw [hbf]
              exact (ih c rest hcs m hxs).trans (by rw [bCoeff, if_neg h1, if_pos h2])
            · by_cases h3 : b₀.castSucc = c.castSucc
              · have hbf : ∀ g : Fin m → Fin r,
                    bCoeff a ((b, c) :: rest) (b₀.castSucc :: (List.ofFn g).map Fin.castSucc) =
                      -bCoeff c rest ((List.ofFn g).map Fin.castSucc) := fun g => by
                  rw [bCoeff, if_neg h1, if_neg h2, if_pos h3]
                simp_rw [hbf, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
                rw [ih c rest hcs m hxs]; rw [bCoeff, if_neg h1, if_neg h2, if_pos h3, Int.cast_neg]
              · have hbf : ∀ g : Fin m → Fin r,
                    bCoeff a ((b, c) :: rest) (b₀.castSucc :: (List.ofFn g).map Fin.castSucc) = 0 := fun g => by
                  rw [bCoeff, if_neg h1, if_neg h2, if_neg h3]
                simp_rw [hbf]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
                rw [bCoeff, if_neg h1, if_neg h2, if_neg h3, Int.cast_zero]
      · intro y _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ b₀)).elim

private lemma bPoly_mem_invSubspace {K : Type} [Field K] [CharZero K] {r n : ℕ} (hn : 2 ≤ n)
    (a : Fin r) (pairs : List (Fin r × Fin r))
    (hs : (a :: pairsToList pairs).Pairwise (· < ·)) :
    bPoly K a pairs n ∈ invSubspace K r n := by
  refine ⟨?_, ?_⟩
  · -- Membership in orderedSubspace K r n
    unfold bPoly
    refine Submodule.sum_mem _ fun f _ => ?_
    by_cases hc : bCoeff a pairs ((List.ofFn f).map Fin.castSucc) = 0
    · rw [hc, Int.cast_zero, Finsupp.single_zero]; exact Submodule.zero_mem _
    · have hpw : (List.ofFn f).Pairwise (· ≤ ·) := bCoeff_ne_zero_pairwise a pairs hs _ hc
      have heq : Finsupp.single (List.ofFn f) (bCoeff a pairs ((List.ofFn f).map Fin.castSucc) : K) =
          (bCoeff a pairs ((List.ofFn f).map Fin.castSucc) : K) • Finsupp.single (List.ofFn f) 1 := by
        simp [Finsupp.smul_single]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨List.ofFn f, by simp, hpw, rfl⟩)
  · -- Membership of shiftDiff in properShuffleSubspace K r
    have hshift : shiftDiff K r (bPoly K a pairs n) =
        ∑ j ∈ Finset.Icc 1 n, bLayer K a pairs n j := by
      have hsw_eq : Finsupp.linearCombination K (shiftWord K) (bPoly K a pairs n) =
          ∑ j ∈ Finset.range (n + 1), bLayer K a pairs n j := by
        ext u
        rw [Finsupp.finsetSum_apply]
        have hlen_sw : ∀ (m : ℕ) (w : List (Fin r)) (u : List (Fin (r + 1))),
            w.length = m → u.length ≠ m → shiftWord K w u = 0 := by
          intro m w
          induction w generalizing m with
          | nil =>
            intro u hw hne
            cases u with
            | nil => simp at hw hne; omega
            | cons x xs => simp [shiftWord]
          | cons y ys ih =>
            intro u hw hne
            cases u with
            | nil =>
              simp [shiftWord, mapDomain_cons_apply]
            | cons x xs =>
              simp only [shiftWord, Finsupp.add_apply, mapDomain_cons_apply]
              have hih : shiftWord K ys xs = 0 := by
                cases m with
                | zero => simp at hw
                | succ m' => exact ih m' xs (by simp at hw; omega) (by simp at hne; omega)
              split_ifs <;> simp [hih]
        have hlhs : Finsupp.linearCombination K (shiftWord K) (bPoly K a pairs n) u =
            ∑ f : Fin n → Fin r,
              (bCoeff a pairs ((List.ofFn f).map Fin.castSucc) : K) * shiftWord K (List.ofFn f) u := by
          unfold bPoly
          rw [map_sum, Finsupp.finsetSum_apply]
          apply Finset.sum_congr rfl; intro f _
          simp [Finsupp.linearCombination_single]
        rw [hlhs]
        by_cases hu : u.length = n
        · rw [sum_shiftWord_bCoeff a pairs hs n u hu]
          have hcle : u.count (Fin.last r) ≤ n := by rw [← hu]; exact List.count_le_length
          rw [Finset.sum_eq_single (u.count (Fin.last r))]
          · rw [bLayer_apply, if_pos ⟨hu, rfl⟩]
          · intro j _ hne; rw [bLayer_apply, if_neg (fun h => hne h.2.symm)]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        · rw [Finset.sum_eq_zero fun f _ => by rw [hlen_sw n _ u (by simp) hu, mul_zero]]
          symm; exact Finset.sum_eq_zero fun j _ => by rw [bLayer_apply, if_neg (fun h => hu h.1)]
      have hemb_eq : Finsupp.linearCombination K
          (fun w => Finsupp.single (w.map Fin.castSucc) (1 : K)) (bPoly K a pairs n) =
          bLayer K a pairs n 0 := by
        ext u
        unfold bPoly
        rw [map_sum, Finsupp.finsetSum_apply, bLayer_apply]
        by_cases hc : u.length = n ∧ u.count (Fin.last r) = 0
        · rcases hc with ⟨hl, hcnt⟩
          rw [if_pos ⟨hl, hcnt⟩]
          have hnot_t : ∀ x ∈ u, x ≠ Fin.last r := fun x hx ht =>
            by subst ht; exact absurd (List.count_pos_iff.mpr hx) (by omega)
          let f₀ : Fin n → Fin r := fun i =>
            ⟨(u.get (i.cast hl.symm)).val,
              lt_of_le_of_ne (Nat.lt_succ_iff.mp (u.get (i.cast hl.symm)).isLt)
                (fun heq => hnot_t _ (List.get_mem _ _) (Fin.ext heq))⟩
          have hf₀ : (List.ofFn f₀).map Fin.castSucc = u := by
            apply List.ext_getElem <;> simp [f₀, hl]
          rw [Finset.sum_eq_single f₀]
          · simp [Finsupp.linearCombination_single, hf₀]
          · intro f _ hne
            have hnm : (List.ofFn f).map Fin.castSucc ≠ u := fun he => hne <| by
              apply List.ofFn_injective
              exact List.map_injective_iff.mpr (Fin.castSucc_injective r) (he.trans hf₀.symm)
            rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_of_ne (Ne.symm hnm), mul_zero]
          · intro h; exact (h (Finset.mem_univ f₀)).elim
        · rw [if_neg hc]
          apply Finset.sum_eq_zero; intro f _
          have hnm : (List.ofFn f).map Fin.castSucc ≠ u := by
            intro he; apply hc
            refine ⟨by rw [← he]; simp, ?_⟩
            rw [← he, List.count_eq_zero]
            intro hm; rcases List.mem_map.mp hm with ⟨x, _, hx⟩
            exact Fin.castSucc_ne_last x hx
          rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne (Ne.symm hnm), mul_zero]
      have hdiff_eq : shiftDiff K r (bPoly K a pairs n) =
          Finsupp.linearCombination K (shiftWord K) (bPoly K a pairs n) -
            Finsupp.linearCombination K
              (fun w => Finsupp.single (w.map Fin.castSucc) (1 : K)) (bPoly K a pairs n) := by
        unfold shiftDiff
        induction bPoly K a pairs n using Finsupp.induction_linear with
        | zero => simp
        | add p q hp hq => simp [map_add, hp, hq]; abel
        | single w c => simp [Finsupp.linearCombination_single, smul_sub]
      rw [hdiff_eq, hsw_eq, hemb_eq]
      have hsplit : ∑ j ∈ Finset.range (n + 1), bLayer K a pairs n j =
          bLayer K a pairs n 0 + ∑ j ∈ Finset.Icc 1 n, bLayer K a pairs n j := by
        have hI : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext j; simp; omega
        rw [hI, Finset.sum_insert (by simp)]
      rw [hsplit, add_sub_cancel_left]
    change shiftDiff K r (bPoly K a pairs n) ∈ properShuffleSubspace K r
    rw [hshift]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let insT : NCP K (Fin (r + 1)) →ₗ[K] NCP K (Fin (r + 1)) :=
      Finsupp.linearCombination K fun u => shufflePoly K [Fin.last r] u
    have hmem_insT : insT (bLayer K a pairs (n - 1) (j - 1)) ∈ properShuffleSubspace K r := by
      unfold bLayer
      rw [map_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      split_ifs
      · rw [Finsupp.linearCombination_single]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨[Fin.last r], List.ofFn f, by simp, ?_, rfl⟩
        intro h0; have := congrArg List.length h0; simp at this; omega
      · simp
    have hmul_eq : insT (bLayer K a pairs (n - 1) (j - 1)) = (j : K) • bLayer K a pairs n j := by
      ext u
      rw [Finsupp.smul_apply, smul_eq_mul, bLayer_apply]
      unfold bLayer
      rw [map_sum, Finsupp.finsetSum_apply]
      have hshuf_apply : ∀ (v : List (Fin (r + 1))),
          shufflePoly K [Fin.last r] v u = ((shuffleList [Fin.last r] v).count u : K) := by
        intro v
        unfold shufflePoly
        have : ∀ l : List (List (Fin (r + 1))),
            ((l.map fun w => Finsupp.single w (1 : K)).sum) u = (l.count u : K) := by
          intro l; induction l with
          | nil => simp
          | cons w l ih =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih,
              Finsupp.single_apply, List.count_cons]
            by_cases h : w = u <;> simp [h, add_comm]
        exact this (shuffleList [Fin.last r] v)
      have hlhs_eq : ∑ f : Fin (n - 1) → Fin (r + 1),
          insT (if (List.ofFn f).count (Fin.last r) = j - 1 then
            Finsupp.single (List.ofFn f) (bCoeff a pairs (List.ofFn f) : K) else 0) u =
          ∑ f : Fin (n - 1) → Fin (r + 1),
            if (List.ofFn f).count (Fin.last r) = j - 1 then
              (bCoeff a pairs (List.ofFn f) : K) * ((shuffleList [Fin.last r] (List.ofFn f)).count u : K)
            else 0 := by
        apply Finset.sum_congr rfl; intro f _
        split_ifs
        · simp [insT, Finsupp.linearCombination_single, hshuf_apply]
        · simp
      rw [hlhs_eq]
      by_cases hcond : u.length = n ∧ u.count (Fin.last r) = j
      · rcases hcond with ⟨hl, hc⟩
        rw [if_pos ⟨hl, hc⟩]
        simp_rw [count_shuffleList_singleton]
        calc ∑ f : Fin (n - 1) → Fin (r + 1),
              (if (List.ofFn f).count (Fin.last r) = j - 1 then
                (bCoeff a pairs (List.ofFn f) : K) *
                  ((∑ i ∈ Finset.range u.length,
                    if h : i < u.length then
                      if u[i]'h = Fin.last r ∧ u.eraseIdx i = List.ofFn f then 1 else 0
                    else 0 : ℕ) : K)
               else 0)
            = ∑ i ∈ Finset.range u.length,
                if h : i < u.length then
                  if u[i]'h = Fin.last r then (bCoeff a pairs (u.eraseIdx i) : K) else 0
                else 0 := by
              have hcast : ∀ f : Fin (n - 1) → Fin (r + 1),
                  ((∑ i ∈ Finset.range u.length,
                    if h : i < u.length then
                      if u[i]'h = Fin.last r ∧ u.eraseIdx i = List.ofFn f then 1 else 0
                    else 0 : ℕ) : K) =
                  ∑ i ∈ Finset.range u.length,
                    if h : i < u.length then
                      if u[i]'h = Fin.last r ∧ u.eraseIdx i = List.ofFn f then (1 : K) else 0
                    else 0 := fun f => by push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
              simp_rw [hcast]
              have hpush : ∀ f : Fin (n - 1) → Fin (r + 1),
                  (if (List.ofFn f).count (Fin.last r) = j - 1 then
                    (bCoeff a pairs (List.ofFn f) : K) *
                      ∑ i ∈ Finset.range u.length,
                        if h : i < u.length then
                          if u[i]'h = Fin.last r ∧ u.eraseIdx i = List.ofFn f then (1 : K) else 0
                        else 0
                   else 0) =
                  ∑ i ∈ Finset.range u.length,
                    if h : i < u.length then
                      if u[i]'h = Fin.last r ∧ u.eraseIdx i = List.ofFn f ∧
                          (List.ofFn f).count (Fin.last r) = j - 1
                      then (bCoeff a pairs (List.ofFn f) : K) else 0
                    else 0 := fun f => by
                split_ifs with hcnt
                · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
                  by_cases hi : i < u.length
                  · rw [dif_pos hi, dif_pos hi]; split_ifs <;> simp_all
                  · rw [dif_neg hi, dif_neg hi, mul_zero]
                · symm; apply Finset.sum_eq_zero; intro i _
                  by_cases hi : i < u.length
                  · rw [dif_pos hi]; split_ifs <;> simp_all
                  · rw [dif_neg hi]
              simp_rw [hpush]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i hi
              have hilt : i < u.length := Finset.mem_range.mp hi
              have hd : ∀ (f : Fin (n - 1) → Fin (r + 1)),
                  (if h : i < u.length then
                    if u[i]'h = Fin.last r ∧ u.eraseIdx i = List.ofFn f ∧
                        (List.ofFn f).count (Fin.last r) = j - 1
                    then (bCoeff a pairs (List.ofFn f) : K) else 0
                   else 0) =
                  (if u[i]'hilt = Fin.last r ∧ u.eraseIdx i = List.ofFn f ∧
                      (List.ofFn f).count (Fin.last r) = j - 1
                   then (bCoeff a pairs (List.ofFn f) : K) else 0) := fun f => dif_pos hilt
              simp_rw [hd, dif_pos hilt]
              by_cases hti : u[i]'hilt = Fin.last r
              · rw [if_pos hti]
                have hlen_er : (u.eraseIdx i).length = n - 1 := by
                  rw [List.length_eraseIdx_of_lt hilt, hl]
                have hcnt_er : (u.eraseIdx i).count (Fin.last r) = j - 1 := by
                  have hadd_gen : ∀ (k : ℕ) (w : List (Fin (r + 1))) (hk : k < w.length),
                      w[k]'hk = Fin.last r → (w.eraseIdx k).count (Fin.last r) + 1 = w.count (Fin.last r) := by
                    intro k; induction k with
                    | zero =>
                      intro w hk hmem
                      cases w with
                      | nil => simp at hk
                      | cons x xs => simp at hmem; subst hmem; simp [List.count_cons_self]
                    | succ k ihk =>
                      intro w hk hmem
                      cases w with
                      | nil => simp at hk
                      | cons x xs =>
                        simp only [List.eraseIdx_cons_succ, List.count_cons]
                        have hxs := ihk xs (by simpa using hk) (by simpa using hmem)
                        omega
                  have hadd := hadd_gen i u hilt hti
                  omega
                let f₀ : Fin (n - 1) → Fin (r + 1) := fun k => (u.eraseIdx i).get (k.cast hlen_er.symm)
                have hf₀ : List.ofFn f₀ = u.eraseIdx i := by
                  apply List.ext_getElem <;> simp [f₀, hlen_er]
                rw [Finset.sum_eq_single f₀]
                · rw [if_pos ⟨hti, hf₀.symm, hf₀ ▸ hcnt_er⟩, hf₀]
                · intro f _ hne
                  rw [if_neg]; rintro ⟨_, heq, _⟩
                  exact hne (List.ofFn_injective (heq.symm.trans hf₀.symm))
                · intro h; exact (h (Finset.mem_univ f₀)).elim
              · rw [if_neg hti]
                exact Finset.sum_eq_zero fun f _ => if_neg (fun h => hti h.1)
          _ = ((∑ i ∈ Finset.range u.length,
                if h : i < u.length then
                  if u[i]'h = Fin.last r then bCoeff a pairs (u.eraseIdx i) else 0
                else 0 : ℤ) : K) := by
              push_cast; apply Finset.sum_congr rfl; intro i hi
              have hilt : i < u.length := Finset.mem_range.mp hi
              rw [dif_pos hilt, dif_pos hilt]; split_ifs <;> simp
          _ = ((u.count (Fin.last r) : ℤ) * bCoeff a pairs u : ℤ) := by
              congr 1; simpa using bCoeff_sum_eraseIdx_last a pairs u
          _ = (j : K) * (bCoeff a pairs u : K) := by simp [hc]
      · rw [if_neg hcond, mul_zero]
        apply Finset.sum_eq_zero; intro f _
        split_ifs with hcnt
        · have h0 : (shuffleList [Fin.last r] (List.ofFn f)).count u = 0 := by
            rw [count_shuffleList_singleton]
            apply Finset.sum_eq_zero; intro i hi
            have hilt : i < u.length := Finset.mem_range.mp hi
            rw [dif_pos hilt]; split_ifs with h2
            · exfalso; apply hcond
              have hl : u.length = n := by
                have := congrArg List.length h2.2
                rw [List.length_eraseIdx_of_lt hilt, List.length_ofFn] at this
                omega
              have hadd : (u.eraseIdx i).count (Fin.last r) + 1 = u.count (Fin.last r) := by
                have hti := h2.1
                have haux : ∀ (v : List (Fin (r + 1))) (k : ℕ) (hk : k < v.length),
                    v[k]'hk = Fin.last r → (v.eraseIdx k).count (Fin.last r) + 1 = v.count (Fin.last r) := by
                  intro v; induction v with
                  | nil => intro k hk; simp at hk
                  | cons x xs ihv =>
                    intro k hk htk; cases k with
                    | zero =>
                      simp at htk; subst htk; simp [List.count_cons_self]
                    | succ k =>
                      simp only [List.eraseIdx_cons_succ, List.count_cons]
                      have := ihv k (by simpa using hk) (by simpa using htk)
                      omega
                exact haux u i hilt hti
              rw [h2.2, hcnt] at hadd
              exact ⟨hl, by omega⟩
            · rfl
          simp [h0]
        · rfl
    have hj_ne : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : bLayer K a pairs n j = (j : K)⁻¹ • insT (bLayer K a pairs (n - 1) (j - 1)) := by
      rw [hmul_eq, smul_smul, inv_mul_cancel₀ hj_ne, one_smul]
    rw [heq]; exact Submodule.smul_mem _ _ hmem_insT

private def IsValidTup (r n : ℕ) (t : List (Fin r)) : Prop :=
  t.Pairwise (· < ·) ∧ Odd t.length ∧
    (t.length ≤ n ∨ (t.length = n + 1 ∧ ∃ h : t ≠ [], (t.head h).val = 0))

private noncomputable def validTups (r n : ℕ) : Finset (List (Fin r)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin r))).image fun s => s.sort (· ≤ ·)).filter (IsValidTup r n)

private lemma card_validTups {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (validTups r n).card = ∑ i ∈ Finset.range (n + 1), (r - 1).choose i := by
  classical
  rw [← card_subsets_le (r - 1) n]
  let ψ : Finset (Fin (r - 1)) → List (Fin r) := fun s =>
    let l := (s.sort (· ≤ ·)).map fun i => (⟨i.val + 1, by omega⟩ : Fin r)
    if Even s.card then ⟨0, hr⟩ :: l else l
  have hmem_im : ∀ s ∈ (Finset.univ : Finset (Fin (r - 1))).powerset.filter (fun s => s.card ≤ n),
      ψ s ∈ validTups r n := by
    intro s hs
    have hcard : s.card ≤ n := (Finset.mem_filter.mp hs).2
    let l := (s.sort (· ≤ ·)).map fun i => (⟨i.val + 1, by omega⟩ : Fin r)
    have hl_len : l.length = s.card := by simp [l, Finset.length_sort]
    have hl_strict : l.Pairwise (· < ·) :=
      (sort_pairwise_lt s).map _ (fun {a b} h => by
        show a.val + 1 < b.val + 1; exact Nat.add_lt_add_right h 1)
    have hl_pos : ∀ x ∈ l, 0 < x.val := by
      intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact Nat.succ_pos _
    have hψ_strict : (ψ s).Pairwise (· < ·) := by
      dsimp [ψ]; split_ifs with he
      · exact List.pairwise_cons.mpr ⟨fun x hx => hl_pos x hx, hl_strict⟩
      · exact hl_strict
    have hψ_in_im : ψ s ∈ (Finset.univ : Finset (Finset (Fin r))).image (fun t => t.sort (· ≤ ·)) := by
      refine Finset.mem_image.mpr ⟨(ψ s).toFinset, Finset.mem_univ _, ?_⟩
      exact eq_of_perm_pairwise_le
        (by
          have hnd : (ψ s).Nodup := hψ_strict.imp (fun h => ne_of_lt h)
          exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr
            (by intro x; simp [Finset.mem_sort]))
        (Finset.pairwise_sort _ _)
        (hψ_strict.imp le_of_lt)
    unfold validTups
    refine Finset.mem_filter.mpr ⟨hψ_in_im, hψ_strict, ?_, ?_⟩
    · dsimp [ψ]; split_ifs with he
      · rcases he with ⟨k, hk⟩; refine ⟨k, ?_⟩; simp [hk]; omega
      · simpa [hl_len] using Nat.not_even_iff_odd.mp he
    · dsimp [ψ]; split_ifs with he
      · simp only [List.length_cons]
        rcases eq_or_lt_of_le hcard with hceq | hclt
        · right; exact ⟨by rw [List.length_map, Finset.length_sort, hceq], by simp, rfl⟩
        · left; rw [List.length_map, Finset.length_sort]; omega
      · left; rw [List.length_map, Finset.length_sort]; exact hcard
  have hinj : Set.InjOn ψ ↑((Finset.univ : Finset (Fin (r - 1))).powerset.filter fun s => s.card ≤ n) := by
    intro s₁ _ s₂ _ heq
    have hmem_iff : ∀ (s : Finset (Fin (r - 1))) (i : Fin (r - 1)),
        i ∈ s ↔ (⟨i.val + 1, by omega⟩ : Fin r) ∈ ψ s := by
      intro s i; dsimp [ψ]; split_ifs <;>
        simp only [List.mem_cons, List.mem_map, Finset.mem_sort, Fin.ext_iff,
          Nat.succ_ne_zero, false_or, Nat.add_right_cancel_iff] <;>
        exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨a, ha, hv⟩ => Fin.ext hv ▸ ha⟩
    ext i; rw [hmem_iff s₁ i, hmem_iff s₂ i, heq]
  have hsurj : ∀ t ∈ validTups r n,
      ∃ s ∈ (Finset.univ : Finset (Fin (r - 1))).powerset.filter (fun s => s.card ≤ n), ψ s = t := by
    intro t ht
    unfold validTups at ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hstrict, hodd, hlen⟩
    let s : Finset (Fin (r - 1)) :=
      t.toFinset.biUnion fun x => if hx : 0 < x.val then {⟨x.val - 1, by omega⟩} else ∅
    have hmem_s : ∀ i : Fin (r - 1), i ∈ s ↔ (⟨i.val + 1, by omega⟩ : Fin r) ∈ t := by
      intro i; simp only [s, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨x, hxt, hx⟩
        split_ifs at hx with hpos
        · simp only [Finset.mem_singleton, Fin.ext_iff] at hx
          have hxlt := x.isLt
          have : x = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp at hx ⊢; omega)
          exact this ▸ hxt
        · exact False.elim (Finset.notMem_empty _ hx)
      · intro hmt; exact ⟨⟨i.val + 1, by omega⟩, hmt, by simp⟩
    have hcard_eq : s.card = if ⟨0, hr⟩ ∈ t then t.length - 1 else t.length := by
      have him : s.image (fun i : Fin (r - 1) => (⟨i.val + 1, by omega⟩ : Fin r)) =
          t.toFinset.erase ⟨0, hr⟩ := by
        ext x; simp only [Finset.mem_image, Finset.mem_erase, List.mem_toFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨by simp [Fin.ext_iff], (hmem_s i).mp hi⟩
        · rintro ⟨hx0, hxt⟩
          have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
          have hxlt := x.isLt
          refine ⟨⟨x.val - 1, by omega⟩, (hmem_s _).mpr ?_, Fin.ext (by dsimp; omega)⟩
          have : (⟨x.val - 1 + 1, by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          rwa [this]
      have hcard_im : (s.image (fun i : Fin (r - 1) => (⟨i.val + 1, by omega⟩ : Fin r))).card = s.card :=
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))
      have hnd : t.Nodup := hstrict.imp (fun h => ne_of_lt h)
      rw [← hcard_im, him]
      split_ifs with h0
      · rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr h0), List.toFinset_card_of_nodup hnd]
      · rw [Finset.erase_eq_of_notMem (by simpa using h0), List.toFinset_card_of_nodup hnd]
    have hscard : s.card ≤ n := by
      rw [hcard_eq]
      rcases hlen with hle | ⟨heq, hne, hhead⟩
      · split_ifs <;> omega
      · have h0 : (⟨0, hr⟩ : Fin r) ∈ t := by
          have : t.head hne = ⟨0, hr⟩ := Fin.ext hhead
          exact this ▸ List.head_mem hne
        rw [if_pos h0]; omega
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hscard⟩, ?_⟩
    have hψ_mem : ∀ x : Fin r, x ∈ ψ s ↔ x ∈ t := by
      intro x; dsimp [ψ]
      have hxlt := x.isLt
      by_cases h0 : (⟨0, hr⟩ : Fin r) ∈ t
      · have he : Even s.card := by
          rw [hcard_eq, if_pos h0]; rcases hodd with ⟨k, hk⟩; refine ⟨k, by omega⟩
        rw [if_pos he]
        by_cases hx0 : x.val = 0
        · have : x = ⟨0, hr⟩ := Fin.ext hx0; subst this; simp [h0]
        · have hpos : 0 < x.val := Nat.pos_of_ne_zero hx0
          have hxne : x ≠ ⟨0, hr⟩ := fun h => hx0 (congrArg Fin.val h)
          simp only [List.mem_cons, hxne, false_or, List.mem_map, Finset.mem_sort]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact (hmem_s i).mp hi
          · intro hxt; refine ⟨⟨x.val - 1, by omega⟩, (hmem_s _).mpr ?_, Fin.ext (by dsimp; omega)⟩
            have : (⟨x.val - 1 + 1, by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
            rwa [this]
      · have ho : Odd s.card := by rw [hcard_eq, if_neg h0]; exact hodd
        rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
        simp only [List.mem_map, Finset.mem_sort]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact (hmem_s i).mp hi
        · intro hxt
          have hx0 : x.val ≠ 0 := fun h => h0 (by
            have : x = ⟨0, hr⟩ := Fin.ext h
            rwa [← this])
          have hpos : 0 < x.val := Nat.pos_of_ne_zero hx0
          refine ⟨⟨x.val - 1, by omega⟩, (hmem_s _).mpr ?_, Fin.ext (by dsimp; omega)⟩
          have : (⟨x.val - 1 + 1, by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          rwa [this]
    have hψ_strict : (ψ s).Pairwise (· < ·) := by
      dsimp [ψ]
      have hl_strict : ((s.sort (· ≤ ·)).map fun i => (⟨i.val + 1, by omega⟩ : Fin r)).Pairwise (· < ·) :=
        (sort_pairwise_lt s).map _ (fun {a b} h => by
          show a.val + 1 < b.val + 1; exact Nat.add_lt_add_right h 1)
      split_ifs
      · exact List.pairwise_cons.mpr ⟨fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact Nat.succ_pos _, hl_strict⟩
      · exact hl_strict
    exact eq_of_perm_pairwise_le
      ((List.perm_ext_iff_of_nodup (hψ_strict.imp ne_of_lt) (hstrict.imp ne_of_lt)).mpr hψ_mem)
      (hψ_strict.imp le_of_lt) (hstrict.imp le_of_lt)
  exact (Finset.card_bij (fun s _ => ψ s) hmem_im hinj (fun t ht => let ⟨s, hs, he⟩ := hsurj t ht; ⟨s, hs, he⟩)).symm

private lemma bCoeff_pivot_general {r : ℕ} (a : Fin r) (pairs : List (Fin r × Fin r))
    (hs : (a :: pairsToList pairs).Pairwise (· < ·)) (p : ℕ) :
    bCoeff a pairs ((List.replicate p a ++ pairsToList pairs).map Fin.castSucc) = 1 := by
  induction pairs generalizing a p with
  | nil =>
    induction p with
    | zero => simp [pairsToList, bCoeff]
    | succ p ih =>
      simp only [List.replicate_succ, List.cons_append, List.map_cons, bCoeff, true_or, ↓reduceIte]
      exact ih
  | cons q rest ih =>
    rcases q with ⟨b, c⟩
    have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp [pairsToList])
    have hcs : (c :: pairsToList rest).Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
    induction p with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, pairsToList, List.map_cons, bCoeff]
      have hba : ¬ (b.castSucc = a.castSucc ∨ b.castSucc = Fin.last r) := by
        rintro (h | h)
        · exact ne_of_gt hab (Fin.castSucc_injective r h)
        · exact Fin.castSucc_ne_last b h
      simp only [hba, ↓reduceIte]
      have h1 := ih c hcs 1
      simpa [List.replicate_one] using h1
    | succ p ihp =>
      simp only [List.replicate_succ, List.cons_append, List.map_cons, bCoeff, true_or, ↓reduceIte]
      exact ihp

private lemma finrank_ge_lower {K : Type} [Field K] [CharZero K] {r n : ℕ}
    (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (r - 1).choose i ≤ Module.finrank K (invSubspace K r n) := by
  classical
  rw [← card_validTups hr (by omega)]
  let tupVec : validTups r n → invSubspace K r n := fun t =>
    have ht : IsValidTup r n t.val := by
      have hp := t.property; unfold validTups at hp; exact (Finset.mem_filter.mp hp).2
    have hne : t.val ≠ [] := by intro h; rw [h] at ht; simp [IsValidTup] at ht
    have hhs : (t.val.head hne :: pairsToList (pairsOf t.val.tail)).Pairwise (· < ·) := by
      have heven : Even t.val.tail.length := by
        rcases ht.2.1 with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [List.length_tail]; omega
      rw [pairsToList_pairsOf t.val.tail heven, List.cons_head_tail hne]
      exact ht.1
    ⟨bPoly K (t.val.head hne) (pairsOf t.val.tail) n, bPoly_mem_invSubspace hn _ _ hhs⟩
  have hli_amb : LinearIndependent K (fun t => (tupVec t).val) := by
    rw [Fintype.linearIndependent_iff]
    intro f hsum
    by_contra hne
    push Not at hne
    let s : Finset (validTups r n) := Finset.univ
    let s' := s.filter fun t => f t ≠ 0
    have hs'ne : s'.Nonempty := by
      rcases hne with ⟨t, hft⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hft⟩⟩
    obtain ⟨t₀, ht₀, hmax⟩ := s'.exists_max_image (fun t : validTups r n => t.val.length) hs'ne
    have hft₀ : f t₀ ≠ 0 := (Finset.mem_filter.mp ht₀).2
    have ht₀_prop := (Finset.mem_filter.mp t₀.property).2
    have ht₀_ne : t₀.val ≠ [] := by intro h; rw [h] at ht₀_prop; simp [IsValidTup] at ht₀_prop
    have ht₀_even : Even t₀.val.tail.length := by
      rcases ht₀_prop.2.1 with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [List.length_tail]; omega
    let piv : List (Fin r) :=
      if t₀.val.length ≤ n then
        List.replicate (n - t₀.val.length + 1) (t₀.val.head ht₀_ne) ++ t₀.val.tail
      else t₀.val.tail
    have hpiv_len : piv.length = n := by
      dsimp [piv]; split_ifs with hle
      · have hpos := List.length_pos_of_ne_nil ht₀_ne
        rw [List.length_append, List.length_replicate, List.length_tail]; omega
      · rw [List.length_tail]
        rcases ht₀_prop.2.2 with h | ⟨heq, _⟩
        · exact (hle h).elim
        · omega
    have hval0 : (∑ t ∈ s, f t • (tupVec t).val) piv = 0 := by
      rw [hsum]; rfl
    rw [Finsupp.finsetSum_apply] at hval0
    have hterm_eq : ∀ t ∈ s, (f t • (tupVec t).val) piv = if t = t₀ then f t₀ else 0 := by
      intro t hts
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases hft : f t = 0
      · by_cases htt0 : t = t₀
        · subst htt0; exact (hft₀ hft).elim
        · simp [hft, htt0]
      · have ht_s' : t ∈ s' := Finset.mem_filter.mpr ⟨hts, hft⟩
        have hlen_le : t.val.length ≤ t₀.val.length := hmax t ht_s'
        have ht_prop := (Finset.mem_filter.mp t.property).2
        have ht_ne : t.val ≠ [] := by intro h; rw [h] at ht_prop; simp [IsValidTup] at ht_prop
        have ht_even : Even t.val.tail.length := by
          rcases ht_prop.2.1 with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [List.length_tail]; omega
        have ht_hs : (t.val.head ht_ne :: pairsToList (pairsOf t.val.tail)).Pairwise (· < ·) := by
          rw [pairsToList_pairsOf t.val.tail ht_even, List.cons_head_tail ht_ne]; exact ht_prop.1
        by_cases htt0 : t = t₀
        · subst htt0
          rw [if_pos rfl]
          have h1 : (tupVec t).val piv = 1 := by
            dsimp [tupVec]
            rw [bPoly_apply, if_pos hpiv_len]
            dsimp [piv]
            split_ifs with hle
            · have := bCoeff_pivot_general (t.val.head ht_ne) (pairsOf t.val.tail) ht_hs (n - t.val.length + 1)
              rw [pairsToList_pairsOf t.val.tail ht_even] at this
              exact_mod_cast this
            · have := bCoeff_pivot_general (t.val.head ht_ne) (pairsOf t.val.tail) ht_hs 0
              rw [pairsToList_pairsOf t.val.tail ht_even] at this
              simpa using this
          rw [h1, mul_one]
        · rw [if_neg htt0]
          have h0 : (tupVec t).val piv = 0 := by
            dsimp [tupVec]
            rw [bPoly_apply, if_pos hpiv_len]
            by_contra hne0
            have hneZ : bCoeff (t.val.head ht_ne) (pairsOf t.val.tail) (piv.map Fin.castSucc) ≠ 0 := by
              intro hz; apply hne0; simp [hz]
            have hsub : piv.toFinset ⊆ t.val.toFinset := by
              intro x hx
              rcases bCoeff_ne_zero_mem _ _ _ hneZ x.castSucc
                  (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩) with hlast | ⟨y, hy, hmem⟩
              · exact (Fin.castSucc_ne_last x hlast).elim
              · have hxy : y = x := Fin.castSucc_injective r hy.symm
                subst hxy
                rw [pairsToList_pairsOf t.val.tail ht_even, List.cons_head_tail ht_ne] at hmem
                exact List.mem_toFinset.mpr hmem
            have hnd_t : t.val.Nodup := ht_prop.1.imp ne_of_lt
            have hnd_t0 : t₀.val.Nodup := ht₀_prop.1.imp ne_of_lt
            have hsame : t.val.toFinset = t₀.val.toFinset := by
              dsimp [piv] at hsub
              split_ifs at hsub with hle
              · have hpiv_set : (List.replicate (n - t₀.val.length + 1) (t₀.val.head ht₀_ne) ++
                    t₀.val.tail).toFinset = t₀.val.toFinset := by
                  ext x; simp only [List.mem_toFinset, List.mem_append, List.mem_replicate]
                  constructor
                  · rintro (⟨_, rfl⟩ | hx)
                    · exact List.head_mem ht₀_ne
                    · exact List.mem_of_mem_tail hx
                  · intro hx
                    rw [← List.cons_head_tail ht₀_ne] at hx
                    rcases List.mem_cons.mp hx with rfl | htl
                    · exact Or.inl ⟨by omega, rfl⟩
                    · exact Or.inr htl
                rw [hpiv_set] at hsub
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [List.toFinset_card_of_nodup hnd_t, List.toFinset_card_of_nodup hnd_t0]; exact hlen_le)).symm
              · rcases ht₀_prop.2.2 with h | ⟨heq0, hne0, hhead0⟩
                · exact (hle h).elim
                · have htail_nd : t₀.val.tail.Nodup := hnd_t0.tail
                  have htail_card : t₀.val.tail.toFinset.card = n := by
                    rw [List.toFinset_card_of_nodup htail_nd, List.length_tail]; omega
                  have hcard_ge : n ≤ t.val.length := calc
                    n = t₀.val.tail.toFinset.card := htail_card.symm
                    _ ≤ t.val.toFinset.card := Finset.card_le_card hsub
                    _ = t.val.length := List.toFinset_card_of_nodup hnd_t
                  have hlen_eq : t.val.length = n + 1 := by
                    rcases ht_prop.2.1 with ⟨k, hk⟩
                    rcases ht₀_prop.2.1 with ⟨k0, hk0⟩
                    omega
                  have hhead_t : (t.val.head ht_ne).val = 0 := by
                    rcases ht_prop.2.2 with h | ⟨_, hne1, hh1⟩
                    · omega
                    · exact hh1
                  have hheads_eq : t.val.head ht_ne = t₀.val.head ht₀_ne := Fin.ext (hhead_t.trans hhead0.symm)
                  have hsub2 : t₀.val.toFinset ⊆ t.val.toFinset := by
                    intro x hx
                    rw [List.mem_toFinset, ← List.cons_head_tail ht₀_ne] at hx
                    rcases List.mem_cons.mp hx with rfl | htl
                    · rw [← hheads_eq]; exact List.mem_toFinset.mpr (List.head_mem ht_ne)
                    · exact hsub (List.mem_toFinset.mpr htl)
                  exact (Finset.eq_of_subset_of_card_le hsub2 (by
                    rw [List.toFinset_card_of_nodup hnd_t, List.toFinset_card_of_nodup hnd_t0]; omega)).symm
            have heq_list : t.val = t₀.val :=
              eq_of_perm_pairwise_le
                ((List.perm_ext_iff_of_nodup hnd_t hnd_t0).mpr fun x => by
                  simpa using congrArg (x ∈ ·) hsame)
                (ht_prop.1.imp le_of_lt) (ht₀_prop.1.imp le_of_lt)
            exact htt0 (Subtype.ext heq_list)
          rw [h0, mul_zero]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq' s t₀,
      if_pos (Finset.mem_filter.mp ht₀).1] at hval0
    exact hft₀ hval0
  have hli : LinearIndependent K tupVec :=
    LinearIndependent.of_comp (invSubspace K r n).subtype hli_amb
  have hfin : Module.Finite K (invSubspace K r n) := by
    let allW : Finset (List (Fin r)) := Finset.univ.image fun f : Fin n → Fin r => List.ofFn f
    let res : invSubspace K r n →ₗ[K] (allW → K) :=
      { toFun := fun Q w => Q.val w.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker res = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      rintro ⟨Q, hQ⟩ hres; ext w; change Q w = 0
      by_contra hne
      have hwl : w.length = n := by
        have : ∀ P ∈ orderedSubspace K r n, ∀ y ∈ P.support, y.length = n := by
          intro P hP; refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
          · rintro _ ⟨w₀, hl, _, rfl⟩ y hy
            have : y = w₀ := by by_contra h; exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne h)
            exact this ▸ hl
          · intro y hy; simp at hy
          · intro p q _ _ hp hq y hy
            rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
            · exact hp y h
            · exact hq y h
          · intro c p _ hp y hy; exact hp y (Finsupp.support_smul hy)
        exact this Q hQ.1 w (Finsupp.mem_support_iff.mpr hne)
      have hwm : w ∈ allW := Finset.mem_image.mpr
        ⟨fun i => w.get (i.cast hwl.symm), Finset.mem_univ _, by apply List.ext_getElem <;> simp [hwl]⟩
      exact hne (congrFun hres ⟨w, hwm⟩)
    have hres_inj : Function.Injective res := by
      intro x y hxy
      exact sub_eq_zero.mp (LinearMap.ker_eq_bot'.mp hker (x - y) (by
      funext w; change x.val w.val - y.val w.val = 0; exact sub_eq_zero.mpr (congrFun hxy w)))
    exact Module.Finite.of_injective res hres_inj
  simpa using hli.fintype_card_le_finrank

end LowerBound

section DegZeroOne

private lemma finrank_deg_zero {K : Type} [Field K] [CharZero K] (r : ℕ) :
    Module.finrank K (invSubspace K r 0) = 1 := by
  have heq : invSubspace K r 0 = Submodule.span K {Finsupp.single ([] : List (Fin r)) (1 : K)} := by
    apply le_antisymm
    · intro Q hQ
      have hmem : ∀ P ∈ orderedSubspace K r 0,
          P ∈ Submodule.span K {Finsupp.single ([] : List (Fin r)) (1 : K)} := by
        intro P hP; refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
        · rintro _ ⟨w, hl, _, rfl⟩
          have : w = [] := List.eq_nil_of_length_eq_zero hl
          subst this; exact Submodule.subset_span (Set.mem_singleton _)
        · exact Submodule.zero_mem _
        · intro _ _ _ _ hp hq; exact Submodule.add_mem _ hp hq
        · intro c _ _ hp; exact Submodule.smul_mem _ c hp
      exact hmem Q hQ.1
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Submodule.subset_span ⟨[], rfl, by simp, rfl⟩, ?_⟩
      change shiftDiff K r (Finsupp.single [] 1) ∈ properShuffleSubspace K r
      simp [shiftDiff, Finsupp.linearCombination_single, shiftWord]
  rw [heq, finrank_span_singleton]
  simp

private lemma finrank_deg_one {K : Type} [Field K] [CharZero K] {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank K (invSubspace K r 1) = r - 1 := by
  have hshuf_deg1 : ∀ (P : NCP K (Fin (r + 1))),
      P ∈ properShuffleSubspace K r → P [Fin.last r] = 0 := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨u, v, hu, hv, rfl⟩
      have hge2 : ∀ w ∈ shuffleList u v, 2 ≤ w.length := fun w hw => by
        have h1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu
        have h2 : 1 ≤ v.length := List.length_pos_of_ne_nil hv
        have : ∀ (x y : List (Fin (r + 1))) (z : List (Fin (r + 1))),
            z ∈ shuffleList x y → z.length = x.length + y.length := by
          intro x; induction x with
          | nil => intro y z hz; simp [shuffleList] at hz; subst hz; simp
          | cons a x ihx =>
            intro y; induction y with
            | nil => intro z hz; simp [shuffleList] at hz; subst hz; simp
            | cons b y ihy =>
              intro z hz; simp only [shuffleList, List.mem_append, List.mem_map] at hz
              rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
              · simp [ihx (b :: y) w hw]; omega
              · simp [ihy w hw]; omega
        have := this u v w hw; omega
      unfold shufflePoly
      have hsum : ∀ (l : List (List (Fin (r + 1)))),
          (∀ w ∈ l, 2 ≤ w.length) →
          ((l.map fun w => Finsupp.single w (1 : K)).sum) [Fin.last r] = 0 := by
        intro l hl; induction l with
        | nil => simp
        | cons w l ih =>
          simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
          have hne : w ≠ [Fin.last r] := fun h => by
            have := hl w (by simp); simp [h] at this
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), zero_add]
          exact ih fun y hy => hl y (by simp [hy])
      exact hsum (shuffleList u v) hge2
    · rfl
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  let φ : invSubspace K r 1 ≃ₗ[K] LinearMap.ker (Fintype.linearCombination K (fun _ : Fin r => (1 : K))) :=
    { toFun := fun Q =>
        ⟨fun i => Q.val [i], by
          change ∑ i : Fin r, Q.val [i] * (1 : K) = 0
          simp_rw [mul_one]
          have hsupp : ∀ w ∈ Q.val.support, w.length = 1 := by
            have : ∀ P ∈ orderedSubspace K r 1, ∀ y ∈ P.support, y.length = 1 := by
              intro P hP; refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
              · rintro _ ⟨w₀, hl, _, rfl⟩ y hy
                have : y = w₀ := by by_contra h; exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne h)
                exact this ▸ hl
              · intro y hy; simp at hy
              · intro p q _ _ hp hq y hy
                rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
                · exact hp y h
                · exact hq y h
              · intro c p _ hp y hy; exact hp y (Finsupp.support_smul hy)
            exact this Q.val Q.property.1
          have hQ_eq : Q.val = ∑ i : Fin r, Finsupp.single [i] (Q.val [i]) := by
            ext w; rw [Finsupp.finsetSum_apply]
            by_cases hl : w.length = 1
            · cases w with
              | nil => simp at hl
              | cons a ws =>
                have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                subst this
                rw [Finset.sum_eq_single a]
                · simp
                · intro i _ hne; simp [Finsupp.single_eq_of_ne (show [a] ≠ [i] by simp [Ne.symm hne])]
                · intro h; exact (h (Finset.mem_univ a)).elim
            · have h0 : Q.val w = 0 := by
                by_contra hne; exact hl (hsupp w (Finsupp.mem_support_iff.mpr hne))
              rw [h0]; symm
              exact Finset.sum_eq_zero fun i _ =>
                Finsupp.single_eq_of_ne (show w ≠ [i] from fun h => hl (by simp [h]))
          have hsd : shiftDiff K r Q.val = (∑ i : Fin r, Q.val [i]) • Finsupp.single [Fin.last r] 1 := by
            conv_lhs => rw [hQ_eq]
            rw [map_sum]
            calc ∑ i : Fin r, shiftDiff K r (Finsupp.single [i] (Q.val [i]))
                = ∑ i : Fin r, Q.val [i] • Finsupp.single [Fin.last r] 1 := by
                  apply Finset.sum_congr rfl; intro i _
                  simp [shiftDiff, Finsupp.linearCombination_single, shiftWord,
                    Finsupp.mapDomain_single]
              _ = (∑ i : Fin r, Q.val [i]) • Finsupp.single [Fin.last r] 1 :=
                  (Finset.sum_smul).symm
          have h0 := hshuf_deg1 _ Q.property.2
          rw [hsd, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at h0
          exact h0⟩
      invFun := fun f =>
        ⟨∑ i : Fin r, Finsupp.single [i] (f.val i), by
          refine ⟨?_, ?_⟩
          · refine Submodule.sum_mem _ fun i _ => ?_
            have : Finsupp.single [i] (f.val i) = f.val i • Finsupp.single [i] 1 := by
              simp [Finsupp.smul_single]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[i], rfl, by simp, rfl⟩)
          · change shiftDiff K r _ ∈ properShuffleSubspace K r
            rw [map_sum]
            have hsd : ∑ i : Fin r, shiftDiff K r (Finsupp.single [i] (f.val i)) =
                (∑ i : Fin r, f.val i) • Finsupp.single [Fin.last r] 1 := by
              calc ∑ i : Fin r, shiftDiff K r (Finsupp.single [i] (f.val i))
                  = ∑ i : Fin r, f.val i • Finsupp.single [Fin.last r] 1 := by
                    apply Finset.sum_congr rfl; intro i _
                    simp [shiftDiff, Finsupp.linearCombination_single, shiftWord,
                      Finsupp.mapDomain_single]
                _ = (∑ i : Fin r, f.val i) • Finsupp.single [Fin.last r] 1 :=
                    (Finset.sum_smul).symm
            rw [hsd]
            have hf0 : ∑ i : Fin r, f.val i = 0 := by
              have h := LinearMap.mem_ker.mp f.property
              rw [Fintype.linearCombination_apply] at h
              simpa using h
            rw [hf0, zero_smul]; exact Submodule.zero_mem _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun Q => by
        ext w
        simp only [Finsupp.finsetSum_apply]
        have hsupp : ∀ y ∈ Q.val.support, y.length = 1 := by
          have : ∀ P ∈ orderedSubspace K r 1, ∀ y ∈ P.support, y.length = 1 := by
            intro P hP; refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
            · rintro _ ⟨w₀, hl, _, rfl⟩ y hy
              have : y = w₀ := by by_contra h; exact Finsupp.mem_support_iff.mp hy (Finsupp.single_eq_of_ne h)
              exact this ▸ hl
            · intro y hy; simp at hy
            · intro p q _ _ hp hq y hy
              rcases Finset.mem_union.mp (Finsupp.support_add hy) with h | h
              · exact hp y h
              · exact hq y h
            · intro c p _ hp y hy; exact hp y (Finsupp.support_smul hy)
          exact this Q.val Q.property.1
        by_cases hl : w.length = 1
        · cases w with
          | nil => simp at hl
          | cons a ws =>
            have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
            subst this
            rw [Finset.sum_eq_single a]
            · simp
            · intro i _ hne; simp [Finsupp.single_eq_of_ne (show [a] ≠ [i] by simp [Ne.symm hne])]
            · intro h; exact (h (Finset.mem_univ a)).elim
        · have h0 : Q.val w = 0 := by
            by_contra hne; exact hl (hsupp w (Finsupp.mem_support_iff.mpr hne))
          rw [h0]
          exact Finset.sum_eq_zero fun i _ =>
            Finsupp.single_eq_of_ne (show w ≠ [i] from fun h => hl (by simp [h]))
      right_inv := fun f => by
        ext i; change (∑ j : Fin r, Finsupp.single [j] (f.val j)) [i] = f.val i
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [Finsupp.single_eq_of_ne (show [i] ≠ [j] by simp [Ne.symm hne])]
        · intro h; exact (h (Finset.mem_univ i)).elim }
  rw [φ.finrank_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (Fintype.linearCombination K (fun _ : Fin r => (1 : K)))
  have hrange : LinearMap.range (Fintype.linearCombination K (fun _ : Fin r => (1 : K))) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single ⟨0, hr⟩ c, ?_⟩
    simp [Fintype.linearCombination_apply]
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk
  simp at hrk
  omega

end DegZeroOne

end MO411862C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_411862_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ r n hr hn
    exact le_antisymm
      (MO411862C2Proof.finrank_le_upper hr hn)
      (MO411862C2Proof.finrank_ge_lower hr hn)
  · intro K _ _ r
    exact MO411862C2Proof.finrank_deg_zero r
  · intro K _ _ r hr
    exact MO411862C2Proof.finrank_deg_one hr
  · intro R _ x₁ x₂ x₃ t
    noncomm_ring


