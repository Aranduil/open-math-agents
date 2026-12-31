import OMAReductions.R_oeis_a317551_R1
import Mathlib

namespace OMA.P_oeis_a317551_R1_H1

open OMA.S_oeis_a317551 Finset

/-! ### Part 1: Structural properties of West's `stackSort` -/

private lemma pushStep_perm (x : ℕ) (s r : List ℕ) :
    ((pushStep x s r).1 ++ (pushStep x s r).2).Perm (x :: s ++ r) := by
  induction s generalizing r with
  | nil =>
    simp [pushStep]
  | cons y ys ih =>
    unfold pushStep
    split_ifs with h
    · have hp := ih (y :: r)
      have h2 : (x :: ys ++ y :: r).Perm (x :: y :: ys ++ r) := by
        have := (List.perm_middle (l₁ := ys) (l₂ := r) (a := y)).cons x
        simp only [List.cons_append] at this ⊢
        exact this
      exact hp.trans h2
    · exact List.Perm.refl _

private lemma stackSortAux_perm (xs s r : List ℕ) :
    (stackSortAux xs s r).Perm (xs ++ s ++ r) := by
  induction xs generalizing s r with
  | nil =>
    simp only [stackSortAux, List.nil_append]
    exact (List.Perm.append_right s (List.reverse_perm r)).trans List.perm_append_comm
  | cons x xs ih =>
    simp only [stackSortAux]
    have h1 := ih (pushStep x s r).1 (pushStep x s r).2
    have h2 := pushStep_perm x s r
    have h3 : (xs ++ (pushStep x s r).1 ++ (pushStep x s r).2).Perm (xs ++ (x :: s ++ r)) := by
      have := List.Perm.append_left xs h2
      simp only [List.append_assoc] at this ⊢
      exact this
    have h4 : (xs ++ (x :: s ++ r)).Perm (x :: xs ++ s ++ r) := by
      have := List.perm_middle (l₁ := xs) (l₂ := s ++ r) (a := x)
      simp only [List.cons_append, List.append_assoc] at this ⊢
      exact this
    exact h1.trans (h3.trans h4)

private lemma stackSort_perm (l : List ℕ) : (stackSort l).Perm l := by
  simpa [stackSort] using stackSortAux_perm l [] []

private lemma pushStep_revOut (x : ℕ) (s r pref : List ℕ) :
    pushStep x s (r ++ pref) = ((pushStep x s r).1, (pushStep x s r).2 ++ pref) := by
  induction s generalizing r with
  | nil => simp [pushStep]
  | cons y ys ih =>
    unfold pushStep
    split_ifs with h
    · simpa [List.cons_append] using ih (y :: r)
    · rfl

private lemma stackSortAux_revOut (xs s r pref : List ℕ) :
    stackSortAux xs s (r ++ pref) = pref.reverse ++ stackSortAux xs s r := by
  induction xs generalizing s r with
  | nil => simp [stackSortAux, List.reverse_append, List.append_assoc]
  | cons x xs ih =>
    simp only [stackSortAux, pushStep_revOut]
    exact ih (pushStep x s r).1 (pushStep x s r).2

private lemma pushStep_gt (m : ℕ) (s r : List ℕ) (hs : ∀ y ∈ s, y < m) :
    pushStep m s r = ([m], s.reverse ++ r) := by
  induction s generalizing r with
  | nil => simp [pushStep]
  | cons y ys ih =>
    have hy : y < m := hs y (by simp)
    have hys : ∀ z ∈ ys, z < m := fun z hz => hs z (by simp [hz])
    simp only [pushStep, hy, ↓reduceIte, ih (y :: r) hys, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private lemma pushStep_bottom (x m : ℕ) (s r : List ℕ) (hx : x < m) (hs : ∀ y ∈ s, y < m) :
    pushStep x (s ++ [m]) r = ((pushStep x s r).1 ++ [m], (pushStep x s r).2) := by
  induction s generalizing r with
  | nil =>
    have hnm : ¬ m < x := by omega
    simp [pushStep, hnm]
  | cons y ys ih =>
    have hys : ∀ z ∈ ys, z < m := fun z hz => hs z (by simp [hz])
    simp only [List.cons_append, pushStep]
    split_ifs with h
    · exact ih (y :: r) hys
    · simp [List.cons_append]

private lemma pushStep_mem_fst (x : ℕ) (s r : List ℕ) :
    ∀ y ∈ (pushStep x s r).1, y = x ∨ y ∈ s := by
  induction s generalizing r with
  | nil => simp [pushStep]
  | cons y ys ih =>
    unfold pushStep
    split_ifs with h
    · intro z hz
      rcases ih (y :: r) z hz with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (by simp [hmem])
    · intro z hz
      simp only [List.mem_cons] at hz ⊢
      rcases hz with rfl | rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hz)

private lemma stackSortAux_bottom (xs : List ℕ) (m : ℕ) (s r : List ℕ)
    (hxs : ∀ x ∈ xs, x < m) (hs : ∀ y ∈ s, y < m) :
    stackSortAux xs (s ++ [m]) r = stackSortAux xs s r ++ [m] := by
  induction xs generalizing s r with
  | nil => simp [stackSortAux, List.append_assoc]
  | cons x xs ih =>
    have hx : x < m := hxs x (by simp)
    have hxs' : ∀ z ∈ xs, z < m := fun z hz => hxs z (by simp [hz])
    simp only [stackSortAux, pushStep_bottom x m s r hx hs]
    refine ih (pushStep x s r).1 (pushStep x s r).2 hxs' ?_
    intro y hy
    rcases pushStep_mem_fst x s r y hy with rfl | hmem
    · exact hx
    · exact hs y hmem

private def runState : List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | [], s, r => (s, r)
  | x :: xs, s, r =>
    let p := pushStep x s r
    runState xs p.1 p.2

private lemma stackSortAux_append (xs ys s r : List ℕ) :
    stackSortAux (xs ++ ys) s r = stackSortAux ys (runState xs s r).1 (runState xs s r).2 := by
  induction xs generalizing s r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, stackSortAux, runState]
    exact ih (pushStep x s r).1 (pushStep x s r).2

private lemma runState_mem_fst (xs s r : List ℕ) :
    ∀ y ∈ (runState xs s r).1, y ∈ xs ∨ y ∈ s := by
  induction xs generalizing s r with
  | nil => intro y hy; exact Or.inr hy
  | cons x xs ih =>
    intro y hy
    simp only [runState] at hy
    rcases ih (pushStep x s r).1 (pushStep x s r).2 y hy with h1 | h2
    · exact Or.inl (by simp [h1])
    · rcases pushStep_mem_fst x s r y h2 with rfl | hs
      · exact Or.inl (by simp)
      · exact Or.inr hs

private lemma stackSort_split_max (L R : List ℕ) (m : ℕ)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    stackSort (L ++ m :: R) = stackSort L ++ stackSort R ++ [m] := by
  unfold stackSort
  rw [stackSortAux_append]
  set st := runState L [] []
  have hs_lt : ∀ y ∈ st.1, y < m := by
    intro y hy
    rcases runState_mem_fst L [] [] y hy with h1 | h2
    · exact hL y h1
    · simp at h2
  have hL_eq : stackSortAux L [] [] = st.2.reverse ++ st.1 := by
    have := stackSortAux_append L [] [] []
    simpa [st, stackSortAux] using this
  simp only [stackSortAux, pushStep_gt m st.1 st.2 hs_lt]
  have h1 := stackSortAux_revOut R [m] [] (st.1.reverse ++ st.2)
  have h2 := stackSortAux_bottom R m [] [] hR (by simp)
  simp only [List.nil_append] at h1 h2
  rw [h1, h2, hL_eq]
  simp [List.reverse_append, List.append_assoc]

/-! ### Part 2: Recursive fertility function `fert` and bijection with preimages -/

private def fert (l : List ℕ) : ℕ :=
  if h : l = [] then 1
  else
    let t := l.dropLast
    let m := l.getLast h
    if ∀ x ∈ t, x < m then
      ∑ i ∈ Finset.range (t.length + 1), fert (t.take i) * fert (t.drop i)
    else 0
termination_by l.length
decreasing_by
  · have hpos : 0 < l.length := List.length_pos_of_ne_nil h
    simp only [List.length_take, List.length_dropLast]
    omega
  · have hpos : 0 < l.length := List.length_pos_of_ne_nil h
    simp only [List.length_drop, List.length_dropLast]
    omega

private lemma fert_nil : fert [] = 1 := by rw [fert]; simp

private lemma fert_append_singleton (t : List ℕ) (m : ℕ) (h : ∀ x ∈ t, x < m) :
    fert (t ++ [m]) = ∑ i ∈ Finset.range (t.length + 1), fert (t.take i) * fert (t.drop i) := by
  rw [fert, dif_neg (by simp)]
  simp only [List.dropLast_concat, List.getLast_concat]
  exact if_pos h

private lemma fert_append_singleton_of_not (t : List ℕ) (m : ℕ) (h : ¬ ∀ x ∈ t, x < m) :
    fert (t ++ [m]) = 0 := by
  rw [fert, dif_neg (by simp)]
  simp only [List.dropLast_concat, List.getLast_concat]
  exact if_neg h

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) (hfin : ∀ a ∈ s, (f a).Finite) :
    Set.ncard (⋃ a ∈ (s : Set α), f a) = ∑ a ∈ s, Set.ncard (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_s : Set.PairwiseDisjoint (s : Set α) f :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hfin_s : ∀ b ∈ s, (f b).Finite := fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hdisj_a : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    have hfin_u : (⋃ b ∈ (s : Set α), f b).Finite :=
      (Finset.finite_toSet s).biUnion fun b hb => hfin_s b hb
    rw [Finset.coe_insert, Set.biUnion_insert,
      Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_u,
      Finset.sum_insert ha, ih hdisj_s hfin_s]

private lemma list_split_max {l : List ℕ} (hne : l ≠ []) (hnd : l.Nodup) :
    ∃ (L R : List ℕ) (m : ℕ), l = L ++ m :: R ∧ (∀ x ∈ L, x < m) ∧ (∀ x ∈ R, x < m) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => exact ⟨[], [], a, rfl, by simp, by simp⟩
    | cons b bs =>
      have hnd' : (b :: bs).Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ b :: bs := (List.nodup_cons.mp hnd).1
      obtain ⟨L, R, m, heq, hL, hR⟩ := ih (by simp) hnd'
      by_cases ham : a < m
      · refine ⟨a :: L, R, m, by simp [heq], ?_, hR⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ham
        · exact hL x hx
      · have hne_am : a ≠ m := by
          intro h; subst h; apply ha_not; rw [heq]; simp
        have hma : m < a := by omega
        refine ⟨[], b :: bs, a, rfl, by simp, ?_⟩
        intro x hx
        rw [heq] at hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hxL | rfl | hxR
        · exact (hL x hxL).trans hma
        · exact hma
        · exact (hR x hxR).trans hma

private lemma finite_perm_set (τ : List ℕ) :
    {σ : List ℕ | σ.Perm τ ∧ stackSort σ = τ}.Finite := by
  refine (τ.permutations.toFinset.finite_toSet).subset ?_
  intro σ hσ
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
  exact hσ.1

private lemma ncard_preimages_eq_fert (τ : List ℕ) (hnd : τ.Nodup) :
    Set.ncard {σ : List ℕ | σ.Perm τ ∧ stackSort σ = τ} = fert τ := by
  induction hn : τ.length using Nat.strong_induction_on generalizing τ with
  | h n ih =>
    cases hrev : τ.reverse with
    | nil =>
      have hτ : τ = [] := List.reverse_eq_nil_iff.mp hrev
      subst hτ
      have hset : {σ : List ℕ | σ.Perm [] ∧ stackSort σ = []} = {[]} := by
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.perm_nil]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [hset, Set.ncard_singleton, fert_nil]
    | cons m tr =>
      set t := tr.reverse
      have hτ : τ = t ++ [m] := by
        have := congrArg List.reverse hrev
        simpa [t] using this
      have ht_len : t.length + 1 = n := by
        rw [← hn, hτ]; simp
      have ht_nd : t.Nodup := by
        rw [hτ] at hnd
        exact (List.nodup_append.mp hnd).1
      by_cases hmax : ∀ x ∈ t, x < m
      · rw [hτ, fert_append_singleton t m hmax]
        let P (i : ℕ) : Set (List ℕ) :=
          {σ : List ℕ | ∃ L R, σ = L ++ m :: R ∧ L.length = i ∧
            (L.Perm (t.take i) ∧ stackSort L = t.take i) ∧
            (R.Perm (t.drop i) ∧ stackSort R = t.drop i)}
        have hdecomp : {σ : List ℕ | σ.Perm (t ++ [m]) ∧ stackSort σ = t ++ [m]} =
            ⋃ i ∈ (Finset.range (t.length + 1) : Set ℕ), P i := by
          ext σ
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, P]
          constructor
          · rintro ⟨hperm, hsort⟩
            have hσ_nd : σ.Nodup := hperm.nodup_iff.mpr (hτ ▸ hnd)
            have hσ_ne : σ ≠ [] := by
              intro h; rw [h] at hperm; exact absurd hperm.symm.length_eq (by simp)
            obtain ⟨L, R, M, hσ_eq, hL_lt, hR_lt⟩ := list_split_max hσ_ne hσ_nd
            have hss := stackSort_split_max L R M hL_lt hR_lt
            rw [← hσ_eq, hsort] at hss
            have hM : M = m := by
              have := congrArg List.reverse hss
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.cons.injEq] at this
              exact this.1.symm
            subst hM
            have hLR_sort : stackSort L ++ stackSort R = t := by
              exact List.append_cancel_right (by simpa [List.append_assoc] using hss.symm)
            have hL_len : (stackSort L).length = L.length := (stackSort_perm L).length_eq
            have hL_le : L.length ≤ t.length := by
              have := congrArg List.length hLR_sort
              simp only [List.length_append, hL_len] at this
              omega
            have hL_eq : stackSort L = t.take L.length := by
              rw [← hLR_sort, List.take_append_of_le_length (by omega),
                ← hL_len, List.take_length]
            have hR_eq : stackSort R = t.drop L.length := by
              rw [← hLR_sort, List.drop_append_of_le_length (by omega),
                ← hL_len, List.drop_length, List.nil_append]
            refine ⟨L.length, by omega, L, R, hσ_eq, rfl, ?_, ?_⟩
            · exact ⟨hL_eq ▸ (stackSort_perm L).symm, hL_eq⟩
            · exact ⟨hR_eq ▸ (stackSort_perm R).symm, hR_eq⟩
          · rintro ⟨i, hi, L, R, rfl, hlen, ⟨hLp, hLs⟩, ⟨hRp, hRs⟩⟩
            have hL_lt : ∀ x ∈ L, x < m := fun x hx =>
              hmax x (List.mem_of_mem_take (hLp.mem_iff.mp hx))
            have hR_lt : ∀ x ∈ R, x < m := fun x hx =>
              hmax x (List.mem_of_mem_drop (hRp.mem_iff.mp hx))
            constructor
            · have hp1 : (L ++ R).Perm t := by
                rw [← List.take_append_drop i t]
                exact hLp.append hRp
              have hp2 : (L ++ m :: R).Perm (m :: (L ++ R)) := List.perm_middle
              have hp3 : (m :: (L ++ R)).Perm (t ++ [m]) :=
                (hp1.cons m).trans (by simpa using (List.perm_append_comm (l₁ := [m]) (l₂ := t)))
              exact hp2.trans hp3
            · rw [stackSort_split_max L R m hL_lt hR_lt, hLs, hRs, List.take_append_drop]
        have hP_fin : ∀ i ∈ (Finset.range (t.length + 1) : Set ℕ), (P i).Finite := by
          intro i _
          refine ((finite_perm_set (t.take i)).prod (finite_perm_set (t.drop i))).image
            (fun p => p.1 ++ m :: p.2) |>.subset ?_
          rintro σ ⟨L, R, rfl, _, hL, hR⟩
          exact ⟨(L, R), ⟨hL, hR⟩, rfl⟩
        have hP_disj : Set.PairwiseDisjoint (Finset.range (t.length + 1) : Set ℕ) P := by
          intro i hi j hj hij
          rw [Function.onFun, Set.disjoint_left]
          rintro σ ⟨L₁, R₁, h1, hlen1, ⟨hLp1, _⟩, ⟨hRp1, _⟩⟩
            ⟨L₂, R₂, h2, hlen2, ⟨hLp2, _⟩, ⟨hRp2, _⟩⟩
          have hL₁_lt : ∀ x ∈ L₁, x < m := fun x hx =>
            hmax x (List.mem_of_mem_take (hLp1.mem_iff.mp hx))
          have hL₂_lt : ∀ x ∈ L₂, x < m := fun x hx =>
            hmax x (List.mem_of_mem_take (hLp2.mem_iff.mp hx))
          have hm1 : m ∉ L₁ := fun hm => lt_irrefl m (hL₁_lt m hm)
          have hm2 : m ∉ L₂ := fun hm => lt_irrefl m (hL₂_lt m hm)
          have hL_eq : L₁ = L₂ := by
            have heq : L₁ ++ m :: R₁ = L₂ ++ m :: R₂ := h1.symm.trans h2
            have hidx : (L₁ ++ m :: R₁).idxOf m = (L₂ ++ m :: R₂).idxOf m :=
              congrArg (List.idxOf m) heq
            rw [List.idxOf_append_of_notMem hm1, List.idxOf_cons_self,
              List.idxOf_append_of_notMem hm2, List.idxOf_cons_self] at hidx
            have hlen_eq : L₁.length = L₂.length := by omega
            have := congrArg (List.take L₁.length) heq
            rw [List.take_left, hlen_eq, List.take_left] at this
            exact this
          exact hij (by rw [← hlen1, ← hlen2, hL_eq])
        rw [hdecomp, ncard_biUnion_finset (Finset.range (t.length + 1)) P hP_disj
          (fun i hi => hP_fin i (Finset.mem_coe.mpr hi))]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ t.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        set A := {L : List ℕ | L.Perm (t.take i) ∧ stackSort L = t.take i}
        set B := {R : List ℕ | R.Perm (t.drop i) ∧ stackSort R = t.drop i}
        have hPi_eq : P i = (fun p : List ℕ × List ℕ => p.1 ++ m :: p.2) '' (A ×ˢ B) := by
          ext σ
          simp only [P, Set.mem_image, Set.mem_prod, A, B, Set.mem_ofPred_eq, Prod.exists]
          constructor
          · rintro ⟨L, R, rfl, _, hL, hR⟩
            exact ⟨L, R, ⟨hL, hR⟩, rfl⟩
          · rintro ⟨L, R, ⟨hL, hR⟩, rfl⟩
            have hlen : L.length = i := by
              rw [hL.1.length_eq, List.length_take, min_eq_left hi_le]
            exact ⟨L, R, rfl, hlen, hL, hR⟩
        have hinj : Set.InjOn (fun p : List ℕ × List ℕ => p.1 ++ m :: p.2) (A ×ˢ B) := by
          rintro ⟨L₁, R₁⟩ ⟨hL₁, _⟩ ⟨L₂, R₂⟩ ⟨hL₂, _⟩ heq
          dsimp only at heq
          have hlen1 : L₁.length = i := by
            rw [hL₁.1.length_eq, List.length_take, min_eq_left hi_le]
          have hlen2 : L₂.length = i := by
            rw [hL₂.1.length_eq, List.length_take, min_eq_left hi_le]
          have hL_eq : L₁ = L₂ := by
            have := congrArg (List.take i) heq
            rwa [← hlen1, List.take_left, hlen1, ← hlen2, List.take_left] at this
          subst hL_eq
          have hR_eq : R₁ = R₂ := by
            simpa using List.append_cancel_left heq
          exact Prod.ext rfl hR_eq
        rw [hPi_eq, Set.InjOn.ncard_image hinj, Set.ncard_prod]
        have htake_len : (t.take i).length < n := by simp only [List.length_take]; omega
        have hdrop_len : (t.drop i).length < n := by simp only [List.length_drop]; omega
        have htake_nd : (t.take i).Nodup := ht_nd.sublist (List.take_sublist i t)
        have hdrop_nd : (t.drop i).Nodup := ht_nd.sublist (List.drop_sublist i t)
        rw [ih _ htake_len (t.take i) htake_nd rfl, ih _ hdrop_len (t.drop i) hdrop_nd rfl]
      · rw [hτ, fert_append_singleton_of_not t m hmax]
        have hempty : {σ : List ℕ | σ.Perm (t ++ [m]) ∧ stackSort σ = t ++ [m]} = ∅ := by
          ext σ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hperm hsort
          have hσ_nd : σ.Nodup := hperm.nodup_iff.mpr (hτ ▸ hnd)
          have hσ_ne : σ ≠ [] := by
            intro h; rw [h] at hperm; exact absurd hperm.symm.length_eq (by simp)
          obtain ⟨L, R, M, hσ_eq, hL_lt, hR_lt⟩ := list_split_max hσ_ne hσ_nd
          have hss := stackSort_split_max L R M hL_lt hR_lt
          rw [← hσ_eq, hsort] at hss
          have hM : M = m := by
            have := congrArg List.reverse hss
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.cons.injEq] at this
            exact this.1.symm
          subst hM
          apply hmax
          intro x hx
          have hxσ : x ∈ σ := hperm.mem_iff.mpr (by simp [hx])
          rw [hσ_eq] at hxσ
          simp only [List.mem_append, List.mem_cons] at hxσ
          rcases hxσ with hxL | rfl | hxR
          · exact hL_lt x hxL
          · rw [hτ] at hnd
            have hdisj := (List.nodup_append.mp hnd).2.2
            exact absurd rfl (hdisj x hx x (by simp))
          · exact hR_lt x hxR
        rw [hempty, Set.ncard_empty]

/-! ### Part 3: Order-invariance and extension profiles `F τ j` -/

private lemma fert_map_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (l : List ℕ) :
    fert (l.map g) = fert l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases hrev : l.reverse with
    | nil =>
      have hl : l = [] := List.reverse_eq_nil_iff.mp hrev
      subst hl; simp [fert_nil]
    | cons m tr =>
      set t := tr.reverse
      have hl : l = t ++ [m] := by
        have := congrArg List.reverse hrev
        simpa [t] using this
      have ht_len : t.length + 1 = n := by rw [← hn, hl]; simp
      rw [hl, List.map_append, List.map_singleton]
      have hcond : (∀ x ∈ t.map g, x < g m) ↔ (∀ x ∈ t, x < m) := by
        constructor
        · intro h x hx
          exact hg.lt_iff_lt.mp (h (g x) (List.mem_map_of_mem hx))
        · intro h y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hg (h x hx)
      by_cases hmax : ∀ x ∈ t, x < m
      · rw [fert_append_singleton (t.map g) (g m) (hcond.mpr hmax),
          fert_append_singleton t m hmax, List.length_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← List.map_take, ← List.map_drop,
          ih _ (by simp only [List.length_take]; omega) (t.take i) rfl,
          ih _ (by simp only [List.length_drop]; omega) (t.drop i) rfl]
      · rw [fert_append_singleton_of_not (t.map g) (g m) (fun h => hmax (hcond.mp h)),
          fert_append_singleton_of_not t m hmax]

private lemma fert_range (n : ℕ) : fert (List.range n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [fert_nil, catalan_zero]
    | succ k =>
      rw [List.range_succ, fert_append_singleton (List.range k) k (fun x hx => List.mem_range.mp hx),
        List.length_range, catalan_succ']
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => catalan a * catalan b)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htake : (List.range k).take i = List.range i := by
        apply List.ext_getElem
        · simp [min_eq_left hi_le]
        · intro j hj1 hj2; simp
      have hdrop : (List.range k).drop i = (List.range (k - i)).map (· + i) := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2; simp [add_comm]
      rw [htake, hdrop, fert_map_strictMono (fun a b h => by omega),
        ih i (by omega), ih (k - i) (by omega)]

private def maxVal (τ : List ℕ) : ℕ := τ.foldr max 0

private lemma le_maxVal {τ : List ℕ} {x : ℕ} (hx : x ∈ τ) : x ≤ maxVal τ := by
  induction τ with
  | nil => simp at hx
  | cons a as ih =>
    simp only [maxVal, List.foldr_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private lemma maxVal_mem {τ : List ℕ} (hne : τ ≠ []) : maxVal τ ∈ τ := by
  induction τ with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [maxVal]
    | cons b bs =>
      have hfold : maxVal (a :: b :: bs) = max a (maxVal (b :: bs)) := rfl
      rw [hfold]
      rcases max_choice a (maxVal (b :: bs)) with h | h
      · rw [h]; simp
      · rw [h]; exact List.mem_cons_of_mem a (ih (by simp))

private def extList (τ : List ℕ) (j : ℕ) : List ℕ :=
  τ ++ (List.range j).map (· + (maxVal τ + 1))

private def F (τ : List ℕ) (j : ℕ) : ℕ :=
  fert (extList τ j)

private lemma fert_append_range_eq_F (τ : List ℕ) (M : ℕ) (hM : ∀ x ∈ τ, x < M) (j : ℕ) :
    fert (τ ++ (List.range j).map (· + M)) = F τ j := by
  unfold F extList
  cases τ with
  | nil =>
    simp only [List.nil_append]
    rw [fert_map_strictMono (fun a b h => by omega), fert_map_strictMono (fun a b h => by omega)]
  | cons a as =>
    have hK_lt : maxVal (a :: as) < M := hM _ (maxVal_mem (by simp))
    let K := maxVal (a :: as)
    let g : ℕ → ℕ := fun x => if x ≤ K then x else x + (M - (K + 1))
    have hg : StrictMono g := by
      intro x y hxy
      dsimp only [g]
      split_ifs <;> omega
    have hmap : ((a :: as) ++ (List.range j).map (· + (K + 1))).map g =
        (a :: as) ++ (List.range j).map (· + M) := by
      rw [List.map_append, List.map_map]
      congr 1
      · rw [List.map_congr_left (g := id) fun x hx => ?_, List.map_id]
        have hle : x ≤ K := le_maxVal hx
        simp [g, hle]
      · refine List.map_congr_left fun i _ => ?_
        dsimp only [Function.comp, g]
        have hgt : ¬ i + (K + 1) ≤ K := by omega
        rw [if_neg hgt]
        omega
    rw [← hmap, fert_map_strictMono hg]

private lemma F_zero (τ : List ℕ) : F τ 0 = fert τ := by
  simp [F, extList]

private lemma F_singleton (m j : ℕ) : F [m] j = catalan (j + 1) := by
  unfold F extList
  have hK : maxVal [m] = m := by simp [maxVal]
  rw [hK]
  have heq : [m] ++ (List.range j).map (· + (m + 1)) = (List.range (j + 1)).map (· + m) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      cases i with
      | zero => simp
      | succ r =>
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        omega
  rw [heq, fert_map_strictMono (fun a b h => by omega), fert_range]

private lemma F_append_max (A : List ℕ) (m : ℕ) (hA : ∀ x ∈ A, x < m) (j : ℕ) :
    F (A ++ [m]) j = F A (j + 1) := by
  have hm_ge : maxVal (A ++ [m]) = m := by
    apply le_antisymm
    · have hmem := maxVal_mem (show A ++ [m] ≠ [] by simp)
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact (hA _ hmem).le
      · exact hmem.le
    · exact le_maxVal (by simp)
  unfold F extList
  rw [hm_ge, List.append_assoc]
  have heq : [m] ++ (List.range j).map (· + (m + 1)) = (List.range (j + 1)).map (· + m) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      cases i with
      | zero => simp
      | succ r =>
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        omega
  rw [heq]
  exact fert_append_range_eq_F A m hA (j + 1)

private lemma F_succ (τ : List ℕ) (n : ℕ) :
    F τ (n + 1) =
      (∑ i ∈ Finset.range τ.length, fert (τ.take i) * F (τ.drop i) n) +
      (∑ r ∈ Finset.range (n + 1), F τ r * catalan (n - r)) := by
  unfold F
  have hext : extList τ (n + 1) = extList τ n ++ [n + (maxVal τ + 1)] := by
    simp [extList, List.range_succ, List.append_assoc]
  have hlt : ∀ x ∈ extList τ n, x < n + (maxVal τ + 1) := by
    intro x hx
    simp only [extList, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with hx | ⟨i, hi, rfl⟩
    · have := le_maxVal hx; omega
    · omega
  rw [hext, fert_append_singleton _ _ hlt]
  have hlen : (extList τ n).length = τ.length + n := by simp [extList]
  rw [hlen, add_assoc, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < τ.length := Finset.mem_range.mp hi
    have htake : (extList τ n).take i = τ.take i := by
      unfold extList
      exact List.take_append_of_le_length hi_lt.le
    have hdrop : (extList τ n).drop i = τ.drop i ++ (List.range n).map (· + (maxVal τ + 1)) := by
      unfold extList
      exact List.drop_append_of_le_length hi_lt.le
    rw [htake, hdrop]
    congr 1
    exact fert_append_range_eq_F (τ.drop i) (maxVal τ + 1)
      (fun x hx => Nat.lt_succ_of_le (le_maxVal (List.mem_of_mem_drop hx))) n
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have htake : (extList τ n).take (τ.length + r) = extList τ r := by
      unfold extList
      rw [List.take_append, List.take_of_length_le (by omega),
        show τ.length + r - τ.length = r by omega, ← List.map_take]
      congr 2
      apply List.ext_getElem
      · simp [min_eq_left hr_le]
      · intro j hj1 hj2; simp
    have hdrop : (extList τ n).drop (τ.length + r) =
        (List.range (n - r)).map (· + (r + (maxVal τ + 1))) := by
      unfold extList
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show τ.length + r - τ.length = r by omega, ← List.map_drop]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_drop, List.getElem_range]
        omega
    rw [htake, hdrop, fert_map_strictMono (fun a b h => by omega), fert_range]

/-! ### Part 4: The convolution identity for `F (L ++ R)` -/

private lemma fert_eq_zero_of_interior_max (L R : List ℕ) (m : ℕ)
    (hL : L ≠ []) (hL_last : L.getLast hL = m) (hR : R ≠ [])
    (hR_lt : ∀ x ∈ R, x < m) : fert (L ++ R) = 0 := by
  cases hrev : R.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hR
  | cons last R' =>
    have hR_eq : R = R'.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hR_eq, ← List.append_assoc]
    apply fert_append_singleton_of_not
    intro hall
    have hm_mem : m ∈ L := hL_last ▸ List.getLast_mem hL
    have hlast_mem : last ∈ R := by rw [hR_eq]; simp
    have h1 : m < last := hall m (List.mem_append_left _ hm_mem)
    have h2 : last < m := hR_lt last hlast_mem
    omega

private lemma F_conv (L R : List ℕ) (m : ℕ)
    (hL : L ≠ []) (hL_last : L.getLast hL = m) (hR : R ≠ [])
    (hR_lt : ∀ x ∈ R, x < m) (n : ℕ) :
    F (L ++ R) (n + 1) = ∑ i ∈ Finset.range (n + 1), F L i * F R (n - i) := by
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    rw [F_succ (L ++ R) n, List.length_append, Finset.sum_range_add]
    have hR_sum : ∑ j ∈ Finset.range R.length,
        fert ((L ++ R).take (L.length + j)) * F ((L ++ R).drop (L.length + j)) n =
        fert L * F R n := by
      cases hRl : R.length with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero hRl) hR
      | succ rl =>
        rw [Finset.sum_range_succ']
        have hrest : ∑ j ∈ Finset.range rl,
            fert ((L ++ R).take (L.length + (j + 1))) * F ((L ++ R).drop (L.length + (j + 1))) n = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_lt : j < rl := Finset.mem_range.mp hj
          have htake : (L ++ R).take (L.length + (j + 1)) = L ++ R.take (j + 1) := by
            rw [List.take_append, List.take_of_length_le (by omega),
              show L.length + (j + 1) - L.length = j + 1 by omega]
          have hRt_ne : R.take (j + 1) ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [List.length_take, List.length_nil] at this
            omega
          have hRt_lt : ∀ x ∈ R.take (j + 1), x < m := fun x hx =>
            hR_lt x (List.mem_of_mem_take hx)
          rw [htake, fert_eq_zero_of_interior_max L (R.take (j + 1)) m hL hL_last hRt_ne hRt_lt,
            zero_mul]
        rw [hrest, zero_add]
        simp
    rw [hR_sum]
    cases n with
    | zero =>
      have hL_zero : ∑ i ∈ Finset.range L.length,
          fert ((L ++ R).take i) * F ((L ++ R).drop i) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < L.length := Finset.mem_range.mp hi
        have hdrop : (L ++ R).drop i = L.drop i ++ R := List.drop_append_of_le_length hi_lt.le
        have hLd_ne : L.drop i ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hLd_last : (L.drop i).getLast hLd_ne = m := by
          rw [List.getLast_drop hLd_ne, hL_last]
        rw [hdrop, F_zero, fert_eq_zero_of_interior_max (L.drop i) R m hLd_ne hLd_last hR hR_lt,
          mul_zero]
      have hLR0 : F (L ++ R) 0 = 0 := by
        rw [F_zero]
        exact fert_eq_zero_of_interior_max L R m hL hL_last hR hR_lt
      rw [hL_zero, zero_add, show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton,
        Finset.sum_singleton, hLR0, zero_mul, add_zero, Nat.sub_zero, F_zero, F_zero]
    | succ k =>
      have hpart1 : ∑ i ∈ Finset.range L.length,
          fert ((L ++ R).take i) * F ((L ++ R).drop i) (k + 1) =
          ∑ j ∈ Finset.range (k + 1),
            (∑ i ∈ Finset.range L.length, fert (L.take i) * F (L.drop i) j) * F R (k - j) := by
        trans ∑ i ∈ Finset.range L.length,
            ∑ j ∈ Finset.range (k + 1), fert (L.take i) * F (L.drop i) j * F R (k - j)
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < L.length := Finset.mem_range.mp hi
          have htake : (L ++ R).take i = L.take i := List.take_append_of_le_length hi_lt.le
          have hdrop : (L ++ R).drop i = L.drop i ++ R := List.drop_append_of_le_length hi_lt.le
          have hLd_ne : L.drop i ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          have hLd_last : (L.drop i).getLast hLd_ne = m := by
            rw [List.getLast_drop hLd_ne, hL_last]
          rw [htake, hdrop, ih k (by omega) (L.drop i) hLd_ne hLd_last, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      have hpart2 : ∑ r ∈ Finset.range (k + 2), F (L ++ R) r * catalan (k + 1 - r) =
          ∑ j ∈ Finset.range (k + 1),
            (∑ r ∈ Finset.range (j + 1), F L r * catalan (j - r)) * F R (k - j) := by
        rw [Finset.sum_range_succ']
        have hLR0 : F (L ++ R) 0 = 0 := by
          rw [F_zero]
          exact fert_eq_zero_of_interior_max L R m hL hL_last hR hR_lt
        rw [hLR0, zero_mul, add_zero]
        have hsub : ∀ s ∈ Finset.range (k + 1),
            F (L ++ R) (s + 1) * catalan (k + 1 - (s + 1)) =
            ∑ r ∈ Finset.range (s + 1), F L r * F R (s - r) * catalan (k - s) := by
          intro s hs
          have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [ih s (by omega) L hL hL_last, show k + 1 - (s + 1) = k - s by omega, Finset.sum_mul]
        rw [Finset.sum_congr rfl hsub]
        have hreidx : ∀ f : ℕ → ℕ → ℕ,
            ∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (s + 1), f s r =
            ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (j + 1), f (k - j + r) r := by
          intro f
          let S1 := (Finset.range (k + 1)).sigma fun s => Finset.range (s + 1)
          let S2 := (Finset.range (k + 1)).sigma fun j => Finset.range (j + 1)
          calc ∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (s + 1), f s r
              = ∑ p ∈ S1, f p.1 p.2 := (Finset.sum_sigma (Finset.range (k + 1)) (fun s => Finset.range (s + 1)) (fun p => f p.1 p.2)).symm
            _ = ∑ p ∈ S2, f (k - p.1 + p.2) p.2 := by
                refine Finset.sum_bij (fun p _ => ⟨k - p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
                · rintro ⟨s, r⟩ hp
                  simp only [S1, S2, Finset.mem_sigma, Finset.mem_range] at hp ⊢
                  omega
                · rintro ⟨s₁, r₁⟩ hp1 ⟨s₂, r₂⟩ hp2 heq
                  simp only [S1, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
                  simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
                  obtain ⟨h1, h2⟩ := heq
                  subst h2
                  ext
                  · dsimp only; omega
                  · exact HEq.rfl
                · rintro ⟨j, r⟩ hp
                  simp only [S1, S2, Finset.mem_sigma, Finset.mem_range] at hp ⊢
                  refine ⟨⟨k - j + r, r⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
                  ext
                  · dsimp only; omega
                  · exact HEq.rfl
                · rintro ⟨s, r⟩ hp
                  simp only [S1, Finset.mem_sigma, Finset.mem_range] at hp
                  dsimp only
                  congr 1
                  omega
            _ = ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (j + 1), f (k - j + r) r :=
                Finset.sum_sigma (Finset.range (k + 1)) (fun j => Finset.range (j + 1)) (fun p => f (k - p.1 + p.2) p.2)
        rw [hreidx (fun s r => F L r * F R (s - r) * catalan (k - s))]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : k - j + r - r = k - j := by omega
        have h2 : k - (k - j + r) = j - r := by omega
        rw [h1, h2]
        ring
      rw [hpart1, hpart2]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [show k + 1 - 0 = k + 1 by omega, F_zero]
      have hcomb :
          (∑ j ∈ Finset.range (k + 1),
            (∑ i ∈ Finset.range L.length, fert (L.take i) * F (L.drop i) j) * F R (k - j)) +
          (∑ j ∈ Finset.range (k + 1),
            (∑ r ∈ Finset.range (j + 1), F L r * catalan (j - r)) * F R (k - j)) =
          ∑ j ∈ Finset.range (k + 1), F L (j + 1) * F R (k + 1 - (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_mul, ← F_succ L j, show k + 1 - (j + 1) = k - j by omega]
      linarith

/-! ### Part 5: Membership in any shift- and convolution-closed set `S` -/

private lemma exists_offset_mem_S (S : Set (ℕ → ℕ))
    (h0 : (fun j => catalan (j + 1)) ∈ S)
    (hshift : ∀ f ∈ S, (fun n => f (n + 1)) ∈ S)
    (hconv : ∀ f ∈ S, ∀ g ∈ S, (fun n => ∑ i ∈ Finset.range (n + 1), f i * g (n - i)) ∈ S)
    (τ : List ℕ) (hne : τ ≠ []) (hnd : τ.Nodup) :
    ∃ d : ℕ, (∀ j < d, F τ j = 0) ∧ (fun k => F τ (d + k)) ∈ S := by
  induction hn : τ.length using Nat.strong_induction_on generalizing τ with
  | h n ih =>
    obtain ⟨A, B, m, hτ, hA_lt, hB_lt⟩ := list_split_max hne hnd
    have hnd_AB : A.Nodup ∧ B.Nodup := by
      rw [hτ] at hnd
      have h1 := List.nodup_append.mp hnd
      exact ⟨h1.1, (List.nodup_cons.mp h1.2.1).2⟩
    cases B with
    | nil =>
      cases A with
      | nil =>
        refine ⟨0, by intro j hj; omega, ?_⟩
        have hEq : (fun k => F τ (0 + k)) = (fun j => catalan (j + 1)) := by
          ext k; simp [hτ, F_singleton]
        rw [hEq]
        exact h0
      | cons a as =>
        have hA_len : (a :: as).length < n := by rw [← hn, hτ]; simp
        obtain ⟨d, hdz, hdS⟩ := ih _ hA_len (a :: as) (by simp) hnd_AB.1 rfl
        have hF_eq : ∀ j, F τ j = F (a :: as) (j + 1) := by
          intro j
          rw [hτ, show (a :: as) ++ [m] = (a :: as) ++ [m] from rfl]
          exact F_append_max (a :: as) m hA_lt j
        cases d with
        | zero =>
          refine ⟨0, by intro j hj; omega, ?_⟩
          have hEq : (fun k => F τ (0 + k)) = (fun k => (fun r => F (a :: as) (0 + r)) (k + 1)) := by
            ext k; simp [hF_eq]
          rw [hEq]
          exact hshift _ hdS
        | succ d' =>
          refine ⟨d', ?_, ?_⟩
          · intro j hj
            rw [hF_eq]
            exact hdz (j + 1) (by omega)
          · have hEq : (fun k => F τ (d' + k)) = (fun k => F (a :: as) (d' + 1 + k)) := by
              ext k; rw [hF_eq]; congr 1; omega
            rw [hEq]
            exact hdS
    | cons b bs =>
      set L := A ++ [m]
      set R := b :: bs
      have hτ_LR : τ = L ++ R := by simp [L, R, hτ]
      have hL_ne : L ≠ [] := by simp [L]
      have hR_ne : R ≠ [] := by simp [R]
      have hL_last : L.getLast hL_ne = m := by simp [L]
      have hlen_sum : L.length + R.length = n := by
        rw [← List.length_append, ← hτ_LR, hn]
      have hL_len : L.length < n := by
        have : 0 < R.length := by simp [R]
        omega
      have hR_len : R.length < n := by
        have : 0 < L.length := by simp [L]
        omega
      have hL_nd : L.Nodup := by
        rw [hτ_LR] at hnd
        exact (List.nodup_append.mp hnd).1
      obtain ⟨d₁, hd₁z, hd₁S⟩ := ih _ hL_len L hL_ne hL_nd rfl
      obtain ⟨d₂, hd₂z, hd₂S⟩ := ih _ hR_len R hR_ne hnd_AB.2 rfl
      refine ⟨d₁ + d₂ + 1, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          rw [hτ_LR, F_zero]
          exact fert_eq_zero_of_interior_max L R m hL_ne hL_last hR_ne hB_lt
        | succ r =>
          rw [hτ_LR, F_conv L R m hL_ne hL_last hR_ne hB_lt r]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h1 : i < d₁
          · rw [hd₁z i h1, zero_mul]
          · rw [hd₂z (r - i) (by omega), mul_zero]
      · have hEq : (fun k => F τ (d₁ + d₂ + 1 + k)) =
            (fun k => ∑ i ∈ Finset.range (k + 1), F L (d₁ + i) * F R (d₂ + (k - i))) := by
          ext k
          rw [hτ_LR, show d₁ + d₂ + 1 + k = (d₁ + d₂ + k) + 1 by omega,
            F_conv L R m hL_ne hL_last hR_ne hB_lt (d₁ + d₂ + k)]
          rw [show d₁ + d₂ + k + 1 = d₁ + (d₂ + k + 1) by omega, Finset.sum_range_add]
          have hlow : ∑ i ∈ Finset.range d₁, F L i * F R (d₁ + d₂ + k - i) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hd₁z i (Finset.mem_range.mp hi), zero_mul]
          rw [hlow, zero_add, show d₂ + k + 1 = (k + 1) + d₂ by omega, Finset.sum_range_add]
          have hhigh : ∑ i ∈ Finset.range d₂,
              F L (d₁ + (k + 1 + i)) * F R (d₁ + d₂ + k - (d₁ + (k + 1 + i))) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hi_lt : i < d₂ := Finset.mem_range.mp hi
              have : d₁ + d₂ + k - (d₁ + (k + 1 + i)) < d₂ := by omega
              rw [hd₂z _ this, mul_zero]
          rw [hhigh, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          congr 2
          omega
        rw [hEq]
        exact hconv _ hd₁S _ hd₂S

/-! ### Part 6: Equivalence between `Equiv.Perm (Fin n)` and `List.Perm` -/

private lemma permToList_perm_range {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToList σ).Perm (List.range n) := by
  have hnd : (permToList σ).Nodup := by
    unfold permToList
    rw [List.nodup_ofFn]
    intro i j hij
    exact σ.injective (Fin.ext hij)
  have hsub : ∀ x, x ∈ permToList σ ↔ x ∈ List.range n := by
    intro x
    simp only [permToList, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact (σ i).isLt
    · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  exact (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr hsub

private lemma permToList_injective {n : ℕ} : Function.Injective (@permToList n) := by
  intro σ₁ σ₂ h
  ext i
  have hi : i.val < n := i.isLt
  have hget := congrArg (fun l => l[i.val]?) h
  simp only [permToList, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

private lemma exists_perm_of_perm_range {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n)) :
    ∃ σ : Equiv.Perm (Fin n), permToList σ = l := by
  have hlen : l.length = n := by rw [hl.length_eq, List.length_range]
  have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range
  let f : Fin n → Fin n := fun i =>
    ⟨l[i.val]'(by omega), List.mem_range.mp (hl.mem_iff.mp (List.getElem_mem (by omega)))⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simp [permToList, hlen]
  · intro i hi1 hi2
    simp [permToList, σ, f]

private lemma ncard_perm_preimages_eq_fert {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Set.ncard {σ : Equiv.Perm (Fin n) | stackSort (permToList σ) = permToList τ} =
    fert (permToList τ) := by
  have himg : permToList '' {σ : Equiv.Perm (Fin n) | stackSort (permToList σ) = permToList τ} =
      {l : List ℕ | l.Perm (permToList τ) ∧ stackSort l = permToList τ} := by
    ext l
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hsort, rfl⟩
      exact ⟨(permToList_perm_range σ).trans (permToList_perm_range τ).symm, hsort⟩
    · rintro ⟨hperm, hsort⟩
      obtain ⟨σ, rfl⟩ := exists_perm_of_perm_range (hperm.trans (permToList_perm_range τ))
      exact ⟨σ, hsort, rfl⟩
  rw [← Set.ncard_image_of_injective _ permToList_injective, himg]
  exact ncard_preimages_eq_fert (permToList τ)
    ((permToList_perm_range τ).nodup_iff.mpr List.nodup_range)

/-! ### Part 7: Main proof of `OMA.R_oeis_a317551_R1.H1` -/

private lemma main_H1 : OMA.R_oeis_a317551_R1.H1 := by
  intro S h0 hshift hconv k hk hfert
  obtain ⟨n, τ, hcard⟩ := hfert
  rw [ncard_perm_preimages_eq_fert τ] at hcard
  cases n with
  | zero =>
    have hτ : permToList τ = [] := by simp [permToList]
    rw [hτ, fert_nil] at hcard
    exact ⟨fun j => catalan (j + 1), h0, by simp [← hcard, catalan_one]⟩
  | succ m =>
    have hne : permToList τ ≠ [] := by
      intro h; have := congrArg List.length h; simp [permToList] at this
    have hnd : (permToList τ).Nodup :=
      (permToList_perm_range τ).nodup_iff.mpr List.nodup_range
    obtain ⟨d, hdz, hdS⟩ := exists_offset_mem_S S h0 hshift hconv (permToList τ) hne hnd
    have hd0 : d = 0 := by
      by_contra hne0
      have h0_lt : 0 < d := Nat.pos_of_ne_zero hne0
      have hz := hdz 0 h0_lt
      rw [F_zero, hcard] at hz
      omega
    subst hd0
    exact ⟨fun r => F (permToList τ) (0 + r), hdS, by simp [F_zero, hcard]⟩

end OMA.P_oeis_a317551_R1_H1

theorem OMA.solution : OMA.R_oeis_a317551_R1.H1 :=
  OMA.P_oeis_a317551_R1_H1.main_H1
