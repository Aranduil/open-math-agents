import OMAReductions.R_ltl_in_ctl_decidable_R1
import Mathlib

-- Credit: @bigdegenenergy

/-
Agreement at a supplied rank is decidable.
1. A finite system has a finite node system of computable size with the same path masks. The nodes
   carry a finite memory: an ordered list of breakpoint pairs. A lexicographic value drops at each
   green step, so no bad run survives the change of representatives.
2. The masks fix all formulas of the given rank and the universal truth of the input formula.
3. The search over number-coded systems of that size is a bounded arithmetic formula, and the
   evaluation of such formulas is primitive recursive.
-/


namespace OMA.P_ltl_in_ctl_decidable_R1_H2
open Classical Set
section A
variable {X Q C : Type}

abbrev Nd (Q : Type) := Set Q × Set Q

noncomputable def upd (δ : Set Q → Set Q) (Acc : Set Q) (a : Nd Q) : Nd Q :=
  if δ (a.2 ∩ a.1) ∪ (δ a.1 ∩ Acc) = δ a.1 then (δ a.1, ∅)
  else (δ a.1, δ (a.2 ∩ a.1) ∪ (δ a.1 ∩ Acc))

lemma upd_fst (δ : Set Q → Set Q) (Acc : Set Q) (a : Nd Q) : (upd δ Acc a).1 = δ a.1 := by
  unfold upd; split_ifs <;> rfl

noncomputable def ins (a : Nd Q) (l : List (Nd Q)) : List (Nd Q) :=
  if a.1 ∈ l.map Prod.fst then l else a :: l

noncomputable def st (δ : Set Q → Set Q) (Acc : Set Q) : List (Nd Q) → List (Nd Q)
  | [] => []
  | a :: l => ins (upd δ Acc a) (st δ Acc l)

noncomputable def news : List (Nd Q) → List (Nd Q) → List (Nd Q)
  | [], r => r
  | a :: l, r => ins (a.2, ∅) (news l r)

noncomputable def mem (δ : Set Q → Set Q) (Acc : Set Q) (l : List (Nd Q)) : List (Nd Q) :=
  ins (univ, ∅) (news (st δ Acc l) (st δ Acc l))

lemma ins_suffix (a : Nd Q) (l : List (Nd Q)) : l <:+ ins a l := by
  unfold ins; split_ifs
  · exact List.suffix_rfl
  · exact List.suffix_cons _ _

lemma ins_has (a : Nd Q) (l : List (Nd Q)) : ∃ b ∈ ins a l, b.1 = a.1 := by
  unfold ins; split_ifs with h
  · obtain ⟨b, hb, h⟩ := List.mem_map.1 h
    exact ⟨b, hb, h⟩
  · exact ⟨a, by simp, rfl⟩

lemma ins_nodup (a : Nd Q) (l : List (Nd Q)) (h : (l.map Prod.fst).Nodup) :
    ((ins a l).map Prod.fst).Nodup := by
  unfold ins; split_ifs with h1
  · exact h
  · simpa using ⟨by simpa using h1, h⟩

lemma st_nodup (δ : Set Q → Set Q) (Acc : Set Q) (l : List (Nd Q)) :
    ((st δ Acc l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [st]
  | cons a l ih => exact ins_nodup _ _ ih

lemma news_nodup (l r : List (Nd Q)) (h : (r.map Prod.fst).Nodup) :
    ((news l r).map Prod.fst).Nodup := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ins_nodup _ _ ih

lemma news_suffix (l r : List (Nd Q)) : r <:+ news l r := by
  induction l with
  | nil => exact List.suffix_rfl
  | cons a l ih => exact ih.trans (ins_suffix _ _)

lemma news_has (l r : List (Nd Q)) (a : Nd Q) (h : a ∈ l) : ∃ b ∈ news l r, b.1 = a.2 := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ins_has (a.2, ∅) _
    · obtain ⟨b, hb, e⟩ := ih h
      exact ⟨b, (ins_suffix _ _).subset hb, e⟩

lemma mem_nodup (δ : Set Q → Set Q) (Acc : Set Q) (l : List (Nd Q)) :
    ((mem δ Acc l).map Prod.fst).Nodup := ins_nodup _ _ (news_nodup _ _ (st_nodup _ _ _))

lemma mem_suffix (δ : Set Q → Set Q) (Acc : Set Q) (l : List (Nd Q)) :
    st δ Acc l <:+ mem δ Acc l := (news_suffix _ _).trans (ins_suffix _ _)

lemma mem_has (δ : Set Q → Set Q) (Acc : Set Q) (l : List (Nd Q)) (a : Nd Q)
    (h : a ∈ st δ Acc l) : ∃ b ∈ mem δ Acc l, b.1 = a.2 := by
  obtain ⟨b, hb, e⟩ := news_has _ (st δ Acc l) a h
  exact ⟨b, (ins_suffix _ _).subset hb, e⟩

lemma st_len (δ : Set Q → Set Q) (Acc : Set Q) (l : List (Nd Q)) :
    (st δ Acc l).length ≤ l.length := by
  induction l with
  | nil => simp [st]
  | cons a l ih =>
    simp only [st, ins]; split_ifs <;> simp <;> omega

lemma st_suffix (δ : Set Q → Set Q) (Acc : Set Q) (l1 l2 : List (Nd Q)) :
    st δ Acc l2 <:+ st δ Acc (l1 ++ l2) := by
  induction l1 with
  | nil => exact List.suffix_rfl
  | cons a l ih => exact ih.trans (ins_suffix _ _)

-- position fact
def Suf (L : List (Nd Q)) (r : Q) (W : Set Q) (p : ℕ) : Prop :=
  ∃ l1 a l2, L = l1 ++ a :: l2 ∧ l2.length = p ∧ r ∈ a.1 ∧ a.1 ⊆ W

lemma suf_of_mem {L : List (Nd Q)} {r : Q} {W : Set Q} {b : Nd Q} (hb : b ∈ L) (h : r ∈ b.1)
    (hW : b.1 ⊆ W) : ∃ p, Suf L r W p := by
  obtain ⟨l1, l2, e⟩ := List.append_of_mem hb
  exact ⟨_, l1, b, l2, e, rfl, h, hW⟩

lemma suf_len_lt {L M : List (Nd Q)} {r : Q} {W : Set Q} {b : Nd Q} (hM : M <:+ L)
    (hb : b ∈ M) (h : r ∈ b.1) (hW : b.1 ⊆ W) : ∃ p < M.length, Suf L r W p := by
  obtain ⟨l1, l2, e⟩ := List.append_of_mem hb
  obtain ⟨l0, e0⟩ := hM
  refine ⟨l2.length, ?_, l0 ++ l1, b, l2, ?_, rfl, h, hW⟩
  · rw [e]; simp; omega
  · rw [← e0, e]; simp

lemma step_fact (δ : Set Q → Set Q) (Acc : Set Q) (l1 l2 : List (Nd Q)) (a : Nd Q) (r : Q)
    (W : Set Q) (h : r ∈ δ a.1) (hW : δ a.1 ⊆ W) :
    (∃ p < l2.length, Suf (mem δ Acc (l1 ++ a :: l2)) r W p) ∨
    ((st δ Acc l2).length = l2.length ∧ st δ Acc (a :: l2) = upd δ Acc a :: st δ Acc l2 ∧
      ∃ l1', mem δ Acc (l1 ++ a :: l2) = l1' ++ upd δ Acc a :: st δ Acc l2) := by
  have hs : st δ Acc (a :: l2) <:+ mem δ Acc (l1 ++ a :: l2) :=
    (st_suffix _ _ _ _).trans (mem_suffix _ _ _)
  by_cases hk : (upd δ Acc a).1 ∈ (st δ Acc l2).map Prod.fst
  · left
    have e : st δ Acc (a :: l2) = st δ Acc l2 := by simp only [st, ins, if_pos hk]
    rw [e] at hs
    obtain ⟨b, hb, hh⟩ := List.mem_map.1 hk
    rw [upd_fst] at hh
    obtain ⟨p, hp, h'⟩ := suf_len_lt (r := r) (W := W) hs hb (hh ▸ h) (hh ▸ hW)
    exact ⟨p, hp.trans_le (st_len _ _ _), h'⟩
  · have e : st δ Acc (a :: l2) = upd δ Acc a :: st δ Acc l2 := by
      simp only [st, ins, if_neg hk]
    rw [e] at hs
    obtain ⟨l0, e0⟩ := hs
    rcases (st_len δ Acc l2).lt_or_eq with hl | hl
    · left
      exact ⟨_, hl, l0, _, _, e0.symm, rfl, by rwa [upd_fst], by rwa [upd_fst]⟩
    · right
      exact ⟨hl, e, l0, e0.symm⟩

-- the combinatorial heart: a value that drops on each green step excludes such runs
lemma heart [Finite Q] (Acc : Set Q) (L : ℕ → List (Nd Q)) (δ : ℕ → Set Q → Set Q) (ρ : ℕ → Q)
    (hL : ∀ t, L (t+1) = mem (δ t) Acc (L t))
    (hδ : ∀ t S, ρ t ∈ S → ρ (t+1) ∈ δ t S) (hm : ∀ t, Monotone (δ t))
    (hA : ∀ T, ∃ t ≥ T, ρ t ∈ Acc)
    (c : ℕ → List (Nd Q) → ℕ)
    (hc : ∀ t l1 a l2, L t = l1 ++ a :: l2 → ρ t ∈ a.1 → (st (δ t) Acc l2).length = l2.length →
      st (δ t) Acc (a :: l2) = upd (δ t) Acc a :: st (δ t) Acc l2 →
      c (t+1) (upd (δ t) Acc a :: st (δ t) Acc l2) ≤ c t (a :: l2) ∧
      (δ t (a.2 ∩ a.1) ∪ (δ t a.1 ∩ Acc) = δ t a.1 →
        c (t+1) (upd (δ t) Acc a :: st (δ t) Acc l2) < c t (a :: l2))) :
    ∀ (k T : ℕ) (W : ℕ → Set Q), (∀ t ≥ T, (W t).ncard ≤ k) → (∀ t ≥ T, δ t (W t) ⊆ W (t+1)) →
      (∃ p, Suf (L T) (ρ T) (W T) p) → False := by
  intro k
  induction k with
  | zero =>
    intro T W h1 _ ⟨p, l1, a, l2, _, _, h, h'⟩
    have := h1 T le_rfl
    rw [Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at this
    exact (this ▸ h' h : ρ T ∈ (∅ : Set Q))
  | succ k ih =>
    intro T W h1 h2 hex
    have hex' : ∃ p, ∃ t ≥ T, Suf (L t) (ρ t) (W t) p := by
      obtain ⟨p, h⟩ := hex; exact ⟨p, T, le_rfl, h⟩
    obtain ⟨t1, ht1, l1, a, l2, e, hp, hr, hW⟩ := Nat.find_spec hex'
    have hmin : ∀ p < Nat.find hex', ∀ t ≥ T, ¬ Suf (L t) (ρ t) (W t) p := by
      intro p hp t ht h; exact Nat.find_min hex' hp ⟨t, ht, h⟩
    set p := Nat.find hex' with hpdef
    let AB : ℕ → Nd Q × List (Nd Q) := fun k => Nat.rec (a, l2)
      (fun i x => (upd (δ (t1+i)) Acc x.1, st (δ (t1+i)) Acc x.2)) k
    have AB0 : AB 0 = (a, l2) := rfl
    have ABs : ∀ i, AB (i+1) = (upd (δ (t1+i)) Acc (AB i).1, st (δ (t1+i)) Acc (AB i).2) :=
      fun i => rfl
    have inv : ∀ i, (∃ l1, L (t1+i) = l1 ++ (AB i).1 :: (AB i).2) ∧ (AB i).2.length = p ∧
        ρ (t1+i) ∈ (AB i).1.1 ∧ (AB i).1.1 ⊆ W (t1+i) := by
      intro i
      induction i with
      | zero => exact ⟨⟨l1, e⟩, hp, hr, hW⟩
      | succ i ih =>
        obtain ⟨⟨l1, e⟩, hp, hr, hW⟩ := ih
        have r1 := hδ _ _ hr
        have r2 : δ (t1+i) (AB i).1.1 ⊆ W (t1+i+1) := (hm _ hW).trans (h2 _ (by omega))
        rcases step_fact (δ (t1+i)) Acc l1 (AB i).2 (AB i).1 _ _ r1 r2 with ⟨p', hp', h⟩ | ⟨h3, h4, h5⟩
        · rw [← e, ← hL] at h
          exact absurd h (hmin p' (hp ▸ hp') _ (by omega))
        · rw [← e, ← hL] at h5
          rw [ABs]
          exact ⟨h5, h3.trans hp, by rw [upd_fst]; exact r1, by rw [upd_fst]; exact r2⟩
    have keep : ∀ i, (st (δ (t1+i)) Acc (AB i).2).length = (AB i).2.length ∧
        st (δ (t1+i)) Acc ((AB i).1 :: (AB i).2) = upd (δ (t1+i)) Acc (AB i).1 ::
          st (δ (t1+i)) Acc (AB i).2 := by
      intro i
      obtain ⟨⟨l1, e⟩, hp, hr, hW⟩ := inv i
      have r1 := hδ _ _ hr
      have r2 : δ (t1+i) (AB i).1.1 ⊆ W (t1+i+1) := (hm _ hW).trans (h2 _ (by omega))
      rcases step_fact (δ (t1+i)) Acc l1 (AB i).2 (AB i).1 _ _ r1 r2 with ⟨p', hp', h⟩ | ⟨h3, h4, h5⟩
      · rw [← e, ← hL] at h
        exact absurd h (hmin p' (hp ▸ hp') _ (by omega))
      · exact ⟨h3, h4⟩
    let v : ℕ → ℕ := fun i => c (t1+i) ((AB i).1 :: (AB i).2)
    have hv : ∀ i, v (i+1) ≤ v i ∧ (δ (t1+i) ((AB i).1.2 ∩ (AB i).1.1) ∪ (δ (t1+i) (AB i).1.1 ∩ Acc)
        = δ (t1+i) (AB i).1.1 → v (i+1) < v i) := by
      intro i
      obtain ⟨⟨l1, e⟩, hp, hr, hW⟩ := inv i
      exact hc _ _ _ _ e hr (keep i).1 (keep i).2
    have anti : Antitone v := antitone_nat_of_succ_le fun i => (hv i).1
    obtain ⟨i0, hi0⟩ : ∃ i0, ∀ i ≥ i0, δ (t1+i) ((AB i).1.2 ∩ (AB i).1.1) ∪
        (δ (t1+i) (AB i).1.1 ∩ Acc) ≠ δ (t1+i) (AB i).1.1 := by
      have hne : ∃ n, ∃ i, v i = n := ⟨_, 0, rfl⟩
      obtain ⟨i0, h0⟩ := Nat.find_spec hne
      refine ⟨i0, fun i hi h => ?_⟩
      have := (hv i).2 h
      have := anti hi
      exact Nat.find_min hne (m := v (i+1)) (by omega) ⟨_, rfl⟩
    have ng : ∀ i ≥ i0, (AB (i+1)).1 = (δ (t1+i) (AB i).1.1,
        δ (t1+i) ((AB i).1.2 ∩ (AB i).1.1) ∪ (δ (t1+i) (AB i).1.1 ∩ Acc)) := by
      intro i hi
      rw [ABs]; simp only [upd, if_neg (hi0 i hi)]
    obtain ⟨t2, ht2, hacc⟩ := hA (t1 + i0 + 1)
    obtain ⟨i1, rfl⟩ : ∃ i1, t2 = t1 + (i1 + 1) := ⟨t2 - t1 - 1, by omega⟩
    have hin : ∀ j, ρ (t1 + (i1 + 1 + j)) ∈ (AB (i1+1+j)).1.2 := by
      intro j
      induction j with
      | zero =>
        have := (inv (i1+1)).2.2.1
        simp only [Nat.add_zero]
        rw [ng i1 (by omega)] at this ⊢
        exact Or.inr ⟨this, hacc⟩
      | succ j ih =>
        rw [← Nat.add_assoc (i1+1) j 1, ng _ (by omega)]
        exact Or.inl (hδ _ _ ⟨ih, (inv _).2.2.1⟩)
    refine ih (t1 + (i1+1)) (fun t => (AB (t - t1)).1.2) ?_ ?_ ?_
    · intro t ht
      obtain ⟨j, rfl⟩ : ∃ j, t = t1 + (j + 1) := ⟨t - t1 - 1, by omega⟩
      have a1 := h1 (t1+(j+1)) (by omega)
      have a2 := (inv (j+1)).2.2.2
      have a3 : (AB (j+1)).1.2 ⊂ (AB (j+1)).1.1 := by
        rw [ng j (by omega)]
        refine lt_of_le_of_ne ?_ (hi0 j (by omega))
        exact Set.union_subset (hm _ Set.inter_subset_right) Set.inter_subset_left
      have := Set.ncard_lt_ncard (a3.trans_subset a2) (Set.toFinite _)
      simp only [Nat.add_sub_cancel_left]
      omega
    · intro t ht
      obtain ⟨j, rfl⟩ : ∃ j, t = t1 + (j + 1) := ⟨t - t1 - 1, by omega⟩
      have a3 : (AB (j+1)).1.2 ⊆ (AB (j+1)).1.1 := by
        rw [ng j (by omega)]
        exact Set.union_subset (hm _ Set.inter_subset_right) Set.inter_subset_left
      have e1 : t1 + (j+1) - t1 = j+1 := by omega
      have e2 : t1 + (j+1) + 1 - t1 = j+1+1 := by omega
      simp only [e1, e2]
      rw [ng (j+1) (by omega), Set.inter_eq_left.2 a3]
      exact Set.subset_union_left
    · have h5 : (AB (i1+1)).1 ∈ st (δ (t1+i1)) Acc (L (t1+i1)) := by
        obtain ⟨⟨l1, e⟩, -⟩ := inv i1
        rw [e, ABs]
        apply (st_suffix _ _ _ _).subset
        rw [(keep i1).2]; simp
      obtain ⟨b, hb, hh⟩ := mem_has _ _ _ _ h5
      rw [← hL] at hb
      have := hin 0
      simp only [Nat.add_zero] at this
      exact suf_of_mem (b := b) hb (hh ▸ this) (by simp [hh])
end A
section A2
variable {X Q C : Type}

def codeL (β : ℕ) (u : Nd Q → ℕ) : List (Nd Q) → ℕ
  | [] => 0
  | a :: l => β * codeL β u l + u a

lemma code_st (β : ℕ) (u u' : Nd Q → ℕ) (δ : Set Q → Set Q) (Acc : Set Q)
    (h : ∀ a, u' (upd δ Acc a) ≤ u a) (l : List (Nd Q))
    (hl : (st δ Acc l).length = l.length) : codeL β u' (st δ Acc l) ≤ codeL β u l := by
  induction l with
  | nil => simp [st, codeL]
  | cons a l ih =>
    have h1 := st_len δ Acc l
    simp only [st, ins] at hl ⊢
    split_ifs at hl ⊢ with h2
    · simp at hl; omega
    · simp at hl
      simp only [codeL]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih hl)) (h a)

lemma code_suffix (β : ℕ) (u u' : Nd Q → ℕ) (h : ∀ a, u a < β) (h' : ∀ a, u' a < β)
    (l1 l2 : List (Nd Q)) (hl : codeL β u (l1 ++ l2) ≤ codeL β u' (l1 ++ l2)) :
    codeL β u l2 ≤ codeL β u' l2 := by
  induction l1 with
  | nil => exact hl
  | cons a l ih =>
    apply ih
    simp only [List.cons_append, codeL] at hl
    by_contra hc
    have h1 : β * (codeL β u' (l ++ l2) + 1) ≤ β * codeL β u (l ++ l2) :=
      Nat.mul_le_mul_left β (by omega)
    have h2 := h' a
    rw [Nat.mul_add] at h1
    omega

abbrev Mm (Q : Type) := {l : List (Nd Q) // (l.map Prod.fst).Nodup}

lemma ncard_le_c {α : Type} [Finite α] (s : Set α) : s.ncard ≤ Nat.card α := by
  rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

theorem thmA [Finite X] [Finite Q] (P : X → C) (R : X → Q → X → Q → Prop) (Acc : Set Q)
    (hR : ∀ (x : ℕ → X) (q : ℕ → Q), (∀ i, R (x i) (q i) (x (i+1)) (q (i+1))) →
      (∀ T, ∃ t ≥ T, q t ∈ Acc) → False) :
    ∃ (rep : {cm : C × Mm Q // ∃ x, P x = cm.1} → X)
      (g : {cm : C × Mm Q // ∃ x, P x = cm.1} → X → {cm : C × Mm Q // ∃ x, P x = cm.1}),
      (∀ n, P (rep n) = n.1.1) ∧ (∀ n y, (g n y).1.1 = P y) ∧
      ∀ (n : ℕ → {cm : C × Mm Q // ∃ x, P x = cm.1}) (y : ℕ → X) (q : ℕ → Q),
        (∀ i, n (i+1) = g (n i) (y i)) → (∀ i, R (rep (n i)) (q i) (y i) (q (i+1))) →
        (∀ T, ∃ t ≥ T, q t ∈ Acc) → False := by
  classical
  have := Fintype.ofFinite Q
  let G : X × Q → X × Q → Prop := fun z z' => z'.2 ∈ Acc ∧ ∃ (k : ℕ) (p : ℕ → X × Q),
    p 0 = z ∧ p (k+1) = z' ∧ ∀ i ≤ k, R (p i).1 (p i).2 (p (i+1)).1 (p (i+1)).2
  have G1 : ∀ z z1, R z.1 z.2 z1.1 z1.2 → z1.2 ∈ Acc → G z z1 := by
    intro z z1 h ha
    refine ⟨ha, 0, fun i => if i = 0 then z else z1, by simp, by simp, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using h
  have G2 : ∀ z z1 z', R z.1 z.2 z1.1 z1.2 → G z1 z' → G z z' := by
    rintro z z1 z' h ⟨ha, k, p, h0, h1, h2⟩
    refine ⟨ha, k+1, fun i => Nat.casesOn i z p, rfl, h1, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [h0] using h
    | succ i => exact h2 i (by omega)
  have G0 : ∀ z, ¬ G z z := by
    rintro z ⟨ha, k, p, h0, h1, h2⟩
    refine hR (fun i => (p (i % (k+1))).1) (fun i => (p (i % (k+1))).2) ?_ ?_
    · intro i
      have hlt : i % (k+1) < k+1 := Nat.mod_lt i (by omega)
      have := h2 (i % (k+1)) (by omega)
      by_cases hk : i % (k+1) = k
      · have e : (i+1) % (k+1) = 0 := by rw [Nat.add_mod, hk]; simp
        rw [hk, h1, ← h0] at this
        simp only [e, hk]; exact this
      · have e : (i+1) % (k+1) = i % (k+1) + 1 := by
          rw [Nat.add_mod]
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · omega
          · rw [Nat.mod_eq_of_lt (by omega : 1 < k+1), Nat.mod_eq_of_lt (by omega)]
        simp only [e]; exact this
    · intro T
      refine ⟨T * (k+1), Nat.le_mul_of_pos_right _ (Nat.succ_pos k), ?_⟩
      simp only [Nat.mul_mod_left, h0]; exact ha
  let F : X × Q → ℕ := fun z => {z' | G z z'}.ncard
  have F1 : ∀ z z1, R z.1 z.2 z1.1 z1.2 → F z1 ≤ F z := fun z z1 h =>
    Set.ncard_le_ncard (fun z' h' => G2 z z1 z' h h') (Set.toFinite _)
  have F2 : ∀ z z1, R z.1 z.2 z1.1 z1.2 → z1.2 ∈ Acc → F z1 + 1 ≤ F z := fun z z1 h ha =>
    Set.ncard_lt_ncard ⟨fun z' h' => G2 z z1 z' h h', fun hh => G0 z1 (hh (G1 z z1 h ha))⟩
      (Set.toFinite _)
  let u : X → Nd Q → ℕ := fun x a => Finset.univ.sup fun q =>
    if q ∈ a.1 then F (x, q) + (if q ∈ a.2 then 1 else 0) else 0
  have ule : ∀ x a q, q ∈ a.1 → F (x, q) + (if q ∈ a.2 then 1 else 0) ≤ u x a := by
    intro x a q h
    have := Finset.le_sup (f := fun q =>
      if q ∈ a.1 then F (x, q) + (if q ∈ a.2 then 1 else 0) else 0) (Finset.mem_univ q)
    simpa [h] using this
  obtain ⟨β, hβ⟩ : ∃ β, ∀ x a, u x a < β := by
    refine ⟨Nat.card (X × Q) + 2, fun x a => ?_⟩
    refine (Finset.sup_lt_iff (by simp)).2 fun q _ => ?_
    have : F (x, q) ≤ Nat.card (X × Q) := ncard_le_c _
    split_ifs <;> omega
  let δ : X → X → Set Q → Set Q := fun x y S => {q' | ∃ q ∈ S, R x q y q'}
  have U1 : ∀ x y a, u y (upd (δ x y) Acc a) ≤ u x a ∧
      (δ x y (a.2 ∩ a.1) ∪ (δ x y a.1 ∩ Acc) = δ x y a.1 → (δ x y a.1).Nonempty →
        u y (upd (δ x y) Acc a) < u x a) := by
    intro x y a
    have key : ∀ q' ∈ δ x y (a.2 ∩ a.1) ∪ (δ x y a.1 ∩ Acc), F (y, q') + 1 ≤ u x a := by
      rintro q' (⟨q, hq, h⟩ | ⟨⟨q, hq, h⟩, ha⟩)
      · have h1 := ule x a q hq.2
        have h2 := F1 (x,q) (y,q') h
        rw [if_pos hq.1] at h1; omega
      · have h1 := ule x a q hq
        have h2 := F2 (x,q) (y,q') h ha
        omega
    have key2 : ∀ q' ∈ δ x y a.1, F (y, q') ≤ u x a := by
      rintro q' ⟨q, hq, h⟩
      have h1 := ule x a q hq
      have h2 := F1 (x,q) (y,q') h
      omega
    constructor
    · refine Finset.sup_le fun q _ => ?_
      unfold upd
      split_ifs with h1 h2 h3 h4 h5 <;> simp_all
    · intro hg ⟨q0, hq0⟩
      have h0 : 0 < u x a := by have := key q0 (by rw [hg]; exact hq0); omega
      refine (Finset.sup_lt_iff (by simpa using h0)).2 fun q _ => ?_
      unfold upd
      rw [if_pos hg]
      by_cases hq : q ∈ δ x y a.1
      · have := key q (by rw [hg]; exact hq)
        simp [hq]; omega
      · simp [hq]; omega
  have hrep : ∀ n : {cm : C × Mm Q // ∃ x, P x = cm.1}, ∃ x, P x = n.1.1 ∧
      ∀ y, P y = n.1.1 → codeL β (u x) n.1.2.1 ≤ codeL β (u y) n.1.2.1 := by
    intro n
    have hex : ∃ k, ∃ x, P x = n.1.1 ∧ codeL β (u x) n.1.2.1 = k := by
      obtain ⟨x, hx⟩ := n.2; exact ⟨_, x, hx, rfl⟩
    obtain ⟨x, hx, e⟩ := Nat.find_spec hex
    exact ⟨x, hx, fun y hy => e ▸ Nat.find_min' hex ⟨y, hy, rfl⟩⟩
  choose rep rep1 rep2 using hrep
  refine ⟨rep, fun n y => ⟨(P y, ⟨mem (δ (rep n) y) Acc n.1.2.1, mem_nodup _ _ _⟩), y, rfl⟩,
    rep1, fun _ _ => rfl, ?_⟩
  intro n y q hn hq hA
  refine heart Acc (fun t => (n (t+1)).1.2.1) (fun t => δ (rep (n (t+1))) (y (t+1)))
    (fun t => q (t+1)) ?_ ?_ ?_ ?_ (fun t l => codeL β (u (rep (n (t+1)))) l) ?_
    (Nat.card Q) 0 (fun _ => univ) ?_ ?_ ?_
  · intro t; try simp only
    rw [hn (t+1)]
  · intro t S h; exact ⟨_, h, hq (t+1)⟩
  · intro t S S' h q' ⟨q, h1, h2⟩; exact ⟨q, h h1, h2⟩
  · intro T; obtain ⟨t, h1, h2⟩ := hA (T+1)
    obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    exact ⟨s, by omega, h2⟩
  · intro t l1 a l2 e hr h1 h2
    try simp only at e hr h1 h2 ⊢
    have h3 : codeL β (u (rep (n (t+1+1))))
          (upd (δ (rep (n (t+1))) (y (t+1))) Acc a :: st (δ (rep (n (t+1))) (y (t+1))) Acc l2)
        ≤ codeL β (u (y (t+1)))
          (upd (δ (rep (n (t+1))) (y (t+1))) Acc a :: st (δ (rep (n (t+1))) (y (t+1))) Acc l2) := by
      have e1 : (n (t+1+1)).1.2.1 = mem (δ (rep (n (t+1))) (y (t+1))) Acc (l1 ++ a :: l2) := by
        rw [hn (t+1), ← e]
      have e2 : P (y (t+1)) = (n (t+1+1)).1.1 := by rw [hn (t+1)]
      have h4 := rep2 (n (t+1+1)) _ e2
      obtain ⟨l0, e0⟩ := (st_suffix (δ (rep (n (t+1))) (y (t+1))) Acc l1 (a :: l2)).trans
        (mem_suffix _ Acc _)
      rw [e1, ← e0, h2] at h4
      exact code_suffix β _ _ (hβ _) (hβ _) _ _ h4
    have h5 := code_st β (u (rep (n (t+1)))) (u (y (t+1))) (δ (rep (n (t+1))) (y (t+1))) Acc
      (fun a => (U1 _ _ a).1) l2 h1
    have h6 := U1 (rep (n (t+1))) (y (t+1)) a
    have h7 := Nat.mul_le_mul_left β h5
    simp only [codeL] at h3 ⊢
    refine ⟨by have := h6.1; omega, fun hg => ?_⟩
    have := h6.2 hg ⟨_, _, hr, hq (t+1)⟩
    omega
  · intro t _; exact ncard_le_c _
  · intro t _; exact Set.subset_univ _
  · have h1 : ∃ b ∈ (n 1).1.2.1, b.1 = univ := by
      rw [hn 0]; exact ins_has (univ, ∅) _
    obtain ⟨b, hb, e⟩ := h1
    exact suf_of_mem hb (by rw [e]; trivial) (Set.subset_univ _)
end A2
section B
open OMA.S_ltl_in_ctl_decidable

-- one step evaluation of a formula from the truth values at the next point
def ev (a : ℕ → Prop) (w : LTL → Prop) : LTL → Prop
  | .tt => True
  | .atom p => a p
  | .not φ => ¬ ev a w φ
  | .and φ ψ => ev a w φ ∧ ev a w ψ
  | .next φ => w φ
  | .until φ ψ => ev a w ψ ∨ (ev a w φ ∧ w (.until φ ψ))

lemma until_unfold (α β : LTL) (tr : ℕ → ℕ → Prop) :
    evalLTL (.until α β) tr ↔ evalLTL β tr ∨
      (evalLTL α tr ∧ evalLTL (.until α β) (fun i => tr (i+1))) := by
  constructor
  · rintro ⟨k, h1, h2⟩
    cases k with
    | zero => left; simpa using h1
    | succ k =>
      right
      refine ⟨by simpa using h2 0 (by omega), k, ?_, fun j hj => ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1] using h1
      · simpa [Nat.add_assoc, Nat.add_comm 1] using h2 (j+1) (by omega)
  · rintro (h | ⟨h, k, h1, h2⟩)
    · exact ⟨0, by simpa using h, fun j hj => absurd hj (by omega)⟩
    · refine ⟨k+1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h1, fun j hj => ?_⟩
      cases j with
      | zero => simpa using h
      | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using h2 j (by omega)

lemma ev_true (tr : ℕ → ℕ → Prop) (θ : LTL) :
    evalLTL θ tr ↔ ev (tr 0) (fun θ' => evalLTL θ' (fun i => tr (i+1))) θ := by
  induction θ with
  | tt => exact Iff.rfl
  | atom p => exact Iff.rfl
  | not φ ih => exact not_congr ih
  | and φ ψ h1 h2 => exact and_congr h1 h2
  | next φ => exact Iff.rfl
  | «until» φ ψ h1 h2 => rw [until_unfold, ev, ← h1, ← h2]

structure Cl (Γ : Set LTL) : Prop where
  no : ∀ φ, .not φ ∈ Γ → φ ∈ Γ
  an : ∀ φ ψ, .and φ ψ ∈ Γ → φ ∈ Γ ∧ ψ ∈ Γ
  ne : ∀ φ, .next φ ∈ Γ → φ ∈ Γ
  un : ∀ φ ψ, .until φ ψ ∈ Γ → φ ∈ Γ ∧ ψ ∈ Γ

lemma ev_congr {Γ : Set LTL} (hΓ : Cl Γ) (a : ℕ → Prop) (w w' : LTL → Prop)
    (h : ∀ θ ∈ Γ, w θ ↔ w' θ) (θ : LTL) (hθ : θ ∈ Γ) : ev a w θ ↔ ev a w' θ := by
  induction θ with
  | tt => exact Iff.rfl
  | atom p => exact Iff.rfl
  | not φ ih => exact not_congr (ih (hΓ.no _ hθ))
  | and φ ψ h1 h2 => exact and_congr (h1 (hΓ.an _ _ hθ).1) (h2 (hΓ.an _ _ hθ).2)
  | next φ => exact h _ (hΓ.ne _ hθ)
  | «until» φ ψ h1 h2 =>
    exact or_congr (h2 (hΓ.un _ _ hθ).2) (and_congr (h1 (hΓ.un _ _ hθ).1) (h _ hθ))

variable {S : Type} {Γ : Set LTL}

def wv (v : Set Γ) (θ : LTL) : Prop := ∃ h : θ ∈ Γ, (⟨θ, h⟩ : Γ) ∈ v
def pre (a : ℕ → Prop) (v : Set Γ) : Set Γ := {θ | ev a (wv v) θ.1}
def tv (Γ : Set LTL) (I : S → ℕ → Prop) (π : ℕ → S) : Set Γ :=
  {θ | evalLTL θ.1 (fun i => I (π i))}
def ful (v : Set Γ) (θ : LTL) : Prop := ∀ α β, θ = .until α β → wv v θ → wv v β
def Pth (rel : S → S → Prop) (s : S) (π : ℕ → S) : Prop := π 0 = s ∧ ∀ i, rel (π i) (π (i+1))
def msk (Γ : Set LTL) (rel : S → S → Prop) (I : S → ℕ → Prop) (s : S) : Set (Set Γ) :=
  {v | ∃ π, Pth rel s π ∧ tv Γ I π = v}

lemma wv_tv (I : S → ℕ → Prop) (π : ℕ → S) (θ : LTL) (h : θ ∈ Γ) :
    wv (tv Γ I π) θ ↔ evalLTL θ (fun i => I (π i)) := ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩

lemma tv_pre (hΓ : Cl Γ) (I : S → ℕ → Prop) (π : ℕ → S) :
    tv Γ I π = pre (I (π 0)) (tv Γ I (fun i => π (i+1))) := by
  ext θ
  change evalLTL _ _ ↔ ev _ _ _
  rw [ev_true]
  exact ev_congr hΓ _ _ _ (fun θ h => (wv_tv I _ θ h).symm) _ θ.2

lemma tv_ful (hΓ : Cl Γ) (I : S → ℕ → Prop) (π : ℕ → S) (θ : LTL) (T : ℕ) :
    ∃ t ≥ T, ful (tv Γ I (fun i => π (t+i))) θ := by
  by_cases h : ∃ α β, θ = .until α β ∧ wv (tv Γ I (fun i => π (T+i))) θ
  · obtain ⟨α, β, rfl, hθ, k, h1, h2⟩ := h
    refine ⟨T+k, by omega, ?_⟩
    rintro α' β' e -
    cases e
    refine ⟨(hΓ.un _ _ hθ).2, ?_⟩
    change evalLTL _ _
    simpa [Nat.add_assoc, Nat.add_comm k] using h1
  · refine ⟨T, le_rfl, fun α β e h' => absurd ⟨α, β, e, h'⟩ h⟩

lemma wv_pre (a : ℕ → Prop) (v : Set Γ) (θ : LTL) (h : θ ∈ Γ) :
    wv (pre a v) θ ↔ ev a (wv v) θ := ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩

lemma run_true (hΓ : Cl Γ) (I : S → ℕ → Prop) (π : ℕ → S) (v : ℕ → Set Γ)
    (h1 : ∀ i, v i = pre (I (π i)) (v (i+1)))
    (h2 : ∀ θ : Γ, ∀ T, ∃ t ≥ T, ful (v t) θ) : v 0 = tv Γ I π := by
  have E : ∀ i θ, θ ∈ Γ → (wv (v i) θ ↔ ev (I (π i)) (wv (v (i+1))) θ) := by
    intro i θ h; conv_lhs => rw [h1 i]
    exact wv_pre _ _ _ h
  have key : ∀ θ ∈ Γ, ∀ i, wv (v i) θ ↔ evalLTL θ (fun j => I (π (i+j))) := by
    intro θ
    induction θ with
    | tt => intro h i; rw [E i _ h]; exact Iff.rfl
    | atom p => intro h i; rw [E i _ h]; exact Iff.rfl
    | not φ ih => intro h i; rw [E i _ h, ev, ← E i _ (hΓ.no _ h), ih (hΓ.no _ h)]; exact Iff.rfl
    | and φ ψ i1 i2 =>
      intro h i
      have h' := hΓ.an _ _ h
      rw [E i _ h, ev, ← E i _ h'.1, ← E i _ h'.2, i1 h'.1, i2 h'.2]; exact Iff.rfl
    | next φ ih =>
      intro h i
      rw [E i _ h, ev, ih (hΓ.ne _ h), evalLTL]
      simp [Nat.add_assoc, Nat.add_comm 1]
    | «until» φ ψ i1 i2 =>
      intro h i
      have h' := hΓ.un _ _ h
      have U : ∀ i, wv (v i) (.until φ ψ) ↔ evalLTL ψ (fun j => I (π (i+j))) ∨
          (evalLTL φ (fun j => I (π (i+j))) ∧ wv (v (i+1)) (.until φ ψ)) := by
        intro i; rw [E i _ h, ev, ← E i _ h'.1, ← E i _ h'.2, i1 h'.1, i2 h'.2]
      have U' : ∀ i, evalLTL (.until φ ψ) (fun j => I (π (i+j))) ↔
          evalLTL ψ (fun j => I (π (i+j))) ∨ (evalLTL φ (fun j => I (π (i+j))) ∧
            evalLTL (.until φ ψ) (fun j => I (π (i+1+j)))) := by
        intro i; rw [until_unfold]; simp [Nat.add_assoc, Nat.add_comm 1]
      constructor
      · intro hv
        obtain ⟨t, ht, hf⟩ := h2 ⟨_, h⟩ i
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        clear ht
        induction k generalizing i with
        | zero =>
          rw [U']; left
          exact (i2 h'.2 i).1 (hf φ ψ rfl hv)
        | succ k ih =>
          rw [U']
          rcases (U i).1 hv with h3 | ⟨h3, h4⟩
          · exact Or.inl h3
          · exact Or.inr ⟨h3, ih (i+1) h4 (by rwa [show i+1+k = i+(k+1) by omega])⟩
      · rintro ⟨k, h3, h4⟩
        induction k generalizing i with
        | zero => rw [U]; left; simpa using h3
        | succ k ih =>
          rw [U]; right
          refine ⟨by simpa using h4 0 (by omega), ih (i+1) ?_ fun j hj => ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1] using h3
          · simpa [Nat.add_assoc, Nat.add_comm 1] using h4 (j+1) (by omega)
  ext θ
  have := key θ.1 θ.2 0
  simp only [Nat.zero_add] at this
  exact ⟨fun h => this.1 ⟨θ.2, h⟩, fun h => (this.2 h).2⟩

lemma msk_cons (hΓ : Cl Γ) (rel : S → S → Prop) (I : S → ℕ → Prop) (x y : S) (h : rel x y)
    (v : Set Γ) (hv : v ∈ msk Γ rel I y) : pre (I x) v ∈ msk Γ rel I x := by
  obtain ⟨π, ⟨h0, h1⟩, rfl⟩ := hv
  refine ⟨fun i => Nat.casesOn i x π, ⟨rfl, fun i => ?_⟩, ?_⟩
  · cases i with
    | zero => simpa [h0] using h
    | succ i => exact h1 i
  · rw [tv_pre hΓ]; rfl

abbrev Qs (Γ : Set LTL) := (Set Γ × Set Γ) ⊕ (Set Γ × Γ)

theorem thmB [Finite S] (hf : Γ.Finite) (hne : Γ.Nonempty) (hΓ : Cl Γ)
    (rel : S → S → Prop) (tot : ∀ s, ∃ t, rel s t) (I : S → ℕ → Prop) :
    ∃ (rep : {cm : Set (Set Γ) × Mm (Qs Γ) // ∃ x, msk Γ rel I x = cm.1} → S)
      (rel' : {cm : Set (Set Γ) × Mm (Qs Γ) // ∃ x, msk Γ rel I x = cm.1} →
        {cm : Set (Set Γ) × Mm (Qs Γ) // ∃ x, msk Γ rel I x = cm.1} → Prop),
      (∀ n, ∃ m, rel' n m) ∧
      (∀ n, msk Γ rel' (fun m => I (rep m)) n = msk Γ rel I (rep n)) ∧
      (∀ x, ∃ n, msk Γ rel I (rep n) = msk Γ rel I x) := by
  classical
  have : Finite Γ := hf
  have : Nonempty Γ := hne.to_subtype
  -- the distance to the next fulfilment along a witness path
  let Tm : S → Set Γ → Γ → ℕ → Prop := fun x v θ k => ∃ π, Pth rel x π ∧ tv Γ I π = v ∧
    ful (tv Γ I (fun i => π (k+1+i))) θ.1
  have Tex : ∀ (x : S) (v : Set Γ) (θ : Γ), v ∈ msk Γ rel I x → ∃ k, Tm x v θ k := by
    rintro x v θ ⟨π, h1, h2⟩
    obtain ⟨t, ht, h⟩ := tv_ful hΓ I π θ 1
    obtain ⟨k, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
    exact ⟨k, π, h1, h2, h⟩
  let τ : S → Set Γ → Γ → ℕ := fun x v θ => sInf {k | Tm x v θ k}
  have hw : ∀ (x : S) (v : Set Γ) (θ : Γ), ∃ z : S × Set Γ, v ∈ msk Γ rel I x → rel x z.1 ∧ v = pre (I x) z.2 ∧
      z.2 ∈ msk Γ rel I z.1 ∧ (¬ ful z.2 θ.1 → τ z.1 z.2 θ < τ x v θ) := by
    intro x v θ
    by_cases hv : v ∈ msk Γ rel I x
    · obtain ⟨π, h1, h2, h3⟩ : Tm x v θ (τ x v θ) := Nat.sInf_mem (Tex x v θ hv)
      refine ⟨(π 1, tv Γ I (fun i => π (i+1))), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · have := h1.2 0; rwa [h1.1] at this
      · rw [← h2, tv_pre hΓ, h1.1]
      · exact ⟨_, ⟨rfl, fun i => h1.2 _⟩, rfl⟩
      · intro hn
        have h0 : τ x v θ ≠ 0 := by
          intro h0; rw [h0] at h3; apply hn
          simpa [Nat.add_comm] using h3
        have : Tm (π 1) (tv Γ I (fun i => π (i+1))) θ (τ x v θ - 1) := by
          refine ⟨fun i => π (i+1), ⟨rfl, fun i => h1.2 _⟩, rfl, ?_⟩
          have e : ∀ i, τ x v θ - 1 + 1 + i + 1 = τ x v θ + 1 + i := by intro i; omega
          simpa only [e] using h3
        exact (Nat.sInf_le this).trans_lt (by omega)
    · exact ⟨(x, v), fun h => absurd h hv⟩
  choose w hw using hw
  let R : S → Qs Γ → S → Qs Γ → Prop := fun x q y q' =>
    match q, q' with
    | .inl (v, O), .inl (v', O') => rel x y ∧ v ∉ msk Γ rel I x ∧ v = pre (I x) v' ∧
        O' = if O = univ then ∅ else O ∪ {θ | ful v' θ.1}
    | .inr (v, θ), .inr (v', θ') => θ' = θ ∧ v ∈ msk Γ rel I x ∧ (y, v') = w x v θ ∧ ¬ ful v' θ.1
    | _, _ => False
  let Acc : Set (Qs Γ) := {q | match q with | .inl (_, O) => O = univ | .inr _ => True}
  have hR : ∀ (x : ℕ → S) (q : ℕ → Qs Γ), (∀ i, R (x i) (q i) (x (i+1)) (q (i+1))) →
      (∀ T, ∃ t ≥ T, q t ∈ Acc) → False := by
    intro x q hq hA
    rcases h0 : q 0 with ⟨v0, O0⟩ | ⟨v0, θ⟩
    · have hall : ∀ i, ∃ z : Set Γ × Set Γ, q i = .inl z := by
        intro i
        induction i with
        | zero => exact ⟨_, h0⟩
        | succ i ih =>
          obtain ⟨z, hz⟩ := ih
          have := hq i
          rw [hz] at this
          rcases h : q (i+1) with z' | z'
          · exact ⟨z', rfl⟩
          · rw [h] at this; exact this.elim
      choose z hz using hall
      have hq' : ∀ i, rel (x i) (x (i+1)) ∧ (z i).1 ∉ msk Γ rel I (x i) ∧
          (z i).1 = pre (I (x i)) (z (i+1)).1 ∧
          (z (i+1)).2 = if (z i).2 = univ then ∅ else (z i).2 ∪ {θ | ful (z (i+1)).1 θ.1} := by
        intro i; have := hq i; rw [hz i, hz (i+1)] at this; exact this
      have hA' : ∀ T, ∃ t ≥ T, (z t).2 = univ := by
        intro T; obtain ⟨t, ht, h⟩ := hA T
        rw [hz t] at h; exact ⟨t, ht, h⟩
      refine (hq' 0).2.1 ⟨x, ⟨rfl, fun i => (hq' i).1⟩, ?_⟩
      refine (run_true hΓ I x (fun i => (z i).1) (fun i => (hq' i).2.2.1) ?_).symm
      intro θ T
      obtain ⟨t1, h1, e1⟩ := hA' T
      obtain ⟨t2, h2, e2⟩ := hA' (t1+1)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
      have : ∀ k, θ ∈ (z (t1+1+k)).2 → ∃ t ≥ T, ful (z t).1 θ.1 := by
        intro k
        induction k with
        | zero =>
          intro h; rw [Nat.add_zero, (hq' t1).2.2.2, if_pos e1] at h; exact h.elim
        | succ k ih =>
          intro h
          rw [← Nat.add_assoc, (hq' _).2.2.2] at h
          split_ifs at h with h'
          · exact h.elim
          · rcases h with h | h
            · exact ih h
            · exact ⟨_, by omega, h⟩
      exact this k (by rw [e2]; trivial)
    · have hall : ∀ i, ∃ v, q i = .inr (v, θ) := by
        intro i
        induction i with
        | zero => exact ⟨_, h0⟩
        | succ i ih =>
          obtain ⟨z, hz⟩ := ih
          have := hq i
          rw [hz] at this
          rcases h : q (i+1) with z' | ⟨v', θ'⟩
          · rw [h] at this; exact this.elim
          · rw [h] at this; exact ⟨v', by rw [this.1]⟩
      choose v hv using hall
      have hd : ∀ i, τ (x (i+1)) (v (i+1)) θ < τ (x i) (v i) θ := by
        intro i
        have := hq i
        rw [hv i, hv (i+1)] at this
        obtain ⟨-, h1, h2, h3⟩ := this
        have h4 := (hw (x i) (v i) θ h1).2.2.2
        rw [← h2] at h4
        exact h4 h3
      have hs : ∀ i, τ (x i) (v i) θ + i ≤ τ (x 0) (v 0) θ := by
        intro i
        induction i with
        | zero => exact le_rfl
        | succ i ih => have := hd i; omega
      have := hs (τ (x 0) (v 0) θ + 1)
      omega
  obtain ⟨rep, g, r1, r2, r3⟩ := thmA (fun x => msk Γ rel I x) R Acc hR
  have r4 : ∀ n y, msk Γ rel I (rep (g n y)) = msk Γ rel I y := fun n y => (r1 _).trans (r2 _ _)
  refine ⟨rep, fun n m => ∃ y, rel (rep n) y ∧ m = g n y, ?_, ?_, ?_⟩
  · intro n; obtain ⟨y, hy⟩ := tot (rep n); exact ⟨_, y, hy, rfl⟩
  · intro n
    apply Set.Subset.antisymm
    · rintro v ⟨ν, ⟨h0, h1⟩, rfl⟩
      by_contra hv
      choose y hy hg using h1
      let vs : ℕ → Set Γ := fun i => tv Γ (fun m => I (rep m)) (fun j => ν (i+j))
      have vs1 : ∀ i, vs i = pre (I (rep (ν i))) (vs (i+1)) := by
        intro i
        change tv Γ _ _ = _
        rw [tv_pre hΓ]
        simp only [vs, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
      have bad : ∀ i, vs i ∉ msk Γ rel I (rep (ν i)) := by
        intro i
        induction i with
        | zero => simpa [vs, h0] using hv
        | succ i ih =>
          intro h
          rw [hg i, r4] at h
          apply ih
          rw [vs1]
          exact msk_cons hΓ _ _ _ _ (hy i) _ h
      let nx : ℕ → Set Γ → Set Γ := fun i P =>
        if P = (univ : Set Γ) then (∅ : Set Γ) else P ∪ {θ : Γ | ful (vs (i+1)) θ.1}
      let O : ℕ → Set Γ := fun k => Nat.rec (motive := fun _ => Set Γ) (∅ : Set Γ)
        (fun i P => nx i P) k
      have Os : ∀ i : ℕ, O (i+1) = if O i = (univ : Set Γ) then (∅ : Set Γ)
          else O i ∪ {θ : Γ | ful (vs (i+1)) θ.1} := fun i => rfl
      refine r3 ν y (fun i => .inl (vs i, O i)) hg (fun i => ⟨hy i, bad i, vs1 i, Os i⟩) ?_
      intro T
      refine Classical.byContradiction fun hc => ?_
      have hc' : ∀ t ≥ T, O t ≠ univ := fun t ht h => hc ⟨t, ht, h⟩
      have hmono : ∀ t ≥ T, ∀ k, O t ⊆ O (t+k) := by
        intro t ht k
        induction k with
        | zero => exact subset_rfl
        | succ k ih =>
          rw [← Nat.add_assoc, Os, if_neg (hc' (t+k) (by omega))]
          exact ih.trans subset_union_left
      have hev : ∀ θ : Γ, ∃ t ≥ T, θ ∈ O t := by
        intro θ
        obtain ⟨t, ht, h⟩ := tv_ful hΓ (fun m => I (rep m)) ν θ.1 (T+1)
        obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
        exact ⟨s+1, by omega, by rw [Os, if_neg (hc' s (by omega))]; exact Or.inr h⟩
      choose tt ht1 ht2 using hev
      obtain ⟨M, hM⟩ := (Set.finite_range tt).bddAbove
      refine hc' (max M T) (le_max_right _ _) (Set.eq_univ_of_forall fun θ => ?_)
      have h5 : tt θ ≤ max M T := (hM ⟨θ, rfl⟩).trans (le_max_left _ _)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h5
      rw [hk]
      exact hmono _ (ht1 θ) k (ht2 θ)
    · intro v hv
      obtain ⟨s, hs⟩ := exists_surjective_nat Γ
      let e : ℕ → Γ := fun k => s k.unpair.1
      let N := {cm : Set (Set Γ) × Mm (Qs Γ) // ∃ x, msk Γ rel I x = cm.1}
      let stp : N × Set Γ × ℕ → N × Set Γ × ℕ := fun z =>
        (g z.1 (w (rep z.1) z.2.1 (e z.2.2)).1, (w (rep z.1) z.2.1 (e z.2.2)).2,
          if ful (w (rep z.1) z.2.1 (e z.2.2)).2 (e z.2.2).1 then z.2.2 + 1 else z.2.2)
      let z : ℕ → N × Set Γ × ℕ := fun k => Nat.rec (n, v, 0) (fun _ x => stp x) k
      have zs : ∀ i, z (i+1) = stp (z i) := fun i => rfl
      have inv : ∀ i, (z i).2.1 ∈ msk Γ rel I (rep (z i).1) := by
        intro i
        induction i with
        | zero => exact hv
        | succ i ih =>
          rw [zs]
          change _ ∈ msk Γ rel I (rep (g _ _))
          rw [r4]
          exact (hw _ _ _ ih).2.2.1
      have kle : ∀ i, (z (i+1)).2.2 = (z i).2.2 ∨ (z (i+1)).2.2 = (z i).2.2 + 1 := by
        intro i; rw [zs]; change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
        split_ifs <;> simp
      have kle' : ∀ i, (z i).2.2 ≤ i := by
        intro i
        induction i with
        | zero => exact le_rfl
        | succ i ih => rcases kle i with h | h <;> omega
      have prog : ∀ t, ∃ t' ≥ t, (z t').2.2 = (z t).2.2 ∧ (z (t'+1)).2.2 = (z t).2.2 + 1 := by
        intro t
        by_contra hc
        push Not at hc
        have hk : ∀ j, (z (t+j)).2.2 = (z t).2.2 := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            rcases kle (t+j) with h | h
            · exact h.trans ih
            · exact absurd (h.trans (by rw [ih])) (hc _ (by omega) ih)
        have hnf : ∀ j, ¬ ful (z (t+j+1)).2.1 (e (z t).2.2).1 := by
          intro j hful
          have h1 := hk (j+1)
          rw [← Nat.add_assoc, zs] at h1
          rw [zs] at hful
          change (if ful (w (rep (z (t+j)).1) (z (t+j)).2.1 (e (z (t+j)).2.2)).2
            (e (z (t+j)).2.2).1 then _ else _) = _ at h1
          change ful (w (rep (z (t+j)).1) (z (t+j)).2.1 (e (z (t+j)).2.2)).2 _ at hful
          rw [hk j] at h1 hful
          rw [if_pos hful] at h1; omega
        refine r3 (fun j => (z (t+j)).1)
          (fun j => (w (rep (z (t+j)).1) (z (t+j)).2.1 (e (z (t+j)).2.2)).1)
          (fun j => .inr ((z (t+j)).2.1, e (z t).2.2)) (fun j => rfl) (fun j => ?_)
          (fun T => ⟨T, le_rfl, trivial⟩)
        refine ⟨rfl, inv _, ?_, hnf j⟩
        rw [← hk j]; rfl
      have hit : ∀ m, ∃ t, (z t).2.2 = m := by
        intro m
        induction m with
        | zero => exact ⟨0, rfl⟩
        | succ m ih =>
          obtain ⟨t, rfl⟩ := ih
          obtain ⟨t', -, -, h⟩ := prog t
          exact ⟨t'+1, h⟩
      refine ⟨fun i => (z i).1, ⟨rfl, fun i => ⟨_, (hw _ _ _ (inv i)).1, rfl⟩⟩, ?_⟩
      refine (run_true hΓ (fun m => I (rep m)) (fun i => (z i).1) (fun i => (z i).2.1)
        (fun i => (hw _ _ _ (inv i)).2.1) ?_).symm
      intro θ T
      obtain ⟨a, rfl⟩ := hs θ
      obtain ⟨t, ht⟩ := hit (Nat.pair a T)
      obtain ⟨t', h1, h2, h3⟩ := prog t
      have h4 := kle' t'
      have h5 := Nat.right_le_pair a T
      refine ⟨t'+1, by omega, ?_⟩
      have h6 : e (z t').2.2 = s a := by simp [e, h2, ht]
      rw [zs] at h3 ⊢
      change (if ful (w (rep (z t').1) (z t').2.1 (e (z t').2.2)).2 (e (z t').2.2).1
        then _ else _) = _ at h3
      change ful (w (rep (z t').1) (z t').2.1 (e (z t').2.2)).2 (s a).1
      by_contra hcon
      rw [h6] at h3 hcon
      rw [if_neg hcon] at h3; omega
  · intro x
    exact ⟨⟨(msk Γ rel I x, ⟨[], by simp⟩), x, rfl⟩, r1 _⟩
end B
section C1
open OMA.S_ltl_in_ctl_decidable

def rk : CTL → ℕ
  | .tt => 0
  | .atom p => Nat.size p
  | .not a => rk a
  | .and a b => max (rk a) (rk b)
  | .ex a => rk a + 1
  | .eu a b => max (rk a) (rk b) + 1
  | .au a b => max (rk a) (rk b) + 1

def Eqv (a b : CTL) : Prop := ∀ (K : Kripke) (s : K.S), evalCTL K a s ↔ evalCTL K b s

def bc : List CTL → List CTL
  | [] => [.tt, .not .tt]
  | a :: l => (bc l ×ˢ bc l).map fun p =>
      .not (.and (.not (.and a p.1)) (.not (.and (.not a) p.2)))

lemma lpr {α β : Type} (a : List α) (b : List β) : (a ×ˢ b).length = a.length * b.length :=
  List.length_product a b

lemma bc_len (l : List CTL) : (bc l).length = 2^2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [bc, lpr, ih, pow_succ, pow_mul, sq]

def Dep (l : List CTL) (ψ : CTL) : Prop := ∃ G : Set CTL → Prop,
  (∀ A B : Set CTL, (∀ a ∈ l, a ∈ A ↔ a ∈ B) → (G A ↔ G B)) ∧
  ∀ (K : Kripke) (s : K.S), evalCTL K ψ s ↔ G {a | evalCTL K a s}

lemma bc_spec (l : List CTL) (G : Set CTL → Prop)
    (h : ∀ A B : Set CTL, (∀ a ∈ l, a ∈ A ↔ a ∈ B) → (G A ↔ G B)) :
    ∃ ψ ∈ bc l, ∀ (K : Kripke) (s : K.S), evalCTL K ψ s ↔ G {a | evalCTL K a s} := by
  induction l generalizing G with
  | nil =>
    by_cases h0 : G ∅
    · exact ⟨.tt, by simp [bc], fun K s => ⟨fun _ => (h ∅ _ (by simp)).1 h0, fun _ => trivial⟩⟩
    · exact ⟨.not .tt, by simp [bc], fun K s =>
        ⟨fun h1 => absurd trivial h1, fun h1 => absurd ((h ∅ _ (by simp)).2 h1) h0⟩⟩
  | cons a l ih =>
    obtain ⟨f, hf, ef⟩ := ih (fun A => G (insert a A)) (fun A B hAB => h _ _ (by
      intro b hb
      by_cases e : b = a
      · simp [e]
      · have : b ∈ l := by simpa [e] using hb
        simp [e, hAB b this]))
    obtain ⟨g, hg, eg⟩ := ih (fun A => G (A \ {a})) (fun A B hAB => h _ _ (by
      intro b hb
      by_cases e : b = a
      · simp [e]
      · have : b ∈ l := by simpa [e] using hb
        simp [e, hAB b this]))
    refine ⟨_, List.mem_map.2 ⟨(f, g), by simp [hf, hg], rfl⟩, fun K s => ?_⟩
    simp only [evalCTL, ef K s, eg K s]
    by_cases ha : evalCTL K a s
    · have : insert a {b | evalCTL K b s} = {b | evalCTL K b s} := Set.insert_eq_of_mem ha
      rw [this]; simp [ha]
    · have : {b | evalCTL K b s} \ {a} = {b | evalCTL K b s} :=
        Set.sdiff_singleton_eq_self (by simpa using ha)
      rw [this]; simp [ha]

def base (j : ℕ) (l : List CTL) : List CTL :=
  (List.range (2^j)).map .atom ++ (l.map .ex ++ ((l ×ˢ l).map (fun p => .eu p.1 p.2) ++
    (l ×ˢ l).map (fun p => .au p.1 p.2)))

def Bas : ℕ → List CTL
  | 0 => base 0 []
  | i+1 => base (i+1) (bc (Bas i))

lemma dep_mem {l : List CTL} {a : CTL} (h : a ∈ l) : Dep l a :=
  ⟨fun A => a ∈ A, fun _ _ h' => h' a h, fun _ _ => Iff.rfl⟩

lemma dep_eqv {l : List CTL} {a b : CTL} (h : Dep l a) (e : Eqv b a) : Dep l b := by
  obtain ⟨G, h1, h2⟩ := h
  exact ⟨G, h1, fun K s => (e K s).trans (h2 K s)⟩

lemma dep_rep {l : List CTL} {a : CTL} (h : Dep l a) : ∃ b ∈ bc l, Eqv a b := by
  obtain ⟨G, h1, h2⟩ := h
  obtain ⟨b, hb, e⟩ := bc_spec l G h1
  exact ⟨b, hb, fun K s => (h2 K s).trans (e K s).symm⟩

lemma dep_all (ψ : CTL) : ∀ i, rk ψ ≤ i → Dep (Bas i) ψ := by
  induction ψ with
  | tt => intro i _; exact ⟨fun _ => True, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | atom p =>
    intro i h
    have h' : p < 2^i := Nat.size_le.1 h
    apply dep_mem
    cases i <;> simpa [Bas, base] using h'
  | not a ih =>
    intro i h
    obtain ⟨G, h1, h2⟩ := ih i h
    exact ⟨fun A => ¬ G A, fun A B e => not_congr (h1 A B e), fun K s => not_congr (h2 K s)⟩
  | and a b ha hb =>
    intro i h
    obtain ⟨G, h1, h2⟩ := ha i (le_of_max_le_left h)
    obtain ⟨G', h1', h2'⟩ := hb i (le_of_max_le_right h)
    exact ⟨fun A => G A ∧ G' A, fun A B e => and_congr (h1 A B e) (h1' A B e),
      fun K s => and_congr (h2 K s) (h2' K s)⟩
  | ex a ih =>
    intro i h
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by simp only [rk] at h; omega⟩
    obtain ⟨a', h1, h2⟩ := dep_rep (ih j (by simp only [rk] at h; omega))
    refine dep_eqv (a := .ex a') (dep_mem ?_) ?_
    · simp [Bas, base, h1]
    · intro K s; simp only [evalCTL, h2 K]
  | eu a b ha hb =>
    intro i h
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by simp only [rk] at h; omega⟩
    obtain ⟨a', h1, h2⟩ := dep_rep (ha j (by simp only [rk] at h; omega))
    obtain ⟨b', h1', h2'⟩ := dep_rep (hb j (by simp only [rk] at h; omega))
    refine dep_eqv (a := .eu a' b') (dep_mem ?_) ?_
    · simp [Bas, base, h1, h1']
    · intro K s; simp only [evalCTL, h2 K, h2' K]
  | au a b ha hb =>
    intro i h
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by simp only [rk] at h; omega⟩
    obtain ⟨a', h1, h2⟩ := dep_rep (ha j (by simp only [rk] at h; omega))
    obtain ⟨b', h1', h2'⟩ := dep_rep (hb j (by simp only [rk] at h; omega))
    refine dep_eqv (a := .au a' b') (dep_mem ?_) ?_
    · simp [Bas, base, h1, h1']
    · intro K s; simp only [evalCTL, h2 K, h2' K]

def Rl : ℕ → ℕ
  | 0 => 2^2^1
  | i+1 => 2^2^(2^(i+1) + (Rl i + (Rl i * Rl i + Rl i * Rl i)))

lemma rl_eq (i : ℕ) : (bc (Bas i)).length = Rl i := by
  induction i with
  | zero => simp [bc_len, Bas, base, Rl]
  | succ i ih => rw [bc_len, Bas, Rl, ← ih]; simp [base, lpr]

def ren : LTL → LTL
  | .tt => .tt
  | .atom p => .atom (2*p)
  | .not a => .not (ren a)
  | .and a b => .and (ren a) (ren b)
  | .next a => .next (ren a)
  | .until a b => .until (ren a) (ren b)

lemma ren_eval (φ : LTL) (tr tr' : ℕ → ℕ → Prop) (h : ∀ i p, tr i (2*p) ↔ tr' i p) :
    evalLTL (ren φ) tr ↔ evalLTL φ tr' := by
  induction φ generalizing tr tr' with
  | tt => exact Iff.rfl
  | atom p => exact h 0 p
  | not a ih => exact not_congr (ih _ _ h)
  | and a b h1 h2 => exact and_congr (h1 _ _ h) (h2 _ _ h)
  | next a ih => exact ih _ _ fun i p => h _ p
  | «until» a b h1 h2 =>
    exact exists_congr fun k => and_congr (h2 _ _ fun i p => h _ p)
      (forall_congr' fun j => imp_congr Iff.rfl (h1 _ _ fun i p => h _ p))

def sb : LTL → List LTL
  | .tt => [.tt]
  | .atom p => [.atom p]
  | .not a => .not a :: sb a
  | .and a b => .and a b :: (sb a ++ sb b)
  | .next a => .next a :: sb a
  | .until a b => .until a b :: (sb a ++ sb b)

lemma sb_self (φ : LTL) : φ ∈ sb φ := by cases φ <;> simp [sb]

lemma sb_len (φ : LTL) : (sb (ren φ)).length ≤ (encLTL φ).length := by
  induction φ <;> simp [sb, ren, encLTL] <;> omega

lemma sb_cl (φ : LTL) : Cl {θ | θ ∈ sb φ} := by
  induction φ with
  | tt => constructor <;> intros <;> simp_all [sb]
  | atom p => constructor <;> intros <;> simp_all [sb]
  | not a ih =>
    have := sb_self a
    constructor
    · rintro x h; simp only [sb, mem_ofPred_eq, List.mem_cons] at h ⊢
      rcases h with h | h
      · cases h; exact Or.inr this
      · exact Or.inr (ih.no _ h)
    · rintro x y h; simp only [sb, mem_ofPred_eq, List.mem_cons, reduceCtorEq, false_or] at h ⊢
      exact ⟨Or.inr (ih.an _ _ h).1, Or.inr (ih.an _ _ h).2⟩
    · rintro x h; simp only [sb, mem_ofPred_eq, List.mem_cons, reduceCtorEq, false_or] at h ⊢
      exact Or.inr (ih.ne _ h)
    · rintro x y h; simp only [sb, mem_ofPred_eq, List.mem_cons, reduceCtorEq, false_or] at h ⊢
      exact ⟨Or.inr (ih.un _ _ h).1, Or.inr (ih.un _ _ h).2⟩
  | next a ih =>
    have := sb_self a
    constructor
    · rintro x h; simp only [sb, mem_ofPred_eq, List.mem_cons, reduceCtorEq, false_or] at h ⊢
      exact Or.inr (ih.no _ h)
    · rintro x y h; simp only [sb, mem_ofPred_eq, List.mem_cons, reduceCtorEq, false_or] at h ⊢
      exact ⟨Or.inr (ih.an _ _ h).1, Or.inr (ih.an _ _ h).2⟩
    · rintro x h; simp only [sb, mem_ofPred_eq, List.mem_cons] at h ⊢
      rcases h with h | h
      · cases h; exact Or.inr this
      · exact Or.inr (ih.ne _ h)
    · rintro x y h; simp only [sb, mem_ofPred_eq, List.mem_cons, reduceCtorEq, false_or] at h ⊢
      exact ⟨Or.inr (ih.un _ _ h).1, Or.inr (ih.un _ _ h).2⟩
  | and a b h1 h2 =>
    have ha := sb_self a
    have hb := sb_self b
    have A1 := h1.no; have A2 := h1.an; have A3 := h1.ne; have A4 := h1.un
    have B1 := h2.no; have B2 := h2.an; have B3 := h2.ne; have B4 := h2.un
    simp only [mem_ofPred_eq] at A1 A2 A3 A4 B1 B2 B3 B4
    constructor
    · rintro x h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl (A1 _ h))
      · exact Or.inr (Or.inr (B1 _ h))
    · rintro x y h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h
      · cases h; exact ⟨Or.inr (Or.inl ha), Or.inr (Or.inr hb)⟩
      · exact ⟨Or.inr (Or.inl (A2 _ _ h).1), Or.inr (Or.inl (A2 _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (B2 _ _ h).1), Or.inr (Or.inr (B2 _ _ h).2)⟩
    · rintro x h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl (A3 _ h))
      · exact Or.inr (Or.inr (B3 _ h))
    · rintro x y h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact ⟨Or.inr (Or.inl (A4 _ _ h).1), Or.inr (Or.inl (A4 _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (B4 _ _ h).1), Or.inr (Or.inr (B4 _ _ h).2)⟩
  | «until» a b h1 h2 =>
    have ha := sb_self a
    have hb := sb_self b
    have A1 := h1.no; have A2 := h1.an; have A3 := h1.ne; have A4 := h1.un
    have B1 := h2.no; have B2 := h2.an; have B3 := h2.ne; have B4 := h2.un
    simp only [mem_ofPred_eq] at A1 A2 A3 A4 B1 B2 B3 B4
    constructor
    · rintro x h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl (A1 _ h))
      · exact Or.inr (Or.inr (B1 _ h))
    · rintro x y h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact ⟨Or.inr (Or.inl (A2 _ _ h).1), Or.inr (Or.inl (A2 _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (B2 _ _ h).1), Or.inr (Or.inr (B2 _ _ h).2)⟩
    · rintro x h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl (A3 _ h))
      · exact Or.inr (Or.inr (B3 _ h))
    · rintro x y h
      simp only [sb, mem_ofPred_eq, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h
      · cases h; exact ⟨Or.inr (Or.inl ha), Or.inr (Or.inr hb)⟩
      · exact ⟨Or.inr (Or.inl (A4 _ _ h).1), Or.inr (Or.inl (A4 _ _ h).2)⟩
      · exact ⟨Or.inr (Or.inr (B4 _ _ h).1), Or.inr (Or.inr (B4 _ _ h).2)⟩

-- the closure list: subformulas of the renamed input, and one layer over the state atoms
def gam (φ : LTL) (M : ℕ) : List LTL :=
  sb (ren φ) ++ ((List.range M).map .atom ++ ((List.range M).map (fun p => .next (.atom p)) ++
    (List.range M ×ˢ List.range M).map (fun p => .until (.atom p.1) (.atom p.2))))

lemma gam_len (φ : LTL) (M : ℕ) :
    (gam φ M).length ≤ (encLTL φ).length + (M + (M + M * M)) := by
  have := sb_len φ
  simp [gam, lpr]; omega

lemma gam_cl (φ : LTL) (M : ℕ) : Cl {θ | θ ∈ gam φ M} := by
  have h := sb_cl (ren φ)
  constructor
  · intro x hx
    simp only [gam, mem_ofPred_eq, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (h.no _ hx)
    · simp at hx
  · intro x y hx
    simp only [gam, mem_ofPred_eq, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact ⟨Or.inl (h.an _ _ hx).1, Or.inl (h.an _ _ hx).2⟩
    · simp at hx
  · intro x hx
    simp only [gam, mem_ofPred_eq, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (h.ne _ hx)
    · simp at hx
      obtain ⟨p, hp, rfl⟩ := hx
      right; left; simpa using hp
  · intro x y hx
    simp only [gam, mem_ofPred_eq, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact ⟨Or.inl (h.un _ _ hx).1, Or.inl (h.un _ _ hx).2⟩
    · simp at hx
      obtain ⟨p, q, ⟨hp, hq⟩, rfl, rfl⟩ := hx
      exact ⟨by right; left; simpa using hp, by right; left; simpa using hq⟩
end C1
section C2
open OMA.S_ltl_in_ctl_decidable

lemma ex_path (K : Kripke) (s : K.S) : ∃ π, Pth K.rel s π := by
  choose f hf using K.total
  exact ⟨fun i => f^[i] s, rfl, fun i => by beta_reduce; rw [Function.iterate_succ_apply']; exact hf _⟩

lemma ex_iff (K : Kripke) (s : K.S) (P : K.S → Prop) :
    (∃ t, K.rel s t ∧ P t) ↔ ∃ π, Pth K.rel s π ∧ P (π 1) := by
  constructor
  · rintro ⟨t, h, ht⟩
    obtain ⟨π, h0, h1⟩ := ex_path K t
    refine ⟨fun i => Nat.casesOn i s π, ⟨rfl, fun i => ?_⟩, by simpa [h0] using ht⟩
    cases i with
    | zero => simpa [h0] using h
    | succ i => exact h1 i
  · rintro ⟨π, ⟨h0, h1⟩, h⟩
    exact ⟨π 1, by simpa [h0] using h1 0, h⟩

lemma msk_iff {S S' : Type} {Γ : Set LTL} {rel : S → S → Prop} {rel' : S' → S' → Prop}
    {I : S → ℕ → Prop} {I' : S' → ℕ → Prop} {x : S} {x' : S'}
    (h : msk Γ rel I x = msk Γ rel' I' x') (θ : LTL) (hθ : θ ∈ Γ) :
    ((∃ π, Pth rel x π ∧ evalLTL θ (fun i => I (π i))) ↔
      ∃ π, Pth rel' x' π ∧ evalLTL θ (fun i => I' (π i))) ∧
    ((∀ π, Pth rel x π → evalLTL θ (fun i => I (π i))) ↔
      ∀ π, Pth rel' x' π → evalLTL θ (fun i => I' (π i))) := by
  have a1 : ∀ π, Pth rel x π → ∃ π', Pth rel' x' π' ∧
      (evalLTL θ (fun i => I (π i)) ↔ evalLTL θ (fun i => I' (π' i))) := by
    intro π hπ
    have : tv Γ I π ∈ msk Γ rel I x := ⟨π, hπ, rfl⟩
    rw [h] at this
    obtain ⟨π', h', e⟩ := this
    exact ⟨π', h', by rw [← wv_tv I π θ hθ, ← wv_tv I' π' θ hθ, e]⟩
  have a2 : ∀ π', Pth rel' x' π' → ∃ π, Pth rel x π ∧
      (evalLTL θ (fun i => I (π i)) ↔ evalLTL θ (fun i => I' (π' i))) := by
    intro π hπ
    have : tv Γ I' π ∈ msk Γ rel' I' x' := ⟨π, hπ, rfl⟩
    rw [← h] at this
    obtain ⟨π', h', e⟩ := this
    exact ⟨π', h', by rw [← wv_tv I π' θ hθ, ← wv_tv I' π θ hθ, e]⟩
  constructor
  · constructor
    · rintro ⟨π, h1, h2⟩; obtain ⟨π', h3, h4⟩ := a1 π h1; exact ⟨π', h3, h4.1 h2⟩
    · rintro ⟨π, h1, h2⟩; obtain ⟨π', h3, h4⟩ := a2 π h1; exact ⟨π', h3, h4.2 h2⟩
  · constructor
    · intro H π h1; obtain ⟨π', h3, h4⟩ := a2 π h1; exact h4.1 (H _ h3)
    · intro H π h1; obtain ⟨π', h3, h4⟩ := a1 π h1; exact h4.2 (H _ h3)

noncomputable def lab (K : Kripke) (d : ℕ) (x : K.S) (q : ℕ) : Prop :=
  if q % 2 = 0 then K.val x (q/2) else ∃ ψ, (bc (Bas d))[q/2]? = some ψ ∧ evalCTL K ψ x

lemma lab_even (K : Kripke) (d : ℕ) (x : K.S) (p : ℕ) : lab K d x (2*p) ↔ K.val x p := by
  simp [lab]

lemma lab_rep (d : ℕ) (ψ : CTL) (h : rk ψ ≤ d) : ∃ q < 2 * Rl d + 1, ∀ (K : Kripke) (x : K.S),
    lab K d x q ↔ evalCTL K ψ x := by
  obtain ⟨ψ', h1, h2⟩ := dep_rep (dep_all ψ d h)
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h1
  rw [rl_eq] at hk
  refine ⟨2*k+1, by omega, fun K x => ?_⟩
  have e1 : (2*k+1) % 2 = 1 := by omega
  have e2 : (2*k+1) / 2 = k := by omega
  simp only [lab, e1, e2]
  rw [List.getElem?_eq_getElem (by rwa [rl_eq]), e]
  simp [h2 K x]

abbrev Gm (φ : LTL) (d : ℕ) : Set LTL := {θ | θ ∈ gam φ (2 * Rl d + 1)}
abbrev Nod (φ : LTL) (d : ℕ) (K : Kripke) :=
  {cm : Set (Set (Gm φ d)) × Mm (Qs (Gm φ d)) // ∃ x, msk (Gm φ d) K.rel (lab K d) x = cm.1}

theorem thmC (φ : LTL) (d : ℕ) (K : Kripke) (hK : Finite K.S) :
    ∃ K' : Kripke, K'.S = Nod φ d K ∧ ∀ x : K.S, ∃ n : K'.S,
      (∀ ψ, rk ψ ≤ d → (evalCTL K ψ x ↔ evalCTL K' ψ n)) ∧ (satA K x φ ↔ satA K' n φ) := by
  have hself : ren φ ∈ Gm φ d := by
    have := sb_self (ren φ); simp [gam, this]
  obtain ⟨rep, rel', tot, h1, h2⟩ := thmB (Γ := Gm φ d) (List.finite_toSet _) ⟨_, hself⟩
    (gam_cl _ _) K.rel K.total (lab K d)
  let K' : Kripke := ⟨Nod φ d K, rel', tot, fun n p => K.val (rep n) p⟩
  have at_mem : ∀ q < 2 * Rl d + 1, LTL.atom q ∈ Gm φ d := by
    intro q hq; simp [gam]; exact Or.inr (by omega)
  have nx_mem : ∀ q < 2 * Rl d + 1, LTL.next (.atom q) ∈ Gm φ d := by
    intro q hq; simp [gam]; exact Or.inr (by omega)
  have un_mem : ∀ q < 2 * Rl d + 1, ∀ q' < 2 * Rl d + 1,
      LTL.until (.atom q) (.atom q') ∈ Gm φ d := by
    intro q hq q' hq'; simp [gam]; exact Or.inr ⟨by omega, by omega⟩
  have key : ∀ ψ, rk ψ ≤ d → ∀ n : K'.S, evalCTL K' ψ n ↔ evalCTL K ψ (rep n) := by
    intro ψ
    induction ψ with
    | tt => intro _ n; exact Iff.rfl
    | atom p => intro _ n; exact Iff.rfl
    | not a ih => intro h n; exact not_congr (ih h n)
    | and a b ha hb =>
      intro h n
      exact and_congr (ha (le_of_max_le_left h) n) (hb (le_of_max_le_right h) n)
    | ex a ih =>
      intro h n
      have h' : rk a ≤ d := by simp only [rk] at h; omega
      obtain ⟨q, hq, e⟩ := lab_rep d a h'
      have := (msk_iff (h1 n) _ (nx_mem q hq)).1
      simp only [evalLTL, e] at this
      change (∃ t, _) ↔ (∃ t, _)
      rw [ex_iff K' n, ex_iff K (rep n)]
      simp only [ih h']
      exact this
    | eu a b ha hb =>
      intro h n
      have h' : rk a ≤ d := by simp only [rk] at h; omega
      have h'' : rk b ≤ d := by simp only [rk] at h; omega
      obtain ⟨q, hq, e⟩ := lab_rep d a h'
      obtain ⟨q', hq', e'⟩ := lab_rep d b h''
      have := (msk_iff (h1 n) _ (un_mem q hq q' hq')).1
      simp only [evalLTL, e, e', Nat.zero_add] at this
      simp only [evalCTL, ha h', hb h'']
      exact this
    | au a b ha hb =>
      intro h n
      have h' : rk a ≤ d := by simp only [rk] at h; omega
      have h'' : rk b ≤ d := by simp only [rk] at h; omega
      obtain ⟨q, hq, e⟩ := lab_rep d a h'
      obtain ⟨q', hq', e'⟩ := lab_rep d b h''
      have := (msk_iff (h1 n) _ (un_mem q hq q' hq')).2
      simp only [evalLTL, e, e', Nat.zero_add] at this
      simp only [evalCTL, ha h', hb h'']
      exact this
  refine ⟨K', rfl, fun x => ?_⟩
  obtain ⟨n, hn⟩ := h2 x
  refine ⟨n, fun ψ hψ => ?_, ?_⟩
  · rw [key ψ hψ n]
    obtain ⟨q, hq, e⟩ := lab_rep d ψ hψ
    have := (msk_iff hn _ (at_mem q hq)).1
    simp only [evalLTL, e] at this
    have st : ∀ y, (∃ π, Pth K.rel y π ∧ evalCTL K ψ (π 0)) ↔ evalCTL K ψ y := by
      intro y
      constructor
      · rintro ⟨π, h, h'⟩; rwa [h.1] at h'
      · intro h; obtain ⟨π, hπ⟩ := ex_path K y; exact ⟨π, hπ, by rwa [hπ.1]⟩
    rw [st, st] at this
    exact this.symm
  · have a1 := (msk_iff hn _ hself).2
    have a2 := (msk_iff (h1 n) _ hself).2
    simp only [ren_eval φ (fun i => lab K d _) (fun i => K.val _) (fun i p => lab_even K d _ p)] at a1 a2
    exact a1.symm.trans a2.symm

-- the size bound
def qq (g : ℕ) : ℕ := 2^g * 2^g + 2^g * g
def Bd (g : ℕ) : ℕ := 2^2^g * (2^qq g * 2^qq g + 1)^(2^qq g)

lemma card_set (α : Type) [Finite α] : Nat.card (Set α) = 2^Nat.card α := by
  have := Fintype.ofFinite α
  simp [Nat.card_eq_fintype_card]

lemma card_mm (Q : Type) [Finite Q] :
    Finite (Mm Q) ∧ Nat.card (Mm Q) ≤ (2^Nat.card Q * 2^Nat.card Q + 1)^(2^Nat.card Q) := by
  have hlen : ∀ l : Mm Q, l.1.length ≤ 2^Nat.card Q := by
    intro l
    have := Fintype.ofFinite (Set Q)
    have := l.2.length_le_card
    rwa [List.length_map, ← Nat.card_eq_fintype_card, card_set] at this
  let f : Mm Q → (Fin (2^Nat.card Q) → Option (Nd Q)) := fun l i => l.1[i.1]?
  have hf : Function.Injective f := by
    intro l l' h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 2^Nat.card Q
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none ((hlen l).trans (by omega)),
        List.getElem?_eq_none ((hlen l').trans (by omega))]
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_fun, Finite.card_option, Nat.card_prod, card_set]
  simp

lemma nod_card (φ : LTL) (d : ℕ) (K : Kripke) : Finite (Nod φ d K) ∧
    Nat.card (Nod φ d K) ≤ Bd ((encLTL φ).length +
      ((2 * Rl d + 1) + ((2 * Rl d + 1) + (2 * Rl d + 1) * (2 * Rl d + 1)))) := by
  set g := (encLTL φ).length + ((2 * Rl d + 1) + ((2 * Rl d + 1) + (2 * Rl d + 1) * (2 * Rl d + 1)))
  have hf : Finite (Gm φ d) := List.finite_toSet _
  have hg : Nat.card (Gm φ d) ≤ g := by
    refine le_trans ?_ (gam_len φ (2 * Rl d + 1))
    have : Gm φ d = ((gam φ (2 * Rl d + 1)).toFinset : Set LTL) := by ext; simp
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  have hq : Nat.card (Qs (Gm φ d)) ≤ qq g := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, card_set]
    unfold qq
    gcongr <;> norm_num
  obtain ⟨h1, h2⟩ := card_mm (Qs (Gm φ d))
  have := h1
  refine ⟨inferInstance, (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_⟩
  rw [Nat.card_prod, card_set, card_set]
  unfold Bd
  refine Nat.mul_le_mul (by gcongr <;> norm_num) (h2.trans ?_)
  have h3 : 2^Nat.card (Qs (Gm φ d)) ≤ 2^qq g := Nat.pow_le_pow_right (by norm_num) hq
  calc _ ≤ (2^qq g * 2^qq g + 1)^(2^Nat.card (Qs (Gm φ d))) :=
        Nat.pow_le_pow_left (by gcongr <;> norm_num) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h3
end C2
section D
open OMA.S_ltl_in_ctl_decidable

lemma lfpEU {S : Type} (rel : S → S → Prop) (tot : ∀ s, ∃ t, rel s t) (A B : S → Prop) (a : S) :
    (∃ π, Pth rel a π ∧ ∃ k, B (π k) ∧ ∀ j < k, A (π j)) ↔
    ∀ C : S → Prop, (∀ x, (B x ∨ (A x ∧ ∃ y, rel x y ∧ C y)) → C x) → C a := by
  constructor
  · rintro ⟨π, ⟨h0, h1⟩, k, hk, hj⟩ C hC
    have : ∀ i ≤ k, C (π (k - i)) := by
      intro i
      induction i with
      | zero => intro _; exact hC _ (Or.inl hk)
      | succ i ih =>
        intro hi
        have h2 := h1 (k - (i+1))
        rw [show k - (i+1) + 1 = k - i by omega] at h2
        exact hC _ (Or.inr ⟨hj _ (by omega), _, h2, ih (by omega)⟩)
    have := this k le_rfl
    rwa [Nat.sub_self, h0] at this
  · intro h
    refine h (fun a => ∃ π, Pth rel a π ∧ ∃ k, B (π k) ∧ ∀ j < k, A (π j)) ?_
    rintro x (hx | ⟨hx, y, hy, π, ⟨h0, h1⟩, k, hk, hj⟩)
    · choose f hf using tot
      exact ⟨fun i => f^[i] x, ⟨rfl, fun i => by beta_reduce; rw [Function.iterate_succ_apply']; exact hf _⟩,
        0, hx, fun j hj => absurd hj (by omega)⟩
    · refine ⟨fun i => Nat.casesOn i x π, ⟨rfl, fun i => ?_⟩, k+1, hk, fun j hj' => ?_⟩
      · cases i with
        | zero => simpa [h0] using hy
        | succ i => exact h1 i
      · cases j with
        | zero => exact hx
        | succ j => exact hj j (by omega)

lemma lfpAU {S : Type} (rel : S → S → Prop) (tot : ∀ s, ∃ t, rel s t) (A B : S → Prop) (a : S) :
    (∀ π, Pth rel a π → ∃ k, B (π k) ∧ ∀ j < k, A (π j)) ↔
    ∀ C : S → Prop, (∀ x, (B x ∨ (A x ∧ ∀ y, rel x y → C y)) → C x) → C a := by
  constructor
  · intro h C hC
    by_contra hn
    have hs : ∀ x : S, ∃ y, ¬ C x → A x → rel x y ∧ ¬ C y := by
      intro x
      by_cases h1 : ¬ C x ∧ A x
      · have h2 : ¬ ∀ y, rel x y → C y := fun h3 => h1.1 (hC x (Or.inr ⟨h1.2, h3⟩))
        push Not at h2
        obtain ⟨y, hy⟩ := h2
        exact ⟨y, fun _ _ => hy⟩
      · exact ⟨x, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
    choose f hf using hs
    choose g hg using tot
    let F : S → S := fun x => if ¬ C x ∧ A x then f x else g x
    have hF : ∀ x, rel x (F x) := by
      intro x; simp only [F]; split_ifs with h1
      · exact (hf x h1.1 h1.2).1
      · exact hg x
    obtain ⟨k, hk, hj⟩ := h (fun i => F^[i] a)
      ⟨rfl, fun i => by beta_reduce; rw [Function.iterate_succ_apply']; exact hF _⟩
    have : ∀ i ≤ k, ¬ C (F^[i] a) := by
      intro i
      induction i with
      | zero => intro _; exact hn
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : A (F^[i] a) := hj i (by omega)
        rw [Function.iterate_succ_apply']
        have e : F (F^[i] a) = f (F^[i] a) := if_pos ⟨h1, h2⟩
        rw [e]; exact (hf _ h1 h2).2
    exact this k le_rfl (hC _ (Or.inl hk))
  · intro h
    refine h (fun a => ∀ π, Pth rel a π → ∃ k, B (π k) ∧ ∀ j < k, A (π j)) ?_
    rintro x (hx | ⟨hx, hy⟩) π ⟨h0, h1⟩
    · exact ⟨0, by rwa [h0], fun j hj => absurd hj (by omega)⟩
    · obtain ⟨k, hk, hj⟩ := hy (π 1) (by simpa [h0] using h1 0) (fun i => π (i+1))
        ⟨rfl, fun i => h1 _⟩
      refine ⟨k+1, hk, fun j hj' => ?_⟩
      cases j with
      | zero => rwa [h0]
      | succ j => exact hj j (by omega)

-- rank types as a refinement chain
def SatS {S : Type} (Z : S → S → Prop) (U : S → Prop) : Prop := ∀ a b, Z a b → (U a ↔ U b)
def LocS (G : Kripke) (_ : ℕ) (Z : G.S → G.S → Prop) (a b : G.S) : Prop :=
  ∀ U, SatS Z U → ∀ V, SatS Z V →
    ((∃ y, G.rel a y ∧ U y) ↔ (∃ y, G.rel b y ∧ U y)) ∧
    ((∀ C : G.S → Prop, (∀ x, (V x ∨ (U x ∧ ∃ y, G.rel x y ∧ C y)) → C x) → C a) ↔
      (∀ C : G.S → Prop, (∀ x, (V x ∨ (U x ∧ ∃ y, G.rel x y ∧ C y)) → C x) → C b)) ∧
    ((∀ C : G.S → Prop, (∀ x, (V x ∨ (U x ∧ ∀ y, G.rel x y → C y)) → C x) → C a) ↔
      (∀ C : G.S → Prop, (∀ x, (V x ∨ (U x ∧ ∀ y, G.rel x y → C y)) → C x) → C b))

def Teq (G : Kripke) (i : ℕ) (a b : G.S) : Prop := ∀ ψ, rk ψ ≤ i → (evalCTL G ψ a ↔ evalCTL G ψ b)

lemma eu_lfp (G : Kripke) (p q : CTL) (a : G.S) : evalCTL G (.eu p q) a ↔
    ∀ C : G.S → Prop, (∀ x, (evalCTL G q x ∨ (evalCTL G p x ∧ ∃ y, G.rel x y ∧ C y)) → C x) → C a :=
  lfpEU G.rel G.total _ _ a
lemma au_lfp (G : Kripke) (p q : CTL) (a : G.S) : evalCTL G (.au p q) a ↔
    ∀ C : G.S → Prop, (∀ x, (evalCTL G q x ∨ (evalCTL G p x ∧ ∀ y, G.rel x y → C y)) → C x) → C a :=
  lfpAU G.rel G.total _ _ a

-- on a finite system every saturated set is the extension of a formula of the given rank
lemma sat_def (G : Kripke) [Finite G.S] (i : ℕ) (U : G.S → Prop) (hU : SatS (Teq G i) U) :
    ∃ ψ, rk ψ ≤ i ∧ ∀ x, evalCTL G ψ x ↔ U x := by
  classical
  let D : Set (Set G.S) := {A | ∃ ψ, rk ψ ≤ i ∧ ∀ x, evalCTL G ψ x ↔ x ∈ A}
  have Dc : ∀ A ∈ D, Aᶜ ∈ D := by
    rintro A ⟨ψ, h, e⟩; exact ⟨.not ψ, h, fun x => not_congr (e x)⟩
  have Di : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D := by
    rintro A ⟨ψ, h, e⟩ B ⟨ψ', h', e'⟩
    exact ⟨.and ψ ψ', max_le h h', fun x => and_congr (e x) (e' x)⟩
  have Du : (univ : Set G.S) ∈ D := ⟨.tt, Nat.zero_le _, fun x => Iff.rfl⟩
  have Dfi : ∀ (f : G.S → Set G.S), (∀ x, f x ∈ D) → (⋂ x, f x) ∈ D := by
    intro f hf
    have : ∀ s : Set G.S, s.Finite → (⋂ x ∈ s, f x) ∈ D := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty => simpa using Du
      | insert _ _ ih => rw [Set.biInter_insert]; exact Di _ (hf _) _ ih
    simpa using this univ (Set.toFinite _)
  have sep : ∀ a b, ∃ A ∈ D, a ∈ A ∧ (b ∈ A → Teq G i a b) := by
    intro a b
    by_cases h : Teq G i a b
    · exact ⟨univ, Du, trivial, fun _ => h⟩
    · have h' := h
      unfold Teq at h; push Not at h
      obtain ⟨ψ, h1, h2 | h2⟩ := h
      · exact ⟨{x | evalCTL G ψ x}, ⟨ψ, h1, fun x => Iff.rfl⟩, h2.1, fun h3 => absurd h3 h2.2⟩
      · exact ⟨{x | evalCTL G ψ x}ᶜ, Dc _ ⟨ψ, h1, fun x => Iff.rfl⟩, h2.1, fun h3 => absurd h2.2 h3⟩
  choose A hA1 hA2 hA3 using sep
  have h1 : ∀ a, (⋂ b, A a b) ∈ D := fun a => Dfi _ (hA1 a)
  have h2 : (⋂ a, if U a then (⋂ b, A a b)ᶜ else univ) ∈ D := by
    apply Dfi; intro a; split_ifs
    · exact Dc _ (h1 a)
    · exact Du
  obtain ⟨ψ, h3, h4⟩ := Dc _ h2
  refine ⟨ψ, h3, fun x => ?_⟩
  rw [h4]
  simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall]
  constructor
  · rintro ⟨a, ha⟩
    split_ifs at ha with hu
    · simp only [Set.mem_compl_iff, not_not] at ha
      exact (hU a x (hA3 a x (Set.mem_iInter.1 ha x))).1 hu
    · exact absurd trivial ha
  · intro hx
    refine ⟨x, ?_⟩
    rw [if_pos hx]
    simp only [Set.mem_compl_iff, not_not]
    exact Set.mem_iInter.2 fun b => hA2 x b

lemma teq_zero (G : Kripke) (a b : G.S) :
    Teq G 0 a b ↔ ∀ p < 2^0, (G.val a p ↔ G.val b p) := by
  constructor
  · intro h p hp; exact h (.atom p) (Nat.size_le.2 hp)
  · intro h ψ
    induction ψ with
    | tt => intro _; exact Iff.rfl
    | atom p => intro hp; exact h p (Nat.size_le.1 hp)
    | not a ih => intro hp; exact not_congr (ih hp)
    | and p q h1 h2 =>
      intro hp; exact and_congr (h1 (le_of_max_le_left hp)) (h2 (le_of_max_le_right hp))
    | ex a => intro hp; simp only [rk] at hp; omega
    | eu a b => intro hp; simp only [rk] at hp; omega
    | au a b => intro hp; simp only [rk] at hp; omega

lemma teq_succ (G : Kripke) [Finite G.S] (i : ℕ) (a b : G.S) :
    Teq G (i+1) a b ↔ (∀ p < 2^(i+1), (G.val a p ↔ G.val b p)) ∧ LocS G i (Teq G i) a b := by
  constructor
  · intro h
    refine ⟨fun p hp => h (.atom p) (Nat.size_le.2 hp), fun U hU V hV => ?_⟩
    obtain ⟨u, u1, u2⟩ := sat_def G i U hU
    obtain ⟨v, v1, v2⟩ := sat_def G i V hV
    have e1 := h (.ex u) (by simp only [rk]; omega)
    have e2 := h (.eu u v) (by simp only [rk]; omega)
    have e3 := h (.au u v) (by simp only [rk]; omega)
    rw [eu_lfp, eu_lfp] at e2
    rw [au_lfp, au_lfp] at e3
    simp only [evalCTL, u2, v2] at e1 e2 e3
    exact ⟨e1, e2, e3⟩
  · rintro ⟨h1, h2⟩ ψ
    have hs : ∀ φ, rk φ ≤ i → SatS (Teq G i) (evalCTL G φ) := fun φ h a b e => e φ h
    induction ψ with
    | tt => intro _; exact Iff.rfl
    | atom p => intro hp; exact h1 p (Nat.size_le.1 hp)
    | not a ih => intro hp; exact not_congr (ih hp)
    | and p q h1 h2 =>
      intro hp; exact and_congr (h1 (le_of_max_le_left hp)) (h2 (le_of_max_le_right hp))
    | ex p => intro hp; simp only [rk] at hp; exact (h2 _ (hs p (by omega)) _ (hs p (by omega))).1
    | eu p q =>
      intro hp; simp only [rk] at hp
      rw [eu_lfp, eu_lfp]
      exact (h2 _ (hs p (by omega)) _ (hs q (by omega))).2.1
    | au p q =>
      intro hp; simp only [rk] at hp
      rw [au_lfp, au_lfp]
      exact (h2 _ (hs p (by omega)) _ (hs q (by omega))).2.2

-- change of system along an injective map with closed range
lemma pmor (K L : Kripke) (f : K.S → L.S) (hf : Function.Injective f) (A : ℕ)
    (hv : ∀ s, ∀ p < A, (L.val (f s) p ↔ K.val s p)) (h1 : ∀ s t, K.rel s t → L.rel (f s) (f t))
    (h2 : ∀ s t', L.rel (f s) t' → ∃ t, t' = f t ∧ K.rel s t) (s : K.S) (P : (ℕ → K.S) → Prop)
    (P' : (ℕ → L.S) → Prop) (hP : ∀ π, P' (fun i => f (π i)) ↔ P π) :
    ((∃ π, Pth K.rel s π ∧ P π) ↔ ∃ π, Pth L.rel (f s) π ∧ P' π) ∧
    ((∀ π, Pth K.rel s π → P π) ↔ ∀ π, Pth L.rel (f s) π → P' π) := by
  have up : ∀ π, Pth K.rel s π → Pth L.rel (f s) (fun i => f (π i)) :=
    fun π h => ⟨congrArg f h.1, fun i => h1 _ _ (h.2 i)⟩
  have dn : ∀ π', Pth L.rel (f s) π' → ∃ π, Pth K.rel s π ∧ π' = fun i => f (π i) := by
    intro π' ⟨h, h'⟩
    have : ∀ i, ∃ x, π' i = f x := by
      intro i
      induction i with
      | zero => exact ⟨s, h⟩
      | succ i ih =>
        obtain ⟨x, hx⟩ := ih
        have := h' i; rw [hx] at this
        obtain ⟨t, ht, -⟩ := h2 _ _ this; exact ⟨t, ht⟩
    choose π hπ using this
    refine ⟨π, ⟨hf ((hπ 0).symm.trans h), fun i => ?_⟩, funext hπ⟩
    have := h' i; rw [hπ i, hπ (i+1)] at this
    obtain ⟨t, ht, h3⟩ := h2 _ _ this
    rwa [hf ht]
  constructor
  · constructor
    · rintro ⟨π, h, h'⟩; exact ⟨_, up π h, (hP π).2 h'⟩
    · rintro ⟨π', h, h'⟩; obtain ⟨π, h3, rfl⟩ := dn π' h; exact ⟨π, h3, (hP π).1 h'⟩
  · constructor
    · intro H π' h; obtain ⟨π, h3, rfl⟩ := dn π' h; exact (hP π).2 (H π h3)
    · intro H π h; exact (hP π).1 (H _ (up π h))

def okA (A : ℕ) : LTL → Prop
  | .tt => True
  | .atom p => p < A
  | .not a => okA A a
  | .and a b => okA A a ∧ okA A b
  | .next a => okA A a
  | .until a b => okA A a ∧ okA A b

lemma ok_eval (A : ℕ) (φ : LTL) (h : okA A φ) (tr tr' : ℕ → ℕ → Prop)
    (e : ∀ i, ∀ p < A, (tr i p ↔ tr' i p)) : evalLTL φ tr ↔ evalLTL φ tr' := by
  induction φ generalizing tr tr' with
  | tt => exact Iff.rfl
  | atom p => exact e 0 p h
  | not a ih => exact not_congr (ih h _ _ e)
  | and a b h1 h2 => exact and_congr (h1 h.1 _ _ e) (h2 h.2 _ _ e)
  | next a ih => exact ih h _ _ fun i p => e _ p
  | «until» a b h1 h2 =>
    exact exists_congr fun k => and_congr (h2 h.2 _ _ fun i p => e _ p)
      (forall_congr' fun j => imp_congr Iff.rfl (h1 h.1 _ _ fun i p => e _ p))

lemma pmor_ctl (K L : Kripke) (f : K.S → L.S) (hf : Function.Injective f) (A : ℕ)
    (hv : ∀ s, ∀ p < A, (L.val (f s) p ↔ K.val s p)) (h1 : ∀ s t, K.rel s t → L.rel (f s) (f t))
    (h2 : ∀ s t', L.rel (f s) t' → ∃ t, t' = f t ∧ K.rel s t) (d : ℕ) (hd : 2^d ≤ A) (ψ : CTL)
    (h : rk ψ ≤ d) : ∀ s, evalCTL L ψ (f s) ↔ evalCTL K ψ s := by
  induction ψ with
  | tt => intro s; exact Iff.rfl
  | atom p => intro s; exact hv s p ((Nat.size_le.1 h).trans_le hd)
  | not a ih => intro s; exact not_congr (ih h s)
  | and a b ha hb =>
    intro s; exact and_congr (ha (le_of_max_le_left h) s) (hb (le_of_max_le_right h) s)
  | ex a ih =>
    intro s
    have ih := ih (by simp only [rk] at h; omega)
    constructor
    · rintro ⟨t', h3, h4⟩
      obtain ⟨t, rfl, h5⟩ := h2 _ _ h3
      exact ⟨t, h5, (ih t).1 h4⟩
    · rintro ⟨t, h3, h4⟩; exact ⟨f t, h1 _ _ h3, (ih t).2 h4⟩
  | eu a b ha hb =>
    intro s
    have ha := ha (by simp only [rk] at h; omega)
    have hb := hb (by simp only [rk] at h; omega)
    exact (pmor K L f hf A hv h1 h2 s
      (fun π => ∃ k, evalCTL K b (π k) ∧ ∀ j < k, evalCTL K a (π j))
      (fun π => ∃ k, evalCTL L b (π k) ∧ ∀ j < k, evalCTL L a (π j))
      (fun π => by simp only [ha, hb])).1.symm
  | au a b ha hb =>
    intro s
    have ha := ha (by simp only [rk] at h; omega)
    have hb := hb (by simp only [rk] at h; omega)
    exact (pmor K L f hf A hv h1 h2 s
      (fun π => ∃ k, evalCTL K b (π k) ∧ ∀ j < k, evalCTL K a (π j))
      (fun π => ∃ k, evalCTL L b (π k) ∧ ∀ j < k, evalCTL L a (π j))
      (fun π => by simp only [ha, hb])).2.symm

lemma pmor_ltl (K L : Kripke) (f : K.S → L.S) (hf : Function.Injective f) (A : ℕ)
    (hv : ∀ s, ∀ p < A, (L.val (f s) p ↔ K.val s p)) (h1 : ∀ s t, K.rel s t → L.rel (f s) (f t))
    (h2 : ∀ s t', L.rel (f s) t' → ∃ t, t' = f t ∧ K.rel s t) (φ : LTL) (h : okA A φ) (s : K.S) :
    satA L (f s) φ ↔ satA K s φ :=
  (pmor K L f hf A hv h1 h2 s (fun π => evalLTL φ (fun i => K.val (π i)))
    (fun π => evalLTL φ (fun i => L.val (π i)))
    (fun π => ok_eval A φ h _ _ fun i p hp => hv _ p hp)).2.symm

-- a run that is fair to countably many targets
lemma fair {Z K : Type} [Countable K] [Nonempty K] (E : Z → Z → Prop) (F : Z → K → Prop)
    (H : Z → Prop) (D : ℕ → K → Z → Prop)
    (D0 : ∀ k z, D 0 k z → ∃ z', H z' ∧ E z z' ∧ F z' k)
    (Ds : ∀ m k z, D (m+1) k z → ∃ z', H z' ∧ E z z' ∧ (F z' k ∨ D m k z'))
    (h : ∀ z, H z → ∀ k, ∃ m, D m k z) (z0 : Z) (h0 : H z0) :
    ∃ ζ : ℕ → Z, ζ 0 = z0 ∧ (∀ i, H (ζ i)) ∧ (∀ i, E (ζ i) (ζ (i+1))) ∧
      ∀ k, ∀ T, ∃ t ≥ T, F (ζ t) k := by
  classical
  let τ : Z → K → ℕ := fun z k => sInf {m | D m k z}
  have hw : ∀ z k, ∃ z', H z → H z' ∧ E z z' ∧ (¬ F z' k → τ z' k < τ z k) := by
    intro z k
    by_cases hz : H z
    · have h1 : D (τ z k) k z := Nat.sInf_mem (h z hz k)
      rcases hτ : τ z k with _ | m
      · rw [hτ] at h1
        obtain ⟨z', a, b, c⟩ := D0 _ _ h1
        exact ⟨z', fun _ => ⟨a, b, fun hn => absurd c hn⟩⟩
      · rw [hτ] at h1
        obtain ⟨z', a, b, c⟩ := Ds _ _ _ h1
        exact ⟨z', fun _ => ⟨a, b, fun hn =>
          Nat.lt_succ_of_le (Nat.sInf_le (c.resolve_left hn))⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose w hw using hw
  obtain ⟨s, hs⟩ := exists_surjective_nat K
  let e : ℕ → K := fun k => s k.unpair.1
  let stp : Z × ℕ → Z × ℕ := fun x =>
    (w x.1 (e x.2), if F (w x.1 (e x.2)) (e x.2) then x.2 + 1 else x.2)
  let z : ℕ → Z × ℕ := fun k => Nat.rec (z0, 0) (fun _ x => stp x) k
  have z1 : ∀ i, (z (i+1)).1 = w (z i).1 (e (z i).2) := fun i => rfl
  have z2 : ∀ i, (z (i+1)).2 = if F (z (i+1)).1 (e (z i).2) then (z i).2 + 1 else (z i).2 :=
    fun i => rfl
  have inv : ∀ i, H (z i).1 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => rw [z1]; exact (hw _ _ ih).1
  have kle : ∀ i, (z (i+1)).2 = (z i).2 ∨ (z (i+1)).2 = (z i).2 + 1 := by
    intro i; rw [z2]; split_ifs <;> simp
  have kle' : ∀ i, (z i).2 ≤ i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rcases kle i with h | h <;> omega
  have prog : ∀ t, ∃ t' ≥ t, (z t').2 = (z t).2 ∧ (z (t'+1)).2 = (z t).2 + 1 := by
    intro t
    refine Classical.byContradiction fun hc => ?_
    have hk : ∀ j, (z (t+j)).2 = (z t).2 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rcases kle (t+j) with h | h
        · exact h.trans ih
        · exact absurd ⟨t+j, by omega, ih, h.trans (by rw [ih])⟩ hc
    have hd : ∀ j, τ (z (t+j)).1 (e (z t).2) + j ≤ τ (z t).1 (e (z t).2) := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have h1 := z2 (t+j)
        have h2 := hk (j+1)
        rw [← Nat.add_assoc] at h2
        rw [h2, hk j] at h1
        have h3 : ¬ F (z (t+j+1)).1 (e (z t).2) := by
          intro h4; rw [if_pos h4] at h1; omega
        have h5 := (hw _ (e (z t).2) (inv (t+j))).2.2
        have h6 := z1 (t+j)
        rw [hk j] at h6
        rw [← h6] at h5
        have := h5 h3
        rw [← Nat.add_assoc t j 1]; omega
    have := hd (τ (z t).1 (e (z t).2) + 1)
    omega
  have hit : ∀ m, ∃ t, (z t).2 = m := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨t, rfl⟩ := ih
      obtain ⟨t', -, -, h⟩ := prog t
      exact ⟨t'+1, h⟩
  refine ⟨fun i => (z i).1, rfl, inv, fun i => (hw _ _ (inv i)).2.1, fun k T => ?_⟩
  obtain ⟨a, rfl⟩ := hs k
  obtain ⟨t, ht⟩ := hit (Nat.pair a T)
  obtain ⟨t', h1, h2, h3⟩ := prog t
  have h4 := kle' t'
  have h5 := Nat.right_le_pair a T
  refine ⟨t'+1, by omega, ?_⟩
  have h6 : e (z t').2 = s a := by simp [e, h2, ht]
  rw [z2, h6] at h3
  refine Classical.byContradiction fun hcon => ?_
  simp only at hcon
  rw [if_neg hcon] at h3; omega
end D
section E1
open OMA.S_ltl_in_ctl_decidable

lemma code1 (m : ℕ) (P : ℕ → Prop) : ∃ z < 2^m, ∀ i < m, (z.testBit i = true ↔ P i) := by
  classical
  refine ⟨Nat.ofBits (fun i : Fin m => decide (P i)), Nat.ofBits_lt_two_pow _, fun i hi => ?_⟩
  rw [Nat.testBit_ofBits_lt _ _ hi]; simp

lemma idx_lt {n W x u : ℕ} (hx : x < n) (hu : u < W) : x * W + u < n * W := by
  calc x * W + u < x * W + W := by omega
    _ = (x+1) * W := by ring
    _ ≤ n * W := Nat.mul_le_mul_right _ hx

lemma code2 (n W : ℕ) (P : ℕ → ℕ → Prop) :
    ∃ z < 2^(n*W), ∀ x < n, ∀ u < W, (z.testBit (x*W+u) = true ↔ P x u) := by
  obtain ⟨z, hz, h⟩ := code1 (n*W) (fun i => P (i / W) (i % W))
  refine ⟨z, hz, fun x hx u hu => ?_⟩
  rw [h _ (idx_lt hx hu)]
  have h1 : (x*W+u) / W = x := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
  have h2 : (x*W+u) % W = u := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  rw [h1, h2]

lemma code3 (m n : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    ∃ z < 2^(m*n*n), ∀ i < m, ∀ x < n, ∀ u < n, (z.testBit ((i*n+x)*n+u) = true ↔ P i x u) := by
  obtain ⟨z, hz, h⟩ := code2 (m*n) n (fun j u => P (j / n) (j % n) u)
  refine ⟨z, hz, fun i hi x hx u hu => ?_⟩
  rw [h _ (idx_lt hi hx) _ hu]
  have h1 : (i*n+x) / n = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  have h2 : (i*n+x) % n = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  rw [h1, h2]

lemma qall {n : ℕ} (P : (Fin n → Prop) → Prop) :
    (∀ U < 2^n, P (fun i => U.testBit i.1 = true)) ↔ ∀ U, P U := by
  constructor
  · intro h U
    obtain ⟨z, hz, e⟩ := code1 n (fun i => ∃ h : i < n, U ⟨i, h⟩)
    have : (fun i : Fin n => z.testBit i.1 = true) = U := by
      funext i; exact propext ((e i.1 i.2).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩)
    exact this ▸ h z hz
  · intro h U _; exact h _

-- bounded forms
def Tk (b : List Bool) (k : ℕ) (x y z : Bool) : Prop :=
  b[k]? = some x ∧ b[k+1]? = some y ∧ b[k+2]? = some z

def Pnum (b : List Bool) (k p m : ℕ) : Prop :=
  p < 2^m ∧ (∀ j < m, m = j+1 → p.testBit j = true) ∧
  (∀ j < m, b[k+2*j]? = some true ∧ (p.testBit j = true → b[k+2*j+1]? = some true) ∧
    (¬ p.testBit j = true → b[k+2*j+1]? = some false)) ∧
  b[k+2*m]? = some false ∧ b[k+2*m+1]? = some false

def Prule (b : List Bool) (L : ℕ) (y : ℕ → ℕ → Prop) (k e : ℕ) : Prop :=
  (Tk b k false false false ∧ e = k+3) ∨
  (Tk b k false false true ∧ ∃ p < 2^(L+1), ∃ m < L+1, Pnum b (k+3) p m ∧ e = k+3+2*m+2) ∨
  ((Tk b k false true false ∨ Tk b k true false false) ∧ y (k+3) e) ∨
  ((Tk b k false true true ∨ Tk b k true false true) ∧ ∃ m < L+1, y (k+3) m ∧ y m e)

def Yok (b : List Bool) (L : ℕ) (y : ℕ → ℕ → Prop) : Prop :=
  ∀ k < L+1, ∀ e < L+1, (y k e ↔ Prule b L y k e)

def Coh (b : List Bool) (L : ℕ) (y : ℕ → ℕ → Prop) (wx v v' : ℕ → Prop) : Prop :=
  ∀ k < L+1, (∃ e < L+1, y k e) →
    (Tk b k false false false → v k) ∧
    (Tk b k false false true → ∀ p < 2^(L+1), ∀ m < L+1, Pnum b (k+3) p m → (v k ↔ wx p)) ∧
    (Tk b k false true false → (v k ↔ ¬ v (k+3))) ∧
    (Tk b k true false false → (v k ↔ v' (k+3))) ∧
    (∀ m < L+1, y (k+3) m →
      (Tk b k false true true → (v k ↔ (v (k+3) ∧ v m))) ∧
      (Tk b k true false true → (v k ↔ (v m ∨ (v (k+3) ∧ v' k)))))

def Ful (b : List Bool) (L : ℕ) (y : ℕ → ℕ → Prop) (v : ℕ → Prop) (k : ℕ) : Prop :=
  ∀ m < L+1, Tk b k true false true → y (k+3) m → v k → v m

def Rch (b : List Bool) (L n W : ℕ) (y E wr : ℕ → ℕ → Prop) (H x u k : ℕ) : Prop :=
  ∀ C < 2^(n*W), (∀ x1 < n, ∀ u1 < W, H.testBit (x1*W+u1) = true →
    (∃ x2 < n, ∃ u2 < W, H.testBit (x2*W+u2) = true ∧ E x1 x2 ∧
      Coh b L y (wr x1) (fun k => u1.testBit k = true) (fun k => u2.testBit k = true) ∧
      (Ful b L y (fun k => u2.testBit k = true) k ∨ C.testBit (x2*W+u2) = true)) →
      C.testBit (x1*W+u1) = true) → C.testBit (x*W+u) = true

def Esat (b : List Bool) (L n W : ℕ) (y E wr : ℕ → ℕ → Prop) (s : ℕ) : Prop :=
  ∃ v < W, ¬ v.testBit 0 = true ∧ ∃ H < 2^(n*W), H.testBit (s*W+v) = true ∧
    ∀ x < n, ∀ u < W, H.testBit (x*W+u) = true → ∀ k < L+1, (∃ e < L+1, y k e) →
      Rch b L n W y E wr H x u k

def Dsat (n : ℕ) (z : ℕ → ℕ → Prop) (U : ℕ) : Prop :=
  ∀ a < n, ∀ c < n, z a c → (U.testBit a = true ↔ U.testBit c = true)

def DU (n : ℕ) (E : ℕ → ℕ → Prop) (U V a : ℕ) : Prop :=
  ∀ C < 2^n, (∀ x < n, (V.testBit x = true ∨ (U.testBit x = true ∧ ∃ y < n, E x y ∧
    C.testBit y = true)) → C.testBit x = true) → C.testBit a = true
def DA (n : ℕ) (E : ℕ → ℕ → Prop) (U V a : ℕ) : Prop :=
  ∀ C < 2^n, (∀ x < n, (V.testBit x = true ∨ (U.testBit x = true ∧ ∀ y < n, E x y →
    C.testBit y = true)) → C.testBit x = true) → C.testBit a = true

def LocN (n : ℕ) (E z : ℕ → ℕ → Prop) (a c : ℕ) : Prop :=
  ∀ U < 2^n, Dsat n z U → ∀ V < 2^n, Dsat n z V →
    ((∃ y < n, E a y ∧ U.testBit y = true) ↔ (∃ y < n, E c y ∧ U.testBit y = true)) ∧
    (DU n E U V a ↔ DU n E U V c) ∧ (DA n E U V a ↔ DA n E U V c)

def Crhs (n : ℕ) (E wr : ℕ → ℕ → Prop) (z : ℕ → ℕ → ℕ → Prop) (i a c : ℕ) : Prop :=
  (∀ p < 2^i, (wr a p ↔ wr c p)) ∧ ∀ i' < i, i = i'+1 → LocN n E (z i') a c

def FailP (b : List Bool) (L d N A : ℕ) : Prop :=
  ∃ n < N+1, ∃ e < 2^(n*n), ∃ w < 2^(n*A), ∃ Z < 2^((d+1)*n*n), ∃ Y < 2^((L+1)*(L+1)),
    (∀ a < n, ∃ c < n, e.testBit (a*n+c) = true) ∧
    (∀ i < d+1, ∀ a < n, ∀ c < n, (Z.testBit ((i*n+a)*n+c) = true ↔
      Crhs n (fun a c => e.testBit (a*n+c) = true) (fun a p => p < A ∧ w.testBit (a*A+p) = true)
        (fun i a c => Z.testBit ((i*n+a)*n+c) = true) i a c)) ∧
    Yok b L (fun k e => Y.testBit (k*(L+1)+e) = true) ∧
    ∃ s < n, ∃ t < n, Z.testBit ((d*n+s)*n+t) = true ∧
      ¬ Esat b L n (2^(L+1)) (fun k e => Y.testBit (k*(L+1)+e) = true)
        (fun a c => e.testBit (a*n+c) = true) (fun a p => p < A ∧ w.testBit (a*A+p) = true) s ∧
      Esat b L n (2^(L+1)) (fun k e => Y.testBit (k*(L+1)+e) = true)
        (fun a c => e.testBit (a*n+c) = true) (fun a p => p < A ∧ w.testBit (a*A+p) = true) t

-- the finite system described by numbers
def mkG (n : ℕ) (E wr : ℕ → ℕ → Prop) (tot : ∀ a < n, ∃ c < n, E a c) : Kripke where
  S := Fin n
  rel a c := E a.1 c.1
  total a := by obtain ⟨c, hc, h⟩ := tot a.1 a.2; exact ⟨⟨c, hc⟩, h⟩
  val a p := wr a.1 p

lemma loc_eq (n : ℕ) (E wr : ℕ → ℕ → Prop) (tot : ∀ a < n, ∃ c < n, E a c) (z : ℕ → ℕ → Prop)
    (a c : ℕ) (ha : a < n) (hc : c < n) :
    LocN n E z a c ↔ LocS (mkG n E wr tot) 0 (fun a c : Fin n => z a.1 c.1) ⟨a, ha⟩ ⟨c, hc⟩ := by
  have e1 : ∀ U : ℕ, Dsat n z U ↔ SatS (fun a c : Fin n => z a.1 c.1)
      (fun i : Fin n => U.testBit i.1 = true) := by
    intro U; simp only [Dsat, SatS, Fin.forall_iff]
  have e2 : ∀ (U V a : ℕ) (ha : a < n), DU n E U V a ↔ ∀ C : Fin n → Prop,
      (∀ x : Fin n, (V.testBit x.1 = true ∨ (U.testBit x.1 = true ∧ ∃ y : Fin n, E x.1 y.1 ∧ C y)) →
        C x) → C ⟨a, ha⟩ := by
    intro U V a ha
    rw [← qall]
    simp only [DU, Fin.forall_iff, Fin.exists_iff, exists_prop]
  have e3 : ∀ (U V a : ℕ) (ha : a < n), DA n E U V a ↔ ∀ C : Fin n → Prop,
      (∀ x : Fin n, (V.testBit x.1 = true ∨ (U.testBit x.1 = true ∧ ∀ y : Fin n, E x.1 y.1 → C y)) →
        C x) → C ⟨a, ha⟩ := by
    intro U V a ha
    rw [← qall]
    simp only [DA, Fin.forall_iff]
  have e4 : ∀ (U a : ℕ), (∃ y < n, E a y ∧ U.testBit y = true) ↔
      ∃ y : Fin n, E a y.1 ∧ U.testBit y.1 = true := by
    intro U a; simp only [Fin.exists_iff, exists_prop]
  unfold LocN
  simp only [e1, e2 _ _ a ha, e2 _ _ c hc, e3 _ _ a ha, e3 _ _ c hc, e4]
  constructor
  · intro h U hU V hV
    revert V
    revert U
    refine (qall (n := n) (fun U => SatS (fun a c : Fin n => z a.1 c.1) U → ∀ V : Fin n → Prop,
      SatS (fun a c : Fin n => z a.1 c.1) V → _)).1 ?_
    intro U hU h1
    refine (qall (n := n) (fun V => SatS (fun a c : Fin n => z a.1 c.1) V → _)).1 ?_
    intro V hV h2
    exact h U hU h1 V hV h2
  · intro h U _ h1 V _ h2
    exact h _ h1 _ h2

lemma crhs_eq (n : ℕ) (E wr : ℕ → ℕ → Prop) (tot : ∀ a < n, ∃ c < n, E a c)
    (z : ℕ → ℕ → ℕ → Prop) (i : ℕ)
    (hz : ∀ i' < i, ∀ a c : Fin n, z i' a.1 c.1 ↔ Teq (mkG n E wr tot) i' a c)
    (a c : Fin n) : Crhs n E wr z i a.1 c.1 ↔ Teq (mkG n E wr tot) i a c := by
  have : Finite (mkG n E wr tot).S := inferInstanceAs (Finite (Fin n))
  cases i with
  | zero =>
    refine Iff.trans ?_ (teq_zero (mkG n E wr tot) a c).symm
    exact ⟨fun h => h.1, fun h => ⟨h, fun i' hi' => absurd hi' (by omega)⟩⟩
  | succ i =>
    refine Iff.trans ?_ (teq_succ (mkG n E wr tot) i a c).symm
    refine and_congr Iff.rfl ?_
    have e : (fun a c : Fin n => z i a.1 c.1) = Teq (mkG n E wr tot) i := by
      funext a c; exact propext (hz i (by omega) a c)
    have := loc_eq n E wr tot (z i) a.1 c.1 a.2 c.2
    rw [e] at this
    constructor
    · intro h; exact this.1 (h i (by omega) rfl)
    · intro h i' _ e'
      obtain rfl : i' = i := by omega
      exact this.2 h
end E1

section E2
open OMA.S_ltl_in_ctl_decidable
def At (b : List Bool) (k : ℕ) (θ : LTL) : Prop := ∃ r, b.drop k = encLTL θ ++ r

lemma dc (b : List Bool) (k : ℕ) (x : Bool) (t : List Bool) :
    b.drop k = x :: t ↔ b[k]? = some x ∧ b.drop (k+1) = t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun l => l[0]?) h
      simpa [List.getElem?_drop] using this
    · have := congrArg (fun l => l.drop 1) h
      simpa [List.drop_drop] using this
  · rintro ⟨h, rfl⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact List.drop_eq_getElem_cons hk

lemma dt (b : List Bool) (k : ℕ) (x y z : Bool) (t : List Bool) :
    b.drop k = x :: y :: z :: t ↔ Tk b k x y z ∧ b.drop (k+3) = t := by
  rw [dc, dc, dc]; unfold Tk; tauto

lemma num_list (b : List Bool) (l : List Bool) : ∀ k,
    (∃ r, b.drop k = (l.flatMap (fun b => [true, b]) ++ [false, false]) ++ r) ↔
    (∀ j < l.length, b[k+2*j]? = some true ∧ b[k+2*j+1]? = some (l.getI j)) ∧
      b[k+2*l.length]? = some false ∧ b[k+2*l.length+1]? = some false := by
  induction l with
  | nil => intro k; simp [dc]
  | cons c l ih =>
    intro k
    have e : (∃ r, b.drop k = ((c :: l).flatMap (fun b => [true, b]) ++ [false, false]) ++ r) ↔
        b[k]? = some true ∧ b[k+1]? = some c ∧
          ∃ r, b.drop (k+2) = (l.flatMap (fun b => [true, b]) ++ [false, false]) ++ r := by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, dc]
      constructor
      · rintro ⟨r, h1, h2, h3⟩; exact ⟨h1, h2, r, h3⟩
      · rintro ⟨h1, h2, r, h3⟩; exact ⟨r, h1, h2, h3⟩
    rw [e, ih (k+2)]
    have a1 : k + 2 + 2 * l.length = k + 2 * (l.length + 1) := by ring
    simp only [List.length_cons, a1]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun j hj => ?_, h4⟩
      cases j with
      | zero => exact ⟨h1, by simpa using h2⟩
      | succ j =>
        have := h3 j (by omega)
        rw [show k + 2 + 2 * j = k + 2 * (j+1) by ring] at this
        simpa using this
    · rintro ⟨h1, h4⟩
      refine ⟨(h1 0 (by omega)).1, by simpa using (h1 0 (by omega)).2, fun j hj => ?_, h4⟩
      have := h1 (j+1) (by omega)
      rw [show k + 2 + 2 * j = k + 2 * (j+1) by ring]
      simpa using this

lemma num_iff (b : List Bool) (k p m : ℕ) :
    Pnum b k p m ↔ (∃ r, b.drop k = encNat p ++ r) ∧ m = Nat.size p := by
  have key : (∃ r, b.drop k = encNat p ++ r) ↔ (∀ j < Nat.size p, b[k+2*j]? = some true ∧
      b[k+2*j+1]? = some (p.testBit j)) ∧
      b[k+2*Nat.size p]? = some false ∧ b[k+2*Nat.size p+1]? = some false := by
    have := num_list b (Nat.bits p) k
    simp only [← Nat.testBit_eq_inth, Nat.size_eq_bits_len] at this
    exact this
  have key2 : (p < 2^m ∧ ∀ j < m, m = j+1 → p.testBit j = true) ↔ m = Nat.size p := by
    constructor
    · rintro ⟨h1, h2⟩
      refine le_antisymm ?_ (Nat.size_le.2 h1)
      rcases m with _ | j
      · exact Nat.zero_le _
      · exact Nat.lt_size.2 (Nat.ge_two_pow_of_testBit (h2 j (by omega) rfl))
    · rintro rfl
      refine ⟨Nat.lt_size_self p, fun j hj e => ?_⟩
      have h1 : 2^j ≤ p := Nat.lt_size.1 hj
      have h2 : p < 2^(j+1) := e ▸ Nat.lt_size_self p
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : p / 2^j = 1 := by
        apply Nat.div_eq_of_lt_le <;> (rw [pow_succ] at h2; omega)
      simp [this]
  rw [key, ← key2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have e := key2.1 ⟨h1, h2⟩
    subst e
    refine ⟨⟨fun j hj => ⟨(h3 j hj).1, ?_⟩, h4⟩, h1, h2⟩
    cases hb : p.testBit j with
    | true => exact (h3 j hj).2.1 hb
    | false => exact (h3 j hj).2.2 (by simp [hb])
  · rintro ⟨⟨h3, h4⟩, h1, h2⟩
    have e := key2.1 ⟨h1, h2⟩
    subst e
    refine ⟨h1, h2, fun j hj => ⟨(h3 j hj).1, fun h => ?_, fun h => ?_⟩, h4⟩
    · rw [(h3 j hj).2, h]
    · rw [(h3 j hj).2]; simpa using h

lemma encNat_len (p : ℕ) : (encNat p).length = 2 * Nat.size p + 2 := by
  have : ∀ l : List Bool, (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]; ring
  simp [encNat, this, Nat.size_eq_bits_len]

lemma at_len {b : List Bool} {k : ℕ} {θ : LTL} (h : At b k θ) :
    k + (encLTL θ).length ≤ b.length := by
  obtain ⟨r, h⟩ := h
  have h1 := congrArg List.length h
  have h2 : 0 < (encLTL θ).length := by cases θ <;> simp [encLTL]
  simp at h1; omega

lemma at_tt (b : List Bool) (k : ℕ) : At b k .tt ↔ Tk b k false false false := by
  simp [At, encLTL, dt]
lemma at_atom (b : List Bool) (k p : ℕ) : At b k (.atom p) ↔
    Tk b k false false true ∧ Pnum b (k+3) p (Nat.size p) := by
  simp [At, encLTL, dt, num_iff]
lemma at_not (b : List Bool) (k : ℕ) (a : LTL) : At b k (.not a) ↔
    Tk b k false true false ∧ At b (k+3) a := by simp [At, encLTL, dt]
lemma at_next (b : List Bool) (k : ℕ) (a : LTL) : At b k (.next a) ↔
    Tk b k true false false ∧ At b (k+3) a := by simp [At, encLTL, dt]

lemma at_two (b : List Bool) (k : ℕ) (l1 l2 : List Bool) :
    (∃ r, b.drop k = l1 ++ (l2 ++ r)) ↔ (∃ r, b.drop k = l1 ++ r) ∧
      ∃ r, b.drop (k + l1.length) = l2 ++ r := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨⟨_, h⟩, r, ?_⟩
    rw [← List.drop_drop, h]; simp
  · rintro ⟨⟨r, h⟩, r', h'⟩
    rw [← List.drop_drop, h] at h'
    refine ⟨r', ?_⟩
    rw [h]; simpa using h'

lemma at_and (b : List Bool) (k : ℕ) (a c : LTL) : At b k (.and a c) ↔
    Tk b k false true true ∧ At b (k+3) a ∧ At b (k+3+(encLTL a).length) c := by
  simp [At, encLTL, dt, at_two]
lemma at_until (b : List Bool) (k : ℕ) (a c : LTL) : At b k (.until a c) ↔
    Tk b k true false true ∧ At b (k+3) a ∧ At b (k+3+(encLTL a).length) c := by
  simp [At, encLTL, dt, at_two]

lemma tk_inj {b : List Bool} {k : ℕ} {x y z x' y' z' : Bool} (h : Tk b k x y z)
    (h' : Tk b k x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rw [h1] at h1'; rw [h2] at h2'; rw [h3] at h3'
  exact ⟨Option.some.inj h1', Option.some.inj h2', Option.some.inj h3'⟩

lemma num_inj {b : List Bool} {k p p' m m' : ℕ} (h : Pnum b k p m) (h' : Pnum b k p' m') :
    p = p' ∧ m = m' := by
  obtain ⟨h1, -, h3, h4, -⟩ := h
  obtain ⟨h1', -, h3', h4', -⟩ := h'
  have hm : m = m' := by
    rcases lt_trichotomy m m' with h | h | h
    · have := (h3' m h).1; rw [h4] at this; simp at this
    · exact h
    · have := (h3 m' h).1; rw [h4'] at this; simp at this
  subst hm
  refine ⟨Nat.eq_of_testBit_eq fun j => ?_, rfl⟩
  by_cases hj : j < m
  · have a1 := (h3 j hj).2
    have a2 := (h3' j hj).2
    cases hb : p.testBit j <;> cases hb' : p'.testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (h1'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma at_inj {b : List Bool} (θ : LTL) : ∀ {k θ'}, At b k θ → At b k θ' → θ = θ' := by
  induction θ with
  | tt =>
    intro k θ' h h'
    rw [at_tt] at h
    cases θ' <;> first | rfl | (simp only [at_atom, at_not, at_next, at_and, at_until] at h'
                                have := tk_inj h h'.1
                                simp at this)
  | atom p =>
    intro k θ' h h'
    rw [at_atom] at h
    cases θ' <;> simp only [at_tt, at_atom, at_not, at_next, at_and, at_until] at h' <;>
      first | (have := tk_inj h.1 h'; simp at this) | (have := tk_inj h.1 h'.1; simp at this) | skip
    rw [(num_inj h.2 h'.2).1]
  | not a ih =>
    intro k θ' h h'
    rw [at_not] at h
    cases θ' <;> simp only [at_tt, at_atom, at_not, at_next, at_and, at_until] at h' <;>
      first | (have := tk_inj h.1 h'; simp at this) | (have := tk_inj h.1 h'.1; simp at this) | skip
    rw [ih h.2 h'.2]
  | next a ih =>
    intro k θ' h h'
    rw [at_next] at h
    cases θ' <;> simp only [at_tt, at_atom, at_not, at_next, at_and, at_until] at h' <;>
      first | (have := tk_inj h.1 h'; simp at this) | (have := tk_inj h.1 h'.1; simp at this) | skip
    rw [ih h.2 h'.2]
  | and a c h1 h2 =>
    intro k θ' h h'
    rw [at_and] at h
    cases θ' <;> simp only [at_tt, at_atom, at_not, at_next, at_and, at_until] at h' <;>
      first | (have := tk_inj h.1 h'; simp at this) | (have := tk_inj h.1 h'.1; simp at this) | skip
    have e := h1 h.2.1 h'.2.1
    subst e
    rw [h2 h.2.2 h'.2.2]
  | «until» a c h1 h2 =>
    intro k θ' h h'
    rw [at_until] at h
    cases θ' <;> simp only [at_tt, at_atom, at_not, at_next, at_and, at_until] at h' <;>
      first | (have := tk_inj h.1 h'; simp at this) | (have := tk_inj h.1 h'.1; simp at this) | skip
    have e := h1 h.2.1 h'.2.1
    subst e
    rw [h2 h.2.2 h'.2.2]

lemma num_bd {b : List Bool} {k p m : ℕ} (h : Pnum b k p m) :
    p < 2^(b.length+1) ∧ m < b.length + 1 ∧ m = Nat.size p := by
  have h1 := h.2.2.2.1
  obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h1
  exact ⟨h.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)), by omega, ((num_iff _ _ _ _).1 h).2⟩

-- the parse relation is the only solution
lemma yok_ex (b : List Bool) (y : ℕ → ℕ → Prop)
    (hy : ∀ k < b.length+1, ∀ e < b.length+1,
      (y k e ↔ ∃ θ, At b k θ ∧ e = k + (encLTL θ).length)) : Yok b b.length y := by
  intro k hk e he
  rw [hy k hk e he]
  constructor
  · rintro ⟨θ, h, h2⟩
    have hl := at_len h
    cases θ with
    | tt => left; exact ⟨(at_tt _ _).1 h, by simpa [encLTL] using h2⟩
    | atom p =>
      right; left
      have h := (at_atom _ _ _).1 h
      obtain ⟨a1, a2, a3⟩ := num_bd h.2
      refine ⟨h.1, p, a1, _, a2, h.2, ?_⟩
      rw [h2]; simp [encLTL, encNat_len]; omega
    | not a =>
      right; right; left
      have h := (at_not _ _ _).1 h
      simp [encLTL] at h2
      have := at_len h.2
      exact ⟨Or.inl h.1, (hy _ (by omega) _ he).2 ⟨a, h.2, by omega⟩⟩
    | next a =>
      right; right; left
      have h := (at_next _ _ _).1 h
      simp [encLTL] at h2
      have := at_len h.2
      exact ⟨Or.inr h.1, (hy _ (by omega) _ he).2 ⟨a, h.2, by omega⟩⟩
    | and a c =>
      right; right; right
      have h := (at_and _ _ _ _).1 h
      simp [encLTL] at h2
      have l1 := at_len h.2.1
      have l2 := at_len h.2.2
      exact ⟨Or.inl h.1, k+3+(encLTL a).length, by omega,
        (hy _ (by omega) _ (by omega)).2 ⟨a, h.2.1, rfl⟩,
        (hy _ (by omega) _ he).2 ⟨c, h.2.2, by omega⟩⟩
    | «until» a c =>
      right; right; right
      have h := (at_until _ _ _ _).1 h
      simp [encLTL] at h2
      have l1 := at_len h.2.1
      have l2 := at_len h.2.2
      exact ⟨Or.inr h.1, k+3+(encLTL a).length, by omega,
        (hy _ (by omega) _ (by omega)).2 ⟨a, h.2.1, rfl⟩,
        (hy _ (by omega) _ he).2 ⟨c, h.2.2, by omega⟩⟩
  · have hk3 : ∀ {x y z}, Tk b k x y z → k + 3 < b.length + 1 := by
      intro x y z h
      obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h.2.2
      omega
    rintro (⟨h, h2⟩ | ⟨h, p, hp, m, hm, h1, h2⟩ | ⟨h | h, h2⟩ | ⟨h | h, m, hm, h1, h2⟩)
    · exact ⟨.tt, (at_tt _ _).2 h, by simpa [encLTL] using h2⟩
    · have := (num_bd h1).2.2
      subst this
      exact ⟨.atom p, (at_atom _ _ _).2 ⟨h, h1⟩, by rw [h2]; simp [encLTL, encNat_len]; omega⟩
    · obtain ⟨a, h3, h4⟩ := (hy _ (hk3 h) _ he).1 h2
      exact ⟨.not a, (at_not _ _ _).2 ⟨h, h3⟩, by rw [h4]; simp [encLTL]; omega⟩
    · obtain ⟨a, h3, h4⟩ := (hy _ (hk3 h) _ he).1 h2
      exact ⟨.next a, (at_next _ _ _).2 ⟨h, h3⟩, by rw [h4]; simp [encLTL]; omega⟩
    · obtain ⟨a, h3, h4⟩ := (hy _ (hk3 h) _ hm).1 h1
      obtain ⟨c, h5, h6⟩ := (hy _ hm _ he).1 h2
      subst h4
      exact ⟨.and a c, (at_and _ _ _ _).2 ⟨h, h3, h5⟩, by rw [h6]; simp [encLTL]; omega⟩
    · obtain ⟨a, h3, h4⟩ := (hy _ (hk3 h) _ hm).1 h1
      obtain ⟨c, h5, h6⟩ := (hy _ hm _ he).1 h2
      subst h4
      exact ⟨.until a c, (at_until _ _ _ _).2 ⟨h, h3, h5⟩, by rw [h6]; simp [encLTL]; omega⟩

lemma yok_un (b : List Bool) (y : ℕ → ℕ → Prop) (h : Yok b b.length y) :
    ∀ k < b.length+1, ∀ e < b.length+1,
      (y k e ↔ ∃ θ, At b k θ ∧ e = k + (encLTL θ).length) := by
  let y' : ℕ → ℕ → Prop := fun k e => ∃ θ, At b k θ ∧ e = k + (encLTL θ).length
  have h' : Yok b b.length y' := yok_ex b y' (fun _ _ _ _ => Iff.rfl)
  have ypos : ∀ k e, y' k e → k < e := by
    rintro k e ⟨θ, -, h⟩
    have h2 : 0 < (encLTL θ).length := by cases θ <;> simp [encLTL]
    omega
  have : ∀ j k, k + j = b.length → ∀ e < b.length+1, (y k e ↔ y' k e) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro k hk e he
      have IH : ∀ k', k < k' → k' < b.length+1 → ∀ e < b.length+1, (y k' e ↔ y' k' e) :=
        fun k' h1 h2 => ih (b.length - k') (by omega) k' (by omega)
      rw [h k (by omega) e he, h' k (by omega) e he]
      have hk3 : ∀ {x y z}, Tk b k x y z → k + 3 < b.length + 1 := by
        intro x y z h
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h.2.2
        omega
      unfold Prule
      refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
      · refine and_congr_right fun ht => IH _ (by omega) ?_ _ he
        rcases ht with ht | ht <;> exact hk3 ht
      · refine and_congr_right fun ht => ?_
        have h3 : k + 3 < b.length + 1 := by rcases ht with ht | ht <;> exact hk3 ht
        refine exists_congr fun m => and_congr_right fun hm => ?_
        rw [IH _ (by omega) h3 _ hm]
        refine and_congr_right fun hm' => IH _ ?_ hm _ he
        have := ypos _ _ hm'; omega
  intro k hk e he
  exact this (b.length - k) k (by omega) e he
end E2
section P
-- bounded arithmetic over a word, with named variables
inductive Tm : Type
  | v (i : ℕ) | c (n : ℕ) | add (a b : Tm) | mul (a b : Tm) | pow (a : Tm)

inductive Fm : Type
  | eq (a b : Tm) | lt (a b : Tm) | bit (a b : Tm) | b0 (a : Tm) | b1 (a : Tm)
  | neg (f : Fm) | and (f g : Fm) | or (f g : Fm) | imp (f g : Fm) | iff (f g : Fm)
  | all (i : ℕ) (t : Tm) (f : Fm) | ex (i : ℕ) (t : Tm) (f : Fm)

def lk (i : ℕ) (ρ : List (ℕ × ℕ)) : ℕ := ρ.foldr (fun p r => if p.1 = i then p.2 else r) 0

def Tm.ev (ρ : List (ℕ × ℕ)) : Tm → ℕ
  | .v i => lk i ρ
  | .c n => n
  | .add a b => a.ev ρ + b.ev ρ
  | .mul a b => a.ev ρ * b.ev ρ
  | .pow a => 2 ^ a.ev ρ

def Fm.ev (b : List Bool) : Fm → List (ℕ × ℕ) → Prop
  | .eq x y, ρ => x.ev ρ = y.ev ρ
  | .lt x y, ρ => x.ev ρ < y.ev ρ
  | .bit x y, ρ => (x.ev ρ).testBit (y.ev ρ) = true
  | .b0 x, ρ => b[x.ev ρ]? = some false
  | .b1 x, ρ => b[x.ev ρ]? = some true
  | .neg f, ρ => ¬ f.ev b ρ
  | .and f g, ρ => f.ev b ρ ∧ g.ev b ρ
  | .or f g, ρ => f.ev b ρ ∨ g.ev b ρ
  | .imp f g, ρ => f.ev b ρ → g.ev b ρ
  | .iff f g, ρ => (f.ev b ρ ↔ g.ev b ρ)
  | .all i t f, ρ => ∀ x < t.ev ρ, f.ev b ((i, x) :: ρ)
  | .ex i t f, ρ => ∃ x < t.ev ρ, f.ev b ((i, x) :: ρ)

lemma pow_pr : Primrec (fun n : ℕ => 2 ^ n) := by
  have : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ r => 2 * r) n) :=
    Primrec.nat_rec₁ 1 ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)
  refine this.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; exact Nat.mul_comm _ _

lemma bit_pr : PrimrecRel (fun a b : ℕ => a.testBit b = true) := by
  have : PrimrecRel (fun a b : ℕ => a / 2 ^ b % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (pow_pr.comp Primrec.snd)) (Primrec.const 2))
      (Primrec.const 1)
  refine this.of_eq fun a b => ?_
  simp [Nat.testBit_eq_decide_div_mod_eq]

lemma lk_pr (i : ℕ) : Primrec (lk i) := by
  unfold lk
  refine Primrec.list_foldr (α := List (ℕ × ℕ)) (β := ℕ × ℕ) (σ := ℕ) (f := fun ρ => ρ)
    (g := fun _ => 0) (h := fun _ x => if x.1.1 = i then x.1.2 else x.2)
    Primrec.id (Primrec.const 0) ?_
  refine Primrec.ite ?_ ?_ ?_
  · exact Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const i)
  · exact Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  · exact Primrec.snd.comp Primrec.snd

lemma tm_pr (t : Tm) : Primrec (fun ρ => t.ev ρ) := by
  induction t with
  | v i => exact lk_pr i
  | c n => exact Primrec.const n
  | add a b h1 h2 => exact Primrec.nat_add.comp h1 h2
  | mul a b h1 h2 => exact Primrec.nat_mul.comp h1 h2
  | pow a h => exact pow_pr.comp h

lemma fm_pr (f : Fm) : PrimrecPred (fun x : List Bool × List (ℕ × ℕ) => f.ev x.1 x.2) := by
  classical
  induction f with
  | eq x y => exact Primrec.eq.comp ((tm_pr x).comp Primrec.snd) ((tm_pr y).comp Primrec.snd)
  | lt x y => exact Primrec.nat_lt.comp ((tm_pr x).comp Primrec.snd) ((tm_pr y).comp Primrec.snd)
  | bit x y => exact bit_pr.comp ((tm_pr x).comp Primrec.snd) ((tm_pr y).comp Primrec.snd)
  | b0 x =>
    exact Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst ((tm_pr x).comp Primrec.snd))
      (Primrec.const (some false))
  | b1 x =>
    exact Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst ((tm_pr x).comp Primrec.snd))
      (Primrec.const (some true))
  | neg f h => exact h.not
  | and f g h1 h2 => exact h1.and h2
  | or f g h1 h2 => exact h1.or h2
  | imp f g h1 h2 => exact (h1.not.or h2).of_eq fun x => by simp only [Fm.ev]; tauto
  | iff f g h1 h2 =>
    exact ((h1.not.or h2).and (h2.not.or h1)).of_eq fun x => by simp only [Fm.ev]; tauto
  | all i t f h =>
    have hR : PrimrecRel (fun (x : ℕ) (y : List Bool × List (ℕ × ℕ)) =>
        f.ev y.1 ((i, x) :: y.2)) :=
      h.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const i) Primrec.fst)
          (Primrec.snd.comp Primrec.snd)))
    exact (hR.forall_mem_list.comp (Primrec.list_range.comp ((tm_pr t).comp Primrec.snd))
      Primrec.id).of_eq fun x => by simp [Fm.ev]
  | ex i t f h =>
    have hR : PrimrecRel (fun (x : ℕ) (y : List Bool × List (ℕ × ℕ)) =>
        f.ev y.1 ((i, x) :: y.2)) :=
      h.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const i) Primrec.fst)
          (Primrec.snd.comp Primrec.snd)))
    exact (hR.exists_mem_list.comp (Primrec.list_range.comp ((tm_pr t).comp Primrec.snd))
      Primrec.id).of_eq fun x => by simp [Fm.ev]

-- the size bound is primitive recursive
lemma rl_pr : Primrec Rl := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) (2^2^1)
      (fun i r => 2^2^(2^(i+1) + (r + (r * r + r * r)))) n) := by
    refine Primrec.nat_rec₁ _ ?_
    have r := (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ))
    have rr := Primrec.nat_mul.comp r r
    exact pow_pr.comp (pow_pr.comp (Primrec.nat_add.comp
      (pow_pr.comp (Primrec.succ.comp Primrec.fst))
      (Primrec.nat_add.comp r (Primrec.nat_add.comp rr rr))))
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [Rl, ← ih]

lemma npow_pr : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have : Primrec₂ (fun a b : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ r => a * r) b) :=
    Primrec.nat_rec (Primrec.const 1)
      ((Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂)
  refine this.of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; exact Nat.mul_comm _ _

lemma bd_pr : Primrec Bd := by
  have q : Primrec qq := Primrec.nat_add.comp (Primrec.nat_mul.comp pow_pr pow_pr)
    (Primrec.nat_mul.comp pow_pr Primrec.id)
  have q2 := pow_pr.comp q
  exact Primrec.nat_mul.comp (pow_pr.comp pow_pr) (npow_pr.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp q2 q2)) q2)

def NN (L d : ℕ) : ℕ :=
  Bd (L + ((2 * Rl d + 1) + ((2 * Rl d + 1) + (2 * Rl d + 1) * (2 * Rl d + 1))))

lemma test_comp (f : Fm) : ∃ test : List Bool × ℕ → Bool, Computable test ∧ ∀ b d,
    test (b, d) = true ↔ ¬ f.ev b [(0, b.length), (1, d), (2, NN b.length d),
      (3, 2^d + 2^b.length)] := by
  classical
  have hL : Primrec (fun x : List Bool × ℕ => x.1.length) := Primrec.list_length.comp Primrec.fst
  have hd : Primrec (fun x : List Bool × ℕ => x.2) := Primrec.snd
  have hR : Primrec (fun x : List Bool × ℕ => 2 * Rl x.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (rl_pr.comp hd))
  have hN : Primrec (fun x : List Bool × ℕ => NN x.1.length x.2) :=
    bd_pr.comp (Primrec.nat_add.comp hL (Primrec.nat_add.comp hR
      (Primrec.nat_add.comp hR (Primrec.nat_mul.comp hR hR))))
  have hA : Primrec (fun x : List Bool × ℕ => 2^x.2 + 2^x.1.length) :=
    Primrec.nat_add.comp (pow_pr.comp hd) (pow_pr.comp hL)
  have pr : ∀ (i : ℕ) {g : List Bool × ℕ → ℕ}, Primrec g → Primrec (fun x => (i, g x)) :=
    fun i g hg => Primrec.pair (Primrec.const i) hg
  have hρ : Primrec (fun x : List Bool × ℕ => [(0, x.1.length), (1, x.2),
      (2, NN x.1.length x.2), (3, 2^x.2 + 2^x.1.length)]) :=
    Primrec.list_cons.comp (pr 0 hL) (Primrec.list_cons.comp (pr 1 hd)
      (Primrec.list_cons.comp (pr 2 hN) (Primrec.list_cons.comp (pr 3 hA) (Primrec.const []))))
  have h := ((fm_pr f).comp (Primrec.pair Primrec.fst hρ)).not
  refine ⟨_, h.decide.to_comp, fun b d => ?_⟩
  simp
end P
section E3
open OMA.S_ltl_in_ctl_decidable

def CohAt (k : ℕ) (wx v v' : ℕ → Prop) : LTL → Prop
  | .tt => v k
  | .atom p => (v k ↔ wx p)
  | .not _ => (v k ↔ ¬ v (k+3))
  | .and a _ => (v k ↔ (v (k+3) ∧ v (k+3+(encLTL a).length)))
  | .next _ => (v k ↔ v' (k+3))
  | .until a _ => (v k ↔ (v (k+3+(encLTL a).length) ∨ (v (k+3) ∧ v' k)))

lemma coh_iff (b : List Bool) (y : ℕ → ℕ → Prop) (hy : Yok b b.length y) (wx v v' : ℕ → Prop) :
    Coh b b.length y wx v v' ↔ ∀ k θ, At b k θ → CohAt k wx v v' θ := by
  have Y := yok_un b y hy
  constructor
  · intro h k θ hθ
    have hl := at_len hθ
    obtain ⟨h1, h2, h3, h4, h5⟩ := h k (by omega)
      ⟨_, by omega, (Y k (by omega) _ (by omega)).2 ⟨θ, hθ, rfl⟩⟩
    cases θ with
    | tt => exact h1 ((at_tt _ _).1 hθ)
    | atom p =>
      have hθ := (at_atom _ _ _).1 hθ
      obtain ⟨a1, a2, -⟩ := num_bd hθ.2
      exact h2 hθ.1 p a1 _ a2 hθ.2
    | not a => exact h3 ((at_not _ _ _).1 hθ).1
    | next a => exact h4 ((at_next _ _ _).1 hθ).1
    | and a c =>
      have hθ := (at_and _ _ _ _).1 hθ
      have l1 := at_len hθ.2.1
      exact (h5 _ (by omega) ((Y _ (by omega) _ (by omega)).2 ⟨a, hθ.2.1, rfl⟩)).1 hθ.1
    | «until» a c =>
      have hθ := (at_until _ _ _ _).1 hθ
      have l1 := at_len hθ.2.1
      exact (h5 _ (by omega) ((Y _ (by omega) _ (by omega)).2 ⟨a, hθ.2.1, rfl⟩)).2 hθ.1
  · rintro h k hk ⟨e, he, hke⟩
    obtain ⟨θ, hθ, -⟩ := (Y k hk e he).1 hke
    have H := h k θ hθ
    have no : ∀ {x y z x' y' z' : Bool} {P : Prop}, Tk b k x y z → ¬ (x = x' ∧ y = y' ∧ z = z') →
        Tk b k x' y' z' → P := fun h1 h2 h3 => absurd (tk_inj h1 h3) h2
    cases θ with
    | tt =>
      have ht := (at_tt _ _).1 hθ
      exact ⟨fun _ => H, no ht (by simp), no ht (by simp), no ht (by simp),
        fun m _ _ => ⟨no ht (by simp), no ht (by simp)⟩⟩
    | atom p =>
      obtain ⟨ht, hn⟩ := (at_atom _ _ _).1 hθ
      refine ⟨no ht (by simp), fun _ p' _ m _ hp' => ?_, no ht (by simp), no ht (by simp),
        fun m _ _ => ⟨no ht (by simp), no ht (by simp)⟩⟩
      rw [← (num_inj hn hp').1]; exact H
    | not a =>
      have ht := ((at_not _ _ _).1 hθ).1
      exact ⟨no ht (by simp), no ht (by simp), fun _ => H, no ht (by simp),
        fun m _ _ => ⟨no ht (by simp), no ht (by simp)⟩⟩
    | next a =>
      have ht := ((at_next _ _ _).1 hθ).1
      exact ⟨no ht (by simp), no ht (by simp), no ht (by simp), fun _ => H,
        fun m _ _ => ⟨no ht (by simp), no ht (by simp)⟩⟩
    | and a c =>
      obtain ⟨ht, h1, h2⟩ := (at_and _ _ _ _).1 hθ
      have l1 := at_len h1
      refine ⟨no ht (by simp), no ht (by simp), no ht (by simp), no ht (by simp),
        fun m hm hm' => ⟨fun _ => ?_, no ht (by simp)⟩⟩
      obtain ⟨a', h3, rfl⟩ := (Y _ (by omega) _ hm).1 hm'
      rw [← at_inj a h1 h3]; exact H
    | «until» a c =>
      obtain ⟨ht, h1, h2⟩ := (at_until _ _ _ _).1 hθ
      have l1 := at_len h1
      refine ⟨no ht (by simp), no ht (by simp), no ht (by simp), no ht (by simp),
        fun m hm hm' => ⟨no ht (by simp), fun _ => ?_⟩⟩
      obtain ⟨a', h3, rfl⟩ := (Y _ (by omega) _ hm).1 hm'
      rw [← at_inj a h1 h3]; exact H

lemma ful_iff (b : List Bool) (y : ℕ → ℕ → Prop) (hy : Yok b b.length y) (v : ℕ → Prop)
    (k : ℕ) (θ : LTL) (hθ : At b k θ) : Ful b b.length y v k ↔
      ∀ a c, θ = .until a c → v k → v (k+3+(encLTL a).length) := by
  have Y := yok_un b y hy
  constructor
  · rintro h a c rfl hv
    obtain ⟨ht, h1, h2⟩ := (at_until _ _ _ _).1 hθ
    have l1 := at_len h1
    exact h _ (by omega) ht ((Y _ (by omega) _ (by omega)).2 ⟨a, h1, rfl⟩) hv
  · intro h m hm ht hm' hv
    have hk3 : k + 3 < b.length + 1 := by
      obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 ht.2.2
      omega
    obtain ⟨a, h1, rfl⟩ := (Y _ hk3 _ hm).1 hm'
    cases θ with
    | tt => have := tk_inj ht ((at_tt _ _).1 hθ); simp at this
    | atom p => have := tk_inj ht ((at_atom _ _ _).1 hθ).1; simp at this
    | not a => have := tk_inj ht ((at_not _ _ _).1 hθ).1; simp at this
    | next a => have := tk_inj ht ((at_next _ _ _).1 hθ).1; simp at this
    | and a c => have := tk_inj ht ((at_and _ _ _ _).1 hθ).1; simp at this
    | «until» a' c =>
      rw [at_inj a h1 ((at_until _ _ _ _).1 hθ).2.1]
      exact h a' c rfl hv

lemma eval_ful (θ : LTL) (tr : ℕ → ℕ → Prop) (T : ℕ) : ∃ t ≥ T, ∀ a c, θ = .until a c →
    evalLTL θ (fun i => tr (t+i)) → evalLTL c (fun i => tr (t+i)) := by
  by_cases h : ∃ a c, θ = .until a c ∧ evalLTL θ (fun i => tr (T+i))
  · obtain ⟨a, c, rfl, k, h1, h2⟩ := h
    refine ⟨T+k, by omega, ?_⟩
    rintro a' c' e -
    cases e
    simpa [Nat.add_assoc, Nat.add_comm k] using h1
  · exact ⟨T, le_rfl, fun a c e h' => absurd ⟨a, c, e, h'⟩ h⟩

lemma unt (a c : LTL) (tr : ℕ → ℕ → Prop) :
    evalLTL (.until a c) tr ↔ evalLTL c tr ∨
      (evalLTL a tr ∧ evalLTL (.until a c) (fun i => tr (i+1))) := by
  constructor
  · rintro ⟨k, h1, h2⟩
    cases k with
    | zero => left; simpa using h1
    | succ k =>
      right
      refine ⟨by simpa using h2 0 (by omega), k, ?_, fun j hj => ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1] using h1
      · simpa [Nat.add_assoc, Nat.add_comm 1] using h2 (j+1) (by omega)
  · rintro (h | ⟨h, k, h1, h2⟩)
    · exact ⟨0, by simpa using h, fun j hj => absurd hj (by omega)⟩
    · refine ⟨k+1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h1, fun j hj => ?_⟩
      cases j with
      | zero => simpa using h
      | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using h2 j (by omega)

lemma esat_iff (b : List Bool) (φ : LTL) (hb : b = encLTL φ) (n : ℕ) (E wr : ℕ → ℕ → Prop)
    (tot : ∀ a < n, ∃ c < n, E a c) (y : ℕ → ℕ → Prop) (hy : Yok b b.length y) (s : Fin n) :
    Esat b b.length n (2^(b.length+1)) y E wr s.1 ↔
      ∃ π : ℕ → Fin n, Pth (fun a c : Fin n => E a.1 c.1) s π ∧
        ¬ evalLTL φ (fun i => wr (π i).1) := by
  have Y := yok_un b y hy
  have h0 : At b 0 φ := ⟨[], by simp [hb]⟩
  set W := 2^(b.length+1) with hW
  constructor
  · rintro ⟨v, hv, hv0, H, hH, hs, hR⟩
    let K := {k : ℕ // k < b.length+1 ∧ ∃ e < b.length+1, y k e}
    have hK : ∀ k θ, At b k θ → k < b.length+1 ∧ ∃ e < b.length+1, y k e := by
      intro k θ h
      have := at_len h
      exact ⟨by omega, _, by omega, (Y k (by omega) _ (by omega)).2 ⟨θ, h, rfl⟩⟩
    have : Nonempty K := ⟨⟨0, hK 0 φ h0⟩⟩
    let HH : ℕ × ℕ → Prop := fun z => z.1 < n ∧ z.2 < W ∧ H.testBit (z.1*W+z.2) = true
    let EE : ℕ × ℕ → ℕ × ℕ → Prop := fun z z' => E z.1 z'.1 ∧
      Coh b b.length y (wr z.1) (fun k => z.2.testBit k = true) (fun k => z'.2.testBit k = true)
    let FF : ℕ × ℕ → K → Prop := fun z k => Ful b b.length y (fun k => z.2.testBit k = true) k.1
    let D : ℕ → K → ℕ × ℕ → Prop := fun m k => Nat.rec (fun z => ∃ z', HH z' ∧ EE z z' ∧ FF z' k)
      (fun _ P z => ∃ z', HH z' ∧ EE z z' ∧ (FF z' k ∨ P z')) m
    obtain ⟨ζ, z0, z1, z2, z3⟩ := fair EE FF HH D (fun k z h => h) (fun m k z h => h) (by
      rintro ⟨x, u⟩ ⟨hx, hu, hxu⟩ k
      obtain ⟨C, hC, eC⟩ := code2 n W (fun x u => ∃ m, D m k (x, u))
      refine (eC x hx u hu).1 (hR x hx u hu hxu k.1 k.2.1 k.2.2 C hC ?_)
      rintro x1 hx1 u1 hu1 h1 ⟨x2, hx2, u2, hu2, h2, h3, h4, h5⟩
      rw [eC x1 hx1 u1 hu1]
      rcases h5 with h5 | h5
      · exact ⟨0, (x2, u2), ⟨hx2, hu2, h2⟩, ⟨h3, h4⟩, h5⟩
      · obtain ⟨m, hm⟩ := (eC x2 hx2 u2 hu2).1 h5
        exact ⟨m+1, (x2, u2), ⟨hx2, hu2, h2⟩, ⟨h3, h4⟩, Or.inr hm⟩) (s.1, v) ⟨s.2, hv, hs⟩
    refine ⟨fun i => ⟨(ζ i).1, (z1 i).1⟩, ⟨Fin.ext (by simp [z0]), fun i => (z2 i).1⟩, ?_⟩
    have C : ∀ i k θ, At b k θ → CohAt k (wr (ζ i).1) (fun k => (ζ i).2.testBit k = true)
        (fun k => (ζ (i+1)).2.testBit k = true) θ := fun i => (coh_iff b y hy _ _ _).1 (z2 i).2
    have key : ∀ θ k, At b k θ → ∀ i, ((ζ i).2.testBit k = true ↔
        evalLTL θ (fun j => wr (ζ (i+j)).1)) := by
      intro θ
      induction θ with
      | tt => intro k h i; exact iff_of_true (C i k _ h) trivial
      | atom p => intro k h i; exact C i k _ h
      | not a ih =>
        intro k h i
        exact (C i k _ h).trans (not_congr (ih _ ((at_not _ _ _).1 h).2 i))
      | and a c h1 h2 =>
        intro k h i
        have h' := (at_and _ _ _ _).1 h
        exact (C i k _ h).trans (and_congr (h1 _ h'.2.1 i) (h2 _ h'.2.2 i))
      | next a ih =>
        intro k h i
        refine (C i k _ h).trans ((ih _ ((at_next _ _ _).1 h).2 (i+1)).trans ?_)
        simp [evalLTL, Nat.add_assoc, Nat.add_comm 1]
      | «until» a c h1 h2 =>
        intro k h i
        have h' := (at_until _ _ _ _).1 h
        have U : ∀ i, ((ζ i).2.testBit k = true ↔ evalLTL c (fun j => wr (ζ (i+j)).1) ∨
            (evalLTL a (fun j => wr (ζ (i+j)).1) ∧ (ζ (i+1)).2.testBit k = true)) := fun i =>
          (C i k _ h).trans (or_congr (h2 _ h'.2.2 i) (and_congr (h1 _ h'.2.1 i) Iff.rfl))
        have U' : ∀ i, evalLTL (.until a c) (fun j => wr (ζ (i+j)).1) ↔
            evalLTL c (fun j => wr (ζ (i+j)).1) ∨ (evalLTL a (fun j => wr (ζ (i+j)).1) ∧
              evalLTL (.until a c) (fun j => wr (ζ (i+1+j)).1)) := by
          intro i; rw [unt]; simp [Nat.add_assoc, Nat.add_comm 1]
        constructor
        · intro hv
          obtain ⟨t, ht, hf0⟩ := z3 ⟨k, hK k _ h⟩ i
          have hf := (ful_iff b y hy _ k _ h).1 hf0 a c rfl
          clear hf0
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
          clear ht
          induction j generalizing i with
          | zero =>
            rw [U']; left
            exact (h2 _ h'.2.2 i).1 (hf hv)
          | succ j ih =>
            rw [U']
            rcases (U i).1 hv with h3 | ⟨h3, h4⟩
            · exact Or.inl h3
            · exact Or.inr ⟨h3, ih (i+1) h4 (by rwa [show i+1+j = i+(j+1) by omega])⟩
        · rintro ⟨j, h3, h4⟩
          induction j generalizing i with
          | zero => rw [U]; left; simpa using h3
          | succ j ih =>
            rw [U]; right
            refine ⟨by simpa using h4 0 (by omega), ih (i+1) ?_ fun j' hj => ?_⟩
            · simpa [Nat.add_assoc, Nat.add_comm 1] using h3
            · simpa [Nat.add_assoc, Nat.add_comm 1] using h4 (j'+1) (by omega)
    have := key φ 0 h0 0
    rw [z0] at this
    simp only [Nat.zero_add] at this
    exact fun h => hv0 (this.2 h)
  · rintro ⟨π, hπ, hn⟩
    have hcd : ∀ ρ : ℕ → Fin n, ∃ u < W, ∀ k < b.length+1, (u.testBit k = true ↔
        ∃ θ, At b k θ ∧ evalLTL θ (fun i => wr (ρ i).1)) := fun ρ => code1 _ _
    choose cd cd1 cd2 using hcd
    have cd3 : ∀ ρ k θ, At b k θ → ((cd ρ).testBit k = true ↔ evalLTL θ (fun i => wr (ρ i).1)) := by
      intro ρ k θ h
      have hl := at_len h
      rw [cd2 ρ k (by omega)]
      exact ⟨fun ⟨θ', h1, h2⟩ => by rwa [at_inj θ h h1], fun h2 => ⟨θ, h, h2⟩⟩
    have ccoh : ∀ ρ : ℕ → Fin n, Coh b b.length y (wr (ρ 0).1) (fun k => (cd ρ).testBit k = true)
        (fun k => (cd (fun i => ρ (i+1))).testBit k = true) := by
      intro ρ
      rw [coh_iff b y hy]
      intro k θ h
      have e := cd3 ρ k θ h
      cases θ with
      | tt => exact e.2 trivial
      | atom p => exact e
      | not a => exact e.trans (not_congr (cd3 ρ _ a ((at_not _ _ _).1 h).2).symm)
      | next a => exact e.trans (cd3 (fun i => ρ (i+1)) _ a ((at_next _ _ _).1 h).2).symm
      | and a c =>
        have h' := (at_and _ _ _ _).1 h
        exact e.trans (and_congr (cd3 ρ _ a h'.2.1).symm (cd3 ρ _ c h'.2.2).symm)
      | «until» a c =>
        have h' := (at_until _ _ _ _).1 h
        refine e.trans ((unt _ _ _).trans (or_congr (cd3 ρ _ c h'.2.2).symm
          (and_congr (cd3 ρ _ a h'.2.1).symm (cd3 (fun i => ρ (i+1)) _ _ h).symm)))
    obtain ⟨H, hH, eH⟩ := code2 n W (fun x u => ∃ ρ : ℕ → Fin n,
      (∀ i, E (ρ i).1 (ρ (i+1)).1) ∧ (ρ 0).1 = x ∧ u = cd ρ)
    refine ⟨cd π, cd1 π, fun h => hn ((cd3 π 0 φ h0).1 h), H, hH,
      (eH _ s.2 _ (cd1 π)).2 ⟨π, hπ.2, by rw [hπ.1], rfl⟩, ?_⟩
    rintro x hx u hu hxu k hk ⟨e, he, hke⟩ C hC hcl
    obtain ⟨ρ, h1, rfl, rfl⟩ := (eH x hx u hu).1 hxu
    obtain ⟨θ, hθ, -⟩ := (Y k hk e he).1 hke
    obtain ⟨t, ht, hf⟩ := eval_ful θ (fun i => wr (ρ i).1) 1
    have inH : ∀ j, H.testBit ((ρ j).1 * W + cd (fun i => ρ (j+i))) = true := fun j =>
      (eH _ (ρ j).2 _ (cd1 _)).2 ⟨fun i => ρ (j+i), fun i => h1 (j+i), rfl, rfl⟩
    have stp : ∀ j, (Ful b b.length y (fun k => (cd (fun i => ρ (j+1+i))).testBit k = true) k ∨
        C.testBit ((ρ (j+1)).1 * W + cd (fun i => ρ (j+1+i))) = true) →
        C.testBit ((ρ j).1 * W + cd (fun i => ρ (j+i))) = true := by
      intro j h
      refine hcl _ (ρ j).2 _ (cd1 _) (inH j) ⟨_, (ρ (j+1)).2, _, cd1 _, inH (j+1), h1 j, ?_, h⟩
      have := ccoh (fun i => ρ (j+i))
      have e : (fun i => ρ (j+(i+1))) = fun i => ρ (j+1+i) := by
        funext i; congr 1; omega
      simp only [e] at this
      exact this
    have hF : Ful b b.length y (fun k => (cd (fun i => ρ (t+i))).testBit k = true) k := by
      rw [ful_iff b y hy _ k θ hθ]
      rintro a c rfl hv
      have h' := (at_until _ _ _ _).1 hθ
      exact (cd3 _ _ c h'.2.2).2 (hf a c rfl ((cd3 _ _ _ hθ).1 hv))
    have all : ∀ i < t, C.testBit ((ρ (t-1-i)).1 * W + cd (fun j => ρ (t-1-i+j))) = true := by
      intro i
      induction i with
      | zero =>
        intro _
        apply stp; left
        have e : t - 1 - 0 + 1 = t := by omega
        rw [e]; exact hF
      | succ i ih =>
        intro hi
        apply stp; right
        have e : t - 1 - (i+1) + 1 = t - 1 - i := by omega
        rw [e]; exact ih (by omega)
    have := all (t-1) (by omega)
    rw [show t - 1 - (t-1) = 0 by omega] at this
    simpa using this
end E3

section M
open OMA.S_ltl_in_ctl_decidable

lemma ok_len (φ : LTL) : ∀ A, 2^(encLTL φ).length ≤ A → okA A φ := by
  induction φ with
  | tt => intro A _; trivial
  | atom p =>
    intro A h
    have h1 : p < 2^Nat.size p := Nat.lt_size_self p
    refine (h1.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)).trans_le h
    simp [encLTL, encNat_len]; omega
  | not a ih =>
    intro A h
    exact ih A ((Nat.pow_le_pow_right (by norm_num) (by simp [encLTL]; omega)).trans h)
  | next a ih =>
    intro A h
    exact ih A ((Nat.pow_le_pow_right (by norm_num) (by simp [encLTL]; omega)).trans h)
  | and a c h1 h2 =>
    intro A h
    exact ⟨h1 A ((Nat.pow_le_pow_right (by norm_num) (by simp [encLTL]; omega)).trans h),
      h2 A ((Nat.pow_le_pow_right (by norm_num) (by simp [encLTL]; omega)).trans h)⟩
  | «until» a c h1 h2 =>
    intro A h
    exact ⟨h1 A ((Nat.pow_le_pow_right (by norm_num) (by simp [encLTL]; omega)).trans h),
      h2 A ((Nat.pow_le_pow_right (by norm_num) (by simp [encLTL]; omega)).trans h)⟩

def sumK (K L : Kripke) : Kripke where
  S := K.S ⊕ L.S
  rel a c := match a, c with
    | .inl a, .inl c => K.rel a c
    | .inr a, .inr c => L.rel a c
    | _, _ => False
  total a := by
    cases a with
    | inl a => obtain ⟨c, h⟩ := K.total a; exact ⟨.inl c, h⟩
    | inr a => obtain ⟨c, h⟩ := L.total a; exact ⟨.inr c, h⟩
  val a p := match a with
    | .inl a => K.val a p
    | .inr a => L.val a p

lemma fail_of (φ : LTL) (d : ℕ) (K L : Kripke) (hK : Finite K.S) (hL : Finite L.S) (s : K.S)
    (t : L.S) (h : ∀ ψ, rk ψ ≤ d → (evalCTL K ψ s ↔ evalCTL L ψ t)) (hs : satA K s φ)
    (ht : ¬ satA L t φ) : FailP (encLTL φ) (encLTL φ).length d (NN (encLTL φ).length d)
      (2^d + 2^(encLTL φ).length) := by
  classical
  set A := 2^d + 2^(encLTL φ).length with hA
  have okφ : okA A φ := ok_len φ A (Nat.le_add_left _ _)
  have hdA : 2^d ≤ A := Nat.le_add_right _ _
  -- one common system
  let G := sumK K L
  have : Finite G.S := inferInstanceAs (Finite (K.S ⊕ L.S))
  have il := fun ψ hψ => pmor_ctl K G Sum.inl Sum.inl_injective A (fun _ _ _ => Iff.rfl)
    (fun _ _ h => h) (fun s t' h => by
      cases t' with
      | inl t => exact ⟨t, rfl, h⟩
      | inr t => exact h.elim) d hdA ψ hψ s
  have ir := fun ψ hψ => pmor_ctl L G Sum.inr Sum.inr_injective A (fun _ _ _ => Iff.rfl)
    (fun _ _ h => h) (fun s t' h => by
      cases t' with
      | inr t => exact ⟨t, rfl, h⟩
      | inl t => exact h.elim) d hdA ψ hψ t
  have sl := pmor_ltl K G Sum.inl Sum.inl_injective A (fun _ _ _ => Iff.rfl)
    (fun _ _ h => h) (fun s t' h => by
      cases t' with
      | inl t => exact ⟨t, rfl, h⟩
      | inr t => exact h.elim) φ okφ s
  have sr := pmor_ltl L G Sum.inr Sum.inr_injective A (fun _ _ _ => Iff.rfl)
    (fun _ _ h => h) (fun s t' h => by
      cases t' with
      | inr t => exact ⟨t, rfl, h⟩
      | inl t => exact h.elim) φ okφ t
  -- a small system
  obtain ⟨G1, hS, hG1⟩ := thmC φ d G inferInstance
  have hcard : Finite G1.S ∧ Nat.card G1.S ≤ NN (encLTL φ).length d := by
    rw [hS]; exact nod_card φ d G
  have := hcard.1
  obtain ⟨s1, s2, s3⟩ := hG1 (Sum.inl s)
  obtain ⟨t1, t2, t3⟩ := hG1 (Sum.inr t)
  obtain ⟨n, hn, ⟨f⟩⟩ : ∃ n, n ≤ NN (encLTL φ).length d ∧ Nonempty (G1.S ≃ Fin n) :=
    ⟨_, hcard.2, ⟨Finite.equivFin G1.S⟩⟩
  obtain ⟨e, he, ee⟩ := code2 n n (fun a c => ∃ (ha : a < n) (hc : c < n),
    G1.rel (f.symm ⟨a, ha⟩) (f.symm ⟨c, hc⟩))
  obtain ⟨w, hw, ew⟩ := code2 n A (fun a p => ∃ (ha : a < n), G1.val (f.symm ⟨a, ha⟩) p)
  have ee' : ∀ a c : Fin n, (e.testBit (a.1*n+c.1) = true ↔ G1.rel (f.symm a) (f.symm c)) :=
    fun a c => (ee _ a.2 _ c.2).trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨a.2, c.2, h⟩⟩
  have tot : ∀ a < n, ∃ c < n, e.testBit (a*n+c) = true := by
    intro a ha
    obtain ⟨u, hu⟩ := G1.total (f.symm ⟨a, ha⟩)
    exact ⟨(f u).1, (f u).2, (ee' ⟨a, ha⟩ (f u)).2 (by simpa using hu)⟩
  let G2 := mkG n (fun a c => e.testBit (a*n+c) = true)
    (fun a p => p < A ∧ w.testBit (a*A+p) = true) tot
  have q1 : ∀ (x : G1.S), ∀ p < A, (G2.val (f x) p ↔ G1.val x p) := by
    intro x p hp
    change (p < A ∧ w.testBit ((f x).1*A+p) = true) ↔ _
    rw [ew _ (f x).2 _ hp]
    constructor
    · rintro ⟨-, _, h⟩; simpa using h
    · intro h; exact ⟨hp, (f x).2, by simpa using h⟩
  have q2 : ∀ x z : G1.S, G1.rel x z → G2.rel (f x) (f z) :=
    fun x z h => (ee' (f x) (f z)).2 (by simpa using h)
  have q3 : ∀ (x : G1.S) (z' : G2.S), G2.rel (f x) z' → ∃ z, z' = f z ∧ G1.rel x z := by
    intro x z' h
    have h := (ee' (f x) z').1 h
    rw [Equiv.symm_apply_apply] at h
    exact ⟨f.symm z', (f.apply_symm_apply z').symm, h⟩
  have c2 := fun ψ hψ => pmor_ctl G1 G2 f f.injective A q1 q2 q3 d hdA ψ hψ
  have l2 := pmor_ltl G1 G2 f f.injective A q1 q2 q3 φ okφ
  have hT : Teq G2 d (f s1) (f t1) := by
    intro ψ hψ
    rw [c2 ψ hψ, c2 ψ hψ, ← s2 ψ hψ, ← t2 ψ hψ, il ψ hψ, ir ψ hψ]
    exact h ψ hψ
  obtain ⟨Z, hZ, eZ⟩ := code3 (d+1) n (fun i a c => ∃ (ha : a < n) (hc : c < n),
    Teq G2 i (⟨a, ha⟩ : Fin n) (⟨c, hc⟩ : Fin n))
  have eZ' : ∀ i < d+1, ∀ a c : Fin n, (Z.testBit ((i*n+a.1)*n+c.1) = true ↔ Teq G2 i a c) :=
    fun i hi a c => (eZ i hi _ a.2 _ c.2).trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨a.2, c.2, h⟩⟩
  obtain ⟨Y, hY, eY⟩ := code2 ((encLTL φ).length+1) ((encLTL φ).length+1)
    (fun k e => ∃ θ, At (encLTL φ) k θ ∧ e = k + (encLTL θ).length)
  have yk := yok_ex (encLTL φ) (fun k e => Y.testBit (k*((encLTL φ).length+1)+e) = true) eY
  have es := fun x : Fin n => esat_iff (encLTL φ) φ rfl n (fun a c => e.testBit (a*n+c) = true)
    (fun a p => p < A ∧ w.testBit (a*A+p) = true) tot _ yk x
  have es' : ∀ x : Fin n, (∃ π : ℕ → Fin n, Pth (fun a c : Fin n => e.testBit (a.1*n+c.1) = true) x π ∧
      ¬ evalLTL φ (fun i => fun p => p < A ∧ w.testBit ((π i).1*A+p) = true)) ↔ ¬ satA G2 x φ := by
    intro x
    unfold satA
    push Not
    exact Iff.rfl
  refine ⟨n, Nat.lt_succ_of_le hn, e, he, w, hw, Z, hZ, Y, hY, tot, ?_, yk,
    (f s1).1, (f s1).2, (f t1).1, (f t1).2, (eZ' d (by omega) _ _).2 hT, ?_, ?_⟩
  · intro i hi a ha c hc
    rw [eZ' i hi ⟨a, ha⟩ ⟨c, hc⟩]
    exact (crhs_eq n _ _ tot _ i (fun i' hi' => eZ' i' (by omega)) ⟨a, ha⟩ ⟨c, hc⟩).symm
  · rw [es, es']
    exact not_not.2 ((l2 s1).2 (s3.1 (sl.2 hs)))
  · rw [es, es']
    exact fun h => ht (sr.1 (t3.2 ((l2 t1).1 h)))

lemma of_fail (φ : LTL) (d N A : ℕ) (hf : FailP (encLTL φ) (encLTL φ).length d N A) :
    ∃ (G : Kripke), Finite G.S ∧ ∃ s t : G.S, (∀ ψ, rk ψ ≤ d → (evalCTL G ψ s ↔ evalCTL G ψ t)) ∧
      satA G s φ ∧ ¬ satA G t φ := by
  obtain ⟨n, _, e, _, w, _, Z, _, Y, _, tot, hc, yk, s, hs, t, ht, hst, h1, h2⟩ := hf
  let G2 := mkG n (fun a c => e.testBit (a*n+c) = true)
    (fun a p => p < A ∧ w.testBit (a*A+p) = true) tot
  have eZ' : ∀ i < d+1, ∀ a c : Fin n, (Z.testBit ((i*n+a.1)*n+c.1) = true ↔ Teq G2 i a c) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi a c
      rw [hc i hi a.1 a.2 c.1 c.2]
      exact crhs_eq n _ _ tot _ i (fun i' hi' => ih i' hi' (by omega)) a c
  have es := fun x : Fin n => esat_iff (encLTL φ) φ rfl n (fun a c => e.testBit (a*n+c) = true)
    (fun a p => p < A ∧ w.testBit (a*A+p) = true) tot _ yk x
  have es' : ∀ x : Fin n, (∃ π : ℕ → Fin n, Pth (fun a c : Fin n => e.testBit (a.1*n+c.1) = true) x π ∧
      ¬ evalLTL φ (fun i => fun p => p < A ∧ w.testBit ((π i).1*A+p) = true)) ↔ ¬ satA G2 x φ := by
    intro x
    unfold satA
    push Not
    exact Iff.rfl
  refine ⟨G2, inferInstanceAs (Finite (Fin n)), (⟨s, hs⟩ : Fin n), (⟨t, ht⟩ : Fin n),
    (eZ' d (by omega) ⟨s, hs⟩ ⟨t, ht⟩).1 hst, ?_, ?_⟩
  · have := (es ⟨s, hs⟩).trans (es' ⟨s, hs⟩)
    exact not_not.1 fun h => h1 (this.2 h)
  · exact ((es ⟨t, ht⟩).trans (es' ⟨t, ht⟩)).1 h2
end M

section F
open Tm Fm
-- variables: 0 L, 1 d, 2 N, 3 A, 4 n, 5 e, 6 w, 7 Z, 8 Y
def fL1 : Tm := .add (.v 0) (.c 1)
def fW : Tm := .pow fL1
def fY (k e : Tm) : Fm := .bit (.v 8) (.add (.mul k fL1) e)
def fE (a c : Tm) : Fm := .bit (.v 5) (.add (.mul a (.v 4)) c)
def fw (a p : Tm) : Fm := .and (.lt p (.v 3)) (.bit (.v 6) (.add (.mul a (.v 3)) p))
def fZ (i a c : Tm) : Fm := .bit (.v 7) (.add (.mul (.add (.mul i (.v 4)) a) (.v 4)) c)
def fB (k : Tm) (x : Bool) : Fm := match x with
  | true => .b1 k
  | false => .b0 k
def fT (k : Tm) (x y z : Bool) : Fm :=
  .and (fB k x) (.and (fB (.add k (.c 1)) y) (fB (.add k (.c 2)) z))
-- inner variable 40
def fPn (k p m : Tm) : Fm :=
  .and (.lt p (.pow m)) (.and
    (.all 40 m (.imp (.eq m (.add (.v 40) (.c 1))) (.bit p (.v 40)))) (.and
    (.all 40 m (.and (.b1 (.add k (.mul (.c 2) (.v 40)))) (.and
      (.imp (.bit p (.v 40)) (.b1 (.add (.add k (.mul (.c 2) (.v 40))) (.c 1))))
      (.imp (.neg (.bit p (.v 40))) (.b0 (.add (.add k (.mul (.c 2) (.v 40))) (.c 1))))))) (.and
    (.b0 (.add k (.mul (.c 2) m))) (.b0 (.add (.add k (.mul (.c 2) m)) (.c 1))))))
-- inner variables 41 42
def k3 (k : Tm) : Tm := .add k (.c 3)
def fPr (k e : Tm) : Fm :=
  .or (.and (fT k false false false) (.eq e (k3 k)))
  (.or (.and (fT k false false true) (.ex 41 fW (.ex 42 fL1 (.and (fPn (k3 k) (.v 41) (.v 42))
    (.eq e (.add (.add (k3 k) (.mul (.c 2) (.v 42))) (.c 2)))))))
  (.or (.and (.or (fT k false true false) (fT k true false false)) (fY (k3 k) e))
    (.and (.or (fT k false true true) (fT k true false true))
      (.ex 42 fL1 (.and (fY (k3 k) (.v 42)) (fY (.v 42) e))))))
def fYok : Fm := .all 43 fL1 (.all 44 fL1 (.iff (fY (.v 43) (.v 44)) (fPr (.v 43) (.v 44))))
-- inner variables 45 46 41 42; states x, vectors u u'
def fCoh (x u u' : Tm) : Fm := .all 45 fL1 (.imp (.ex 46 fL1 (fY (.v 45) (.v 46)))
  (.and (.imp (fT (.v 45) false false false) (.bit u (.v 45)))
  (.and (.imp (fT (.v 45) false false true) (.all 41 fW (.all 42 fL1
    (.imp (fPn (k3 (.v 45)) (.v 41) (.v 42)) (.iff (.bit u (.v 45)) (fw x (.v 41)))))))
  (.and (.imp (fT (.v 45) false true false) (.iff (.bit u (.v 45)) (.neg (.bit u (k3 (.v 45))))))
  (.and (.imp (fT (.v 45) true false false) (.iff (.bit u (.v 45)) (.bit u' (k3 (.v 45)))))
  (.all 42 fL1 (.imp (fY (k3 (.v 45)) (.v 42)) (.and
    (.imp (fT (.v 45) false true true) (.iff (.bit u (.v 45))
      (.and (.bit u (k3 (.v 45))) (.bit u (.v 42)))))
    (.imp (fT (.v 45) true false true) (.iff (.bit u (.v 45))
      (.or (.bit u (.v 42)) (.and (.bit u (k3 (.v 45))) (.bit u' (.v 45))))))))))))))
def fFul (u k : Tm) : Fm := .all 42 fL1 (.imp (fT k true false true) (.imp (fY (k3 k) (.v 42))
  (.imp (.bit u k) (.bit u (.v 42)))))
def fP2 (z x u : Tm) : Fm := .bit z (.add (.mul x fW) u)
-- inner variables 50..54
def fRch (H x u k : Tm) : Fm := .all 50 (.pow (.mul (.v 4) fW)) (.imp
  (.all 51 (.v 4) (.all 52 fW (.imp (fP2 H (.v 51) (.v 52)) (.imp
    (.ex 53 (.v 4) (.ex 54 fW (.and (fP2 H (.v 53) (.v 54)) (.and (fE (.v 51) (.v 53))
      (.and (fCoh (.v 51) (.v 52) (.v 54)) (.or (fFul (.v 54) k) (fP2 (.v 50) (.v 53) (.v 54))))))))
    (fP2 (.v 50) (.v 51) (.v 52))))))
  (fP2 (.v 50) x u))
-- inner variables 60..65
def fEs (s : Tm) : Fm := .ex 60 fW (.and (.neg (.bit (.v 60) (.c 0)))
  (.ex 61 (.pow (.mul (.v 4) fW)) (.and (fP2 (.v 61) s (.v 60))
    (.all 62 (.v 4) (.all 63 fW (.imp (fP2 (.v 61) (.v 62) (.v 63)) (.all 64 fL1
      (.imp (.ex 65 fL1 (fY (.v 64) (.v 65))) (fRch (.v 61) (.v 62) (.v 63) (.v 64))))))))))
-- rank types: inner variables 70..79
def fDs (i U : Tm) : Fm := .all 70 (.v 4) (.all 71 (.v 4) (.imp (fZ i (.v 70) (.v 71))
  (.iff (.bit U (.v 70)) (.bit U (.v 71)))))
def fDU (U V a : Tm) : Fm := .all 72 (.pow (.v 4)) (.imp (.all 73 (.v 4) (.imp
  (.or (.bit V (.v 73)) (.and (.bit U (.v 73)) (.ex 74 (.v 4) (.and (fE (.v 73) (.v 74))
    (.bit (.v 72) (.v 74)))))) (.bit (.v 72) (.v 73)))) (.bit (.v 72) a))
def fDA (U V a : Tm) : Fm := .all 72 (.pow (.v 4)) (.imp (.all 73 (.v 4) (.imp
  (.or (.bit V (.v 73)) (.and (.bit U (.v 73)) (.all 74 (.v 4) (.imp (fE (.v 73) (.v 74))
    (.bit (.v 72) (.v 74)))))) (.bit (.v 72) (.v 73)))) (.bit (.v 72) a))
def fDX (U a : Tm) : Fm := .ex 74 (.v 4) (.and (fE a (.v 74)) (.bit U (.v 74)))
def fLoc (i a c : Tm) : Fm := .all 75 (.pow (.v 4)) (.imp (fDs i (.v 75)) (.all 76 (.pow (.v 4))
  (.imp (fDs i (.v 76)) (.and (.iff (fDX (.v 75) a) (fDX (.v 75) c)) (.and
    (.iff (fDU (.v 75) (.v 76) a) (fDU (.v 75) (.v 76) c))
    (.iff (fDA (.v 75) (.v 76) a) (fDA (.v 75) (.v 76) c)))))))
def fCr (i a c : Tm) : Fm := .and (.all 77 (.pow i) (.iff (fw a (.v 77)) (fw c (.v 77))))
  (.all 78 i (.imp (.eq i (.add (.v 78) (.c 1))) (fLoc (.v 78) a c)))
def fFail : Fm :=
  .ex 4 (.add (.v 2) (.c 1)) (.ex 5 (.pow (.mul (.v 4) (.v 4))) (.ex 6 (.pow (.mul (.v 4) (.v 3)))
  (.ex 7 (.pow (.mul (.mul (.add (.v 1) (.c 1)) (.v 4)) (.v 4))) (.ex 8 (.pow (.mul fL1 fL1))
  (.and (.all 80 (.v 4) (.ex 81 (.v 4) (fE (.v 80) (.v 81))))
  (.and (.all 80 (.add (.v 1) (.c 1)) (.all 81 (.v 4) (.all 82 (.v 4)
    (.iff (fZ (.v 80) (.v 81) (.v 82)) (fCr (.v 80) (.v 81) (.v 82))))))
  (.and fYok
  (.ex 83 (.v 4) (.ex 84 (.v 4) (.and (fZ (.v 1) (.v 83) (.v 84))
    (.and (.neg (fEs (.v 83))) (fEs (.v 84)))))))))))))

lemma fFail_ev (b : List Bool) (L d N A : ℕ) :
    fFail.ev b [(0, L), (1, d), (2, N), (3, A)] ↔ FailP b L d N A := Iff.rfl

end F

section Z
open OMA.S_ltl_in_ctl_decidable
theorem final : ∃ test : List Bool × ℕ → Bool, Computable test ∧
    ∀ (φ : LTL) (d : ℕ), test (encLTL φ, d) = true ↔
      ∀ (K L : Kripke), Finite K.S → Finite L.S → ∀ (s : K.S) (t : L.S),
        (∀ ψ, rk ψ ≤ d → (evalCTL K ψ s ↔ evalCTL L ψ t)) → (satA K s φ ↔ satA L t φ) := by
  obtain ⟨test, h1, h2⟩ := test_comp fFail
  refine ⟨test, h1, fun φ d => ?_⟩
  rw [h2, fFail_ev]
  constructor
  · intro h K L hK hL s t hst
    constructor
    · intro hs; exact Classical.byContradiction fun ht => h (fail_of φ d K L hK hL s t hst hs ht)
    · intro ht; exact Classical.byContradiction fun hs =>
        h (fail_of φ d L K hL hK t s (fun ψ hψ => (hst ψ hψ).symm) ht hs)
  · intro h hf
    obtain ⟨G, hG, s, t, h3, h4, h5⟩ := of_fail φ d _ _ hf
    exact h5 ((h G G hG hG s t h3).1 h4)
end Z
open OMA.S_ltl_in_ctl_decidable in
lemma rk_eq : (CTL.rec (motive := fun _ => ℕ) 0 Nat.size (fun _ a => a)
    (fun _ _ a b => max a b) (fun _ a => a+1)
    (fun _ _ a b => max a b+1) (fun _ _ a b => max a b+1) : CTL → ℕ) = rk := by
  funext ψ
  induction ψ <;> simp_all [rk]
end OMA.P_ltl_in_ctl_decidable_R1_H2

theorem OMA.solution : OMA.R_ltl_in_ctl_decidable_R1.H2 := by
  unfold OMA.R_ltl_in_ctl_decidable_R1.H2
  intro r
  obtain ⟨test, h1, h2⟩ := OMA.P_ltl_in_ctl_decidable_R1_H2.final
  have hr : r = OMA.P_ltl_in_ctl_decidable_R1_H2.rk := OMA.P_ltl_in_ctl_decidable_R1_H2.rk_eq
  refine ⟨test, h1, ?_⟩
  rw [hr]
  exact h2
