import OMAReductions.R_opg_intersecting_two_perfect_matchings_R2_H1_R1

-- Step opg-intersecting-two-perfect-matchings.R2.H1.R1.H1: hypothesis H1 of reduction opg-intersecting-two-perfect-matchings.R2.H1.R1
-- Credit: @csjune

open scoped Classical


namespace M2PM

open Finset
open scoped Classical

/-! ## Section 0: Finite Multigraphs on `Fin n` -/

structure MGraph (n : ℕ) where
  m : ℕ
  src : Fin m → Fin n
  dst : Fin m → Fin n

namespace MGraph

variable {n : ℕ}

def Loopless (G : MGraph n) : Prop :=
  ∀ e : Fin G.m, G.src e ≠ G.dst e

def crosses (G : MGraph n) (S : Finset (Fin n)) (e : Fin G.m) : Prop :=
  (G.src e ∈ S) ≠ (G.dst e ∈ S)

noncomputable def cut (G : MGraph n) (S : Finset (Fin n)) : Finset (Fin G.m) :=
  Finset.univ.filter (G.crosses S)

noncomputable def inc (G : MGraph n) (v : Fin n) : Finset (Fin G.m) :=
  G.cut {v}

noncomputable def internalE (G : MGraph n) (S : Finset (Fin n)) : Finset (Fin G.m) :=
  Finset.univ.filter (fun e => G.src e ∈ S ∧ G.dst e ∈ S)

def IsCubic (G : MGraph n) : Prop :=
  G.Loopless ∧ ∀ v : Fin n, (G.inc v).card = 3

def Is2EdgeConn (G : MGraph n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.cut S).card

def No13Cut (G : MGraph n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    2 ≤ (G.cut S).card ∧ (G.cut S).card ≠ 3

def Is4EdgeConn (G : MGraph n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 4 ≤ (G.cut S).card

def IsOneFactor (G : MGraph n) (M : Finset (Fin G.m)) : Prop :=
  ∀ v : Fin n, (M ∩ G.inc v).card = 1

def IsZ2Flow (G : MGraph n) (F : Finset (Fin G.m)) : Prop :=
  ∀ v : Fin n, Even (F ∩ G.inc v).card

def EdgeAdj (G : MGraph n) (T : Finset (Fin G.m)) (u v : Fin n) : Prop :=
  ∃ e ∈ T, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

def IsSpanConn (G : MGraph n) (T : Finset (Fin G.m)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (G.EdgeAdj T) u v

lemma mem_cut_iff (G : MGraph n) (S : Finset (Fin n)) (e : Fin G.m) :
    e ∈ G.cut S ↔ (G.src e ∈ S) ≠ (G.dst e ∈ S) := by
  simp [cut, crosses]

lemma mem_inc_iff (G : MGraph n) (v : Fin n) (e : Fin G.m) :
    e ∈ G.inc v ↔ (G.src e = v ∧ G.dst e ≠ v) ∨ (G.src e ≠ v ∧ G.dst e = v) := by
  simp only [inc, mem_cut_iff, mem_singleton]
  by_cases h1 : G.src e = v <;> by_cases h2 : G.dst e = v <;> simp [h1, h2]

lemma mem_inc_iff_loopless (G : MGraph n) (hL : G.Loopless) (v : Fin n) (e : Fin G.m) :
    e ∈ G.inc v ↔ G.src e = v ∨ G.dst e = v := by
  rw [mem_inc_iff]
  have hne := hL e
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · left; exact ⟨h1, by rw [← h1]; exact hne.symm⟩
    · right; exact ⟨by rw [← h2]; exact hne, h2⟩

lemma cut_compl (G : MGraph n) (S : Finset (Fin n)) :
    G.cut Sᶜ = G.cut S := by
  ext e
  simp only [mem_cut_iff, mem_compl]
  by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.dst e ∈ S <;> simp [h1, h2]

lemma cut_empty (G : MGraph n) : G.cut ∅ = ∅ := by
  ext e; simp [mem_cut_iff]

lemma cut_univ (G : MGraph n) : G.cut Finset.univ = ∅ := by
  ext e; simp [mem_cut_iff]

/-- Universal handshake / parity identity for any edge subset `M` and vertex subset `S`. -/
lemma sum_deg_eq_two_internal_add_cut (G : MGraph n) (M : Finset (Fin G.m)) (S : Finset (Fin n)) :
    ∑ v ∈ S, (M ∩ G.inc v).card =
      2 * (M.filter (fun e => G.src e ≠ G.dst e ∧ G.src e ∈ S ∧ G.dst e ∈ S)).card +
      (M ∩ G.cut S).card := by
  have hL : ∑ v ∈ S, (M ∩ G.inc v).card =
      ∑ e ∈ M, ∑ v ∈ S, if e ∈ G.inc v then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  rw [hL]
  have hR1 : 2 * (M.filter (fun e => G.src e ≠ G.dst e ∧ G.src e ∈ S ∧ G.dst e ∈ S)).card =
      ∑ e ∈ M, if G.src e ≠ G.dst e ∧ G.src e ∈ S ∧ G.dst e ∈ S then 2 else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  have hR2 : (M ∩ G.cut S).card = ∑ e ∈ M, if e ∈ G.cut S then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  rw [hR1, hR2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hloop : G.src e = G.dst e
  · have h0 : ∀ v ∈ S, e ∉ G.inc v := by
      intro v _ hv; rw [mem_inc_iff] at hv; rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hloop.symm.trans h1)
      · exact h1 (hloop.trans h2)
    have h0' : ∑ v ∈ S, (if e ∈ G.inc v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => if_neg (h0 v hv)
    have hc : e ∉ G.cut S := by simp [mem_cut_iff, hloop]
    simp [h0', hloop, hc]
  · have hinc : ∀ v : Fin n, e ∈ G.inc v ↔ v = G.src e ∨ v = G.dst e := by
      intro v; rw [mem_inc_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, Ne.symm hloop⟩
        · exact Or.inr ⟨hloop, rfl⟩
    have hsum : ∑ v ∈ S, (if e ∈ G.inc v then 1 else 0) =
        (if G.src e ∈ S then 1 else 0) + (if G.dst e ∈ S then 1 else 0) := by
      have h1 : ∑ v ∈ S, (if e ∈ G.inc v then 1 else 0) =
          ∑ v ∈ S, ((if v = G.src e then 1 else 0) + (if v = G.dst e then 1 else 0)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [hinc v]
        by_cases ha : v = G.src e <;> by_cases hb : v = G.dst e
        · exfalso; exact hloop (ha.symm.trans hb)
        · simp [ha, hloop]
        · simp [hb, Ne.symm hloop]
        · simp [ha, hb]
      rw [h1, Finset.sum_add_distrib]
      simp
    rw [hsum]
    simp only [mem_cut_iff]
    by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;> simp [hloop, hs, hd]

lemma handshake_loopless (G : MGraph n) (hL : G.Loopless) :
    ∑ v : Fin n, (G.inc v).card = 2 * G.m := by
  have h := sum_deg_eq_two_internal_add_cut G Finset.univ Finset.univ
  simp only [Finset.univ_inter, cut_univ, Finset.card_empty, add_zero] at h
  have hf : Finset.univ.filter (fun e : Fin G.m => G.src e ≠ G.dst e ∧ G.src e ∈ Finset.univ ∧ G.dst e ∈ Finset.univ) = Finset.univ := by
    ext e; simp [hL e]
  rw [hf, Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma cubic_cut_odd_iff (G : MGraph n) (hC : G.IsCubic) (S : Finset (Fin n)) :
    Odd (G.cut S).card ↔ Odd S.card := by
  have h := sum_deg_eq_two_internal_add_cut G Finset.univ S
  simp only [Finset.univ_inter] at h
  have h3 : ∑ v ∈ S, (G.inc v).card = 3 * S.card := by
    rw [Finset.sum_const_nat (fun v _ => hC.2 v), mul_comm]
  rw [h3] at h
  constructor <;> intro ho <;> rcases ho with ⟨k, hk⟩
  · have : (S.card) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this
  · have : (G.cut S).card % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this

lemma cubic_even_card (G : MGraph n) (hC : G.IsCubic) : Even n := by
  have h := handshake_loopless G hC.1
  have h3 : ∑ v : Fin n, (G.inc v).card = 3 * n := by
    rw [Finset.sum_const_nat (fun v _ => hC.2 v), Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [h3] at h
  exact Nat.even_iff.mpr (by omega)

lemma cubic_2ec_odd_cut_ge_three (G : MGraph n) (hC : G.IsCubic) (h2 : G.Is2EdgeConn)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hnu : S ≠ Finset.univ) (hodd : Odd S.card) :
    3 ≤ (G.cut S).card := by
  have hge := h2 S hne hnu
  have ho := (cubic_cut_odd_iff G hC S).mpr hodd
  rcases ho with ⟨k, hk⟩
  omega

lemma oneFactor_cut_even_iff (G : MGraph n) {M : Finset (Fin G.m)} (hM : G.IsOneFactor M)
    (S : Finset (Fin n)) : Even (M ∩ G.cut S).card ↔ Even S.card := by
  have h := sum_deg_eq_two_internal_add_cut G M S
  have h1 : ∑ v ∈ S, (M ∩ G.inc v).card = S.card := by
    rw [Finset.sum_const_nat (fun v _ => hM v), mul_one]
  rw [h1] at h
  rw [Nat.even_iff, Nat.even_iff]
  omega

lemma card_symmDiff_inter_parity {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (symmDiff A B ∩ C).card + 2 * (A ∩ B ∩ C).card = (A ∩ C).card + (B ∩ C).card := by
  have hdisj : Disjoint (symmDiff A B ∩ C) (A ∩ B ∩ C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_symmDiff] at hx1 hx2
    rcases hx1.1 with ⟨_, hnb⟩ | ⟨_, hna⟩
    · exact hnb hx2.1.2
    · exact hna hx2.1.1
  have hunion : (symmDiff A B ∩ C) ∪ (A ∩ B ∩ C) = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion] at h1
  have h2 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h3 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by ext x; simp only [Finset.mem_inter]; tauto
  rw [h3] at h2
  omega

lemma isZ2Flow_symmDiff (G : MGraph n) {F₁ F₂ : Finset (Fin G.m)}
    (h1 : G.IsZ2Flow F₁) (h2 : G.IsZ2Flow F₂) : G.IsZ2Flow (symmDiff F₁ F₂) := by
  intro v
  have hp := card_symmDiff_inter_parity F₁ F₂ (G.inc v)
  have e1 := Nat.even_iff.mp (h1 v)
  have e2 := Nat.even_iff.mp (h2 v)
  rw [Nat.even_iff]
  omega

lemma isZ2Flow_empty (G : MGraph n) : G.IsZ2Flow ∅ := by
  intro v; simp

/-- Walk parity lemma: any walk in `T` between `u` and `v` yields a subset `P ⊆ T`
    whose degree parity is odd precisely at `u` and `v` (if `u ≠ v`), else everywhere even. -/
lemma walk_parity (G : MGraph n) (hL : G.Loopless) (T : Finset (Fin G.m)) {u v : Fin n}
    (hreach : Relation.ReflTransGen (G.EdgeAdj T) u v) :
    ∃ P ⊆ T, ∀ x : Fin n,
      Even ((P ∩ G.inc x).card + (if x = u then 1 else 0) + (if x = v then 1 else 0)) := by
  induction hreach with
  | refl =>
    refine ⟨∅, Finset.empty_subset T, fun x => ?_⟩
    by_cases hxu : x = u <;> simp [hxu]
  | @tail b c _ hstep ih =>
    rcases ih with ⟨P, hPT, hP⟩
    rcases hstep with ⟨e, heT, hebc⟩
    refine ⟨symmDiff P {e}, ?_, fun x => ?_⟩
    · intro y hy
      rw [Finset.mem_symmDiff] at hy
      rcases hy with ⟨hyP, _⟩ | ⟨hyE, _⟩
      · exact hPT hyP
      · rw [Finset.mem_singleton] at hyE; subst hyE; exact heT
    · have hp := card_symmDiff_inter_parity P {e} (G.inc x)
      have hx_e : ({e} ∩ G.inc x).card = (if x = b then 1 else 0) + (if x = c then 1 else 0) := by
        have hbc : b ≠ c := by
          rcases hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hL e
          · rw [← h1, ← h2]; exact (hL e).symm
        have hmem : e ∈ G.inc x ↔ x = b ∨ x = c := by
          rw [mem_inc_iff_loopless G hL]
          rcases hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, eq_comm, or_comm]
        by_cases hxb : x = b <;> by_cases hxc : x = c
        · exfalso; exact hbc (hxb.symm.trans hxc)
        · have heinc : e ∈ G.inc x := hmem.mpr (Or.inl hxb)
          have hEq : ({e} ∩ G.inc x) = {e} := by
            ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ heinc⟩⟩
          rw [hEq, Finset.card_singleton, if_pos hxb, if_neg hxc]
        · have heinc : e ∈ G.inc x := hmem.mpr (Or.inr hxc)
          have hEq : ({e} ∩ G.inc x) = {e} := by
            ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ heinc⟩⟩
          rw [hEq, Finset.card_singleton, if_neg hxb, if_pos hxc]
        · have heinc : e ∉ G.inc x := by rw [hmem]; tauto
          have hEq : ({e} ∩ G.inc x) = ∅ := by
            ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hy⟩; exact heinc hy
          simp [hEq, hxb, hxc]
      have hPx := Nat.even_iff.mp (hP x)
      rw [Nat.even_iff]
      rw [hx_e] at hp
      omega

/-- Fundamental cycle parity lemma for a connected spanning subgraph `T`. -/
lemma exists_z2Flow_with_outside (G : MGraph n) (hL : G.Loopless) (T : Finset (Fin G.m))
    (hT : G.IsSpanConn T) (S : Finset (Fin G.m)) (hS : Disjoint S T) :
    ∃ F : Finset (Fin G.m), G.IsZ2Flow F ∧ ∀ e, e ∉ T → (e ∈ F ↔ e ∈ S) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, isZ2Flow_empty G, by simp⟩
  | @insert e S heS ih =>
    have heT : e ∉ T := Finset.disjoint_left.mp hS (Finset.mem_insert_self e S)
    have hST : Disjoint S T := Finset.disjoint_of_subset_left (Finset.subset_insert e S) hS
    rcases ih hST with ⟨F', hF'flow, hF'out⟩
    rcases walk_parity G hL T (hT (G.src e) (G.dst e)) with ⟨P, hPT, hP⟩
    have heP : e ∉ P := fun h => heT (hPT h)
    let Pe : Finset (Fin G.m) := insert e P
    have hPe_flow : G.IsZ2Flow Pe := by
      intro x
      have hne : G.src e ≠ G.dst e := hL e
      have hmem : e ∈ G.inc x ↔ x = G.src e ∨ x = G.dst e := by
        rw [mem_inc_iff_loopless G hL]; simp [eq_comm]
      have hcard : (Pe ∩ G.inc x).card =
          (P ∩ G.inc x).card + (if x = G.src e then 1 else 0) + (if x = G.dst e then 1 else 0) := by
        by_cases h1 : x = G.src e <;> by_cases h2 : x = G.dst e
        · exfalso; exact hne (h1.symm.trans h2)
        · have heinc : e ∈ G.inc x := hmem.mpr (Or.inl h1)
          have hEq : Pe ∩ G.inc x = insert e (P ∩ G.inc x) := by
            ext y; simp only [Pe, Finset.mem_inter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hyP, hyI⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hyP, hyI⟩
            · rintro (rfl | ⟨hyP, hyI⟩)
              · exact ⟨Or.inl rfl, heinc⟩
              · exact ⟨Or.inr hyP, hyI⟩
          rw [hEq, Finset.card_insert_of_notMem (by simp [heP]), if_pos h1, if_neg h2]
        · have heinc : e ∈ G.inc x := hmem.mpr (Or.inr h2)
          have hEq : Pe ∩ G.inc x = insert e (P ∩ G.inc x) := by
            ext y; simp only [Pe, Finset.mem_inter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hyP, hyI⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hyP, hyI⟩
            · rintro (rfl | ⟨hyP, hyI⟩)
              · exact ⟨Or.inl rfl, heinc⟩
              · exact ⟨Or.inr hyP, hyI⟩
          rw [hEq, Finset.card_insert_of_notMem (by simp [heP]), if_neg h1, if_pos h2, add_zero]
        · have heinc : e ∉ G.inc x := by rw [hmem]; tauto
          have hEq : Pe ∩ G.inc x = P ∩ G.inc x := by
            ext y; simp only [Pe, Finset.mem_inter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hyP, hyI⟩
              · exact absurd hyI heinc
              · exact ⟨hyP, hyI⟩
            · rintro ⟨hyP, hyI⟩; exact ⟨Or.inr hyP, hyI⟩
          rw [hEq]; simp [h1, h2]
      rw [hcard]
      exact hP x
    refine ⟨symmDiff F' Pe, isZ2Flow_symmDiff G hF'flow hPe_flow, fun e' he'T => ?_⟩
    have he'Pe : e' ∈ Pe ↔ e' = e := by
      simp only [Pe, Finset.mem_insert]
      exact ⟨fun h => h.resolve_right (fun hp => he'T (hPT hp)), Or.inl⟩
    rw [Finset.mem_symmDiff, hF'out e' he'T, he'Pe, Finset.mem_insert]
    by_cases heq : e' = e
    · subst heq; simp [heS]
    · simp [heq]

/-- Jaeger's 4-flow theorem: two edge-disjoint spanning connected subgraphs give a nowhere-zero `Z2 x Z2`-flow. -/
lemma jaeger_fourFlow (G : MGraph n) (hL : G.Loopless) {T₁ T₂ : Finset (Fin G.m)}
    (hdisj : Disjoint T₁ T₂) (h1 : G.IsSpanConn T₁) (h2 : G.IsSpanConn T₂) :
    ∃ F₁ F₂ : Finset (Fin G.m), G.IsZ2Flow F₁ ∧ G.IsZ2Flow F₂ ∧ ∀ e, e ∈ F₁ ∨ e ∈ F₂ := by
  have hdisj1 : Disjoint (Finset.univ \ T₁) T₁ := Finset.sdiff_disjoint
  rcases exists_z2Flow_with_outside G hL T₁ h1 (Finset.univ \ T₁) hdisj1 with ⟨F₁, hF₁, hF₁out⟩
  rcases exists_z2Flow_with_outside G hL T₂ h2 T₁ hdisj with ⟨F₂, hF₂, hF₂out⟩
  refine ⟨F₁, F₂, hF₁, hF₂, fun e => ?_⟩
  by_cases he1 : e ∈ T₁
  · right
    have he2 : e ∉ T₂ := Finset.disjoint_left.mp hdisj he1
    exact (hF₂out e he2).mpr he1
  · left
    exact (hF₁out e he1).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he1⟩)

/-! ## Section 4: Tutte–Nash-Williams (k = 2) -/

noncomputable def crossE (G : MGraph n) (f : Fin n → ℕ) : Finset (Fin G.m) :=
  Finset.univ.filter (fun e => f (G.src e) ≠ f (G.dst e))

def SatisfiesTNW (G : MGraph n) : Prop :=
  G.Loopless ∧ ∀ f : Fin n → ℕ, 2 * ((Finset.univ.image f).card - 1) ≤ (G.crossE f).card

lemma is4EdgeConn_satisfiesTNW (G : MGraph n) (hL : G.Loopless) (h4 : G.Is4EdgeConn) :
    G.SatisfiesTNW := by
  refine ⟨hL, fun f => ?_⟩
  let R := Finset.univ.image f
  by_cases hR : R.card ≤ 1
  · have : R.card - 1 = 0 := by omega
    simp [R, this]
  · push Not at hR
    have hsum_ge : 4 * R.card ≤ ∑ c ∈ R, (G.cut (Finset.univ.filter (fun v => f v = c))).card := by
      calc 4 * R.card = ∑ _c ∈ R, 4 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
        _ ≤ ∑ c ∈ R, (G.cut (Finset.univ.filter (fun v => f v = c))).card := by
          refine Finset.sum_le_sum fun c hc => ?_
          rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
          have hne : (Finset.univ.filter (fun w => f w = f v)).Nonempty := ⟨v, by simp⟩
          have hnu : Finset.univ.filter (fun w => f w = f v) ≠ Finset.univ := by
            intro heq
            have hR1 : R.card ≤ 1 := by
              refine Finset.card_le_one.mpr fun a ha b hb => ?_
              rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
              rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
              have hx : x ∈ Finset.univ.filter (fun w => f w = f v) := by rw [heq]; exact Finset.mem_univ x
              have hy : y ∈ Finset.univ.filter (fun w => f w = f v) := by rw [heq]; exact Finset.mem_univ y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hx.trans hy.symm
            omega
          exact h4 _ hne hnu
    have hsum_eq : ∑ c ∈ R, (G.cut (Finset.univ.filter (fun v => f v = c))).card =
        2 * (G.crossE f).card := by
      have hLHS : ∑ c ∈ R, (G.cut (Finset.univ.filter (fun v => f v = c))).card =
          ∑ e : Fin G.m, ∑ c ∈ R, if e ∈ G.cut (Finset.univ.filter (fun v => f v = c)) then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext e; simp
      rw [hLHS]
      have hRHS : 2 * (G.crossE f).card = ∑ e : Fin G.m, if f (G.src e) ≠ f (G.dst e) then 2 else 0 := by
        rw [crossE, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
      rw [hRHS]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hcross : f (G.src e) = f (G.dst e)
      · rw [if_neg (not_not.mpr hcross)]
        refine Finset.sum_eq_zero fun c _ => ?_
        have : e ∉ G.cut (Finset.univ.filter (fun v => f v = c)) := by
          simp [mem_cut_iff, hcross]
        simp [this]
      · rw [if_pos hcross]
        have hs : f (G.src e) ∈ R := Finset.mem_image_of_mem f (Finset.mem_univ _)
        have hd : f (G.dst e) ∈ R := Finset.mem_image_of_mem f (Finset.mem_univ _)
        have h1 : ∑ c ∈ R, (if e ∈ G.cut (Finset.univ.filter (fun v => f v = c)) then 1 else 0) =
            ∑ c ∈ R, ((if c = f (G.src e) then 1 else 0) + (if c = f (G.dst e) then 1 else 0)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [mem_cut_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hcs : c = f (G.src e) <;> by_cases hcd : c = f (G.dst e)
          · exfalso; exact hcross (hcs.symm.trans hcd)
          · rw [if_pos hcs, if_neg hcd, if_pos (by simp [hcs.symm, Ne.symm hcd])]
          · rw [if_neg hcs, if_pos hcd, if_pos (by simp [hcd.symm, Ne.symm hcs])]
          · rw [if_neg hcs, if_neg hcd]; simp [Ne.symm hcs, Ne.symm hcd]
        rw [h1, Finset.sum_add_distrib]
        simp [hs, hd]
    dsimp [R] at hsum_ge hsum_eq hR; omega

lemma tnw_edges_ge (G : MGraph n) (hT : G.SatisfiesTNW) : 2 * (n - 1) ≤ G.m := by
  have h := hT.2 (fun v : Fin n => v.val)
  have him : (Finset.univ.image (fun v : Fin n => v.val)).card = n := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_univ, Fintype.card_fin]
  have hcr : G.crossE (fun v : Fin n => v.val) = Finset.univ := by
    ext e; simp [crossE, Fin.val_injective.ne (hT.1 e)]
  rw [him, hcr, Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma tnw_internal_le (G : MGraph n) (hT : G.SatisfiesTNW) (hm : G.m = 2 * (n - 1))
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (G.internalE S).card ≤ 2 * (S.card - 1) := by
  let f : Fin n → ℕ := fun v => if v ∈ S then 0 else v.val + 1
  have h := hT.2 f
  have hcard : (Finset.univ.image f).card = n - S.card + 1 := by
    have him : Finset.univ.image f = insert 0 ((Finset.univ \ S).image (fun v : Fin n => v.val + 1)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ S
        · left; simp [f, hv]
        · right; exact ⟨v, hv, by simp [f, hv]⟩
      · rintro (rfl | ⟨v, hv, rfl⟩)
        · rcases hS with ⟨s, hs⟩; exact ⟨s, by simp [f, hs]⟩
        · exact ⟨v, by simp [f, hv]⟩
    rw [him, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective]
      · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      · intro a b hab; dsimp at hab; exact Fin.ext (by omega)
    · simp
  have hdisj : Disjoint (G.crossE f) (G.internalE S) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [crossE, internalE, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    exact he1 (by simp [f, he2.1, he2.2])
  have hle : (G.crossE f).card + (G.internalE S).card ≤ G.m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hSc : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  have hSp : 1 ≤ S.card := Finset.card_pos.mpr hS
  rw [hcard] at h
  omega

/-- Helper: contracting a nonempty proper subset `C` of `Fin n` and gluing two pairs of disjoint
    spanning connected subgraphs of `G[C]` and `G / C`. -/
lemma tnw_contract_glue (G : MGraph n) (_hL : G.Loopless) (C : Finset (Fin n))
    (hC2 : 2 ≤ C.card) (hCn : C.card < n)
    (eC : Fin C.card ≃ {v : Fin n // v ∈ C})
    (eRest : Fin (n - C.card) ≃ {v : Fin n // v ∉ C})
    (eEC : Fin (G.internalE C).card ≃ {e : Fin G.m // e ∈ G.internalE C})
    (eEO : Fin (Finset.univ \ G.internalE C).card ≃ {e : Fin G.m // e ∉ G.internalE C})
    (GC : MGraph C.card)
    (hGC : GC = { m := (G.internalE C).card
                  src := fun e => eC.symm ⟨G.src (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).1⟩
                  dst := fun e => eC.symm ⟨G.dst (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).2⟩ })
    (q : Fin n → Fin (n - C.card + 1))
    (hq : q = fun v => if hv : v ∈ C then Fin.last (n - C.card) else (eRest.symm ⟨v, hv⟩).castSucc)
    (GQ : MGraph (n - C.card + 1))
    (hGQ : GQ = { m := (Finset.univ \ G.internalE C).card
                  src := fun e => q (G.src (eEO e).1)
                  dst := fun e => q (G.dst (eEO e).1) })
    (TC1 TC2 : Finset (Fin GC.m))
    (hTC_disj : Disjoint TC1 TC2) (hTC1_card : TC1.card = C.card - 1) (hTC2_card : TC2.card = C.card - 1)
    (hTC1_conn : GC.IsSpanConn TC1) (hTC2_conn : GC.IsSpanConn TC2)
    (TQ1 TQ2 : Finset (Fin GQ.m))
    (hTQ_disj : Disjoint TQ1 TQ2) (hTQ1_card : TQ1.card = n - C.card) (hTQ2_card : TQ2.card = n - C.card)
    (hTQ1_conn : GQ.IsSpanConn TQ1) (hTQ2_conn : GQ.IsSpanConn TQ2) :
    ∃ T₁ T₂ : Finset (Fin G.m),
      Disjoint T₁ T₂ ∧ T₁.card = n - 1 ∧ T₂.card = n - 1 ∧ G.IsSpanConn T₁ ∧ G.IsSpanConn T₂ := by
  subst hGC hGQ hq
  let liftC : Finset (Fin (G.internalE C).card) → Finset (Fin G.m) :=
    fun T => T.image (fun e => (eEC e).1)
  let liftQ : Finset (Fin (Finset.univ \ G.internalE C).card) → Finset (Fin G.m) :=
    fun T => T.image (fun e => (eEO e).1)
  have hinjC : Function.Injective (fun e => (eEC e).1) :=
    Subtype.val_injective.comp eEC.injective
  have hinjQ : Function.Injective (fun e => (eEO e).1) :=
    Subtype.val_injective.comp eEO.injective
  have hdisjCQ : ∀ A B, Disjoint (liftC A) (liftQ B) := by
    intro A B
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_image.mp heA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp heB with ⟨b, _, hab⟩
    exact (eEO b).2 (hab ▸ (eEC a).2)
  have hconn_glue : ∀ (TC : Finset (Fin (G.internalE C).card))
      (TQ : Finset (Fin (Finset.univ \ G.internalE C).card)),
      ({ m := (G.internalE C).card
         src := fun e => eC.symm ⟨G.src (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).1⟩
         dst := fun e => eC.symm ⟨G.dst (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).2⟩ } : MGraph C.card).IsSpanConn TC →
      ({ m := (Finset.univ \ G.internalE C).card
         src := fun e => (if hv : G.src (eEO e).1 ∈ C then Fin.last (n - C.card) else (eRest.symm ⟨G.src (eEO e).1, hv⟩).castSucc)
         dst := fun e => (if hv : G.dst (eEO e).1 ∈ C then Fin.last (n - C.card) else (eRest.symm ⟨G.dst (eEO e).1, hv⟩).castSucc) } : MGraph (n - C.card + 1)).IsSpanConn TQ →
      G.IsSpanConn (liftC TC ∪ liftQ TQ) := by
    intro TC TQ hCconn hQconn
    let T := liftC TC ∪ liftQ TQ
    let qf : Fin n → Fin (n - C.card + 1) :=
      fun v => if hv : v ∈ C then Fin.last (n - C.card) else (eRest.symm ⟨v, hv⟩).castSucc
    have hCreach : ∀ u v : Fin n, u ∈ C → v ∈ C → Relation.ReflTransGen (G.EdgeAdj T) u v := by
      intro u v hu hv
      have hr := hCconn (eC.symm ⟨u, hu⟩) (eC.symm ⟨v, hv⟩)
      suffices ∀ a b : Fin C.card,
          Relation.ReflTransGen
            (({ m := (G.internalE C).card
                src := fun e => eC.symm ⟨G.src (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).1⟩
                dst := fun e => eC.symm ⟨G.dst (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).2⟩ } : MGraph C.card).EdgeAdj TC) a b →
          Relation.ReflTransGen (G.EdgeAdj T) (eC a).1 (eC b).1 by
        simpa using this (eC.symm ⟨u, hu⟩) (eC.symm ⟨v, hv⟩) hr
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        rcases hstep with ⟨e, heTC, hpair⟩
        refine ⟨(eEC e).1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heTC), ?_⟩
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨by simpa using congrArg (fun z => (eC z).1) h1,
                 by simpa using congrArg (fun z => (eC z).1) h2⟩
        · right
          exact ⟨by simpa using congrArg (fun z => (eC z).1) h1,
                 by simpa using congrArg (fun z => (eC z).1) h2⟩
    have hfiber : ∀ u v : Fin n, qf u = qf v → Relation.ReflTransGen (G.EdgeAdj T) u v := by
      intro u v hqeq
      by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
      · exact hCreach u v hu hv
      · exfalso
        simp only [qf, hu, hv, dif_pos, dif_neg, not_false_eq_true] at hqeq
        exact (Fin.castSucc_lt_last _).ne hqeq.symm
      · exfalso
        simp only [qf, hu, hv, dif_pos, dif_neg, not_false_eq_true] at hqeq
        exact (Fin.castSucc_lt_last _).ne hqeq
      · simp only [qf, hu, hv, dif_neg, not_false_eq_true] at hqeq
        have h1 : eRest.symm ⟨u, hu⟩ = eRest.symm ⟨v, hv⟩ := Fin.castSucc_injective _ hqeq
        have h2 : (⟨u, hu⟩ : {x // x ∉ C}) = ⟨v, hv⟩ := eRest.symm.injective h1
        have h3 : u = v := congrArg Subtype.val h2
        subst h3; exact Relation.ReflTransGen.refl
    intro u v
    have hr := hQconn (qf u) (qf v)
    suffices ∀ x y : Fin (n - C.card + 1),
        Relation.ReflTransGen
          (({ m := (Finset.univ \ G.internalE C).card
              src := fun e => qf (G.src (eEO e).1)
              dst := fun e => qf (G.dst (eEO e).1) } : MGraph (n - C.card + 1)).EdgeAdj TQ) x y →
        ∀ a b : Fin n, qf a = x → qf b = y → Relation.ReflTransGen (G.EdgeAdj T) a b by
      exact this (qf u) (qf v) hr u v rfl rfl
    intro x y hxy
    induction hxy with
    | refl =>
      intro a b ha hb
      exact hfiber a b (ha.trans hb.symm)
    | @tail y z _ hstep ih =>
      intro a b ha hb
      rcases hstep with ⟨e, heTQ, hpair⟩
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h_as : Relation.ReflTransGen (G.EdgeAdj T) a (G.src (eEO e).1) := ih a _ ha h1
        have h_sd : G.EdgeAdj T (G.src (eEO e).1) (G.dst (eEO e).1) :=
          ⟨(eEO e).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ heTQ), Or.inl ⟨rfl, rfl⟩⟩
        have h_db : Relation.ReflTransGen (G.EdgeAdj T) (G.dst (eEO e).1) b :=
          hfiber _ b (h2.trans hb.symm)
        exact (h_as.tail h_sd).trans h_db
      · have h_ad : Relation.ReflTransGen (G.EdgeAdj T) a (G.dst (eEO e).1) := ih a _ ha h2
        have h_ds : G.EdgeAdj T (G.dst (eEO e).1) (G.src (eEO e).1) :=
          ⟨(eEO e).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ heTQ), Or.inr ⟨rfl, rfl⟩⟩
        have h_sb : Relation.ReflTransGen (G.EdgeAdj T) (G.src (eEO e).1) b :=
          hfiber _ b (h1.trans hb.symm)
        exact (h_ad.tail h_ds).trans h_sb
  refine ⟨liftC TC1 ∪ liftQ TQ1, liftC TC2 ∪ liftQ TQ2, ?_, ?_, ?_, hconn_glue TC1 TQ1 hTC1_conn hTQ1_conn, hconn_glue TC2 TQ2 hTC2_conn hTQ2_conn⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, hdisjCQ TC1 TQ2⟩, ⟨(hdisjCQ TC2 TQ1).symm, ?_⟩⟩
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨b, hb, hab⟩
      exact Finset.disjoint_left.mp hTC_disj ha (hinjC hab ▸ hb)
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨b, hb, hab⟩
      exact Finset.disjoint_left.mp hTQ_disj ha (hinjQ hab ▸ hb)
  · rw [Finset.card_union_of_disjoint (hdisjCQ TC1 TQ1), Finset.card_image_of_injective _ hinjC,
        Finset.card_image_of_injective _ hinjQ, hTC1_card, hTQ1_card]
    omega
  · rw [Finset.card_union_of_disjoint (hdisjCQ TC2 TQ2), Finset.card_image_of_injective _ hinjC,
        Finset.card_image_of_injective _ hinjQ, hTC2_card, hTQ2_card]
    omega

/-- Tutte–Nash-Williams theorem for k = 2:
    if a finite loopless multigraph satisfies the partition condition for 2 spanning trees,
    then it contains 2 edge-disjoint connected spanning subgraphs of size `n - 1`. -/

lemma tnw_deg3_glue {n : ℕ} (G : MGraph n) (hn3 : 3 ≤ n) (v : Fin n)
    (e₁ e₂ e₃ : Fin G.m) (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃)
    (he1_inc : e₁ ∈ G.inc v) (he2_inc : e₂ ∈ G.inc v) (he3_inc : e₃ ∈ G.inc v)
    (u₁ u₂ u₃ : Fin n) (hu1v : u₁ ≠ v) (hu2v : u₂ ≠ v) (hu3v : u₃ ≠ v)
    (h1adj : (G.src e₁ = v ∧ G.dst e₁ = u₁) ∨ (G.src e₁ = u₁ ∧ G.dst e₁ = v))
    (h2adj : (G.src e₂ = v ∧ G.dst e₂ = u₂) ∨ (G.src e₂ = u₂ ∧ G.dst e₂ = v))
    (h3adj : (G.src e₃ = v ∧ G.dst e₃ = u₃) ∨ (G.src e₃ = u₃ ∧ G.dst e₃ = v))
    (eV : Fin (n - 1) ≃ {w : Fin n // w ≠ v})
    (m₀ : ℕ) (eE : Fin m₀ ≃ {e : Fin G.m // e ∉ G.inc v})
    (hE_ne_v : ∀ i : Fin m₀, G.src (eE i).1 ≠ v ∧ G.dst (eE i).1 ≠ v)
    (A B : Finset (Fin (m₀ + 1)))
    (hAB : Disjoint A B) (hAc : A.card = n - 1 - 1) (hBc : B.card = n - 1 - 1)
    (hlastA : Fin.last m₀ ∈ A)
    (hAconn : ({ m := m₀ + 1
                 src := Fin.lastCases (eV.symm ⟨u₁, hu1v⟩) (fun i => eV.symm ⟨G.src (eE i).1, (hE_ne_v i).1⟩)
                 dst := Fin.lastCases (eV.symm ⟨u₂, hu2v⟩) (fun i => eV.symm ⟨G.dst (eE i).1, (hE_ne_v i).2⟩) } : MGraph (n - 1)).IsSpanConn A)
    (hBconn : ({ m := m₀ + 1
                 src := Fin.lastCases (eV.symm ⟨u₁, hu1v⟩) (fun i => eV.symm ⟨G.src (eE i).1, (hE_ne_v i).1⟩)
                 dst := Fin.lastCases (eV.symm ⟨u₂, hu2v⟩) (fun i => eV.symm ⟨G.dst (eE i).1, (hE_ne_v i).2⟩) } : MGraph (n - 1)).IsSpanConn B) :
    ∃ T₁ T₂ : Finset (Fin G.m),
      Disjoint T₁ T₂ ∧ T₁.card = n - 1 ∧ T₂.card = n - 1 ∧
      G.IsSpanConn T₁ ∧ G.IsSpanConn T₂ := by
  let G' : MGraph (n - 1) :=
    { m := m₀ + 1
      src := Fin.lastCases (eV.symm ⟨u₁, hu1v⟩) (fun i => eV.symm ⟨G.src (eE i).1, (hE_ne_v i).1⟩)
      dst := Fin.lastCases (eV.symm ⟨u₂, hu2v⟩) (fun i => eV.symm ⟨G.dst (eE i).1, (hE_ne_v i).2⟩) }
  have hlastB : Fin.last m₀ ∉ B := Finset.disjoint_left.mp hAB hlastA
  let liftOld : Finset (Fin (m₀ + 1)) → Finset (Fin G.m) :=
    fun T => (T.erase (Fin.last m₀)).attach.image (fun x =>
      (eE ⟨x.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt)
        (fun h => (Finset.mem_erase.mp x.2).1 (Fin.ext h))⟩).1)
  have hlift_not_inc : ∀ T e, e ∈ G.inc v → e ∉ liftOld T := by
    intro T e hev hl
    rcases Finset.mem_image.mp hl with ⟨x, _, rfl⟩
    exact (eE _).2 hev
  have hlift_card : ∀ T, (liftOld T).card = (T.erase (Fin.last m₀)).card := by
    intro T
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    have h1 := eE.injective (Subtype.ext hab)
    exact Subtype.ext (Fin.ext (congrArg (fun z : Fin m₀ => z.val) h1))
  have hlift_disj : Disjoint (liftOld A) (liftOld B) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
    have h3 := eE.injective (Subtype.ext hab)
    have hab' : a.1 = b.1 := Fin.ext (congrArg (fun z : Fin m₀ => z.val) h3).symm
    exact Finset.disjoint_left.mp hAB (Finset.mem_of_mem_erase a.2)
      (hab' ▸ Finset.mem_of_mem_erase b.2)
  let T₁ := insert e₁ (insert e₂ (liftOld A))
  let T₂ := insert e₃ (liftOld B)
  have hT1_conn : G.IsSpanConn T₁ := by
    have hve1 : G.EdgeAdj T₁ v u₁ ∧ G.EdgeAdj T₁ u₁ v := by
      rcases h1adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨e₁, Finset.mem_insert_self _ _, Or.inl ⟨h1, h2⟩⟩,
               ⟨e₁, Finset.mem_insert_self _ _, Or.inr ⟨h1, h2⟩⟩⟩
      · exact ⟨⟨e₁, Finset.mem_insert_self _ _, Or.inr ⟨h1, h2⟩⟩,
               ⟨e₁, Finset.mem_insert_self _ _, Or.inl ⟨h1, h2⟩⟩⟩
    have hve2 : G.EdgeAdj T₁ v u₂ ∧ G.EdgeAdj T₁ u₂ v := by
      have he2T1 : e₂ ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases h2adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨e₂, he2T1, Or.inl ⟨h1, h2⟩⟩, ⟨e₂, he2T1, Or.inr ⟨h1, h2⟩⟩⟩
      · exact ⟨⟨e₂, he2T1, Or.inr ⟨h1, h2⟩⟩, ⟨e₂, he2T1, Or.inl ⟨h1, h2⟩⟩⟩
    have hreach_rest : ∀ a b : Fin n, a ≠ v → b ≠ v →
        Relation.ReflTransGen (G.EdgeAdj T₁) a b := by
      intro a b ha hb
      have hr := hAconn (eV.symm ⟨a, ha⟩) (eV.symm ⟨b, hb⟩)
      suffices ∀ x y : Fin (n - 1), Relation.ReflTransGen (G'.EdgeAdj A) x y →
          Relation.ReflTransGen (G.EdgeAdj T₁) (eV x).1 (eV y).1 by
        simpa using this (eV.symm ⟨a, ha⟩) (eV.symm ⟨b, hb⟩) hr
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hstep ih' =>
        rcases hstep with ⟨e, heA, hp⟩
        by_cases hlast : e = Fin.last m₀
        · subst hlast
          simp only [G', Fin.lastCases_last] at hp
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx : (eV y).1 = u₁ := by simpa using (congrArg (fun w => (eV w).1) h1).symm
            have hy : (eV z).1 = u₂ := by simpa using (congrArg (fun w => (eV w).1) h2).symm
            rw [hx] at ih'; rw [hy]
            exact (ih'.tail hve1.2).tail hve2.1
          · have hx : (eV y).1 = u₂ := by simpa using (congrArg (fun w => (eV w).1) h2).symm
            have hy : (eV z).1 = u₁ := by simpa using (congrArg (fun w => (eV w).1) h1).symm
            rw [hx] at ih'; rw [hy]
            exact (ih'.tail hve2.2).tail hve1.1
        · have hlt_m0 : e.val < m₀ :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp e.isLt) (fun h => hlast (Fin.ext h))
          have he_in : (eE ⟨e.val, hlt_m0⟩).1 ∈ T₁ := by
            apply Finset.mem_insert_of_mem
            apply Finset.mem_insert_of_mem
            exact Finset.mem_image.mpr ⟨⟨e, Finset.mem_erase.mpr ⟨hlast, heA⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          have he_eq : e = (⟨e.val, hlt_m0⟩ : Fin m₀).castSucc := Fin.ext rfl
          rw [he_eq] at hp
          simp only [G', Fin.lastCases_castSucc] at hp
          refine ih'.tail ⟨(eE ⟨e.val, hlt_m0⟩).1, he_in, ?_⟩
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact ⟨by simpa using congrArg (fun w => (eV w).1) h1,
                   by simpa using congrArg (fun w => (eV w).1) h2⟩
          · right
            exact ⟨by simpa using congrArg (fun w => (eV w).1) h1,
                   by simpa using congrArg (fun w => (eV w).1) h2⟩
    intro a b
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb; exact Relation.ReflTransGen.refl
    · subst ha; exact Relation.ReflTransGen.head hve1.1 (hreach_rest u₁ b hu1v hb)
    · subst hb; exact (hreach_rest a u₁ ha hu1v).tail hve1.2
    · exact hreach_rest a b ha hb
  have hT2_conn : G.IsSpanConn T₂ := by
    have hve3 : G.EdgeAdj T₂ v u₃ ∧ G.EdgeAdj T₂ u₃ v := by
      rcases h3adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨e₃, Finset.mem_insert_self _ _, Or.inl ⟨h1, h2⟩⟩,
               ⟨e₃, Finset.mem_insert_self _ _, Or.inr ⟨h1, h2⟩⟩⟩
      · exact ⟨⟨e₃, Finset.mem_insert_self _ _, Or.inr ⟨h1, h2⟩⟩,
               ⟨e₃, Finset.mem_insert_self _ _, Or.inl ⟨h1, h2⟩⟩⟩
    have hreach_rest : ∀ a b : Fin n, a ≠ v → b ≠ v →
        Relation.ReflTransGen (G.EdgeAdj T₂) a b := by
      intro a b ha hb
      have hr := hBconn (eV.symm ⟨a, ha⟩) (eV.symm ⟨b, hb⟩)
      suffices ∀ x y : Fin (n - 1), Relation.ReflTransGen (G'.EdgeAdj B) x y →
          Relation.ReflTransGen (G.EdgeAdj T₂) (eV x).1 (eV y).1 by
        simpa using this (eV.symm ⟨a, ha⟩) (eV.symm ⟨b, hb⟩) hr
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih' =>
        rcases hstep with ⟨e, heB, hp⟩
        have hlast : e ≠ Fin.last m₀ := fun h => hlastB (h ▸ heB)
        have hlt_m0 : e.val < m₀ :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp e.isLt) (fun h => hlast (Fin.ext h))
        have he_in : (eE ⟨e.val, hlt_m0⟩).1 ∈ T₂ := by
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨⟨e, Finset.mem_erase.mpr ⟨hlast, heB⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have he_eq : e = (⟨e.val, hlt_m0⟩ : Fin m₀).castSucc := Fin.ext rfl
        rw [he_eq] at hp
        simp only [G', Fin.lastCases_castSucc] at hp
        refine ih'.tail ⟨(eE ⟨e.val, hlt_m0⟩).1, he_in, ?_⟩
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨by simpa using congrArg (fun w => (eV w).1) h1,
                 by simpa using congrArg (fun w => (eV w).1) h2⟩
        · right
          exact ⟨by simpa using congrArg (fun w => (eV w).1) h1,
                 by simpa using congrArg (fun w => (eV w).1) h2⟩
    intro a b
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb; exact Relation.ReflTransGen.refl
    · subst ha; exact Relation.ReflTransGen.head hve3.1 (hreach_rest u₃ b hu3v hb)
    · subst hb; exact (hreach_rest a u₃ ha hu3v).tail hve3.2
    · exact hreach_rest a b ha hb
  refine ⟨T₁, T₂, ?_, ?_, ?_, hT1_conn, hT2_conn⟩
  · change Disjoint (insert e₁ (insert e₂ (liftOld A))) (insert e₃ (liftOld B))
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨by simp [he13, hlift_not_inc B e₁ he1_inc],
            by simp [he23, hlift_not_inc B e₂ he2_inc],
            hlift_not_inc A e₃ he3_inc, hlift_disj⟩
  · change (insert e₁ (insert e₂ (liftOld A))).card = n - 1
    rw [Finset.card_insert_of_notMem (by simp [he12, hlift_not_inc A e₁ he1_inc]),
        Finset.card_insert_of_notMem (hlift_not_inc A e₂ he2_inc),
        hlift_card A, Finset.card_erase_of_mem hlastA, hAc]
    omega
  · change (insert e₃ (liftOld B)).card = n - 1
    rw [Finset.card_insert_of_notMem (hlift_not_inc B e₃ he3_inc),
        hlift_card B, Finset.erase_eq_of_notMem hlastB, hBc]
    omega

theorem tnw_two_trees :
    ∀ (N : ℕ) (n : ℕ) (G : MGraph n), n + G.m ≤ N → G.SatisfiesTNW →
      ∃ T₁ T₂ : Finset (Fin G.m),
        Disjoint T₁ T₂ ∧ T₁.card = n - 1 ∧ T₂.card = n - 1 ∧
        G.IsSpanConn T₁ ∧ G.IsSpanConn T₂ := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro n G hN hTNW
    by_cases hn : n ≤ 1
    · refine ⟨∅, ∅, Finset.disjoint_empty_left ∅, by simp; omega, by simp; omega, ?_, ?_⟩
      · intro u v
        have : u = v := Fin.ext (by omega)
        subst this; exact Relation.ReflTransGen.refl
      · intro u v
        have : u = v := Fin.ext (by omega)
        subst this; exact Relation.ReflTransGen.refl
    · push Not at hn
      -- Helper to contract a tight fiber `C` of a tight partition `f₀`
      have h_tight_split :
          ∀ (f₀ : Fin n → ℕ) (c₀ : ℕ),
            (G.crossE f₀).card = 2 * ((Finset.univ.image f₀).card - 1) →
            let C := Finset.univ.filter (fun v => f₀ v = c₀)
            2 ≤ C.card → C.card < n →
            ∃ T₁ T₂ : Finset (Fin G.m),
              Disjoint T₁ T₂ ∧ T₁.card = n - 1 ∧ T₂.card = n - 1 ∧
              G.IsSpanConn T₁ ∧ G.IsSpanConn T₂ := by
        intro f₀ c₀ htight C hC2 hCn
        have hC_card_eq : Fintype.card {v : Fin n // v ∈ C} = C.card := Fintype.card_coe C
        let eC : Fin C.card ≃ {v : Fin n // v ∈ C} := (Fintype.equivFinOfCardEq hC_card_eq).symm
        have hR_card_eq : Fintype.card {v : Fin n // v ∉ C} = n - C.card := by
          have : Fintype.card {v : Fin n // v ∉ C} = (Finset.univ.filter (fun v => v ∉ C)).card := by
            rw [Fintype.card_subtype]
          rw [this]
          have hcomp : Finset.univ.filter (fun v => v ∉ C) = Finset.univ \ C := by ext v; simp
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        let eRest : Fin (n - C.card) ≃ {v : Fin n // v ∉ C} := (Fintype.equivFinOfCardEq hR_card_eq).symm
        have hEC_card : Fintype.card {e : Fin G.m // e ∈ G.internalE C} = (G.internalE C).card :=
          Fintype.card_coe _
        let eEC : Fin (G.internalE C).card ≃ {e : Fin G.m // e ∈ G.internalE C} :=
          (Fintype.equivFinOfCardEq hEC_card).symm
        have hEO_card : Fintype.card {e : Fin G.m // e ∉ G.internalE C} = (Finset.univ \ G.internalE C).card := by
          rw [Fintype.card_subtype]; congr 1; ext e; simp
        let eEO : Fin (Finset.univ \ G.internalE C).card ≃ {e : Fin G.m // e ∉ G.internalE C} :=
          (Fintype.equivFinOfCardEq hEO_card).symm
        let GC : MGraph C.card :=
          { m := (G.internalE C).card
            src := fun e => eC.symm ⟨G.src (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).1⟩
            dst := fun e => eC.symm ⟨G.dst (eEC e).1, ((Finset.mem_filter.mp (eEC e).2).2).2⟩ }
        let q : Fin n → Fin (n - C.card + 1) :=
          fun v => if hv : v ∈ C then Fin.last (n - C.card) else (eRest.symm ⟨v, hv⟩).castSucc
        let GQ : MGraph (n - C.card + 1) :=
          { m := (Finset.univ \ G.internalE C).card
            src := fun e => q (G.src (eEO e).1)
            dst := fun e => q (G.dst (eEO e).1) }
        -- Verify GC.SatisfiesTNW
        have hGC_tnw : GC.SatisfiesTNW := by
          refine ⟨fun e heq => hTNW.1 (eEC e).1 (congrArg Subtype.val (eC.symm.injective heq)), fun fC => ?_⟩
          let M : ℕ := (Finset.univ.image f₀).sup id + 1
          let g : Fin n → ℕ := fun v => if hv : v ∈ C then M + fC (eC.symm ⟨v, hv⟩) else f₀ v
          have hMg : ∀ a, f₀ a < M := fun a =>
            Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem f₀ (Finset.mem_univ a)))
          have hc0_mem : c₀ ∈ Finset.univ.image f₀ := by
            have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
            rcases hCne with ⟨v, hv⟩
            exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
          have him_g : (Finset.univ.image g).card =
              (Finset.univ.image f₀).card - 1 + (Finset.univ.image fC).card := by
            have hU : Finset.univ.image g =
                ((Finset.univ.image f₀).erase c₀) ∪ (Finset.univ.image (fun x => M + fC x)) := by
              ext y
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase]
              constructor
              · rintro ⟨v, rfl⟩
                by_cases hv : v ∈ C
                · right; exact ⟨eC.symm ⟨v, hv⟩, by simp [g, hv]⟩
                · left
                  have hne : f₀ v ≠ c₀ := by
                    intro h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
                  exact ⟨by simp [g, hv]; exact hne, v, by simp [g, hv]⟩
              · rintro (⟨hne, v, rfl⟩ | ⟨x, rfl⟩)
                · have hv : v ∉ C := fun h => hne (Finset.mem_filter.mp h).2
                  exact ⟨v, by simp [g, hv]⟩
                · exact ⟨(eC x).1, by simp [g, (eC x).2]⟩
            have hdisj : Disjoint ((Finset.univ.image f₀).erase c₀) (Finset.univ.image (fun x => M + fC x)) := by
              rw [Finset.disjoint_left]
              intro y hy1 hy2
              rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy1) with ⟨v, _, rfl⟩
              rcases Finset.mem_image.mp hy2 with ⟨x, _, hx⟩
              have := hMg v
              omega
            rw [hU, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hc0_mem]
            congr 1
            have : (Finset.univ.image (fun x => M + fC x)) = (Finset.univ.image fC).image (fun y => M + y) := by
              ext z; simp [Finset.mem_image]
            rw [this, Finset.card_image_of_injective _ (fun a b hab => by omega)]
          have hcross_g : (G.crossE g).card = (G.crossE f₀).card + (GC.crossE fC).card := by
            have hsub : G.crossE g = G.crossE f₀ ∪ (GC.crossE fC).image (fun e => (eEC e).1) := by
              ext e
              simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
              constructor
              · intro hge
                by_cases h1 : G.src e ∈ C <;> by_cases h2 : G.dst e ∈ C
                · right
                  have hin : e ∈ G.internalE C := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩
                  refine ⟨eEC.symm ⟨e, hin⟩, ?_, by simp⟩
                  intro hfeq
                  apply hge
                  simp only [g, h1, h2, dif_pos]
                  have hfeq' : fC (eC.symm ⟨G.src e, h1⟩) = fC (eC.symm ⟨G.dst e, h2⟩) := by
                    simpa [GC] using hfeq
                  omega
                · left
                  have hs := (Finset.mem_filter.mp h1).2
                  have hd : f₀ (G.dst e) ≠ c₀ := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  exact fun h => hd (h.symm.trans hs)
                · left
                  have hd := (Finset.mem_filter.mp h2).2
                  have hs : f₀ (G.src e) ≠ c₀ := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  exact fun h => hs (h.trans hd)
                · left
                  simpa [g, h1, h2] using hge
              · rintro (hf0 | ⟨e', he', rfl⟩)
                · by_cases h1 : G.src e ∈ C <;> by_cases h2 : G.dst e ∈ C
                  · exfalso
                    exact hf0 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
                  · simp only [g, h1, h2, dif_pos, dif_neg, not_false_eq_true]
                    have := hMg (G.dst e); omega
                  · simp only [g, h1, h2, dif_pos, dif_neg, not_false_eq_true]
                    have := hMg (G.src e); omega
                  · simpa [g, h1, h2] using hf0
                · have hin := (Finset.mem_filter.mp (eEC e').2).2
                  simp only [g, hin.1, hin.2, dif_pos]
                  intro heq
                  exact he' (by simpa [GC] using Nat.add_left_cancel heq)
            have hdisj : Disjoint (G.crossE f₀) ((GC.crossE fC).image (fun e => (eEC e).1)) := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              rcases Finset.mem_image.mp he2 with ⟨e', _, rfl⟩
              have hin := (Finset.mem_filter.mp (eEC e').2).2
              exact (Finset.mem_filter.mp he1).2
                ((Finset.mem_filter.mp hin.1).2.trans (Finset.mem_filter.mp hin.2).2.symm)
            rw [hsub, Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (fun a b hab => eEC.injective (Subtype.ext hab))]
          have hG := hTNW.2 g
          rw [him_g, hcross_g, htight] at hG
          have h1 : 1 ≤ (Finset.univ.image f₀).card := Finset.card_pos.mpr ⟨c₀, hc0_mem⟩
          have h2 : 1 ≤ (Finset.univ.image fC).card := by
            have hCpos : 0 < C.card := by omega
            exact Finset.card_pos.mpr ⟨fC ⟨0, hCpos⟩, Finset.mem_image_of_mem fC (Finset.mem_univ _)⟩
          omega
        -- Verify GQ.SatisfiesTNW
        have hGQ_tnw : GQ.SatisfiesTNW := by
          refine ⟨fun e heq => ?_, fun fQ => ?_⟩
          · have hne : ¬ (G.src (eEO e).1 ∈ C ∧ G.dst (eEO e).1 ∈ C) := by
              intro h; exact (eEO e).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [GQ, q] at heq
            by_cases h1 : G.src (eEO e).1 ∈ C <;> by_cases h2 : G.dst (eEO e).1 ∈ C
            · exact hne ⟨h1, h2⟩
            · simp only [h1, h2, dif_pos, dif_neg, not_false_eq_true] at heq
              exact (Fin.castSucc_lt_last _).ne heq.symm
            · simp only [h1, h2, dif_pos, dif_neg, not_false_eq_true] at heq
              exact (Fin.castSucc_lt_last _).ne heq
            · simp only [h1, h2, dif_neg, not_false_eq_true] at heq
              have h3 := eRest.symm.injective (Fin.castSucc_injective _ heq)
              exact hTNW.1 (eEO e).1 (congrArg Subtype.val h3)
          · have hq_surj : Function.Surjective q := by
              intro y
              refine Fin.lastCases ?_ ?_ y
              · rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨v, hv⟩
                exact ⟨v, by simp [q, hv]⟩
              · intro j
                exact ⟨(eRest j).1, by simp [q, (eRest j).2]⟩
            have him : Finset.univ.image (fQ ∘ q) = Finset.univ.image fQ := by
              ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
              constructor
              · rintro ⟨v, rfl⟩; exact ⟨q v, rfl⟩
              · rintro ⟨z, rfl⟩; rcases hq_surj z with ⟨v, rfl⟩; exact ⟨v, rfl⟩
            have hcr : (G.crossE (fQ ∘ q)).card = (GQ.crossE fQ).card := by
              refine Finset.card_bij (fun e he => eEO.symm ⟨e, ?_⟩) ?_ ?_ ?_
              · intro hin
                have h1 := (Finset.mem_filter.mp hin).2
                have h2 := (Finset.mem_filter.mp he).2
                exact h2 (by simp [q, h1.1, h1.2])
              · intro e he
                simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                simpa [GQ] using he
              · intro a _ b _ hab
                exact congrArg Subtype.val (eEO.symm.injective hab)
              · intro e' he'
                refine ⟨(eEO e').1, ?_, by simp⟩
                simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
                simpa [GQ] using he'
            have hG := hTNW.2 (fQ ∘ q)
            rw [him, hcr] at hG
            exact hG
        have hGC_le : C.card + GC.m < N := by
          have : (G.internalE C).card ≤ G.m := (Finset.card_le_univ _).trans (by simp)
          dsimp [GC]; omega
        have hGQ_le : (n - C.card + 1) + GQ.m < N := by
          have : (Finset.univ \ G.internalE C).card ≤ G.m := (Finset.card_le_univ _).trans (by simp)
          dsimp [GQ]; omega
        rcases ih (C.card + GC.m) hGC_le C.card GC le_rfl hGC_tnw with
          ⟨TC1, TC2, hTC_disj, hTC1_c, hTC2_c, hTC1_conn, hTC2_conn⟩
        rcases ih ((n - C.card + 1) + GQ.m) hGQ_le (n - C.card + 1) GQ le_rfl hGQ_tnw with
          ⟨TQ1, TQ2, hTQ_disj, hTQ1_c, hTQ2_c, hTQ1_conn, hTQ2_conn⟩
        exact tnw_contract_glue G hTNW.1 C hC2 hCn eC eRest eEC eEO GC rfl q rfl GQ rfl
          TC1 TC2 hTC_disj hTC1_c hTC2_c hTC1_conn hTC2_conn
          TQ1 TQ2 hTQ_disj (by omega) (by omega) hTQ1_conn hTQ2_conn
      -- Case 1: some edge can be deleted while preserving TNW
      by_cases hdel : ∃ e₀ : Fin G.m,
          let eD : Fin (G.m - 1) ≃ {e : Fin G.m // e ≠ e₀} :=
            (Fintype.equivFinOfCardEq (by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
          ({ m := G.m - 1, src := fun i => G.src (eD i).1, dst := fun i => G.dst (eD i).1 } : MGraph n).SatisfiesTNW
      · rcases hdel with ⟨e₀, hG'⟩
        let eD : Fin (G.m - 1) ≃ {e : Fin G.m // e ≠ e₀} :=
          (Fintype.equivFinOfCardEq (by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
        let G' : MGraph n :=
          { m := G.m - 1, src := fun i => G.src (eD i).1, dst := fun i => G.dst (eD i).1 }
        have hpos : 0 < G.m := Fin.pos e₀
        have hlt : n + G'.m < N := by dsimp [G']; omega
        rcases ih (n + G'.m) hlt n G' le_rfl hG' with ⟨T₁', T₂', hdisj, hc1, hc2, hconn1, hconn2⟩
        let lift : Finset (Fin G'.m) → Finset (Fin G.m) := fun T => T.image (fun i => (eD i).1)
        have hinj : Function.Injective (fun i => (eD i).1) := Subtype.val_injective.comp eD.injective
        have hlift_conn : ∀ T, G'.IsSpanConn T → G.IsSpanConn (lift T) := by
          intro T hT u v
          induction hT u v with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih' =>
            rcases hstep with ⟨i, hi, hp⟩
            exact ih'.tail ⟨(eD i).1, Finset.mem_image_of_mem _ hi, hp⟩
        refine ⟨lift T₁', lift T₂', ?_, ?_, ?_, hlift_conn T₁' hconn1, hlift_conn T₂' hconn2⟩
        · rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_image.mp he1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨b, hb, hab⟩
          exact Finset.disjoint_left.mp hdisj ha (hinj hab ▸ hb)
        · rw [Finset.card_image_of_injective _ hinj, hc1]
        · rw [Finset.card_image_of_injective _ hinj, hc2]
      · push Not at hdel
        have hm_ge := tnw_edges_ge G hTNW
        -- Case 2: G.m > 2 * (n - 1)
        by_cases hgt : 2 * (n - 1) < G.m
        · let e₀ : Fin G.m := ⟨0, by omega⟩
          let eD : Fin (G.m - 1) ≃ {e : Fin G.m // e ≠ e₀} :=
            (Fintype.equivFinOfCardEq (by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
          let G' : MGraph n :=
            { m := G.m - 1, src := fun i => G.src (eD i).1, dst := fun i => G.dst (eD i).1 }
          have hG'L : G'.Loopless := fun i => hTNW.1 (eD i).1
          have hfail : ¬ ∀ f : Fin n → ℕ, 2 * ((Finset.univ.image f).card - 1) ≤ (G'.crossE f).card := by
            intro hall; exact hdel e₀ ⟨hG'L, hall⟩
          push Not at hfail
          rcases hfail with ⟨f₀, hf₀⟩
          have hcr_diff : (G.crossE f₀).card ≤ (G'.crossE f₀).card + 1 := by
            have h1 : ((G.crossE f₀).erase e₀).card = (G'.crossE f₀).card := by
              refine Finset.card_bij (fun e he => eD.symm ⟨e, (Finset.mem_erase.mp he).1⟩) ?_ ?_ ?_
              · intro e he
                have he' := (Finset.mem_erase.mp he).2
                simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
                simpa [G'] using he'
              · intro a _ b _ hab
                exact congrArg Subtype.val (eD.symm.injective hab)
              · intro i hi
                refine ⟨(eD i).1, Finset.mem_erase.mpr ⟨(eD i).2, ?_⟩, by simp⟩
                simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                simpa [G'] using hi
            have h2 := Finset.card_erase_le (s := G.crossE f₀) (a := e₀)
            by_cases hm0 : e₀ ∈ G.crossE f₀
            · have := Finset.card_erase_of_mem hm0; omega
            · rw [Finset.erase_eq_of_notMem hm0] at h1; omega
          have hG_ge := hTNW.2 f₀
          have htight : (G.crossE f₀).card = 2 * ((Finset.univ.image f₀).card - 1) := by omega
          have him_ge2 : 2 ≤ (Finset.univ.image f₀).card := by omega
          have him_ltn : (Finset.univ.image f₀).card < n := by
            by_contra hge
            push Not at hge
            have hle : (Finset.univ.image f₀).card ≤ n :=
              Finset.card_image_le.trans (by simp)
            have heq : (Finset.univ.image f₀).card = n := le_antisymm hle hge
            have hinj : Function.Injective f₀ := by
              have h1 : (Finset.univ.image f₀).card = (Finset.univ : Finset (Fin n)).card := by
                simpa using heq
              intro a b hab
              by_contra hne
              have : (Finset.univ.image f₀).card ≤ ((Finset.univ : Finset (Fin n)).erase b).card := by
                have hsub : Finset.univ.image f₀ ⊆ ((Finset.univ : Finset (Fin n)).erase b).image f₀ := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
                  by_cases hxb : x = b
                  · subst hxb; exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩, hab⟩
                  · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩, rfl⟩
                exact (Finset.card_le_card hsub).trans Finset.card_image_le
              simp at this
              omega
            have hcr_all : G.crossE f₀ = Finset.univ := by
              ext e; simp [crossE, hinj.ne (hTNW.1 e)]
            rw [hcr_all, Finset.card_univ, Fintype.card_fin] at htight
            omega
          -- By pigeonhole, some fiber of f₀ has size ≥ 2
          have hexC : ∃ c₀ ∈ Finset.univ.image f₀, 2 ≤ (Finset.univ.filter (fun v => f₀ v = c₀)).card := by
            by_contra hall
            push Not at hall
            have hsum : ∑ c ∈ Finset.univ.image f₀, (Finset.univ.filter (fun v => f₀ v = c)).card = n := by
              rw [← Finset.card_biUnion]
              · have : (Finset.univ.image f₀).biUnion (fun c => Finset.univ.filter (fun v => f₀ v = c)) = Finset.univ := by
                  ext v; simp
                rw [this, Finset.card_univ, Fintype.card_fin]
              · intro a _ b _ hab
                rw [Function.onFun, Finset.disjoint_left]
                intro v hv1 hv2
                exact hab ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
            have hle : ∑ c ∈ Finset.univ.image f₀, (Finset.univ.filter (fun v => f₀ v = c)).card ≤
                ∑ _c ∈ Finset.univ.image f₀, 1 := Finset.sum_le_sum (fun c hc => Nat.lt_succ_iff.mp (hall c hc))
            simp at hle
            omega
          rcases hexC with ⟨c₀, _, hC2⟩
          have hCn : (Finset.univ.filter (fun v => f₀ v = c₀)).card < n := by
            by_contra hge; push Not at hge
            have hall : Finset.univ.filter (fun v => f₀ v = c₀) = Finset.univ :=
              Finset.eq_univ_of_card _ (le_antisymm ((Finset.card_le_univ _).trans (by simp)) hge |> fun h => by simpa using h)
            have him1 : (Finset.univ.image f₀).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun a ha b hb => ?_
              rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
              rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
              have hx : x ∈ Finset.univ.filter (fun v => f₀ v = c₀) := by rw [hall]; exact Finset.mem_univ x
              have hy : y ∈ Finset.univ.filter (fun v => f₀ v = c₀) := by rw [hall]; exact Finset.mem_univ y
              exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
            omega
          exact h_tight_split f₀ c₀ htight hC2 hCn
        -- Case 3: G.m = 2 * (n - 1)
        · have hm_eq : G.m = 2 * (n - 1) := by omega
          -- Subcase 3a: tight proper subset S with 2 ≤ S.card < n
          by_cases hsub : ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card < n ∧
              (G.internalE S).card = 2 * (S.card - 1)
          · rcases hsub with ⟨S, hS2, hSn, hSint⟩
            let f₀ : Fin n → ℕ := fun v => if v ∈ S then 0 else v.val + 1
            have hCeq : Finset.univ.filter (fun v => f₀ v = 0) = S := by
              ext v; by_cases hv : v ∈ S <;> simp [f₀, hv]
            have hcard : (Finset.univ.image f₀).card = n - S.card + 1 := by
              have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
              have him : Finset.univ.image f₀ = insert 0 ((Finset.univ \ S).image (fun v : Fin n => v.val + 1)) := by
                ext y
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff]
                constructor
                · rintro ⟨v, rfl⟩
                  by_cases hv : v ∈ S
                  · left; simp [f₀, hv]
                  · right; exact ⟨v, hv, by simp [f₀, hv]⟩
                · rintro (rfl | ⟨v, hv, rfl⟩)
                  · rcases hSne with ⟨s, hs⟩; exact ⟨s, by simp [f₀, hs]⟩
                  · exact ⟨v, by simp [f₀, hv]⟩
              rw [him, Finset.card_insert_of_notMem]
              · rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by omega)),
                    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
              · simp
            have hcr_eq : G.crossE f₀ = Finset.univ \ G.internalE S := by
              ext e
              simp only [crossE, internalE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
              by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.dst e ∈ S
              · simp [f₀, h1, h2]
              · simp [f₀, h1, h2]
              · simp [f₀, h1, h2]
              · simp only [f₀, h1, h2, ↓reduceIte, false_and, not_false_eq_true, iff_true]
                intro h; exact hTNW.1 e (Fin.ext (by omega))
            have htight : (G.crossE f₀).card = 2 * ((Finset.univ.image f₀).card - 1) := by
              have hsd : (Finset.univ \ G.internalE S).card = G.m - (G.internalE S).card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
              rw [hcr_eq, hsd, hSint, hcard]
              omega
            rw [← hCeq] at hS2 hSn
            exact h_tight_split f₀ 0 htight hS2 hSn
          -- Subcase 3b: strict inequality on every proper subset of size ≥ 2
          · push Not at hsub
            have hstrict : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card < n →
                (G.internalE S).card < 2 * (S.card - 1) := by
              intro S hS2 hSn
              have hle := tnw_internal_le G hTNW hm_eq S (Finset.card_pos.mp (by omega))
              have hne := hsub S hS2 hSn
              omega
            -- Minimum degree is 2 or 3
            have hhand := handshake_loopless G hTNW.1
            have hexv : ∃ v : Fin n, (G.inc v).card ≤ 3 := by
              by_contra hall; push Not at hall
              have hge : 4 * n ≤ ∑ v : Fin n, (G.inc v).card := by
                calc 4 * n = ∑ _v : Fin n, 4 := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin, mul_comm]
                  _ ≤ ∑ v : Fin n, (G.inc v).card := Finset.sum_le_sum (fun v _ => hall v)
              omega
            rcases hexv with ⟨v, hvle3⟩
            have hvge2 : 2 ≤ (G.inc v).card := by
              let f : Fin n → ℕ := fun w => if w = v then 0 else 1
              have h := hTNW.2 f
              have him : (Finset.univ.image f).card = 2 := by
                have hexw : ∃ w : Fin n, w ≠ v := by
                  by_cases hv0 : v = ⟨0, by omega⟩
                  · exact ⟨⟨1, by omega⟩, by rw [hv0]; intro h; exact absurd (congrArg Fin.val h) (by norm_num)⟩
                  · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
                rcases hexw with ⟨w, hwv⟩
                have : Finset.univ.image f = {0, 1} := by
                  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨x, rfl⟩; by_cases hxv : x = v <;> simp [f, hxv]
                  · rintro (rfl | rfl)
                    · exact ⟨v, by simp [f]⟩
                    · exact ⟨w, by simp [f, hwv]⟩
                rw [this]; decide
              have hcr : G.crossE f = G.inc v := by
                ext e; rw [mem_inc_iff]; simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases h1 : G.src e = v <;> by_cases h2 : G.dst e = v <;> simp [f, h1, h2]
              rw [him, hcr] at h; omega
            -- Equivalence for vertices != v and edges not in G.inc v
            have hV'_card : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            let eV : Fin (n - 1) ≃ {w : Fin n // w ≠ v} := (Fintype.equivFinOfCardEq hV'_card).symm
            have hE'_card : Fintype.card {e : Fin G.m // e ∉ G.inc v} = G.m - (G.inc v).card := by
              rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
            let eE : Fin (G.m - (G.inc v).card) ≃ {e : Fin G.m // e ∉ G.inc v} :=
              (Fintype.equivFinOfCardEq hE'_card).symm
            have hE_ne_v : ∀ i : Fin (G.m - (G.inc v).card),
                G.src (eE i).1 ≠ v ∧ G.dst (eE i).1 ≠ v := by
              intro i
              have hnot := (eE i).2
              rw [mem_inc_iff_loopless G hTNW.1] at hnot
              push Not at hnot
              exact hnot
            by_cases hdeg2 : (G.inc v).card = 2
            · -- Degree 2 vertex v: delete v, recurse, add e1 to T1 and e2 to T2
              rcases Finset.card_eq_two.mp hdeg2 with ⟨e₁, e₂, he12, hinc_eq⟩
              let G' : MGraph (n - 1) :=
                { m := G.m - (G.inc v).card
                  src := fun i => eV.symm ⟨G.src (eE i).1, (hE_ne_v i).1⟩
                  dst := fun i => eV.symm ⟨G.dst (eE i).1, (hE_ne_v i).2⟩ }
              have hG'_tnw : G'.SatisfiesTNW := by
                refine ⟨fun i heq => hTNW.1 (eE i).1 (congrArg Subtype.val (eV.symm.injective heq)), fun f' => ?_⟩
                let M := (Finset.univ.image f').sup id + 1
                let f : Fin n → ℕ := fun w => if hw : w = v then M else f' (eV.symm ⟨w, hw⟩)
                have hM : ∀ x, f' x < M := fun x =>
                  Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem f' (Finset.mem_univ x)))
                have him : (Finset.univ.image f).card = (Finset.univ.image f').card + 1 := by
                  have hU : Finset.univ.image f = insert M (Finset.univ.image f') := by
                    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
                    constructor
                    · rintro ⟨w, rfl⟩
                      by_cases hw : w = v
                      · left; simp [f, hw]
                      · right; exact ⟨eV.symm ⟨w, hw⟩, by simp [f, hw]⟩
                    · rintro (rfl | ⟨x, rfl⟩)
                      · exact ⟨v, by simp [f]⟩
                      · exact ⟨(eV x).1, by simp [f, (eV x).2]⟩
                  rw [hU, Finset.card_insert_of_notMem]
                  intro hmem
                  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
                  have := hM x; omega
                have hcr : (G.crossE f).card = (G'.crossE f').card + 2 := by
                  have hU : G.crossE f = G.inc v ∪ (G'.crossE f').image (fun i => (eE i).1) := by
                    ext e
                    simp only [crossE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
                    by_cases hev : e ∈ G.inc v
                    · simp only [hev, true_or, iff_true]
                      rw [mem_inc_iff_loopless G hTNW.1] at hev
                      rcases hev with hs | hd
                      · have hd : G.dst e ≠ v := by rw [← hs]; exact (hTNW.1 e).symm
                        simp only [f, hs, hd, dif_pos, dif_neg, not_false_eq_true]
                        have := hM (eV.symm ⟨G.dst e, hd⟩); omega
                      · have hs : G.src e ≠ v := by rw [← hd]; exact hTNW.1 e
                        simp only [f, hs, hd, dif_pos, dif_neg, not_false_eq_true]
                        have := hM (eV.symm ⟨G.src e, hs⟩); omega
                    · simp only [hev, false_or]
                      have hne := (mem_inc_iff_loopless G hTNW.1 v e).not.mp hev
                      push Not at hne
                      constructor
                      · intro hfe
                        refine ⟨eE.symm ⟨e, hev⟩, ?_, by simp⟩
                        simpa [G', f, hne.1, hne.2] using hfe
                      · rintro ⟨i, hi, rfl⟩
                        simpa [G', f, hne.1, hne.2] using hi
                  have hdisj : Disjoint (G.inc v) ((G'.crossE f').image (fun i => (eE i).1)) := by
                    rw [Finset.disjoint_left]
                    intro e he1 he2
                    rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
                    exact (eE i).2 he1
                  rw [hU, Finset.card_union_of_disjoint hdisj,
                      Finset.card_image_of_injective _ (fun a b hab => eE.injective (Subtype.ext hab))]
                  omega
                have hG := hTNW.2 f
                rw [him, hcr] at hG
                have hpos : 1 ≤ (Finset.univ.image f').card :=
                  Finset.card_pos.mpr ⟨f' ⟨0, by omega⟩, Finset.mem_image_of_mem f' (Finset.mem_univ _)⟩
                omega
              have hlt : (n - 1) + G'.m < N := by dsimp [G']; omega
              rcases ih ((n - 1) + G'.m) hlt (n - 1) G' le_rfl hG'_tnw with
                ⟨T₁', T₂', hdisj', hc1', hc2', hconn1', hconn2'⟩
              let lift : Finset (Fin G'.m) → Finset (Fin G.m) := fun T => T.image (fun i => (eE i).1)
              have hinj : Function.Injective (fun i => (eE i).1) := Subtype.val_injective.comp eE.injective
              have hnot_inc : ∀ T (e : Fin G.m), e ∈ G.inc v → e ∉ lift T := by
                intro T e hev hl
                rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
                exact (eE i).2 hev
              have he1_inc : e₁ ∈ G.inc v := by rw [hinc_eq]; simp
              have he2_inc : e₂ ∈ G.inc v := by rw [hinc_eq]; simp
              have hconn_add : ∀ T (e : Fin G.m), G'.IsSpanConn T → e ∈ G.inc v →
                  G.IsSpanConn (insert e (lift T)) := by
                intro T e hT hev
                have hreach_rest : ∀ a b : Fin n, a ≠ v → b ≠ v →
                    Relation.ReflTransGen (G.EdgeAdj (insert e (lift T))) a b := by
                  intro a b ha hb
                  have hr := hT (eV.symm ⟨a, ha⟩) (eV.symm ⟨b, hb⟩)
                  suffices ∀ x y : Fin (n - 1), Relation.ReflTransGen (G'.EdgeAdj T) x y →
                      Relation.ReflTransGen (G.EdgeAdj (insert e (lift T))) (eV x).1 (eV y).1 by
                    simpa using this (eV.symm ⟨a, ha⟩) (eV.symm ⟨b, hb⟩) hr
                  intro x y hxy
                  induction hxy with
                  | refl => exact Relation.ReflTransGen.refl
                  | tail _ hstep ih' =>
                    rcases hstep with ⟨i, hi, hp⟩
                    refine ih'.tail ⟨(eE i).1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), ?_⟩
                    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left
                      exact ⟨by simpa [G'] using congrArg (fun z => (eV z).1) h1,
                             by simpa [G'] using congrArg (fun z => (eV z).1) h2⟩
                    · right
                      exact ⟨by simpa [G'] using congrArg (fun z => (eV z).1) h1,
                             by simpa [G'] using congrArg (fun z => (eV z).1) h2⟩
                have hve : ∃ u : Fin n, u ≠ v ∧ G.EdgeAdj (insert e (lift T)) v u ∧ G.EdgeAdj (insert e (lift T)) u v := by
                  rw [mem_inc_iff_loopless G hTNW.1] at hev
                  rcases hev with hs | hd
                  · exact ⟨G.dst e, by rw [← hs]; exact (hTNW.1 e).symm,
                      ⟨e, Finset.mem_insert_self _ _, Or.inl ⟨hs, rfl⟩⟩,
                      ⟨e, Finset.mem_insert_self _ _, Or.inr ⟨hs, rfl⟩⟩⟩
                  · exact ⟨G.src e, by rw [← hd]; exact hTNW.1 e,
                      ⟨e, Finset.mem_insert_self _ _, Or.inr ⟨rfl, hd⟩⟩,
                      ⟨e, Finset.mem_insert_self _ _, Or.inl ⟨rfl, hd⟩⟩⟩
                rcases hve with ⟨u, huv, hvu, huv'⟩
                intro a b
                by_cases ha : a = v <;> by_cases hb : b = v
                · subst ha hb; exact Relation.ReflTransGen.refl
                · subst ha; exact Relation.ReflTransGen.head hvu (hreach_rest u b huv hb)
                · subst hb; exact (hreach_rest a u ha huv).tail huv'
                · exact hreach_rest a b ha hb
              refine ⟨insert e₁ (lift T₁'), insert e₂ (lift T₂'), ?_, ?_, ?_,
                hconn_add T₁' e₁ hconn1' he1_inc, hconn_add T₂' e₂ hconn2' he2_inc⟩
              · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
                refine ⟨by simp [he12, hnot_inc T₂' e₁ he1_inc], hnot_inc T₁' e₂ he2_inc, ?_⟩
                rw [Finset.disjoint_left]
                intro e h1 h2
                rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
                exact Finset.disjoint_left.mp hdisj' ha (hinj hab ▸ hb)
              · rw [Finset.card_insert_of_notMem (hnot_inc T₁' e₁ he1_inc),
                    Finset.card_image_of_injective _ hinj, hc1']; omega
              · rw [Finset.card_insert_of_notMem (hnot_inc T₂' e₂ he2_inc),
                    Finset.card_image_of_injective _ hinj, hc2']; omega
            · -- Degree 3 vertex v: delete v and add edge e* = (u1, u2)
              have hdeg3 : (G.inc v).card = 3 := by omega
              rcases Finset.card_eq_three.mp hdeg3 with ⟨e₁, e₂, e₃, he12, he13, he23, hinc_eq⟩
              have hn3 : 3 ≤ n := by
                by_contra hlt3; push Not at hlt3
                have hle : (G.inc v).card ≤ G.m := (Finset.card_le_univ _).trans (by simp)
                omega
              let other : Fin G.m → Fin n := fun e => if G.src e = v then G.dst e else G.src e
              have hother_ne : ∀ e ∈ G.inc v, other e ≠ v := by
                intro e he
                rw [mem_inc_iff_loopless G hTNW.1] at he
                dsimp [other]
                by_cases hs : G.src e = v
                · rw [if_pos hs, ← hs]; exact (hTNW.1 e).symm
                · rw [if_neg hs]; exact hs
              have hother_adj : ∀ e ∈ G.inc v,
                  (G.src e = v ∧ G.dst e = other e) ∨ (G.src e = other e ∧ G.dst e = v) := by
                intro e he
                rw [mem_inc_iff_loopless G hTNW.1] at he
                dsimp [other]
                by_cases hs : G.src e = v
                · left; exact ⟨hs, by rw [if_pos hs]⟩
                · right; exact ⟨by rw [if_neg hs], he.resolve_left hs⟩
              have he1_inc : e₁ ∈ G.inc v := by rw [hinc_eq]; simp
              have he2_inc : e₂ ∈ G.inc v := by rw [hinc_eq]; simp
              have he3_inc : e₃ ∈ G.inc v := by rw [hinc_eq]; simp
              let u₁ := other e₁
              let u₂ := other e₂
              let u₃ := other e₃
              have hu1v : u₁ ≠ v := hother_ne e₁ he1_inc
              have hu2v : u₂ ≠ v := hother_ne e₂ he2_inc
              have hu3v : u₃ ≠ v := hother_ne e₃ he3_inc
              have hu12 : u₁ ≠ u₂ := by
                intro heq
                let S : Finset (Fin n) := {v, u₁}
                have hS2 : S.card = 2 := Finset.card_pair hu1v.symm
                have h1in : e₁ ∈ G.internalE S := by
                  simp only [internalE, Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_singleton]
                  rcases hother_adj e₁ he1_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, u₁]
                have h2in : e₂ ∈ G.internalE S := by
                  simp only [internalE, Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_singleton]
                  rcases hother_adj e₂ he2_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, u₂, ← heq]
                have hge2 : 2 ≤ (G.internalE S).card := by
                  have hsub : ({e₁, e₂} : Finset (Fin G.m)) ⊆ G.internalE S := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl; exact h1in; exact h2in
                  calc 2 = ({e₁, e₂} : Finset (Fin G.m)).card := (Finset.card_pair he12).symm
                    _ ≤ (G.internalE S).card := Finset.card_le_card hsub
                have hlt := hstrict S (by omega) (by omega)
                omega
              let m₀ := G.m - (G.inc v).card
              let G' : MGraph (n - 1) :=
                { m := m₀ + 1
                  src := Fin.lastCases (eV.symm ⟨u₁, hu1v⟩) (fun i => eV.symm ⟨G.src (eE i).1, (hE_ne_v i).1⟩)
                  dst := Fin.lastCases (eV.symm ⟨u₂, hu2v⟩) (fun i => eV.symm ⟨G.dst (eE i).1, (hE_ne_v i).2⟩) }
              have hG'm : G'.m = 2 * ((n - 1) - 1) := by dsimp [G', m₀]; omega
              have hG'_L : G'.Loopless := by
                intro e
                refine Fin.lastCases ?_ ?_ e
                · simp only [G', Fin.lastCases_last]
                  intro heq; exact hu12 (congrArg Subtype.val (eV.symm.injective heq))
                · intro i
                  simp only [G', Fin.lastCases_castSucc]
                  intro heq; exact hTNW.1 (eE i).1 (congrArg Subtype.val (eV.symm.injective heq))
              have hG'_int : ∀ S' : Finset (Fin (n - 1)), S'.Nonempty →
                  (G'.internalE S').card ≤ 2 * (S'.card - 1) := by
                intro S' hS'ne
                by_cases hS'1 : S'.card = 1
                · rcases Finset.card_eq_one.mp hS'1 with ⟨x, rfl⟩
                  have hemp : G'.internalE {x} = ∅ := by
                    ext e; simp only [internalE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                    rintro ⟨h1, h2⟩; exact hG'_L e (h1.trans h2.symm)
                  rw [hemp]; simp
                · have hS'2 : 2 ≤ S'.card := by
                    have := Finset.card_pos.mpr hS'ne; omega
                  let S : Finset (Fin n) := S'.image (fun x => (eV x).1)
                  have hScard : S.card = S'.card :=
                    Finset.card_image_of_injective _ (Subtype.val_injective.comp eV.injective)
                  have hvnotS : v ∉ S := by
                    intro hvS
                    rcases Finset.mem_image.mp hvS with ⟨x, _, hx⟩
                    exact (eV x).2 hx
                  have hSn : S.card < n := by
                    have hsub : S ⊆ Finset.univ.erase v := by
                      intro w hw; exact Finset.mem_erase.mpr ⟨fun h => hvnotS (h ▸ hw), Finset.mem_univ w⟩
                    have := Finset.card_le_card hsub
                    simp at this; omega
                  have hG_strict := hstrict S (by omega) hSn
                  have hle : (G'.internalE S').card ≤ (G.internalE S).card + 1 := by
                    have hcard_er : ((G'.internalE S').erase (Fin.last m₀)).card ≤ (G.internalE S).card := by
                      refine Finset.card_le_card_of_injOn
                        (fun e => if h : e.val < m₀ then (eE ⟨e.val, h⟩).1 else e₁) ?_ ?_
                      · intro e he
                        have hne := (Finset.mem_erase.mp he).1
                        have hlt : e.val < m₀ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp e.isLt) (fun h => hne (Fin.ext h))
                        dsimp only; rw [dif_pos hlt]
                        have hin := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
                        have heq : e = (⟨e.val, hlt⟩ : Fin m₀).castSucc := Fin.ext rfl
                        rw [heq] at hin
                        simp only [G', Fin.lastCases_castSucc] at hin
                        simp only [Finset.mem_coe, internalE, Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
                        exact ⟨⟨_, hin.1, by simp⟩, ⟨_, hin.2, by simp⟩⟩
                      · intro a ha b hb hab
                        have hna := (Finset.mem_erase.mp ha).1
                        have hnb := (Finset.mem_erase.mp hb).1
                        have hla : a.val < m₀ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => hna (Fin.ext h))
                        have hlb : b.val < m₀ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt) (fun h => hnb (Fin.ext h))
                        dsimp only at hab; rw [dif_pos hla, dif_pos hlb] at hab
                        have h3 := eE.injective (Subtype.ext hab)
                        exact Fin.ext (congrArg (fun z : Fin (G.m - (G.inc v).card) => z.val) h3)
                    by_cases hlast : Fin.last m₀ ∈ G'.internalE S'
                    · have := Finset.card_erase_of_mem hlast; omega
                    · rw [Finset.erase_eq_of_notMem hlast] at hcard_er; omega
                  omega
              have hG'_tnw : G'.SatisfiesTNW := by
                refine ⟨hG'_L, fun f' => ?_⟩
                let R := Finset.univ.image f'
                have hpart : G'.m = (G'.crossE f').card + ∑ c ∈ R, (G'.internalE (Finset.univ.filter (fun x => f' x = c))).card := by
                  have hU : Finset.univ = G'.crossE f' ∪ R.biUnion (fun c => G'.internalE (Finset.univ.filter (fun x => f' x = c))) := by
                    ext e
                    simp only [Finset.mem_univ, Finset.mem_union, crossE, internalE, Finset.mem_filter,
                      Finset.mem_biUnion, true_and, true_iff]
                    by_cases heq : f' (G'.src e) = f' (G'.dst e)
                    · right; exact ⟨f' (G'.src e), Finset.mem_image_of_mem f' (Finset.mem_univ _), rfl, heq.symm⟩
                    · left; exact heq
                  have hdisj1 : Disjoint (G'.crossE f') (R.biUnion (fun c => G'.internalE (Finset.univ.filter (fun x => f' x = c)))) := by
                    rw [Finset.disjoint_left]
                    intro e h1 h2
                    rcases Finset.mem_biUnion.mp h2 with ⟨c, _, hc⟩
                    have h1' := (Finset.mem_filter.mp h1).2
                    have hc' := (Finset.mem_filter.mp hc).2
                    exact h1' ((Finset.mem_filter.mp hc'.1).2.trans (Finset.mem_filter.mp hc'.2).2.symm)
                  have hdisj2 : Set.PairwiseDisjoint (R : Set ℕ) (fun c => G'.internalE (Finset.univ.filter (fun x => f' x = c))) := by
                    intro a _ b _ hab
                    rw [Function.onFun, Finset.disjoint_left]
                    intro e ha hb
                    have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2.1).2
                    have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2.1).2
                    exact hab (ha'.symm.trans hb')
                  have hc := congrArg Finset.card hU
                  rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj1,
                      Finset.card_biUnion hdisj2] at hc
                  exact hc
                have hsum_le : ∑ c ∈ R, (G'.internalE (Finset.univ.filter (fun x => f' x = c))).card ≤
                    ∑ c ∈ R, 2 * ((Finset.univ.filter (fun x => f' x = c)).card - 1) := by
                  refine Finset.sum_le_sum fun c hc => ?_
                  rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
                  exact hG'_int _ ⟨x, by simp⟩
                have hsum_fib : ∑ c ∈ R, (Finset.univ.filter (fun x => f' x = c)).card = n - 1 := by
                  rw [← Finset.card_biUnion]
                  · have : R.biUnion (fun c => Finset.univ.filter (fun x => f' x = c)) = Finset.univ := by
                      ext x; simp [R]
                    rw [this, Finset.card_univ, Fintype.card_fin]
                  · intro a _ b _ hab
                    rw [Function.onFun, Finset.disjoint_left]
                    intro x ha hb
                    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
                have hsum_sub : ∑ c ∈ R, 2 * ((Finset.univ.filter (fun x => f' x = c)).card - 1) + 2 * R.card =
                    2 * (n - 1) := by
                  have h1 : ∀ c ∈ R, 2 * ((Finset.univ.filter (fun x => f' x = c)).card - 1) + 2 =
                      2 * (Finset.univ.filter (fun x => f' x = c)).card := by
                    intro c hc
                    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
                    have hpos : 1 ≤ (Finset.univ.filter (fun y => f' y = f' x)).card :=
                      Finset.card_pos.mpr ⟨x, by simp⟩
                    omega
                  have h2 : ∑ c ∈ R, (2 * ((Finset.univ.filter (fun x => f' x = c)).card - 1) + 2) =
                      ∑ c ∈ R, 2 * (Finset.univ.filter (fun x => f' x = c)).card :=
                    Finset.sum_congr rfl h1
                  rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), mul_comm R.card 2] at h2
                  conv_rhs at h2 => rw [← Finset.mul_sum, hsum_fib]
                  exact h2
                have hRpos : 1 ≤ R.card :=
                  Finset.card_pos.mpr ⟨f' ⟨0, by omega⟩, Finset.mem_image_of_mem f' (Finset.mem_univ _)⟩
                dsimp [R] at hpart hsum_le hsum_sub hRpos
                omega
              have hlt : (n - 1) + G'.m < N := by dsimp [G', m₀]; omega
              rcases ih ((n - 1) + G'.m) hlt (n - 1) G' le_rfl hG'_tnw with
                ⟨T₁', T₂', hdisj', hc1', hc2', hconn1', hconn2'⟩
              -- e* = Fin.last m₀ lies in T₁' or T₂'
              have hmem_last : Fin.last m₀ ∈ T₁' ∨ Fin.last m₀ ∈ T₂' := by
                have hU : T₁' ∪ T₂' = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [Finset.card_union_of_disjoint hdisj', hc1', hc2', Fintype.card_fin]
                  omega
                have : Fin.last m₀ ∈ T₁' ∪ T₂' := by rw [hU]; exact Finset.mem_univ _
                exact Finset.mem_union.mp this
              rcases hmem_last with h1 | h2
              · exact tnw_deg3_glue G hn3 v e₁ e₂ e₃ he12 he13 he23 he1_inc he2_inc he3_inc
                  u₁ u₂ u₃ hu1v hu2v hu3v (hother_adj e₁ he1_inc) (hother_adj e₂ he2_inc)
                  (hother_adj e₃ he3_inc) eV m₀ eE hE_ne_v T₁' T₂' hdisj' hc1' hc2' h1 hconn1' hconn2'
              · exact tnw_deg3_glue G hn3 v e₁ e₂ e₃ he12 he13 he23 he1_inc he2_inc he3_inc
                  u₁ u₂ u₃ hu1v hu2v hu3v (hother_adj e₁ he1_inc) (hother_adj e₂ he2_inc)
                  (hother_adj e₃ he3_inc) eV m₀ eE hE_ne_v T₂' T₁' hdisj'.symm hc2' hc1' h2 hconn2' hconn1'

/-! ## Section 3: 2-Edge-Cut Reduction for Nowhere-Zero `Z2 x Z2`-Flows -/

lemma normalize_fourFlow (G : MGraph n) {F₁ F₂ : Finset (Fin G.m)}
    (h1 : G.IsZ2Flow F₁) (h2 : G.IsZ2Flow F₂) (hcov : ∀ e, e ∈ F₁ ∨ e ∈ F₂) (e₀ : Fin G.m) :
    ∃ F₁' F₂' : Finset (Fin G.m),
      G.IsZ2Flow F₁' ∧ G.IsZ2Flow F₂' ∧ (∀ e, e ∈ F₁' ∨ e ∈ F₂') ∧ e₀ ∈ F₁' ∧ e₀ ∉ F₂' := by
  by_cases h1e : e₀ ∈ F₁ <;> by_cases h2e : e₀ ∈ F₂
  · refine ⟨F₁, symmDiff F₁ F₂, h1, isZ2Flow_symmDiff G h1 h2, fun e => ?_, h1e, ?_⟩
    · by_cases he1 : e ∈ F₁
      · exact Or.inl he1
      · right
        rw [Finset.mem_symmDiff]
        exact Or.inr ⟨(hcov e).resolve_left he1, he1⟩
    · rw [Finset.mem_symmDiff]; tauto
  · exact ⟨F₁, F₂, h1, h2, hcov, h1e, h2e⟩
  · exact ⟨F₂, F₁, h2, h1, fun e => (hcov e).symm, h2e, h1e⟩
  · exfalso; rcases hcov e₀ with h | h <;> contradiction


lemma cut_pair_card {α : Type*} [DecidableEq α] (e₁ e₂ : α) (he12 : e₁ ≠ e₂) (S : Finset α)
    (P Q : Prop) [Decidable P] [Decidable Q]
    (h1 : e₁ ∈ S ↔ P) (h2 : e₂ ∈ S ↔ Q) :
    (({e₁, e₂} : Finset α) ∩ S).card = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hEq : ({e₁, e₂} : Finset α) ∩ S = {e₁, e₂} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, h1.mpr hP⟩; exact ⟨Or.inr rfl, h2.mpr hQ⟩⟩
    rw [hEq, Finset.card_pair he12, if_pos hP, if_pos hQ]
  · have hEq : ({e₁, e₂} : Finset α) ∩ S = {e₁} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hy⟩ => by rcases h with rfl | rfl; rfl; exact absurd (h2.mp hy) hQ,
             fun h => by subst h; exact ⟨Or.inl rfl, h1.mpr hP⟩⟩
    rw [hEq, Finset.card_singleton, if_pos hP, if_neg hQ]
  · have hEq : ({e₁, e₂} : Finset α) ∩ S = {e₂} := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hy⟩ => by rcases h with rfl | rfl; exact absurd (h1.mp hy) hP; rfl,
             fun h => by subst h; exact ⟨Or.inr rfl, h2.mpr hQ⟩⟩
    rw [hEq, Finset.card_singleton, if_neg hP, if_pos hQ]
  · have hEq : ({e₁, e₂} : Finset α) ∩ S = ∅ := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hy⟩
      · exact hP (h1.mp hy)
      · exact hQ (h2.mp hy)
    rw [hEq, Finset.card_empty, if_neg hP, if_neg hQ]

lemma erase_parity_add_two {α : Type*} [DecidableEq α] (FX I' : Finset α) (a : α)
    (haFX : a ∈ FX) (P Q : Prop) [Decidable P] [Decidable Q]
    (hEv : Even (FX ∩ I').card) (hlast : a ∈ I' ↔ P ≠ Q) :
    Even (((FX.erase a) ∩ I').card + ((if P then 1 else 0) + (if Q then 1 else 0))) := by
  have hEr : ((FX.erase a) ∩ I').card + (if P ≠ Q then 1 else 0) = (FX ∩ I').card := by
    by_cases hlw : P ≠ Q
    · rw [if_pos hlw]
      have hmem : a ∈ FX ∩ I' := Finset.mem_inter.mpr ⟨haFX, hlast.mpr hlw⟩
      have hEq : FX.erase a ∩ I' = (FX ∩ I').erase a := by
        ext y; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hEq]
      exact Finset.card_erase_add_one hmem
    · rw [if_neg hlw, add_zero]
      congr 1; ext y; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun hy => hlw (hlast.mp (hy ▸ h2)), h1⟩, h2⟩⟩
  have hEv' := Nat.even_iff.mp hEv
  rw [Nat.even_iff]
  by_cases hP : P <;> by_cases hQ : Q
  · rw [if_neg (by simp [hP, hQ])] at hEr; simp only [hP, hQ, ↓reduceIte] at hEr ⊢; omega
  · rw [if_pos (by simp [hP, hQ])] at hEr; simp only [hP, hQ, ↓reduceIte] at hEr ⊢; omega
  · rw [if_pos (by simp [hP, hQ])] at hEr; simp only [hP, hQ, ↓reduceIte] at hEr ⊢; omega
  · rw [if_neg (by simp [hP, hQ])] at hEr; simp only [hP, hQ, ↓reduceIte] at hEr ⊢; omega

lemma splitSide_lift_parity {n : ℕ} (G0 : MGraph n) (hG0_L : G0.Loopless)
    (e₁ e₂ : Fin G0.m) (he12 : e₁ ≠ e₂)
    (X : Finset (Fin n)) (eVX : Fin X.card ≃ {v : Fin n // v ∈ X})
    (eEX : Fin (G0.internalE X).card ≃ {e : Fin G0.m // e ∈ G0.internalE X})
    (x₁ x₂ : Fin n) (hx1 : x₁ ∈ X) (hx2 : x₂ ∈ X)
    (he1x : (G0.src e₁ = x₁ ∧ G0.dst e₁ ∉ X) ∨ (G0.dst e₁ = x₁ ∧ G0.src e₁ ∉ X))
    (he2x : (G0.src e₂ = x₂ ∧ G0.dst e₂ ∉ X) ∨ (G0.dst e₂ = x₂ ∧ G0.src e₂ ∉ X))
    (FX : Finset (Fin ((G0.internalE X).card + 1))) (Fother : Finset (Fin G0.m))
    (hFother_disj : ∀ e ∈ Fother, G0.src e ∉ X ∧ G0.dst e ∉ X)
    (includeCut : Bool)
    (hmatch : (Fin.last (G0.internalE X).card ∈ FX) ↔ includeCut = true)
    (hFXflow : ({ m := (G0.internalE X).card + 1
                  src := Fin.lastCases (eVX.symm ⟨x₁, hx1⟩) (fun i => eVX.symm ⟨G0.src (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.1⟩)
                  dst := Fin.lastCases (eVX.symm ⟨x₂, hx2⟩) (fun i => eVX.symm ⟨G0.dst (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.2⟩) } : MGraph X.card).IsZ2Flow FX) :
    let liftX := (Finset.univ.filter (fun i : Fin (G0.internalE X).card => i.castSucc ∈ FX)).image (fun i => (eEX i).1)
    let F := liftX ∪ Fother ∪ (if includeCut then {e₁, e₂} else ∅)
    ∀ w ∈ X, Even (F ∩ G0.inc w).card := by
  intro liftX F w hw
  let QX : MGraph X.card :=
    { m := (G0.internalE X).card + 1
      src := Fin.lastCases (eVX.symm ⟨x₁, hx1⟩) (fun i => eVX.symm ⟨G0.src (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.1⟩)
      dst := Fin.lastCases (eVX.symm ⟨x₂, hx2⟩) (fun i => eVX.symm ⟨G0.dst (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.2⟩) }
  let w' := eVX.symm ⟨w, hw⟩
  have hOther : Fother ∩ G0.inc w = ∅ := by
    ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    rintro ⟨he1, he2⟩
    have hne := hFother_disj e he1
    rw [mem_inc_iff_loopless G0 hG0_L] at he2
    rcases he2 with rfl | rfl; exact hne.1 hw; exact hne.2 hw
  have he1_not_int : e₁ ∉ liftX := by
    intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have h1 := (Finset.mem_filter.mp (eEX i).2).2
    rw [hi] at h1; rcases he1x with ⟨_, hn⟩ | ⟨_, hn⟩; exact hn h1.2; exact hn h1.1
  have he2_not_int : e₂ ∉ liftX := by
    intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have h1 := (Finset.mem_filter.mp (eEX i).2).2
    rw [hi] at h1; rcases he2x with ⟨_, hn⟩ | ⟨_, hn⟩; exact hn h1.2; exact hn h1.1
  let I : Finset (Fin ((G0.internalE X).card + 1)) := QX.inc w'
  have hint_eq : (liftX ∩ G0.inc w).card = ((FX.erase (Fin.last (G0.internalE X).card)) ∩ I).card := by
    refine Finset.card_bij (fun e he => (eEX.symm ⟨e, ?_⟩).castSucc) ?_ ?_ ?_
    · rcases Finset.mem_image.mp (Finset.mem_inter.mp he).1 with ⟨i, _, rfl⟩; exact (eEX i).2
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨hL, hI⟩
      rcases Finset.mem_image.mp hL with ⟨i, hi, rfl⟩
      have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, by simpa using hi'⟩, ?_⟩
      dsimp only [I]
      rw [mem_inc_iff] at hI ⊢
      dsimp only [QX]
      simp only [Fin.lastCases_castSucc]
      have hiff : ∀ (z : Fin n) (hz : z ∈ X), eVX.symm ⟨z, hz⟩ = w' ↔ z = w := fun z hz =>
        ⟨fun h => congrArg Subtype.val (eVX.symm.injective h), fun h => by subst h; rfl⟩
      simpa [hiff] using hI
    · intro a _ b _ hab
      exact congrArg Subtype.val (eEX.symm.injective (Fin.castSucc_injective _ hab))
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨heFX, heI⟩
      have hne := (Finset.mem_erase.mp heFX).1
      have hlt : e.val < (G0.internalE X).card :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp e.isLt) (fun h => hne (Fin.ext h))
      let idx : Fin (G0.internalE X).card := ⟨e.val, hlt⟩
      have heq : e = idx.castSucc := Fin.ext rfl
      rw [heq] at heFX heI
      refine ⟨(eEX idx).1, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp [idx]⟩
      · exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase heFX⟩, rfl⟩
      · dsimp only [I] at heI
        rw [mem_inc_iff] at heI ⊢
        dsimp only [QX] at heI
        simp only [Fin.lastCases_castSucc] at heI
        have hiff : ∀ (z : Fin n) (hz : z ∈ X), eVX.symm ⟨z, hz⟩ = w' ↔ z = w := fun z hz =>
          ⟨fun h => congrArg Subtype.val (eVX.symm.injective h), fun h => by subst h; rfl⟩
        simpa [hiff] using heI
  have hFeq : F ∩ G0.inc w = (liftX ∩ G0.inc w) ∪ ((if includeCut then ({e₁, e₂} : Finset (Fin G0.m)) else ∅) ∩ G0.inc w) := by
    ext e; simp only [F, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(h1 | h2) | h3, hi⟩
      · exact Or.inl ⟨h1, hi⟩
      · exfalso; have : e ∈ Fother ∩ G0.inc w := Finset.mem_inter.mpr ⟨h2, hi⟩
        rw [hOther] at this; exact Finset.notMem_empty e this
      · exact Or.inr ⟨h3, hi⟩
    · rintro (⟨h1, hi⟩ | ⟨h3, hi⟩)
      · exact ⟨Or.inl (Or.inl h1), hi⟩
      · exact ⟨Or.inr h3, hi⟩
  have hdisjCut : Disjoint (liftX ∩ G0.inc w) ((if includeCut then ({e₁, e₂} : Finset (Fin G0.m)) else ∅) ∩ G0.inc w) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    cases includeCut
    · simp at h2
    · simp only [↓reduceIte, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2.1 with rfl | rfl
      · exact he1_not_int (Finset.mem_inter.mp h1).1
      · exact he2_not_int (Finset.mem_inter.mp h1).1
  rw [hFeq, Finset.card_union_of_disjoint hdisjCut, hint_eq]
  have hQX : Even (FX ∩ I).card := hFXflow w'
  cases includeCut
  · have hnotL : Fin.last (G0.internalE X).card ∉ FX := by rw [hmatch]; decide
    rw [Finset.erase_eq_of_notMem hnotL]
    simpa using hQX
  · have hinL : Fin.last (G0.internalE X).card ∈ FX := hmatch.mpr rfl
    have he1_w : e₁ ∈ G0.inc w ↔ w = x₁ := by
      rw [mem_inc_iff_loopless G0 hG0_L]
      rcases he1x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · rintro (hs | hd); exact hs.symm.trans h1; exfalso; exact h2 (hd ▸ hw)
        · rintro rfl; exact Or.inl h1
      · constructor
        · rintro (hs | hd); exfalso; exact h2 (hs ▸ hw); exact hd.symm.trans h1
        · rintro rfl; exact Or.inr h1
    have he2_w : e₂ ∈ G0.inc w ↔ w = x₂ := by
      rw [mem_inc_iff_loopless G0 hG0_L]
      rcases he2x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · rintro (hs | hd); exact hs.symm.trans h1; exfalso; exact h2 (hd ▸ hw)
        · rintro rfl; exact Or.inl h1
      · constructor
        · rintro (hs | hd); exfalso; exact h2 (hs ▸ hw); exact hd.symm.trans h1
        · rintro rfl; exact Or.inr h1
    have hlast_w : Fin.last (G0.internalE X).card ∈ I ↔ (w = x₁) ≠ (w = x₂) := by
      dsimp only [I]
      rw [mem_inc_iff]
      dsimp only [QX]
      rw [Fin.lastCases_last, Fin.lastCases_last]
      have h1 : eVX.symm ⟨x₁, hx1⟩ = w' ↔ w = x₁ :=
        ⟨fun h => (congrArg Subtype.val (eVX.symm.injective h)).symm, fun h => by subst h; rfl⟩
      have h2 : eVX.symm ⟨x₂, hx2⟩ = w' ↔ w = x₂ :=
        ⟨fun h => (congrArg Subtype.val (eVX.symm.injective h)).symm, fun h => by subst h; rfl⟩
      rw [ne_eq, ne_eq, h1, h2]
      have hprop : ∀ P Q : Prop, (P ∧ ¬ Q) ∨ (¬ P ∧ Q) ↔ P ≠ Q := fun P Q => by
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      exact hprop (w = x₁) (w = x₂)
    have hcut_card := cut_pair_card e₁ e₂ he12 (G0.inc w) (w = x₁) (w = x₂) he1_w he2_w
    simp only [↓reduceIte]
    rw [hcut_card]
    exact erase_parity_add_two FX I (Fin.last (G0.internalE X).card) hinL (w = x₁) (w = x₂) hQX hlast_w

theorem exists_nz_fourFlow :
    ∀ (n : ℕ) (G : MGraph n), G.No13Cut →
      ∃ F₁ F₂ : Finset (Fin G.m),
        G.IsZ2Flow F₁ ∧ G.IsZ2Flow F₂ ∧ ∀ e, e ∈ F₁ ∨ e ∈ F₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hNo13
    by_cases hn : n ≤ 1
    · refine ⟨Finset.univ, ∅, fun v => ?_, isZ2Flow_empty G, fun e => Or.inl (Finset.mem_univ e)⟩
      have hemp : G.inc v = ∅ := by
        ext e; simp only [mem_inc_iff, Finset.notMem_empty, iff_false]
        have h1 : G.src e = v := Fin.ext (by omega)
        have h2 : G.dst e = v := Fin.ext (by omega)
        simp [h1, h2]
      simp [hemp]
    · push Not at hn
      -- Strip loops first
      let nonLoops := Finset.univ.filter (fun e : Fin G.m => G.src e ≠ G.dst e)
      let eNL : Fin nonLoops.card ≃ {e : Fin G.m // e ∈ nonLoops} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe nonLoops)).symm
      let G0 : MGraph n :=
        { m := nonLoops.card, src := fun i => G.src (eNL i).1, dst := fun i => G.dst (eNL i).1 }
      have hG0_L : G0.Loopless := fun i => (Finset.mem_filter.mp (eNL i).2).2
      have hG0_cut : ∀ S : Finset (Fin n), (G0.cut S).card = (G.cut S).card := by
        intro S
        refine Finset.card_bij (fun i _ => (eNL i).1) ?_ ?_ ?_
        · intro i hi; simp only [mem_cut_iff] at hi ⊢; exact hi
        · intro a _ b _ hab; exact eNL.injective (Subtype.ext hab)
        · intro e he
          have hne : G.src e ≠ G.dst e := by
            intro h; exact (mem_cut_iff G S e).mp he (by simp [h])
          have hmem : e ∈ nonLoops := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
          refine ⟨eNL.symm ⟨e, hmem⟩, ?_, by simp⟩
          simp only [mem_cut_iff] at he ⊢; simpa [G0] using he
      have hG0_no13 : G0.No13Cut := fun S hne hnu => by
        rw [hG0_cut S]; exact hNo13 S hne hnu
      -- Reduce to solving G0
      suffices ∃ F₁ F₂ : Finset (Fin G0.m), G0.IsZ2Flow F₁ ∧ G0.IsZ2Flow F₂ ∧ ∀ i, i ∈ F₁ ∨ i ∈ F₂ by
        rcases this with ⟨F₁, F₂, hF1, hF2, hcov⟩
        let lift : Finset (Fin G0.m) → Finset (Fin G.m) := fun F => F.image (fun i => (eNL i).1)
        let loops := Finset.univ.filter (fun e : Fin G.m => G.src e = G.dst e)
        have hlift_inc : ∀ F v, (lift F ∩ G.inc v).card = (F ∩ G0.inc v).card := by
          intro F v
          refine Finset.card_bij (fun e he => eNL.symm ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, by
            intro h; have := (mem_inc_iff G v e).mp (Finset.mem_inter.mp he).2; rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 (h.symm.trans h1)
            · exact h1 (h.trans h2)⟩⟩) ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_inter.mp he with ⟨hF, hI⟩
            rcases Finset.mem_image.mp hF with ⟨i, hi, rfl⟩
            refine Finset.mem_inter.mpr ⟨by simpa using hi, ?_⟩
            simp only [inc, mem_cut_iff] at hI ⊢; simpa [G0] using hI
          · intro a _ b _ hab; exact congrArg Subtype.val (eNL.symm.injective hab)
          · intro i hi
            rcases Finset.mem_inter.mp hi with ⟨hiF, hiI⟩
            refine ⟨(eNL i).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hiF, ?_⟩, by simp⟩
            simp only [inc, mem_cut_iff] at hiI ⊢; exact hiI
        have hloops_disj : ∀ v, Disjoint loops (G.inc v) := by
          intro v; rw [Finset.disjoint_left]; intro e he1 he2
          have h := (Finset.mem_filter.mp he1).2
          rcases (mem_inc_iff G v e).mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (h.symm.trans h1)
          · exact h1 (h.trans h2)
        refine ⟨lift F₁ ∪ loops, lift F₂, fun v => ?_, fun v => ?_, fun e => ?_⟩
        · have hEq : (lift F₁ ∪ loops) ∩ G.inc v = lift F₁ ∩ G.inc v := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hi⟩; exact ⟨h1, hi⟩; exact absurd hi (Finset.disjoint_left.mp (hloops_disj v) h2)
            · rintro ⟨h1, hi⟩; exact ⟨Or.inl h1, hi⟩
          rw [hEq, hlift_inc]; exact hF1 v
        · rw [hlift_inc]; exact hF2 v
        · by_cases hne : G.src e = G.dst e
          · left; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
          · have hmem : e ∈ nonLoops := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
            rcases hcov (eNL.symm ⟨e, hmem⟩) with h1 | h2
            · left; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h1, by simp⟩)
            · right; exact Finset.mem_image.mpr ⟨_, h2, by simp⟩
      -- Now solve loopless G0
      by_cases h4 : G0.Is4EdgeConn
      · have hTNW := is4EdgeConn_satisfiesTNW G0 hG0_L h4
        rcases tnw_two_trees (n + G0.m) n G0 le_rfl hTNW with ⟨T₁, T₂, hdisj, _, _, h1, h2⟩
        exact jaeger_fourFlow G0 hG0_L hdisj h1 h2
      · -- G0 has a 2-edge-cut A
        unfold Is4EdgeConn at h4; push Not at h4
        rcases h4 with ⟨A, hAne, hAnu, hAlt4⟩
        have hA2 : (G0.cut A).card = 2 := by
          have ⟨hge2, hne3⟩ := hG0_no13 A hAne hAnu
          omega
        rcases Finset.card_eq_two.mp hA2 with ⟨e₁, e₂, he12, hcutA_eq⟩
        let B := Aᶜ
        have hBne : B.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hAnu
          ext v; simp only [Finset.mem_univ, iff_true]
          by_contra hv; have : v ∈ B := Finset.mem_compl.mpr hv; rw [h] at this; exact Finset.notMem_empty v this
        have hA_lt : A.card < n := by
          have hsum := Finset.card_add_card_compl A
          have hBp : 0 < Aᶜ.card := Finset.card_pos.mpr hBne
          rw [Fintype.card_fin] at hsum; omega
        have hB_lt : B.card < n := by
          have hsum := Finset.card_add_card_compl A
          have hAp := Finset.card_pos.mpr hAne
          rw [Fintype.card_fin] at hsum; dsimp [B]; omega
        -- Extract endpoints of e₁, e₂ in A and B
        let inA : Fin G0.m → Fin n := fun e => if G0.src e ∈ A then G0.src e else G0.dst e
        let inB : Fin G0.m → Fin n := fun e => if G0.src e ∈ A then G0.dst e else G0.src e
        have hAB_ends : ∀ e ∈ G0.cut A, inA e ∈ A ∧ inB e ∈ B ∧
            ((G0.src e = inA e ∧ G0.dst e = inB e) ∨ (G0.src e = inB e ∧ G0.dst e = inA e)) := by
          intro e he
          rw [mem_cut_iff] at he
          dsimp [inA, inB, B]
          by_cases hs : G0.src e ∈ A
          · have hd : G0.dst e ∉ A := fun h => he (by simp [hs, h])
            exact ⟨by simp [hs], Finset.mem_compl.mpr (by simp [hs, hd]), Or.inl ⟨by simp [hs], by simp [hs]⟩⟩
          · have hd : G0.dst e ∈ A := by by_contra h; exact he (by simp [hs, h])
            exact ⟨by simp [hs, hd], Finset.mem_compl.mpr (by simp [hs]), Or.inr ⟨by simp [hs], by simp [hs]⟩⟩
        have he1_cut : e₁ ∈ G0.cut A := by rw [hcutA_eq]; simp
        have he2_cut : e₂ ∈ G0.cut A := by rw [hcutA_eq]; simp
        rcases hAB_ends e₁ he1_cut with ⟨hu1A, hv1B, he1_ends⟩
        rcases hAB_ends e₂ he2_cut with ⟨hu2A, hv2B, he2_ends⟩
        let u₁ := inA e₁; let v₁ := inB e₁
        let u₂ := inA e₂; let v₂ := inB e₂
        -- Build Q_A on A with edges E(A) ⊔ {e_A = (u₁, u₂)} and Q_B on B with edges E(B) ⊔ {e_B = (v₁, v₂)}
        let eVA : Fin A.card ≃ {v : Fin n // v ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
        let eVB : Fin B.card ≃ {v : Fin n // v ∈ B} := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
        let eEA : Fin (G0.internalE A).card ≃ {e : Fin G0.m // e ∈ G0.internalE A} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        let eEB : Fin (G0.internalE B).card ≃ {e : Fin G0.m // e ∈ G0.internalE B} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        let mA := (G0.internalE A).card
        let mB := (G0.internalE B).card
        let QA : MGraph A.card :=
          { m := mA + 1
            src := Fin.lastCases (eVA.symm ⟨u₁, hu1A⟩) (fun i => eVA.symm ⟨G0.src (eEA i).1, (Finset.mem_filter.mp (eEA i).2).2.1⟩)
            dst := Fin.lastCases (eVA.symm ⟨u₂, hu2A⟩) (fun i => eVA.symm ⟨G0.dst (eEA i).1, (Finset.mem_filter.mp (eEA i).2).2.2⟩) }
        let QB : MGraph B.card :=
          { m := mB + 1
            src := Fin.lastCases (eVB.symm ⟨v₁, hv1B⟩) (fun i => eVB.symm ⟨G0.src (eEB i).1, (Finset.mem_filter.mp (eEB i).2).2.1⟩)
            dst := Fin.lastCases (eVB.symm ⟨v₂, hv2B⟩) (fun i => eVB.symm ⟨G0.dst (eEB i).1, (Finset.mem_filter.mp (eEB i).2).2.2⟩) }
        -- Helper to verify No13Cut for QA (and symmetrically QB)
        have hside_no13 : ∀ (X : Finset (Fin n)) (eVX : Fin X.card ≃ {v : Fin n // v ∈ X})
            (eEX : Fin (G0.internalE X).card ≃ {e : Fin G0.m // e ∈ G0.internalE X})
            (x₁ x₂ : Fin n) (hx1 : x₁ ∈ X) (hx2 : x₂ ∈ X)
            (hXcut : G0.cut X = {e₁, e₂})
            (he1x : (G0.src e₁ = x₁ ∧ G0.dst e₁ ∉ X) ∨ (G0.dst e₁ = x₁ ∧ G0.src e₁ ∉ X))
            (he2x : (G0.src e₂ = x₂ ∧ G0.dst e₂ ∉ X) ∨ (G0.dst e₂ = x₂ ∧ G0.src e₂ ∉ X)),
            ({ m := (G0.internalE X).card + 1
               src := Fin.lastCases (eVX.symm ⟨x₁, hx1⟩) (fun i => eVX.symm ⟨G0.src (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.1⟩)
               dst := Fin.lastCases (eVX.symm ⟨x₂, hx2⟩) (fun i => eVX.symm ⟨G0.dst (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.2⟩) } : MGraph X.card).No13Cut := by
          intro X eVX eEX x₁ x₂ hx1 hx2 hXcut he1x he2x
          let QX : MGraph X.card :=
            { m := (G0.internalE X).card + 1
              src := Fin.lastCases (eVX.symm ⟨x₁, hx1⟩) (fun i => eVX.symm ⟨G0.src (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.1⟩)
              dst := Fin.lastCases (eVX.symm ⟨x₂, hx2⟩) (fun i => eVX.symm ⟨G0.dst (eEX i).1, (Finset.mem_filter.mp (eEX i).2).2.2⟩) }
          have hcut_eq_orig : ∀ S' : Finset (Fin X.card),
              let S := S'.image (fun i => (eVX i).1)
              ¬ (x₁ ∈ S ∧ x₂ ∈ S) →
              (QX.cut S').card = (G0.cut S).card := by
            intro S' S hnotboth
            have hSsubX : S ⊆ X := by
              intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact (eVX i).2
            have he1_cross : e₁ ∈ G0.cut S ↔ x₁ ∈ S := by
              rw [mem_cut_iff]
              rcases he1x with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hnot : G0.dst e₁ ∉ S := fun h => h2 (hSsubX h)
                simp [h1, hnot]
              · have hnot : G0.src e₁ ∉ S := fun h => h2 (hSsubX h)
                simp [h1, hnot]
            have he2_cross : e₂ ∈ G0.cut S ↔ x₂ ∈ S := by
              rw [mem_cut_iff]
              rcases he2x with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hnot : G0.dst e₂ ∉ S := fun h => h2 (hSsubX h)
                simp [h1, hnot]
              · have hnot : G0.src e₂ ∉ S := fun h => h2 (hSsubX h)
                simp [h1, hnot]
            have he_cross_in : ∀ i : Fin (G0.internalE X).card,
                i.castSucc ∈ QX.cut S' ↔ (eEX i).1 ∈ G0.cut S := by
              intro i
              rw [mem_cut_iff, mem_cut_iff]
              dsimp only [QX]
              rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
              have hiff : ∀ (w : Fin n) (hw : w ∈ X), eVX.symm ⟨w, hw⟩ ∈ S' ↔ w ∈ S := by
                intro w hw
                simp only [S, Finset.mem_image]
                constructor
                · intro h; exact ⟨eVX.symm ⟨w, hw⟩, h, by simp⟩
                · rintro ⟨j, hj, hjw⟩
                  have : j = eVX.symm ⟨w, hw⟩ := eVX.injective (Subtype.ext (by simpa using hjw))
                  exact this ▸ hj
              rw [hiff, hiff]
            have hlast_cross : Fin.last (G0.internalE X).card ∈ QX.cut S' ↔ (x₁ ∈ S) ≠ (x₂ ∈ S) := by
              rw [mem_cut_iff]
              dsimp only [QX]
              rw [Fin.lastCases_last, Fin.lastCases_last]
              have hiff : ∀ (w : Fin n) (hw : w ∈ X), eVX.symm ⟨w, hw⟩ ∈ S' ↔ w ∈ S := by
                intro w hw
                simp only [S, Finset.mem_image]
                constructor
                · intro h; exact ⟨eVX.symm ⟨w, hw⟩, h, by simp⟩
                · rintro ⟨j, hj, hjw⟩
                  have : j = eVX.symm ⟨w, hw⟩ := eVX.injective (Subtype.ext (by simpa using hjw))
                  exact this ▸ hj
              rw [hiff, hiff]
            -- Split QX.cut S' into castSucc part and Fin.last part
            have hcut_G0_split : ∀ e ∈ G0.cut S, e ∈ G0.internalE X ∨ e = e₁ ∨ e = e₂ := by
              intro e he
              by_cases h1 : G0.src e ∈ X <;> by_cases h2 : G0.dst e ∈ X
              · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩
              · right
                have : e ∈ G0.cut X := (mem_cut_iff G0 X e).mpr (by simp [h1, h2])
                rw [hXcut] at this; simpa using this
              · right
                have : e ∈ G0.cut X := (mem_cut_iff G0 X e).mpr (by simp [h1, h2])
                rw [hXcut] at this; simpa using this
              · exfalso
                have hs : G0.src e ∉ S := fun h => h1 (hSsubX h)
                have hd : G0.dst e ∉ S := fun h => h2 (hSsubX h)
                exact (mem_cut_iff G0 S e).mp he (by simp [hs, hd])
            have he1_not_int : e₁ ∉ G0.internalE X := by
              intro h; have h1 := (Finset.mem_filter.mp h).2
              rcases he1x with ⟨_, hn⟩ | ⟨_, hn⟩; exact hn h1.2; exact hn h1.1
            have he2_not_int : e₂ ∉ G0.internalE X := by
              intro h; have h1 := (Finset.mem_filter.mp h).2
              rcases he2x with ⟨_, hn⟩ | ⟨_, hn⟩; exact hn h1.2; exact hn h1.1
            -- Bijection between QX.cut S' and G0.cut S
            let mapE : Fin ((G0.internalE X).card + 1) → Fin G0.m :=
              Fin.lastCases (if x₁ ∈ S then e₁ else e₂) (fun i => (eEX i).1)
            refine Finset.card_bij (fun e _ => mapE e) ?_ ?_ ?_
            · intro e he
              refine Fin.lastCases ?_ ?_ e he
              · intro hl
                rw [hlast_cross] at hl
                dsimp [mapE]; rw [Fin.lastCases_last]
                by_cases h1 : x₁ ∈ S
                · rw [if_pos h1]; exact he1_cross.mpr h1
                · have h2 : x₂ ∈ S := by by_contra h; exact hl (by simp [h1, h])
                  rw [if_neg h1]; exact he2_cross.mpr h2
              · intro i hi
                dsimp [mapE]; rw [Fin.lastCases_castSucc]
                exact (he_cross_in i).mp hi
            · intro a ha b hb hab
              refine Fin.lastCases ?_ ?_ a ha hab
              · intro haL
                refine Fin.lastCases ?_ ?_ b hb
                · intro _ _; rfl
                · intro j _ hEq
                  exfalso
                  dsimp [mapE] at hEq
                  rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
                  by_cases h1 : x₁ ∈ S
                  · rw [if_pos h1] at hEq; exact he1_not_int (hEq ▸ (eEX j).2)
                  · rw [if_neg h1] at hEq; exact he2_not_int (hEq ▸ (eEX j).2)
              · intro i _
                refine Fin.lastCases ?_ ?_ b hb
                · intro _ hEq
                  exfalso
                  dsimp [mapE] at hEq
                  rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
                  by_cases h1 : x₁ ∈ S
                  · rw [if_pos h1] at hEq; exact he1_not_int (hEq.symm ▸ (eEX i).2)
                  · rw [if_neg h1] at hEq; exact he2_not_int (hEq.symm ▸ (eEX i).2)
                · intro j _ hEq
                  dsimp [mapE] at hEq
                  rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hEq
                  have := eEX.injective (Subtype.ext hEq)
                  rw [this]
            · intro e he
              rcases hcut_G0_split e he with hin | rfl | rfl
              · refine ⟨(eEX.symm ⟨e, hin⟩).castSucc, (he_cross_in _).mpr (by simpa using he), ?_⟩
                dsimp [mapE]; rw [Fin.lastCases_castSucc]; simp
              · have h1 : x₁ ∈ S := he1_cross.mp he
                have h2 : x₂ ∉ S := fun h => hnotboth ⟨h1, h⟩
                refine ⟨Fin.last _, hlast_cross.mpr (by simp [h1, h2]), ?_⟩
                dsimp [mapE]; rw [Fin.lastCases_last, if_pos h1]
              · have h2 : x₂ ∈ S := he2_cross.mp he
                have h1 : x₁ ∉ S := fun h => hnotboth ⟨h, h2⟩
                refine ⟨Fin.last _, hlast_cross.mpr (by simp [h1, h2]), ?_⟩
                dsimp [mapE]; rw [Fin.lastCases_last, if_neg h1]
          intro S' hS'ne hS'nu
          let S := S'.image (fun i => (eVX i).1)
          by_cases hboth : x₁ ∈ S ∧ x₂ ∈ S
          · -- Switch to S'ᶜ, whose image contains neither x₁ nor x₂!
            have hSc_ne : S'ᶜ.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro h; apply hS'nu; ext i; simp only [Finset.mem_univ, iff_true]
              by_contra hi; have : i ∈ S'ᶜ := Finset.mem_compl.mpr hi; rw [h] at this; exact Finset.notMem_empty i this
            let Sc := S'ᶜ.image (fun i => (eVX i).1)
            have hSc_disj : Disjoint S Sc := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              rcases Finset.mem_image.mp hw1 with ⟨i, hi, rfl⟩
              rcases Finset.mem_image.mp hw2 with ⟨j, hj, hij⟩
              have : i = j := eVX.injective (Subtype.ext hij.symm)
              exact (Finset.mem_compl.mp hj) (this ▸ hi)
            have hnotboth : ¬ (x₁ ∈ Sc ∧ x₂ ∈ Sc) := fun h =>
              Finset.disjoint_left.mp hSc_disj hboth.1 h.1
            rw [← cut_compl QX S', hcut_eq_orig S'ᶜ hnotboth]
            have hSc_ne' : Sc.Nonempty := hSc_ne.image _
            have hSc_nu' : Sc ≠ Finset.univ := by
              intro h; rcases hS'ne with ⟨i, hi⟩
              have : (eVX i).1 ∈ Sc := by rw [h]; exact Finset.mem_univ _
              exact Finset.disjoint_left.mp hSc_disj (Finset.mem_image_of_mem _ hi) this
            exact hG0_no13 Sc hSc_ne' hSc_nu'
          · rw [hcut_eq_orig S' hboth]
            have hSne' : S.Nonempty := hS'ne.image _
            have hSnu' : S ≠ Finset.univ := by
              intro h
              have hSc_ne : S'ᶜ.Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro he; apply hS'nu; ext i; simp only [Finset.mem_univ, iff_true]
                by_contra hi; have : i ∈ S'ᶜ := Finset.mem_compl.mpr hi; rw [he] at this; exact Finset.notMem_empty i this
              rcases hSc_ne with ⟨i, hi⟩
              have : (eVX i).1 ∈ S := by rw [h]; exact Finset.mem_univ _
              rcases Finset.mem_image.mp this with ⟨j, hj, hji⟩
              have : j = i := eVX.injective (Subtype.ext hji)
              exact (Finset.mem_compl.mp hi) (this ▸ hj)
            exact hG0_no13 S hSne' hSnu'
        have hQA_no13 : QA.No13Cut := hside_no13 A eVA eEA u₁ u₂ hu1A hu2A hcutA_eq
          (by rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨h1, by rw [h2]; exact Finset.mem_compl.mp hv1B⟩
              · right; exact ⟨h2, by rw [h1]; exact Finset.mem_compl.mp hv1B⟩)
          (by rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨h1, by rw [h2]; exact Finset.mem_compl.mp hv2B⟩
              · right; exact ⟨h2, by rw [h1]; exact Finset.mem_compl.mp hv2B⟩)
        have hQB_no13 : QB.No13Cut := hside_no13 B eVB eEB v₁ v₂ hv1B hv2B
          (by rw [cut_compl G0 A, hcutA_eq])
          (by rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · right; exact ⟨h2, by rw [h1]; simp [B, hu1A]⟩
              · left; exact ⟨h1, by rw [h2]; simp [B, hu1A]⟩)
          (by rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · right; exact ⟨h2, by rw [h1]; simp [B, hu2A]⟩
              · left; exact ⟨h1, by rw [h2]; simp [B, hu2A]⟩)
        rcases ih A.card hA_lt QA hQA_no13 with ⟨FA1, FA2, hFA1, hFA2, hFAcov⟩
        rcases ih B.card hB_lt QB hQB_no13 with ⟨FB1, FB2, hFB1, hFB2, hFBcov⟩
        rcases normalize_fourFlow QA hFA1 hFA2 hFAcov (Fin.last mA) with
          ⟨FA1', FA2', hFA1', hFA2', hFAcov', heA1, heA2⟩
        rcases normalize_fourFlow QB hFB1 hFB2 hFBcov (Fin.last mB) with
          ⟨FB1', FB2', hFB1', hFB2', hFBcov', heB1, heB2⟩
        -- Glue flows back to G0
        let liftA : Finset (Fin QA.m) → Finset (Fin G0.m) := fun F =>
          Finset.univ.filter (fun i : Fin mA => i.castSucc ∈ F) |>.image (fun i => (eEA i).1)
        let liftB : Finset (Fin QB.m) → Finset (Fin G0.m) := fun F =>
          Finset.univ.filter (fun i : Fin mB => i.castSucc ∈ F) |>.image (fun i => (eEB i).1)
        let F₁ := liftA FA1' ∪ liftB FB1' ∪ {e₁, e₂}
        let F₂ := liftA FA2' ∪ liftB FB2'
        have hdisjAB : ∀ F e, e ∈ liftB F → G0.src e ∉ A ∧ G0.dst e ∉ A := by
          intro F e he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          have h1 := (Finset.mem_filter.mp (eEB i).2).2
          exact ⟨Finset.mem_compl.mp h1.1, Finset.mem_compl.mp h1.2⟩
        have hdisjBA : ∀ F e, e ∈ liftA F → G0.src e ∉ B ∧ G0.dst e ∉ B := by
          intro F e he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          have h1 := (Finset.mem_filter.mp (eEA i).2).2
          exact ⟨by simp [B, h1.1], by simp [B, h1.2]⟩
        refine ⟨F₁, F₂, fun w => ?_, fun w => ?_, fun e => ?_⟩
        · by_cases hw : w ∈ A
          · exact splitSide_lift_parity G0 hG0_L e₁ e₂ he12 A eVA eEA u₁ u₂ hu1A hu2A
              (by rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨h1, by rw [h2]; exact Finset.mem_compl.mp hv1B⟩
                  · right; exact ⟨h2, by rw [h1]; exact Finset.mem_compl.mp hv1B⟩)
              (by rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨h1, by rw [h2]; exact Finset.mem_compl.mp hv2B⟩
                  · right; exact ⟨h2, by rw [h1]; exact Finset.mem_compl.mp hv2B⟩)
              FA1' (liftB FB1') (hdisjAB FB1') true ⟨fun _ => rfl, fun _ => heA1⟩ hFA1' w hw
          · have hwB : w ∈ B := Finset.mem_compl.mpr hw
            have hF1_comm : F₁ = liftB FB1' ∪ liftA FA1' ∪ {e₁, e₂} := by
              dsimp [F₁]; rw [Finset.union_comm (liftA FA1')]
            rw [hF1_comm]
            exact splitSide_lift_parity G0 hG0_L e₁ e₂ he12 B eVB eEB v₁ v₂ hv1B hv2B
              (by rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · right; exact ⟨h2, by rw [h1]; simp [B, hu1A]⟩
                  · left; exact ⟨h1, by rw [h2]; simp [B, hu1A]⟩)
              (by rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · right; exact ⟨h2, by rw [h1]; simp [B, hu2A]⟩
                  · left; exact ⟨h1, by rw [h2]; simp [B, hu2A]⟩)
              FB1' (liftA FA1') (hdisjBA FA1') true ⟨fun _ => rfl, fun _ => heB1⟩ hFB1' w hwB
        · by_cases hw : w ∈ A
          · have hF2eq : F₂ = liftA FA2' ∪ liftB FB2' ∪ ∅ := by simp [F₂]
            rw [hF2eq]
            exact splitSide_lift_parity G0 hG0_L e₁ e₂ he12 A eVA eEA u₁ u₂ hu1A hu2A
              (by rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨h1, by rw [h2]; exact Finset.mem_compl.mp hv1B⟩
                  · right; exact ⟨h2, by rw [h1]; exact Finset.mem_compl.mp hv1B⟩)
              (by rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨h1, by rw [h2]; exact Finset.mem_compl.mp hv2B⟩
                  · right; exact ⟨h2, by rw [h1]; exact Finset.mem_compl.mp hv2B⟩)
              FA2' (liftB FB2') (hdisjAB FB2') false ⟨fun h => absurd h heA2, fun h => by cases h⟩ hFA2' w hw
          · have hwB : w ∈ B := Finset.mem_compl.mpr hw
            have hF2eq : F₂ = liftB FB2' ∪ liftA FA2' ∪ ∅ := by
              simp only [F₂, Finset.union_empty]; rw [Finset.union_comm]
            rw [hF2eq]
            exact splitSide_lift_parity G0 hG0_L e₁ e₂ he12 B eVB eEB v₁ v₂ hv1B hv2B
              (by rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · right; exact ⟨h2, by rw [h1]; simp [B, hu1A]⟩
                  · left; exact ⟨h1, by rw [h2]; simp [B, hu1A]⟩)
              (by rcases he2_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · right; exact ⟨h2, by rw [h1]; simp [B, hu2A]⟩
                  · left; exact ⟨h1, by rw [h2]; simp [B, hu2A]⟩)
              FB2' (liftA FA2') (hdisjBA FA2') false ⟨fun h => absurd h heB2, fun h => by cases h⟩ hFB2' w hwB
        · by_cases h1 : G0.src e ∈ A <;> by_cases h2 : G0.dst e ∈ A
          · have hin : e ∈ G0.internalE A := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩
            rcases hFAcov' (eEA.symm ⟨e, hin⟩).castSucc with hA1 | hA2
            · left; exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1⟩, by simp⟩))
            · right; exact Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩, by simp⟩)
          · have hcut : e ∈ G0.cut A := (mem_cut_iff G0 A e).mpr (by simp [h1, h2])
            rw [hcutA_eq] at hcut
            left; exact Finset.mem_union_right _ hcut
          · have hcut : e ∈ G0.cut A := (mem_cut_iff G0 A e).mpr (by simp [h1, h2])
            rw [hcutA_eq] at hcut
            left; exact Finset.mem_union_right _ hcut
          · have hin : e ∈ G0.internalE B := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_compl.mpr h1, Finset.mem_compl.mpr h2⟩
            rcases hFBcov' (eEB.symm ⟨e, hin⟩).castSucc with hB1 | hB2
            · left; exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB1⟩, by simp⟩))
            · right; exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB2⟩, by simp⟩)

end MGraph
end M2PM


namespace M2PM

open Finset
open scoped Classical

/-! ## Section 1: Tutte's 1-Factor Theorem (Lovász 1975) on `SimpleGraph (Fin n)` -/

def HasPM {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, (∀ v, H.Adj v (f v)) ∧ (∀ v, f (f v) = v)

noncomputable def oddCompCount {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  let HS := H.induce {v : Fin n | v ∉ S}
  (Finset.univ.filter (fun c : HS.ConnectedComponent =>
    Odd (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS.connectedComponentMk x = c)).card)).card

lemma exists_invol_on_even_finset {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (A : Finset α), A.card = 2 * k →
      ∃ f : α → α, (∀ x ∈ A, f x ∈ A ∧ f x ≠ x ∧ f (f x) = x) ∧ (∀ x ∉ A, f x = x) := by
  intro k
  induction k with
  | zero =>
    intro A hA
    have hemp : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hemp
    exact ⟨id, by simp, fun _ _ => rfl⟩
  | succ k ih =>
    intro A hA
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases hAne with ⟨a, ha⟩
    have hA1 : (A.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
    rcases hA1 with ⟨b, hb⟩
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
    let A' := (A.erase a).erase b
    have hA'card : A'.card = 2 * k := by
      dsimp [A']
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      omega
    rcases ih A' hA'card with ⟨f', hf'in, hf'out⟩
    let f : α → α := fun x => if x = a then b else if x = b then a else f' x
    have hf'ne : ∀ x ∈ A', f' x ≠ a ∧ f' x ≠ b := by
      intro x hx
      have hfx := (hf'in x hx).1
      exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hfx).2).1 h,
             fun h => (Finset.mem_erase.mp hfx).1 h⟩
    refine ⟨f, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxa : x = a
      · subst hxa; simp [f, hbA, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [f, ha, hab, Ne.symm hab]
        · have hxA' : x ∈ A' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          have ⟨h1, h2, h3⟩ := hf'in x hxA'
          have ⟨hneA, hneB⟩ := hf'ne x hxA'
          have h1A : f' x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)
          simp [f, hxa, hxb, h1A, h2, h3, hneA, hneB]
    · have hxa : x ≠ a := fun h => hx (h ▸ ha)
      have hxb : x ≠ b := fun h => hx (h ▸ hbA)
      have hxA' : x ∉ A' := fun h => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      simp [f, hxa, hxb, hf'out x hxA']

lemma oddCompCount_mono {n : ℕ} {H H' : SimpleGraph (Fin n)} (hle : H ≤ H')
    (S : Finset (Fin n)) : oddCompCount H' S ≤ oddCompCount H S := by
  let HS := H.induce {v : Fin n | v ∉ S}
  let HS' := H'.induce {v : Fin n | v ∉ S}
  have hleS : HS ≤ HS' := fun _ _ hxy => hle hxy
  let mapC : HS.ConnectedComponent → HS'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hleS)
  have hmap_mk : ∀ x : {v : Fin n // v ∉ S},
      mapC (HS.connectedComponentMk x) = HS'.connectedComponentMk x := fun _ => rfl
  let oddH := Finset.univ.filter (fun c : HS.ConnectedComponent =>
    Odd (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS.connectedComponentMk x = c)).card)
  let oddH' := Finset.univ.filter (fun c' : HS'.ConnectedComponent =>
    Odd (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS'.connectedComponentMk x = c')).card)
  have hex : ∀ c' ∈ oddH', ∃ c ∈ oddH, mapC c = c' := by
    intro c' hc'
    have hodd' : Odd (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS'.connectedComponentMk x = c')).card :=
      (Finset.mem_filter.mp hc').2
    let fib := Finset.univ.filter (fun c : HS.ConnectedComponent => mapC c = c')
    have hpart : Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS'.connectedComponentMk x = c') =
        fib.biUnion (fun c => Finset.univ.filter (fun x => HS.connectedComponentMk x = c)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib]
      constructor
      · intro hx; exact ⟨HS.connectedComponentMk x, by rw [hmap_mk]; exact hx, rfl⟩
      · rintro ⟨c, rfl, rfl⟩; exact rfl
    have hdisj : Set.PairwiseDisjoint (fib : Set HS.ConnectedComponent)
        (fun c => Finset.univ.filter (fun x => HS.connectedComponentMk x = c)) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    rw [hpart, Finset.card_biUnion hdisj] at hodd'
    by_contra hall
    push Not at hall
    have heven : Even (∑ c ∈ fib, (Finset.univ.filter (fun x => HS.connectedComponentMk x = c)).card) := by
      refine Finset.even_sum _ fun c hc => ?_
      by_contra hnot
      have ho : Odd (Finset.univ.filter (fun x => HS.connectedComponentMk x = c)).card :=
        Nat.not_even_iff_odd.mp hnot
      exact hall c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ho⟩) (Finset.mem_filter.mp hc).2
    exact Nat.not_even_iff_odd.mpr hodd' heven
  choose pick hpick_mem hpick_map using hex
  change oddH'.card ≤ oddH.card
  rw [← Finset.card_attach (s := oddH')]
  refine Finset.card_le_card_of_injOn (fun x => pick x.1 x.2) ?_ ?_
  · intro x _; exact hpick_mem x.1 x.2
  · intro a _ b _ hab
    dsimp only at hab
    have h1 := hpick_map a.1 a.2
    have h2 := hpick_map b.1 b.2
    rw [hab] at h1
    exact Subtype.ext (h1.symm.trans h2)

lemma oddCompCount_parity {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (oddCompCount H S) % 2 = (n - S.card) % 2 := by
  dsimp only [oddCompCount]
  let HS := H.induce {v : Fin n | v ∉ S}
  have hsum : ∑ c ∈ (Finset.univ : Finset HS.ConnectedComponent),
      (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS.connectedComponentMk x = c)).card =
      n - S.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset {v : Fin n // v ∉ S}))
      (t := (Finset.univ : Finset HS.ConnectedComponent)) (f := HS.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have hfib' : ∑ c ∈ (Finset.univ : Finset HS.ConnectedComponent),
        (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS.connectedComponentMk x = c)).card =
        (Finset.univ : Finset {v : Fin n // v ∉ S}).card := by
      convert hfib.symm
    rw [hfib', Finset.card_univ, Fintype.card_subtype]
    have hcomp : Finset.univ.filter (fun v : Fin n => v ∉ S) = Finset.univ \ S := by ext v; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hmod : ∀ (s : Finset HS.ConnectedComponent) (g : HS.ConnectedComponent → ℕ),
      (∑ c ∈ s, g c) % 2 = (s.filter (fun c => Odd (g c))).card % 2 := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases ho : Odd (g a)
      · rw [if_pos ho, Finset.card_insert_of_notMem (by simp [ha])]
        have h1 : g a % 2 = 1 := Nat.odd_iff.mp ho
        omega
      · rw [if_neg ho]
        have h1 : g a % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
        omega
  have h1 := hmod Finset.univ (fun c => (Finset.univ.filter (fun x : {v : Fin n // v ∉ S} => HS.connectedComponentMk x = c)).card)
  rw [hsum] at h1
  exact h1.symm

lemma walk_nonadj_triple {V : Type*} {K : SimpleGraph V} :
    ∀ (L : ℕ) {u v : V} (p : K.Walk u v), p.length ≤ L → u ≠ v → ¬ K.Adj u v →
      ∃ a b c : V, K.Adj a b ∧ K.Adj b c ∧ a ≠ c ∧ ¬ K.Adj a c := by
  intro L
  induction L with
  | zero =>
    intro u v p hp huv _
    cases p with
    | nil => exact absurd rfl huv
    | cons _ _ => simp at hp
  | succ L ih =>
    intro u v p hp huv hnadj
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ h1 p' =>
      cases p' with
      | nil => exact absurd h1 hnadj
      | @cons _ z _ h2 p'' =>
        by_cases huz_eq : u = z
        · subst huz_eq
          exact ih p'' (by simp at hp ⊢; omega) huv hnadj
        · by_cases huz : K.Adj u z
          · exact ih (SimpleGraph.Walk.cons huz p'') (by simp at hp ⊢; omega) huv hnadj
          · exact ⟨u, w, z, h1, h2, huz_eq, huz⟩

/-- Lovász (1975) alternating-cycle splice: given `a, b, c, d` with `H.Adj a b`, `H.Adj b c`,
    `f₁` a PM of `H + ac` with `f₁ a = c`, and `f₂` a PM of `H + bd` with `f₂ b = d`,
    there exists a PM of `H`. -/
lemma lovasz_splice {n : ℕ} {H : SimpleGraph (Fin n)} {a b c d : Fin n}
    (hab : H.Adj a b) (hbc : H.Adj b c)
    (hnac : ¬ H.Adj a c) (hnbd : ¬ H.Adj b d)
    {f₁ f₂ : Fin n → Fin n}
    (hf1_inv : ∀ x, f₁ (f₁ x) = x) (hf1_ne : ∀ x, f₁ x ≠ x) (hf1_ac : f₁ a = c)
    (hf1_adj : ∀ x, x ≠ a → x ≠ c → H.Adj x (f₁ x))
    (hf2_inv : ∀ x, f₂ (f₂ x) = x) (hf2_ne : ∀ x, f₂ x ≠ x) (hf2_bd : f₂ b = d)
    (hf2_adj : ∀ x, x ≠ b → x ≠ d → H.Adj x (f₂ x)) :
    HasPM H := by
  have hba : b ≠ a := hab.ne.symm
  have hbc_ne : b ≠ c := hbc.ne
  have hac_ne : a ≠ c := by intro h; subst h; exact hf1_ne a hf1_ac
  have hbd_ne : b ≠ d := by intro h; subst h; exact hf2_ne b hf2_bd
  have hf1_c : f₁ c = a := by rw [← hf1_ac, hf1_inv]
  have hf2_d : f₂ d = b := by rw [← hf2_bd, hf2_inv]
  let p₁ : Equiv.Perm (Fin n) := Function.Involutive.toPerm f₁ hf1_inv
  let p₂ : Equiv.Perm (Fin n) := Function.Involutive.toPerm f₂ hf2_inv
  let g : Equiv.Perm (Fin n) := p₁ * p₂
  have hg_apply : ∀ x, g x = f₁ (f₂ x) := fun _ => rfl
  have hginv_apply : ∀ x, g⁻¹ x = f₂ (f₁ x) := by
    intro x
    have h1 : g (f₂ (f₁ x)) = x := by simp [hg_apply, hf2_inv, hf1_inv]
    exact (Equiv.symm_apply_eq g).mpr h1.symm
  -- Find minimal m ≥ 1 with (g ^ m) a = a
  have hex_ord : ∃ k : ℕ, 0 < k ∧ (g ^ k) a = a := by
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => (g ^ i.val) a) hcard with
      ⟨i, j, hij, heq⟩
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · refine ⟨j.val - i.val, by omega, ?_⟩
      have hpow : (g ^ j.val) a = (g ^ i.val) ((g ^ (j.val - i.val)) a) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
      rw [← heq] at hpow
      exact (g ^ i.val).injective hpow.symm
    · have hgt : j.val < i.val := by omega
      refine ⟨i.val - j.val, by omega, ?_⟩
      have hpow : (g ^ i.val) a = (g ^ j.val) ((g ^ (i.val - j.val)) a) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
      rw [heq] at hpow
      exact (g ^ j.val).injective hpow.symm
  let m : ℕ := Nat.find hex_ord
  have hm_pos : 0 < m := (Nat.find_spec hex_ord).1
  have hm_eq : (g ^ m) a = a := (Nat.find_spec hex_ord).2
  have hm_min : ∀ k, 0 < k → k < m → (g ^ k) a ≠ a := fun k hk hlt =>
    fun h => (Nat.find_min hex_ord hlt) ⟨hk, h⟩
  -- Key conjugation identity: f₂ ((g ^ k) x) = (g⁻¹ ^ k) (f₂ x)
  have hf2_conj' : ∀ (k : ℕ) (x : Fin n), f₂ ((g ^ k) x) = (g⁻¹ ^ k) (f₂ x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hg_apply, ← hginv_apply, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  -- Define step : ℕ → Fin n
  let step : ℕ → Fin n := fun k => if k % 2 = 0 then (g ^ (k / 2)) a else f₂ ((g ^ (k / 2)) a)
  have hstep_even : ∀ i, step (2 * i) = (g ^ i) a := by
    intro i; simp [step]
  have hstep_odd : ∀ i, step (2 * i + 1) = f₂ ((g ^ i) a) := by
    intro i
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [step, h1, h2]
  have hstep0 : step 0 = a := by simpa using hstep_even 0
  have hstep_last : step (2 * m - 1) = c := by
    have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [h1, hstep_odd]
    have h2 : f₁ (f₂ ((g ^ (m - 1)) a)) = a := by
      have : f₁ (f₂ ((g ^ (m - 1)) a)) = (g ^ m) a := by
        rw [← hg_apply, ← Equiv.Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
      rw [this, hm_eq]
    have h2' : f₁ (f₂ ((g ^ (m - 1)) a)) = f₁ c := h2.trans hf1_c.symm
    exact (Function.Involutive.toPerm f₁ hf1_inv).injective h2'
  have hf2_step_even : ∀ i, f₂ (step (2 * i)) = step (2 * i + 1) := by
    intro i; rw [hstep_even, hstep_odd]
  have hf2_step_odd : ∀ i, f₂ (step (2 * i + 1)) = step (2 * i) := by
    intro i; rw [hstep_even, hstep_odd, hf2_inv]
  have hf1_step_odd : ∀ i, f₁ (step (2 * i + 1)) = step (2 * (i + 1)) := by
    intro i; rw [hstep_odd, hstep_even, ← hg_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hf1_step_even : ∀ i, f₁ (step (2 * (i + 1))) = step (2 * i + 1) := by
    intro i; rw [← hf1_step_odd i, hf1_inv]
  -- Even-even injectivity
  have hinj_ee : ∀ i j, i < m → j < m → (g ^ i) a = (g ^ j) a → i = j := by
    intro i j hi hj heq
    by_contra hne
    by_cases hlt : i < j
    · have h1 : (g ^ (j - i)) a = a := by
        have hp : (g ^ j) a = (g ^ i) ((g ^ (j - i)) a) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        rw [← heq] at hp
        exact (g ^ i).injective hp.symm
      exact hm_min (j - i) (by omega) (by omega) h1
    · have hgt : j < i := by omega
      have h1 : (g ^ (i - j)) a = a := by
        have hp : (g ^ i) a = (g ^ j) ((g ^ (i - j)) a) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        rw [heq] at hp
        exact (g ^ j).injective hp.symm
      exact hm_min (i - j) (by omega) (by omega) h1
  -- Even-odd disjointness!
  have hdisj_eo : ∀ i j, (g ^ i) a ≠ f₂ ((g ^ j) a) := by
    intro i j heq
    rw [hf2_conj' j a] at heq
    have hf2a : f₂ a = (g ^ (i + j)) a := by
      have h1 := congrArg (g ^ j) heq
      have hL : (g ^ j) ((g ^ i) a) = (g ^ (i + j)) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm j i]
      have hinv : g ^ j * g⁻¹ ^ j = 1 := by
        have hcomm : Commute g g⁻¹ := Commute.inv_right rfl
        rw [← hcomm.mul_pow, mul_inv_cancel, one_pow]
      have hR : (g ^ j) ((g⁻¹ ^ j) (f₂ a)) = f₂ a := by
        rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
      rw [hL, hR] at h1
      exact h1.symm
    let q := (i + j) / 2
    have hinv_l : g⁻¹ ^ q * g ^ q = 1 := by
      have hcomm : Commute g⁻¹ g := Commute.inv_left rfl
      rw [← hcomm.mul_pow, inv_mul_cancel, one_pow]
    by_cases hpar : (i + j) % 2 = 0
    · have h2q : i + j = 2 * q := by omega
      have hfix : f₂ ((g ^ q) a) = (g ^ q) a := by
        rw [hf2_conj' q a, hf2a, h2q, ← Equiv.Perm.mul_apply]
        congr 1
        rw [show 2 * q = q + q by omega, pow_add, ← mul_assoc, hinv_l, one_mul]
      exact hf2_ne ((g ^ q) a) hfix
    · have h2q : i + j = 2 * q + 1 := by omega
      have hval : f₂ ((g ^ q) a) = (g ^ (q + 1)) a := by
        rw [hf2_conj' q a, hf2a, h2q, ← Equiv.Perm.mul_apply]
        congr 1
        rw [show 2 * q + 1 = q + (q + 1) by omega, pow_add, ← mul_assoc, hinv_l, one_mul]
      have hfix : f₁ ((g ^ (q + 1)) a) = (g ^ (q + 1)) a := by
        calc f₁ ((g ^ (q + 1)) a) = f₁ (f₂ ((g ^ q) a)) := by rw [← hval]
          _ = (g ^ (q + 1)) a := by rw [← hg_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact hf1_ne ((g ^ (q + 1)) a) hfix
  -- Full injectivity of step on Fin (2 * m)
  have hstep_inj : Function.Injective (fun k : Fin (2 * m) => step k.val) := by
    intro k₁ k₂ heq
    dsimp only at heq
    by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0
    · have hk1 : k₁.val = 2 * (k₁.val / 2) := by omega
      have hk2 : k₂.val = 2 * (k₂.val / 2) := by omega
      rw [hk1, hk2, hstep_even, hstep_even] at heq
      have := hinj_ee (k₁.val / 2) (k₂.val / 2) (by omega) (by omega) heq
      exact Fin.ext (by omega)
    · exfalso
      have hk1 : k₁.val = 2 * (k₁.val / 2) := by omega
      have hk2 : k₂.val = 2 * (k₂.val / 2) + 1 := by omega
      rw [hk1, hk2, hstep_even, hstep_odd] at heq
      exact hdisj_eo _ _ heq
    · exfalso
      have hk1 : k₁.val = 2 * (k₁.val / 2) + 1 := by omega
      have hk2 : k₂.val = 2 * (k₂.val / 2) := by omega
      rw [hk1, hk2, hstep_odd, hstep_even] at heq
      exact hdisj_eo _ _ heq.symm
    · have hk1 : k₁.val = 2 * (k₁.val / 2) + 1 := by omega
      have hk2 : k₂.val = 2 * (k₂.val / 2) + 1 := by omega
      rw [hk1, hk2, hstep_odd, hstep_odd] at heq
      have h3 := (Function.Involutive.toPerm f₂ hf2_inv).injective heq
      have := hinj_ee (k₁.val / 2) (k₂.val / 2) (by omega) (by omega) h3
      exact Fin.ext (by omega)
  let C : Finset (Fin n) := Finset.univ.image (fun k : Fin (2 * m) => step k.val)
  have haC : a ∈ C := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hstep0⟩
  have hcC : c ∈ C := Finset.mem_image.mpr ⟨⟨2 * m - 1, by omega⟩, Finset.mem_univ _, hstep_last⟩
  have hf1_closed : ∀ x, x ∈ C ↔ f₁ x ∈ C := by
    suffices ∀ x, x ∈ C → f₁ x ∈ C by
      intro x; exact ⟨this x, fun h => by rw [← hf1_inv x]; exact this (f₁ x) h⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    by_cases hpar : k.val % 2 = 0
    · by_cases hk0 : k.val = 0
      · rw [hk0, hstep0, hf1_ac]; exact hcC
      · have h1 : k.val = 2 * (k.val / 2 - 1 + 1) := by omega
        rw [h1, hf1_step_even]
        exact Finset.mem_image.mpr ⟨⟨2 * (k.val / 2 - 1) + 1, by omega⟩, Finset.mem_univ _, rfl⟩
    · by_cases hklast : k.val = 2 * m - 1
      · rw [hklast, hstep_last, hf1_c]; exact haC
      · have h1 : k.val = 2 * (k.val / 2) + 1 := by omega
        rw [h1, hf1_step_odd]
        exact Finset.mem_image.mpr ⟨⟨2 * (k.val / 2 + 1), by omega⟩, Finset.mem_univ _, rfl⟩
  have hf2_closed : ∀ x, x ∈ C ↔ f₂ x ∈ C := by
    suffices ∀ x, x ∈ C → f₂ x ∈ C by
      intro x; exact ⟨this x, fun h => by rw [← hf2_inv x]; exact this (f₂ x) h⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    by_cases hpar : k.val % 2 = 0
    · have h1 : k.val = 2 * (k.val / 2) := by omega
      rw [h1, hf2_step_even]
      exact Finset.mem_image.mpr ⟨⟨2 * (k.val / 2) + 1, by omega⟩, Finset.mem_univ _, rfl⟩
    · have h1 : k.val = 2 * (k.val / 2) + 1 := by omega
      rw [h1, hf2_step_odd]
      exact Finset.mem_image.mpr ⟨⟨2 * (k.val / 2), by omega⟩, Finset.mem_univ _, rfl⟩
  by_cases hbC : b ∈ C
  · -- b = step j for some 0 < j < 2 * m - 1
    rcases Finset.mem_image.mp hbC with ⟨j, _, hjb⟩
    have hj0 : 0 < j.val := by
      by_contra h0
      have : j.val = 0 := by omega
      rw [this, hstep0] at hjb
      exact hba hjb.symm
    have hjlast : j.val < 2 * m - 1 := by
      by_contra hge
      have : j.val = 2 * m - 1 := by omega
      rw [this, hstep_last] at hjb
      exact hbc_ne hjb.symm
    -- Equivalence Fin (2 * m) ≃ {x // x ∈ C}
    let eC : Fin (2 * m) ≃ {x : Fin n // x ∈ C} :=
      Equiv.ofBijective (fun k => ⟨step k.val, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        ⟨fun x y h => hstep_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩
    -- Helper: build PM of H from any involution τ on Fin (2 * m) whose step edges lie in H
    have hfrom_tau : ∀ (τ : Fin (2 * m) → Fin (2 * m)),
        (∀ k, τ (τ k) = k) → (∀ k, H.Adj (step k.val) (step (τ k).val)) → HasPM H := by
      intro τ hτ_inv hτ_adj
      let f : Fin n → Fin n := fun x => if hx : x ∈ C then step (τ (eC.symm ⟨x, hx⟩)).val else f₁ x
      refine ⟨f, fun x => ?_, fun x => ?_⟩
      · by_cases hx : x ∈ C
        · simp only [f, hx, dif_pos]
          have hxe : step (eC.symm ⟨x, hx⟩).val = x := by
            have := congrArg Subtype.val (eC.apply_symm_apply ⟨x, hx⟩); exact this
          conv_lhs => rw [← hxe]
          exact hτ_adj _
        · simp only [f, hx, dif_neg, not_false_eq_true]
          exact hf1_adj x (fun h => hx (h ▸ haC)) (fun h => hx (h ▸ hcC))
      · by_cases hx : x ∈ C
        · simp only [f, hx, dif_pos]
          have hmem : step (τ (eC.symm ⟨x, hx⟩)).val ∈ C :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
          simp only [hmem, dif_pos]
          have hsym : eC.symm ⟨step (τ (eC.symm ⟨x, hx⟩)).val, hmem⟩ = τ (eC.symm ⟨x, hx⟩) :=
            eC.symm_apply_apply _
          rw [hsym, hτ_inv]
          exact congrArg Subtype.val (eC.apply_symm_apply ⟨x, hx⟩)
        · simp only [f, hx, dif_neg, not_false_eq_true]
          have hmem : f₁ x ∉ C := fun h => hx ((hf1_closed x).mpr h)
          simp only [hmem, dif_neg, not_false_eq_true, hf1_inv]
    by_cases hjpar : j.val % 2 = 0
    · -- j = 2 * r: swap j <-> 2*m - 1 (bc), f₂ on < j, f₁ on (j, 2*m - 1)
      let τn : ℕ → ℕ := fun k =>
        if k = j.val then 2 * m - 1
        else if k = 2 * m - 1 then j.val
        else if k < j.val then if k % 2 = 0 then k + 1 else k - 1
        else if k % 2 = 1 then k + 1 else k - 1
      have hτn_lt : ∀ k < 2 * m, τn k < 2 * m := by
        intro k hk; dsimp only [τn]; split_ifs <;> omega
      have hτn_inv : ∀ k < 2 * m, τn (τn k) = k := by
        intro k hk
        by_cases hkj : k = j.val
        · rw [hkj]; dsimp only [τn]; rw [if_pos rfl, if_neg (Ne.symm (Nat.ne_of_lt hjlast)), if_pos rfl]
        · by_cases hkl : k = 2 * m - 1
          · rw [hkl]; dsimp only [τn]; rw [if_neg (Ne.symm (Nat.ne_of_lt hjlast)), if_pos rfl, if_pos rfl]
          · by_cases hklt : k < j.val
            · by_cases hp : k % 2 = 0
              · have h1 : τn k = k + 1 := by simp [τn, hkj, hkl, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
              · have h1 : τn k = k - 1 := by simp [τn, hkj, hkl, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
            · by_cases hp : k % 2 = 1
              · have h1 : τn k = k + 1 := by simp [τn, hkj, hkl, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
              · have h1 : τn k = k - 1 := by simp [τn, hkj, hkl, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      let τ : Fin (2 * m) → Fin (2 * m) := fun k => ⟨τn k.val, hτn_lt k.val k.isLt⟩
      have hτ_inv : ∀ k, τ (τ k) = k := fun k => Fin.ext (hτn_inv k.val k.isLt)
      have hτ_adj : ∀ k : Fin (2 * m), H.Adj (step k.val) (step (τ k).val) := by
        intro k
        have hklt2m : k.val < 2 * m := k.isLt
        have hjlt2m : j.val < 2 * m := j.isLt
        change H.Adj (step k.val) (step (τn k.val))
        by_cases hkj : k.val = j.val
        · have h1 : τn k.val = 2 * m - 1 := by simp [τn, hkj]
          rw [h1, hkj, hjb, hstep_last]; exact hbc
        · by_cases hkl : k.val = 2 * m - 1
          · have h1 : τn k.val = j.val := by simp [τn, hkl]
            rw [h1, hkl, hjb, hstep_last]; exact hbc.symm
          · by_cases hklt : k.val < j.val
            · have hneb : step k.val ≠ b := by
                rw [← hjb]; intro h; exact hkj (congrArg Fin.val (hstep_inj h))
              have hned : step k.val ≠ d := by
                have hd : step (j.val + 1) = d := by
                  have h1 : j.val = 2 * (j.val / 2) := by omega
                  have h2 : j.val + 1 = 2 * (j.val / 2) + 1 := by omega
                  have h3 : step (2 * (j.val / 2) + 1) = f₂ (step (2 * (j.val / 2))) := (hf2_step_even _).symm
                  rw [← h2, ← h1, hjb, hf2_bd] at h3; exact h3
                rw [← hd]; intro h
                have h2 : k = ⟨j.val + 1, by omega⟩ := hstep_inj h
                have hval : k.val = j.val + 1 := congrArg Fin.val h2
                omega
              have hf2eq : step (τn k.val) = f₂ (step k.val) := by
                by_cases hp : k.val % 2 = 0
                · have h1 : τn k.val = k.val + 1 := by simp [τn, hkj, hkl, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2) := by omega
                  have he2 : k.val + 1 = 2 * (k.val / 2) + 1 := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf2_step_even _).symm
                · have h1 : τn k.val = k.val - 1 := by simp [τn, hkj, hkl, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2) + 1 := by omega
                  have he2 : k.val - 1 = 2 * (k.val / 2) := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf2_step_odd _).symm
              rw [hf2eq]; exact hf2_adj _ hneb hned
            · have hnea : step k.val ≠ a := by
                rw [← hstep0]; intro h
                have h2 : k = ⟨0, by omega⟩ := hstep_inj h
                have hval : k.val = 0 := congrArg Fin.val h2
                omega
              have hnec : step k.val ≠ c := by
                rw [← hstep_last]; intro h
                have h2 : k = ⟨2 * m - 1, by omega⟩ := hstep_inj h
                have hval : k.val = 2 * m - 1 := congrArg Fin.val h2
                omega
              have hf1eq : step (τn k.val) = f₁ (step k.val) := by
                by_cases hp : k.val % 2 = 1
                · have h1 : τn k.val = k.val + 1 := by simp [τn, hkj, hkl, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2) + 1 := by omega
                  have he2 : k.val + 1 = 2 * (k.val / 2 + 1) := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf1_step_odd _).symm
                · have h1 : τn k.val = k.val - 1 := by simp [τn, hkj, hkl, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2 - 1 + 1) := by omega
                  have he2 : k.val - 1 = 2 * (k.val / 2 - 1) + 1 := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf1_step_even _).symm
              rw [hf1eq]; exact hf1_adj _ hnea hnec
      exact hfrom_tau τ hτ_inv hτ_adj
    · -- j = 2 * r + 1: swap 0 <-> j (ab), f₁ on (0, j), f₂ on (j, 2*m)
      let τn : ℕ → ℕ := fun k =>
        if k = 0 then j.val
        else if k = j.val then 0
        else if k < j.val then if k % 2 = 1 then k + 1 else k - 1
        else if k % 2 = 0 then k + 1 else k - 1
      have hτn_lt : ∀ k < 2 * m, τn k < 2 * m := by
        intro k hk; dsimp only [τn]; split_ifs <;> omega
      have hτn_inv : ∀ k < 2 * m, τn (τn k) = k := by
        intro k hk
        by_cases hk0 : k = 0
        · rw [hk0]; dsimp only [τn]; rw [if_pos rfl, if_neg (Nat.ne_of_gt hj0), if_pos rfl]
        · by_cases hkj : k = j.val
          · rw [hkj]; dsimp only [τn]; rw [if_neg (Nat.ne_of_gt hj0), if_pos rfl, if_pos rfl]
          · by_cases hklt : k < j.val
            · by_cases hp : k % 2 = 1
              · have h1 : τn k = k + 1 := by simp [τn, hk0, hkj, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
              · have h1 : τn k = k - 1 := by simp [τn, hk0, hkj, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
            · by_cases hp : k % 2 = 0
              · have h1 : τn k = k + 1 := by simp [τn, hk0, hkj, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
              · have h1 : τn k = k - 1 := by simp [τn, hk0, hkj, hklt, hp]
                rw [h1]; dsimp only [τn]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      let τ : Fin (2 * m) → Fin (2 * m) := fun k => ⟨τn k.val, hτn_lt k.val k.isLt⟩
      have hτ_inv : ∀ k, τ (τ k) = k := fun k => Fin.ext (hτn_inv k.val k.isLt)
      have hτ_adj : ∀ k : Fin (2 * m), H.Adj (step k.val) (step (τ k).val) := by
        intro k
        have hklt2m : k.val < 2 * m := k.isLt
        have hjlt2m : j.val < 2 * m := j.isLt
        change H.Adj (step k.val) (step (τn k.val))
        by_cases hk0 : k.val = 0
        · have h1 : τn k.val = j.val := by simp [τn, hk0]
          rw [h1, hk0, hstep0, hjb]; exact hab
        · by_cases hkj : k.val = j.val
          · have h1 : τn k.val = 0 := by simp [τn, hkj]
            rw [h1, hkj, hstep0, hjb]; exact hab.symm
          · by_cases hklt : k.val < j.val
            · have hnea : step k.val ≠ a := by
                rw [← hstep0]; intro h
                have h2 : k = ⟨0, by omega⟩ := hstep_inj h
                exact hk0 (congrArg Fin.val h2)
              have hnec : step k.val ≠ c := by
                rw [← hstep_last]; intro h
                have h2 : k = ⟨2 * m - 1, by omega⟩ := hstep_inj h
                have hval : k.val = 2 * m - 1 := congrArg Fin.val h2
                omega
              have hf1eq : step (τn k.val) = f₁ (step k.val) := by
                by_cases hp : k.val % 2 = 1
                · have h1 : τn k.val = k.val + 1 := by simp [τn, hk0, hkj, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2) + 1 := by omega
                  have he2 : k.val + 1 = 2 * (k.val / 2 + 1) := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf1_step_odd _).symm
                · have h1 : τn k.val = k.val - 1 := by simp [τn, hk0, hkj, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2 - 1 + 1) := by omega
                  have he2 : k.val - 1 = 2 * (k.val / 2 - 1) + 1 := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf1_step_even _).symm
              rw [hf1eq]; exact hf1_adj _ hnea hnec
            · have hneb : step k.val ≠ b := by
                rw [← hjb]; intro h; exact hkj (congrArg Fin.val (hstep_inj h))
              have hned : step k.val ≠ d := by
                have hd : step (j.val - 1) = d := by
                  have h1 : j.val = 2 * (j.val / 2) + 1 := by omega
                  have h2 : j.val - 1 = 2 * (j.val / 2) := by omega
                  have h3 : step (2 * (j.val / 2)) = f₂ (step (2 * (j.val / 2) + 1)) := (hf2_step_odd _).symm
                  rw [← h1, ← h2, hjb, hf2_bd] at h3; exact h3
                rw [← hd]; intro h
                have h2 : k = ⟨j.val - 1, by omega⟩ := hstep_inj h
                have hval : k.val = j.val - 1 := congrArg Fin.val h2
                omega
              have hf2eq : step (τn k.val) = f₂ (step k.val) := by
                by_cases hp : k.val % 2 = 0
                · have h1 : τn k.val = k.val + 1 := by simp [τn, hk0, hkj, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2) := by omega
                  have he2 : k.val + 1 = 2 * (k.val / 2) + 1 := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf2_step_even _).symm
                · have h1 : τn k.val = k.val - 1 := by simp [τn, hk0, hkj, hklt, hp]
                  rw [h1]
                  have he1 : k.val = 2 * (k.val / 2) + 1 := by omega
                  have he2 : k.val - 1 = 2 * (k.val / 2) := by omega
                  rw [he2]; conv_rhs => rw [he1]
                  exact (hf2_step_odd _).symm
              rw [hf2eq]; exact hf2_adj _ hneb hned
      exact hfrom_tau τ hτ_inv hτ_adj
  · -- b ∉ C (so d = f₂ b ∉ C): swap M₁ to M₂ on C!
    have hdC : d ∉ C := fun h => hbC ((hf2_closed b).mpr (hf2_bd ▸ h))
    let f : Fin n → Fin n := fun x => if x ∈ C then f₂ x else f₁ x
    refine ⟨f, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ C
      · simp only [f, hx, ↓reduceIte]
        exact hf2_adj x (fun h => hbC (h ▸ hx)) (fun h => hdC (h ▸ hx))
      · simp only [f, hx, ↓reduceIte]
        exact hf1_adj x (fun h => hx (h ▸ haC)) (fun h => hx (h ▸ hcC))
    · by_cases hx : x ∈ C
      · have hfx : f₂ x ∈ C := (hf2_closed x).mp hx
        simp [f, hx, hfx, hf2_inv]
      · have hfx : f₁ x ∉ C := fun h => hx ((hf1_closed x).mpr h)
        simp [f, hx, hfx, hf1_inv]

/-- Tutte's 1-factor theorem via Lovász (1975) minimal counterexample. -/
theorem tutte_theorem {n : ℕ} :
    ∀ (k : ℕ) (H : SimpleGraph (Fin n)),
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2)).card ≤ k →
      (∀ S : Finset (Fin n), oddCompCount H S ≤ S.card) → HasPM H := by
  intro k
  induction k with
  | zero =>
    intro H hk hT
    -- Complete graph on Fin n with Even n
    have hcomp : ∀ u v : Fin n, u ≠ v → H.Adj u v := by
      intro u v huv
      by_contra hn
      have hemp : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hn⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · have : (v, u) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, fun h => hn h.symm⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
    have heven : Even n := by
      have h0 := hT ∅
      have hpar := oddCompCount_parity H ∅
      simp at h0 hpar
      exact Nat.even_iff.mpr (by omega)
    rcases heven with ⟨r, hr⟩
    rcases exists_invol_on_even_finset r (Finset.univ : Finset (Fin n)) (by simp; omega) with
      ⟨f, hf, _⟩
    exact ⟨f, fun v => hcomp v (f v) (hf v (Finset.mem_univ v)).2.1.symm,
      fun v => (hf v (Finset.mem_univ v)).2.2⟩
  | succ k ih =>
    intro H hk hT
    by_cases hpm : HasPM H
    · exact hpm
    · -- Adding any missing edge creates a PM containing that edge!
      have hadd_pm : ∀ x y : Fin n, x ≠ y → ¬ H.Adj x y →
          ∃ f : Fin n → Fin n, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v) ∧ f x = y ∧
            (∀ v, v ≠ x → v ≠ y → H.Adj v (f v)) := by
        intro x y hxy hnxy
        let H' : SimpleGraph (Fin n) := H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        have hle : H ≤ H' := le_sup_left
        have hlt : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H'.Adj p.1 p.2)).card ≤ k := by
          have hsub : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H'.Adj p.1 p.2) ⊂
              Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp => ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨hp.1, fun h => hp.2 (hle h)⟩
            · intro heq
              rcases lt_or_gt_of_ne hxy with hlt | hgt
              · have h1 : (x, y) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnxy⟩
                rw [← heq] at h1
                have h2 : H'.Adj x y := Or.inr ⟨Set.mem_singleton _, hxy⟩
                exact (Finset.mem_filter.mp h1).2.2 h2
              · have h1 : (y, x) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, fun h => hnxy h.symm⟩
                rw [← heq] at h1
                have h2 : H'.Adj y x := Or.inr ⟨by simp [Sym2.eq_swap], hxy.symm⟩
                exact (Finset.mem_filter.mp h1).2.2 h2
          have := Finset.card_lt_card hsub; omega
        have hT' : ∀ S, oddCompCount H' S ≤ S.card := fun S => (oddCompCount_mono hle S).trans (hT S)
        rcases ih H' (by convert hlt) hT' with ⟨f, hf_adj, hf_inv⟩
        have hf_ne : ∀ v, f v ≠ v := fun v h => (hf_adj v).ne h.symm
        have hfx : f x = y := by
          by_contra hne
          apply hpm
          refine ⟨f, fun v => ?_, hf_inv⟩
          rcases hf_adj v with hv | ⟨hmem, _⟩
          · exact hv
          · change s(v, f v) ∈ ({s(x, y)} : Set (Sym2 (Fin n))) at hmem
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
            · exact absurd rfl hne
            · exact absurd (by rw [← h2, hf_inv]) hne
        refine ⟨f, hf_inv, hf_ne, hfx, fun v hvx hvy => ?_⟩
        rcases hf_adj v with hv | ⟨hmem, _⟩
        · exact hv
        · change s(v, f v) ∈ ({s(x, y)} : Set (Sym2 (Fin n))) at hmem
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hvx
          · exact absurd rfl hvy
      -- Let U = universal vertices of H
      let U : Finset (Fin n) := Finset.univ.filter (fun v => ∀ w, w ≠ v → H.Adj v w)
      let HU := H.induce {v : Fin n | v ∉ U}
      by_cases hclique : ∀ a b : {v : Fin n // v ∉ U}, HU.Reachable a b → a ≠ b → HU.Adj a b
      · -- Case A: every component of H - U is a clique! Construct PM directly!
        let oddCs := Finset.univ.filter (fun c : HU.ConnectedComponent =>
          Odd (Finset.univ.filter (fun x : {v : Fin n // v ∉ U} => HU.connectedComponentMk x = c)).card)
        have hodd_le_U : oddCs.card ≤ U.card := hT U
        -- Pick one vertex rep c in each odd component c
        have hex_rep : ∀ c ∈ oddCs, ∃ x : {v : Fin n // v ∉ U}, HU.connectedComponentMk x = c := by
          intro c hc
          have ho := (Finset.mem_filter.mp hc).2
          have hpos : 0 < (Finset.univ.filter (fun x : {v : Fin n // v ∉ U} => HU.connectedComponentMk x = c)).card := by
            rcases ho with ⟨r, hr⟩; omega
          rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
          exact ⟨x, (Finset.mem_filter.mp hx).2⟩
        choose rep hrep using hex_rep
        -- Embed oddCs into U via Fin
        let eOdd : Fin oddCs.card ≃ {c // c ∈ oddCs} := (Fintype.equivFinOfCardEq (Fintype.card_coe oddCs)).symm
        let eU : Fin U.card ≃ {u // u ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
        let matchU : {c // c ∈ oddCs} → Fin n := fun c => (eU ⟨(eOdd.symm c).val, by omega⟩).1
        have hmatchU_mem : ∀ c, matchU c ∈ U := fun c => (eU _).2
        have hmatchU_inj : Function.Injective matchU := by
          intro a b hab
          have h1 := eU.injective (Subtype.ext hab)
          have h2 : eOdd.symm a = eOdd.symm b := Fin.ext (congrArg (fun z : Fin U.card => z.val) h1)
          exact eOdd.symm.injective h2
        let usedU : Finset (Fin n) := Finset.univ.image matchU
        have husedU_sub : usedU ⊆ U := by
          intro u hu; rcases Finset.mem_image.mp hu with ⟨c, _, rfl⟩; exact hmatchU_mem c
        have husedU_card : usedU.card = oddCs.card := by
          rw [Finset.card_image_of_injective _ hmatchU_inj, Finset.card_univ, Fintype.card_coe]
        let remU : Finset (Fin n) := U \ usedU
        have hremU_even : Even remU.card := by
          have h0 := hT ∅
          have hpar0 := oddCompCount_parity H ∅
          simp at h0 hpar0
          have hparU := oddCompCount_parity H U
          change oddCs.card % 2 = (n - U.card) % 2 at hparU
          have hUle : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
          have hrc : remU.card = U.card - oddCs.card := by
            dsimp [remU]
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr husedU_sub, husedU_card]
          exact Nat.even_iff.mpr (by omega)
        rcases hremU_even with ⟨rU, hrU⟩
        rcases exists_invol_on_even_finset rU remU (by omega) with ⟨fU, hfU_in, _⟩
        -- For each component c of HU, get an involution on its remaining even set
        let compSet : HU.ConnectedComponent → Finset (Fin n) := fun c =>
          (Finset.univ.filter (fun x : {v : Fin n // v ∉ U} => HU.connectedComponentMk x = c)).image Subtype.val
        let remComp : HU.ConnectedComponent → Finset (Fin n) := fun c =>
          if hc : c ∈ oddCs then (compSet c).erase (rep c hc).1 else compSet c
        have hremComp_even : ∀ c, Even (remComp c).card := by
          intro c
          have hcs_card : (compSet c).card =
              (Finset.univ.filter (fun x : {v : Fin n // v ∉ U} => HU.connectedComponentMk x = c)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          by_cases hc : c ∈ oddCs
          · simp only [remComp, hc, dif_pos]
            have hmem : (rep c hc).1 ∈ compSet c :=
              Finset.mem_image.mpr ⟨rep c hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep c hc⟩, rfl⟩
            rw [Finset.card_erase_of_mem hmem, hcs_card]
            rcases (Finset.mem_filter.mp hc).2 with ⟨r, hr⟩
            exact ⟨r, by omega⟩
          · simp only [remComp, hc, dif_neg, not_false_eq_true, hcs_card]
            exact Nat.not_odd_iff_even.mp (fun ho => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ho⟩))
        have hex_fC : ∀ c, ∃ g : Fin n → Fin n,
            (∀ x ∈ remComp c, g x ∈ remComp c ∧ g x ≠ x ∧ g (g x) = x) ∧ (∀ x ∉ remComp c, g x = x) := by
          intro c
          rcases hremComp_even c with ⟨r, hr⟩
          exact exists_invol_on_even_finset r (remComp c) (by omega)
        choose fC hfC_in hfC_out using hex_fC
        -- Assemble full PM f on Fin n
        let f : Fin n → Fin n := fun x =>
          if hxU : x ∈ U then
            if hxu : x ∈ usedU then
              (rep (Classical.choose (Finset.mem_image.mp hxu)).1 (Classical.choose (Finset.mem_image.mp hxu)).2).1
            else fU x
          else
            let c := HU.connectedComponentMk ⟨x, hxU⟩
            if hc : c ∈ oddCs then
              if x = (rep c hc).1 then matchU ⟨c, hc⟩ else fC c x
            else fC c x
        have hrep_notU : ∀ c hc, (rep c hc).1 ∉ U := fun c hc => (rep c hc).2
        have hrep_comp : ∀ c hc, HU.connectedComponentMk (rep c hc) = c := hrep
        have hcomp_eq : ∀ (x : Fin n) (hxU : x ∉ U) (c : HU.ConnectedComponent),
            x ∈ compSet c ↔ HU.connectedComponentMk ⟨x, hxU⟩ = c := by
          intro x hxU c
          simp only [compSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro h; exact ⟨⟨x, hxU⟩, h, rfl⟩
        have hrem_adj : ∀ c x, x ∈ remComp c → H.Adj x (fC c x) := by
          intro c x hx
          have ⟨h1, h2, _⟩ := hfC_in c x hx
          have hsub : remComp c ⊆ compSet c := by
            dsimp [remComp]; split_ifs
            · exact Finset.erase_subset _ _
            · exact Subset.refl _
          rcases Finset.mem_image.mp (hsub hx) with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp (hsub h1) with ⟨b, hb, hbeq⟩
          have hreach : HU.Reachable a b :=
            SimpleGraph.ConnectedComponent.exact ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have hab : a ≠ b := fun h => h2 (by rw [← hbeq, h])
          have hadj := hclique a b hreach hab
          rw [← hbeq]; exact hadj
        have hf_inv_adj : ∀ x, H.Adj x (f x) ∧ f (f x) = x := by
          intro x
          by_cases hxU : x ∈ U
          · by_cases hxu : x ∈ usedU
            · let cSub := Classical.choose (Finset.mem_image.mp hxu)
              have hcSub : matchU cSub = x := (Classical.choose_spec (Finset.mem_image.mp hxu)).2
              have hfx : f x = (rep cSub.1 cSub.2).1 := by simp [f, hxU, hxu, cSub]
              have hr_notU : (rep cSub.1 cSub.2).1 ∉ U := hrep_notU _ _
              have hne : (rep cSub.1 cSub.2).1 ≠ x := fun h => hr_notU (h ▸ hxU)
              have hadj : H.Adj x (rep cSub.1 cSub.2).1 := (Finset.mem_filter.mp hxU).2 _ hne
              have hff : f (rep cSub.1 cSub.2).1 = x := by
                simp only [f, hr_notU, dif_neg, not_false_eq_true]
                have hmk : HU.connectedComponentMk ⟨(rep cSub.1 cSub.2).1, hr_notU⟩ = cSub.1 :=
                  hrep cSub.1 cSub.2
                simp only [hmk, cSub.2, dif_pos, ↓reduceIte, hcSub]
              exact ⟨hfx ▸ hadj, hfx ▸ hff⟩
            · have hxrem : x ∈ remU := Finset.mem_sdiff.mpr ⟨hxU, hxu⟩
              have ⟨h1, h2, h3⟩ := hfU_in x hxrem
              have hfx : f x = fU x := by simp [f, hxU, hxu]
              have hfxU : fU x ∈ U := (Finset.mem_sdiff.mp h1).1
              have hfxnu : fU x ∉ usedU := (Finset.mem_sdiff.mp h1).2
              refine ⟨hfx ▸ (Finset.mem_filter.mp hxU).2 _ h2, ?_⟩
              rw [hfx]; simp [f, hfxU, hfxnu, h3]
          · let c := HU.connectedComponentMk ⟨x, hxU⟩
            by_cases hc : c ∈ oddCs
            · by_cases hxr : x = (rep c hc).1
              · have hfx : f x = matchU ⟨c, hc⟩ := by
                  dsimp only [f]
                  rw [dif_neg hxU, dif_pos hc, if_pos hxr]
                have hmuU : matchU ⟨c, hc⟩ ∈ U := hmatchU_mem ⟨c, hc⟩
                have hmuUsed : matchU ⟨c, hc⟩ ∈ usedU := Finset.mem_image_of_mem matchU (Finset.mem_univ _)
                have hne : x ≠ matchU ⟨c, hc⟩ := fun h => hxU (h ▸ hmuU)
                have hadj : H.Adj x (matchU ⟨c, hc⟩) := ((Finset.mem_filter.mp hmuU).2 x hne).symm
                refine ⟨hfx ▸ hadj, ?_⟩
                rw [hfx]
                simp only [f, hmuU, hmuUsed, dif_pos]
                have hch := (Classical.choose_spec (Finset.mem_image.mp hmuUsed)).2
                have heqC : Classical.choose (Finset.mem_image.mp hmuUsed) = ⟨c, hc⟩ := hmatchU_inj hch
                rw [heqC, ← hxr]
              · have hxrem : x ∈ remComp c := by
                  simp only [remComp, hc, dif_pos, Finset.mem_erase]
                  exact ⟨hxr, (hcomp_eq x hxU c).mpr rfl⟩
                have ⟨h1, _, h3⟩ := hfC_in c x hxrem
                have hfx : f x = fC c x := by simp [f, hxU, c, hc, hxr]
                have h1er := Finset.mem_erase.mp (by simpa [remComp, hc] using h1)
                have hfx_notU : fC c x ∉ U := by
                  rcases Finset.mem_image.mp h1er.2 with ⟨y, _, hy⟩
                  rw [← hy]; exact y.2
                have hfx_c : HU.connectedComponentMk ⟨fC c x, hfx_notU⟩ = c :=
                  (hcomp_eq (fC c x) hfx_notU c).mp h1er.2
                refine ⟨hfx ▸ hrem_adj c x hxrem, ?_⟩
                rw [hfx]
                simp only [f, hfx_notU, dif_neg, not_false_eq_true, hfx_c, hc, dif_pos, h1er.1, ↓reduceIte, h3]
            · have hxrem : x ∈ remComp c := by
                simp only [remComp, hc, dif_neg, not_false_eq_true]
                exact (hcomp_eq x hxU c).mpr rfl
              have ⟨h1, _, h3⟩ := hfC_in c x hxrem
              have hfx : f x = fC c x := by simp [f, hxU, c, hc]
              have h1cs : fC c x ∈ compSet c := by simpa [remComp, hc] using h1
              have hfx_notU : fC c x ∉ U := by
                rcases Finset.mem_image.mp h1cs with ⟨y, _, hy⟩
                rw [← hy]; exact y.2
              have hfx_c : HU.connectedComponentMk ⟨fC c x, hfx_notU⟩ = c :=
                (hcomp_eq (fC c x) hfx_notU c).mp h1cs
              refine ⟨hfx ▸ hrem_adj c x hxrem, ?_⟩
              rw [hfx]
              simp only [f, hfx_notU, dif_neg, not_false_eq_true, hfx_c, hc, dif_neg, h3]
        exact ⟨f, fun x => (hf_inv_adj x).1, fun x => (hf_inv_adj x).2⟩
      · -- Case B: some component of H - U is not a clique -> Lovász splice!
        push Not at hclique
        rcases hclique with ⟨x, y, hreach, hxy, hnadj⟩
        rcases hreach with ⟨p⟩
        rcases walk_nonadj_triple p.length p le_rfl hxy hnadj with ⟨a, b, c, hab, hbc, hac_ne, hnac⟩
        have hbnotU : b.1 ∉ U := b.2
        have hexd : ∃ d : Fin n, d ≠ b.1 ∧ ¬ H.Adj b.1 d := by
          by_contra hall; push Not at hall
          exact hbnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        rcases hexd with ⟨d, hdb, hnbd⟩
        have hac_val : a.1 ≠ c.1 := fun h => hac_ne (Subtype.ext h)
        rcases hadd_pm a.1 c.1 hac_val hnac with ⟨f₁, hf1_inv, hf1_ne, hf1_ac, hf1_adj⟩
        rcases hadd_pm b.1 d hdb.symm hnbd with ⟨f₂, hf2_inv, hf2_ne, hf2_bd, hf2_adj⟩
        exact lovasz_splice hab hbc hnac hnbd hf1_inv hf1_ne hf1_ac hf1_adj
          hf2_inv hf2_ne hf2_bd hf2_adj

end M2PM

/-! ## Section 1b: 1-Extendability of Bridgeless Cubic Multigraphs -/

namespace M2PM
namespace MGraph

open Finset
open scoped Classical

theorem exists_oneFactor_containing_edge {n : ℕ} (G : MGraph n) (hC : G.IsCubic)
    (h2 : G.Is2EdgeConn) (e₀ : Fin G.m) :
    ∃ M : Finset (Fin G.m), G.IsOneFactor M ∧ e₀ ∈ M := by
  let u := G.src e₀
  let v := G.dst e₀
  have huv : u ≠ v := hC.1 e₀
  have hn2 : 2 ≤ n := by
    have hcard : ({u, v} : Finset (Fin n)).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_pair huv] at hcard; exact hcard
  have hV'_card : Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} = n - 2 := by
    rw [Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v) = Finset.univ \ {u, v} := by
      ext w; simp
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
  let eV : Fin (n - 2) ≃ {w : Fin n // w ≠ u ∧ w ≠ v} := (Fintype.equivFinOfCardEq hV'_card).symm
  let H : SimpleGraph (Fin (n - 2)) :=
    { Adj := fun x y => x ≠ y ∧ ∃ e : Fin G.m,
        (G.src e = (eV x).1 ∧ G.dst e = (eV y).1) ∨ (G.src e = (eV y).1 ∧ G.dst e = (eV x).1)
      symm := ⟨fun _ _ ⟨hne, e, he⟩ => ⟨hne.symm, e, he.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- Verify Tutte's condition for H (parameterized on opaque H to keep whnf instant!)
  have hTutte_gen : ∀ (H' : SimpleGraph (Fin (n - 2))),
      (∀ x y : Fin (n - 2), H'.Adj x y ↔ x ≠ y ∧ ∃ e : Fin G.m,
        (G.src e = (eV x).1 ∧ G.dst e = (eV y).1) ∨ (G.src e = (eV y).1 ∧ G.dst e = (eV x).1)) →
      ∀ S : Finset (Fin (n - 2)), oddCompCount H' S ≤ S.card := by
    intro H' hH' S
    let HS := H'.induce {x : Fin (n - 2) | x ∉ S}
    let oddCs := Finset.univ.filter (fun c : HS.ConnectedComponent =>
      Odd (Finset.univ.filter (fun x : {x : Fin (n - 2) // x ∉ S} => HS.connectedComponentMk x = c)).card)
    let C : HS.ConnectedComponent → Finset (Fin n) := fun c =>
      (Finset.univ.filter (fun x : {x : Fin (n - 2) // x ∉ S} => HS.connectedComponentMk x = c)).image
        (fun x => (eV x.1).1)
    let S' : Finset (Fin n) := S.image (fun x => (eV x).1)
    let T_edges : Finset (Fin G.m) := (S'.biUnion G.inc) ∪ ((G.inc u ∪ G.inc v).erase e₀)
    have hinjV : Function.Injective (fun x : {x : Fin (n - 2) // x ∉ S} => (eV x.1).1) :=
      fun a b hab => Subtype.ext (eV.injective (Subtype.ext hab))
    have hC_ge3 : ∀ c ∈ oddCs, 3 ≤ (G.cut (C c)).card := by
      intro c hc
      have hodd : Odd (C c).card := by
        dsimp [C]; rw [Finset.card_image_of_injective _ hinjV]
        exact (Finset.mem_filter.mp hc).2
      have hne : (C c).Nonempty := by
        rcases hodd with ⟨k, hk⟩; exact Finset.card_pos.mp (by omega)
      have hnu : C c ≠ Finset.univ := by
        intro heq
        have huC : u ∈ C c := by rw [heq]; exact Finset.mem_univ u
        rcases Finset.mem_image.mp huC with ⟨x, _, hx⟩
        exact (eV x.1).2.1 hx
      exact cubic_2ec_odd_cut_ge_three G hC h2 (C c) hne hnu hodd
    have hC_disj : Set.PairwiseDisjoint (oddCs : Set HS.ConnectedComponent) (fun c => G.cut (C c)) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      have hCc_disj : Disjoint (C c₁) (C c₂) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨b, hb, hab⟩
        have hEq : a = b := hinjV hab.symm
        subst hEq
        exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      rw [mem_cut_iff] at he1 he2
      have h12 : (G.src e ∈ C c₁ ∧ G.dst e ∈ C c₂) ∨ (G.src e ∈ C c₂ ∧ G.dst e ∈ C c₁) := by
        by_cases hs1 : G.src e ∈ C c₁
        · have hd1 : G.dst e ∉ C c₁ := fun h => he1 (by simp [hs1, h])
          have hs2 : G.src e ∉ C c₂ := Finset.disjoint_left.mp hCc_disj hs1
          have hd2 : G.dst e ∈ C c₂ := by by_contra h; exact he2 (by simp [hs2, h])
          exact Or.inl ⟨hs1, hd2⟩
        · have hd1 : G.dst e ∈ C c₁ := by by_contra h; exact he1 (by simp [hs1, h])
          have hd2 : G.dst e ∉ C c₂ := Finset.disjoint_left.mp hCc_disj hd1
          have hs2 : G.src e ∈ C c₂ := by by_contra h; exact he2 (by simp [h, hd2])
          exact Or.inr ⟨hs2, hd1⟩
      have hreach : ∀ (a b : {x : Fin (n - 2) // x ∉ S}),
          ((G.src e = (eV a.1).1 ∧ G.dst e = (eV b.1).1) ∨ (G.src e = (eV b.1).1 ∧ G.dst e = (eV a.1).1)) →
          HS.connectedComponentMk a = HS.connectedComponentMk b := by
        intro a b hab
        have hne_ab : a.1 ≠ b.1 := by
          intro h; have hab' : a = b := Subtype.ext h; subst hab'
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hC.1 e (h1.trans h2.symm)
          · exact hC.1 e (h1.trans h2.symm)
        have hadj : HS.Adj a b := (hH' a.1 b.1).mpr ⟨hne_ab, e, hab⟩
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
      rcases h12 with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · rcases Finset.mem_image.mp hs with ⟨a, ha, has⟩
        rcases Finset.mem_image.mp hd with ⟨b, hb, hbd⟩
        have := hreach a b (Or.inl ⟨has.symm, hbd.symm⟩)
        exact hne ((Finset.mem_filter.mp ha).2.symm.trans (this.trans (Finset.mem_filter.mp hb).2))
      · rcases Finset.mem_image.mp hs with ⟨b, hb, hbs⟩
        rcases Finset.mem_image.mp hd with ⟨a, ha, had⟩
        have := hreach a b (Or.inr ⟨hbs.symm, had.symm⟩)
        exact hne ((Finset.mem_filter.mp ha).2.symm.trans (this.trans (Finset.mem_filter.mp hb).2))
    have hC_sub : oddCs.biUnion (fun c => G.cut (C c)) ⊆ T_edges := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨c, _, hec⟩
      rw [mem_cut_iff] at hec
      have hpair : ∃ w₁ w₂ : Fin n, w₁ ∈ C c ∧ w₂ ∉ C c ∧
          ((G.src e = w₁ ∧ G.dst e = w₂) ∨ (G.src e = w₂ ∧ G.dst e = w₁)) := by
        by_cases hs : G.src e ∈ C c
        · exact ⟨G.src e, G.dst e, hs, fun h => hec (by simp [hs, h]), Or.inl ⟨rfl, rfl⟩⟩
        · have hd : G.dst e ∈ C c := by by_contra h; exact hec (by simp [hs, h])
          exact ⟨G.dst e, G.src e, hd, hs, Or.inr ⟨rfl, rfl⟩⟩
      rcases hpair with ⟨w₁, w₂, hw1, hw2, hw_ends⟩
      rcases Finset.mem_image.mp hw1 with ⟨a, ha, rfl⟩
      have he_ne_e0 : e ≠ e₀ := by
        intro h; subst h
        rcases hw_ends with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (eV a.1).2.1 h1.symm
        · exact (eV a.1).2.2 h2.symm
      have he_inc_w2 : e ∈ G.inc w₂ := by
        rw [mem_inc_iff_loopless G hC.1]
        rcases hw_ends with ⟨_, h2⟩ | ⟨h2, _⟩; exact Or.inr h2; exact Or.inl h2
      by_cases hw2u : w₂ = u
      · subst hw2u
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he_ne_e0, Finset.mem_union_left _ he_inc_w2⟩)
      · by_cases hw2v : w₂ = v
        · subst hw2v
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he_ne_e0, Finset.mem_union_right _ he_inc_w2⟩)
        · let y : Fin (n - 2) := eV.symm ⟨w₂, hw2u, hw2v⟩
          have hy_val : (eV y).1 = w₂ := by simp [y]
          by_cases hyS : y ∈ S
          · have hw2S' : w₂ ∈ S' := Finset.mem_image.mpr ⟨y, hyS, hy_val⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w₂, hw2S', he_inc_w2⟩)
          · exfalso
            have hne_ay : a.1 ≠ y := by
              intro h; rw [h, hy_val] at hw1; exact hw2 hw1
            have hadj : HS.Adj a ⟨y, hyS⟩ := by
              change H'.Adj a.1 y
              rw [hH' a.1 y]
              refine ⟨hne_ay, e, ?_⟩
              rw [hy_val]; exact hw_ends
            have hmk : HS.connectedComponentMk ⟨y, hyS⟩ = c :=
              (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm.trans
                (Finset.mem_filter.mp ha).2
            exact hw2 (Finset.mem_image.mpr ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, hy_val⟩)
    have h3m : 3 * oddCs.card ≤ T_edges.card := by
      calc 3 * oddCs.card = ∑ _c ∈ oddCs, 3 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
        _ ≤ ∑ c ∈ oddCs, (G.cut (C c)).card := Finset.sum_le_sum hC_ge3
        _ = (oddCs.biUnion (fun c => G.cut (C c))).card := (Finset.card_biUnion hC_disj).symm
        _ ≤ T_edges.card := Finset.card_le_card hC_sub
    have hT_le : T_edges.card ≤ 3 * S.card + 4 := by
      have h1 : T_edges.card ≤ (S'.biUnion G.inc).card + ((G.inc u ∪ G.inc v).erase e₀).card :=
        Finset.card_union_le _ _
      have h2 : (S'.biUnion G.inc).card ≤ 3 * S.card := by
        calc (S'.biUnion G.inc).card ≤ ∑ w ∈ S', (G.inc w).card := Finset.card_biUnion_le
          _ = ∑ _w ∈ S', 3 := Finset.sum_congr rfl (fun w _ => hC.2 w)
          _ = 3 * S'.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
          _ = 3 * S.card := by
            rw [Finset.card_image_of_injective _ (fun a b hab => eV.injective (Subtype.ext hab))]
      have he0_u : e₀ ∈ G.inc u := (mem_inc_iff_loopless G hC.1 u e₀).mpr (Or.inl rfl)
      have he0_v : e₀ ∈ G.inc v := (mem_inc_iff_loopless G hC.1 v e₀).mpr (Or.inr rfl)
      have h3 : ((G.inc u ∪ G.inc v).erase e₀).card ≤ 4 := by
        have hinter : 1 ≤ (G.inc u ∩ G.inc v).card :=
          Finset.card_pos.mpr ⟨e₀, Finset.mem_inter.mpr ⟨he0_u, he0_v⟩⟩
        have hun : (G.inc u ∪ G.inc v).card + (G.inc u ∩ G.inc v).card = (G.inc u).card + (G.inc v).card :=
          Finset.card_union_add_card_inter _ _
        have her := Finset.card_erase_of_mem (Finset.mem_union_left (G.inc v) he0_u)
        have hdu := hC.2 u; have hdv := hC.2 v
        omega
      omega
    have hpar := oddCompCount_parity H' S
    have heven := Nat.even_iff.mp (cubic_even_card G hC)
    have hSle : S.card ≤ n - 2 := (Finset.card_le_univ S).trans (by simp)
    have hodd_eq : oddCs.card = oddCompCount H' S := rfl
    rw [← hodd_eq] at hpar ⊢
    omega
  have hTutte : ∀ S : Finset (Fin (n - 2)), oddCompCount H S ≤ S.card :=
    hTutte_gen H (fun _ _ => Iff.rfl)
  rcases tutte_theorem _ H le_rfl hTutte with ⟨f, hf_adj, hf_inv⟩
  have hf_ne : ∀ x, f x ≠ x := fun x h => (hf_adj x).1 h.symm
  have hex_edge : ∀ x : Fin (n - 2), ∃ e : Fin G.m,
      (G.src e = (eV x).1 ∧ G.dst e = (eV (f x)).1) ∨ (G.src e = (eV (f x)).1 ∧ G.dst e = (eV x).1) :=
    fun x => (hf_adj x).2
  choose pickE hpickE using hex_edge
  let pairs := Finset.univ.filter (fun x : Fin (n - 2) => x < f x)
  let M : Finset (Fin G.m) := insert e₀ (pairs.image pickE)
  refine ⟨M, fun w => ?_, Finset.mem_insert_self e₀ _⟩
  have hpick_not_uv : ∀ x, pickE x ∉ G.inc u ∧ pickE x ∉ G.inc v := by
    intro x
    rw [mem_inc_iff_loopless G hC.1, mem_inc_iff_loopless G hC.1]
    rcases hpickE x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by rintro (hs | hd); exact (eV _).2.1 (h1.symm.trans hs); exact (eV _).2.1 (h2.symm.trans hd),
             by rintro (hs | hd); exact (eV _).2.2 (h1.symm.trans hs); exact (eV _).2.2 (h2.symm.trans hd)⟩
  by_cases hwu : w = u
  · subst hwu
    have hEq : M ∩ G.inc u = {e₀} := by
      ext e; simp only [M, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨x, _, rfl⟩, he⟩
        · rfl
        · exact absurd he (hpick_not_uv x).1
      · rintro rfl; exact ⟨Or.inl rfl, (mem_inc_iff_loopless G hC.1 u _).mpr (Or.inl rfl)⟩
    rw [hEq, Finset.card_singleton]
  · by_cases hwv : w = v
    · subst hwv
      have hEq : M ∩ G.inc v = {e₀} := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨x, _, rfl⟩, he⟩
          · rfl
          · exact absurd he (hpick_not_uv x).2
        · rintro rfl; exact ⟨Or.inl rfl, (mem_inc_iff_loopless G hC.1 v _).mpr (Or.inr rfl)⟩
      rw [hEq, Finset.card_singleton]
    · let x : Fin (n - 2) := eV.symm ⟨w, hwu, hwv⟩
      have hx_val : (eV x).1 = w := by simp [x]
      let p : Fin (n - 2) := min x (f x)
      have hp_mem : p ∈ pairs := by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, p]
        rcases lt_or_gt_of_ne (hf_ne x) with hlt | hgt
        · rw [min_eq_right (le_of_lt hlt), hf_inv]; exact hlt
        · rw [min_eq_left (le_of_lt hgt)]; exact hgt
      have hpick_inc_w : ∀ y ∈ pairs, pickE y ∈ G.inc w ↔ y = p := by
        intro y hy
        have hylt : y < f y := (Finset.mem_filter.mp hy).2
        rw [mem_inc_iff_loopless G hC.1]
        have hiff : G.src (pickE y) = w ∨ G.dst (pickE y) = w ↔ y = x ∨ f y = x := by
          rcases hpickE y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hx_val]
          · exact ⟨fun h => by rcases h with h | h; exact Or.inl (eV.injective (Subtype.ext h)); exact Or.inr (eV.injective (Subtype.ext h)),
                   fun h => by rcases h with rfl | h; exact Or.inl rfl; exact Or.inr (congrArg (fun z => (eV z).1) h)⟩
          · exact ⟨fun h => by rcases h with h | h; exact Or.inr (eV.injective (Subtype.ext h)); exact Or.inl (eV.injective (Subtype.ext h)),
                   fun h => by rcases h with rfl | h; exact Or.inr rfl; exact Or.inl (congrArg (fun z => (eV z).1) h)⟩
        rw [hiff]
        constructor
        · rintro (rfl | hfy)
          · dsimp [p]; exact (min_eq_left (le_of_lt hylt)).symm
          · have hyfx : y = f x := by rw [← hfy, hf_inv]
            subst hyfx
            dsimp [p]; rw [hf_inv] at hylt; exact (min_eq_right (le_of_lt hylt)).symm
        · rintro rfl
          dsimp [p]
          rcases lt_or_gt_of_ne (hf_ne x) with hlt | hgt
          · right; rw [min_eq_right (le_of_lt hlt), hf_inv]
          · left; exact min_eq_left (le_of_lt hgt)
      have he0_not_w : e₀ ∉ G.inc w := by
        rw [mem_inc_iff_loopless G hC.1]; rintro (hs | hd); exact hwu hs.symm; exact hwv hd.symm
      have hEq : M ∩ G.inc w = {pickE p} := by
        ext e; simp only [M, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨y, hy, rfl⟩, he⟩
          · exact absurd he he0_not_w
          · rw [(hpick_inc_w y hy).mp he]
        · rintro rfl
          exact ⟨Or.inr ⟨p, hp_mem, rfl⟩, (hpick_inc_w p hp_mem).mpr rfl⟩
      rw [hEq, Finset.card_singleton]

/-! ## Section 2: Lemma 4.1 (1-Factor Avoiding All 3-Edge-Cuts) -/

noncomputable def between {n : ℕ} (G : MGraph n) (P Q : Finset (Fin n)) : Finset (Fin G.m) :=
  Finset.univ.filter (fun e => (G.src e ∈ P ∧ G.dst e ∈ Q) ∨ (G.src e ∈ Q ∧ G.dst e ∈ P))

lemma between_comm {n : ℕ} (G : MGraph n) (P Q : Finset (Fin n)) :
    G.between P Q = G.between Q P := by
  ext e; simp only [between, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

lemma between_disj_right {n : ℕ} (G : MGraph n) (P Q R : Finset (Fin n)) (hQR : Disjoint Q R)
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) :
    Disjoint (G.between P Q) (G.between P R) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := (Finset.mem_filter.mp he1).2
  have h2 := (Finset.mem_filter.mp he2).2
  rcases h1 with ⟨hsP, hdQ⟩ | ⟨hsQ, hdP⟩ <;> rcases h2 with ⟨hsP', hdR⟩ | ⟨hsR, hdP'⟩
  · exact Finset.disjoint_left.mp hQR hdQ hdR
  · exact Finset.disjoint_left.mp hPR hsP hsR
  · exact Finset.disjoint_left.mp hPQ hsP' hsQ
  · exact Finset.disjoint_left.mp hQR hsQ hsR

lemma between_disj_four {n : ℕ} (G : MGraph n) (P Q R S : Finset (Fin n))
    (hPQ : Disjoint P Q) (_hPR : Disjoint P R) (hPS : Disjoint P S)
    (hQR : Disjoint Q R) (_hQS : Disjoint Q S) :
    Disjoint (G.between P R) (G.between Q S) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := (Finset.mem_filter.mp he1).2
  have h2 := (Finset.mem_filter.mp he2).2
  rcases h1 with ⟨hsP, hdR⟩ | ⟨hsR, hdP⟩ <;> rcases h2 with ⟨hsQ, hdS⟩ | ⟨hsS, hdQ⟩
  · exact Finset.disjoint_left.mp hPQ hsP hsQ
  · exact Finset.disjoint_left.mp hPS hsP hsS
  · exact Finset.disjoint_left.mp hQR hsQ hsR
  · exact Finset.disjoint_left.mp hPQ hdP hdQ

/-- Contracting `B = Aᶜ` to a single vertex in a cubic 2-edge-connected multigraph preserves
    `IsCubic` and `Is2EdgeConn` whenever `(G.cut A).card = 3` and `B.Nonempty`. -/
lemma contract_cubic_2ec {n : ℕ} (G : MGraph n) (hC : G.IsCubic) (h2 : G.Is2EdgeConn)
    (A B : Finset (Fin n)) (hBA : B = Aᶜ) (hcut3 : (G.cut A).card = 3) (hBne : B.Nonempty)
    (eA : Fin A.card ≃ {v : Fin n // v ∈ A})
    (eEA : Fin (Finset.univ \ G.internalE B).card ≃ {e : Fin G.m // e ∉ G.internalE B}) :
    let q : Fin n → Fin (A.card + 1) :=
      fun v => if hv : v ∈ A then (eA.symm ⟨v, hv⟩).castSucc else Fin.last A.card
    let GA : MGraph (A.card + 1) :=
      { m := (Finset.univ \ G.internalE B).card
        src := fun i => q (G.src (eEA i).1)
        dst := fun i => q (G.dst (eEA i).1) }
    GA.IsCubic ∧ GA.Is2EdgeConn ∧
      (∀ U : Finset (Fin (A.card + 1)),
        let U' := Finset.univ.filter (fun v : Fin n => q v ∈ U)
        (GA.cut U).card = (G.cut U').card ∧
        ∀ e : Fin (Finset.univ \ G.internalE B).card, e ∈ GA.cut U ↔ (eEA e).1 ∈ G.cut U') := by
  subst hBA
  intro q GA
  have hcut_corr : ∀ U : Finset (Fin (A.card + 1)),
      let U' := Finset.univ.filter (fun v : Fin n => q v ∈ U)
      (GA.cut U).card = (G.cut U').card ∧
      ∀ e : Fin GA.m, e ∈ GA.cut U ↔ (eEA e).1 ∈ G.cut U' := by
    intro U U'
    have hiff : ∀ e : Fin GA.m, e ∈ GA.cut U ↔ (eEA e).1 ∈ G.cut U' := by
      intro e; rw [mem_cut_iff, mem_cut_iff]; simp [GA, U']
    refine ⟨?_, hiff⟩
    refine Finset.card_bij (fun e _ => (eEA e).1) (fun e he => (hiff e).mp he)
      (fun a _ b _ hab => eEA.injective (Subtype.ext hab)) ?_
    intro e he
    have hnotin : e ∉ G.internalE Aᶜ := by
      intro hin
      have h1 := (Finset.mem_filter.mp hin).2
      have hs : G.src e ∉ A := Finset.mem_compl.mp h1.1
      have hd : G.dst e ∉ A := Finset.mem_compl.mp h1.2
      have hqs : q (G.src e) = Fin.last A.card := by simp [q, hs]
      have hqd : q (G.dst e) = Fin.last A.card := by simp [q, hd]
      exact (mem_cut_iff G U' e).mp he (by simp [U', hqs, hqd])
    exact ⟨eEA.symm ⟨e, hnotin⟩, (hiff _).mpr (by simpa using he), by simp⟩
  have hL : GA.Loopless := by
    intro i heq
    have hnotin : ¬ (G.src (eEA i).1 ∉ A ∧ G.dst (eEA i).1 ∉ A) := by
      rintro ⟨h1, h2⟩
      exact (eEA i).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr h1, Finset.mem_compl.mpr h2⟩)
    dsimp [GA, q] at heq
    by_cases h1 : G.src (eEA i).1 ∈ A <;> by_cases h2 : G.dst (eEA i).1 ∈ A
    · simp only [h1, h2, dif_pos] at heq
      have h3 := eA.symm.injective (Fin.castSucc_injective _ heq)
      exact hC.1 (eEA i).1 (congrArg Subtype.val h3)
    · simp only [h1, h2, dif_pos, dif_neg, not_false_eq_true] at heq
      exact (Fin.castSucc_lt_last _).ne heq
    · simp only [h1, h2, dif_pos, dif_neg, not_false_eq_true] at heq
      exact (Fin.castSucc_lt_last _).ne heq.symm
    · exact hnotin ⟨h1, h2⟩
  have hdeg : ∀ x : Fin (A.card + 1), (GA.inc x).card = 3 := by
    intro x
    change (GA.cut {x}).card = 3
    rw [(hcut_corr {x}).1]
    refine Fin.lastCases ?_ ?_ x
    · have hEq : Finset.univ.filter (fun v : Fin n => q v ∈ ({Fin.last A.card} : Finset (Fin (A.card + 1)))) = Aᶜ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_compl, q]
        by_cases hv : v ∈ A
        · simp only [hv, dif_pos, not_true_eq_false, iff_false]; exact (Fin.castSucc_lt_last _).ne
        · simp [hv]
      rw [hEq, cut_compl, hcut3]
    · intro j
      have hEq : Finset.univ.filter (fun v : Fin n => q v ∈ ({j.castSucc} : Finset (Fin (A.card + 1)))) = {(eA j).1} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
        by_cases hv : v ∈ A
        · simp only [hv, dif_pos]
          constructor
          · intro h; have := Fin.castSucc_injective _ h; have h2 := congrArg (fun z => (eA z).1) this; simpa using h2
          · rintro rfl; simp
        · simp only [hv, dif_neg, not_false_eq_true]
          exact ⟨fun h => absurd h.symm (Fin.castSucc_lt_last _).ne, fun h => absurd (h ▸ (eA j).2) hv⟩
      rw [hEq]; exact hC.2 (eA j).1
  have h2ec : GA.Is2EdgeConn := by
    intro U hUne hUnu
    rw [(hcut_corr U).1]
    let U' := Finset.univ.filter (fun v : Fin n => q v ∈ U)
    have hq_surj : Function.Surjective q := by
      intro x
      refine Fin.lastCases ?_ ?_ x
      · rcases hBne with ⟨b, hb⟩; exact ⟨b, by simp [q, Finset.mem_compl.mp hb]⟩
      · intro j; exact ⟨(eA j).1, by simp [q, (eA j).2]⟩
    have hU'ne : U'.Nonempty := by
      rcases hUne with ⟨x, hx⟩; rcases hq_surj x with ⟨v, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩⟩
    have hU'nu : U' ≠ Finset.univ := by
      intro h; apply hUnu; ext x; simp only [Finset.mem_univ, iff_true]
      rcases hq_surj x with ⟨v, rfl⟩
      have hv : v ∈ U' := by rw [h]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    exact h2 U' hU'ne hU'nu
  exact ⟨⟨hL, hdeg⟩, h2ec, hcut_corr⟩

/-- Máčajová–Škoviera (2005) Lemma 4.1:
    Every bridgeless cubic multigraph `G` and every edge `e₀` admit a 1-factor `M ∋ e₀`
    containing no 3-edge-cut of `G`. -/
theorem exists_oneFactor_avoiding_threeCuts :
    ∀ (n : ℕ) (G : MGraph n), G.IsCubic → G.Is2EdgeConn → ∀ e₀ : Fin G.m,
      ∃ M : Finset (Fin G.m), G.IsOneFactor M ∧ e₀ ∈ M ∧
        ∀ S : Finset (Fin n), (G.cut S).card = 3 → ¬ G.cut S ⊆ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hC h2 e₀
    -- Check if there is a nontrivial 3-edge-cut
    by_cases hnt : ∃ A : Finset (Fin n), (G.cut A).card = 3 ∧ 2 ≤ A.card ∧ 2 ≤ Aᶜ.card
    · rcases hnt with ⟨A₀, hA₀cut, hA₀2, hA₀c2⟩
      -- WLOG e₀ does not have both endpoints in Aᶜ
      have hexA : ∃ A : Finset (Fin n), (G.cut A).card = 3 ∧ 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧
          e₀ ∉ G.internalE Aᶜ := by
        by_cases hin : e₀ ∈ G.internalE A₀ᶜ
        · refine ⟨A₀ᶜ, by rw [cut_compl]; exact hA₀cut, hA₀c2, by rw [compl_compl]; exact hA₀2, ?_⟩
          rw [compl_compl]
          intro h1
          have ha := (Finset.mem_filter.mp hin).2
          have hb := (Finset.mem_filter.mp h1).2
          exact (Finset.mem_compl.mp ha.1) hb.1
        · exact ⟨A₀, hA₀cut, hA₀2, hA₀c2, hin⟩
      rcases hexA with ⟨A, hAcut, hA2, hAc2, he0_notB⟩
      let B := Aᶜ
      have hAodd : Odd A.card := (cubic_cut_odd_iff G hC A).mp (by rw [hAcut]; exact ⟨1, rfl⟩)
      have hBodd : Odd B.card := (cubic_cut_odd_iff G hC B).mp (by rw [cut_compl, hAcut]; exact ⟨1, rfl⟩)
      have hA3 : 3 ≤ A.card := by rcases hAodd with ⟨k, hk⟩; omega
      have hB3 : 3 ≤ B.card := by rcases hBodd with ⟨k, hk⟩; dsimp [B] at hk ⊢; omega
      have hsumAB : A.card + B.card = n := by simp [B, Finset.card_add_card_compl]
      have hAlt : A.card + 1 < n := by omega
      have hBlt : B.card + 1 < n := by omega
      let eA : Fin A.card ≃ {v : Fin n // v ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      let eB : Fin B.card ≃ {v : Fin n // v ∈ B} := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
      let eEA : Fin (Finset.univ \ G.internalE B).card ≃ {e : Fin G.m // e ∉ G.internalE B} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; congr 1; ext e; simp)).symm
      let eEB : Fin (Finset.univ \ G.internalE A).card ≃ {e : Fin G.m // e ∉ G.internalE A} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; congr 1; ext e; simp)).symm
      let qA : Fin n → Fin (A.card + 1) :=
        fun v => if hv : v ∈ A then (eA.symm ⟨v, hv⟩).castSucc else Fin.last A.card
      let qB : Fin n → Fin (B.card + 1) :=
        fun v => if hv : v ∈ B then (eB.symm ⟨v, hv⟩).castSucc else Fin.last B.card
      let GA : MGraph (A.card + 1) :=
        { m := (Finset.univ \ G.internalE B).card
          src := fun i => qA (G.src (eEA i).1)
          dst := fun i => qA (G.dst (eEA i).1) }
      let GB : MGraph (B.card + 1) :=
        { m := (Finset.univ \ G.internalE A).card
          src := fun i => qB (G.src (eEB i).1)
          dst := fun i => qB (G.dst (eEB i).1) }
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      rcases contract_cubic_2ec G hC h2 A B rfl hAcut hBne eA eEA with ⟨hGA_C, hGA_2, hGA_cut⟩
      rcases contract_cubic_2ec G hC h2 B A (compl_compl A).symm (by rw [cut_compl]; exact hAcut) hAne eB eEB with
        ⟨hGB_C, hGB_2, hGB_cut⟩
      -- Apply IH to GA with e₀
      let e0A : Fin GA.m := eEA.symm ⟨e₀, he0_notB⟩
      rcases ih (A.card + 1) hAlt GA hGA_C hGA_2 e0A with ⟨MA, hMA_1f, he0A_mem, hMA_no3⟩
      -- Unique edge e₁ ∈ G.cut A in MA
      have hMA_last1 : (MA ∩ GA.inc (Fin.last A.card)).card = 1 := hMA_1f (Fin.last A.card)
      rcases Finset.card_eq_one.mp hMA_last1 with ⟨i₁, hi₁_eq⟩
      have hi₁_mem : i₁ ∈ MA ∩ GA.inc (Fin.last A.card) := by rw [hi₁_eq]; simp
      let e₁ : Fin G.m := (eEA i₁).1
      have he₁_cut : e₁ ∈ G.cut A := by
        have h1 := (hGA_cut {Fin.last A.card}).2 i₁
        have h2 : e₁ ∈ G.cut (Finset.univ.filter (fun v => qA v ∈ ({Fin.last A.card} : Finset _))) :=
          h1.mp (Finset.mem_inter.mp hi₁_mem).2
        have hEq : Finset.univ.filter (fun v => qA v ∈ ({Fin.last A.card} : Finset (Fin (A.card + 1)))) = B := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, qA, B, Finset.mem_compl]
          by_cases hv : v ∈ A
          · simp only [hv, dif_pos, not_true_eq_false, iff_false]; exact (Fin.castSucc_lt_last _).ne
          · simp [hv]
        rw [hEq, cut_compl] at h2; exact h2
      have he₁_notA : e₁ ∉ G.internalE A := by
        intro hin; have h1 := (Finset.mem_filter.mp hin).2
        exact (mem_cut_iff G A e₁).mp he₁_cut (by simp [h1.1, h1.2])
      -- Apply IH to GB with e₁
      let e1B : Fin GB.m := eEB.symm ⟨e₁, he₁_notA⟩
      rcases ih (B.card + 1) hBlt GB hGB_C hGB_2 e1B with ⟨MB, hMB_1f, he1B_mem, hMB_no3⟩
      -- Lift MA and MB to Fin G.m
      let liftMA : Finset (Fin G.m) := MA.image (fun i => (eEA i).1)
      let liftMB : Finset (Fin G.m) := MB.image (fun i => (eEB i).1)
      have hinjEA : Function.Injective (fun i => (eEA i).1) := fun a b hab => eEA.injective (Subtype.ext hab)
      have hinjEB : Function.Injective (fun i => (eEB i).1) := fun a b hab => eEB.injective (Subtype.ext hab)
      -- Both liftMA and liftMB intersect G.cut A in exactly {e₁}
      have hMA_cutA : liftMA ∩ G.cut A = {e₁} := by
        ext e; simp only [liftMA, Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, hiMA, rfl⟩, hecut⟩
          have hiInc : i ∈ GA.inc (Fin.last A.card) := by
            have hEq : Finset.univ.filter (fun v => qA v ∈ ({Fin.last A.card} : Finset (Fin (A.card + 1)))) = B := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, qA, B, Finset.mem_compl]
              by_cases hv : v ∈ A
              · simp only [hv, dif_pos, not_true_eq_false, iff_false]; exact (Fin.castSucc_lt_last _).ne
              · simp [hv]
            apply (hGA_cut {Fin.last A.card}).2 i |>.mpr
            rw [hEq, cut_compl]; exact hecut
          have hmem : i ∈ MA ∩ GA.inc (Fin.last A.card) := Finset.mem_inter.mpr ⟨hiMA, hiInc⟩
          rw [hi₁_eq, Finset.mem_singleton] at hmem; rw [hmem]
        · rintro rfl
          exact ⟨⟨i₁, (Finset.mem_inter.mp hi₁_mem).1, rfl⟩, he₁_cut⟩
      have hMB_cutA : liftMB ∩ G.cut A = {e₁} := by
        have hEqB : Finset.univ.filter (fun v => qB v ∈ ({Fin.last B.card} : Finset (Fin (B.card + 1)))) = A := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, qB, B, Finset.mem_compl]
          by_cases hv : v ∈ A
          · simp [hv]
          · simp only [hv, not_false_eq_true, dif_pos, iff_false]; exact (Fin.castSucc_lt_last _).ne
        have he1B_inc : e1B ∈ GB.inc (Fin.last B.card) := by
          apply (hGB_cut {Fin.last B.card}).2 e1B |>.mpr
          rw [hEqB]; simpa [e1B] using he₁_cut
        have hMB_last1 : MB ∩ GB.inc (Fin.last B.card) = {e1B} := by
          rcases Finset.card_eq_one.mp (hMB_1f (Fin.last B.card)) with ⟨j, hj⟩
          have hmem : e1B ∈ MB ∩ GB.inc (Fin.last B.card) := Finset.mem_inter.mpr ⟨he1B_mem, he1B_inc⟩
          rw [hj, Finset.mem_singleton] at hmem; rw [hj, hmem]
        ext e; simp only [liftMB, Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, hjMB, rfl⟩, hecut⟩
          have hjInc : j ∈ GB.inc (Fin.last B.card) := by
            apply (hGB_cut {Fin.last B.card}).2 j |>.mpr
            rw [hEqB]; exact hecut
          have hmem : j ∈ MB ∩ GB.inc (Fin.last B.card) := Finset.mem_inter.mpr ⟨hjMB, hjInc⟩
          rw [hMB_last1, Finset.mem_singleton] at hmem; rw [hmem]; simp [e1B]
        · rintro rfl
          exact ⟨⟨e1B, he1B_mem, by simp [e1B]⟩, he₁_cut⟩
      let M : Finset (Fin G.m) := liftMA ∪ liftMB
      have he0_M : e₀ ∈ M := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e0A, he0A_mem, by simp [e0A]⟩)
      -- M ∩ G.inc v matches liftMA for v ∈ A and liftMB for v ∈ B
      have hM_eq_MA : ∀ e, e ∉ G.internalE B → (e ∈ M ↔ e ∈ liftMA) := by
        intro e he
        simp only [M, Finset.mem_union]
        constructor
        · rintro (h1 | h2)
          · exact h1
          · by_cases hcut : e ∈ G.cut A
            · have : e ∈ liftMB ∩ G.cut A := Finset.mem_inter.mpr ⟨h2, hcut⟩
              rw [hMB_cutA, Finset.mem_singleton] at this; subst this
              exact (Finset.mem_inter.mp (hMA_cutA ▸ Finset.mem_singleton_self e₁)).1
            · exfalso
              rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
              have hnotA := (eEB j).2
              by_cases hs : G.src (eEB j).1 ∈ A <;> by_cases hd : G.dst (eEB j).1 ∈ A
              · exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hd⟩)
              · exact hcut ((mem_cut_iff G A _).mpr (by simp [hs, hd]))
              · exact hcut ((mem_cut_iff G A _).mpr (by simp [hs, hd]))
              · exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr hd⟩)
        · exact Or.inl
      have hM_eq_MB : ∀ e, e ∉ G.internalE A → (e ∈ M ↔ e ∈ liftMB) := by
        intro e he
        simp only [M, Finset.mem_union]
        constructor
        · rintro (h1 | h2)
          · by_cases hcut : e ∈ G.cut A
            · have : e ∈ liftMA ∩ G.cut A := Finset.mem_inter.mpr ⟨h1, hcut⟩
              rw [hMA_cutA, Finset.mem_singleton] at this; subst this
              exact (Finset.mem_inter.mp (hMB_cutA ▸ Finset.mem_singleton_self e₁)).1
            · exfalso
              rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
              have hnotB := (eEA i).2
              by_cases hs : G.src (eEA i).1 ∈ A <;> by_cases hd : G.dst (eEA i).1 ∈ A
              · exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hd⟩)
              · exact hcut ((mem_cut_iff G A _).mpr (by simp [hs, hd]))
              · exact hcut ((mem_cut_iff G A _).mpr (by simp [hs, hd]))
              · exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hs, Finset.mem_compl.mpr hd⟩)
          · exact h2
        · exact Or.inr
      have hM_1f : G.IsOneFactor M := by
        intro v
        by_cases hv : v ∈ A
        · let v' : Fin (A.card + 1) := (eA.symm ⟨v, hv⟩).castSucc
          have hEq : Finset.univ.filter (fun w : Fin n => qA w ∈ ({v'} : Finset _)) = {v} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, qA, v']
            by_cases hw : w ∈ A
            · simp only [hw, dif_pos]
              exact ⟨fun h => congrArg Subtype.val (eA.symm.injective (Fin.castSucc_injective _ h)),
                     fun h => by subst h; rfl⟩
            · simp only [hw, dif_neg, not_false_eq_true]
              exact ⟨fun h => absurd h.symm (Fin.castSucc_lt_last _).ne, fun h => absurd (h ▸ hv) hw⟩
          have hbij : (M ∩ G.inc v).card = (MA ∩ GA.inc v').card := by
            refine Finset.card_bij (fun e he => eEA.symm ⟨e, ?_⟩) ?_ ?_ ?_
            · intro hin
              have h1 := (Finset.mem_filter.mp hin).2
              rcases (mem_inc_iff_loopless G hC.1 v e).mp (Finset.mem_inter.mp he).2 with hs | hd
              · exact Finset.mem_compl.mp h1.1 (hs ▸ hv)
              · exact Finset.mem_compl.mp h1.2 (hd ▸ hv)
            · intro e he
              rcases Finset.mem_inter.mp he with ⟨heM, heI⟩
              have hnotB : e ∉ G.internalE B := by
                intro hin; have h1 := (Finset.mem_filter.mp hin).2
                rcases (mem_inc_iff_loopless G hC.1 v e).mp heI with hs | hd
                · exact Finset.mem_compl.mp h1.1 (hs ▸ hv)
                · exact Finset.mem_compl.mp h1.2 (hd ▸ hv)
              have heMA := (hM_eq_MA e hnotB).mp heM
              rcases Finset.mem_image.mp heMA with ⟨i, hi, rfl⟩
              refine Finset.mem_inter.mpr ⟨by simpa using hi, ?_⟩
              apply (hGA_cut {v'}).2 _ |>.mpr
              rw [hEq]; simpa only [Equiv.apply_symm_apply] using (show (eEA i).1 ∈ G.cut {v} from heI)
            · intro a _ b _ hab; exact congrArg Subtype.val (eEA.symm.injective hab)
            · intro i hi
              rcases Finset.mem_inter.mp hi with ⟨hiMA, hiInc⟩
              have heI : (eEA i).1 ∈ G.inc v := by
                have := (hGA_cut {v'}).2 i |>.mp hiInc
                rw [hEq] at this; exact this
              refine ⟨(eEA i).1, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiMA), heI⟩, by simp⟩
          rw [hbij, hMA_1f v']
        · have hvB : v ∈ B := Finset.mem_compl.mpr hv
          let v' : Fin (B.card + 1) := (eB.symm ⟨v, hvB⟩).castSucc
          have hEq : Finset.univ.filter (fun w : Fin n => qB w ∈ ({v'} : Finset _)) = {v} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, qB, v']
            by_cases hw : w ∈ B
            · simp only [hw, dif_pos]
              exact ⟨fun h => congrArg Subtype.val (eB.symm.injective (Fin.castSucc_injective _ h)),
                     fun h => by subst h; rfl⟩
            · simp only [hw, dif_neg, not_false_eq_true]
              exact ⟨fun h => absurd h.symm (Fin.castSucc_lt_last _).ne, fun h => absurd (h ▸ hvB) hw⟩
          have hbij : (M ∩ G.inc v).card = (MB ∩ GB.inc v').card := by
            refine Finset.card_bij (fun e he => eEB.symm ⟨e, ?_⟩) ?_ ?_ ?_
            · intro hin
              have h1 := (Finset.mem_filter.mp hin).2
              rcases (mem_inc_iff_loopless G hC.1 v e).mp (Finset.mem_inter.mp he).2 with hs | hd
              · exact hv (hs ▸ h1.1)
              · exact hv (hd ▸ h1.2)
            · intro e he
              rcases Finset.mem_inter.mp he with ⟨heM, heI⟩
              have hnotA : e ∉ G.internalE A := by
                intro hin; have h1 := (Finset.mem_filter.mp hin).2
                rcases (mem_inc_iff_loopless G hC.1 v e).mp heI with hs | hd
                · exact hv (hs ▸ h1.1)
                · exact hv (hd ▸ h1.2)
              have heMB := (hM_eq_MB e hnotA).mp heM
              rcases Finset.mem_image.mp heMB with ⟨j, hj, rfl⟩
              refine Finset.mem_inter.mpr ⟨by simpa using hj, ?_⟩
              apply (hGB_cut {v'}).2 _ |>.mpr
              rw [hEq]; simpa only [Equiv.apply_symm_apply] using (show (eEB j).1 ∈ G.cut {v} from heI)
            · intro a _ b _ hab; exact congrArg Subtype.val (eEB.symm.injective hab)
            · intro j hj
              rcases Finset.mem_inter.mp hj with ⟨hjMB, hjInc⟩
              have heI : (eEB j).1 ∈ G.inc v := by
                have := (hGB_cut {v'}).2 j |>.mp hjInc
                rw [hEq] at this; exact this
              refine ⟨(eEB j).1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjMB), heI⟩, by simp⟩
          rw [hbij, hMB_1f v']
      -- Helper: no 3-edge-cut supported inside A (or B) can be contained in M!
      have hno3_in_A : ∀ Z : Finset (Fin n), Z ⊆ A → (G.cut Z).card = 3 → ¬ G.cut Z ⊆ M := by
        intro Z hZA hZ3 hZM
        let U : Finset (Fin (A.card + 1)) := Z.image qA
        have hU' : Finset.univ.filter (fun v : Fin n => qA v ∈ U) = Z := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Finset.mem_image]
          constructor
          · rintro ⟨w, hwZ, hqw⟩
            have hwA : w ∈ A := hZA hwZ
            by_cases hvA : v ∈ A
            · simp only [qA, hwA, hvA, dif_pos] at hqw
              have hEq : w = v := congrArg Subtype.val (eA.symm.injective (Fin.castSucc_injective _ hqw))
              exact hEq ▸ hwZ
            · simp only [qA, hwA, hvA, dif_pos, dif_neg, not_false_eq_true] at hqw
              exact absurd hqw (Fin.castSucc_lt_last _).ne
          · intro hv; exact ⟨v, hv, rfl⟩
        have hGA3 : (GA.cut U).card = 3 := by rw [(hGA_cut U).1, hU', hZ3]
        apply hMA_no3 U hGA3
        intro i hi
        have heZ : (eEA i).1 ∈ G.cut Z := by
          have := (hGA_cut U).2 i |>.mp hi; rwa [hU'] at this
        have heMA := (hM_eq_MA (eEA i).1 (eEA i).2).mp (hZM heZ)
        rcases Finset.mem_image.mp heMA with ⟨i', hi', hii'⟩
        exact (hinjEA hii') ▸ hi'
      have hno3_in_B : ∀ Z : Finset (Fin n), Z ⊆ B → (G.cut Z).card = 3 → ¬ G.cut Z ⊆ M := by
        intro Z hZB hZ3 hZM
        let U : Finset (Fin (B.card + 1)) := Z.image qB
        have hU' : Finset.univ.filter (fun v : Fin n => qB v ∈ U) = Z := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Finset.mem_image]
          constructor
          · rintro ⟨w, hwZ, hqw⟩
            have hwB : w ∈ B := hZB hwZ
            by_cases hvB : v ∈ B
            · simp only [qB, hwB, hvB, dif_pos] at hqw
              have hEq : w = v := congrArg Subtype.val (eB.symm.injective (Fin.castSucc_injective _ hqw))
              exact hEq ▸ hwZ
            · simp only [qB, hwB, hvB, dif_pos, dif_neg, not_false_eq_true] at hqw
              exact absurd hqw (Fin.castSucc_lt_last _).ne
          · intro hv; exact ⟨v, hv, rfl⟩
        have hGB3 : (GB.cut U).card = 3 := by rw [(hGB_cut U).1, hU', hZ3]
        apply hMB_no3 U hGB3
        intro j hj
        have heZ : (eEB j).1 ∈ G.cut Z := by
          have := (hGB_cut U).2 j |>.mp hj; rwa [hU'] at this
        have heMB := (hM_eq_MB (eEB j).1 (eEB j).2).mp (hZM heZ)
        rcases Finset.mem_image.mp heMB with ⟨j', hj', hjj'⟩
        exact (hinjEB hjj') ▸ hj'
      -- Now verify M contains NO 3-edge-cut of G!
      refine ⟨M, hM_1f, he0_M, fun X₀ hX₀3 hX₀M => ?_⟩
      -- WLOG A ∩ X is odd (swap X₀ with X₀ᶜ if A ∩ X₀ is even)
      have hX₀odd : Odd X₀.card := (cubic_cut_odd_iff G hC X₀).mp (by rw [hX₀3]; exact ⟨1, rfl⟩)
      have h_quad : ∃ X : Finset (Fin n), (G.cut X).card = 3 ∧ G.cut X ⊆ M ∧ Odd (A ∩ X).card := by
        by_cases ho : Odd (A ∩ X₀).card
        · exact ⟨X₀, hX₀3, hX₀M, ho⟩
        · refine ⟨X₀ᶜ, by rw [cut_compl]; exact hX₀3, by rw [cut_compl]; exact hX₀M, ?_⟩
          have hsum : (A ∩ X₀).card + (A ∩ X₀ᶜ).card = A.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
            · rw [Finset.disjoint_left]; intro v h1 h2
              exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
          have hev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
          have hAo := Nat.odd_iff.mp hAodd
          exact Nat.odd_iff.mpr (by omega)
      rcases h_quad with ⟨X, hX3, hXM, hQ1_odd⟩
      let Y := Xᶜ
      let Q1 := A ∩ X; let Q2 := A ∩ Y; let Q3 := B ∩ X; let Q4 := B ∩ Y
      -- If any quadrant is empty, X or Y sits inside A or B -> contradiction!
      by_cases hQ3e : Q3 = ∅
      · have hXA : X ⊆ A := by
          intro v hv; by_contra hvA
          have : v ∈ Q3 := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvA, hv⟩
          rw [hQ3e] at this; exact Finset.notMem_empty v this
        exact hno3_in_A X hXA hX3 hXM
      by_cases hQ4e : Q4 = ∅
      · have hYA : Y ⊆ A := by
          intro v hv; by_contra hvA
          have : v ∈ Q4 := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvA, hv⟩
          rw [hQ4e] at this; exact Finset.notMem_empty v this
        exact hno3_in_A Y hYA (by rw [cut_compl]; exact hX3) (by rw [cut_compl]; exact hXM)
      by_cases hQ1e : Q1 = ∅
      · have hXB : X ⊆ B := by
          intro v hv; apply Finset.mem_compl.mpr; intro hvA
          have : v ∈ Q1 := Finset.mem_inter.mpr ⟨hvA, hv⟩
          rw [hQ1e] at this; exact Finset.notMem_empty v this
        exact hno3_in_B X hXB hX3 hXM
      by_cases hQ2e : Q2 = ∅
      · have hYB : Y ⊆ B := by
          intro v hv; apply Finset.mem_compl.mpr; intro hvA
          have : v ∈ Q2 := Finset.mem_inter.mpr ⟨hvA, hv⟩
          rw [hQ2e] at this; exact Finset.notMem_empty v this
        exact hno3_in_B Y hYB (by rw [cut_compl]; exact hX3) (by rw [cut_compl]; exact hXM)
      have hQ1ne : Q1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ1e
      have hQ2ne : Q2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ2e
      have hQ3ne : Q3.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ3e
      have hQ4ne : Q4.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ4e
      -- Pairwise disjointness of Q1, Q2, Q3, Q4
      have hd12 : Disjoint Q1 Q2 := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have hd13 : Disjoint Q1 Q3 := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
      have hd14 : Disjoint Q1 Q4 := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
      have hd23 : Disjoint Q2 Q3 := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
      have hd24 : Disjoint Q2 Q4 := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
      have hd34 : Disjoint Q3 Q4 := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      -- Properness of all 4 quadrants
      have hQ1nu : Q1 ≠ Finset.univ := fun h => by rcases hQ2ne with ⟨v, hv⟩; exact Finset.disjoint_left.mp hd12 (h ▸ Finset.mem_univ v) hv
      have hQ2nu : Q2 ≠ Finset.univ := fun h => by rcases hQ1ne with ⟨v, hv⟩; exact Finset.disjoint_left.mp hd12 hv (h ▸ Finset.mem_univ v)
      have hQ3nu : Q3 ≠ Finset.univ := fun h => by rcases hQ1ne with ⟨v, hv⟩; exact Finset.disjoint_left.mp hd13 hv (h ▸ Finset.mem_univ v)
      have hQ4nu : Q4 ≠ Finset.univ := fun h => by rcases hQ1ne with ⟨v, hv⟩; exact Finset.disjoint_left.mp hd14 hv (h ▸ Finset.mem_univ v)
      -- Parities of Q2, Q3 (even) and Q4 (odd)
      have hXodd : Odd X.card := (cubic_cut_odd_iff G hC X).mp (by rw [hX3]; exact ⟨1, rfl⟩)
      have hQ12 : Q1.card + Q2.card = A.card := by
        rw [← Finset.card_union_of_disjoint hd12]; congr 1; ext v; simp only [Q1, Q2, Y, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hQ13 : Q1.card + Q3.card = X.card := by
        rw [← Finset.card_union_of_disjoint hd13]; congr 1; ext v; simp only [Q1, Q3, B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hQ34 : Q3.card + Q4.card = B.card := by
        rw [← Finset.card_union_of_disjoint hd34]; congr 1; ext v; simp only [Q3, Q4, Y, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hQ2_ev : Even Q2.card := by
        have h1 : Q1.card % 2 = 1 := Nat.odd_iff.mp hQ1_odd
        have h2 := Nat.odd_iff.mp hAodd; exact Nat.even_iff.mpr (by omega)
      have hQ3_ev : Even Q3.card := by
        have h1 : Q1.card % 2 = 1 := Nat.odd_iff.mp hQ1_odd
        have h2 := Nat.odd_iff.mp hXodd; exact Nat.even_iff.mpr (by omega)
      have hQ4_odd : Odd Q4.card := by
        have h1 := Nat.even_iff.mp hQ3_ev; have h2 := Nat.odd_iff.mp hBodd; exact Nat.odd_iff.mpr (by omega)
      -- The 6 pairwise edge sets between Q1, Q2, Q3, Q4
      let Ea := G.between Q1 Q2; let Eb := G.between Q3 Q4
      let Ec1 := G.between Q1 Q3; let Ec2 := G.between Q2 Q4
      let Ed1 := G.between Q1 Q4; let Ed2 := G.between Q2 Q3
      -- Decompose cuts into pairwise disjoint unions of the 6 sets
      have hcut_Q1 : G.cut Q1 = Ea ∪ Ec1 ∪ Ed1 := by
        ext e; simp only [mem_cut_iff, Finset.mem_union, Ea, Ec1, Ed1, between, Finset.mem_filter, Finset.mem_univ, true_and,
          Q1, Q2, Q3, Q4, B, Y, Finset.mem_inter, Finset.mem_compl]
        by_cases h1 : G.src e ∈ A <;> by_cases h2 : G.src e ∈ X <;>
          by_cases h3 : G.dst e ∈ A <;> by_cases h4 : G.dst e ∈ X <;> simp [h1, h2, h3, h4]
      have hcut_Q2 : G.cut Q2 = Ea ∪ Ec2 ∪ Ed2 := by
        ext e; simp only [mem_cut_iff, Finset.mem_union, Ea, Ec2, Ed2, between, Finset.mem_filter, Finset.mem_univ, true_and,
          Q1, Q2, Q3, Q4, B, Y, Finset.mem_inter, Finset.mem_compl]
        by_cases h1 : G.src e ∈ A <;> by_cases h2 : G.src e ∈ X <;>
          by_cases h3 : G.dst e ∈ A <;> by_cases h4 : G.dst e ∈ X <;> simp [h1, h2, h3, h4]
      have hcut_Q3 : G.cut Q3 = Eb ∪ Ec1 ∪ Ed2 := by
        ext e; simp only [mem_cut_iff, Finset.mem_union, Eb, Ec1, Ed2, between, Finset.mem_filter, Finset.mem_univ, true_and,
          Q1, Q2, Q3, Q4, B, Y, Finset.mem_inter, Finset.mem_compl]
        by_cases h1 : G.src e ∈ A <;> by_cases h2 : G.src e ∈ X <;>
          by_cases h3 : G.dst e ∈ A <;> by_cases h4 : G.dst e ∈ X <;> simp [h1, h2, h3, h4]
      have hcut_Q4 : G.cut Q4 = Eb ∪ Ec2 ∪ Ed1 := by
        ext e; simp only [mem_cut_iff, Finset.mem_union, Eb, Ec2, Ed1, between, Finset.mem_filter, Finset.mem_univ, true_and,
          Q1, Q2, Q3, Q4, B, Y, Finset.mem_inter, Finset.mem_compl]
        by_cases h1 : G.src e ∈ A <;> by_cases h2 : G.src e ∈ X <;>
          by_cases h3 : G.dst e ∈ A <;> by_cases h4 : G.dst e ∈ X <;> simp [h1, h2, h3, h4]
      have hcut_A_eq : G.cut A = Ec1 ∪ Ec2 ∪ Ed1 ∪ Ed2 := by
        ext e; simp only [mem_cut_iff, Finset.mem_union, Ec1, Ec2, Ed1, Ed2, between, Finset.mem_filter, Finset.mem_univ, true_and,
          Q1, Q2, Q3, Q4, B, Y, Finset.mem_inter, Finset.mem_compl]
        by_cases h1 : G.src e ∈ A <;> by_cases h2 : G.src e ∈ X <;>
          by_cases h3 : G.dst e ∈ A <;> by_cases h4 : G.dst e ∈ X <;> simp [h1, h2, h3, h4]
      have hcut_X_eq : G.cut X = Ea ∪ Eb ∪ Ed1 ∪ Ed2 := by
        ext e; simp only [mem_cut_iff, Finset.mem_union, Ea, Eb, Ed1, Ed2, between, Finset.mem_filter, Finset.mem_univ, true_and,
          Q1, Q2, Q3, Q4, B, Y, Finset.mem_inter, Finset.mem_compl]
        by_cases h1 : G.src e ∈ A <;> by_cases h2 : G.src e ∈ X <;>
          by_cases h3 : G.dst e ∈ A <;> by_cases h4 : G.dst e ∈ X <;> simp [h1, h2, h3, h4]
      -- Pairwise disjointness among the 6 edge sets
      have hE_ac1 : Disjoint Ea Ec1 := between_disj_right G Q1 Q2 Q3 hd23 hd12 hd13
      have hE_ad1 : Disjoint Ea Ed1 := between_disj_right G Q1 Q2 Q4 hd24 hd12 hd14
      have hE_c1d1 : Disjoint Ec1 Ed1 := between_disj_right G Q1 Q3 Q4 hd34 hd13 hd14
      have hE_ac2 : Disjoint Ea Ec2 := by dsimp only [Ea, Ec2]; rw [between_comm G Q1 Q2]; exact between_disj_right G Q2 Q1 Q4 hd14 hd12.symm hd24
      have hE_ad2 : Disjoint Ea Ed2 := by dsimp only [Ea, Ed2]; rw [between_comm G Q1 Q2]; exact between_disj_right G Q2 Q1 Q3 hd13 hd12.symm hd23
      have hE_c2d2 : Disjoint Ec2 Ed2 := between_disj_right G Q2 Q4 Q3 hd34.symm hd24 hd23
      have hE_bc1 : Disjoint Eb Ec1 := by dsimp only [Eb, Ec1]; rw [between_comm G Q1 Q3]; exact between_disj_right G Q3 Q4 Q1 hd14.symm hd34 hd13.symm
      have hE_bd2 : Disjoint Eb Ed2 := by dsimp only [Eb, Ed2]; rw [between_comm G Q2 Q3]; exact between_disj_right G Q3 Q4 Q2 hd24.symm hd34 hd23.symm
      have hE_c1d2 : Disjoint Ec1 Ed2 := by dsimp only [Ec1, Ed2]; rw [between_comm G Q1 Q3, between_comm G Q2 Q3]; exact between_disj_right G Q3 Q1 Q2 hd12 hd13.symm hd23.symm
      have hE_bc2 : Disjoint Eb Ec2 := by dsimp only [Eb, Ec2]; rw [between_comm G Q3 Q4, between_comm G Q2 Q4]; exact between_disj_right G Q4 Q3 Q2 hd23.symm hd34.symm hd24.symm
      have hE_bd1 : Disjoint Eb Ed1 := by dsimp only [Eb, Ed1]; rw [between_comm G Q3 Q4, between_comm G Q1 Q4]; exact between_disj_right G Q4 Q3 Q1 hd13.symm hd34.symm hd14.symm
      have hE_c2d1 : Disjoint Ec2 Ed1 := by dsimp only [Ec2, Ed1]; rw [between_comm G Q2 Q4, between_comm G Q1 Q4]; exact between_disj_right G Q4 Q2 Q1 hd12.symm hd24.symm hd14.symm
      have hE_ab : Disjoint Ea Eb := between_disj_four G Q1 Q3 Q2 Q4 hd13 hd12 hd14 hd23.symm hd34
      have hE_c1c2 : Disjoint Ec1 Ec2 := between_disj_four G Q1 Q2 Q3 Q4 hd12 hd13 hd14 hd23 hd24
      have hE_d1d2 : Disjoint Ed1 Ed2 := between_disj_four G Q1 Q2 Q4 Q3 hd12 hd14 hd13 hd24 hd23
      -- Cardinality equations
      have hcQ1 : (G.cut Q1).card = Ea.card + Ec1.card + Ed1.card := by
        rw [hcut_Q1, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE_ad1, hE_c1d1⟩),
            Finset.card_union_of_disjoint hE_ac1]
      have hcQ2 : (G.cut Q2).card = Ea.card + Ec2.card + Ed2.card := by
        rw [hcut_Q2, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE_ad2, hE_c2d2⟩),
            Finset.card_union_of_disjoint hE_ac2]
      have hcQ3 : (G.cut Q3).card = Eb.card + Ec1.card + Ed2.card := by
        rw [hcut_Q3, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE_bd2, hE_c1d2⟩),
            Finset.card_union_of_disjoint hE_bc1]
      have hcQ4 : (G.cut Q4).card = Eb.card + Ec2.card + Ed1.card := by
        rw [hcut_Q4, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE_bd1, hE_c2d1⟩),
            Finset.card_union_of_disjoint hE_bc2]
      have hcA : Ec1.card + Ec2.card + Ed1.card + Ed2.card = 3 := by
        rw [← hAcut, hcut_A_eq,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hE_c1d2, hE_c2d2⟩, hE_d1d2⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE_c1d1, hE_c2d1⟩),
            Finset.card_union_of_disjoint hE_c1c2]
      have hcX : Ea.card + Eb.card + Ed1.card + Ed2.card = 3 := by
        rw [← hX3, hcut_X_eq,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hE_ad2, hE_bd2⟩, hE_d1d2⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE_ad1, hE_bd1⟩),
            Finset.card_union_of_disjoint hE_ab]
      have hQ1_ge3 : 3 ≤ (G.cut Q1).card := cubic_2ec_odd_cut_ge_three G hC h2 Q1 hQ1ne hQ1nu hQ1_odd
      have hQ4_ge3 : 3 ≤ (G.cut Q4).card := cubic_2ec_odd_cut_ge_three G hC h2 Q4 hQ4ne hQ4nu hQ4_odd
      have hQ2_ge2 : 2 ≤ (G.cut Q2).card := h2 Q2 hQ2ne hQ2nu
      have hQ3_ge2 : 2 ≤ (G.cut Q3).card := h2 Q3 hQ3ne hQ3nu
      have hd2_zero : Ed2.card = 0 := by omega
      have hEd2_empty : Ed2 = ∅ := Finset.card_eq_zero.mp hd2_zero
      -- M intersections with cuts!
      have hEa_subM : Ea ⊆ M := fun e he => hXM (by rw [hcut_X_eq]; simp [he])
      have hEb_subM : Eb ⊆ M := fun e he => hXM (by rw [hcut_X_eq]; simp [he])
      have hEd1_subM : Ed1 ⊆ M := fun e he => hXM (by rw [hcut_X_eq]; simp [he])
      have hMC_card1 : (M ∩ G.cut A).card = 1 := by
        have hEq : M ∩ G.cut A = {e₁} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨heM, hecut⟩
            have hnotB : e ∉ G.internalE B := by
              intro hin; have h1 := (Finset.mem_filter.mp hin).2
              exact (mem_cut_iff G A e).mp hecut (by simp [Finset.mem_compl.mp h1.1, Finset.mem_compl.mp h1.2])
            have heMA := (hM_eq_MA e hnotB).mp heM
            have : e ∈ liftMA ∩ G.cut A := Finset.mem_inter.mpr ⟨heMA, hecut⟩
            rwa [hMA_cutA, Finset.mem_singleton] at this
          · rintro rfl
            exact ⟨Finset.mem_union_left _ (Finset.mem_inter.mp (hMA_cutA ▸ Finset.mem_singleton_self e₁)).1, he₁_cut⟩
        rw [hEq, Finset.card_singleton]
      have hMC_sum : (M ∩ Ec1).card + (M ∩ Ec2).card + Ed1.card = 1 := by
        have hEq : M ∩ G.cut A = (M ∩ Ec1) ∪ (M ∩ Ec2) ∪ Ed1 := by
          rw [hcut_A_eq, hEd2_empty, Finset.union_empty]
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hM, h⟩ => by rcases h with (h | h) | h; exact Or.inl (Or.inl ⟨hM, h⟩); exact Or.inl (Or.inr ⟨hM, h⟩); exact Or.inr h,
                 fun h => by rcases h with (⟨hM, h⟩ | ⟨hM, h⟩) | h; exact ⟨hM, Or.inl (Or.inl h)⟩; exact ⟨hM, Or.inl (Or.inr h)⟩; exact ⟨hEd1_subM h, Or.inr h⟩⟩
        rw [← hMC_card1, hEq,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right hE_c1d1,
               Finset.disjoint_of_subset_left Finset.inter_subset_right hE_c2d1⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right hE_c1c2))]
      have hMQ2_ev : Even (Ea.card + (M ∩ Ec2).card) := by
        have h1 := (oneFactor_cut_even_iff G hM_1f Q2).mpr hQ2_ev
        have hEq : M ∩ G.cut Q2 = Ea ∪ (M ∩ Ec2) := by
          rw [hcut_Q2, hEd2_empty, Finset.union_empty]
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hM, h⟩ => by rcases h with h | h; exact Or.inl h; exact Or.inr ⟨hM, h⟩,
                 fun h => by rcases h with h | ⟨hM, h⟩; exact ⟨hEa_subM h, Or.inl h⟩; exact ⟨hM, Or.inr h⟩⟩
        rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.inter_subset_right hE_ac2)] at h1
        exact h1
      have hMQ3_ev : Even (Eb.card + (M ∩ Ec1).card) := by
        have h1 := (oneFactor_cut_even_iff G hM_1f Q3).mpr hQ3_ev
        have hEq : M ∩ G.cut Q3 = Eb ∪ (M ∩ Ec1) := by
          rw [hcut_Q3, hEd2_empty, Finset.union_empty]
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hM, h⟩ => by rcases h with h | h; exact Or.inl h; exact Or.inr ⟨hM, h⟩,
                 fun h => by rcases h with h | ⟨hM, h⟩; exact ⟨hEb_subM h, Or.inl h⟩; exact ⟨hM, Or.inr h⟩⟩
        rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.inter_subset_right hE_bc1)] at h1
        exact h1
      have hm1_le : (M ∩ Ec1).card ≤ Ec1.card := Finset.card_le_card Finset.inter_subset_right
      have hm2_le : (M ∩ Ec2).card ≤ Ec2.card := Finset.card_le_card Finset.inter_subset_right
      have hparQ2 := Nat.even_iff.mp hMQ2_ev
      have hparQ3 := Nat.even_iff.mp hMQ3_ev
      -- Pure arithmetic leaves ONLY two cases: (M ∩ Ec1).card = Ec1.card = 1 OR (M ∩ Ec2).card = Ec2.card = 1!
      have hcases : (Ed1.card = 0 ∧ (M ∩ Ec1).card = Ec1.card) ∨ (Ed1.card = 0 ∧ (M ∩ Ec2).card = Ec2.card) := by
        omega
      rcases hcases with ⟨hd1_0, hm1_eq⟩ | ⟨hd1_0, hm2_eq⟩
      · have hEc1_subM : Ec1 ⊆ M := by
          have hEq : M ∩ Ec1 = Ec1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hm1_eq.symm)
          intro e he; rw [← hEq] at he; exact (Finset.mem_inter.mp he).1
        have hEd1_empty : Ed1 = ∅ := Finset.card_eq_zero.mp hd1_0
        have hQ1_subM : G.cut Q1 ⊆ M := by
          rw [hcut_Q1, hEd1_empty, Finset.union_empty]
          exact Finset.union_subset hEa_subM hEc1_subM
        have hQ1_3 : (G.cut Q1).card = 3 := by omega
        exact hno3_in_A Q1 Finset.inter_subset_left hQ1_3 hQ1_subM
      · have hEc2_subM : Ec2 ⊆ M := by
          have hEq : M ∩ Ec2 = Ec2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hm2_eq.symm)
          intro e he; rw [← hEq] at he; exact (Finset.mem_inter.mp he).1
        have hEd1_empty : Ed1 = ∅ := Finset.card_eq_zero.mp hd1_0
        have hQ4_subM : G.cut Q4 ⊆ M := by
          rw [hcut_Q4, hEd1_empty, Finset.union_empty]
          exact Finset.union_subset hEb_subM hEc2_subM
        have hQ4_3 : (G.cut Q4).card = 3 := by omega
        exact hno3_in_B Q4 Finset.inter_subset_left hQ4_3 hQ4_subM
    · -- No nontrivial 3-edge-cut: any 1-factor containing e₀ avoids all 3-edge-cuts!
      push Not at hnt
      rcases exists_oneFactor_containing_edge G hC h2 e₀ with ⟨M, hM_1f, he0_M⟩
      refine ⟨M, hM_1f, he0_M, fun S hS3 hSM => ?_⟩
      have hsmall : S.card < 2 ∨ Sᶜ.card < 2 := by
        by_cases h1 : 2 ≤ S.card
        · right; exact hnt S hS3 h1
        · left; omega
      rcases hsmall with hSlt | hSclt
      · by_cases hS0 : S.card = 0
        · have : S = ∅ := Finset.card_eq_zero.mp hS0
          rw [this, cut_empty, Finset.card_empty] at hS3; omega
        · have hS1 : S.card = 1 := by omega
          rcases Finset.card_eq_one.mp hS1 with ⟨v, rfl⟩
          have h1 := hM_1f v
          have hEq : M ∩ G.inc v = G.inc v := Finset.inter_eq_right.mpr hSM
          rw [hEq] at h1
          change (G.inc v).card = 3 at hS3; omega
      · by_cases hSc0 : Sᶜ.card = 0
        · have : Sᶜ = ∅ := Finset.card_eq_zero.mp hSc0
          rw [← cut_compl, this, cut_empty, Finset.card_empty] at hS3; omega
        · have hSc1 : Sᶜ.card = 1 := by omega
          rcases Finset.card_eq_one.mp hSc1 with ⟨v, hv⟩
          have h1 := hM_1f v
          rw [← cut_compl, hv] at hS3 hSM
          have hEq : M ∩ G.inc v = G.inc v := Finset.inter_eq_right.mpr hSM
          rw [hEq] at h1
          change (G.inc v).card = 3 at hS3; omega

/-! ## Section 5: Lifting `Z2 x Z2`-Flow & Main Theorem -/

lemma exists_tJoin_in_component {n : ℕ} (G : MGraph n) (hL : G.Loopless) (F : Finset (Fin G.m)) :
    ∀ (k : ℕ) (D : Finset (Fin n)), D.card = 2 * k →
      (∀ u ∈ D, ∀ v ∈ D, Relation.ReflTransGen (G.EdgeAdj F) u v) →
      ∃ J ⊆ F, ∀ x : Fin n, Odd (J ∩ G.inc x).card ↔ x ∈ D := by
  intro k
  induction k with
  | zero =>
    intro D hD _
    have hemp : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hemp
    refine ⟨∅, Finset.empty_subset F, fun x => by simp⟩
  | succ k ih =>
    intro D hD hconn
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    rcases hDne with ⟨u, hu⟩
    have hD1 : (D.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
    rcases hD1 with ⟨v, hv⟩
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvD : v ∈ D := (Finset.mem_erase.mp hv).2
    let D' := (D.erase u).erase v
    have hD'card : D'.card = 2 * k := by
      dsimp [D']; rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]; omega
    have hD'sub : D' ⊆ D := (Finset.erase_subset v _).trans (Finset.erase_subset u D)
    rcases ih D' hD'card (fun a ha b hb => hconn a (hD'sub ha) b (hD'sub hb)) with ⟨J', hJ'F, hJ'⟩
    rcases walk_parity G hL F (hconn u hu v hvD) with ⟨P, hPF, hP⟩
    refine ⟨symmDiff J' P, ?_, fun x => ?_⟩
    · intro e he
      rw [Finset.mem_symmDiff] at he
      rcases he with ⟨h1, _⟩ | ⟨h2, _⟩; exact hJ'F h1; exact hPF h2
    · have hp := card_symmDiff_inter_parity J' P (G.inc x)
      have hPx := Nat.even_iff.mp (hP x)
      rw [Nat.odd_iff]
      by_cases hxu : x = u
      · subst hxu
        have hxnot : x ∉ D' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hJ'ev : Even (J' ∩ G.inc x).card := Nat.not_odd_iff_even.mp (fun ho => hxnot ((hJ' x).mp ho))
        have hJ'0 := Nat.even_iff.mp hJ'ev
        simp only [hu, iff_true]
        simp only [↓reduceIte, hvu.symm] at hPx
        omega
      · by_cases hxv : x = v
        · subst hxv
          have hxnot : x ∉ D' := fun h => (Finset.mem_erase.mp h).1 rfl
          have hJ'ev : Even (J' ∩ G.inc x).card := Nat.not_odd_iff_even.mp (fun ho => hxnot ((hJ' x).mp ho))
          have hJ'0 := Nat.even_iff.mp hJ'ev
          simp only [hvD, iff_true]
          simp only [hxu, ↓reduceIte] at hPx
          omega
        · have hxiff : x ∈ D' ↔ x ∈ D := by
            simp only [D', Finset.mem_erase, ne_eq, hxu, hxv, not_false_eq_true, true_and]
          rw [← hxiff, ← hJ' x, Nat.odd_iff]
          simp only [hxu, hxv, ↓reduceIte] at hPx
          omega

/-- Connected bridgeless cubic multigraph theorem (Máčajová–Škoviera 2005 Thm 4.2):
    there exist a 1-factor `M` and two `Z2`-flows `E₁, E₂` covering `M`. -/
theorem connected_cubic_good {n : ℕ} (G : MGraph n) (hn : 0 < n) (hC : G.IsCubic) (h2 : G.Is2EdgeConn) :
    ∃ M E₁ E₂ : Finset (Fin G.m),
      G.IsOneFactor M ∧ G.IsZ2Flow E₁ ∧ G.IsZ2Flow E₂ ∧ ∀ e ∈ M, e ∈ E₁ ∨ e ∈ E₂ := by
  have hm_pos : 0 < G.m := by
    have h := handshake_loopless G hC.1
    have h3 : ∑ v : Fin n, (G.inc v).card = 3 * n := by
      rw [Finset.sum_const_nat (fun v _ => hC.2 v), Finset.card_univ, Fintype.card_fin, mul_comm]
    omega
  rcases exists_oneFactor_avoiding_threeCuts n G hC h2 ⟨0, hm_pos⟩ with ⟨M, hM_1f, _, hM_no3⟩
  let F : Finset (Fin G.m) := Finset.univ \ M
  let HF : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ G.EdgeAdj F u v
      symm := ⟨fun _ _ ⟨hne, e, heF, hp⟩ => ⟨hne.symm, e, heF, hp.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let r := Fintype.card HF.ConnectedComponent
  let eComp : Fin r ≃ HF.ConnectedComponent := (Fintype.equivFin HF.ConnectedComponent).symm
  let compOf : Fin n → Fin r := fun v => eComp.symm (HF.connectedComponentMk v)
  let eM : Fin M.card ≃ {e : Fin G.m // e ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let Q : MGraph r :=
    { m := M.card
      src := fun i => compOf (G.src (eM i).1)
      dst := fun i => compOf (G.dst (eM i).1) }
  -- Verify Q.No13Cut
  have hQ_no13 : Q.No13Cut := by
    intro S' hS'ne hS'nu
    let S : Finset (Fin n) := Finset.univ.filter (fun v => compOf v ∈ S')
    have hcomp_surj : Function.Surjective compOf := by
      intro c
      rcases (eComp c).exists_rep with ⟨v, hv⟩
      exact ⟨v, by dsimp [compOf]; rw [show HF.connectedComponentMk v = eComp c from hv, eComp.symm_apply_apply]⟩
    have hSne : S.Nonempty := by
      rcases hS'ne with ⟨c, hc⟩; rcases hcomp_surj c with ⟨v, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩⟩
    have hSnu : S ≠ Finset.univ := by
      intro h; apply hS'nu; ext c; simp only [Finset.mem_univ, iff_true]
      rcases hcomp_surj c with ⟨v, rfl⟩
      have : v ∈ S := by rw [h]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp this).2
    have hcutS_subM : G.cut S ⊆ M := by
      intro e he
      by_contra henotM
      have heF : e ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, henotM⟩
      have hadj : HF.Adj (G.src e) (G.dst e) := ⟨hC.1 e, e, heF, Or.inl ⟨rfl, rfl⟩⟩
      have hsame : compOf (G.src e) = compOf (G.dst e) := by
        dsimp [compOf]; congr 1
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
      exact (mem_cut_iff G S e).mp he (by simp [S, hsame])
    have hcut_eq : (Q.cut S').card = (G.cut S).card := by
      refine Finset.card_bij (fun i _ => (eM i).1) ?_ (fun a _ b _ hab => eM.injective (Subtype.ext hab)) ?_
      · intro i hi
        rw [mem_cut_iff] at hi ⊢
        simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro e he
        refine ⟨eM.symm ⟨e, hcutS_subM he⟩, ?_, by simp⟩
        rw [mem_cut_iff] at he ⊢
        simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        simpa using he
    rw [hcut_eq]
    exact ⟨h2 S hSne hSnu, fun h3 => hM_no3 S h3 hcutS_subM⟩
  -- Get nowhere-zero Z2 x Z2 flow on Q!
  rcases exists_nz_fourFlow r Q hQ_no13 with ⟨ψ₁, ψ₂, hψ₁, hψ₂, hψ_cov⟩
  -- Lift any Z2-flow ψ on Q to a Z2-flow E on G with E ∩ M = ψ.image eM
  have hlift_flow : ∀ ψ : Finset (Fin Q.m), Q.IsZ2Flow ψ →
      ∃ E : Finset (Fin G.m), G.IsZ2Flow E ∧ ∀ i : Fin Q.m, i ∈ ψ → (eM i).1 ∈ E := by
    intro ψ hψ
    let Mψ : Finset (Fin G.m) := ψ.image (fun i => (eM i).1)
    have hMψ_subM : Mψ ⊆ M := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact (eM i).2
    let K : Fin r → Finset (Fin n) := fun c => Finset.univ.filter (fun v => compOf v = c)
    let D : Fin r → Finset (Fin n) := fun c => (K c).filter (fun v => (Mψ ∩ G.inc v).card = 1)
    have hD_even : ∀ c : Fin r, Even (D c).card := by
      intro c
      have hhs := sum_deg_eq_two_internal_add_cut G Mψ (K c)
      have hsumD : ∑ v ∈ K c, (Mψ ∩ G.inc v).card = (D c).card := by
        have hle1 : ∀ v ∈ K c, (Mψ ∩ G.inc v).card = if (Mψ ∩ G.inc v).card = 1 then 1 else 0 := by
          intro v _
          have hle : (Mψ ∩ G.inc v).card ≤ 1 := by
            calc (Mψ ∩ G.inc v).card ≤ (M ∩ G.inc v).card :=
                  Finset.card_le_card (Finset.inter_subset_inter_right hMψ_subM)
              _ = 1 := hM_1f v
          by_cases h1 : (Mψ ∩ G.inc v).card = 1
          · rw [if_pos h1, h1]
          · rw [if_neg h1]; omega
        rw [Finset.sum_congr rfl hle1, ← Finset.card_filter]
      have hcut_eq : (Mψ ∩ G.cut (K c)).card = (ψ ∩ Q.inc c).card := by
        refine Finset.card_bij (fun e he => eM.symm ⟨e, hMψ_subM (Finset.mem_inter.mp he).1⟩) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_inter.mp he with ⟨h1, h2⟩
          rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
          refine Finset.mem_inter.mpr ⟨by simpa using hi, ?_⟩
          rw [inc, mem_cut_iff]
          rw [mem_cut_iff] at h2
          simp only [Q, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h2 ⊢
          simpa using h2
        · intro a _ b _ hab; exact congrArg Subtype.val (eM.symm.injective hab)
        · intro i hi
          rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
          refine ⟨(eM i).1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hi1, ?_⟩, by simp⟩
          rw [mem_cut_iff]
          rw [inc, mem_cut_iff] at hi2
          simp only [Q, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi2 ⊢
          exact hi2
      rw [hsumD, hcut_eq] at hhs
      have hev := Nat.even_iff.mp (hψ c)
      rw [Nat.even_iff]; omega
    have hD_conn : ∀ c : Fin r, ∀ u ∈ D c, ∀ v ∈ D c, Relation.ReflTransGen (G.EdgeAdj F) u v := by
      intro c u hu v hv
      have huK := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hvK := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hmk : HF.connectedComponentMk u = HF.connectedComponentMk v :=
        eComp.symm.injective (huK.trans hvK.symm)
      rcases SimpleGraph.ConnectedComponent.exact hmk with ⟨p⟩
      suffices ∀ a b : Fin n, HF.Walk a b → Relation.ReflTransGen (G.EdgeAdj F) a b from this u v p
      intro a b q
      induction q with
      | nil => exact Relation.ReflTransGen.refl
      | cons hadj _ ih => exact Relation.ReflTransGen.head hadj.2 ih
    have hexJ : ∀ c : Fin r, ∃ J ⊆ F, ∀ x : Fin n, Odd (J ∩ G.inc x).card ↔ x ∈ D c := by
      intro c
      rcases hD_even c with ⟨k, hk⟩
      exact exists_tJoin_in_component G hC.1 F k (D c) (by omega) (hD_conn c)
    choose Jc hJcF hJc_odd using hexJ
    -- Fold symmDiff of Jc over Finset.univ
    have hfold : ∀ s : Finset (Fin r),
        ∃ J ⊆ F, ∀ x : Fin n, Odd (J ∩ G.inc x).card ↔ (compOf x ∈ s ∧ (Mψ ∩ G.inc x).card = 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨∅, Finset.empty_subset F, fun x => by simp⟩
      | @insert c s hcs ih =>
        rcases ih with ⟨J', hJ'F, hJ'⟩
        refine ⟨symmDiff J' (Jc c), ?_, fun x => ?_⟩
        · intro e he; rw [Finset.mem_symmDiff] at he
          rcases he with ⟨h1, _⟩ | ⟨h2, _⟩; exact hJ'F h1; exact hJcF c h2
        · have hp := card_symmDiff_inter_parity J' (Jc c) (G.inc x)
          have h1 := hJ' x
          have h2 := hJc_odd c x
          have hxD : x ∈ D c ↔ compOf x = c ∧ (Mψ ∩ G.inc x).card = 1 := by
            simp [D, K]
          rw [hxD] at h2
          by_cases hxc : compOf x = c
          · have hnot : compOf x ∉ s := fun h => hcs (hxc ▸ h)
            have hJ'ev : Even (J' ∩ G.inc x).card := Nat.not_odd_iff_even.mp (fun ho => hnot ((h1.mp ho).1))
            have hJ'0 := Nat.even_iff.mp hJ'ev
            simp only [hxc, true_and] at h2
            simp only [Finset.mem_insert, hxc, true_or, true_and]
            rw [Nat.odd_iff, ← h2, Nat.odd_iff]
            omega
          · have hJcev : Even (Jc c ∩ G.inc x).card := Nat.not_odd_iff_even.mp (fun ho => hxc (h2.mp ho).1)
            have hJc0 := Nat.even_iff.mp hJcev
            simp only [Finset.mem_insert, hxc, false_or]
            rw [Nat.odd_iff, ← h1, Nat.odd_iff]
            omega
    rcases hfold Finset.univ with ⟨J, hJF, hJ⟩
    have hdisjMJ : Disjoint Mψ J := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp (hJF he2)).2 (hMψ_subM he1)
    refine ⟨Mψ ∪ J, fun x => ?_, fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
    have hEq : (Mψ ∪ J) ∩ G.inc x = (Mψ ∩ G.inc x) ∪ (J ∩ G.inc x) := Finset.union_inter_distrib_right _ _ _
    have hdisj : Disjoint (Mψ ∩ G.inc x) (J ∩ G.inc x) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjMJ)
    rw [hEq, Finset.card_union_of_disjoint hdisj]
    have hle1 : (Mψ ∩ G.inc x).card ≤ 1 := by
      calc (Mψ ∩ G.inc x).card ≤ (M ∩ G.inc x).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hMψ_subM)
        _ = 1 := hM_1f x
    have hxJ := hJ x
    simp only [Finset.mem_univ, true_and] at hxJ
    rw [Nat.even_iff]
    by_cases h1 : (Mψ ∩ G.inc x).card = 1
    · have ho := Nat.odd_iff.mp (hxJ.mpr h1); omega
    · have hev : Even (J ∩ G.inc x).card := Nat.not_odd_iff_even.mp (fun ho => h1 (hxJ.mp ho))
      have h0 := Nat.even_iff.mp hev; omega
  rcases hlift_flow ψ₁ hψ₁ with ⟨E₁, hE₁, hE₁M⟩
  rcases hlift_flow ψ₂ hψ₂ with ⟨E₂, hE₂, hE₂M⟩
  refine ⟨M, E₁, E₂, hM_1f, hE₁, hE₂, fun e heM => ?_⟩
  let i : Fin Q.m := eM.symm ⟨e, heM⟩
  have hei : (eM i).1 = e := by simp [i]
  rcases hψ_cov i with h1 | h2
  · left; exact hei ▸ hE₁M i h1
  · right; exact hei ▸ hE₂M i h2

end MGraph

/-- Any finite bridgeless 3-regular simple graph on `Fin n` admits a 1-factor `M`
    and two even subgraphs `E₁, E₂` covering `M`. -/
noncomputable def sgNeighbors {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (H.Adj v) (Classical.decPred _) Finset.univ

@[simp] lemma mem_sgNeighbors {n : ℕ} (H : SimpleGraph (Fin n)) (v w : Fin n) :
    w ∈ sgNeighbors H v ↔ H.Adj v w := by
  unfold sgNeighbors; simp

theorem simpleGraph_cubic_good :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v, (sgNeighbors H v).card = 3) → (∀ e ∈ H.edgeSet, ¬ H.IsBridge e) →
      ∃ M E₁ E₂ : SimpleGraph (Fin n),
        M ≤ H ∧ E₁ ≤ H ∧ E₂ ≤ H ∧
        (∀ v, (sgNeighbors M v).card = 1) ∧
        (∀ v, Even (sgNeighbors E₁ v).card) ∧
        (∀ v, Even (sgNeighbors E₂ v).card) ∧
        (∀ u v, M.Adj u v → E₁.Adj u v ∨ E₂.Adj u v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hreg hbr
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨⊥, ⊥, ⊥, bot_le, bot_le, bot_le, fun v => Fin.elim0 v,
        fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun u => Fin.elim0 u⟩
    · -- Check if H is disconnected
      by_cases hdisc : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
          ∀ u ∈ S, ∀ v ∉ S, ¬ H.Adj u v
      · rcases hdisc with ⟨S, hSne, hSnu, hnoCross⟩
        let T := Sᶜ
        have hTne : T.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro h; apply hSnu
          ext v; simp only [Finset.mem_univ, iff_true]; by_contra hv
          have : v ∈ T := Finset.mem_compl.mpr hv; rw [h] at this; exact Finset.notMem_empty v this
        have hsum : S.card + T.card = n := (Finset.card_add_card_compl S).trans (Fintype.card_fin n)
        have hSlt : S.card < n := by have := Finset.card_pos.mpr hTne; omega
        have hTlt : T.card < n := by have := Finset.card_pos.mpr hSne; omega
        have hside : ∀ (X : Finset (Fin n)) (hXlt : X.card < n)
            (hXclosed : ∀ u ∈ X, ∀ v ∉ X, ¬ H.Adj u v),
            let eX : Fin X.card ≃ {v : Fin n // v ∈ X} := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
            let HX : SimpleGraph (Fin X.card) :=
              { Adj := fun a b => H.Adj (eX a).1 (eX b).1
                symm := ⟨fun _ _ h => h.symm⟩
                loopless := ⟨fun a h => H.loopless.irrefl (eX a).1 h⟩ }
            (∀ a, (sgNeighbors HX a).card = 3) ∧ ∀ e ∈ HX.edgeSet, ¬ HX.IsBridge e := by
          intro X _ hXclosed eX HX
          refine ⟨fun a => ?_, fun e he hB => ?_⟩
          · have hEq : (sgNeighbors HX a).card = (sgNeighbors H (eX a).1).card := by
              refine Finset.card_bij (fun b _ => (eX b).1) ?_
                (fun x _ y _ hxy => eX.injective (Subtype.ext hxy)) ?_
              · intro b hb; rw [mem_sgNeighbors] at hb ⊢; exact hb
              · intro w hw
                rw [mem_sgNeighbors] at hw
                have hwX : w ∈ X := by
                  by_contra hnot; exact hXclosed (eX a).1 (eX a).2 w hnot hw
                exact ⟨eX.symm ⟨w, hwX⟩, by rw [mem_sgNeighbors]; simpa [HX] using hw, by simp⟩
            rw [hEq]; exact hreg (eX a).1
          · induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.isBridge_iff] at hB
              have heH : s((eX a).1, (eX b).1) ∈ H.edgeSet := he
              have hnotB := hbr s((eX a).1, (eX b).1) heH
              rw [SimpleGraph.isBridge_iff] at hnotB
              push Not at hnotB
              apply hB
              rcases hnotB with ⟨p⟩
              -- Every vertex along p stays in X because no edge leaves X!
              suffices ∀ (u v : Fin n) (q : (H.deleteEdges {s((eX a).1, (eX b).1)}).Walk u v),
                  (hu : u ∈ X) → (hv : v ∈ X) →
                  (HX.deleteEdges {s(a, b)}).Reachable (eX.symm ⟨u, hu⟩) (eX.symm ⟨v, hv⟩) by
                simpa using this (eX a).1 (eX b).1 p (eX a).2 (eX b).2
              intro u v q
              induction q with
              | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
              | @cons u w v hadj q' ihq =>
                intro hu hv
                have hwX : w ∈ X := by
                  by_contra hnot; exact hXclosed u hu w hnot hadj.1
                have hadjX : (HX.deleteEdges {s(a, b)}).Adj (eX.symm ⟨u, hu⟩) (eX.symm ⟨w, hwX⟩) := by
                  refine ⟨by simp [HX, hadj.1], fun hmem => hadj.2 ?_⟩
                  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
                  refine ⟨?_, hadj.1.ne⟩
                  rcases hmem.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact ⟨by simpa using congrArg (fun z => (eX z).1) h1,
                                 by simpa using congrArg (fun z => (eX z).1) h2⟩
                  · right; exact ⟨by simpa using congrArg (fun z => (eX z).1) h1,
                                  by simpa using congrArg (fun z => (eX z).1) h2⟩
                exact (SimpleGraph.Adj.reachable hadjX).trans (ihq hwX hv)
        let eS : Fin S.card ≃ {v : Fin n // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let eT : Fin T.card ≃ {v : Fin n // v ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
        let HS : SimpleGraph (Fin S.card) :=
          { Adj := fun a b => H.Adj (eS a).1 (eS b).1, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun a h => H.loopless.irrefl _ h⟩ }
        let HT : SimpleGraph (Fin T.card) :=
          { Adj := fun a b => H.Adj (eT a).1 (eT b).1, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun a h => H.loopless.irrefl _ h⟩ }
        have hTclosed : ∀ u ∈ T, ∀ v ∉ T, ¬ H.Adj u v := by
          intro u hu v hv hadj
          have hvS : v ∈ S := by by_contra h; exact hv (Finset.mem_compl.mpr h)
          exact hnoCross v hvS u (Finset.mem_compl.mp hu) hadj.symm
        rcases hside S hSlt hnoCross with ⟨hSreg, hSbr⟩
        rcases hside T hTlt hTclosed with ⟨hTreg, hTbr⟩
        rcases ih S.card hSlt HS hSreg hSbr with ⟨MS, E1S, E2S, hMSle, hE1Sle, hE2Sle, hMS1, hE1Sev, hE2Sev, hScov⟩
        rcases ih T.card hTlt HT hTreg hTbr with ⟨MT, E1T, E2T, hMTle, hE1Tle, hE2Tle, hMT1, hE1Tev, hE2Tev, hTcov⟩
        let glue : SimpleGraph (Fin S.card) → SimpleGraph (Fin T.card) → SimpleGraph (Fin n) := fun KS KT =>
          { Adj := fun u v =>
              (∃ (hu : u ∈ S) (hv : v ∈ S), KS.Adj (eS.symm ⟨u, hu⟩) (eS.symm ⟨v, hv⟩)) ∨
              (∃ (hu : u ∈ T) (hv : v ∈ T), KT.Adj (eT.symm ⟨u, hu⟩) (eT.symm ⟨v, hv⟩))
            symm := ⟨fun _ _ h => by rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩; exact Or.inl ⟨hv, hu, h.symm⟩; exact Or.inr ⟨hv, hu, h.symm⟩⟩
            loopless := ⟨fun _ h => by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩; exact KS.loopless.irrefl _ h; exact KT.loopless.irrefl _ h⟩ }
        have hglue_le : ∀ KS KT, KS ≤ HS → KT ≤ HT → glue KS KT ≤ H := by
          intro KS KT hKS hKT u v h
          rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
          · simpa [HS] using hKS h
          · simpa [HT] using hKT h
        have hglue_deg_S : ∀ KS KT v (hv : v ∈ S),
            (sgNeighbors (glue KS KT) v).card = (sgNeighbors KS (eS.symm ⟨v, hv⟩)).card := by
          intro KS KT v hv
          refine Finset.card_bij (fun w hw => eS.symm ⟨w, by
            rw [mem_sgNeighbors] at hw
            rcases hw with ⟨_, hwS, _⟩ | ⟨hvT, _, _⟩
            · exact hwS
            · exact absurd hv (Finset.mem_compl.mp hvT)⟩) ?_ ?_ ?_
          · intro w hw
            rw [mem_sgNeighbors] at hw ⊢
            rcases hw with ⟨_, _, h⟩ | ⟨hvT, _, _⟩
            · exact h
            · exact absurd hv (Finset.mem_compl.mp hvT)
          · intro a _ b _ hab; exact congrArg Subtype.val (eS.symm.injective hab)
          · intro b hb
            rw [mem_sgNeighbors] at hb
            refine ⟨(eS b).1, ?_, by simp⟩
            rw [mem_sgNeighbors]; left; exact ⟨hv, (eS b).2, by simpa using hb⟩
        have hglue_deg_T : ∀ KS KT v (hv : v ∉ S),
            (sgNeighbors (glue KS KT) v).card = (sgNeighbors KT (eT.symm ⟨v, Finset.mem_compl.mpr hv⟩)).card := by
          intro KS KT v hv
          have hvT : v ∈ T := Finset.mem_compl.mpr hv
          refine Finset.card_bij (fun w hw => eT.symm ⟨w, by
            rw [mem_sgNeighbors] at hw
            rcases hw with ⟨hvS, _, _⟩ | ⟨_, hwT, _⟩
            · exact absurd hvS hv
            · exact hwT⟩) ?_ ?_ ?_
          · intro w hw
            rw [mem_sgNeighbors] at hw ⊢
            rcases hw with ⟨hvS, _, _⟩ | ⟨_, _, h⟩
            · exact absurd hvS hv
            · exact h
          · intro a _ b _ hab; exact congrArg Subtype.val (eT.symm.injective hab)
          · intro b hb
            rw [mem_sgNeighbors] at hb
            refine ⟨(eT b).1, ?_, by simp⟩
            rw [mem_sgNeighbors]; right; exact ⟨hvT, (eT b).2, by simpa using hb⟩
        refine ⟨glue MS MT, glue E1S E1T, glue E2S E2T,
          hglue_le MS MT hMSle hMTle, hglue_le E1S E1T hE1Sle hE1Tle, hglue_le E2S E2T hE2Sle hE2Tle,
          fun v => by
            by_cases hv : v ∈ S
            · rw [hglue_deg_S MS MT v hv]; exact hMS1 _
            · rw [hglue_deg_T MS MT v hv]; exact hMT1 _,
          fun v => by
            by_cases hv : v ∈ S
            · rw [hglue_deg_S E1S E1T v hv]; exact hE1Sev _
            · rw [hglue_deg_T E1S E1T v hv]; exact hE1Tev _,
          fun v => by
            by_cases hv : v ∈ S
            · rw [hglue_deg_S E2S E2T v hv]; exact hE2Sev _
            · rw [hglue_deg_T E2S E2T v hv]; exact hE2Tev _,
          fun u v h => ?_⟩
        · rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
          · rcases hScov _ _ h with h1 | h2
            · exact Or.inl (Or.inl ⟨hu, hv, h1⟩)
            · exact Or.inr (Or.inl ⟨hu, hv, h2⟩)
          · rcases hTcov _ _ h with h1 | h2
            · exact Or.inl (Or.inr ⟨hu, hv, h1⟩)
            · exact Or.inr (Or.inr ⟨hu, hv, h2⟩)
      · -- H is connected: convert to MGraph n and apply connected_cubic_good!
        push Not at hdisc
        let edges := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
        let eE : Fin edges.card ≃ {p : Fin n × Fin n // p ∈ edges} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe edges)).symm
        let G : MGraph n :=
          { m := edges.card, src := fun i => (eE i).1.1, dst := fun i => (eE i).1.2 }
        have hGL : G.Loopless := fun i =>
          ne_of_lt (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2.1
        let toSG : Finset (Fin G.m) → SimpleGraph (Fin n) := fun F =>
          { Adj := fun x y => ∃ i ∈ F, (G.src i = x ∧ G.dst i = y) ∨ (G.src i = y ∧ G.dst i = x)
            symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
            loopless := ⟨fun _ ⟨i, _, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hGL i (h1.trans h2.symm); exact hGL i (h1.trans h2.symm)⟩ }
        have hG_inc_bij : ∀ (F : Finset (Fin G.m)) (v : Fin n),
            (sgNeighbors (toSG F) v).card = (F ∩ G.inc v).card := by
          intro F v
          refine Finset.card_bij (fun w hw => ?_) ?_ ?_ ?_
          · -- map w to the unique edge between v and w
            exact eE.symm ⟨if v < w then (v, w) else (w, v), by
              rw [mem_sgNeighbors] at hw
              rcases hw with ⟨i, _, hp⟩
              have hi := (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2
              have hi1 : G.src i < G.dst i := hi.1
              have hi2 : H.Adj (G.src i) (G.dst i) := hi.2
              by_cases hvw : v < w
              · rw [if_pos hvw]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, ?_⟩
                rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h1 ▸ h2 ▸ hi2
                · exact (h1 ▸ h2 ▸ hi2).symm
              · have hwv : w < v := lt_of_le_of_ne (not_lt.mp hvw) (by
                  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact (h1 ▸ h2 ▸ ne_of_lt hi1).symm
                  · exact h1 ▸ h2 ▸ ne_of_lt hi1)
                rw [if_neg hvw]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, ?_⟩
                rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact (h1 ▸ h2 ▸ hi2).symm
                · exact h1 ▸ h2 ▸ hi2⟩
          · intro w hw
            rw [mem_sgNeighbors] at hw
            rcases hw with ⟨i, hiF, hp⟩
            have hi1 : G.src i < G.dst i := (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2.1
            have heq : ∀ hmem, eE.symm ⟨if v < w then (v, w) else (w, v), hmem⟩ = i := by
              intro hmem
              apply eE.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]
              rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hlt : v < w := h1 ▸ h2 ▸ hi1
                rw [if_pos hlt]; exact Prod.ext h1.symm h2.symm
              · have hlt : ¬ v < w := not_lt.mpr (le_of_lt (h1 ▸ h2 ▸ hi1))
                rw [if_neg hlt]; exact Prod.ext h1.symm h2.symm
            rw [heq]
            refine Finset.mem_inter.mpr ⟨hiF, (MGraph.mem_inc_iff_loopless G hGL v i).mpr ?_⟩
            rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
          · intro a ha b hb hab
            have h1 := congrArg Subtype.val (eE.symm.injective hab)
            rw [mem_sgNeighbors] at ha hb
            have hna : a ≠ v := ((toSG F).ne_of_adj ha).symm
            have hnb : b ≠ v := ((toSG F).ne_of_adj hb).symm
            by_cases hva : v < a <;> by_cases hvb : v < b
            · simp only [hva, hvb, ↓reduceIte, Prod.mk.injEq] at h1; exact h1.2
            · simp only [hva, hvb, ↓reduceIte, Prod.mk.injEq] at h1; exact absurd h1.1 hnb.symm
            · simp only [hva, hvb, ↓reduceIte, Prod.mk.injEq] at h1; exact absurd h1.1 hna
            · simp only [hva, hvb, ↓reduceIte, Prod.mk.injEq] at h1; exact h1.1
          · intro i hi
            rcases Finset.mem_inter.mp hi with ⟨hiF, hiI⟩
            have hi1 : G.src i < G.dst i := (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2.1
            rw [MGraph.mem_inc_iff_loopless G hGL] at hiI
            rcases hiI with hs | hd
            · refine ⟨G.dst i, by rw [mem_sgNeighbors]; exact ⟨i, hiF, Or.inl ⟨hs, rfl⟩⟩, ?_⟩
              apply eE.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]
              have hlt : v < G.dst i := hs ▸ hi1
              rw [if_pos hlt]; exact Prod.ext hs.symm rfl
            · refine ⟨G.src i, by rw [mem_sgNeighbors]; exact ⟨i, hiF, Or.inr ⟨rfl, hd⟩⟩, ?_⟩
              apply eE.injective; apply Subtype.ext; simp only [Equiv.apply_symm_apply]
              have hlt : ¬ v < G.src i := not_lt.mpr (le_of_lt (hd ▸ hi1))
              rw [if_neg hlt]; exact Prod.ext rfl hd.symm
        have hGC : G.IsCubic := by
          refine ⟨hGL, fun v => ?_⟩
          have h1 := hG_inc_bij Finset.univ v
          simp only [Finset.univ_inter] at h1
          have hKeq : toSG Finset.univ = H := by
            ext x y; dsimp only [toSG]; simp only [Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact h1 ▸ h2 ▸ (show H.Adj (G.src i) (G.dst i) from (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2.2)
              · exact (h1 ▸ h2 ▸ (show H.Adj (G.src i) (G.dst i) from (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2.2)).symm
            · intro hxy
              rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
              · refine ⟨eE.symm ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hxy⟩⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp [G]
              · refine ⟨eE.symm ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hxy.symm⟩⟩, Or.inr ⟨?_, ?_⟩⟩ <;> simp [G]
          rw [hKeq] at h1
          rw [← h1]; exact hreg v
        have hG2 : G.Is2EdgeConn := by
          intro S hSne hSnu
          have hne_cut : (G.cut S).Nonempty := by
            rcases hdisc S hSne hSnu with ⟨u, huS, v, hvS, huv⟩
            rcases lt_or_gt_of_ne huv.ne with hlt | hgt
            · refine ⟨eE.symm ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩⟩, ?_⟩
              rw [MGraph.mem_cut_iff]; simp [G, huS, hvS]
            · refine ⟨eE.symm ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv.symm⟩⟩, ?_⟩
              rw [MGraph.mem_cut_iff]; simp [G, huS, hvS]
          have hne1 : (G.cut S).card ≠ 1 := by
            intro h1
            rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
            let u := G.src i; let v := G.dst i
            have hi_spec := (Finset.mem_filter.mp (eE i).2).2
            have heH : s(u, v) ∈ H.edgeSet := hi_spec.2
            have hnotB := hbr s(u, v) heH
            rw [SimpleGraph.isBridge_iff] at hnotB; push Not at hnotB
            rcases hnotB with ⟨p⟩
            have hstay : ∀ (a b : Fin n) (q : (H.deleteEdges {s(u, v)}).Walk a b), (a ∈ S) = (b ∈ S) := by
              intro a b q
              induction q with
              | nil => rfl
              | @cons a w b hadj q' ihq =>
                have haw : (a ∈ S) = (w ∈ S) := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hadj.1.ne with hlt | hgt
                  · let j := eE.symm ⟨(a, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj.1⟩⟩
                    have hj_cut : j ∈ G.cut S := (MGraph.mem_cut_iff G S j).mpr (by simpa [G, j] using hne)
                    rw [hi, Finset.mem_singleton] at hj_cut
                    have hp_eq := congrArg (fun z => (eE z).1) hj_cut
                    simp only [j, Equiv.apply_symm_apply] at hp_eq
                    exact hadj.2 (by rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]; exact ⟨Or.inl (Prod.mk.inj hp_eq), hadj.1.ne⟩)
                  · let j := eE.symm ⟨(w, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.1.symm⟩⟩
                    have hj_cut : j ∈ G.cut S := (MGraph.mem_cut_iff G S j).mpr (by simpa [G, j] using Ne.symm hne)
                    rw [hi, Finset.mem_singleton] at hj_cut
                    have hp_eq := congrArg (fun z => (eE z).1) hj_cut
                    simp only [j, Equiv.apply_symm_apply] at hp_eq
                    exact hadj.2 (by rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]; exact ⟨Or.inr ⟨(Prod.mk.inj hp_eq).2, (Prod.mk.inj hp_eq).1⟩, hadj.1.ne⟩)
                exact haw.trans ihq
            have hi_in : i ∈ G.cut S := by rw [hi]; simp
            exact (MGraph.mem_cut_iff G S i).mp hi_in (hstay u v p)
          have hpos := Finset.card_pos.mpr hne_cut
          omega
        rcases MGraph.connected_cubic_good G (by omega) hGC hG2 with ⟨M, E₁, E₂, hM1, hE1, hE2, hcov⟩
        have htoSG_le : ∀ F, toSG F ≤ H := by
          intro F x y ⟨i, _, h⟩
          have hi : H.Adj (G.src i) (G.dst i) := (Finset.mem_filter.mp (show (eE i).1 ∈ edges from (eE i).2)).2.2
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ hi
          · exact (h1 ▸ h2 ▸ hi).symm
        refine ⟨toSG M, toSG E₁, toSG E₂, htoSG_le M, htoSG_le E₁, htoSG_le E₂,
          fun v => by rw [hG_inc_bij M v]; exact hM1 v,
          fun v => by rw [hG_inc_bij E₁ v]; exact hE1 v,
          fun v => by rw [hG_inc_bij E₂ v]; exact hE2 v,
          fun u v ⟨i, hiM, hp⟩ => by
            rcases hcov i hiM with h1 | h2
            · exact Or.inl ⟨i, h1, hp⟩
            · exact Or.inr ⟨i, h2, hp⟩⟩

end M2PM

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R2_H1_R1.H1 := by
  intro V _ G _ hreg hbr _
  dsimp only
  let n := Fintype.card V
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b => G.Adj (eV a) (eV b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl (eV a) h⟩ }
  have hHreg : ∀ a : Fin n, (M2PM.sgNeighbors H a).card = 3 := by
    intro a
    have hEq : (M2PM.sgNeighbors H a).card = (G.neighborFinset (eV a)).card := by
      refine Finset.card_bij (fun b _ => eV b) ?_ (fun _ _ _ _ h => eV.injective h) ?_
      · intro b hb; rw [M2PM.mem_sgNeighbors] at hb; rw [SimpleGraph.mem_neighborFinset]; exact hb
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨eV.symm w, by rw [M2PM.mem_sgNeighbors]; simpa [H] using hw, eV.apply_symm_apply w⟩
    rw [hEq]; exact hreg (eV a)
  have hHbr : ∀ e ∈ H.edgeSet, ¬ H.IsBridge e := by
    intro e he hB
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.isBridge_iff] at hB
      have heG : s(eV a, eV b) ∈ G.edgeSet := he
      have hnotB := hbr s(eV a, eV b) heG
      rw [SimpleGraph.isBridge_iff] at hnotB; push Not at hnotB
      apply hB
      rcases hnotB with ⟨p⟩
      suffices ∀ (u v : V) (q : (G.deleteEdges {s(eV a, eV b)}).Walk u v),
          (H.deleteEdges {s(a, b)}).Reachable (eV.symm u) (eV.symm v) by
        simpa using this (eV a) (eV b) p
      intro u v q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u w v hadj q' ihq =>
        have hadjH : (H.deleteEdges {s(a, b)}).Adj (eV.symm u) (eV.symm w) := by
          refine ⟨by simpa [H] using hadj.1, fun hmem => hadj.2 ?_⟩
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
          refine ⟨?_, hadj.1.ne⟩
          rcases hmem.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by simpa using congrArg eV h1, by simpa using congrArg eV h2⟩
          · right; exact ⟨by simpa using congrArg eV h1, by simpa using congrArg eV h2⟩
        exact (SimpleGraph.Adj.reachable hadjH).trans ihq
  rcases M2PM.simpleGraph_cubic_good n H hHreg hHbr with
    ⟨M, E₁, E₂, hMle, hE1le, hE2le, hM1, hE1ev, hE2ev, hcov⟩
  let M_sub : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => M.Adj (eV.symm u) (eV.symm v)
      adj_sub := fun h => by simpa [H] using hMle h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => h.symm⟩ }
  let A_sub : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G.Adj u v ∧ ¬ E₁.Adj (eV.symm u) (eV.symm v)
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩ }
  let B_sub : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G.Adj u v ∧ ¬ E₂.Adj (eV.symm u) (eV.symm v)
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩ }
  have hJoin : ∀ (E : SimpleGraph (Fin n)) (hEle : E ≤ H) (hEev : ∀ v, Even (M2PM.sgNeighbors E v).card),
      let J : G.Subgraph :=
        { verts := Set.univ
          Adj := fun u v => G.Adj u v ∧ ¬ E.Adj (eV.symm u) (eV.symm v)
          adj_sub := fun h => h.1
          edge_vert := fun _ => Set.mem_univ _
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩ }
      ∀ u : V, (∃! v, J.Adj u v) ∨ ∀ v, G.Adj u v → J.Adj u v := by
    intro E hEle hEev J u
    let a := eV.symm u
    have hsub : M2PM.sgNeighbors E a ⊆ M2PM.sgNeighbors H a := fun b hb => by
      rw [M2PM.mem_sgNeighbors] at hb ⊢; exact hEle hb
    have hH3 : (M2PM.sgNeighbors H a).card = 3 := hHreg a
    have hle3 : (M2PM.sgNeighbors E a).card ≤ 3 := (Finset.card_le_card hsub).trans (le_of_eq hH3)
    have hEv := Nat.even_iff.mp (hEev a)
    by_cases h0 : (M2PM.sgNeighbors E a).card = 0
    · right
      intro v huv
      refine ⟨huv, fun hE => ?_⟩
      have hemp : M2PM.sgNeighbors E a = ∅ := Finset.card_eq_zero.mp h0
      have hmem : eV.symm v ∈ M2PM.sgNeighbors E a := (M2PM.mem_sgNeighbors E a _).mpr hE
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    · left
      have h2 : (M2PM.sgNeighbors E a).card = 2 := by omega
      have hdiff1 : (M2PM.sgNeighbors H a \ M2PM.sgNeighbors E a).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hH3, h2]
      rcases Finset.card_eq_one.mp hdiff1 with ⟨b, hb⟩
      refine ⟨eV b, ?_, ?_⟩
      · have hmem : b ∈ M2PM.sgNeighbors H a \ M2PM.sgNeighbors E a := by rw [hb]; simp
        rcases Finset.mem_sdiff.mp hmem with ⟨hH, hnotE⟩
        rw [M2PM.mem_sgNeighbors] at hH hnotE
        exact ⟨by simpa [H, a] using hH, by simpa [a] using hnotE⟩
      · intro v ⟨huv, hnotE⟩
        have hmem : eV.symm v ∈ M2PM.sgNeighbors H a \ M2PM.sgNeighbors E a := by
          refine Finset.mem_sdiff.mpr ⟨(M2PM.mem_sgNeighbors H a _).mpr (by simpa [H, a] using huv),
            fun h => hnotE ((M2PM.mem_sgNeighbors E a _).mp h)⟩
        rw [hb, Finset.mem_singleton] at hmem
        exact (eV.symm.injective (hmem.trans (eV.symm_apply_apply b).symm))
  refine ⟨M_sub, A_sub, B_sub, ?_, hJoin E₁ hE1le hE1ev, hJoin E₂ hE2le hE2ev, ?_⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    rcases Finset.card_eq_one.mp (hM1 (eV.symm u)) with ⟨b, hb⟩
    refine ⟨eV b, ?_, ?_⟩
    · have hmem : b ∈ M2PM.sgNeighbors M (eV.symm u) := by rw [hb]; simp
      simpa [M_sub] using (M2PM.mem_sgNeighbors M _ _).mp hmem
    · intro v hv
      have hmem : eV.symm v ∈ M2PM.sgNeighbors M (eV.symm u) :=
        (M2PM.mem_sgNeighbors M _ _).mpr hv
      rw [hb, Finset.mem_singleton] at hmem
      exact eV.symm.injective (hmem.trans (eV.symm_apply_apply b).symm)
  · intro u v hM hA hB
    rcases hcov (eV.symm u) (eV.symm v) hM with h1 | h2
    · exact hA.2 h1
    · exact hB.2 h2
