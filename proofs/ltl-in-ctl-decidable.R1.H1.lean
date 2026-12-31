import OMAReductions.R_ltl_in_ctl_decidable_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_ltl_in_ctl_decidable_R1_H1

open OMA.S_ltl_in_ctl_decidable
open Classical

section Helpers

structure Disc (α : Type*) where
  val : α

instance {α : Type*} : Preorder (Disc α) where
  le a b := a.val = b.val
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2

instance {α : Type*} [Finite α] : WellQuasiOrderedLE (Disc α) where
  wqo := by
    have : Finite (Disc α) :=
      Finite.of_equiv α ⟨Disc.mk, Disc.val, fun _ => rfl, fun _ => rfl⟩
    exact Finite.wellQuasiOrdered (· ≤ ·)

lemma exists_finite_basis {α : Type} {β : Type*} [Preorder β] [WellQuasiOrderedLE β]
    (f : α → β) (s₀ : α) :
    ∃ B : Finset α, s₀ ∈ B ∧ ∀ u : α, ∃ v ∈ B, f v ≤ f u := by
  classical
  by_contra h
  have hstep : ∀ B : Finset α, ∃ u : α, ∀ v ∈ B, ¬ (f v ≤ f u) := by
    intro B
    by_contra hB
    push_neg at hB
    exact h ⟨insert s₀ B, Finset.mem_insert_self s₀ B, fun u => by
      obtain ⟨v, hv, hle⟩ := hB u
      exact ⟨v, Finset.mem_insert_of_mem hv, hle⟩⟩
  let build : ℕ → Finset α := Nat.rec ∅ (fun _ B => insert (Classical.choose (hstep B)) B)
  let seq : ℕ → α := fun n => Classical.choose (hstep (build n))
  have hmem : ∀ m n, m < n → seq m ∈ build n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self _ _
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (fun i => f (seq i))
  exact Classical.choose_spec (hstep (build n)) (seq m) (hmem m n hmn) hle

lemma acc_rank_le_of_sub {α : Type} {r : α → α → Prop} {a b : α}
    (ha : Acc r a) (hb : Acc r b) (hsub : ∀ c, r c a → r c b) :
    ha.rank ≤ hb.rank := by
  rw [ha.rank_eq, hb.rank_eq]
  exact Ordinal.iSup_le fun ⟨c, hc⟩ =>
    Ordinal.le_iSup (fun d : {d // r d b} => Order.succ (hb.inv d.2).rank) ⟨c, hsub c hc⟩

lemma not_acc_exists_chain {α : Type*} {r : α → α → Prop} {a : α} (h : ¬ Acc r a) :
    ∃ seq : ℕ → α, seq 0 = a ∧ ∀ i, r (seq (i + 1)) (seq i) := by
  classical
  have hstep : ∀ x : α, ¬ Acc r x → ∃ y : α, r y x ∧ ¬ Acc r y := by
    intro x hx
    by_contra h'
    push_neg at h'
    exact hx (Acc.intro x fun y hy => h' y hy)
  let f : ℕ → {x : α // ¬ Acc r x} :=
    Nat.rec ⟨a, h⟩ fun _ p =>
      ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).2⟩
  refine ⟨fun n => (f n).1, rfl, fun i => ?_⟩
  exact (Classical.choose_spec (hstep (f i).1 (f i).2)).1

lemma no_inf_strict_dec {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (f : ℕ → α) (hmono : ∀ i, f (i + 1) ≤ f i)
    (hinf : ∀ n, ∃ i ≥ n, f (i + 1) < f i) : False := by
  classical
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hmono m).trans ih
  let S : Set α := Set.range f
  have hne : S.Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := wellFounded_lt.min_mem S hne
  obtain ⟨i, hi, hlt⟩ := hinf n
  have hlt' : f (i + 1) < wellFounded_lt.min S hne := by
    rw [← hn]
    exact lt_of_lt_of_le hlt (hle n i hi)
  exact wellFounded_lt.not_lt_min S ⟨i + 1, rfl⟩ hlt'

lemma exists_strict_mono_of_inf {P : ℕ → Prop} (h : ∀ n, ∃ i ≥ n, P i) :
    ∃ g : ℕ → ℕ, (∀ a b, a < b → g a < g b) ∧ ∀ k, P (g k) := by
  classical
  let g : ℕ → ℕ := Nat.rec (Classical.choose (h 0)) (fun _ m => Classical.choose (h (m + 1)))
  have hstep : ∀ k, g k < g (k + 1) := fun k => by
    have hspec := Classical.choose_spec (h (g k + 1))
    exact Nat.lt_of_succ_le hspec.1
  have hmono : ∀ a b, a < b → g a < g b := by
    intro a b hab
    induction hab with
    | refl => exact hstep a
    | @step m _ ih => exact ih.trans (hstep m)
  refine ⟨g, hmono, fun k => ?_⟩
  cases k with
  | zero => exact (Classical.choose_spec (h 0)).2
  | succ m => exact (Classical.choose_spec (h (g m + 1))).2

lemma exists_path (K : Kripke) (s : K.S) : ∃ π, IsPath K s π := by
  classical
  let π : ℕ → K.S := Nat.rec s (fun _ x => Classical.choose (K.total x))
  exact ⟨π, rfl, fun i => Classical.choose_spec (K.total (π i))⟩

def consPath {S : Type} (x : S) (π : ℕ → S) : ℕ → S
  | 0 => x
  | i + 1 => π i

lemma isPath_cons {K : Kripke} {x y : K.S} {π : ℕ → K.S}
    (hxy : K.rel x y) (hπ : IsPath K y π) : IsPath K x (consPath x π) := by
  refine ⟨rfl, fun i => ?_⟩
  cases i with
  | zero => simpa [consPath, hπ.1] using hxy
  | succ j => exact hπ.2 j

lemma isPath_tail {K : Kripke} {x : K.S} {π : ℕ → K.S} (hπ : IsPath K x π) :
    IsPath K (π 1) (fun i => π (i + 1)) :=
  ⟨rfl, fun i => hπ.2 (i + 1)⟩

end Helpers

section NBA

structure NBA where
  Q : Type
  fin : Finite Q
  init : Q → Prop
  step : Q → (ℕ → Prop) → Q → Prop
  acc : Q → Prop

def NBA.Accepts (N : NBA) (tr : ℕ → ℕ → Prop) : Prop :=
  ∃ ρ : ℕ → N.Q, N.init (ρ 0) ∧
    (∀ i, N.step (ρ i) (tr i) (ρ (i + 1))) ∧
    (∀ n, ∃ i ≥ n, N.acc (ρ i))

noncomputable def subLTL : LTL → Finset LTL
  | .tt => {.tt}
  | .atom p => {.atom p}
  | .not α => insert (.not α) (subLTL α)
  | .and α β => insert (.and α β) (subLTL α ∪ subLTL β)
  | .next α => insert (.next α) (subLTL α)
  | .until α β => insert (.until α β) (subLTL α ∪ subLTL β)

lemma mem_subLTL_self (θ : LTL) : θ ∈ subLTL θ := by
  cases θ <;> simp [subLTL]

lemma subLTL_mono {χ θ : LTL} (h : χ ∈ subLTL θ) : subLTL χ ⊆ subLTL θ := by
  induction θ with
  | tt =>
    simp only [subLTL, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | atom p =>
    simp only [subLTL, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | not α ih =>
    simp only [subLTL, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and α β ihα ihβ =>
    simp only [subLTL, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihα h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | next α ih =>
    simp only [subLTL, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | «until» α β ihα ihβ =>
    simp only [subLTL, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihα h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

abbrev SubLTL (θ : LTL) := {χ : LTL // χ ∈ subLTL θ}

def ltlStep (θ : LTL) (v : SubLTL θ → Bool) (σ : ℕ → Prop) (v' : SubLTL θ → Bool) : Prop :=
  ∀ χ : SubLTL θ,
    match χ.1 with
    | .tt => v χ = true
    | .atom p => v χ = true ↔ σ p
    | .not α => ∀ hα : α ∈ subLTL θ, v χ = true ↔ v ⟨α, hα⟩ = false
    | .and α β => ∀ (hα : α ∈ subLTL θ) (hβ : β ∈ subLTL θ),
        v χ = true ↔ (v ⟨α, hα⟩ = true ∧ v ⟨β, hβ⟩ = true)
    | .next α => ∀ hα : α ∈ subLTL θ, v χ = true ↔ v' ⟨α, hα⟩ = true
    | .until α β => ∀ (hα : α ∈ subLTL θ) (hβ : β ∈ subLTL θ),
        v χ = true ↔ (v ⟨β, hβ⟩ = true ∨ (v ⟨α, hα⟩ = true ∧ v' χ = true))

def ltlAccProp (θ : LTL) (χ : SubLTL θ) (v : SubLTL θ → Bool) : Prop :=
  match h : χ.1 with
  | .until _ β => v χ = true →
      v ⟨β, (subLTL_mono χ.2) (by rw [h]; simp [subLTL, mem_subLTL_self])⟩ = true
  | _ => True

noncomputable def gbaToNBA (Q : Type) (hfin : Finite Q) (init : Q → Prop)
    (step : Q → (ℕ → Prop) → Q → Prop) (L : List (Q → Prop)) : NBA where
  Q := Q × Fin (L.length + 1)
  fin := by
    have := hfin
    infer_instance
  init := fun qc => init qc.1 ∧ qc.2.val = 0
  step := fun qc σ qc' =>
    step qc.1 σ qc'.1 ∧
    if h : qc.2.val < L.length then
      if (L.get ⟨qc.2.val, h⟩) qc.1 then qc'.2.val = qc.2.val + 1 else qc'.2.val = qc.2.val
    else
      qc'.2.val = 0
  acc := fun qc => qc.2.val = L.length

lemma gbaToNBA_iff (Q : Type) (hfin : Finite Q) (init : Q → Prop)
    (step : Q → (ℕ → Prop) → Q → Prop) (L : List (Q → Prop)) (tr : ℕ → ℕ → Prop) :
    (gbaToNBA Q hfin init step L).Accepts tr ↔
      ∃ ρ : ℕ → Q, init (ρ 0) ∧
        (∀ i, step (ρ i) (tr i) (ρ (i + 1))) ∧
        (∀ j : Fin L.length, ∀ n, ∃ i ≥ n, L.get j (ρ i)) := by
  classical
  constructor
  · rintro ⟨ρc, hinit, hstep, hacc⟩
    dsimp only [gbaToNBA] at hinit hstep hacc
    refine ⟨fun i => (ρc i).1, hinit.1, fun i => (hstep i).1, fun j n => ?_⟩
    obtain ⟨a, ha, hca⟩ := hacc n
    have hca1 : (ρc (a + 1)).2.val = 0 := by
      have hs := (hstep a).2
      rw [dif_neg (by omega : ¬ (ρc a).2.val < L.length)] at hs
      exact hs
    obtain ⟨b, hb, hcb⟩ := hacc (a + 1)
    have hex : ∃ t, a + 1 ≤ t ∧ j.val < (ρc t).2.val :=
      ⟨b, hb, by rw [hcb]; exact j.isLt⟩
    let t := Nat.find hex
    have ht : a + 1 ≤ t ∧ j.val < (ρc t).2.val := Nat.find_spec hex
    have hne : t ≠ a + 1 := by
      intro heq
      have := ht.2
      rw [heq, hca1] at this
      exact Nat.not_lt_zero _ this
    have ht_pos : 0 < t := by omega
    let s := t - 1
    have hs_eq : s + 1 = t := Nat.sub_add_cancel ht_pos
    have hs_ge : a + 1 ≤ s := by omega
    have hs_le : (ρc s).2.val ≤ j.val := by
      by_contra hgt
      push_neg at hgt
      have : t ≤ s := Nat.find_min' hex ⟨hs_ge, hgt⟩
      omega
    have hs_lt : (ρc s).2.val < L.length := lt_of_le_of_lt hs_le j.isLt
    have hstep_s := (hstep s).2
    rw [hs_eq] at hstep_s
    simp only [hs_lt, ↓reduceDIte] at hstep_s
    split_ifs at hstep_s with hP
    · have hval : (ρc s).2.val = j.val := by
        have := ht.2
        omega
      refine ⟨s, by omega, ?_⟩
      have hfin_eq : j = ⟨(ρc s).2.val, hs_lt⟩ := Fin.ext hval.symm
      rwa [hfin_eq]
    · have := ht.2
      omega
  · rintro ⟨ρ, hinit, hstep, hinf⟩
    let nextC : ℕ → Fin (L.length + 1) → Fin (L.length + 1) := fun i c =>
      if h : c.val < L.length then
        if (L.get ⟨c.val, h⟩) (ρ i) then ⟨c.val + 1, by omega⟩ else c
      else ⟨0, Nat.zero_lt_succ _⟩
    let c : ℕ → Fin (L.length + 1) := Nat.rec ⟨0, Nat.zero_lt_succ _⟩ nextC
    have hcstep : ∀ i,
        if h : (c i).val < L.length then
          if (L.get ⟨(c i).val, h⟩) (ρ i) then (c (i + 1)).val = (c i).val + 1
          else (c (i + 1)).val = (c i).val
        else (c (i + 1)).val = 0 := by
      intro i
      change if h : (c i).val < L.length then _ else _
      dsimp only [c, nextC]
      split_ifs <;> rfl
    refine ⟨fun i => (ρ i, c i), ⟨hinit, rfl⟩, fun i => ⟨hstep i, hcstep i⟩, ?_⟩
    have hreach : ∀ k n, L.length - (c n).val ≤ k → ∃ i ≥ n, (c i).val = L.length := by
      intro k
      induction k with
      | zero =>
        intro n hn
        have hle := Nat.le_of_lt_succ (c n).isLt
        exact ⟨n, le_rfl, by omega⟩
      | succ k ih =>
        intro n hn
        by_cases hdone : (c n).val = L.length
        · exact ⟨n, le_rfl, hdone⟩
        · have hlt : (c n).val < L.length := by
            have := Nat.le_of_lt_succ (c n).isLt; omega
          obtain ⟨m, hm_ge, hm_P⟩ := hinf ⟨(c n).val, hlt⟩ n
          by_cases hstay : (c m).val = (c n).val
          · have hsm := hcstep m
            have hltm : (c m).val < L.length := hstay.symm ▸ hlt
            simp only [hltm, ↓reduceDIte] at hsm
            have hPm : (L.get ⟨(c m).val, hltm⟩) (ρ m) := by
              have hfin_eq : (⟨(c m).val, hltm⟩ : Fin L.length) = ⟨(c n).val, hlt⟩ := Fin.ext hstay
              rwa [hfin_eq]
            simp only [hPm, ↓reduceIte] at hsm
            obtain ⟨i, hi, hci⟩ := ih (m + 1) (by omega)
            exact ⟨i, by omega, hci⟩
          · -- c changed somewhere between n and m, so first time it changed it incremented by 1
            have hex : ∃ t, n ≤ t ∧ (c t).val ≠ (c n).val := ⟨m, hm_ge, hstay⟩
            let t := Nat.find hex
            have ht : n ≤ t ∧ (c t).val ≠ (c n).val := Nat.find_spec hex
            have ht_ne : t ≠ n := by intro heq; exact ht.2 (by rw [heq])
            have hs_ge : n ≤ t - 1 := by omega
            have hs_eq : (c (t - 1)).val = (c n).val := by
              by_contra hne
              have : t ≤ t - 1 := Nat.find_min' hex ⟨hs_ge, hne⟩
              omega
            have hst := hcstep (t - 1)
            have ht_rew : t - 1 + 1 = t := by omega
            rw [ht_rew] at hst
            have hlt_s : (c (t - 1)).val < L.length := hs_eq.symm ▸ hlt
            simp only [hlt_s, ↓reduceDIte] at hst
            split_ifs at hst with hP
            · obtain ⟨i, hi, hci⟩ := ih t (by omega)
              exact ⟨i, by omega, hci⟩
            · exact False.elim (ht.2 (hst.trans hs_eq))
    intro n
    exact hreach L.length n (Nat.sub_le _ _)

noncomputable def nbaOfLTL (θ : LTL) : NBA := by
  classical
  exact gbaToNBA
    (SubLTL θ → Bool)
    (Finite.of_fintype _)
    (fun v => v ⟨θ, mem_subLTL_self θ⟩ = true)
    (ltlStep θ)
    ((subLTL θ).attach.toList.map (ltlAccProp θ))

lemma evalLTL_until_unfold (α β : LTL) (tr : ℕ → ℕ → Prop) :
    evalLTL (.until α β) tr ↔
      evalLTL β tr ∨ (evalLTL α tr ∧ evalLTL (.until α β) (fun i => tr (i + 1))) := by
  constructor
  · rintro ⟨k, hkβ, hkα⟩
    cases k with
    | zero => exact Or.inl hkβ
    | succ m =>
      refine Or.inr ⟨hkα 0 (Nat.zero_lt_succ m), m, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkβ
      · intro j hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkα (j + 1) (Nat.succ_lt_succ hj)
  · rintro (hβ | ⟨hα, m, hmβ, hmα⟩)
    · exact ⟨0, hβ, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    · refine ⟨m + 1, ?_, fun j hj => ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmβ
      · cases j with
        | zero => exact hα
        | succ j' =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmα j' (Nat.lt_of_succ_lt_succ hj)

lemma nbaOfLTL_iff (θ : LTL) (tr : ℕ → ℕ → Prop) :
    (nbaOfLTL θ).Accepts tr ↔ evalLTL θ tr := by
  unfold nbaOfLTL
  rw [gbaToNBA_iff]
  constructor
  · rintro ⟨ρ, hinit, hstep, hinf⟩
    have hacc : ∀ χ : SubLTL θ, ∀ n, ∃ i ≥ n, ltlAccProp θ χ (ρ i) := by
      intro χ n
      have hmem : χ ∈ (subLTL θ).attach.toList := by simp
      obtain ⟨j, hjl, hj⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < ((subLTL θ).attach.toList.map (ltlAccProp θ)).length := by
        simpa using hjl
      obtain ⟨i, hi, hP⟩ := hinf ⟨j, hj'⟩ n
      rw [List.get_eq_getElem, List.getElem_map] at hP
      rw [hj] at hP
      exact ⟨i, hi, hP⟩
    have hsound : ∀ (χ : LTL) (hχ : χ ∈ subLTL θ) (i : ℕ),
        ρ i ⟨χ, hχ⟩ = true ↔ evalLTL χ (fun k => tr (i + k)) := by
      intro χ
      induction χ with
      | tt =>
        intro hχ i
        have hs : ρ i ⟨.tt, hχ⟩ = true := hstep i ⟨.tt, hχ⟩
        simp [evalLTL, hs]
      | atom p =>
        intro hχ i
        have hs : ρ i ⟨.atom p, hχ⟩ = true ↔ tr i p := hstep i ⟨.atom p, hχ⟩
        simpa [evalLTL] using hs
      | not α ih =>
        intro hχ i
        have hα : α ∈ subLTL θ := subLTL_mono hχ (by simp [subLTL, mem_subLTL_self])
        have hs : ρ i ⟨.not α, hχ⟩ = true ↔ ρ i ⟨α, hα⟩ = false := hstep i ⟨.not α, hχ⟩ hα
        rw [hs, Bool.eq_false_iff, ne_eq, ih hα i]
        rfl
      | and α β ihα ihβ =>
        intro hχ i
        have hα : α ∈ subLTL θ := subLTL_mono hχ (by simp [subLTL, mem_subLTL_self])
        have hβ : β ∈ subLTL θ := subLTL_mono hχ (by simp [subLTL, mem_subLTL_self])
        have hs : ρ i ⟨.and α β, hχ⟩ = true ↔ (ρ i ⟨α, hα⟩ = true ∧ ρ i ⟨β, hβ⟩ = true) :=
          hstep i ⟨.and α β, hχ⟩ hα hβ
        rw [hs, ihα hα i, ihβ hβ i]
        rfl
      | next α ih =>
        intro hχ i
        have hα : α ∈ subLTL θ := subLTL_mono hχ (by simp [subLTL, mem_subLTL_self])
        have hs : ρ i ⟨.next α, hχ⟩ = true ↔ ρ (i + 1) ⟨α, hα⟩ = true := hstep i ⟨.next α, hχ⟩ hα
        rw [hs, ih hα (i + 1)]
        simp [evalLTL, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      | «until» α β ihα ihβ =>
        intro hχ i
        have hα : α ∈ subLTL θ := subLTL_mono hχ (by simp [subLTL, mem_subLTL_self])
        have hβ : β ∈ subLTL θ := subLTL_mono hχ (by simp [subLTL, mem_subLTL_self])
        constructor
        · intro htrue
          obtain ⟨m, hm_ge, hm_acc⟩ := hacc ⟨.until α β, hχ⟩ i
          have haux : ∀ d i, ρ i ⟨.until α β, hχ⟩ = true →
              ltlAccProp θ ⟨.until α β, hχ⟩ (ρ (i + d)) →
              evalLTL (.until α β) (fun k => tr (i + k)) := by
            intro d
            induction d with
            | zero =>
              intro i hti hacc0
              have hβi : ρ i ⟨β, hβ⟩ = true := by
                simpa [ltlAccProp] using hacc0 hti
              exact (evalLTL_until_unfold α β _).mpr (Or.inl ((ihβ hβ i).mp hβi))
            | succ d ihd =>
              intro i hti haccd
              have hs := (hstep i ⟨.until α β, hχ⟩ hα hβ).mp hti
              rcases hs with hβi | ⟨hαi, hu1⟩
              · exact (evalLTL_until_unfold α β _).mpr (Or.inl ((ihβ hβ i).mp hβi))
              · have hnext := ihd (i + 1) hu1 (by
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using haccd)
                refine (evalLTL_until_unfold α β _).mpr (Or.inr ⟨(ihα hα i).mp hαi, ?_⟩)
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext
          exact haux (m - i) i htrue (by rwa [Nat.add_sub_of_le hm_ge])
        · rintro ⟨k, hkβ, hkα⟩
          have haux : ∀ k i, evalLTL β (fun j => tr (i + k + j)) →
              (∀ j < k, evalLTL α (fun l => tr (i + j + l))) →
              ρ i ⟨.until α β, hχ⟩ = true := by
            intro k
            induction k with
            | zero =>
              intro i hβi _
              exact (hstep i ⟨.until α β, hχ⟩ hα hβ).mpr (Or.inl ((ihβ hβ i).mpr hβi))
            | succ k ihk =>
              intro i hβk hαk
              have hα0 : ρ i ⟨α, hα⟩ = true := (ihα hα i).mpr (hαk 0 (Nat.zero_lt_succ k))
              have hu1 : ρ (i + 1) ⟨.until α β, hχ⟩ = true := by
                apply ihk (i + 1)
                · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hβk
                · intro j hj
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    hαk (j + 1) (Nat.succ_lt_succ hj)
              exact (hstep i ⟨.until α β, hχ⟩ hα hβ).mpr (Or.inr ⟨hα0, hu1⟩)
          exact haux k i
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkβ)
            (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkα j hj)
    simpa using (hsound θ (mem_subLTL_self θ) 0).mp hinit
  · intro heval
    let ρ : ℕ → SubLTL θ → Bool := fun i χ =>
      if evalLTL χ.1 (fun k => tr (i + k)) then true else false
    have hρ_true : ∀ i χ, ρ i χ = true ↔ evalLTL χ.1 (fun k => tr (i + k)) := by
      intro i χ; dsimp only [ρ]; split_ifs with h <;> simp [h]
    have hρ_false : ∀ i χ, ρ i χ = false ↔ ¬ evalLTL χ.1 (fun k => tr (i + k)) := by
      intro i χ; dsimp only [ρ]; split_ifs with h <;> simp [h]
    refine ⟨ρ, ?_, ?_, ?_⟩
    · exact (hρ_true 0 ⟨θ, mem_subLTL_self θ⟩).mpr (by simpa using heval)
    · intro i χ
      rcases χ with ⟨χ, hχ⟩
      cases χ with
      | tt => exact (hρ_true i ⟨.tt, hχ⟩).mpr trivial
      | atom p => exact hρ_true i ⟨.atom p, hχ⟩
      | not α =>
        intro hα
        rw [hρ_true, hρ_false]; rfl
      | and α β =>
        intro hα hβ
        rw [hρ_true, hρ_true, hρ_true]; rfl
      | next α =>
        intro hα
        rw [hρ_true, hρ_true]
        simp [evalLTL, Nat.add_comm, Nat.add_left_comm]
      | «until» α β =>
        intro hα hβ
        rw [hρ_true, hρ_true, hρ_true, hρ_true]
        simpa [Nat.add_comm, Nat.add_left_comm] using
          evalLTL_until_unfold α β (fun k => tr (i + k))
    · intro j n
      have hlen : j.val < (subLTL θ).attach.toList.length := by simpa using j.isLt
      let χ := (subLTL θ).attach.toList[j.val]'hlen
      suffices ∃ i ≥ n, ltlAccProp θ χ (ρ i) by
        obtain ⟨i, hi, hP⟩ := this
        refine ⟨i, hi, ?_⟩
        rw [List.get_eq_getElem, List.getElem_map]
        exact hP
      unfold ltlAccProp
      split
      · rename_i α β hχeq
        by_cases hu : evalLTL (.until α β) (fun k => tr (n + k))
        · obtain ⟨k, hkβ, _⟩ := hu
          refine ⟨n + k, Nat.le_add_right n k, fun _ => ?_⟩
          simp only [ρ, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkβ
        · refine ⟨n, le_rfl, fun ht => ?_⟩
          simp only [ρ, hχeq, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at ht
          exact False.elim (hu ht)
      · exact ⟨n, le_rfl, trivial⟩

end NBA

section FinBasisCTL

noncomputable def subCTL : CTL → Finset CTL
  | .tt => {.tt}
  | .atom p => {.atom p}
  | .not α => insert (.not α) (subCTL α)
  | .and α β => insert (.and α β) (subCTL α ∪ subCTL β)
  | .ex α => insert (.ex α) (subCTL α)
  | .eu α β => insert (.eu α β) (subCTL α ∪ subCTL β)
  | .au α β => insert (.au α β) (subCTL α ∪ subCTL β)

lemma mem_subCTL_self (ψ : CTL) : ψ ∈ subCTL ψ := by
  cases ψ <;> simp [subCTL]

lemma subCTL_mono {χ ψ : CTL} (h : χ ∈ subCTL ψ) : subCTL χ ⊆ subCTL ψ := by
  induction ψ with
  | tt =>
    simp only [subCTL, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | atom p =>
    simp only [subCTL, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | not α ih =>
    simp only [subCTL, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and α β ihα ihβ =>
    simp only [subCTL, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihα h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | ex α ih =>
    simp only [subCTL, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | eu α β ihα ihβ =>
    simp only [subCTL, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihα h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | au α β ihα ihβ =>
    simp only [subCTL, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ihα h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

abbrev SubCTL (ψ : CTL) := {χ : CTL // χ ∈ subCTL ψ}

def rAU (K : Kripke) (χ₁ χ₂ : CTL) (u x : K.S) : Prop :=
  evalCTL K (.au χ₁ χ₂) x ∧ ¬ evalCTL K χ₂ x ∧ K.rel x u

lemma acc_of_au (K : Kripke) (χ₁ χ₂ : CTL) (x : K.S) (hx : evalCTL K (.au χ₁ χ₂) x) :
    Acc (rAU K χ₁ χ₂) x := by
  by_contra hna
  obtain ⟨π, hπ0, hπstep⟩ := not_acc_exists_chain hna
  have hpath : IsPath K x π := ⟨hπ0, fun i => (hπstep i).2.2⟩
  obtain ⟨k, hk2, _⟩ := hx π hpath
  exact (hπstep k).2.1 hk2

lemma evalCTL_au_step {K : Kripke} {χ₁ χ₂ : CTL} {x u : K.S}
    (hx : evalCTL K (.au χ₁ χ₂) x) (hn2 : ¬ evalCTL K χ₂ x) (hxu : K.rel x u) :
    evalCTL K χ₁ x ∧ evalCTL K (.au χ₁ χ₂) u := by
  constructor
  · obtain ⟨π, hπ⟩ := exists_path K x
    obtain ⟨k, hk2, hk1⟩ := hx π hπ
    cases k with
    | zero => exact False.elim (hn2 (hπ.1 ▸ hk2))
    | succ m => exact hπ.1 ▸ hk1 0 (Nat.zero_lt_succ m)
  · intro π hπ
    obtain ⟨k, hk2, hk1⟩ := hx (consPath x π) (isPath_cons hxu hπ)
    cases k with
    | zero => exact False.elim (hn2 hk2)
    | succ m => exact ⟨m, hk2, fun j hj => hk1 (j + 1) (Nat.succ_lt_succ hj)⟩

noncomputable def rkAU (K : Kripke) (χ₁ χ₂ : CTL) (x : K.S) : WithTop Ordinal :=
  if h : evalCTL K (.au χ₁ χ₂) x then
    ((acc_of_au K χ₁ χ₂ x h).rank : WithTop Ordinal)
  else ⊤

lemma rkAU_lt_of_rel {K : Kripke} {χ₁ χ₂ : CTL} {x u : K.S}
    (hx : evalCTL K (.au χ₁ χ₂) x) (hn2 : ¬ evalCTL K χ₂ x) (hxu : K.rel x u) :
    rkAU K χ₁ χ₂ u < rkAU K χ₁ χ₂ x := by
  have hu : evalCTL K (.au χ₁ χ₂) u := (evalCTL_au_step hx hn2 hxu).2
  simp only [rkAU, dif_pos hx, dif_pos hu]
  exact WithTop.coe_lt_coe.mpr (Acc.rank_lt_of_rel (acc_of_au K χ₁ χ₂ x hx) ⟨hx, hn2, hxu⟩)

noncomputable def dEU (K : Kripke) (χ₁ χ₂ : CTL) (x : K.S) : WithTop ℕ :=
  if h : ∃ k : ℕ, ∃ π : ℕ → K.S, IsPath K x π ∧
      evalCTL K χ₂ (π k) ∧ ∀ j < k, evalCTL K χ₁ (π j) then
    (Nat.find h : WithTop ℕ)
  else ⊤

lemma dEU_lt_top_of_eu {K : Kripke} {χ₁ χ₂ : CTL} {x : K.S}
    (hx : evalCTL K (.eu χ₁ χ₂) x) :
    ∃ n : ℕ, dEU K χ₁ χ₂ x = (n : WithTop ℕ) := by
  classical
  obtain ⟨π, hπ, k, hk2, hk1⟩ := hx
  have hex : ∃ k : ℕ, ∃ π : ℕ → K.S, IsPath K x π ∧
      evalCTL K χ₂ (π k) ∧ ∀ j < k, evalCTL K χ₁ (π j) := ⟨k, π, hπ, hk2, hk1⟩
  exact ⟨Nat.find hex, by simp [dEU, dif_pos hex]⟩

lemma dEU_eq_coe_spec {K : Kripke} {χ₁ χ₂ : CTL} {x : K.S} {n : ℕ}
    (hn : dEU K χ₁ χ₂ x = (n : WithTop ℕ)) :
    ∃ π : ℕ → K.S, IsPath K x π ∧ evalCTL K χ₂ (π n) ∧ ∀ j < n, evalCTL K χ₁ (π j) := by
  classical
  unfold dEU at hn
  split_ifs at hn with hex
  · have heq : Nat.find hex = n := WithTop.coe_eq_coe.mp hn
    rw [← heq]
    exact Nat.find_spec hex
  · exact False.elim (WithTop.top_ne_coe hn)

lemma dEU_le_of_witness {K : Kripke} {χ₁ χ₂ : CTL} {x : K.S} {k : ℕ} {π : ℕ → K.S}
    (hπ : IsPath K x π) (hk2 : evalCTL K χ₂ (π k)) (hk1 : ∀ j < k, evalCTL K χ₁ (π j)) :
    dEU K χ₁ χ₂ x ≤ (k : WithTop ℕ) := by
  classical
  have hex : ∃ k : ℕ, ∃ π : ℕ → K.S, IsPath K x π ∧
      evalCTL K χ₂ (π k) ∧ ∀ j < k, evalCTL K χ₁ (π j) := ⟨k, π, hπ, hk2, hk1⟩
  simp only [dEU, dif_pos hex]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' hex ⟨π, hπ, hk2, hk1⟩)

abbrev CTLSigType (ψ : CTL) :=
  Disc (SubCTL ψ → Bool) × (SubCTL ψ → WithTop Ordinal) × (SubCTL ψ → WithTop ℕ)

noncomputable def ctlSig (K : Kripke) (ψ : CTL) (x : K.S) : CTLSigType ψ :=
  (⟨fun χ => if evalCTL K χ.1 x then true else false⟩,
   fun χ => match χ.1 with
     | .au α β => rkAU K α β x
     | _ => ⊤,
   fun χ => match χ.1 with
     | .eu α β => dEU K α β x
     | _ => ⊤)

lemma ctlSig_le_ty {K : Kripke} {ψ : CTL} {v u : K.S}
    (hle : ctlSig K ψ v ≤ ctlSig K ψ u) {χ : CTL} (hχ : χ ∈ subCTL ψ) :
    evalCTL K χ v ↔ evalCTL K χ u := by
  classical
  have h1 : (ctlSig K ψ v).1.val ⟨χ, hχ⟩ = (ctlSig K ψ u).1.val ⟨χ, hχ⟩ :=
    congrFun hle.1 ⟨χ, hχ⟩
  simp only [ctlSig] at h1
  by_cases hv : evalCTL K χ v <;> by_cases hu : evalCTL K χ u <;> simp_all

lemma ctlSig_le_rkAU {K : Kripke} {ψ : CTL} {v u : K.S}
    (hle : ctlSig K ψ v ≤ ctlSig K ψ u) {α β : CTL} (hχ : (.au α β) ∈ subCTL ψ) :
    rkAU K α β v ≤ rkAU K α β u := by
  simpa [ctlSig] using hle.2.1 ⟨.au α β, hχ⟩

lemma ctlSig_le_dEU {K : Kripke} {ψ : CTL} {v u : K.S}
    (hle : ctlSig K ψ v ≤ ctlSig K ψ u) {α β : CTL} (hχ : (.eu α β) ∈ subCTL ψ) :
    dEU K α β v ≤ dEU K α β u := by
  simpa [ctlSig] using hle.2.2 ⟨.eu α β, hχ⟩

def mkFinModel (K : Kripke) (ψ : CTL) {W : Type*} [Preorder W] (extra : K.S → W)
    (B : Finset K.S)
    (hbasis : ∀ u : K.S, ∃ v ∈ B, ctlSig K ψ v ≤ ctlSig K ψ u ∧ extra v ≤ extra u) :
    Kripke where
  S := {x : K.S // x ∈ B}
  rel x v := ∃ u : K.S, K.rel x.1 u ∧ ctlSig K ψ v.1 ≤ ctlSig K ψ u ∧ extra v.1 ≤ extra u
  total x := by
    obtain ⟨u, hxu⟩ := K.total x.1
    obtain ⟨v, hvB, hsig, hext⟩ := hbasis u
    exact ⟨⟨v, hvB⟩, u, hxu, hsig, hext⟩
  val x := K.val x.1

lemma evalCTL_mkFinModel (K : Kripke) (ψ : CTL) {W : Type*} [Preorder W] (extra : K.S → W)
    (B : Finset K.S)
    (hbasis : ∀ u : K.S, ∃ v ∈ B, ctlSig K ψ v ≤ ctlSig K ψ u ∧ extra v ≤ extra u) :
    ∀ χ ∈ subCTL ψ, ∀ x : (mkFinModel K ψ extra B hbasis).S,
      evalCTL (mkFinModel K ψ extra B hbasis) χ x ↔ evalCTL K χ x.1 := by
  let M := mkFinModel K ψ extra B hbasis
  intro χ
  induction χ with
  | tt => intro _ _; rfl
  | atom p => intro _ _; rfl
  | not α ih =>
    intro hχ x
    have hα : α ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    exact not_congr (ih hα x)
  | and α β ihα ihβ =>
    intro hχ x
    have hα : α ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    have hβ : β ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    exact and_congr (ihα hα x) (ihβ hβ x)
  | ex α ih =>
    intro hχ x
    have hα : α ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    constructor
    · rintro ⟨v, ⟨u, hxu, hsig, _⟩, hv⟩
      have hvk : evalCTL K α v.1 := (ih hα v).mp hv
      exact ⟨u, hxu, (ctlSig_le_ty hsig hα).mp hvk⟩
    · rintro ⟨u, hxu, hu⟩
      obtain ⟨v, hvB, hsig, hext⟩ := hbasis u
      refine ⟨⟨v, hvB⟩, ⟨u, hxu, hsig, hext⟩, ?_⟩
      exact (ih hα ⟨v, hvB⟩).mpr ((ctlSig_le_ty hsig hα).mpr hu)
  | eu α β ihα ihβ =>
    intro hχ x
    have hα : α ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    have hβ : β ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    constructor
    · rintro ⟨π, hπ, k, hk2, hk1⟩
      have haux : ∀ k (x : M.S) (π : ℕ → M.S), IsPath M x π →
          evalCTL M β (π k) → (∀ j < k, evalCTL M α (π j)) → evalCTL K (.eu α β) x.1 := by
        intro k
        induction k with
        | zero =>
          intro x π hπ hk2 _
          have hxβ : evalCTL K β x.1 := (ihβ hβ x).mp (hπ.1 ▸ hk2)
          obtain ⟨πk, hπk⟩ := exists_path K x.1
          exact ⟨πk, hπk, 0, hπk.1.symm ▸ hxβ, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
        | succ m ihm =>
          intro x π hπ hk2 hk1
          have hxα : evalCTL K α x.1 := (ihα hα x).mp (hπ.1 ▸ hk1 0 (Nat.zero_lt_succ m))
          have hstep0 : M.rel x (π 1) := hπ.1 ▸ hπ.2 0
          obtain ⟨u, hxu, hsig, _⟩ := hstep0
          have hv_eu : evalCTL K (.eu α β) (π 1).1 :=
            ihm (π 1) (fun i => π (i + 1)) (isPath_tail hπ) hk2
              (fun j hj => hk1 (j + 1) (Nat.succ_lt_succ hj))
          have hu_eu : evalCTL K (.eu α β) u := (ctlSig_le_ty hsig hχ).mp hv_eu
          obtain ⟨πu, hπu, ku, hku2, hku1⟩ := hu_eu
          refine ⟨consPath x.1 πu, isPath_cons hxu hπu, ku + 1, hku2, fun j hj => ?_⟩
          cases j with
          | zero => exact hxα
          | succ j' => exact hku1 j' (Nat.lt_of_succ_lt_succ hj)
      exact haux k x π hπ hk2 hk1
    · intro hx_eu
      obtain ⟨n, hn⟩ := dEU_lt_top_of_eu hx_eu
      have haux : ∀ (n : ℕ) (x : M.S), dEU K α β x.1 ≤ (n : WithTop ℕ) → evalCTL M (.eu α β) x := by
        intro n
        induction n with
        | zero =>
          intro x hle
          have h0 : dEU K α β x.1 = (0 : WithTop ℕ) :=
            le_antisymm hle (WithTop.coe_le_coe.mpr (Nat.zero_le _) |>.trans (by
              cases hd : dEU K α β x.1 with
              | top => rw [hd] at hle; exact False.elim (not_le_of_gt (WithTop.coe_lt_top 0) hle)
              | coe m => exact WithTop.coe_le_coe.mpr (Nat.zero_le m)))
          obtain ⟨πk, hπk, hβ0, _⟩ := dEU_eq_coe_spec h0
          have hxβ : evalCTL M β x := (ihβ hβ x).mpr (hπk.1 ▸ hβ0)
          obtain ⟨πm, hπm⟩ := exists_path M x
          exact ⟨πm, hπm, 0, hπm.1.symm ▸ hxβ, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
        | succ m ihm =>
          intro x hle
          cases hd : dEU K α β x.1 with
          | top => rw [hd] at hle; exact False.elim (not_le_of_gt (WithTop.coe_lt_top (m + 1)) hle)
          | coe d =>
            rw [hd] at hle
            have hd_le : d ≤ m + 1 := WithTop.coe_le_coe.mp hle
            cases d with
            | zero => exact ihm x (by rw [hd]; exact WithTop.coe_le_coe.mpr (Nat.zero_le m))
            | succ d' =>
              obtain ⟨πk, hπk, hβk, hαk⟩ := dEU_eq_coe_spec hd
              have hxα : evalCTL M α x :=
                (ihα hα x).mpr (hπk.1 ▸ hαk 0 (Nat.zero_lt_succ d'))
              have hxu : K.rel x.1 (πk 1) := hπk.1 ▸ hπk.2 0
              have hu_le : dEU K α β (πk 1) ≤ (d' : WithTop ℕ) :=
                dEU_le_of_witness (isPath_tail hπk) hβk
                  (fun j hj => hαk (j + 1) (Nat.succ_lt_succ hj))
              obtain ⟨v, hvB, hsig, hext⟩ := hbasis (πk 1)
              have hv_le : dEU K α β v ≤ (m : WithTop ℕ) :=
                (ctlSig_le_dEU hsig hχ).trans
                  (hu_le.trans (WithTop.coe_le_coe.mpr (Nat.le_of_succ_le_succ hd_le)))
              obtain ⟨πv, hπv, kv, hkv2, hkv1⟩ := ihm ⟨v, hvB⟩ hv_le
              have hxv : M.rel x ⟨v, hvB⟩ := ⟨πk 1, hxu, hsig, hext⟩
              refine ⟨consPath x πv, isPath_cons hxv hπv, kv + 1, hkv2, fun j hj => ?_⟩
              cases j with
              | zero => exact hxα
              | succ j' => exact hkv1 j' (Nat.lt_of_succ_lt_succ hj)
      exact haux n x (le_of_eq hn)
  | au α β ihα ihβ =>
    intro hχ x
    have hα : α ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    have hβ : β ∈ subCTL ψ := subCTL_mono hχ (by simp [subCTL, mem_subCTL_self])
    constructor
    · intro hm_au
      by_contra hk_nau
      classical
      have hstep_bad : ∀ y : M.S, ¬ evalCTL K (.au α β) y.1 →
          ∃ z : M.S, M.rel y z ∧ (evalCTL K α y.1 → ¬ evalCTL K (.au α β) z.1) := by
        intro y hy
        by_cases hyα : evalCTL K α y.1
        · have hy_nβ : ¬ evalCTL K β y.1 := by
            intro hyβ
            apply hy
            intro π hπ
            exact ⟨0, hπ.1.symm ▸ hyβ, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
          have hexu : ∃ u : K.S, K.rel y.1 u ∧ ¬ evalCTL K (.au α β) u := by
            by_contra hall
            push_neg at hall
            apply hy
            intro π hπ
            have h1 := hall (π 1) (hπ.1 ▸ hπ.2 0) (fun i => π (i + 1)) (isPath_tail hπ)
            obtain ⟨k, hk2, hk1⟩ := h1
            refine ⟨k + 1, hk2, fun j hj => ?_⟩
            cases j with
            | zero => exact hπ.1.symm ▸ hyα
            | succ j' => exact hk1 j' (Nat.lt_of_succ_lt_succ hj)
          obtain ⟨u, hyu, hun⟩ := hexu
          obtain ⟨v, hvB, hsig, hext⟩ := hbasis u
          refine ⟨⟨v, hvB⟩, ⟨u, hyu, hsig, hext⟩, fun _ hv_au => ?_⟩
          exact hun ((ctlSig_le_ty hsig hχ).mp hv_au)
        · obtain ⟨z, hyz⟩ := M.total y
          exact ⟨z, hyz, fun h => False.elim (hyα h)⟩
      let nextM : M.S → M.S := fun y =>
        if h : ¬ evalCTL K (.au α β) y.1 then Classical.choose (hstep_bad y h)
        else Classical.choose (M.total y)
      let π : ℕ → M.S := Nat.rec x (fun _ y => nextM y)
      have hpath : IsPath M x π := by
        refine ⟨rfl, fun i => ?_⟩
        change M.rel (π i) (nextM (π i))
        dsimp only [nextM]
        by_cases h : ¬ evalCTL K (.au α β) (π i).1
        · rw [dif_pos h]
          exact (Classical.choose_spec (hstep_bad (π i) h)).1
        · rw [dif_neg h]
          exact Classical.choose_spec (M.total (π i))
      obtain ⟨k, hk2, hk1⟩ := hm_au π hpath
      have hbad_all : ∀ j ≤ k, ¬ evalCTL K (.au α β) (π j).1 := by
        intro j
        induction j with
        | zero => intro _; exact hk_nau
        | succ j ihj =>
          intro hjk
          have hj_bad : ¬ evalCTL K (.au α β) (π j).1 := ihj (Nat.le_of_succ_le hjk)
          have hjα : evalCTL K α (π j).1 :=
            (ihα hα (π j)).mp (hk1 j (Nat.lt_of_succ_le hjk))
          change ¬ evalCTL K (.au α β) (nextM (π j)).1
          dsimp only [nextM]
          rw [dif_pos hj_bad]
          exact (Classical.choose_spec (hstep_bad (π j) hj_bad)).2 hjα
      have hk_bad := hbad_all k le_rfl
      have hkβ : evalCTL K β (π k).1 := (ihβ hβ (π k)).mp hk2
      apply hk_bad
      intro πk hπk
      exact ⟨0, hπk.1.symm ▸ hkβ, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    · intro hk_au
      have hwf : ∀ (γ : Ordinal) (x : M.S),
          rkAU K α β x.1 = (γ : WithTop Ordinal) → evalCTL M (.au α β) x := by
        intro γ
        refine WellFounded.induction Ordinal.lt_wf (C := fun γ => ∀ x : M.S,
            rkAU K α β x.1 = (γ : WithTop Ordinal) → evalCTL M (.au α β) x) γ ?_
        intro γ ihγ x hγ
        have hx_au : evalCTL K (.au α β) x.1 := by
          by_contra hn
          simp only [rkAU, dif_neg hn] at hγ
          exact WithTop.top_ne_coe hγ
        intro π hπ
        by_cases hxβ : evalCTL K β x.1
        · exact ⟨0, hπ.1.symm ▸ (ihβ hβ x).mpr hxβ, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
        · have hstep0 : M.rel x (π 1) := hπ.1 ▸ hπ.2 0
          obtain ⟨u, hxu, hsig, _⟩ := hstep0
          have hxα : evalCTL K α x.1 := (evalCTL_au_step hx_au hxβ hxu).1
          have hlt : rkAU K α β (π 1).1 < (γ : WithTop Ordinal) := by
            rw [← hγ]
            exact lt_of_le_of_lt (ctlSig_le_rkAU hsig hχ) (rkAU_lt_of_rel hx_au hxβ hxu)
          cases h1 : rkAU K α β (π 1).1 with
          | top => rw [h1] at hlt; exact False.elim (not_lt_of_ge le_top hlt)
          | coe γ' =>
            rw [h1] at hlt
            have hγ' : γ' < γ := WithTop.coe_lt_coe.mp hlt
            obtain ⟨k, hk2, hk1⟩ := ihγ γ' hγ' (π 1) h1 (fun i => π (i + 1)) (isPath_tail hπ)
            refine ⟨k + 1, hk2, fun j hj => ?_⟩
            cases j with
            | zero => exact hπ.1.symm ▸ (ihα hα x).mpr hxα
            | succ j' => exact hk1 j' (Nat.lt_of_succ_lt_succ hj)
      exact hwf (acc_of_au K α β x.1 hk_au).rank x (by simp [rkAU, dif_pos hk_au])

end FinBasisCTL

section FMP

def Safe (K : Kripke) (N : NBA) (p : K.S × N.Q) : Prop :=
  ¬ ∃ (π : ℕ → K.S) (ρ : ℕ → N.Q),
      IsPath K p.1 π ∧ ρ 0 = p.2 ∧
      (∀ i, N.step (ρ i) (K.val (π i)) (ρ (i + 1))) ∧
      (∀ n, ∃ i ≥ n, N.acc (ρ i))

def ReachF (K : Kripke) (N : NBA) (p p' : K.S × N.Q) : Prop :=
  ∃ (k : ℕ) (π : ℕ → K.S) (ρ : ℕ → N.Q),
    0 < k ∧ π 0 = p.1 ∧ ρ 0 = p.2 ∧ π k = p'.1 ∧ ρ k = p'.2 ∧
    (∀ i < k, K.rel (π i) (π (i + 1)) ∧ N.step (ρ i) (K.val (π i)) (ρ (i + 1))) ∧
    (∃ i < k, N.acc (ρ i))

def rN (K : Kripke) (N : NBA) (p' p : K.S × N.Q) : Prop :=
  ReachF K N p p'

lemma acc_of_safe (K : Kripke) (N : NBA) (p : K.S × N.Q) (hs : Safe K N p) :
    Acc (rN K N) p := by
  classical
  by_contra hna
  obtain ⟨a, ha0, hastep⟩ := not_acc_exists_chain hna
  -- Extract segment data for each step m
  let len : ℕ → ℕ := fun m => Classical.choose (hastep m)
  let hlen1 := fun m => Classical.choose_spec (hastep m)
  let segP : ℕ → ℕ → K.S := fun m => Classical.choose (hlen1 m)
  let hlen2 := fun m => Classical.choose_spec (hlen1 m)
  let segR : ℕ → ℕ → N.Q := fun m => Classical.choose (hlen2 m)
  let hseg := fun m => Classical.choose_spec (hlen2 m)
  have hpos : ∀ m, 0 < len m := fun m => (hseg m).1
  have hP0 : ∀ m, segP m 0 = (a m).1 := fun m => (hseg m).2.1
  have hR0 : ∀ m, segR m 0 = (a m).2 := fun m => (hseg m).2.2.1
  have hPk : ∀ m, segP m (len m) = (a (m + 1)).1 := fun m => (hseg m).2.2.2.1
  have hRk : ∀ m, segR m (len m) = (a (m + 1)).2 := fun m => (hseg m).2.2.2.2.1
  have htr : ∀ m i, i < len m →
      K.rel (segP m i) (segP m (i + 1)) ∧
      N.step (segR m i) (K.val (segP m i)) (segR m (i + 1)) :=
    fun m => (hseg m).2.2.2.2.2.1
  have hacc_seg : ∀ m, ∃ i < len m, N.acc (segR m i) :=
    fun m => (hseg m).2.2.2.2.2.2
  let off : ℕ → ℕ := Nat.rec 0 (fun m acc => acc + len m)
  have hoff_step : ∀ m, off (m + 1) = off m + len m := fun _ => rfl
  have hoff_mono : ∀ m, off m < off (m + 1) := fun m => by
    rw [hoff_step]; have := hpos m; omega
  have hoff_ge : ∀ m, m ≤ off m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => have := hoff_mono m; omega
  have hoff_le : ∀ a b, a ≤ b → off a ≤ off b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (le_of_lt (hoff_mono k))
  have hex_idx : ∀ t, ∃ m, t < off (m + 1) := fun t =>
    ⟨t, lt_of_le_of_lt (hoff_ge t) (hoff_mono t)⟩
  let idx : ℕ → ℕ := fun t => Nat.find (hex_idx t)
  have hidx_lt : ∀ t, t < off (idx t + 1) := fun t => Nat.find_spec (hex_idx t)
  have hidx_ge : ∀ t, off (idx t) ≤ t := by
    intro t
    cases hm : idx t with
    | zero => exact Nat.zero_le t
    | succ k =>
      by_contra hlt
      push_neg at hlt
      have : idx t ≤ k := Nat.find_min' (hex_idx t) hlt
      omega
  have hidx_unique : ∀ t m, off m ≤ t → t < off (m + 1) → idx t = m := by
    intro t m h1 h2
    have hle : idx t ≤ m := Nat.find_min' (hex_idx t) h2
    have hge : m ≤ idx t := by
      by_contra hlt
      push_neg at hlt
      have : off (idx t + 1) ≤ off m := hoff_le _ _ hlt
      have := hidx_lt t
      omega
    omega
  let π : ℕ → K.S := fun t => segP (idx t) (t - off (idx t))
  let ρ : ℕ → N.Q := fun t => segR (idx t) (t - off (idx t))
  have hidx0 : idx 0 = 0 := hidx_unique 0 0 le_rfl (by simp [hoff_step, off]; exact hpos 0)
  apply hs
  refine ⟨π, ρ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [π, hidx0, off, hP0, ha0]
  · intro t
    let m := idx t
    have hm1 : off m ≤ t := hidx_ge t
    have hm2 : t < off (m + 1) := hidx_lt t
    have hr : t - off m < len m := by rw [hoff_step] at hm2; omega
    by_cases hlt : t + 1 < off (m + 1)
    · have hidx1 : idx (t + 1) = m := hidx_unique (t + 1) m (by omega) hlt
      have hsub : t + 1 - off m = (t - off m) + 1 := by omega
      change K.rel (segP m (t - off m)) (segP (idx (t + 1)) (t + 1 - off (idx (t + 1))))
      rw [hidx1, hsub]
      exact (htr m (t - off m) hr).1
    · have heq : t + 1 = off (m + 1) := by omega
      have hidx1 : idx (t + 1) = m + 1 :=
        hidx_unique (t + 1) (m + 1) (le_of_eq heq.symm) (by rw [heq]; exact hoff_mono (m + 1))
      have hsub0 : t + 1 - off (m + 1) = 0 := by omega
      have hlen_eq : (t - off m) + 1 = len m := by rw [hoff_step] at heq; omega
      change K.rel (segP m (t - off m)) (segP (idx (t + 1)) (t + 1 - off (idx (t + 1))))
      rw [hidx1, hsub0, hP0, ← hPk m, ← hlen_eq]
      exact (htr m (t - off m) hr).1
  · simp [ρ, hidx0, off, hR0, ha0]
  · intro t
    let m := idx t
    have hm1 : off m ≤ t := hidx_ge t
    have hm2 : t < off (m + 1) := hidx_lt t
    have hr : t - off m < len m := by rw [hoff_step] at hm2; omega
    by_cases hlt : t + 1 < off (m + 1)
    · have hidx1 : idx (t + 1) = m := hidx_unique (t + 1) m (by omega) hlt
      have hsub : t + 1 - off m = (t - off m) + 1 := by omega
      change N.step (segR m (t - off m)) (K.val (segP m (t - off m)))
        (segR (idx (t + 1)) (t + 1 - off (idx (t + 1))))
      rw [hidx1, hsub]
      exact (htr m (t - off m) hr).2
    · have heq : t + 1 = off (m + 1) := by omega
      have hidx1 : idx (t + 1) = m + 1 :=
        hidx_unique (t + 1) (m + 1) (le_of_eq heq.symm) (by rw [heq]; exact hoff_mono (m + 1))
      have hsub0 : t + 1 - off (m + 1) = 0 := by omega
      have hlen_eq : (t - off m) + 1 = len m := by rw [hoff_step] at heq; omega
      change N.step (segR m (t - off m)) (K.val (segP m (t - off m)))
        (segR (idx (t + 1)) (t + 1 - off (idx (t + 1))))
      rw [hidx1, hsub0, hR0, ← hRk m, ← hlen_eq]
      exact (htr m (t - off m) hr).2
  · intro n
    obtain ⟨j, hj_lt, hj_acc⟩ := hacc_seg n
    let t := off n + j
    have hidx_t : idx t = n :=
      hidx_unique t n (Nat.le_add_right _ _) (by rw [hoff_step]; omega)
    refine ⟨t, le_trans (hoff_ge n) (Nat.le_add_right _ _), ?_⟩
    simp only [ρ, hidx_t, t, Nat.add_sub_cancel_left]
    exact hj_acc

noncomputable def rkN (K : Kripke) (N : NBA) (s : K.S) (q : N.Q) : WithTop Ordinal :=
  if h : Safe K N (s, q) then
    ((acc_of_safe K N (s, q) h).rank : WithTop Ordinal)
  else ⊤

lemma safe_step {K : Kripke} {N : NBA} {s s' : K.S} {q q' : N.Q}
    (hs : Safe K N (s, q)) (hrel : K.rel s s') (hstep : N.step q (K.val s) q') :
    Safe K N (s', q') := by
  rintro ⟨π, ρ, hπ, hρ0, hρstep, hacc⟩
  apply hs
  refine ⟨consPath s π, consPath q ρ, isPath_cons hrel hπ, rfl, ?_, ?_⟩
  · intro i
    cases i with
    | zero => simpa [consPath, hρ0] using hstep
    | succ j => exact hρstep j
  · intro n
    obtain ⟨i, hi, hacci⟩ := hacc n
    exact ⟨i + 1, by omega, hacci⟩

lemma rkN_step_le {K : Kripke} {N : NBA} {s s' : K.S} {q q' : N.Q}
    (hs : Safe K N (s, q)) (hrel : K.rel s s') (hstep : N.step q (K.val s) q') :
    rkN K N s' q' ≤ rkN K N s q := by
  have hs' : Safe K N (s', q') := safe_step hs hrel hstep
  simp only [rkN, dif_pos hs, dif_pos hs']
  apply WithTop.coe_le_coe.mpr
  apply acc_rank_le_of_sub (acc_of_safe K N (s', q') hs') (acc_of_safe K N (s, q) hs)
  rintro p'' ⟨k, π, ρ, hkpos, hπ0, hρ0, hπk, hρk, htr, i, hik, hiacc⟩
  refine ⟨k + 1, consPath s π, consPath q ρ, Nat.succ_pos k, rfl, rfl, hπk, hρk, ?_, i + 1,
    Nat.succ_lt_succ hik, hiacc⟩
  intro j hj
  cases j with
  | zero => exact ⟨by simpa [consPath, hπ0] using hrel, by simpa [consPath, hρ0] using hstep⟩
  | succ j' => exact htr j' (Nat.lt_of_succ_lt_succ hj)

lemma rkN_step_lt {K : Kripke} {N : NBA} {s s' : K.S} {q q' : N.Q}
    (hs : Safe K N (s, q)) (hrel : K.rel s s') (hstep : N.step q (K.val s) q')
    (hacc : N.acc q) :
    rkN K N s' q' < rkN K N s q := by
  have hs' : Safe K N (s', q') := safe_step hs hrel hstep
  simp only [rkN, dif_pos hs, dif_pos hs']
  apply WithTop.coe_lt_coe.mpr
  apply Acc.rank_lt_of_rel (acc_of_safe K N (s, q) hs)
  refine ⟨1, fun j => if j = 0 then s else s', fun j => if j = 0 then q else q',
    Nat.zero_lt_one, rfl, rfl, rfl, rfl, ?_, 0, Nat.zero_lt_one, hacc⟩
  intro i hi
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  exact ⟨hrel, hstep⟩

lemma fmp_A (φ : LTL) (ψ : CTL) (K : Kripke) (s₀ : K.S)
    (hA : satA K s₀ φ) (hψ : evalCTL K ψ s₀) :
    ∃ (M : Kripke) (_ : Finite M.S) (u₀ : M.S), satA M u₀ φ ∧ evalCTL M ψ u₀ := by
  classical
  let N := nbaOfLTL (.not φ)
  have : Finite N.Q := N.fin
  let extra : K.S → (N.Q → WithTop Ordinal) := fun s q => rkN K N s q
  obtain ⟨B, hs₀B, hbasis⟩ :=
    exists_finite_basis (fun s : K.S => (ctlSig K ψ s, extra s)) s₀
  let M := mkFinModel K ψ extra B hbasis
  have hfin : Finite M.S := B.finite_toSet.to_subtype
  refine ⟨M, hfin, ⟨s₀, hs₀B⟩, ?_, ?_⟩
  · intro π hπ
    by_contra hnot
    have haccN : N.Accepts (fun i => M.val (π i)) :=
      (nbaOfLTL_iff (.not φ) (fun i => M.val (π i))).mpr hnot
    obtain ⟨ρ, hρinit, hρstep, hρacc⟩ := haccN
    have hs0_safe : Safe K N (s₀, ρ 0) := by
      rintro ⟨πk, ρk, hπk, hρk0, hρkstep, hρkacc⟩
      have hnotφ : evalLTL (.not φ) (fun i => K.val (πk i)) :=
        (nbaOfLTL_iff (.not φ) _).mp ⟨ρk, hρk0.symm ▸ hρinit, hρkstep, hρkacc⟩
      exact hnotφ (hA πk hπk)
    have hsafe_all : ∀ i, Safe K N ((π i).1, ρ i) := by
      intro i
      induction i with
      | zero =>
        have h0 : (π 0).1 = s₀ := congrArg Subtype.val hπ.1
        rw [h0]; exact hs0_safe
      | succ i ih =>
        obtain ⟨u, hrel, _, hext⟩ := hπ.2 i
        have hu_safe : Safe K N (u, ρ (i + 1)) := safe_step ih hrel (hρstep i)
        have hle : rkN K N (π (i + 1)).1 (ρ (i + 1)) ≤ rkN K N u (ρ (i + 1)) :=
          hext (ρ (i + 1))
        by_contra hbad
        simp only [rkN, dif_neg hbad, dif_pos hu_safe] at hle
        exact not_le_of_gt (WithTop.coe_lt_top _) hle
    have hmono : ∀ i, rkN K N (π (i + 1)).1 (ρ (i + 1)) ≤ rkN K N (π i).1 (ρ i) := by
      intro i
      obtain ⟨u, hrel, _, hext⟩ := hπ.2 i
      exact (hext (ρ (i + 1))).trans (rkN_step_le (hsafe_all i) hrel (hρstep i))
    have hinf_lt : ∀ n, ∃ i ≥ n,
        rkN K N (π (i + 1)).1 (ρ (i + 1)) < rkN K N (π i).1 (ρ i) := by
      intro n
      obtain ⟨i, hi, hacci⟩ := hρacc n
      obtain ⟨u, hrel, _, hext⟩ := hπ.2 i
      exact ⟨i, hi, lt_of_le_of_lt (hext (ρ (i + 1)))
        (rkN_step_lt (hsafe_all i) hrel (hρstep i) hacci)⟩
    exact no_inf_strict_dec (fun i => rkN K N (π i).1 (ρ i)) hmono hinf_lt
  · exact (evalCTL_mkFinModel K ψ extra B hbasis ψ (mem_subCTL_self ψ) ⟨s₀, hs₀B⟩).mpr hψ

def wrapIdx (ia ib n : ℕ) : ℕ :=
  if n < ia then n else ia + (n - ia) % (ib - ia)

lemma wrapIdx_zero (ia ib : ℕ) (h : ia < ib) : wrapIdx ia ib 0 = 0 := by
  unfold wrapIdx
  split_ifs with h0
  · rfl
  · have hia : ia = 0 := by omega
    subst hia; simp

lemma wrapIdx_lt (ia ib n : ℕ) (h : ia < ib) : wrapIdx ia ib n < ib := by
  unfold wrapIdx
  split_ifs with h0
  · omega
  · have hpos : 0 < ib - ia := by omega
    have hmod := Nat.mod_lt (n - ia) hpos
    omega

lemma wrapIdx_succ (ia ib n : ℕ) (h : ia < ib) :
    (wrapIdx ia ib n + 1 < ib ∧ wrapIdx ia ib (n + 1) = wrapIdx ia ib n + 1) ∨
    (wrapIdx ia ib n + 1 = ib ∧ wrapIdx ia ib (n + 1) = ia) := by
  by_cases h1 : n + 1 < ia
  · have h0 : n < ia := by omega
    left
    refine ⟨?_, ?_⟩
    · simp only [wrapIdx, h0, ↓reduceIte]; omega
    · simp only [wrapIdx, h0, h1, ↓reduceIte]
  · by_cases h0 : n < ia
    · have heq : n + 1 = ia := by omega
      left
      refine ⟨?_, ?_⟩
      · simp only [wrapIdx, h0, ↓reduceIte]; omega
      · simp only [wrapIdx, h0, ↓reduceIte, heq, lt_irrefl, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
    · have hpos : 0 < ib - ia := by omega
      set L := ib - ia
      set r := (n - ia) % L
      have hr : r < L := Nat.mod_lt _ hpos
      have hsub : n + 1 - ia = (n - ia) + 1 := by omega
      have hwn : wrapIdx ia ib n = ia + r := by
        simp only [wrapIdx, h0, ↓reduceIte]; rfl
      have hwn1 : wrapIdx ia ib (n + 1) = ia + ((n - ia) + 1) % L := by
        simp only [wrapIdx, h1, ↓reduceIte, hsub]; rfl
      by_cases hrl : r + 1 < L
      · left
        refine ⟨by omega, ?_⟩
        rw [hwn, hwn1, Nat.add_assoc]
        congr 1
        have hdiv := Nat.div_add_mod (n - ia) L
        have hsum : n - ia + 1 = (r + 1) + L * ((n - ia) / L) := by omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrl]
      · right
        have hreq : r + 1 = L := by omega
        refine ⟨by omega, ?_⟩
        rw [hwn1]
        have hdiv := Nat.div_add_mod (n - ia) L
        have hsum : n - ia + 1 = L * ((n - ia) / L + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hsum, Nat.mul_mod_right, Nat.add_zero]

lemma fmp_E (φ : LTL) (ψ : CTL) (K : Kripke) (s₀ : K.S)
    (hE : ¬ satA K s₀ φ) (hψ : evalCTL K ψ s₀) :
    ∃ (M : Kripke) (_ : Finite M.S) (u₀ : M.S), ¬ satA M u₀ φ ∧ evalCTL M ψ u₀ := by
  classical
  simp only [satA, not_forall] at hE
  obtain ⟨π, hπ, hnotφ⟩ := hE
  let N := nbaOfLTL (.not φ)
  have : Finite N.Q := N.fin
  obtain ⟨ρ, hρinit, hρstep, hρacc⟩ := (nbaOfLTL_iff (.not φ) (fun i => K.val (π i))).mpr hnotφ
  obtain ⟨g, hg_mono, hg_acc⟩ := exists_strict_mono_of_inf hρacc
  obtain ⟨a, b, hab, hpair⟩ :=
    wellQuasiOrdered_le (fun k => ((⟨ρ (g k)⟩ : Disc N.Q), ctlSig K ψ (π (g k))))
  let ia := g a
  let ib := g b
  have hiab : ia < ib := hg_mono a b hab
  have hρeq : ρ ia = ρ ib := hpair.1
  have hsig_le : ctlSig K ψ (π ia) ≤ ctlSig K ψ (π ib) := hpair.2
  have hia_acc : N.acc (ρ ia) := hg_acc a
  let extra : K.S → Unit := fun _ => ()
  obtain ⟨B₀, hs₀B₀, hbasis₀⟩ :=
    exists_finite_basis (fun s : K.S => (ctlSig K ψ s, extra s)) s₀
  let B : Finset K.S := B₀ ∪ (Finset.range ib).image π
  have hs₀B : s₀ ∈ B := Finset.mem_union_left _ hs₀B₀
  have hbasis : ∀ u : K.S, ∃ v ∈ B, ctlSig K ψ v ≤ ctlSig K ψ u ∧ extra v ≤ extra u := by
    intro u
    obtain ⟨v, hvB₀, hle⟩ := hbasis₀ u
    exact ⟨v, Finset.mem_union_left _ hvB₀, hle.1, hle.2⟩
  let M := mkFinModel K ψ extra B hbasis
  have hfin : Finite M.S := B.finite_toSet.to_subtype
  have hmem_wrap : ∀ n, π (wrapIdx ia ib n) ∈ B := fun n =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨wrapIdx ia ib n,
      Finset.mem_range.mpr (wrapIdx_lt ia ib n hiab), rfl⟩)
  let π' : ℕ → M.S := fun n => ⟨π (wrapIdx ia ib n), hmem_wrap n⟩
  let ρ' : ℕ → N.Q := fun n => ρ (wrapIdx ia ib n)
  have hpath' : IsPath M ⟨s₀, hs₀B⟩ π' := by
    refine ⟨Subtype.ext (by simp [π', wrapIdx_zero ia ib hiab, hπ.1]), fun n => ?_⟩
    rcases wrapIdx_succ ia ib n hiab with ⟨_, hsucc⟩ | ⟨heq, hwrap⟩
    · refine ⟨π (wrapIdx ia ib n + 1), hπ.2 (wrapIdx ia ib n), ?_, le_rfl⟩
      simp [π', hsucc]
    · refine ⟨π ib, ?_, ?_, le_rfl⟩
      · rw [← heq]; exact hπ.2 (wrapIdx ia ib n)
      · simpa [π', hwrap] using hsig_le
  have hacc' : N.Accepts (fun i => M.val (π' i)) := by
    refine ⟨ρ', ?_, ?_, ?_⟩
    · simpa [ρ', wrapIdx_zero ia ib hiab] using hρinit
    · intro n
      rcases wrapIdx_succ ia ib n hiab with ⟨_, hsucc⟩ | ⟨heq, hwrap⟩
      · simpa [ρ', π', M, mkFinModel, hsucc] using hρstep (wrapIdx ia ib n)
      · have hs := hρstep (wrapIdx ia ib n)
        rw [heq, ← hρeq] at hs
        simpa [ρ', π', M, mkFinModel, hwrap] using hs
    · intro n
      let t := ia + n * (ib - ia)
      have ht_ge : n ≤ t := by
        have hpos : 1 ≤ ib - ia := by omega
        have : n ≤ n * (ib - ia) := Nat.le_mul_of_pos_right n hpos
        omega
      have hwt : wrapIdx ia ib t = ia := by
        unfold wrapIdx
        have hnot : ¬ (t < ia) := by omega
        simp [hnot, t]
      exact ⟨t, ht_ge, by simpa [ρ', hwt] using hia_acc⟩
  have hnotφ' : ¬ evalLTL φ (fun i => M.val (π' i)) :=
    (nbaOfLTL_iff (.not φ) (fun i => M.val (π' i))).mp hacc'
  refine ⟨M, hfin, ⟨s₀, hs₀B⟩, ?_, ?_⟩
  · intro hA'
    exact hnotφ' (hA' π' hpath')
  · exact (evalCTL_mkFinModel K ψ extra B hbasis ψ (mem_subCTL_self ψ) ⟨s₀, hs₀B⟩).mpr hψ

end FMP

end OMA.P_ltl_in_ctl_decidable_R1_H1

theorem OMA.solution : OMA.R_ltl_in_ctl_decidable_R1.H1 := by
  intro φ ψ hfin K s
  constructor
  · intro hA
    by_contra hnotψ
    obtain ⟨M, hMfin, u₀, hMA, hMnotψ⟩ :=
      OMA.P_ltl_in_ctl_decidable_R1_H1.fmp_A φ (.not ψ) K s hA hnotψ
    exact hMnotψ ((hfin M hMfin u₀).mp hMA)
  · intro hψ
    by_contra hnotA
    obtain ⟨M, hMfin, u₀, hMnotA, hMψ⟩ :=
      OMA.P_ltl_in_ctl_decidable_R1_H1.fmp_E φ ψ K s hnotA hψ
    exact hMnotA ((hfin M hMfin u₀).mpr hMψ)
