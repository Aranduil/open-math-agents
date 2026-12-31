import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1

open OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2

private def LinRels {M : ℕ} (c : Fin M → Fin (M + 1) × Bool) : Set (FreeGroup (Fin (M + 1))) :=
  Set.range fun j : Fin M =>
    FreeGroup.of j.castSucc * FreeGroup.mk [c j] * (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹

private structure Tour (m : ℕ) (p : Fin m → Fin (m + 1)) where
  v : Fin (2 * m + 1) → Fin (m + 1)
  rep : Fin (m + 1) → Fin (2 * m + 1)
  edge : Fin (2 * m) → Fin m
  dir : Fin (2 * m) → Bool
  hrep : ∀ x : Fin (m + 1), v (rep x) = x
  hstep : ∀ k : Fin (2 * m),
    if dir k then v k.castSucc = p (edge k) ∧ v k.succ = (edge k).succ
    else v k.castSucc = (edge k).succ ∧ v k.succ = p (edge k)
  hfwd : ∀ i : Fin m, ∃ k : Fin (2 * m), edge k = i ∧ dir k = true
  hcollapse : ∀ {G : Type} [Group G] (g : Fin (2 * m + 1) → G) (u : Fin m → G),
    (∀ k : Fin (2 * m),
      let uk := if dir k then u (edge k) else (u (edge k))⁻¹
      g k.castSucc * uk = uk * g k.succ) →
    ∀ j : Fin (2 * m + 1), g j = g (rep (v j))

private lemma exists_tour : ∀ (m : ℕ) (p : Fin m → Fin (m + 1)),
    (∀ i, p i ≤ i.castSucc) → Nonempty (Tour m p) := by
  intro m
  induction m with
  | zero =>
    intro p _
    exact ⟨{
      v := fun _ => 0
      rep := fun _ => 0
      edge := Fin.elim0
      dir := Fin.elim0
      hrep := fun x => by fin_cases x; rfl
      hstep := fun k => Fin.elim0 k
      hfwd := fun i => Fin.elim0 i
      hcollapse := fun g _ _ j => by fin_cases j; rfl }⟩
  | succ m ih =>
    intro p hp
    let p₀ : Fin m → Fin (m + 1) := fun i =>
      ⟨(p i.castSucc).val, Nat.lt_succ_of_le (le_trans (hp i.castSucc) (Nat.le_of_lt i.isLt))⟩
    have hp₀_eq : ∀ i : Fin m, (p₀ i).castSucc = p i.castSucc := fun _ => Fin.ext rfl
    have hp₀ : ∀ i : Fin m, p₀ i ≤ i.castSucc := fun i => hp i.castSucc
    obtain ⟨T⟩ := ih p₀ hp₀
    let uPar : Fin (m + 1) :=
      ⟨(p (Fin.last m)).val, Nat.lt_succ_of_le (hp (Fin.last m))⟩
    have huPar : uPar.castSucc = p (Fin.last m) := Fin.ext rfl
    let idx : ℕ := (T.rep uPar).val
    have hidx : idx ≤ 2 * m := Nat.le_of_lt_succ (T.rep uPar).isLt
    let v' : Fin (2 * (m + 1) + 1) → Fin (m + 2) := fun j =>
      if h1 : j.val ≤ idx then (T.v ⟨j.val, by omega⟩).castSucc
      else if _ : j.val = idx + 1 then Fin.last (m + 1)
      else (T.v ⟨j.val - 2, by omega⟩).castSucc
    let rep' : Fin (m + 2) → Fin (2 * (m + 1) + 1) :=
      Fin.lastCases ⟨idx + 1, by omega⟩ fun x =>
        if (T.rep x).val ≤ idx then ⟨(T.rep x).val, by omega⟩
        else ⟨(T.rep x).val + 2, by omega⟩
    let edge' : Fin (2 * (m + 1)) → Fin (m + 1) := fun k =>
      if h1 : k.val < idx then (T.edge ⟨k.val, by omega⟩).castSucc
      else if _ : k.val = idx then Fin.last m
      else if _ : k.val = idx + 1 then Fin.last m
      else (T.edge ⟨k.val - 2, by omega⟩).castSucc
    let dir' : Fin (2 * (m + 1)) → Bool := fun k =>
      if h1 : k.val < idx then T.dir ⟨k.val, by omega⟩
      else if _ : k.val = idx then true
      else if _ : k.val = idx + 1 then false
      else T.dir ⟨k.val - 2, by omega⟩
    exact ⟨{
      v := v'
      rep := rep'
      edge := edge'
      dir := dir'
      hrep := by
        intro y
        refine Fin.lastCases ?_ ?_ y
        · simp only [rep', Fin.lastCases_last, v']
          have h1 : ¬ (idx + 1 ≤ idx) := by omega
          simp [h1]
        · intro x
          simp only [rep', Fin.lastCases_castSucc]
          split_ifs with hle
          · simp only [v', hle, ↓reduceDIte]
            exact congrArg Fin.castSucc (T.hrep x)
          · have h1 : ¬ ((T.rep x).val + 2 ≤ idx) := by omega
            have h2 : ¬ ((T.rep x).val + 2 = idx + 1) := by omega
            simp only [v', h1, h2, ↓reduceDIte]
            have hsub : (⟨(T.rep x).val + 2 - 2, by omega⟩ : Fin (2 * m + 1)) = T.rep x :=
              Fin.ext (by dsimp; omega)
            rw [hsub, T.hrep x]
      hstep := by
        intro k
        by_cases h1 : k.val < idx
        · have hk1 : k.castSucc.val ≤ idx := by change k.val ≤ idx; omega
          have hk2 : k.succ.val ≤ idx := by change k.val + 1 ≤ idx; omega
          simp only [dir', edge', h1, ↓reduceDIte, v', hk1, hk2]
          have hc1 : (⟨k.castSucc.val, by omega⟩ : Fin (2 * m + 1)) =
              (⟨k.val, by omega⟩ : Fin (2 * m)).castSucc := Fin.ext rfl
          have hc2 : (⟨k.succ.val, by omega⟩ : Fin (2 * m + 1)) =
              (⟨k.val, by omega⟩ : Fin (2 * m)).succ := Fin.ext rfl
          rw [hc1, hc2]
          have hst := T.hstep ⟨k.val, by omega⟩
          cases hdir : T.dir ⟨k.val, by omega⟩ <;> simp only [hdir] at hst ⊢
          · exact ⟨by rw [hst.1]; rfl, by rw [hst.2, hp₀_eq]⟩
          · exact ⟨by rw [hst.1, hp₀_eq], by rw [hst.2]; rfl⟩
        · by_cases h2 : k.val = idx
          · have hk1 : k.castSucc.val ≤ idx := by change k.val ≤ idx; omega
            have hk2a : ¬ (k.succ.val ≤ idx) := by change ¬ (k.val + 1 ≤ idx); omega
            have hk2b : k.succ.val = idx + 1 := by change k.val + 1 = idx + 1; omega
            have hd : dir' k = true := by dsimp only [dir']; rw [dif_neg h1, dif_pos h2]
            have he : edge' k = Fin.last m := by dsimp only [edge']; rw [dif_neg h1, dif_pos h2]
            have hv1 : v' k.castSucc = (T.v ⟨k.castSucc.val, by omega⟩).castSucc := by
              dsimp only [v']; rw [dif_pos hk1]
            have hv2 : v' k.succ = Fin.last (m + 1) := by
              dsimp only [v']; rw [dif_neg hk2a, dif_pos hk2b]
            rw [if_pos hd, he, hv1, hv2]
            have hrep_idx : (⟨k.castSucc.val, by omega⟩ : Fin (2 * m + 1)) = T.rep uPar :=
              Fin.ext h2
            rw [hrep_idx, T.hrep uPar, huPar]
            exact ⟨rfl, rfl⟩
          · by_cases h3 : k.val = idx + 1
            · have hk1a : ¬ (k.castSucc.val ≤ idx) := by change ¬ (k.val ≤ idx); omega
              have hk1b : k.castSucc.val = idx + 1 := h3
              have hk2a : ¬ (k.succ.val ≤ idx) := by change ¬ (k.val + 1 ≤ idx); omega
              have hk2b : ¬ (k.succ.val = idx + 1) := by change ¬ (k.val + 1 = idx + 1); omega
              have hd : dir' k = false := by
                dsimp only [dir']; rw [dif_neg h1, dif_neg h2, dif_pos h3]
              have he : edge' k = Fin.last m := by
                dsimp only [edge']; rw [dif_neg h1, dif_neg h2, dif_pos h3]
              have hv1 : v' k.castSucc = Fin.last (m + 1) := by
                dsimp only [v']; rw [dif_neg hk1a, dif_pos hk1b]
              have hv2 : v' k.succ = (T.v ⟨k.succ.val - 2, by omega⟩).castSucc := by
                dsimp only [v']; rw [dif_neg hk2a, dif_neg hk2b]
              rw [if_neg (by rw [hd]; exact Bool.false_ne_true), he, hv1, hv2]
              have hrep_idx : (⟨k.succ.val - 2, by omega⟩ : Fin (2 * m + 1)) = T.rep uPar :=
                Fin.ext (by dsimp; change k.val + 1 - 2 = idx; omega)
              rw [hrep_idx, T.hrep uPar, huPar]
              exact ⟨rfl, rfl⟩
            · have hk1a : ¬ (k.castSucc.val ≤ idx) := by change ¬ (k.val ≤ idx); omega
              have hk1b : ¬ (k.castSucc.val = idx + 1) := h3
              have hk2a : ¬ (k.succ.val ≤ idx) := by change ¬ (k.val + 1 ≤ idx); omega
              have hk2b : ¬ (k.succ.val = idx + 1) := by change ¬ (k.val + 1 = idx + 1); omega
              simp only [dir', edge', h1, h2, h3, ↓reduceDIte, v', hk1a, hk1b, hk2a, hk2b]
              have hst := T.hstep ⟨k.val - 2, by omega⟩
              have hc1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (2 * m + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin (2 * m)).castSucc := Fin.ext rfl
              have hc2 : (⟨k.succ.val - 2, by omega⟩ : Fin (2 * m + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin (2 * m)).succ :=
                Fin.ext (by dsimp; omega)
              rw [hc1, hc2]
              cases hdir : T.dir ⟨k.val - 2, by omega⟩ <;> simp only [hdir] at hst ⊢
              · exact ⟨by rw [hst.1]; rfl, by rw [hst.2, hp₀_eq]⟩
              · exact ⟨by rw [hst.1, hp₀_eq], by rw [hst.2]; rfl⟩
      hfwd := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨⟨idx, by omega⟩, ?_, ?_⟩
          · simp [edge']
          · simp [dir']
        · intro i₀
          obtain ⟨k₀, hk₀e, hk₀d⟩ := T.hfwd i₀
          by_cases hlt : k₀.val < idx
          · refine ⟨⟨k₀.val, by omega⟩, ?_, ?_⟩
            · simp [edge', hlt, hk₀e]
            · simp [dir', hlt, hk₀d]
          · refine ⟨⟨k₀.val + 2, by omega⟩, ?_, ?_⟩
            · have h1 : ¬ (k₀.val + 2 < idx) := by omega
              have h2 : ¬ (k₀.val + 2 = idx) := by omega
              have h3 : ¬ (k₀.val + 2 = idx + 1) := by omega
              simp only [edge', h1, h2, h3, ↓reduceDIte]
              have hsub : (⟨k₀.val + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ :=
                Fin.ext (by dsimp; omega)
              rw [hsub, hk₀e]
            · have h1 : ¬ (k₀.val + 2 < idx) := by omega
              have h2 : ¬ (k₀.val + 2 = idx) := by omega
              have h3 : ¬ (k₀.val + 2 = idx + 1) := by omega
              simp only [dir', h1, h2, h3, ↓reduceDIte]
              have hsub : (⟨k₀.val + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ :=
                Fin.ext (by dsimp; omega)
              rw [hsub, hk₀d]
      hcollapse := by
        intro G _ g u hrel
        have heq_splice : g ⟨idx + 2, by omega⟩ = g ⟨idx, by omega⟩ := by
          have hr1 := hrel ⟨idx, by omega⟩
          have hr2 := hrel ⟨idx + 1, by omega⟩
          have hd1 : dir' ⟨idx, by omega⟩ = true := by simp [dir']
          have he1 : edge' ⟨idx, by omega⟩ = Fin.last m := by simp [edge']
          have hd2 : dir' ⟨idx + 1, by omega⟩ = false := by
            have h1 : ¬ (idx + 1 < idx) := by omega
            simp [dir', h1]
          have he2 : edge' ⟨idx + 1, by omega⟩ = Fin.last m := by
            have h1 : ¬ (idx + 1 < idx) := by omega
            simp [edge', h1]
          dsimp only at hr1 hr2
          rw [hd1, he1] at hr1
          rw [hd2, he2] at hr2
          simp only [↓reduceIte] at hr1 hr2
          have hc1 : (⟨idx, by omega⟩ : Fin (2 * (m + 1))).castSucc = ⟨idx, by omega⟩ := rfl
          have hs1 : (⟨idx, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨idx + 1, by omega⟩ := rfl
          have hc2 : (⟨idx + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc = ⟨idx + 1, by omega⟩ := rfl
          have hs2 : (⟨idx + 1, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨idx + 2, by omega⟩ := rfl
          rw [hc1, hs1] at hr1
          rw [hc2, hs2] at hr2
          have hr2' : u (Fin.last m) * g ⟨idx + 1, by omega⟩ =
              g ⟨idx + 2, by omega⟩ * u (Fin.last m) := by
            have hmul := congrArg (fun z => u (Fin.last m) * z * u (Fin.last m)) hr2
            simpa [mul_assoc] using hmul
          exact mul_right_cancel (hr2'.symm.trans hr1.symm)
        let g₀ : Fin (2 * m + 1) → G := fun j₀ =>
          if j₀.val ≤ idx then g ⟨j₀.val, by omega⟩ else g ⟨j₀.val + 2, by omega⟩
        let u₀ : Fin m → G := fun i₀ => u i₀.castSucc
        have hg₀_rel : ∀ k₀ : Fin (2 * m),
            let uk := if T.dir k₀ then u₀ (T.edge k₀) else (u₀ (T.edge k₀))⁻¹
            g₀ k₀.castSucc * uk = uk * g₀ k₀.succ := by
          intro k₀
          by_cases hlt : k₀.val < idx
          · have h1 : k₀.castSucc.val ≤ idx := by change k₀.val ≤ idx; omega
            have h2 : k₀.succ.val ≤ idx := by change k₀.val + 1 ≤ idx; omega
            have hr := hrel ⟨k₀.val, by omega⟩
            dsimp only [g₀, u₀] at hr ⊢
            simp only [h1, h2, ↓reduceIte, dir', edge', hlt, ↓reduceDIte] at hr ⊢
            exact hr
          · by_cases heq : k₀.val = idx
            · have h1 : k₀.castSucc.val ≤ idx := by change k₀.val ≤ idx; omega
              have h2 : ¬ (k₀.succ.val ≤ idx) := by change ¬ (k₀.val + 1 ≤ idx); omega
              have hr := hrel ⟨idx + 2, by omega⟩
              have ha : ¬ (idx + 2 < idx) := by omega
              have hb : ¬ (idx + 2 = idx) := by omega
              have hc : ¬ (idx + 2 = idx + 1) := by omega
              dsimp only [g₀, u₀] at hr ⊢
              simp only [h1, h2, ↓reduceIte]
              simp only [dir', edge', ha, hb, hc, ↓reduceDIte] at hr
              have hsub : (⟨idx + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ := Fin.ext heq.symm
              rw [hsub] at hr
              have hcs : (⟨k₀.castSucc.val, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                  ⟨idx, by omega⟩ := Fin.ext heq
              have hsc : (⟨k₀.succ.val + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                  (⟨idx + 2, by omega⟩ : Fin (2 * (m + 1))).succ :=
                Fin.ext (by dsimp; omega)
              rw [hcs, ← heq_splice, hsc]
              exact hr
            · have h1 : ¬ (k₀.castSucc.val ≤ idx) := by change ¬ (k₀.val ≤ idx); omega
              have h2 : ¬ (k₀.succ.val ≤ idx) := by change ¬ (k₀.val + 1 ≤ idx); omega
              have hr := hrel ⟨k₀.val + 2, by omega⟩
              have ha : ¬ (k₀.val + 2 < idx) := by omega
              have hb : ¬ (k₀.val + 2 = idx) := by omega
              have hc : ¬ (k₀.val + 2 = idx + 1) := by omega
              dsimp only [g₀, u₀] at hr ⊢
              simp only [h1, h2, ↓reduceIte]
              simp only [dir', edge', ha, hb, hc, ↓reduceDIte] at hr
              have hsub : (⟨k₀.val + 2 - 2, by omega⟩ : Fin (2 * m)) = k₀ :=
                Fin.ext (by dsimp; omega)
              rw [hsub] at hr
              exact hr
        have hcol₀ := T.hcollapse g₀ u₀ hg₀_rel
        have hrep_g₀ : ∀ x : Fin (m + 1), g (rep' x.castSucc) = g₀ (T.rep x) := by
          intro x
          simp only [rep', Fin.lastCases_castSucc, g₀]
          split_ifs <;> rfl
        intro j
        by_cases h1 : j.val ≤ idx
        · simp only [v', h1, ↓reduceDIte, hrep_g₀]
          have hj₀ := hcol₀ ⟨j.val, by omega⟩
          simpa [g₀, h1] using hj₀
        · by_cases h2 : j.val = idx + 1
          · dsimp only [v']
            rw [dif_neg h1, dif_pos h2]
            dsimp only [rep']
            rw [Fin.lastCases_last]
            exact congrArg g (Fin.ext h2)
          · simp only [v', h1, h2, ↓reduceDIte, hrep_g₀]
            have hj₀ := hcol₀ ⟨j.val - 2, by omega⟩
            by_cases h3 : j.val = idx + 2
            · have hle : (⟨j.val - 2, by omega⟩ : Fin (2 * m + 1)).val ≤ idx := by
                change j.val - 2 ≤ idx; omega
              have hlhs : g₀ ⟨j.val - 2, by omega⟩ = g ⟨idx, by omega⟩ := by
                dsimp only [g₀]; rw [if_pos hle]; exact congrArg g (Fin.ext (by dsimp; omega))
              calc g j = g ⟨idx + 2, by omega⟩ := congrArg g (Fin.ext h3)
                _ = g ⟨idx, by omega⟩ := heq_splice
                _ = g₀ ⟨j.val - 2, by omega⟩ := hlhs.symm
                _ = g₀ (T.rep (T.v ⟨j.val - 2, by omega⟩)) := hj₀
            · have hnle : ¬ ((⟨j.val - 2, by omega⟩ : Fin (2 * m + 1)).val ≤ idx) := by
                change ¬ (j.val - 2 ≤ idx); omega
              have hlhs : g₀ ⟨j.val - 2, by omega⟩ = g j := by
                dsimp only [g₀]; rw [if_neg hnle]; exact congrArg g (Fin.ext (by dsimp; omega))
              rw [← hlhs]
              exact hj₀ }⟩

private theorem linearize_tree :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro n p c hn hp hc R
  obtain ⟨T⟩ := exists_tour n p hp
  let c' : Fin (2 * n) → Fin (2 * n + 1) × Bool := fun k =>
    (T.rep (c (T.edge k)).1, if T.dir k then (c (T.edge k)).2 else !(c (T.edge k)).2)
  refine ⟨2 * n, c', by omega, ?_, ?_⟩
  · intro k
    have hst := T.hstep k
    have hci := hc (T.edge k)
    constructor
    · intro hEq
      have hv := congrArg T.v hEq
      dsimp only [c'] at hv
      rw [T.hrep] at hv
      cases hdir : T.dir k <;> simp only [hdir] at hst
      · exact hci.2 (hv.trans hst.1)
      · exact hci.1 (hv.trans hst.1)
    · intro hEq
      have hv := congrArg T.v hEq
      dsimp only [c'] at hv
      rw [T.hrep] at hv
      cases hdir : T.dir k <;> simp only [hdir] at hst
      · exact hci.1 (hv.trans hst.2)
      · exact hci.2 (hv.trans hst.2)
  · let G_tree := PresentedGroup R
    let G_lin := PresentedGroup (LinRels c')
    have hsingle_lift {α H : Type} [Group H] (f : α → H) (q : α × Bool) :
        FreeGroup.lift f (FreeGroup.mk [q]) = if q.2 then f q.1 else (f q.1)⁻¹ := by
      rw [FreeGroup.lift_mk]
      rcases q with ⟨a, b⟩
      cases b <;> simp
    have htree_edge (i : Fin n) :
        let ui := if (c i).2 then (PresentedGroup.of (rels := R) (c i).1)
                  else (PresentedGroup.of (rels := R) (c i).1)⁻¹
        PresentedGroup.of (rels := R) (p i) * ui =
          ui * PresentedGroup.of (rels := R) i.succ := by
      have hm : FreeGroup.of (p i) * FreeGroup.mk [c i] *
          (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹ ∈ R := ⟨i, rfl⟩
      have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
      have hproj : PresentedGroup.mk R = FreeGroup.lift (PresentedGroup.of (rels := R)) := by
        symm; apply FreeGroup.ext_hom; intro x; rfl
      rw [hproj] at heq
      simpa only [map_mul, FreeGroup.lift_apply_of, hsingle_lift] using heq
    have hψ_rel : ∀ r ∈ LinRels c',
        FreeGroup.lift (fun j : Fin (2 * n + 1) => PresentedGroup.of (rels := R) (T.v j)) r = 1 := by
      rintro _ ⟨k, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hsingle_lift]
      apply mul_inv_eq_one.mpr
      have hst := T.hstep k
      have hte := htree_edge (T.edge k)
      dsimp only [c'] at hte ⊢
      rw [T.hrep]
      rcases Bool.eq_false_or_eq_true (T.dir k) with hdir | hdir
      · simp only [hdir, ↓reduceIte] at hst ⊢
        rw [hst.1, hst.2]
        exact hte
      · rcases Bool.eq_false_or_eq_true (c (T.edge k)).2 with hfl | hfl
        · simp only [hdir, hfl, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hst hte ⊢
          rw [hst.1, hst.2]
          have hmul := congrArg (fun z => (PresentedGroup.of (rels := R) (c (T.edge k)).1)⁻¹ * z *
              (PresentedGroup.of (rels := R) (c (T.edge k)).1)⁻¹) hte
          simpa [mul_assoc] using hmul.symm
        · simp only [hdir, hfl, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hst hte ⊢
          rw [hst.1, hst.2]
          have hmul := congrArg (fun z => PresentedGroup.of (rels := R) (c (T.edge k)).1 * z *
              PresentedGroup.of (rels := R) (c (T.edge k)).1) hte
          simpa [mul_assoc] using hmul.symm
    let ψ : G_lin →* G_tree := PresentedGroup.toGroup hψ_rel
    let g_lin : Fin (2 * n + 1) → G_lin := PresentedGroup.of (rels := LinRels c')
    let u_lin : Fin n → G_lin := fun i =>
      if (c i).2 then g_lin (T.rep (c i).1) else (g_lin (T.rep (c i).1))⁻¹
    have hlin_step : ∀ k : Fin (2 * n),
        let uk := if T.dir k then u_lin (T.edge k) else (u_lin (T.edge k))⁻¹
        g_lin k.castSucc * uk = uk * g_lin k.succ := by
      intro k
      have hm : FreeGroup.of k.castSucc * FreeGroup.mk [c' k] *
          (FreeGroup.mk [c' k] * FreeGroup.of k.succ)⁻¹ ∈ LinRels c' := ⟨k, rfl⟩
      have heq := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
      have hproj : PresentedGroup.mk (LinRels c') = FreeGroup.lift g_lin := by
        symm; apply FreeGroup.ext_hom; intro x; rfl
      rw [hproj] at heq
      simp only [map_mul, FreeGroup.lift_apply_of, hsingle_lift] at heq
      dsimp only [c', u_lin] at heq ⊢
      cases hdir : T.dir k <;> cases hfl : (c (T.edge k)).2 <;>
        simp [hdir, hfl] at heq ⊢ <;> exact heq
    have hcol := T.hcollapse g_lin u_lin hlin_step
    have hφ_rel : ∀ r ∈ R,
        FreeGroup.lift (fun x : Fin (n + 1) => g_lin (T.rep x)) r = 1 := by
      rintro _ ⟨i, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hsingle_lift]
      apply mul_inv_eq_one.mpr
      obtain ⟨k, hke, hkd⟩ := T.hfwd i
      have hst := T.hstep k
      have hls := hlin_step k
      dsimp only at hls
      rw [hkd, hke] at hst hls
      simp only [↓reduceIte] at hst hls
      rw [hcol k.castSucc, hst.1, hcol k.succ, hst.2] at hls
      exact hls
    let φ : G_tree →* G_lin := PresentedGroup.toGroup hφ_rel
    refine ⟨φ, ψ, ?_⟩
    have hcomp : ψ.comp φ = MonoidHom.id G_tree := by
      apply PresentedGroup.ext
      intro x
      change ψ (φ (PresentedGroup.of (rels := R) x)) = PresentedGroup.of (rels := R) x
      rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, T.hrep x]
    intro z
    exact DFunLike.congr_fun hcomp z

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H1 :=
  OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1.linearize_tree
