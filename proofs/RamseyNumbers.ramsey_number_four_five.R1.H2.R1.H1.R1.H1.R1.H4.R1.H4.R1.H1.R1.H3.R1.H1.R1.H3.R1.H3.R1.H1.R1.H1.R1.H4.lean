import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-
Proof of H4 for CaseMin 666115 486176 [(57, true), (148, true), (162, false)].
Cube gives G.Adj 12 17 and not G.Adj 14 17.
Automorphism tauA = [4,3,6,1,0,5,2] on A maps (10,17) -> (14,17) at the first position of fesLit,
so lex-min gives not G.Adj 10 17.
Since vertex 17 has degree 0 inside B (bw = 486176) and deg_R(17) >= 5,
the 5 remaining vertices {11, 12, 13, 15, 16} of A must all be adjacent to 17,
giving G.Adj 11 17 and G.Adj 13 17.
Then automorphism tauB = [0,2,1,4,3,6,5] on A agrees with identity on (10,17), (11,17), (12,17)
and maps (13,17) (edge) to (14,17) (non-edge), contradicting lex-min.
-/

-- Step: RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4
-- Credit: @CainMinami

namespace RamseyH4

open Finset SimpleGraph

private def edgeBitC (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def vtx (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private def mkPerm (f g : Fin 24 → Fin 24) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    Equiv.Perm (Fin 24) :=
  ⟨f, g, hgf, hfg⟩

-- Automorphism tauA of A (aw = 666115): [4,3,6,1,0,5,2] on {10..16}, fixing 0..9 and 17..23
private def fA (x : Fin 24) : Fin 24 :=
  match x.val with
  | 10 => 14 | 11 => 13 | 12 => 16 | 13 => 11 | 14 => 10 | 15 => 15 | 16 => 12
  | _ => x

private def tauA : Equiv.Perm (Fin 24) :=
  mkPerm fA fA (by decide) (by decide)

-- Automorphism tauB of A (aw = 666115): [0,2,1,4,3,6,5] on {10..16}, fixing 0..9 and 17..23
private def fB (x : Fin 24) : Fin 24 :=
  match x.val with
  | 11 => 12 | 12 => 11
  | 13 => 14 | 14 => 13
  | 15 => 16 | 16 => 15
  | _ => x

private def tauB : Equiv.Perm (Fin 24) :=
  mkPerm fB fB (by decide) (by decide)

private lemma foldl_strict_mono (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ1 σ2 : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) {a1 a2 : Nat}, a1 < a2 →
      xs.foldl (fun acc pr => 2 * acc + if G.Adj (σ1 (vtx pr.1)) (σ1 (vtx pr.2)) then 1 else 0) a1 <
      xs.foldl (fun acc pr => 2 * acc + if G.Adj (σ2 (vtx pr.1)) (σ2 (vtx pr.2)) then 1 else 0) a2
  | [], _, _, h => h
  | _ :: xs, _, _, h => foldl_strict_mono G σ1 σ2 xs (by dsimp only; split_ifs <;> omega)

private lemma tauA_ok :
    tauA 0 = 0 ∧ tauA 1 = 1 ∧
    (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (tauA x).val ∧ (tauA x).val < 10) ∧
    (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (tauA x).val ∧ (tauA x).val < 17) ∧
    (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (tauA x).val ∧ (tauA x).val < 24) ∧
    (∀ i j : Fin 8, edgeBitC 15062688 i.val j.val =
      edgeBitC 15062688 ((tauA ⟨(2 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)
        ((tauA ⟨(2 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)) ∧
    (∀ i j : Fin 7, edgeBitC 666115 i.val j.val =
      edgeBitC 666115 ((tauA ⟨(10 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)
        ((tauA ⟨(10 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)) ∧
    (∀ i j : Fin 7, edgeBitC 486176 i.val j.val =
      edgeBitC 486176 ((tauA ⟨(17 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)
        ((tauA ⟨(17 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)) := by
  decide

private lemma tauB_ok :
    tauB 0 = 0 ∧ tauB 1 = 1 ∧
    (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (tauB x).val ∧ (tauB x).val < 10) ∧
    (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (tauB x).val ∧ (tauB x).val < 17) ∧
    (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (tauB x).val ∧ (tauB x).val < 24) ∧
    (∀ i j : Fin 8, edgeBitC 15062688 i.val j.val =
      edgeBitC 15062688 ((tauB ⟨(2 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)
        ((tauB ⟨(2 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)) ∧
    (∀ i j : Fin 7, edgeBitC 666115 i.val j.val =
      edgeBitC 666115 ((tauB ⟨(10 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)
        ((tauB ⟨(10 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)) ∧
    (∀ i j : Fin 7, edgeBitC 486176 i.val j.val =
      edgeBitC 486176 ((tauB ⟨(17 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)
        ((tauB ⟨(17 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)) := by
  decide

private lemma not_adj_head (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) (u v : Nat) (rest : List (Nat × Nat))
    (hle : ((u, v) :: rest).foldl (fun a pr => 2 * a + if G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx pr.1)) ((1 : Equiv.Perm (Fin 24)) (vtx pr.2)) then 1 else 0) 0 ≤
           ((u, v) :: rest).foldl (fun a pr => 2 * a + if G.Adj (σ (vtx pr.1)) (σ (vtx pr.2)) then 1 else 0) 0)
    (hnot : ¬ G.Adj (σ (vtx u)) (σ (vtx v))) :
    ¬ G.Adj (vtx u) (vtx v) := by
  intro hadj
  simp only [List.foldl_cons] at hle
  have hadj1 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx u)) ((1 : Equiv.Perm (Fin 24)) (vtx v)) := hadj
  rw [if_pos hadj1, if_neg hnot] at hle
  have hlt := foldl_strict_mono G σ 1 rest (a1 := 2 * 0 + 0) (a2 := 2 * 0 + 1) (by omega)
  omega

private lemma contra_prefix4 (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (rest : List (Nat × Nat))
    (hle : ((10, 17) :: (11, 17) :: (12, 17) :: (13, 17) :: rest).foldl
            (fun a pr => 2 * a + if G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx pr.1)) ((1 : Equiv.Perm (Fin 24)) (vtx pr.2)) then 1 else 0) 0 ≤
           ((10, 17) :: (11, 17) :: (12, 17) :: (13, 17) :: rest).foldl
            (fun a pr => 2 * a + if G.Adj (tauB (vtx pr.1)) (tauB (vtx pr.2)) then 1 else 0) 0)
    (h10 : ¬ G.Adj 10 17)
    (h11 : G.Adj 11 17)
    (h12 : G.Adj 12 17)
    (h13 : G.Adj 13 17)
    (h14 : ¬ G.Adj 14 17) : False := by
  simp only [List.foldl_cons] at hle
  have e1 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 10)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 10 17 := Iff.rfl
  have e2 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 11)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 11 17 := Iff.rfl
  have e3 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 12)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 12 17 := Iff.rfl
  have e4 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 13)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 13 17 := Iff.rfl
  have t1 : G.Adj (tauB (vtx 10)) (tauB (vtx 17)) ↔ G.Adj 10 17 := Iff.rfl
  have t2 : G.Adj (tauB (vtx 11)) (tauB (vtx 17)) ↔ G.Adj 12 17 := Iff.rfl
  have t3 : G.Adj (tauB (vtx 12)) (tauB (vtx 17)) ↔ G.Adj 11 17 := Iff.rfl
  have t4 : G.Adj (tauB (vtx 13)) (tauB (vtx 17)) ↔ G.Adj 14 17 := Iff.rfl
  rw [if_neg (mt e1.mp h10), if_pos (e2.mpr h11), if_pos (e3.mpr h12), if_pos (e4.mpr h13),
      if_neg (mt t1.mp h10), if_pos (t2.mpr h12), if_pos (t3.mpr h11), if_neg (mt t4.mp h14)] at hle
  have hlt := foldl_strict_mono G tauB 1 rest
    (a1 := 2 * (2 * (2 * (2 * 0 + 0) + 1) + 1) + 0)
    (a2 := 2 * (2 * (2 * (2 * 0 + 0) + 1) + 1) + 1) (by omega)
  omega

end RamseyH4

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro G _ hMp hMin hCube
  have h12_17 : G.Adj 12 17 := by
    have h := (hCube (148, true) (by simp)).2
    change decide (G.Adj 12 17) = true at h
    exact of_decide_eq_true h
  have h14_17 : ¬ G.Adj 14 17 := by
    have h := (hCube (162, false) (by simp)).2
    change decide (G.Adj 14 17) = false at h
    exact of_decide_eq_false h
  have h10_17 : ¬ G.Adj 10 17 := by
    have hle := hMin RamseyH4.tauA RamseyH4.tauA_ok
    exact RamseyH4.not_adj_head G RamseyH4.tauA 10 17 _ hle h14_17
  have hdegR17 : 5 ≤ ((Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj 17)).card :=
    (hMp.2.2.2.2.2.2.2.1 17 (by decide)).1
  have hpinB := hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnotB : ∀ j : Fin 7, ¬ G.Adj 17 ⟨17 + j.val, by omega⟩ := by
    intro j
    by_cases hj : j.val = 0
    · have heq : (⟨17 + j.val, by omega⟩ : Fin 24) = 17 := Fin.ext (by dsimp; omega)
      rw [heq]; exact G.loopless.irrefl 17
    · have hlt : (⟨0, by decide⟩ : Fin 7) < j := by change 0 < j.val; omega
      have h := hpinB ⟨0, by decide⟩ j hlt
      intro hadj
      have hbit : (486176 : Nat).testBit (j.val * (j.val - 1) / 2 + 0) = true := h.mp hadj
      have hchk : ∀ k : Fin 7, k.val ≠ 0 → (486176 : Nat).testBit (k.val * (k.val - 1) / 2 + 0) = false := by decide
      rw [hchk j hj] at hbit; cases hbit
  let S : Finset (Fin 24) := (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj 17)
  let T : Finset (Fin 24) := {11, 12, 13, 15, 16}
  have hsub : S ⊆ T := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨hv10, hadj⟩
    by_cases h17 : v.val < 17
    · have hne10 : v ≠ 10 := fun h => h10_17 (h ▸ (G.adj_comm _ _).mp hadj)
      have hne14 : v ≠ 14 := fun h => h14_17 (h ▸ (G.adj_comm _ _).mp hadj)
      have hv10' : v.val ≠ 10 := fun h => hne10 (Fin.ext h)
      have hv14' : v.val ≠ 14 := fun h => hne14 (Fin.ext h)
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      have hval : v.val = 11 ∨ v.val = 12 ∨ v.val = 13 ∨ v.val = 15 ∨ v.val = 16 := by omega
      rcases hval with h | h | h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; left; exact Fin.ext h
      · right; right; right; left; exact Fin.ext h
      · right; right; right; right; exact Fin.ext h
    · exfalso
      have hv17 : 17 ≤ v.val := by omega
      have hlt7 : v.val - 17 < 7 := by omega
      have heq : (⟨17 + (v.val - 17), by omega⟩ : Fin 24) = v := Fin.ext (by dsimp; omega)
      exact hnotB ⟨v.val - 17, hlt7⟩ (heq.symm ▸ hadj)
  have hcardT : T.card = 5 := by decide
  have hcardS : 5 ≤ S.card := hdegR17
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h11_17 : G.Adj 11 17 := by
    have hmem : (11 : Fin 24) ∈ S := by rw [hST]; decide
    exact (G.adj_comm _ _).mp (Finset.mem_filter.mp hmem).2
  have h13_17 : G.Adj 13 17 := by
    have hmem : (13 : Fin 24) ∈ S := by rw [hST]; decide
    exact (G.adj_comm _ _).mp (Finset.mem_filter.mp hmem).2
  exact RamseyH4.contra_prefix4 G _ (hMin RamseyH4.tauB RamseyH4.tauB_ok) h10_17 h11_17 h12_17 h13_17 h14_17
