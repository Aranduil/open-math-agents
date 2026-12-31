import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Broersma-Hoede (1999) perfect matching lift via strong induction.

open SimpleGraph

namespace OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H3

lemma span_quotient {V W : Type} (T : SimpleGraph V) (tree : T.IsTree) (r : V → W)
    (onto : Function.Surjective r) :
    ∃ S : SimpleGraph W, S.IsTree ∧ ∀ i j, S.Adj i j →
      ∃ x y, T.Adj x y ∧ r x = i ∧ r y = j := by
  let Q : SimpleGraph W := {
    Adj := fun i j => i ≠ j ∧ ∃ x y, T.Adj x y ∧ r x = i ∧ r y = j
    symm := ⟨by
      rintro i j ⟨hne, x, y, hadj, hx, hy⟩
      exact ⟨hne.symm, y, x, hadj.symm, hy, hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have : Nonempty W := tree.connected.nonempty.map r
  have conn : Q.Connected := by
    constructor
    intro i j
    obtain ⟨a, rfl⟩ := onto i
    obtain ⟨b, rfl⟩ := onto j
    have walk : Relation.ReflTransGen T.Adj a b :=
      (reachable_iff_reflTransGen a b).mp (tree.connected.preconnected a b)
    induction walk with
    | refl => exact .rfl
    | @tail x y _ e ih =>
      by_cases he : r x = r y
      · rwa [← he]
      · exact ih.trans (SimpleGraph.Adj.reachable (show Q.Adj (r x) (r y) from ⟨he, x, y, e, rfl, rfl⟩))
  obtain ⟨S, hle, hst⟩ := conn.exists_isTree_le
  exact ⟨S, hst, fun i j e => (show Q.Adj i j from hle e).2⟩

lemma odd_diff_hit (n d : ℕ) (hd : 1 ≤ d) (hbd : d ≤ 2 * n - 1) (hodd : d % 2 = 1) :
    ∃ k : ℕ, k < n ∧ Nat.dist (2 * k) (2 * n - 1 - 2 * k) = d := by
  unfold Nat.dist
  by_cases h : (2 * n - 1 - d) % 4 = 0
  · exact ⟨(2 * n - 1 - d) / 4, by omega, by omega⟩
  · exact ⟨(2 * n - 1 + d) / 4, by omega, by omega⟩

end OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H3

theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1.H3 := by
  classical
  intro V _ _ T _ hT hmatch ih m
  rcases hmatch with ⟨P, hinv, hadj⟩
  obtain ⟨o⟩ := hT.connected.nonempty
  let W := {x : V // T.dist o x % 2 = 0}
  have hflip (x : V) : T.dist o x % 2 ≠ T.dist o (P x) % 2 := by
    have := hT.dist_eq_dist_add_one_of_adj o (hadj x)
    omega
  let r : V → W := fun x =>
    if h : T.dist o x % 2 = 0 then ⟨x, h⟩ else ⟨P x, by have := hflip x; omega⟩
  have hrep (w : W) : r w.val = w := by simp [r, w.property]
  have hsame (x : V) : r (P x) = r x := by
    have := hflip x
    apply Subtype.ext
    dsimp [r]
    split_ifs <;> simp only [hinv x] <;> omega
  let back : W × Bool → V := fun wb => if wb.2 then P wb.1.val else wb.1.val
  have hproj (w : W) (b : Bool) : r (back (w, b)) = w := by
    cases b <;> simp [back, hsame, hrep]
  have htwo (x : V) : x = (r x).val ∨ x = P (r x).val := by
    dsimp [r]
    split_ifs <;> simp [hinv x]
  have hbij : Function.Bijective back := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ he
      have hre := congrArg r he
      rw [hproj, hproj] at hre
      subst j
      have hne := (hadj i.val).ne
      cases b <;> cases c
      · rfl
      · exact False.elim (hne he)
      · exact False.elim (hne he.symm)
      · rfl
    · intro x
      rcases htwo x with h1 | h1
      · exact ⟨(r x, false), h1.symm⟩
      · exact ⟨(r x, true), h1.symm⟩
  have hcard : Fintype.card W * 2 = Fintype.card V := by
    have := Fintype.card_congr (Equiv.ofBijective back hbij)
    rw [Fintype.card_prod, Fintype.card_bool] at this
    exact this
  have hTm : m + 1 = Fintype.card V := hT.card_edgeFinset
  have hneW : Nonempty W := ⟨⟨o, by simp⟩⟩
  have hWpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hneW
  obtain ⟨S, hS, hlift⟩ :=
    OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H3.span_quotient T hT r (fun w => ⟨w.val, hrep w⟩)
  obtain ⟨g, hgi, hgb, hgc⟩ := ih S hS (by omega)
  let n := Fintype.card W
  have hSm : S.edgeFinset.card + 1 = n := hS.card_edgeFinset
  have hm_eq : m = 2 * n - 1 := by dsimp [n]; omega
  have hg_lt (w : W) : g w < n := by have := hgb w; omega
  have hg_surj : ∀ k < n, ∃ w : W, g w = k := by
    let b : W → Fin n := fun w => ⟨g w, hg_lt w⟩
    have hb : Function.Bijective b := (Fintype.bijective_iff_injective_and_card b).mpr
      ⟨fun _ _ hxy => hgi (congrArg Fin.val hxy), by rw [Fintype.card_fin]⟩
    intro k hk
    obtain ⟨w, hw⟩ := hb.2 ⟨k, hk⟩
    exact ⟨w, congrArg Fin.val hw⟩
  let side : V → Prop := fun x => T.dist o x % 2 = S.dist (r o) (r x) % 2
  have hopp (x : V) : side (P x) ↔ ¬ side x := by
    dsimp [side]
    rw [hsame]
    have := hflip x
    omega
  let f : V → ℕ := fun x => if side x then 2 * g (r x) else m - 2 * g (r x)
  have hlim (x : V) : 2 * g (r x) ≤ m := by have := hg_lt (r x); omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y hxy
    have hmod : f x % 2 = f y % 2 := congrArg (· % 2) hxy
    have hside : side x ↔ side y := by
      dsimp [f] at hmod
      have hx := hlim x; have hy := hlim y
      split_ifs at hmod with h1 h2 h2 <;> first | tauto | omega
    have hrx : r x = r y := by
      apply hgi
      dsimp [f] at hxy
      have hx := hlim x; have hy := hlim y
      split_ifs at hxy with h1 h2 h2 <;> omega
    rcases htwo x with hx1 | hx1 <;> rcases htwo y with hy1 | hy1
    · rw [hx1, hy1, hrx]
    · exfalso
      rw [← hrx] at hy1
      have h1 : side (P (r x).val) ↔ ¬ side (r x).val := hopp (r x).val
      rw [← hy1, ← hx1] at h1
      tauto
    · exfalso
      rw [← hrx] at hy1
      have h1 : side (P (r x).val) ↔ ¬ side (r x).val := hopp (r x).val
      rw [← hx1, ← hy1] at h1
      tauto
    · rw [hx1, hy1, hrx]
  · intro x
    dsimp [f]
    have := hlim x
    split_ifs <;> omega
  · intro d hd
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
    by_cases hodd : d % 2 = 1
    · obtain ⟨k, hk, hdist⟩ :=
        OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H3.odd_diff_hit n d hd1 (by omega) hodd
      obtain ⟨w, hw⟩ := hg_surj k hk
      refine ⟨w.val, P w.val, hadj w.val, ?_⟩
      have ho := hopp w.val
      dsimp [f]
      split_ifs with h1 h2 h2
      · exact absurd h1 (ho.mp h2)
      · rw [hsame, hrep, hw, hm_eq]; exact hdist
      · rw [hsame, hrep, hw, hm_eq, Nat.dist_comm]; exact hdist
      · exact absurd (ho.mpr h1) h2
    · have hev : d % 2 = 0 := by omega
      have hqmem : d / 2 ∈ Finset.Icc 1 S.edgeFinset.card := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨i, j, hij, hdist⟩ := hgc (d / 2) hqmem
      obtain ⟨x, y, hxy, hrx, hry⟩ := hlift i j hij
      have hsx : side x ↔ side y := by
        dsimp [side]
        rw [hrx, hry]
        have ht := hT.dist_eq_dist_add_one_of_adj o hxy
        have hs := hS.dist_eq_dist_add_one_of_adj (r o) hij
        omega
      refine ⟨x, y, hxy, ?_⟩
      have hi := hg_lt i; have hj := hg_lt j
      dsimp [f]
      split_ifs with h1 h2 h2
      · rw [hrx, hry]; unfold Nat.dist at hdist ⊢; omega
      · exact absurd (hsx.mp h1) h2
      · exact absurd (hsx.mpr h2) h1
      · rw [hrx, hry]; unfold Nat.dist at hdist ⊢; omega
