import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy and contributors, H3 graph checker and soundness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/35a2b9cb62597dc85b7c29e289cff78d3b115ee3/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e9d1f0c6f99790afbfc6ab9d94d7b253d721b44/proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.lean
-- 24頂点のグラフに対する既存の検証器を使用し、下記の分割の辺順と判定条件に合わせた。
-- https://github.com/lefttosolve2/open-math-agents/blob/5b0415993c786ffafd0497a1729ebb4d1a6c2ff1/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.R1.lean
-- 条件を固定したグラフごとに導出を生成し、Leanカーネルで各節を確認する。

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1
open Finset SimpleGraph

private def mWord : Nat := 15062688

private def column (j : Nat) : Nat := j * (j - 1) / 2

private def mVertex (i : Fin 8) : Fin 24 := ⟨2 + i.val, by omega⟩

private def bVertex (i : Fin 7) : Fin 24 := ⟨17 + i.val, by omega⟩

private def Case (a b : Nat) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let M8 := univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
  (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
  (R.filter (G.Adj 0)).card = 7 →
  (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
  (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 24 →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
  (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 7 ≤ G.degree u ∧ G.degree u ≤ 13) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∃ x ∈ M8, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ a.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 8, i < j → (G.Adj (mVertex i) (mVertex j) ↔
    mWord.testBit (column j.val + i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj (bVertex i) (bVertex j) ↔
    b.testBit (column j.val + i.val) = true)) →
  False

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv


private def vertex (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private theorem vertex_val (i : Fin 24) : vertex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private def edgeBit (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def m8Word : Nat := 15062688

private def ev (u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  if a == 1 && 2 ≤ b && b < 10 then b - 2
  else if 1 ≤ a && a < 10 && 10 ≤ b && b < 24 then 8 + (a - 1) * 14 + (b - 10)
  else 134 + (a - 10) * 7 + (b - 17)

private def isFreePair (u v : Nat) : Bool :=
  let a := min u v
  let b := max u v
  (a == 1 && 2 ≤ b && b < 10) ||
  (1 ≤ a && a < 10 && 10 ≤ b && b < 24) ||
  (10 ≤ a && a < 17 && 17 ≤ b && b < 24)

private def freeEdgeList : List (Nat × Nat) := [(1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (1,20), (1,21), (1,22), (1,23), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (3,10), (3,11), (3,12), (3,13), (3,14), (3,15), (3,16), (3,17), (3,18), (3,19), (3,20), (3,21), (3,22), (3,23), (4,10), (4,11), (4,12), (4,13), (4,14), (4,15), (4,16), (4,17), (4,18), (4,19), (4,20), (4,21), (4,22), (4,23), (5,10), (5,11), (5,12), (5,13), (5,14), (5,15), (5,16), (5,17), (5,18), (5,19), (5,20), (5,21), (5,22), (5,23), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (6,16), (6,17), (6,18), (6,19), (6,20), (6,21), (6,22), (6,23), (7,10), (7,11), (7,12), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (7,19), (7,20), (7,21), (7,22), (7,23), (8,10), (8,11), (8,12), (8,13), (8,14), (8,15), (8,16), (8,17), (8,18), (8,19), (8,20), (8,21), (8,22), (8,23), (9,10), (9,11), (9,12), (9,13), (9,14), (9,15), (9,16), (9,17), (9,18), (9,19), (9,20), (9,21), (9,22), (9,23), (10,17), (10,18), (10,19), (10,20), (10,21), (10,22), (10,23), (11,17), (11,18), (11,19), (11,20), (11,21), (11,22), (11,23), (12,17), (12,18), (12,19), (12,20), (12,21), (12,22), (12,23), (13,17), (13,18), (13,19), (13,20), (13,21), (13,22), (13,23), (14,17), (14,18), (14,19), (14,20), (14,21), (14,22), (14,23), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22), (15,23), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23)]

private theorem ev_lt (u v : Fin 24) (h : isFreePair u.val v.val = true) : ev u.val v.val < 183 := by
  have chk : ∀ u v : Fin 24, isFreePair u.val v.val = true → ev u.val v.val < 183 := by decide
  exact chk u v h

private theorem ev_spec (u v : Fin 24) (h : isFreePair u.val v.val = true) :
    freeEdgeList[ev u.val v.val]? = some (min u.val v.val, max u.val v.val) := by
  have chk : ∀ u v : Fin 24, isFreePair u.val v.val = true →
      freeEdgeList[ev u.val v.val]? = some (min u.val v.val, max u.val v.val) := by decide
  exact chk u v h

private def assignment0 (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (k : Nat) : Bool :=
  match freeEdgeList[k]? with
  | none => false
  | some (i, j) => decide (G.Adj (vertex i) (vertex j))

private theorem assignment0_ev (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    {u v : Nat} (hu : u < 24) (hv : v < 24) (hf : isFreePair u v = true) :
    assignment0 G (ev u v) = decide (G.Adj (vertex u) (vertex v)) := by
  have hsp := ev_spec ⟨u, hu⟩ ⟨v, hv⟩ hf
  simp only [assignment0, hsp]
  by_cases hle : u ≤ v
  · simp [min_eq_left hle, max_eq_right hle]
  · have hle' : v ≤ u := by omega
    simp only [min_eq_right hle', max_eq_left hle']
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using G.adj_comm (vertex v) (vertex u))

private def isFixed (aw bw u v : Nat) : Option Bool :=
  let a := min u v
  let b := max u v
  if a == 0 then
    if b == 1 then some true
    else if b < 10 then some false
    else if b < 17 then some true
    else some false
  else if 2 ≤ a && a < 10 && b < 10 then some (edgeBit m8Word (a - 2) (b - 2))
  else if 10 ≤ a && a < 17 && b < 17 then some (edgeBit aw (a - 10) (b - 10))
  else if 17 ≤ a && a < 24 && b < 24 then some (edgeBit bw (a - 17) (b - 17))
  else none

private def degWord (n w x : Nat) : Nat :=
  (List.range n).foldl (fun acc y => if edgeBit w x y then acc + 1 else acc) 0

private def popCount (n m : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0

private def orMask (n m : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => if m.testBit i then acc ||| f i else acc) 0

private def h3ClausePos : Nat := 0x3f80fe03f80fe03f80fe03f80fe0000000

private lemma h3ClausePos_testBit (x : Fin 8) (k : Fin 7) :
    h3ClausePos.testBit (ev (2 + x.val) (17 + k.val)) = true := by
  have chk : ∀ x : Fin 8, ∀ k : Fin 7, h3ClausePos.testBit (ev (2 + x.val) (17 + k.val)) = true := by
    decide
  exact chk x k

private def addPair (aw bw u v : Nat) (want : Bool) (acc : Nat) : Option Nat :=
  match isFixed aw bw u v with
  | some b => if b == want then none else some acc
  | none => some (acc ||| (1 <<< ev u v))

private def addPairs (aw bw : Nat) (ps : List (Nat × Nat)) (want : Bool) : Option Nat :=
  ps.foldlM (fun acc p => addPair aw bw p.1 p.2 want acc) 0

private def decodeK4 (aw bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := (tag >>> 3) % 32
  let v1 := (tag >>> 8) % 32
  let v2 := (tag >>> 13) % 32
  let v3 := (tag >>> 18) % 32
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < 24 then
    (addPairs aw bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] false).map (fun neg => (0, neg))
  else none

private def decodeI5 (aw bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := (tag >>> 3) % 32
  let v1 := (tag >>> 8) % 32
  let v2 := (tag >>> 13) % 32
  let v3 := (tag >>> 18) % 32
  let v4 := (tag >>> 23) % 32
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < v4 && v4 < 24 then
    (addPairs aw bw [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)] true).map (fun pos => (pos, 0))
  else none

private def decodeI4R (aw bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := 10 + (tag >>> 3) % 16
  let v1 := 10 + (tag >>> 7) % 16
  let v2 := 10 + (tag >>> 11) % 16
  let v3 := 10 + (tag >>> 15) % 16
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < 24 then
    (addPairs aw bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] true).map (fun pos => (pos, 0))
  else none

private def decodeComb (aw bw tag : Nat) : Option (Nat × Nat) :=
  let sub := (tag >>> 3) % 32
  let a := (tag >>> 8) % 16
  let mask := (tag >>> 12) % 16384
  let b := (tag >>> 26) % 8
  if sub == 0 then
    if a < b && b < 8 && edgeBit m8Word a b then some (0, (1 <<< ev 1 (2 + a)) ||| (1 <<< ev 1 (2 + b))) else none
  else if sub == 1 then
    if popCount 8 mask == 4 then some (0, orMask 8 mask (fun i => 1 <<< ev 1 (2 + i))) else none
  else if sub == 2 then
    if popCount 7 mask == 4 then some (0, orMask 7 mask (fun i => 1 <<< ev 1 (10 + i))) else none
  else if sub == 3 then
    if a < 7 && popCount 9 mask == 8 then some (0, orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a))) else none
  else if sub == 4 then
    if 1 ≤ a && a < 10 && popCount 14 mask == 9 then some (0, orMask 14 mask (fun k => 1 <<< ev a (10 + k))) else none
  else if sub == 5 then
    if a < 7 && popCount 9 mask == 8 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (17 + a)), 0) else none
  else if sub == 6 then
    if a < 7 && popCount 9 mask == 9 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a)), 0) else none
  else if sub == 7 then
    if a < 8 then
      let dm := degWord 8 m8Word a
      let need := if 7 > dm + 1 then 7 - dm - 1 else 0
      if need > 0 && popCount 14 mask == 14 - need + 1 then some (orMask 14 mask (fun k => 1 <<< ev (2 + a) (10 + k)), 0) else none
    else none
  else if sub == 8 then
    if a < 8 then
      let dm := degWord 8 m8Word a
      let need := if 7 > dm then 7 - dm else 0
      if need > 0 && popCount 14 mask == 14 - need + 1 then some ((1 <<< ev 1 (2 + a)) ||| orMask 14 mask (fun k => 1 <<< ev (2 + a) (10 + k)), 0) else none
    else none
  else if sub == 9 then
    if a < 7 then
      let da := degWord 7 aw a
      let need := if 5 > da then 5 - da else 0
      if need > 0 && popCount 7 mask == 7 - need + 1 then some (orMask 7 mask (fun k => 1 <<< ev (10 + a) (17 + k)), 0) else none
    else none
  else if sub == 12 then
    if a < 7 then
      let db := degWord 7 bw a
      let need := if 5 > db then 5 - db else 0
      if need > 0 && popCount 7 mask == 7 - need + 1 then some (orMask 7 mask (fun k => 1 <<< ev (17 + a) (10 + k)), 0) else none
    else none
  else if sub == 15 then
    if a == 0 && mask == 0 && b == 0 then some (h3ClausePos, 0) else none
  else if sub == 16 then
    if a < b && b < 8 && edgeBit m8Word a b && popCount 7 mask == 4 then
      some (0, orMask 7 mask (fun k => (1 <<< ev (2 + a) (10 + k)) ||| (1 <<< ev (2 + b) (10 + k)))) else none
  else if sub == 17 then
    if a < b && b < 8 && edgeBit m8Word a b && popCount 7 mask == 4 then
      some (0, orMask 7 mask (fun k => (1 <<< ev (2 + a) (17 + k)) ||| (1 <<< ev (2 + b) (17 + k)))) else none
  else none

private def freeEdgesSym : List (Nat × Nat) := [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (2,17), (3,17), (4,17), (5,17), (6,17), (7,17), (8,17), (9,17), (1,17), (10,18), (11,18), (12,18), (13,18), (14,18), (15,18), (16,18), (2,18), (3,18), (4,18), (5,18), (6,18), (7,18), (8,18), (9,18), (1,18), (10,19), (11,19), (12,19), (13,19), (14,19), (15,19), (16,19), (2,19), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (1,19), (10,20), (11,20), (12,20), (13,20), (14,20), (15,20), (16,20), (2,20), (3,20), (4,20), (5,20), (6,20), (7,20), (8,20), (9,20), (1,20), (10,21), (11,21), (12,21), (13,21), (14,21), (15,21), (16,21), (2,21), (3,21), (4,21), (5,21), (6,21), (7,21), (8,21), (9,21), (1,21), (10,22), (11,22), (12,22), (13,22), (14,22), (15,22), (16,22), (2,22), (3,22), (4,22), (5,22), (6,22), (7,22), (8,22), (9,22), (1,22), (10,23), (11,23), (12,23), (13,23), (14,23), (15,23), (16,23), (2,23), (3,23), (4,23), (5,23), (6,23), (7,23), (8,23), (9,23), (1,23), (2,10), (3,10), (4,10), (5,10), (6,10), (7,10), (8,10), (9,10), (1,10), (2,11), (3,11), (4,11), (5,11), (6,11), (7,11), (8,11), (9,11), (1,11), (2,12), (3,12), (4,12), (5,12), (6,12), (7,12), (8,12), (9,12), (1,12), (2,13), (3,13), (4,13), (5,13), (6,13), (7,13), (8,13), (9,13), (1,13), (2,14), (3,14), (4,14), (5,14), (6,14), (7,14), (8,14), (9,14), (1,14), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (9,15), (1,15), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (1,16), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9)]

private def applyPermV (kind : Nat) (perm : List Nat) (x : Nat) : Nat :=
  if kind == 0 && 2 ≤ x && x < 10 then 2 + perm.getD (x - 2) (x - 2)
  else if kind == 1 && 10 ≤ x && x < 17 then 10 + perm.getD (x - 10) (x - 10)
  else if kind == 2 && 17 ≤ x && x < 24 then 17 + perm.getD (x - 17) (x - 17)
  else x

private def takePairs (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) : List (Nat × Nat) :=
  freeEdges.foldl (fun acc pr =>
    if acc.length ≥ dLim then acc
    else
      let u := ev pr.1 pr.2
      let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
      if u != v then acc ++ [(u, v)] else acc) []

private def symSpecGo : List (Nat × Nat) → Option Nat → Nat → List (Nat × Nat) → List (Nat × Nat) × Nat
  | [], _, nv, acc => (acc.reverse, nv)
  | (u, v) :: [], prev, nv, acc =>
    let pneg := match prev with | none => 0 | some p => 1 <<< p
    let c0 := (1 <<< v, pneg ||| (1 <<< u))
    ((c0 :: acc).reverse, nv)
  | (u, v) :: r :: rs, prev, nv, acc =>
    let pneg := match prev with | none => 0 | some p => 1 <<< p
    let c0 := (1 <<< v, pneg ||| (1 <<< u))
    let e := nv
    let c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
    let c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
    symSpecGo (r :: rs) (some e) (nv + 1) (c2 :: c1 :: c0 :: acc)

private def symSpecClauses (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) (nv : Nat) : List (Nat × Nat) × Nat :=
  symSpecGo (takePairs kind perm freeEdges dLim) none nv []

private def symClauses (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) (freeEdges : List (Nat × Nat)) (dLim : Nat) (nv0 : Nat) : List (Nat × Nat) :=
  (specs.foldl (fun (acc, nv) (kind, idx) =>
    let auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    let perm := auts.getD idx []
    let (cls, nv') := symSpecClauses kind perm freeEdges dLim nv
    (acc ++ cls, nv')) ([], nv0)).1

private def isAutWord (n w : Nat) (p : List Nat) : Bool :=
  p.length == n &&
  (List.range n).all (fun i => p.getD i n < n) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    (i == j || p.getD i n != p.getD j n) &&
    (edgeBit w i j == edgeBit w (p.getD i n) (p.getD j n)))

private def decodeOne (aw bw : Nat) (symArr : Array (Nat × Nat)) (cubeCls : List (Nat × Nat)) (tag : Nat) : Option (Nat × Nat) :=
  match tag % 8 with
  | 0 => decodeK4 aw bw tag
  | 1 => decodeI5 aw bw tag
  | 2 => decodeI4R aw bw tag
  | 3 => decodeComb aw bw tag
  | 4 => symArr[tag >>> 3]?
  | 5 => let cl := (1 <<< (tag >>> 3), 0); if cl ∈ cubeCls then some cl else none
  | 6 => let cl := (0, 1 <<< (tag >>> 3)); if cl ∈ cubeCls then some cl else none
  | _ => none

private def unpackTagsAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc =>
    let t := w % 4294967296
    if t == 0 then acc
    else unpackTagsAux k (w >>> 32) (t :: acc)

private def decodeTags (aw bw : Nat) (symCls cubeCls : List (Nat × Nat)) (packed : List Nat) : Option (List (Nat × Nat)) :=
  let symArr := symCls.toArray
  let tags := (packed.foldl (fun acc w => unpackTagsAux 4 w acc) []).reverse
  tags.mapM (decodeOne aw bw symArr cubeCls)

private def checkLeaf (aw bw : Nat) (symCls cubeCls : List (Nat × Nat))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  match decodeTags aw bw symCls cubeCls packedTags with
  | none => false
  | some cs =>
    match loadTree depth cs with
    | none => false
    | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

private inductive CTree where
  | leaf (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat)
  | node (v : Nat) (pos neg : CTree)

private def checkTreeAux (aw bw : Nat) (symCls : List (Nat × Nat)) (cube : List (Nat × Nat)) : CTree → Bool
  | .leaf d b m pc st fl pt ch => checkLeaf aw bw symCls cube d b m pc st fl pt ch
  | .node v pos neg =>
    checkTreeAux aw bw symCls ((1 <<< v, 0) :: cube) pos &&
    checkTreeAux aw bw symCls ((0, 1 <<< v) :: cube) neg

private def checkSymLeaf (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  let symCls := symClauses autsM autsA autsB specs freeEdgesSym 12 183
  checkLeaf aw bw symCls cube depth bits mask perChunkM1 steps fuel packedTags chunks

private def checkSymTree (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (tr : CTree) : Bool :=
  let symCls := symClauses autsM autsA autsB specs freeEdgesSym 12 183
  checkTreeAux aw bw symCls cube tr

private def checkCore (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  autsM.all (isAutWord 8 m8Word) &&
  autsA.all (isAutWord 7 aw) &&
  autsB.all (isAutWord 7 bw) &&
  checkSymLeaf aw bw autsM autsA autsB specs cube depth bits mask perChunkM1 steps fuel packedTags chunks

private def checkTree (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (tr : CTree) : Bool :=
  autsM.all (isAutWord 8 m8Word) &&
  autsA.all (isAutWord 7 aw) &&
  autsB.all (isAutWord 7 bw) &&
  checkSymTree aw bw autsM autsA autsB specs cube tr

private lemma testBit_one_shiftLeft (v w : Nat) : (1 <<< v).testBit w = decide (v = w) :=
  testBit_bit v w

private lemma land_shift_zero_of_ne {u v : Nat} (hne : u ≠ v) : (1 <<< u) &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_one_shiftLeft, testBit_one_shiftLeft, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]

private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp

private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)

private lemma orMask_foldl_testBit {f : Nat → Nat} {v : Nat} :
    ∀ (xs : List Nat) (acc : Nat) (m : Nat),
      ((xs.foldl (fun a i => if m.testBit i then a ||| f i else a) acc).testBit v = true ↔
        acc.testBit v = true ∨ ∃ i ∈ xs, m.testBit i = true ∧ (f i).testBit v = true)
  | [], acc, m => by simp
  | x :: xs, acc, m => by
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hx
    · rw [orMask_foldl_testBit xs (acc ||| f x) m, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((ha | hfx) | ⟨i, hi, hm, hfi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, Or.inl rfl, hx, hfx⟩
        · exact Or.inr ⟨i, Or.inr hi, hm, hfi⟩
      · rintro (ha | ⟨i, rfl | hi, hm, hfi⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hfi)
        · exact Or.inr ⟨i, hi, hm, hfi⟩
    · rw [orMask_foldl_testBit xs acc m]
      constructor
      · rintro (ha | ⟨i, hi, hm, hfi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i, Or.inr hi, hm, hfi⟩
      · rintro (ha | ⟨i, rfl | hi, hm, hfi⟩)
        · exact Or.inl ha
        · exact absurd hm (by simp [hx])
        · exact Or.inr ⟨i, hi, hm, hfi⟩

private lemma orMask_testBit {n m : Nat} {f : Nat → Nat} {v : Nat} :
    (orMask n m f).testBit v = true ↔ ∃ i < n, m.testBit i = true ∧ (f i).testBit v = true := by
  unfold orMask
  rw [orMask_foldl_testBit]
  simp [List.mem_range]

private lemma popCount_foldl_eq (m : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun a i => if m.testBit i then a + 1 else a) acc =
        acc + (xs.filter (fun i => m.testBit i)).length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    split_ifs with hx
    · rw [popCount_foldl_eq m xs (acc + 1), List.length_cons]; omega
    · rw [popCount_foldl_eq m xs acc]

private lemma popCount_eq (n m : Nat) :
    popCount n m = ((List.range n).filter (fun i => m.testBit i)).length := by
  unfold popCount
  rw [popCount_foldl_eq m (List.range n) 0, Nat.zero_add]

-- Model & Graph soundness for H3
private structure Model (aw bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] : Prop where
  noK4 : G.CliqueFree 4
  noI5 : Gᶜ.CliqueFree 5
  noTri : ∀ S ⊆ univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S
  outR : ∀ S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S
  adj01 : G.Adj 0 1
  not0M : ∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x
  degL : ∀ v : Fin 24, v.val < 10 →
    1 ≤ ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ∧
    ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ≤ 4 ∧
    ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj v)).card ≤ 8 ∧
    7 ≤ G.degree v
  degR : ∀ u : Fin 24, 10 ≤ u.val →
    5 ≤ ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ≤ 8 ∧
    2 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ≤ 8 ∧
    7 ≤ G.degree u ∧ G.degree u ≤ 13
  common01 : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3
  hex_x : ∃ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 ∧
    8 ≤ ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card
  yes0A : ∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩
  not0B : ∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩
  pinM : ∀ i j : Fin 8, i < j →
    (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ m8Word.testBit (j.val*(j.val-1)/2+i.val) = true)
  pinA : ∀ i j : Fin 7, i < j →
    (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ aw.testBit (j.val*(j.val-1)/2+i.val) = true)
  pinB : ∀ i j : Fin 7, i < j →
    (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ bw.testBit (j.val*(j.val-1)/2+i.val) = true)

private theorem isFixed_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {u v : Nat} (hu : u < 24) (hv : v < 24) (huv : u ≠ v)
    {b : Bool} (hf : isFixed aw bw u v = some b) :
    G.Adj (vertex u) (vertex v) ↔ b = true := by
  wlog hle : u ≤ v generalizing u v with H
  · rw [G.adj_comm]
    have hf' : isFixed aw bw v u = some b := by simpa only [isFixed, min_comm, max_comm] using hf
    exact H hv hu huv.symm hf' (by omega)
  have adj_block : ∀ (start size w : Nat) (hsz : start + size ≤ 24)
      (hpin : ∀ i j : Fin size, i < j →
        (G.Adj ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true))
      {x y : Nat} (hx1 : start ≤ x) (hx2 : x < start + size) (hy1 : start ≤ y) (hy2 : y < start + size) (hxy : x ≠ y),
      G.Adj (vertex x) (vertex y) ↔ edgeBit w (x - start) (y - start) = true := by
    intro start size w hsz hpin x y hx1 hx2 hy1 hy2 hxy
    have e1 : vertex x = ⟨start + (x - start), by omega⟩ := by ext; simp [vertex]; omega
    have e2 : vertex y = ⟨start + (y - start), by omega⟩ := by ext; simp [vertex]; omega
    rw [e1, e2]
    rcases lt_trichotomy (x - start) (y - start) with hlt | heq | hgt
    · have h1 := hpin ⟨x - start, by omega⟩ ⟨y - start, by omega⟩ hlt
      unfold edgeBit
      have hne : (x - start != y - start) = true := bne_iff_ne.mpr (by omega)
      rw [hne, Bool.true_and, max_eq_right hlt.le, min_eq_left hlt.le]
      exact h1
    · omega
    · rw [G.adj_comm]
      have h1 := hpin ⟨y - start, by omega⟩ ⟨x - start, by omega⟩ hgt
      unfold edgeBit
      have hne : (x - start != y - start) = true := bne_iff_ne.mpr (by omega)
      rw [hne, Bool.true_and, max_eq_left hgt.le, min_eq_right hgt.le]
      exact h1
  have hlt : u < v := Nat.lt_of_le_of_ne hle huv
  have hmin : min u v = u := min_eq_left hle
  have hmax : max u v = v := max_eq_right hle
  unfold isFixed at hf
  rw [hmin, hmax] at hf
  dsimp only at hf
  split_ifs at hf with h0 hv1 hv10 hv17 hM8 hA hB
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    have hv1' : v = 1 := beq_iff_eq.mp hv1
    subst hv1'
    injection hf with hb; subst hb
    simpa [vertex] using hM.adj01
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
    have hv1' : v ≠ 1 := fun h => by simp [h] at hv1
    have h1 : 2 ≤ v := by omega
    have e0 : vertex 0 = 0 := rfl
    have ev' : vertex v = ⟨v, hv⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    have := hM.not0M ⟨v, hv⟩ h1 hv10
    simp [this]
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
    have e0 : vertex 0 = 0 := rfl
    have hv10' : 10 ≤ v := Nat.le_of_not_lt hv10
    have ev' : vertex v = ⟨10 + (v - 10), by omega⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    simpa using hM.yes0A ⟨v - 10, by omega⟩
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
    have hv17' : 17 ≤ v := Nat.le_of_not_lt hv17
    have e0 : vertex 0 = 0 := rfl
    have ev' : vertex v = ⟨17 + (v - 17), by omega⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    simpa using hM.not0B ⟨v - 17, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hM8
    injection hf with hb; subst hb
    exact adj_block 2 8 m8Word (by omega) hM.pinM hM8.1.1 hM8.1.2 (by omega) hM8.2 huv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    injection hf with hb; subst hb
    exact adj_block 10 7 aw (by omega) hM.pinA hA.1.1 hA.1.2 (by omega) hA.2 huv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
    injection hf with hb; subst hb
    exact adj_block 17 7 bw (by omega) hM.pinB hB.1.1 hB.1.2 (by omega) hB.2 huv

private lemma isFixed_none_isFree {aw bw u v : Nat} (hu : u < 24) (hv : v < 24) (huv : u ≠ v)
    (hf : isFixed aw bw u v = none) : isFreePair u v = true := by
  wlog hle : u ≤ v generalizing u v with H
  · rw [show isFreePair u v = isFreePair v u by simp [isFreePair, min_comm, max_comm]]
    exact H hv hu huv.symm (by simpa [isFixed, min_comm, max_comm] using hf) (by omega)
  have hlt : u < v := Nat.lt_of_le_of_ne hle huv
  have hmin : min u v = u := min_eq_left hle
  have hmax : max u v = v := max_eq_right hle
  unfold isFixed at hf
  rw [hmin, hmax] at hf
  dsimp only at hf
  unfold isFreePair
  rw [hmin, hmax]
  dsimp only
  by_cases h0 : u = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hf
    split_ifs at hf
  · have hne0 : (u == 0) = false := beq_false_of_ne h0
    rw [if_neg (by simp [hne0])] at hf
    by_cases hv10 : v < 10
    · by_cases hu1 : u = 1
      · subst hu1
        have hge2 : 2 ≤ v := by omega
        simp [hge2, hv10]
      · have hM' : (2 ≤ u && u < 10 && v < 10) = true := by simp; omega
        rw [if_pos hM'] at hf; cases hf
    · have hM' : (2 ≤ u && u < 10 && v < 10) = false := by simp; omega
      rw [if_neg (by simp [hM'])] at hf
      by_cases hu10 : u < 10
      · have hfree : (1 ≤ u && u < 10 && 10 ≤ v && v < 24) = true := by simp; omega
        simp [hfree]
      · by_cases hv17 : v < 17
        · have hA' : (10 ≤ u && u < 17 && v < 17) = true := by simp; omega
          rw [if_pos hA'] at hf; cases hf
        · by_cases hu17 : u < 17
          · have hfree : (10 ≤ u && u < 17 && 17 ≤ v && v < 24) = true := by simp; omega
            simp [hfree]
          · have hA' : (10 ≤ u && u < 17 && v < 17) = false := by simp; omega
            have hB' : (17 ≤ u && u < 24 && v < 24) = true := by simp; omega
            rw [if_neg (by simp [hA']), if_pos hB'] at hf; cases hf

private lemma addPair_mono {aw bw u v : Nat} {want : Bool} {acc acc' : Nat}
    (h : addPair aw bw u v want acc = some acc') :
    ∀ w, acc.testBit w = true → acc'.testBit w = true := by
  unfold addPair at h
  cases hfx : isFixed aw bw u v with
  | none =>
    rw [hfx] at h; injection h with heq; subst heq
    intro w hw; simp [Nat.testBit_or, hw]
  | some b =>
    rw [hfx] at h; dsimp only at h; split_ifs at h with hbw
    injection h with heq; subst heq
    intro w hw; exact hw

private lemma decide_eq_of_iff {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    decide P = b := by
  cases b <;> simp_all

private theorem addPair_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {u v : Nat} (hu : u < 24) (hv : v < 24) (huv : u ≠ v) (want : Bool)
    {acc acc' : Nat} (hadd : addPair aw bw u v want acc = some acc')
    (hG : G.Adj (vertex u) (vertex v) ↔ want = true) :
    ∃ w, acc'.testBit w = true ∧ a w = want := by
  unfold addPair at hadd
  cases hfx : isFixed aw bw u v with
  | some b =>
    rw [hfx] at hadd
    dsimp only at hadd
    split_ifs at hadd with hbw
    have h1 := isFixed_sound hM hu hv huv hfx
    have : b = want := by cases b <;> cases want <;> simp_all
    exact absurd this (by intro he; simp [he] at hbw)
  | none =>
    rw [hfx] at hadd
    injection hadd with heq; subst heq
    have hfree := isFixed_none_isFree hu hv huv hfx
    have hlt := ev_lt ⟨u, hu⟩ ⟨v, hv⟩ hfree
    have hval := (ha _ hlt).trans (assignment0_ev G hu hv hfree)
    refine ⟨ev u v, ?_, ?_⟩
    · simp [Nat.testBit_or]
    · rw [hval]; exact decide_eq_of_iff hG

private lemma addPairs_foldlM_mono {aw bw : Nat} {want : Bool} :
    ∀ (ps : List (Nat × Nat)) (acc res : Nat),
      ps.foldlM (fun acc p => addPair aw bw p.1 p.2 want acc) acc = some res →
      ∀ w, acc.testBit w = true → res.testBit w = true
  | [], acc, res, h, w, hw => by simp at h; subst h; exact hw
  | p :: ps, acc, res, h, w, hw => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hp : addPair aw bw p.1 p.2 want acc with
    | none => rw [hp] at h; cases h
    | some acc1 =>
      rw [hp] at h
      exact addPairs_foldlM_mono ps acc1 res h w (addPair_mono hp w hw)

private lemma addPairs_foldlM_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {want : Bool} :
    ∀ (ps : List (Nat × Nat)) (acc res : Nat),
      ps.foldlM (fun acc p => addPair aw bw p.1 p.2 want acc) acc = some res →
      (∃ p ∈ ps, p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ want = true)) →
      ∃ w, res.testBit w = true ∧ a w = want
  | [], _, _, _, ⟨_, hmem, _⟩ => by cases hmem
  | p :: ps, acc, res, h, ⟨q, hq, hq1, hq2, hqne, hqG⟩ => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases hp : addPair aw bw p.1 p.2 want acc with
    | none => rw [hp] at h; cases h
    | some acc1 =>
      rw [hp] at h
      rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨w, hw1, hw2⟩ := addPair_sound hM ha hq1 hq2 hqne want hp hqG
        exact ⟨w, addPairs_foldlM_mono ps acc1 res h w hw1, hw2⟩
      · exact addPairs_foldlM_sound hM ha ps acc1 res h ⟨q, hq', hq1, hq2, hqne, hqG⟩

private lemma vertex_ne_of_lt {u v : Nat} (hu : u < 24) (hv : v < 24) (h : u < v) :
    vertex u ≠ vertex v := by
  intro he
  have h1 := congrArg Fin.val he
  simp only [vertex, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
  omega

private theorem decodeK4_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeK4 aw bw tag = some cl) : validCl a cl := by
  unfold decodeK4 at hd
  dsimp only at hd
  split_ifs at hd with hlt
  simp only [Option.map_eq_some_iff] at hd
  rcases hd with ⟨neg, hadd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  rcases hlt with ⟨⟨⟨hv01, hv12⟩, hv23⟩, hv3⟩
  set v0 := (tag >>> 3) % 32
  set v1 := (tag >>> 8) % 32
  set v2 := (tag >>> 13) % 32
  set v3 := (tag >>> 18) % 32
  have hps : ∃ p ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)],
      p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ false = true) := by
    by_contra hno
    have hget : ∀ x y : Nat, (x, y) ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] →
        x < 24 → y < 24 → x ≠ y → G.Adj (vertex x) (vertex y) := by
      intro x y hm hx hy hne
      by_contra hf
      exact hno ⟨(x, y), hm, hx, hy, hne, by simp [hf]⟩
    have h01 := hget v0 v1 (by simp) (by omega) (by omega) (by omega)
    have h02 := hget v0 v2 (by simp) (by omega) (by omega) (by omega)
    have h03 := hget v0 v3 (by simp) (by omega) (by omega) (by omega)
    have h12 := hget v1 v2 (by simp) (by omega) (by omega) (by omega)
    have h13 := hget v1 v3 (by simp) (by omega) (by omega) (by omega)
    have h23 := hget v2 v3 (by simp) (by omega) (by omega) (by omega)
    let S : Finset (Fin 24) := {vertex v0, vertex v1, vertex v2, vertex v3}
    have hn0 : vertex v0 ∉ ({vertex v1, vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv01,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v2),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v3)]
    have hn1 : vertex v1 ∉ ({vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv12,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v3)]
    have hn2 : vertex v2 ∉ ({vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv23]
    have hcard : S.card = 4 := by
      simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_singleton]
    have hp : (S : Set (Fin 24)).Pairwise G.Adj := by
      intro x hx y hy hxy
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
        exact h01.symm | exact h02.symm | exact h03.symm |
        exact h12.symm | exact h13.symm | exact h23.symm
    exact hM.noK4 S ⟨hp, hcard⟩
  obtain ⟨w, hw1, hw2⟩ := addPairs_foldlM_sound hM ha _ 0 neg hadd hps
  exact ⟨by simp, w, Or.inr ⟨hw1, hw2⟩⟩

private theorem decodeI5_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI5 aw bw tag = some cl) : validCl a cl := by
  unfold decodeI5 at hd
  dsimp only at hd
  split_ifs at hd with hlt
  simp only [Option.map_eq_some_iff] at hd
  rcases hd with ⟨pos, hadd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  rcases hlt with ⟨⟨⟨⟨hv01, hv12⟩, hv23⟩, hv34⟩, hv4⟩
  set v0 := (tag >>> 3) % 32
  set v1 := (tag >>> 8) % 32
  set v2 := (tag >>> 13) % 32
  set v3 := (tag >>> 18) % 32
  set v4 := (tag >>> 23) % 32
  have hps : ∃ p ∈ [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)],
      p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ true = true) := by
    by_contra hno
    have hget : ∀ x y : Nat, (x, y) ∈ [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)] →
        x < 24 → y < 24 → x ≠ y → ¬ G.Adj (vertex x) (vertex y) := by
      intro x y hm hx hy hne h
      exact hno ⟨(x, y), hm, hx, hy, hne, by simp [h]⟩
    have h01 := hget v0 v1 (by simp) (by omega) (by omega) (by omega)
    have h02 := hget v0 v2 (by simp) (by omega) (by omega) (by omega)
    have h03 := hget v0 v3 (by simp) (by omega) (by omega) (by omega)
    have h04 := hget v0 v4 (by simp) (by omega) (by omega) (by omega)
    have h12 := hget v1 v2 (by simp) (by omega) (by omega) (by omega)
    have h13 := hget v1 v3 (by simp) (by omega) (by omega) (by omega)
    have h14 := hget v1 v4 (by simp) (by omega) (by omega) (by omega)
    have h23 := hget v2 v3 (by simp) (by omega) (by omega) (by omega)
    have h24 := hget v2 v4 (by simp) (by omega) (by omega) (by omega)
    have h34 := hget v3 v4 (by simp) (by omega) (by omega) (by omega)
    let S : Finset (Fin 24) := {vertex v0, vertex v1, vertex v2, vertex v3, vertex v4}
    have hn0 : vertex v0 ∉ ({vertex v1, vertex v2, vertex v3, vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv01,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v2),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v3),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v4)]
    have hn1 : vertex v1 ∉ ({vertex v2, vertex v3, vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv12,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v3),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v4)]
    have hn2 : vertex v2 ∉ ({vertex v3, vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv23,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v2 < v4)]
    have hn3 : vertex v3 ∉ ({vertex v4} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv34]
    have hcard : S.card = 5 := by
      simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn3, Finset.card_singleton]
    have hp : (S : Set (Fin 24)).Pairwise Gᶜ.Adj := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hxy | exact h01 | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | exact fun h => h01 h.symm | exact fun h => h02 h.symm | exact fun h => h03 h.symm | exact fun h => h04 h.symm | exact fun h => h12 h.symm | exact fun h => h13 h.symm | exact fun h => h14 h.symm | exact fun h => h23 h.symm | exact fun h => h24 h.symm | exact fun h => h34 h.symm)
    exact hM.noI5 S ⟨hp, hcard⟩
  obtain ⟨w, hw1, hw2⟩ := addPairs_foldlM_sound hM ha _ 0 pos hadd hps
  exact ⟨by simp, w, Or.inl ⟨hw1, hw2⟩⟩

private theorem decodeI4R_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI4R aw bw tag = some cl) : validCl a cl := by
  unfold decodeI4R at hd
  dsimp only at hd
  split_ifs at hd with hlt
  simp only [Option.map_eq_some_iff] at hd
  rcases hd with ⟨pos, hadd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  rcases hlt with ⟨⟨⟨hv01, hv12⟩, hv23⟩, hv3⟩
  set v0 := 10 + (tag >>> 3) % 16
  set v1 := 10 + (tag >>> 7) % 16
  set v2 := 10 + (tag >>> 11) % 16
  set v3 := 10 + (tag >>> 15) % 16
  have hv0_ge : 10 ≤ v0 := Nat.le_add_right _ _
  have hps : ∃ p ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)],
      p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 ∧ (G.Adj (vertex p.1) (vertex p.2) ↔ true = true) := by
    by_contra hno
    have hget : ∀ x y : Nat, (x, y) ∈ [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] →
        x < 24 → y < 24 → x ≠ y → ¬ G.Adj (vertex x) (vertex y) := by
      intro x y hm hx hy hne h
      exact hno ⟨(x, y), hm, hx, hy, hne, by simp [h]⟩
    have h01 := hget v0 v1 (by simp) (by omega) (by omega) (by omega)
    have h02 := hget v0 v2 (by simp) (by omega) (by omega) (by omega)
    have h03 := hget v0 v3 (by simp) (by omega) (by omega) (by omega)
    have h12 := hget v1 v2 (by simp) (by omega) (by omega) (by omega)
    have h13 := hget v1 v3 (by simp) (by omega) (by omega) (by omega)
    have h23 := hget v2 v3 (by simp) (by omega) (by omega) (by omega)
    let S : Finset (Fin 24) := {vertex v0, vertex v1, vertex v2, vertex v3}
    have hsub : S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val) := by
      intro x hx
      simp only [S, mem_insert, mem_singleton] at hx
      simp only [mem_filter, mem_univ, true_and]
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [vertex, Nat.mod_eq_of_lt (by omega : _ < 24)] <;> omega
    have hn0 : vertex v0 ∉ ({vertex v1, vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv01,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v2),
            vertex_ne_of_lt (by omega) (by omega) (by omega : v0 < v3)]
    have hn1 : vertex v1 ∉ ({vertex v2, vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv12,
            vertex_ne_of_lt (by omega) (by omega) (by omega : v1 < v3)]
    have hn2 : vertex v2 ∉ ({vertex v3} : Finset (Fin 24)) := by
      simp [vertex_ne_of_lt (by omega) (by omega) hv23]
    have hcard : S.card = 4 := by
      simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_singleton]
    have hp : (S : Set (Fin 24)).Pairwise Gᶜ.Adj := by
      intro x hx y hy hxy
      refine ⟨hxy, ?_⟩
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
        exact fun h => h01 h.symm | exact fun h => h02 h.symm |
        exact fun h => h03 h.symm | exact fun h => h12 h.symm |
        exact fun h => h13 h.symm | exact fun h => h23 h.symm
    exact hM.outR S hsub ⟨hp, hcard⟩
  obtain ⟨w, hw1, hw2⟩ := addPairs_foldlM_sound hM ha _ 0 pos hadd hps
  exact ⟨by simp, w, Or.inl ⟨hw1, hw2⟩⟩

-- Cardinality & pigeonhole helpers for decodeComb_sound
private lemma card_range_filter_eq (p : Nat → Bool) :
    ∀ n : Nat, ((List.range n).filter (fun i => p i)).length = ((Finset.range n).filter (fun i => p i)).card
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one, Finset.filter_insert]
    have hn : n ∉ (Finset.range n).filter (fun i => p i) := by simp
    by_cases hp : p n = true
    · simp [hp, Finset.card_insert_of_notMem hn, card_range_filter_eq p n]
    · simp [hp, card_range_filter_eq p n]

private lemma popCount_eq_card (n m : Nat) :
    popCount n m = ((Finset.range n).filter (fun i => m.testBit i)).card := by
  rw [popCount_eq, card_range_filter_eq]

private lemma degWord_foldl_eq (n w x : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun a y => if edgeBit w x y then a + 1 else a) acc =
        acc + (xs.filter (fun y => edgeBit w x y)).length
  | [], acc => by simp
  | y :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    split_ifs with hxy
    · rw [degWord_foldl_eq n w x xs (acc + 1), List.length_cons]; omega
    · rw [degWord_foldl_eq n w x xs acc]

private lemma edgeBit_adj_iff {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (n start w : Nat) (hsz : start + n ≤ 24)
    (hpin : ∀ i j : Fin n, i < j →
      (G.Adj ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true))
    {x y : Nat} (hx : x < n) (hy : y < n) :
    edgeBit w x y = true ↔ G.Adj (vertex (start + x)) (vertex (start + y)) := by
  have ex : vertex (start + x) = ⟨start + x, by omega⟩ := by ext; simp [vertex]; omega
  have ey : vertex (start + y) = ⟨start + y, by omega⟩ := by ext; simp [vertex]; omega
  rw [ex, ey]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · unfold edgeBit
    have hne : (x != y) = true := bne_iff_ne.mpr (by omega)
    rw [hne, Bool.true_and, max_eq_right hlt.le, min_eq_left hlt.le]
    exact (hpin ⟨x, hx⟩ ⟨y, hy⟩ hlt).symm
  · simp [edgeBit]
  · unfold edgeBit
    have hne : (x != y) = true := bne_iff_ne.mpr (by omega)
    rw [hne, Bool.true_and, max_eq_left hgt.le, min_eq_right hgt.le, G.adj_comm]
    exact (hpin ⟨y, hy⟩ ⟨x, hx⟩ hgt).symm

private lemma degWord_eq_card (n start w : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hsz : start + n ≤ 24)
    (hpin : ∀ i j : Fin n, i < j →
      (G.Adj ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true))
    {a : Nat} (ha : a < n) :
    degWord n w a =
      (((Finset.range n).image (fun k => vertex (start + k))).filter (G.Adj (vertex (start + a)))).card := by
  unfold degWord
  rw [degWord_foldl_eq n w a (List.range n) 0, Nat.zero_add, card_range_filter_eq]
  rw [Finset.filter_image]
  symm
  rw [Finset.card_image_of_injOn]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hy
    exact (edgeBit_adj_iff n start w hsz hpin ha hy).symm.trans (by simp)
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    have hval := congrArg Fin.val hij
    simp only [vertex, Nat.mod_eq_of_lt (by omega : start + i < 24),
      Nat.mod_eq_of_lt (by omega : start + j < 24)] at hval
    omega

private lemma exists_false_of_card_le {n mask lim : Nat} {f : Nat → Fin 24} {Q : Fin 24 → Prop}
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    {S : Finset (Fin 24)} (hS : S.card ≤ lim) (hlt : lim < popCount n mask)
    (hmem : ∀ i < n, mask.testBit i = true → Q (f i) → f i ∈ S) :
    ∃ i < n, mask.testBit i = true ∧ ¬ Q (f i) := by
  by_contra hno
  let T := ((Finset.range n).filter (fun i => mask.testBit i)).image f
  have hsub : T ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    by_contra hq
    exact hno ⟨i, hi.1, hi.2, fun hQi => hq (hmem i hi.1 hi.2 hQi)⟩
  have hcard : T.card = popCount n mask := by
    rw [popCount_eq_card]
    refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    exact hf i hi.1 j hj.1 hij
  have : popCount n mask ≤ lim := hcard ▸ (Finset.card_le_card hsub).trans hS
  omega

private lemma exists_true_of_ge {n mask need : Nat} {f : Nat → Fin 24} {Q : Fin 24 → Prop} [DecidablePred Q]
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    {D : Finset (Fin 24)} (hD_mem : ∀ i < n, f i ∈ D)
    (hneed : need ≤ (D.filter Q).card)
    (hlt : D.card < popCount n mask + need) :
    ∃ i < n, mask.testBit i = true ∧ Q (f i) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := D) (p := Q)
  have hbad : (D.filter (fun x => ¬ Q x)).card ≤ D.card - need := by omega
  have hleD : need ≤ D.card := le_trans hneed (Finset.card_filter_le _ _)
  have hlt' : D.card - need < popCount n mask := by omega
  by_contra hno
  have h1 := exists_false_of_card_le (Q := fun x => ¬ Q x) hf hbad hlt'
    (fun i hi _ hnq => Finset.mem_filter.mpr ⟨hD_mem i hi, hnq⟩)
  rcases h1 with ⟨i, hi, hm, hnnq⟩
  exact hnnq (fun hq => hno ⟨i, hi, hm, hq⟩)

private lemma vertex_range_inj (start n : Nat) (hsz : start + n ≤ 24) :
    ∀ i < n, ∀ j < n, vertex (start + i) = vertex (start + j) → i = j := by
  intro i hi j hj h
  have h1 := congrArg Fin.val h
  simp only [vertex, Nat.mod_eq_of_lt (by omega : start + i < 24),
    Nat.mod_eq_of_lt (by omega : start + j < 24)] at h1
  omega

private lemma card_image_vertex_range (start n : Nat) (hsz : start + n ≤ 24) :
    ((Finset.range n).image (fun k => vertex (start + k))).card = n := by
  rw [Finset.card_image_of_injOn (fun i hi j hj h =>
    vertex_range_inj start n hsz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h),
    Finset.card_range]

private theorem decodeComb_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeComb aw bw tag = some cl) : validCl a cl := by
  let sub := (tag >>> 3) % 32
  let ai := (tag >>> 8) % 16
  let mask := (tag >>> 12) % 16384
  let bi := (tag >>> 26) % 8
  let L : Finset (Fin 24) := univ.filter (fun v => v.val < 10)
  let R : Finset (Fin 24) := univ.filter (fun v => 10 ≤ v.val)
  let L' : Finset (Fin 24) := (Finset.range 9).image (fun k => vertex (1 + k))
  let M_set : Finset (Fin 24) := (Finset.range 8).image (fun k => vertex (2 + k))
  let A_set : Finset (Fin 24) := (Finset.range 7).image (fun k => vertex (10 + k))
  let B_set : Finset (Fin 24) := (Finset.range 7).image (fun k => vertex (17 + k))
  let R_img : Finset (Fin 24) := (Finset.range 14).image (fun k => vertex (10 + k))
  have hL_eq : L = insert 0 L' := by
    ext x; simp only [L, L', mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_range]
    constructor
    · intro hx; by_cases hx0 : x = 0
      · exact Or.inl hx0
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
        refine Or.inr ⟨x.val - 1, by omega,
          Fin.ext (by simp only [vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 1 + (x.val - 1) < 24)]; omega)⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · decide
      · simp only [vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 1 + k < 24)]; omega
  have h0L' : (0 : Fin 24) ∉ L' := by
    simp only [L', mem_image, mem_range]; rintro ⟨k, hk, h⟩
    have := congrArg Fin.val h; simp [vertex] at this; omega
  have hL'card : L'.card = 9 := card_image_vertex_range 1 9 (by omega)
  have hR_eq : R = R_img := by
    ext x; simp only [R, R_img, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx; exact ⟨x.val - 10, by omega, Fin.ext (by simp [vertex]; omega)⟩
    · rintro ⟨k, hk, rfl⟩; simp only [vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : 10 + k < 24)]; omega
  have hRcard : R.card = 14 := hR_eq ▸ card_image_vertex_range 10 14 (by omega)
  have hR_AB : R = A_set ∪ B_set := by
    ext x; simp only [R, A_set, B_set, mem_union, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx; by_cases hx17 : x.val < 17
      · exact Or.inl ⟨x.val - 10, by omega, Fin.ext (by simp [vertex]; omega)⟩
      · exact Or.inr ⟨x.val - 17, by omega, Fin.ext (by simp [vertex]; omega)⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> simp [vertex] <;> omega
  have hAB_disj : Disjoint A_set B_set := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A_set, B_set, mem_image, mem_range] at hxA hxB
    rcases hxA with ⟨i, hi, rfl⟩; rcases hxB with ⟨j, hj, hj_eq⟩
    have := congrArg Fin.val hj_eq; simp [vertex] at this; omega
  have hAcard : A_set.card = 7 := card_image_vertex_range 10 7 (by omega)
  have hBcard : B_set.card = 7 := card_image_vertex_range 17 7 (by omega)
  have hLR_disj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    simp only [L, R, mem_filter, mem_univ, true_and] at hxL hxR; omega
  have hLR_univ : univ = L ∪ R := by
    ext x; simp only [L, R, mem_union, mem_filter, mem_univ, true_and]; simp; omega
  have hL_01M : L = insert 0 (insert 1 M_set) := by
    ext x; simp only [L, M_set, mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_range]
    constructor
    · intro hx; by_cases h0 : x = 0
      · exact Or.inl h0
      · by_cases h1 : x = 1
        · exact Or.inr (Or.inl h1)
        · have hv0 : x.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hv1 : x.val ≠ 1 := fun h => h1 (Fin.ext h)
          exact Or.inr (Or.inr ⟨x.val - 2, by omega, Fin.ext (by simp [vertex]; omega)⟩)
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · decide
      · decide
      · simp [vertex]; omega
  have h0_1M : (0 : Fin 24) ∉ insert (1 : Fin 24) M_set := by
    simp only [M_set, mem_insert, mem_image, mem_range]
    rintro (h | ⟨k, hk, h⟩)
    · revert h; decide
    · have := congrArg Fin.val h; simp [vertex] at this; omega
  have h1_M : (1 : Fin 24) ∉ M_set := by
    simp only [M_set, mem_image, mem_range]
    rintro ⟨k, hk, h⟩; have := congrArg Fin.val h; simp [vertex] at this; omega
  have ev_free_val : ∀ (u v : Nat) (hu : u < 24) (hv : v < 24) (hf : isFreePair u v = true),
      a (ev u v) = decide (G.Adj (vertex u) (vertex v)) := fun u v hu hv hf =>
    (ha (ev u v) (ev_lt ⟨u, hu⟩ ⟨v, hv⟩ hf)).trans (assignment0_ev G hu hv hf)
  unfold decodeComb at hd
  dsimp only at hd
  by_cases hs0 : sub = 0
  · rw [if_pos (show ((tag >>> 3) % 32 == 0) = true from beq_iff_eq.mpr hs0)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hab, hb8⟩, heb⟩
    have hadjM : G.Adj (vertex (2 + ai)) (vertex (2 + bi)) :=
      (edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (by omega) hb8).mp heb
    have hf1 : isFreePair 1 (2 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + ai), max_eq_right (by omega : 1 ≤ 2 + ai)]; omega
    have hf2 : isFreePair 1 (2 + bi) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + bi), max_eq_right (by omega : 1 ≤ 2 + bi)]; omega
    have ha1 := ev_free_val 1 (2 + ai) (by omega) (by omega) hf1
    have ha2 := ev_free_val 1 (2 + bi) (by omega) (by omega) hf2
    by_cases hG1 : G.Adj (vertex 1) (vertex (2 + ai))
    · by_cases hG2 : G.Adj (vertex 1) (vertex (2 + bi))
      · exfalso
        let S : Finset (Fin 24) := {vertex 1, vertex (2 + ai), vertex (2 + bi)}
        have hsubL : S ⊆ L := by
          intro x hx; simp only [S, mem_insert, mem_singleton] at hx
          simp only [L, mem_filter, mem_univ, true_and]
          rcases hx with rfl | rfl | rfl <;> simp [vertex] <;> omega
        have hn1 : vertex 1 ∉ ({vertex (2 + ai), vertex (2 + bi)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 1 < 2 + ai),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 1 < 2 + bi)]
        have hn2 : vertex (2 + ai) ∉ ({vertex (2 + bi)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 2 + bi)]
        have hcard : S.card = 3 := by
          simp only [S, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]
        have hpw : (S : Set (Fin 24)).Pairwise G.Adj := by
          intro x hx y hy hxy
          simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first | exact absurd rfl hxy | exact hG1 | exact hG2 | exact hadjM |
            exact hG1.symm | exact hG2.symm | exact hadjM.symm
        exact hM.noTri S hsubL ⟨hpw, hcard⟩
      · exact ⟨by simp, ev 1 (2 + bi), Or.inr ⟨by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inr (decide_eq_true rfl), ha2.trans (decide_eq_false hG2)⟩⟩
    · exact ⟨by simp, ev 1 (2 + ai), Or.inr ⟨by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inl (decide_eq_true rfl), ha1.trans (decide_eq_false hG1)⟩⟩
  rw [if_neg (show ((tag >>> 3) % 32 == 0) ≠ true from fun h => hs0 (beq_iff_eq.mp h))] at hd
  by_cases hs1 : sub = 1
  · rw [if_pos (show ((tag >>> 3) % 32 == 1) = true from beq_iff_eq.mpr hs1)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [beq_iff_eq] at hc
    have hdeg := (hM.degL 1 (by decide)).2.1
    let S := (L.filter (G.Adj 1)).erase 0
    have h0in : (0 : Fin 24) ∈ L.filter (G.Adj 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, hM.adj01.symm⟩
    have hScard : S.card ≤ 3 := by
      have hL4 : (L.filter (G.Adj 1)).card ≤ 4 := hdeg
      dsimp only [S]
      have := Finset.card_erase_of_mem h0in
      omega
    have hpc : popCount 8 mask = 4 := hc
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj 1 x)
      (vertex_range_inj 2 8 (by omega)) hScard (by omega)
      (fun i hi _ hadj => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [vertex] at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj⟩⟩)
    rcases h1 with ⟨i, hi, hm, hna⟩
    have hf : isFreePair 1 (2 + i) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + i), max_eq_right (by omega : 1 ≤ 2 + i)]; omega
    have hae := ev_free_val 1 (2 + i) (by omega) (by omega) hf
    refine ⟨by simp, ev 1 (2 + i), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨i, hi, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · have : ¬ G.Adj (vertex 1) (vertex (2 + i)) := hna; simp [hae, this]
  rw [if_neg (show ((tag >>> 3) % 32 == 1) ≠ true from fun h => hs1 (beq_iff_eq.mp h))] at hd
  by_cases hs2 : sub = 2
  · rw [if_pos (show ((tag >>> 3) % 32 == 2) = true from beq_iff_eq.mpr hs2)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [beq_iff_eq] at hc
    have hpc : popCount 7 mask = 4 := hc
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj 1 x)
      (vertex_range_inj 10 7 (by omega)) hM.common01 (by omega)
      (fun i hi _ hadj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩,
        by simpa [vertex, Nat.mod_eq_of_lt (by omega : 10 + i < 24)] using hM.yes0A ⟨i, hi⟩, hadj⟩)
    rcases h1 with ⟨i, hi, hm, hna⟩
    have hf : isFreePair 1 (10 + i) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 10 + i), max_eq_right (by omega : 1 ≤ 10 + i)]; omega
    have hae := ev_free_val 1 (10 + i) (by omega) (by omega) hf
    refine ⟨by simp, ev 1 (10 + i), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨i, hi, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · have : ¬ G.Adj (vertex 1) (vertex (10 + i)) := hna; simp [hae, this]
  rw [if_neg (show ((tag >>> 3) % 32 == 2) ≠ true from fun h => hs2 (beq_iff_eq.mp h))] at hd
  by_cases hs3 : sub = 3
  · rw [if_pos (show ((tag >>> 3) % 32 == 3) = true from beq_iff_eq.mpr hs3)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hai, hpc⟩
    have hai' : ai < 7 := hai
    have hpc' : popCount 9 mask = 8 := hpc
    have hdeg := (hM.degR (vertex (10 + ai)) (by simp [vertex]; omega)).2.2.2.1
    let S := (L.filter (G.Adj (vertex (10 + ai)))).erase 0
    have h0in : (0 : Fin 24) ∈ L.filter (G.Adj (vertex (10 + ai))) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, ?_⟩
      exact (show G.Adj 0 (vertex (10 + ai)) by simpa [vertex, Nat.mod_eq_of_lt (by omega : 10 + ai < 24)] using hM.yes0A ⟨ai, hai'⟩).symm
    have hScard : S.card ≤ 7 := by
      have hL8 : (L.filter (G.Adj (vertex (10 + ai)))).card ≤ 8 := hdeg
      dsimp only [S]
      have := Finset.card_erase_of_mem h0in
      omega
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
      (vertex_range_inj 1 9 (by omega)) hScard (by omega)
      (fun k hk _ hadj => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [vertex] at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj.symm⟩⟩)
    rcases h1 with ⟨k, hk, hm, hna⟩
    have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
    have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
    refine ⟨by simp, ev (1 + k) (10 + ai), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hna]
  rw [if_neg (show ((tag >>> 3) % 32 == 3) ≠ true from fun h => hs3 (beq_iff_eq.mp h))] at hd
  by_cases hs4 : sub = 4
  · rw [if_pos (show ((tag >>> 3) % 32 == 4) = true from beq_iff_eq.mpr hs4)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨ha1, ha10⟩, hpc⟩
    have ha1' : 1 ≤ ai := ha1
    have ha10' : ai < 10 := ha10
    have hpc' : popCount 14 mask = 9 := hpc
    have hdeg := (hM.degL (vertex ai) (by simp [vertex]; omega)).2.2.1
    have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj (vertex ai) x)
      (vertex_range_inj 10 14 (by omega)) hdeg (by omega)
      (fun k hk _ hadj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj⟩)
    rcases h1 with ⟨k, hk, hm, hna⟩
    have hf : isFreePair ai (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : ai ≤ 10 + k), max_eq_right (by omega : ai ≤ 10 + k)]; omega
    have hae := ev_free_val ai (10 + k) (by omega) (by omega) hf
    refine ⟨by simp, ev ai (10 + k), Or.inr ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hna]
  rw [if_neg (show ((tag >>> 3) % 32 == 4) ≠ true from fun h => hs4 (beq_iff_eq.mp h))] at hd
  by_cases hs5 : sub = 5
  · rw [if_pos (show ((tag >>> 3) % 32 == 5) = true from beq_iff_eq.mpr hs5)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hai, hpc⟩
    have hai' : ai < 7 := hai
    have hpc' : popCount 9 mask = 8 := hpc
    have hdeg := (hM.degR (vertex (17 + ai)) (by simp [vertex]; omega)).2.2.1
    have h0not : ¬ G.Adj (vertex (17 + ai)) 0 := by
      intro h
      exact hM.not0B ⟨ai, hai'⟩ (show G.Adj 0 ⟨17 + ai, by omega⟩ by
        simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + ai < 24)] using h.symm)
    have hL'deg : 2 ≤ (L'.filter (G.Adj (vertex (17 + ai)))).card := by
      change 2 ≤ (L.filter (G.Adj (vertex (17 + ai)))).card at hdeg
      rw [hL_eq, Finset.filter_insert, if_neg h0not] at hdeg; exact hdeg
    have hL'deg2 : 2 ≤ (L'.filter (fun x => G.Adj x (vertex (17 + ai)))).card := by
      simpa only [G.adj_comm] using hL'deg
    have hLc : ((Finset.range 9).image (fun k => vertex (1 + k))).card = 9 := hL'card
    have h1 := exists_true_of_ge (D := (Finset.range 9).image (fun k => vertex (1 + k))) (mask := mask) (Q := fun x => G.Adj x (vertex (17 + ai)))
      (vertex_range_inj 1 9 (by omega))
      (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      hL'deg2 (by omega)
    rcases h1 with ⟨k, hk, hm, hadj⟩
    have hf : isFreePair (1 + k) (17 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 17 + ai), max_eq_right (by omega : 1 + k ≤ 17 + ai)]; omega
    have hae := ev_free_val (1 + k) (17 + ai) (by omega) (by omega) hf
    refine ⟨by simp, ev (1 + k) (17 + ai), Or.inl ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hadj]
  rw [if_neg (show ((tag >>> 3) % 32 == 5) ≠ true from fun h => hs5 (beq_iff_eq.mp h))] at hd
  by_cases hs6 : sub = 6
  · rw [if_pos (show ((tag >>> 3) % 32 == 6) = true from beq_iff_eq.mpr hs6)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hai, hpc⟩
    have hai' : ai < 7 := hai
    have hpc' : popCount 9 mask = 9 := hpc
    have hdeg := (hM.degR (vertex (10 + ai)) (by simp [vertex]; omega)).2.2.1
    have hL'deg : 1 ≤ (L'.filter (G.Adj (vertex (10 + ai)))).card := by
      change 2 ≤ (L.filter (G.Adj (vertex (10 + ai)))).card at hdeg
      have h1_not0 : (0 : Fin 24) ∉ L'.filter (G.Adj (vertex (10 + ai))) := fun h => h0L' (Finset.mem_filter.mp h).1
      rw [hL_eq, Finset.filter_insert] at hdeg
      split_ifs at hdeg
      · rw [Finset.card_insert_of_notMem h1_not0] at hdeg; omega
      · omega
    have hL'deg2 : 1 ≤ (L'.filter (fun x => G.Adj x (vertex (10 + ai)))).card := by
      simpa only [G.adj_comm] using hL'deg
    have hLc : ((Finset.range 9).image (fun k => vertex (1 + k))).card = 9 := hL'card
    have h1 := exists_true_of_ge (D := (Finset.range 9).image (fun k => vertex (1 + k))) (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
      (vertex_range_inj 1 9 (by omega))
      (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      hL'deg2 (by omega)
    rcases h1 with ⟨k, hk, hm, hadj⟩
    have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
    have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
    refine ⟨by simp, ev (1 + k) (10 + ai), Or.inl ⟨?_, ?_⟩⟩
    · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
    · simp [hae, hadj]
  rw [if_neg (show ((tag >>> 3) % 32 == 6) ≠ true from fun h => hs6 (beq_iff_eq.mp h))] at hd
  by_cases hs7 : sub = 7
  · rw [if_pos (show ((tag >>> 3) % 32 == 7) = true from beq_iff_eq.mpr hs7)] at hd
    by_cases hai : ai < 8
    · rw [if_pos (hai : (tag >>> 8) % 16 < 8)] at hd
      set dm := degWord 8 m8Word ai
      set need := if 7 > dm + 1 then 7 - dm - 1 else 0
      by_cases hc : (need > 0 && popCount 14 mask == 14 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 14 mask = 14 - need + 1 := hpc
        have hneed_le : need ≤ 14 := by dsimp only [need]; split_ifs <;> omega
        have hRc : R.card = 14 := hRcard
        have hdeg := (hM.degL (vertex (2 + ai)) (by simp [vertex]; omega)).2.2.2
        have hMcard := degWord_eq_card 8 2 m8Word G (by omega) hM.pinM hai
        change dm = (M_set.filter (G.Adj (vertex (2 + ai)))).card at hMcard
        have h0not : ¬ G.Adj (vertex (2 + ai)) 0 := by
          intro h
          have h' : G.Adj 0 ⟨2 + ai, by omega⟩ := by
            simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using h.symm
          exact hM.not0M ⟨2 + ai, by omega⟩ (by dsimp; omega) (by dsimp; omega) h'
        have huniv : G.degree (vertex (2 + ai)) = (L.filter (G.Adj (vertex (2 + ai)))).card + (R.filter (G.Adj (vertex (2 + ai)))).card := by
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
          have hdisj : Disjoint (L.filter (G.Adj (vertex (2 + ai)))) (R.filter (G.Adj (vertex (2 + ai)))) :=
            Finset.disjoint_filter_filter hLR_disj
          rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, ← hLR_univ]
        have hLpart : (L.filter (G.Adj (vertex (2 + ai)))).card =
            (if G.Adj (vertex (2 + ai)) 1 then 1 else 0) +
            (M_set.filter (G.Adj (vertex (2 + ai)))).card := by
          rw [hL_01M, Finset.filter_insert, if_neg h0not, Finset.filter_insert]
          have hnot1 : (1 : Fin 24) ∉ M_set.filter (G.Adj (vertex (2 + ai))) := by
            intro h; exact h1_M (Finset.mem_filter.mp h).1
          split_ifs with ha1
          · rw [Finset.card_insert_of_notMem hnot1]; omega
          · omega
        have hneedR : need ≤ (R.filter (G.Adj (vertex (2 + ai)))).card := by
          dsimp only [need] at hnd ⊢
          split_ifs at hLpart hnd ⊢ <;> omega
        have h1 := exists_true_of_ge (D := R) (mask := mask) (Q := G.Adj (vertex (2 + ai)))
          (vertex_range_inj 10 14 (by omega))
          (fun k hk => by rw [hR_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedR (by omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (2 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 10 + k), max_eq_right (by omega : 2 + ai ≤ 10 + k)]; omega
        have hae := ev_free_val (2 + ai) (10 + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (2 + ai) (10 + k), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
        · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 8)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 7) ≠ true from fun h => hs7 (beq_iff_eq.mp h))] at hd
  by_cases hs8 : sub = 8
  · rw [if_pos (show ((tag >>> 3) % 32 == 8) = true from beq_iff_eq.mpr hs8)] at hd
    by_cases hai : ai < 8
    · rw [if_pos (hai : (tag >>> 8) % 16 < 8)] at hd
      set dm := degWord 8 m8Word ai
      set need := if 7 > dm then 7 - dm else 0
      by_cases hc : (need > 0 && popCount 14 mask == 14 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 14 mask = 14 - need + 1 := hpc
        have hneed_le : need ≤ 14 := by dsimp only [need]; split_ifs <;> omega
        have hRc : R.card = 14 := hRcard
        have hf1 : isFreePair 1 (2 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + ai), max_eq_right (by omega : 1 ≤ 2 + ai)]; omega
        have hae1 := ev_free_val 1 (2 + ai) (by omega) (by omega) hf1
        by_cases hG1 : G.Adj (vertex 1) (vertex (2 + ai))
        · refine ⟨by simp, ev 1 (2 + ai), Or.inl ⟨by rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft]; exact Or.inl (decide_eq_true rfl), by simp [hae1, hG1]⟩⟩
        · have h1not : ¬ G.Adj (vertex (2 + ai)) 1 := fun h => hG1 h.symm
          have hdeg := (hM.degL (vertex (2 + ai)) (by simp [vertex]; omega)).2.2.2
          have hMcard := degWord_eq_card 8 2 m8Word G (by omega) hM.pinM hai
          change dm = (M_set.filter (G.Adj (vertex (2 + ai)))).card at hMcard
          have h0not : ¬ G.Adj (vertex (2 + ai)) 0 := by
            intro h
            have h' : G.Adj 0 ⟨2 + ai, by omega⟩ := by
              simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using h.symm
            exact hM.not0M ⟨2 + ai, by omega⟩ (by dsimp; omega) (by dsimp; omega) h'
          have huniv : G.degree (vertex (2 + ai)) = (L.filter (G.Adj (vertex (2 + ai)))).card + (R.filter (G.Adj (vertex (2 + ai)))).card := by
            rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hLR_disj), ← Finset.filter_union, ← hLR_univ]
          have hLpart : (L.filter (G.Adj (vertex (2 + ai)))).card = (M_set.filter (G.Adj (vertex (2 + ai)))).card := by
            rw [hL_01M, Finset.filter_insert, if_neg h0not, Finset.filter_insert, if_neg h1not]
          have hneedR : need ≤ (R.filter (G.Adj (vertex (2 + ai)))).card := by
            dsimp only [need] at hnd ⊢
            split_ifs at hnd ⊢ <;> omega
          have h1 := exists_true_of_ge (D := R) (mask := mask) (Q := G.Adj (vertex (2 + ai)))
            (vertex_range_inj 10 14 (by omega))
            (fun k hk => by rw [hR_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
            hneedR (by omega)
          rcases h1 with ⟨k, hk, hm, hadj⟩
          have hf : isFreePair (2 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 10 + k), max_eq_right (by omega : 2 + ai ≤ 10 + k)]; omega
          have hae := ev_free_val (2 + ai) (10 + k) (by omega) (by omega) hf
          refine ⟨by simp, ev (2 + ai) (10 + k), Or.inl ⟨?_, ?_⟩⟩
          · rw [Nat.testBit_or, Bool.or_eq_true, orMask_testBit]; exact Or.inr ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
          · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 8)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 8) ≠ true from fun h => hs8 (beq_iff_eq.mp h))] at hd
  by_cases hs9 : sub = 9
  · rw [if_pos (show ((tag >>> 3) % 32 == 9) = true from beq_iff_eq.mpr hs9)] at hd
    by_cases hai : ai < 7
    · rw [if_pos (hai : (tag >>> 8) % 16 < 7)] at hd
      set da := degWord 7 aw ai
      set need := if 5 > da then 5 - da else 0
      by_cases hc : (need > 0 && popCount 7 mask == 7 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 7 mask = 7 - need + 1 := hpc
        have hneed_le : need ≤ 7 := by dsimp only [need]; split_ifs <;> omega
        have hBc : B_set.card = 7 := hBcard
        have hdeg := (hM.degR (vertex (10 + ai)) (by simp [vertex]; omega)).1
        change 5 ≤ (R.filter (G.Adj (vertex (10 + ai)))).card at hdeg
        have hAcard := degWord_eq_card 7 10 aw G (by omega) hM.pinA hai
        change da = (A_set.filter (G.Adj (vertex (10 + ai)))).card at hAcard
        have hRpart : (R.filter (G.Adj (vertex (10 + ai)))).card =
            (A_set.filter (G.Adj (vertex (10 + ai)))).card + (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
        have hneedB : need ≤ (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
          dsimp only [need] at hnd ⊢
          split_ifs at hnd ⊢ <;> omega
        have h1 := exists_true_of_ge (D := B_set) (mask := mask) (Q := G.Adj (vertex (10 + ai)))
          (vertex_range_inj 17 7 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedB (by omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (10 + ai) (17 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 10 + ai ≤ 17 + k), max_eq_right (by omega : 10 + ai ≤ 17 + k)]; omega
        have hae := ev_free_val (10 + ai) (17 + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (10 + ai) (17 + k), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
        · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 7)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 9) ≠ true from fun h => hs9 (beq_iff_eq.mp h))] at hd
  by_cases hs12 : sub = 12
  · rw [if_pos (show ((tag >>> 3) % 32 == 12) = true from beq_iff_eq.mpr hs12)] at hd
    by_cases hai : ai < 7
    · rw [if_pos (hai : (tag >>> 8) % 16 < 7)] at hd
      set db := degWord 7 bw ai
      set need := if 5 > db then 5 - db else 0
      by_cases hc : (need > 0 && popCount 7 mask == 7 - need + 1) = true
      · rw [if_pos hc] at hd
        simp only [Option.some.injEq] at hd; subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hneed_pos, hpc⟩
        have hnd : need > 0 := hneed_pos
        have hpc' : popCount 7 mask = 7 - need + 1 := hpc
        have hneed_le : need ≤ 7 := by dsimp only [need]; split_ifs <;> omega
        have hAc : A_set.card = 7 := hAcard
        have hdeg := (hM.degR (vertex (17 + ai)) (by simp [vertex]; omega)).1
        change 5 ≤ (R.filter (G.Adj (vertex (17 + ai)))).card at hdeg
        have hBcard := degWord_eq_card 7 17 bw G (by omega) hM.pinB hai
        change db = (B_set.filter (G.Adj (vertex (17 + ai)))).card at hBcard
        have hRpart : (R.filter (G.Adj (vertex (17 + ai)))).card =
            (A_set.filter (G.Adj (vertex (17 + ai)))).card + (B_set.filter (G.Adj (vertex (17 + ai)))).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
        have hneedA : need ≤ (A_set.filter (G.Adj (vertex (17 + ai)))).card := by
          dsimp only [need] at hnd ⊢
          split_ifs at hnd ⊢ <;> omega
        have h1 := exists_true_of_ge (D := A_set) (mask := mask) (Q := G.Adj (vertex (17 + ai)))
          (vertex_range_inj 10 7 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedA (by omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (17 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_right (by omega : 10 + k ≤ 17 + ai), max_eq_left (by omega : 10 + k ≤ 17 + ai)]; omega
        have hae := ev_free_val (17 + ai) (10 + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (17 + ai) (10 + k), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by rw [testBit_one_shiftLeft]; exact decide_eq_true rfl⟩
        · simp [hae, hadj]
      · rw [if_neg hc] at hd; cases hd
    · rw [if_neg (hai : ¬ (tag >>> 8) % 16 < 7)] at hd; cases hd
  rw [if_neg (show ((tag >>> 3) % 32 == 12) ≠ true from fun h => hs12 (beq_iff_eq.mp h))] at hd
  by_cases hs15 : sub = 15
  · rw [if_pos (show ((tag >>> 3) % 32 == 15) = true from beq_iff_eq.mpr hs15)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    obtain ⟨x, hx2, hx10, hxc⟩ := hM.hex_x
    have hexB : ∃ k < 7, G.Adj (vertex (2 + (x.val - 2))) (vertex (17 + k)) := by
      by_contra hno
      have hsub_A : R.filter (fun u => G.Adj 0 u ∨ G.Adj x u) ⊆ A_set := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        have huAB : u ∈ A_set ∪ B_set := hR_AB ▸ hu'.1
        rcases Finset.mem_union.mp huAB with hA | hB
        · exact hA
        · exfalso
          rcases Finset.mem_image.mp hB with ⟨k, hk, rfl⟩
          have hk7 : k < 7 := Finset.mem_range.mp hk
          have h0n : ¬ G.Adj 0 (vertex (17 + k)) := by
            simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + k < 24)] using hM.not0B ⟨k, hk7⟩
          have hxn : ¬ G.Adj x (vertex (17 + k)) := by
            have ex : vertex (2 + (x.val - 2)) = x := Fin.ext (by simp [vertex]; omega)
            intro h; exact hno ⟨k, hk7, ex.symm ▸ h⟩
          exact (hu'.2).elim h0n hxn
      have hleA := Finset.card_le_card hsub_A
      have hAc := hAcard
      dsimp only [R] at hleA
      omega
    rcases hexB with ⟨k, hk, hadj⟩
    let xi : Fin 8 := ⟨x.val - 2, by omega⟩
    let ki : Fin 7 := ⟨k, hk⟩
    have hf : isFreePair (2 + xi.val) (17 + ki.val) = true := by
      unfold isFreePair; simp [min_eq_left (by omega : 2 + xi.val ≤ 17 + ki.val), max_eq_right (by omega : 2 + xi.val ≤ 17 + ki.val)]; omega
    have hae := ev_free_val (2 + xi.val) (17 + ki.val) (by omega) (by omega) hf
    refine ⟨by simp, ev (2 + xi.val) (17 + ki.val), Or.inl ⟨h3ClausePos_testBit xi ki, ?_⟩⟩
    rw [hae]; simp only [decide_eq_true_eq]; simpa [xi, ki] using hadj
  rw [if_neg (show ((tag >>> 3) % 32 == 15) ≠ true from fun h => hs15 (beq_iff_eq.mp h))] at hd
  have hcommon : ∀ (base : Nat), 10 ≤ base → base + 7 ≤ 24 →
        ai < bi → bi < 8 → edgeBit m8Word ai bi = true → popCount 7 mask = 4 →
        validCl a (0, orMask 7 mask (fun k => (1 <<< ev (2 + ai) (base + k)) ||| (1 <<< ev (2 + bi) (base + k)))) := by
      intro base hb1 hb2 hab hb8 heb hpc
      have hadjM : G.Adj (vertex (2 + ai)) (vertex (2 + bi)) :=
        (edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (by omega) hb8).mp heb
      have hex : ∃ k < 7, mask.testBit k = true ∧ (¬ G.Adj (vertex (2 + ai)) (vertex (base + k)) ∨ ¬ G.Adj (vertex (2 + bi)) (vertex (base + k))) := by
        by_contra hno
        have hno' : ∀ k < 7, mask.testBit k = true → G.Adj (vertex (2 + ai)) (vertex (base + k)) ∧ G.Adj (vertex (2 + bi)) (vertex (base + k)) := by
          intro k hk hm
          by_contra hbad
          exact hno ⟨k, hk, hm, by tauto⟩
        let S : Finset (Fin 24) := ((Finset.range 7).filter (fun k => mask.testBit k)).image (fun k => vertex (base + k))
        have hScard : S.card = 4 := by
          rw [Finset.card_image_of_injOn (fun i hi j hj h =>
            vertex_range_inj base 7 hb2 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h)]
          rw [← popCount_eq_card]; exact hpc
        have hSsub : S ⊆ R := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          simp only [R, mem_filter, mem_univ, true_and, vertex, Fin.val_mk, Nat.mod_eq_of_lt (by omega : base + k < 24)]
          omega
        have hnoI4 : ¬ Gᶜ.IsNClique 4 S := hM.outR S hSsub
        have : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
          by_contra hni
          apply hnoI4
          refine ⟨fun x hx y hy hxy => ⟨hxy, fun hbad => hni ⟨x, hx, y, hy, hxy, hbad⟩⟩, hScard⟩
        rcases this with ⟨x, hx, y, hy, hxy, hadjxy⟩
        rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
        have hkx' := Finset.mem_filter.mp hkx
        have hky' := Finset.mem_filter.mp hky
        have hkx7 : kx < 7 := Finset.mem_range.mp hkx'.1
        have hky7 : ky < 7 := Finset.mem_range.mp hky'.1
        have hax := (hno' kx hkx7 hkx'.2).1
        have hbx := (hno' kx hkx7 hkx'.2).2
        have hay := (hno' ky hky7 hky'.2).1
        have hby := (hno' ky hky7 hky'.2).2
        let K : Finset (Fin 24) := {vertex (2 + ai), vertex (2 + bi), vertex (base + kx), vertex (base + ky)}
        have hn0 : vertex (2 + ai) ∉ ({vertex (2 + bi), vertex (base + kx), vertex (base + ky)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 2 + bi),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < base + kx),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < base + ky)]
        have hn1 : vertex (2 + bi) ∉ ({vertex (base + kx), vertex (base + ky)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + bi < base + kx),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + bi < base + ky)]
        have hn2 : vertex (base + kx) ∉ ({vertex (base + ky)} : Finset (Fin 24)) := by simp [hxy]
        have hKcard : K.card = 4 := by
          simp only [K, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
            Finset.card_insert_of_notMem hn2, Finset.card_singleton]
        have hKpw : (K : Set (Fin 24)).Pairwise G.Adj := by
          intro p hp q hq hpq
          simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals (first | exact absurd rfl hpq | exact hadjM | exact hax | exact hay | exact hbx | exact hby | exact hadjxy |
            exact hadjM.symm | exact hax.symm | exact hay.symm |
            exact hbx.symm | exact hby.symm | exact hadjxy.symm)
        exact hM.noK4 K ⟨hKpw, hKcard⟩
      rcases hex with ⟨k, hk, hmask, hna | hnb⟩
      · have hf : isFreePair (2 + ai) (base + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ base + k), max_eq_right (by omega : 2 + ai ≤ base + k)]; omega
        have hae := ev_free_val (2 + ai) (base + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (2 + ai) (base + k), Or.inr ⟨?_, by simp [hae, hna]⟩⟩
        rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_true, Bool.true_or]⟩
      · have hf : isFreePair (2 + bi) (base + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + bi ≤ base + k), max_eq_right (by omega : 2 + bi ≤ base + k)]; omega
        have hae := ev_free_val (2 + bi) (base + k) (by omega) (by omega) hf
        refine ⟨by simp, ev (2 + bi) (base + k), Or.inr ⟨?_, by simp [hae, hnb]⟩⟩
        rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_true, Bool.or_true]⟩
  by_cases hs16 : sub = 16
  · rw [if_pos (show ((tag >>> 3) % 32 == 16) = true from beq_iff_eq.mpr hs16)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact hcommon 10 (by omega) (by omega) hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
  rw [if_neg (show ((tag >>> 3) % 32 == 16) ≠ true from fun h => hs16 (beq_iff_eq.mp h))] at hd
  by_cases hs17 : sub = 17
  · rw [if_pos (show ((tag >>> 3) % 32 == 17) = true from beq_iff_eq.mpr hs17)] at hd; split_ifs at hd with hc
    simp only [Option.some.injEq] at hd; subst hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact hcommon 17 (by omega) (by omega) hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
  rw [if_neg (show ((tag >>> 3) % 32 == 17) ≠ true from fun h => hs17 (beq_iff_eq.mp h))] at hd
  cases hd


-- Orbit minimality & symmetry-breaking clause soundness
private def PermOK (aw bw : Nat) (σ : Equiv.Perm (Fin 24)) : Prop :=
  σ 0 = 0 ∧ σ 1 = 1 ∧
  (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (σ x).val ∧ (σ x).val < 10) ∧
  (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (σ x).val ∧ (σ x).val < 17) ∧
  (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (σ x).val ∧ (σ x).val < 24) ∧
  (∀ i j : Fin 8, edgeBit m8Word i.val j.val =
    edgeBit m8Word ((σ (vertex (2 + i.val))).val - 2) ((σ (vertex (2 + j.val))).val - 2)) ∧
  (∀ i j : Fin 7, edgeBit aw i.val j.val =
    edgeBit aw ((σ (vertex (10 + i.val))).val - 10) ((σ (vertex (10 + j.val))).val - 10)) ∧
  (∀ i j : Fin 7, edgeBit bw i.val j.val =
    edgeBit bw ((σ (vertex (17 + i.val))).val - 17) ((σ (vertex (17 + j.val))).val - 17))

private lemma PermOK_one (aw bw : Nat) : PermOK aw bw 1 := by
  refine ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h, ?_, ?_, ?_⟩
  · intro i j; simp [vertex, Nat.mod_eq_of_lt (by omega : 2 + i.val < 24), Nat.mod_eq_of_lt (by omega : 2 + j.val < 24)]
  · intro i j; simp [vertex, Nat.mod_eq_of_lt (by omega : 10 + i.val < 24), Nat.mod_eq_of_lt (by omega : 10 + j.val < 24)]
  · intro i j; simp [vertex, Nat.mod_eq_of_lt (by omega : 17 + i.val < 24), Nat.mod_eq_of_lt (by omega : 17 + j.val < 24)]

private lemma PermOK_comp {aw bw : Nat} {σ τ : Equiv.Perm (Fin 24)}
    (hσ : PermOK aw bw σ) (hτ : PermOK aw bw τ) : PermOK aw bw (σ * τ) := by
  rcases hσ with ⟨hs0, hs1, hsM, hsA, hsB, hseM, hseA, hseB⟩
  rcases hτ with ⟨ht0, ht1, htM, htA, htB, hteM, hteA, hteB⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change σ (τ 0) = 0; rw [ht0, hs0]
  · change σ (τ 1) = 1; rw [ht1, hs1]
  · intro x hx; change 2 ≤ (σ (τ x)).val ∧ (σ (τ x)).val < 10; exact hsM _ (htM x hx)
  · intro x hx; change 10 ≤ (σ (τ x)).val ∧ (σ (τ x)).val < 17; exact hsA _ (htA x hx)
  · intro x hx; change 17 ≤ (σ (τ x)).val ∧ (σ (τ x)).val < 24; exact hsB _ (htB x hx)
  · intro i j
    have hi8 := i.isLt; have hj8 := j.isLt
    have hi := htM (vertex (2 + i.val)) (by simp [vertex]; omega)
    have hj := htM (vertex (2 + j.val)) (by simp [vertex]; omega)
    have ei : vertex (2 + ((τ (vertex (2 + i.val))).val - 2)) = τ (vertex (2 + i.val)) :=
      Fin.ext (by change (2 + ((τ (vertex (2 + i.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have ej : vertex (2 + ((τ (vertex (2 + j.val))).val - 2)) = τ (vertex (2 + j.val)) :=
      Fin.ext (by change (2 + ((τ (vertex (2 + j.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change edgeBit m8Word i.val j.val = edgeBit m8Word ((σ (τ (vertex (2 + i.val)))).val - 2) ((σ (τ (vertex (2 + j.val)))).val - 2)
    rw [hteM i j, hseM ⟨(τ (vertex (2 + i.val))).val - 2, by omega⟩ ⟨(τ (vertex (2 + j.val))).val - 2, by omega⟩, ei, ej]
  · intro i j
    have hi7 := i.isLt; have hj7 := j.isLt
    have hi := htA (vertex (10 + i.val)) (by simp [vertex]; omega)
    have hj := htA (vertex (10 + j.val)) (by simp [vertex]; omega)
    have ei : vertex (10 + ((τ (vertex (10 + i.val))).val - 10)) = τ (vertex (10 + i.val)) :=
      Fin.ext (by change (10 + ((τ (vertex (10 + i.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have ej : vertex (10 + ((τ (vertex (10 + j.val))).val - 10)) = τ (vertex (10 + j.val)) :=
      Fin.ext (by change (10 + ((τ (vertex (10 + j.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change edgeBit aw i.val j.val = edgeBit aw ((σ (τ (vertex (10 + i.val)))).val - 10) ((σ (τ (vertex (10 + j.val)))).val - 10)
    rw [hteA i j, hseA ⟨(τ (vertex (10 + i.val))).val - 10, by omega⟩ ⟨(τ (vertex (10 + j.val))).val - 10, by omega⟩, ei, ej]
  · intro i j
    have hi7 := i.isLt; have hj7 := j.isLt
    have hi := htB (vertex (17 + i.val)) (by simp [vertex]; omega)
    have hj := htB (vertex (17 + j.val)) (by simp [vertex]; omega)
    have ei : vertex (17 + ((τ (vertex (17 + i.val))).val - 17)) = τ (vertex (17 + i.val)) :=
      Fin.ext (by change (17 + ((τ (vertex (17 + i.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have ej : vertex (17 + ((τ (vertex (17 + j.val))).val - 17)) = τ (vertex (17 + j.val)) :=
      Fin.ext (by change (17 + ((τ (vertex (17 + j.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change edgeBit bw i.val j.val = edgeBit bw ((σ (τ (vertex (17 + i.val)))).val - 17) ((σ (τ (vertex (17 + j.val)))).val - 17)
    rw [hteB i j, hseB ⟨(τ (vertex (17 + i.val))).val - 17, by omega⟩ ⟨(τ (vertex (17 + j.val))).val - 17, by omega⟩, ei, ej]

private lemma PermOK_mem_L {aw bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) (x : Fin 24) :
    (σ x).val < 10 ↔ x.val < 10 := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin 24)) (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1)
      (hM : ∀ y : Fin 24, 2 ≤ y.val ∧ y.val < 10 → 2 ≤ (τ y).val ∧ (τ y).val < 10)
      (y : Fin 24), y.val < 10 → (τ y).val < 10 := by
    intro τ h0 h1 hM y hy
    by_cases hy0 : y = 0; · subst hy0; rw [h0]; decide
    by_cases hy1 : y = 1; · subst hy1; rw [h1]; decide
    have hv0 : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
    have hv1 : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
    exact (hM y ⟨by omega, hy⟩).2
  rcases hσ with ⟨h0, h1, hM, hA, hB, _⟩
  constructor
  · intro hsx; by_contra hnx
    by_cases hx17 : x.val < 17
    · have := (hA x ⟨by omega, hx17⟩).1; omega
    · have := (hB x ⟨by omega, x.isLt⟩).1; omega
  · exact hfwd σ h0 h1 hM x

private lemma isNClique_comap' {α β : Type} {G : SimpleGraph β} (f : α ↪ β) {k : Nat} {S : Finset α}
    (h : (G.comap f).IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact h.1 ha hb (fun hab => hxy (congrArg f hab))

private lemma isNClique_compl_comap' {α β : Type} {G : SimpleGraph β} (f : α ↪ β) {k : Nat} {S : Finset α}
    (h : (G.comap f)ᶜ.IsNClique k S) : Gᶜ.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have hne : a ≠ b := fun hab => hxy (congrArg f hab)
  have hadj := h.1 ha hb hne
  rw [SimpleGraph.compl_adj] at hadj ⊢
  exact ⟨hxy, hadj.2⟩

private lemma degree_comap' {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) (v : Fin 24) :
    (G.comap σ).degree v = G.degree (σ v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
  · intro x _ y _ hxy; exact σ.injective hxy
  · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨σ.symm y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa using hy), by simp⟩

private lemma filter_card_eq_of_equiv' {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {S : Finset α} (hS : ∀ v, σ v ∈ S ↔ v ∈ S)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ v, P v ↔ Q (σ v)) :
    (S.filter P).card = (S.filter Q).card := by
  refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
  · intro v hv; obtain ⟨hvS, hvP⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(hS v).mpr hvS, (hPQ v).mp hvP⟩
  · intro u _ v _ h; exact σ.injective h
  · intro w hw; obtain ⟨hwS, hwQ⟩ := Finset.mem_filter.mp hw
    refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨(hS _).mp (by simpa using hwS), (hPQ _).mpr (by simpa using hwQ)⟩, by simp⟩

private lemma Model_comap {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) :
    Model aw bw (G.comap σ) := by
  have hL : ∀ v : Fin 24, v ∈ univ.filter (fun v : Fin 24 => v.val < 10) ↔ σ v ∈ univ.filter (fun v : Fin 24 => v.val < 10) := by
    intro v; simp [PermOK_mem_L hσ v]
  have hR : ∀ v : Fin 24, v ∈ univ.filter (fun v : Fin 24 => 10 ≤ v.val) ↔ σ v ∈ univ.filter (fun v : Fin 24 => 10 ≤ v.val) := by
    intro v; have := PermOK_mem_L hσ v; simp only [mem_filter, mem_univ, true_and]; omega
  rcases hσ with ⟨h0, h1, hMblk, hAblk, hBblk, heM, heA, heB⟩
  refine
    { noK4 := fun S hS => hM.noK4 (S.map σ.toEmbedding) (isNClique_comap' σ.toEmbedding hS)
      noI5 := fun S hS => hM.noI5 (S.map σ.toEmbedding) (isNClique_compl_comap' σ.toEmbedding hS)
      noTri := fun S hS hC => by
        refine hM.noTri (S.map σ.toEmbedding) ?_ (isNClique_comap' σ.toEmbedding hC)
        intro x hx; obtain ⟨v, hv, rfl⟩ := mem_map.mp hx; exact (hL v).mp (hS hv)
      outR := fun S hS hC => by
        refine hM.outR (S.map σ.toEmbedding) ?_ (isNClique_compl_comap' σ.toEmbedding hC)
        intro x hx; obtain ⟨v, hv, rfl⟩ := mem_map.mp hx; exact (hR v).mp (hS hv)
      adj01 := by change G.Adj (σ 0) (σ 1); rw [h0, h1]; exact hM.adj01
      not0M := fun x hx1 hx2 => by
        change ¬ G.Adj (σ 0) (σ x); rw [h0]
        have := hMblk x ⟨hx1, hx2⟩
        exact hM.not0M (σ x) this.1 this.2
      degL := fun v hv => by
        have hv' : (σ v).val < 10 := by
          have := (hL v).mp (mem_filter.mpr ⟨mem_univ _, hv⟩)
          exact (mem_filter.mp this).2
        have cL : ((univ.filter (fun u : Fin 24 => u.val < 10)).filter ((G.comap σ).Adj v)).card =
            ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj (σ v))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hL x).symm) (fun _ => Iff.rfl)
        have cR : ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter ((G.comap σ).Adj v)).card =
            ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj (σ v))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hR x).symm) (fun _ => Iff.rfl)
        rw [cL, cR, degree_comap' σ v]
        exact hM.degL (σ v) hv'
      degR := fun u hu => by
        have hu' : 10 ≤ (σ u).val := by
          have := (hR u).mp (mem_filter.mpr ⟨mem_univ _, hu⟩)
          exact (mem_filter.mp this).2
        have cR : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter ((G.comap σ).Adj u)).card =
            ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj (σ u))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hR x).symm) (fun _ => Iff.rfl)
        have cL : ((univ.filter (fun v : Fin 24 => v.val < 10)).filter ((G.comap σ).Adj u)).card =
            ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (σ u))).card :=
          filter_card_eq_of_equiv' σ (fun x => (hL x).symm) (fun _ => Iff.rfl)
        rw [cR, cL, degree_comap' σ u]
        exact hM.degR (σ u) hu'
      common01 := by
        have he : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => (G.comap σ).Adj 0 u ∧ (G.comap σ).Adj 1 u)).card =
            ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
          refine filter_card_eq_of_equiv' σ (fun x => (hR x).symm) (fun x => ?_)
          change (G.Adj (σ 0) (σ x) ∧ G.Adj (σ 1) (σ x)) ↔ _; rw [h0, h1]
        rw [he]; exact hM.common01
      hex_x := by
        obtain ⟨x, hx2, hx10, hxc⟩ := hM.hex_x
        have hxm := (PermOK_mem_L ⟨h0, h1, hMblk, hAblk, hBblk, heM, heA, heB⟩ (σ.symm x))
        have hxs2 : 2 ≤ (σ.symm x).val := by
          by_contra hlt
          have hval : (σ.symm x).val = 0 ∨ (σ.symm x).val = 1 := by omega
          rcases hval with h0' | h1'
          · have he0 : σ.symm x = 0 := Fin.ext h0'
            have : x = 0 := by simpa [he0, h0] using (σ.apply_symm_apply x).symm
            rw [this] at hx2; simp at hx2
          · have he1 : σ.symm x = 1 := Fin.ext h1'
            have : x = 1 := by simpa [he1, h1] using (σ.apply_symm_apply x).symm
            rw [this] at hx2; simp at hx2
        have hxs10 : (σ.symm x).val < 10 := hxm.mp (by simpa using hx10)
        refine ⟨σ.symm x, hxs2, hxs10, ?_⟩
        have he : ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => (G.comap σ).Adj 0 u ∨ (G.comap σ).Adj (σ.symm x) u)).card =
            ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card := by
          refine filter_card_eq_of_equiv' σ (fun u => (hR u).symm) (fun u => ?_)
          change (G.Adj (σ 0) (σ u) ∨ G.Adj (σ (σ.symm x)) (σ u)) ↔ _; rw [h0, σ.apply_symm_apply]
        rw [he]; exact hxc
      yes0A := fun i => by
        have hi7 := i.isLt
        change G.Adj (σ 0) (σ ⟨10 + i.val, by omega⟩); rw [h0]
        have hi := hAblk ⟨10 + i.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have heq : σ ⟨10 + i.val, by omega⟩ = ⟨10 + ((σ ⟨10 + i.val, by omega⟩).val - 10), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hM.yes0A ⟨(σ ⟨10 + i.val, by omega⟩).val - 10, by omega⟩
      not0B := fun j => by
        have hj7 := j.isLt
        change ¬ G.Adj (σ 0) (σ ⟨17 + j.val, by omega⟩); rw [h0]
        have hj := hBblk ⟨17 + j.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have heq : σ ⟨17 + j.val, by omega⟩ = ⟨17 + ((σ ⟨17 + j.val, by omega⟩).val - 17), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hM.not0B ⟨(σ ⟨17 + j.val, by omega⟩).val - 17, by omega⟩
      pinM := fun i j hij => by
        have hi8 := i.isLt; have hj8 := j.isLt
        change G.Adj (σ ⟨2 + i.val, by omega⟩) (σ ⟨2 + j.val, by omega⟩) ↔ _
        have vi : (⟨2 + i.val, by omega⟩ : Fin 24) = vertex (2 + i.val) := Fin.ext (by change 2 + i.val = (2 + i.val) % 24; omega)
        have vj : (⟨2 + j.val, by omega⟩ : Fin 24) = vertex (2 + j.val) := Fin.ext (by change 2 + j.val = (2 + j.val) % 24; omega)
        rw [vi, vj]
        have hi := hMblk (vertex (2 + i.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have hj := hMblk (vertex (2 + j.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have := heM i j
        have eb : edgeBit m8Word i.val j.val = m8Word.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
          simp [edgeBit, hne, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij)]
        have eb' := edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (x := (σ (vertex (2 + i.val))).val - 2) (y := (σ (vertex (2 + j.val))).val - 2) (by omega) (by omega)
        have ei : vertex (2 + ((σ (vertex (2 + i.val))).val - 2)) = σ (vertex (2 + i.val)) :=
          Fin.ext (by change (2 + ((σ (vertex (2 + i.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have ej : vertex (2 + ((σ (vertex (2 + j.val))).val - 2)) = σ (vertex (2 + j.val)) :=
          Fin.ext (by change (2 + ((σ (vertex (2 + j.val))).val - 2)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm
      pinA := fun i j hij => by
        have hi7 := i.isLt; have hj7 := j.isLt
        change G.Adj (σ ⟨10 + i.val, by omega⟩) (σ ⟨10 + j.val, by omega⟩) ↔ _
        have vi : (⟨10 + i.val, by omega⟩ : Fin 24) = vertex (10 + i.val) := Fin.ext (by change 10 + i.val = (10 + i.val) % 24; omega)
        have vj : (⟨10 + j.val, by omega⟩ : Fin 24) = vertex (10 + j.val) := Fin.ext (by change 10 + j.val = (10 + j.val) % 24; omega)
        rw [vi, vj]
        have hi := hAblk (vertex (10 + i.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have hj := hAblk (vertex (10 + j.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have := heA i j
        have eb : edgeBit aw i.val j.val = aw.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
          simp [edgeBit, hne, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij)]
        have eb' := edgeBit_adj_iff 7 10 aw (by omega) hM.pinA (x := (σ (vertex (10 + i.val))).val - 10) (y := (σ (vertex (10 + j.val))).val - 10) (by omega) (by omega)
        have ei : vertex (10 + ((σ (vertex (10 + i.val))).val - 10)) = σ (vertex (10 + i.val)) :=
          Fin.ext (by change (10 + ((σ (vertex (10 + i.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have ej : vertex (10 + ((σ (vertex (10 + j.val))).val - 10)) = σ (vertex (10 + j.val)) :=
          Fin.ext (by change (10 + ((σ (vertex (10 + j.val))).val - 10)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm
      pinB := fun i j hij => by
        have hi7 := i.isLt; have hj7 := j.isLt
        change G.Adj (σ ⟨17 + i.val, by omega⟩) (σ ⟨17 + j.val, by omega⟩) ↔ _
        have vi : (⟨17 + i.val, by omega⟩ : Fin 24) = vertex (17 + i.val) := Fin.ext (by change 17 + i.val = (17 + i.val) % 24; omega)
        have vj : (⟨17 + j.val, by omega⟩ : Fin 24) = vertex (17 + j.val) := Fin.ext (by change 17 + j.val = (17 + j.val) % 24; omega)
        rw [vi, vj]
        have hi := hBblk (vertex (17 + i.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have hj := hBblk (vertex (17 + j.val)) ⟨by simp [vertex]; omega, by simp [vertex]; omega⟩
        have := heB i j
        have eb : edgeBit bw i.val j.val = bw.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          have hne : (i.val != j.val) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
          simp [edgeBit, hne, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij)]
        have eb' := edgeBit_adj_iff 7 17 bw (by omega) hM.pinB (x := (σ (vertex (17 + i.val))).val - 17) (y := (σ (vertex (17 + j.val))).val - 17) (by omega) (by omega)
        have ei : vertex (17 + ((σ (vertex (17 + i.val))).val - 17)) = σ (vertex (17 + i.val)) :=
          Fin.ext (by change (17 + ((σ (vertex (17 + i.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have ej : vertex (17 + ((σ (vertex (17 + j.val))).val - 17)) = σ (vertex (17 + j.val)) :=
          Fin.ext (by change (17 + ((σ (vertex (17 + j.val))).val - 17)) % 24 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm }

private def wordForKind (aw bw kind : Nat) : Nat :=
  if kind == 0 then m8Word else if kind == 1 then aw else bw

private def sizeForKind (kind : Nat) : Nat :=
  if kind == 0 then 8 else 7

private lemma applyPermV_lt24 {kind : Nat} {p : List Nat} {n : Nat}
    (hn : n = sizeForKind kind) (hb : ∀ i < n, p.getD i n < n) {x : Nat} (hx : x < 24) :
    applyPermV kind p x < 24 := by
  have hget : ∀ k, k < n → p.getD k k < n := fun k hk => by
    by_cases hl : k < p.length
    · have h1 := hb k hk; rw [List.getD_eq_getElem _ _ hl] at h1 ⊢; exact h1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hl)]; exact hk
  unfold applyPermV
  split_ifs with h0 h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
    rcases h0 with ⟨⟨hk0, hx2⟩, hx10⟩; subst hk0
    simp [sizeForKind] at hn; subst hn
    have := hget (x - 2) (by omega); omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨hk1, h10⟩, h17⟩; subst hk1
    simp [sizeForKind] at hn; subst hn
    have := hget (x - 10) (by omega); omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨hk2, h17⟩, h24⟩; subst hk2
    simp [sizeForKind] at hn; subst hn
    have := hget (x - 17) (by omega); omega
  · exact hx

private lemma isAutWord_props {n w : Nat} {p : List Nat} (hp : isAutWord n w p = true) :
    p.length = n ∧
    (∀ i < n, p.getD i n < n) ∧
    (∀ i < n, ∀ j < n, i ≠ j → p.getD i n ≠ p.getD j n) ∧
    (∀ i < n, ∀ j < n, edgeBit w i j = edgeBit w (p.getD i n) (p.getD j n)) := by
  unfold isAutWord at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨hlen, hlt⟩, hedge⟩
  refine ⟨hlen, hlt, ?_, ?_⟩
  · intro i hi j hj hij
    rcases (hedge i hi j hj).1 with heq | hne
    · exact absurd heq hij
    · exact hne
  · intro i hi j hj
    exact (hedge i hi j hj).2

private lemma applyPermV_inj {kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind)
    (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) :
    ∀ x y : Nat, x < 24 → y < 24 → applyPermV kind p x = applyPermV kind p y → x = y := by
  subst hn
  rcases isAutWord_props hp with ⟨hlen, hlt, hinj, _⟩
  intro x y hx hy hxy
  unfold applyPermV at hxy
  rcases hk with rfl | rfl | rfl
  · have hk00 : (0 == 0) = true := rfl
    have hk01 : (0 == 1) = false := rfl
    have hk02 : (0 == 2) = false := rfl
    simp only [sizeForKind, hk00, ↓reduceIte] at hlen hlt hinj
    simp only [hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hxy
    split_ifs at hxy with hxM hyM hyM'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxM hyM
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hxy
      have := hinj (x - 2) (by omega) (y - 2) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      by_cases he : x - 2 = y - 2; · omega
      · exact absurd (by omega) (this he)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxM hyM
      have := hlt (x - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxM hyM'
      have := hlt (y - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · exact hxy
  · have hk0 : (1 == 0) = false := rfl
    have hk1 : (1 == 1) = true := rfl
    have hk12 : (1 == 2) = false := rfl
    simp only [sizeForKind, hk0, Bool.false_eq_true, ↓reduceIte] at hlen hlt hinj
    simp only [hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hxy
    split_ifs at hxy with hxA hyA hyA'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxA hyA
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hxy
      have := hinj (x - 10) (by omega) (y - 10) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      by_cases he : x - 10 = y - 10; · omega
      · exact absurd (by omega) (this he)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxA hyA
      have := hlt (x - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxA hyA'
      have := hlt (y - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · exact hxy
  · have hk0 : (2 == 0) = false := rfl
    have hk1 : (2 == 1) = false := rfl
    have hk2 : (2 == 2) = true := rfl
    simp only [sizeForKind, hk0, Bool.false_eq_true, ↓reduceIte] at hlen hlt hinj
    simp only [hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hxy
    split_ifs at hxy with hxB hyB hyB'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxB hyB
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hxy
      have := hinj (x - 17) (by omega) (y - 17) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      by_cases he : x - 17 = y - 17; · omega
      · exact absurd (by omega) (this he)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxB hyB
      have := hlt (x - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hxB hyB'
      have := hlt (y - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this hxy; omega
    · exact hxy

private noncomputable def permOfSpec (kind n w : Nat) (p : List Nat) (hp : isAutWord n w p = true)
    (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) : Equiv.Perm (Fin 24) :=
  let hlt := (isAutWord_props hp).2.1
  let f : Fin 24 → Fin 24 := fun x => ⟨applyPermV kind p x.val, applyPermV_lt24 hn hlt x.isLt⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y h => Fin.ext (applyPermV_inj hp hn hk x.val y.val x.isLt y.isLt (congrArg Fin.val h)), rfl⟩
  Equiv.ofBijective f hbij

private lemma permOfSpec_apply {kind n w : Nat} {p : List Nat} (hp : isAutWord n w p = true)
    (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) (x : Nat) (hx : x < 24) :
    (permOfSpec kind n w p hp hn hk ⟨x, hx⟩).val = applyPermV kind p x := rfl

private lemma permOfSpec_OK {aw bw kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind) (hw : w = wordForKind aw bw kind)
    (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) :
    PermOK aw bw (permOfSpec kind n w p hp hn hk) := by
  subst hn hw
  rcases isAutWord_props hp with ⟨hlen, hlt, _, hedge⟩
  have hval : ∀ x : Fin 24, (permOfSpec kind (sizeForKind kind) (wordForKind aw bw kind) p hp rfl hk x).val = applyPermV kind p x.val := fun _ => rfl
  rcases hk with rfl | rfl | rfl
  · have hk00 : (0 == 0) = true := rfl
    have hk01 : (0 == 1) = false := rfl
    have hk02 : (0 == 2) = false := rfl
    simp only [sizeForKind, wordForKind, hk00, ↓reduceIte] at hlen hlt hedge
    refine ⟨Fin.ext (by rw [hval]; simp [applyPermV]), Fin.ext (by rw [hval]; simp [applyPermV]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [hx]), List.getD_eq_getElem _ _ (by omega)]
      have := hlt (x.val - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
    · intro x hx; rw [hval]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro i j
      have hi8 := i.isLt; have hj8 := j.isLt
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp; omega), if_pos (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have he := hedge i.val i.isLt j.val j.isLt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact he
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
  · have hk0 : (1 == 0) = false := rfl
    have hk1 : (1 == 1) = true := rfl
    have hk12 : (1 == 2) = false := rfl
    simp only [sizeForKind, wordForKind, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hlen hlt hedge
    refine ⟨Fin.ext (by rw [hval]; simp [applyPermV]), Fin.ext (by rw [hval]; simp [applyPermV]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [hx]), List.getD_eq_getElem _ _ (by omega)]
      have := hlt (x.val - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro i j
      have hi8 := i.isLt; have hj8 := j.isLt
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp; omega), if_pos (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have he := hedge i.val i.isLt j.val j.isLt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact he
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; try omega), if_neg (by simp; try omega)]; try simp only [Nat.add_sub_cancel_left]
  · have hk0 : (2 == 0) = false := rfl
    have hk1 : (2 == 1) = false := rfl
    have hk2 : (2 == 2) = true := rfl
    simp only [sizeForKind, wordForKind, hk0, hk1, Bool.false_eq_true, ↓reduceIte] at hlen hlt hedge
    refine ⟨Fin.ext (by rw [hval]; simp [applyPermV]), Fin.ext (by rw [hval]; simp [applyPermV]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega)]; exact hx
    · intro x hx; rw [hval]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp [hx]), List.getD_eq_getElem _ _ (by omega)]
      have := hlt (x.val - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
    · intro i j
      have hi8 := i.isLt; have hj8 := j.isLt
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]; try simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hi7 := i.isLt; have hj7 := j.isLt
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := by simp [vertex]; omega
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := by simp [vertex]; omega
      rw [hval, hval, hv1, hv2]
      simp only [applyPermV, hk0, hk1, hk2, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by simp; omega), if_pos (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have he := hedge i.val i.isLt j.val j.isLt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
      exact he

-- Scoring & lex-min orbit selection
private def scoreFromPerm (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | pr :: rest =>
    scoreFromPerm G σ (2 * acc + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) rest

private lemma scoreFromPerm_strict_mono {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {σ1 σ2 : Equiv.Perm (Fin 24)} :
    ∀ (xs : List (Nat × Nat)) {a1 a2 : Nat}, a2 < a1 →
      scoreFromPerm G σ2 a2 xs < scoreFromPerm G σ1 a1 xs
  | [], _, _, h => h
  | _ :: xs, _, _, h => scoreFromPerm_strict_mono xs (by split_ifs <;> omega)

private theorem exists_lexmin_orbit {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) :
    ∃ σ0 : Equiv.Perm (Fin 24), PermOK aw bw σ0 ∧
      ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
        scoreFromPerm G σ0 0 freeEdgesSym ≤ scoreFromPerm G (σ0 * τ) 0 freeEdgesSym := by
  classical
  let S : Finset (Equiv.Perm (Fin 24)) := univ.filter (fun σ => PermOK aw bw σ)
  have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, PermOK_one aw bw⟩⟩
  obtain ⟨σ0, hσ0_mem, hσ0_min⟩ := Finset.exists_min_image S (fun σ => scoreFromPerm G σ 0 freeEdgesSym) hne
  have hσ0_ok : PermOK aw bw σ0 := (Finset.mem_filter.mp hσ0_mem).2
  refine ⟨σ0, hσ0_ok, fun τ hτ => ?_⟩
  exact hσ0_min (σ0 * τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, PermOK_comp hσ0_ok hτ⟩)

private lemma freeEdgesSym_ok :
    ∀ pr ∈ freeEdgesSym, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true := by
  decide +kernel

private lemma ev_inj_free {u1 v1 u2 v2 : Nat} (hu1 : u1 < 24) (hv1 : v1 < 24) (hf1 : isFreePair u1 v1 = true)
    (hu2 : u2 < 24) (hv2 : v2 < 24) (hf2 : isFreePair u2 v2 = true) (heq : ev u1 v1 = ev u2 v2) :
    (min u1 v1 = min u2 v2 ∧ max u1 v1 = max u2 v2) := by
  have h1 := ev_spec ⟨u1, hu1⟩ ⟨v1, hv1⟩ hf1
  have h2 := ev_spec ⟨u2, hu2⟩ ⟨v2, hv2⟩ hf2
  rw [heq] at h1
  exact Prod.ext_iff.mp (Option.some.inj (h1.symm.trans h2))

private lemma adj_of_ev_eq {G : SimpleGraph (Fin 24)} {u1 v1 u2 v2 : Nat}
    (hu1 : u1 < 24) (hv1 : v1 < 24) (hf1 : isFreePair u1 v1 = true)
    (hu2 : u2 < 24) (hv2 : v2 < 24) (hf2 : isFreePair u2 v2 = true) (heq : ev u1 v1 = ev u2 v2) :
    G.Adj (vertex u1) (vertex v1) ↔ G.Adj (vertex u2) (vertex v2) := by
  obtain ⟨hm, hM⟩ := ev_inj_free hu1 hv1 hf1 hu2 hv2 hf2 heq
  have hpair : ∀ x y : Nat, G.Adj (vertex x) (vertex y) ↔ G.Adj (vertex (min x y)) (vertex (max x y)) := by
    intro x y; by_cases hxy : x ≤ y
    · simp [min_eq_left hxy, max_eq_right hxy]
    · simp [min_eq_right (by omega : y ≤ x), max_eq_left (by omega : y ≤ x), G.adj_comm]
  rw [hpair u1 v1, hpair u2 v2, hm, hM]

private lemma applyPermV_free {kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2)
    {x y : Nat} (hx : x < 24) (hy : y < 24) (hf : isFreePair x y = true) :
    applyPermV kind p x < 24 ∧ applyPermV kind p y < 24 ∧ isFreePair (applyPermV kind p x) (applyPermV kind p y) = true := by
  rcases isAutWord_props hp with ⟨hlen, hlt, _, _⟩
  refine ⟨applyPermV_lt24 hn hlt hx, applyPermV_lt24 hn hlt hy, ?_⟩
  have hblk : ∀ z < 24,
      (z = 0 → applyPermV kind p z = 0) ∧
      (z = 1 → applyPermV kind p z = 1) ∧
      ((2 ≤ z ∧ z < 10) → 2 ≤ applyPermV kind p z ∧ applyPermV kind p z < 10) ∧
      ((10 ≤ z ∧ z < 17) → 10 ≤ applyPermV kind p z ∧ applyPermV kind p z < 17) ∧
      ((17 ≤ z ∧ z < 24) → 17 ≤ applyPermV kind p z ∧ applyPermV kind p z < 24) := by
    intro z hz
    rcases hk with rfl | rfl | rfl <;> simp [sizeForKind] at hn <;> subst hn
    · have hk00 : (0 == 0) = true := rfl; have hk01 : (0 == 1) = false := rfl; have hk02 : (0 == 2) = false := rfl
      simp only [applyPermV, hk00, hk01, hk02, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, ?_, ?_, ?_⟩
      · intro h; rw [if_pos (by simp [h]), List.getD_eq_getElem _ _ (by omega)]
        have := hlt (z - 2) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_neg (by simp; omega)]; exact h
    · have hk10 : (1 == 0) = false := rfl; have hk11 : (1 == 1) = true := rfl; have hk12 : (1 == 2) = false := rfl
      simp only [applyPermV, hk10, hk11, hk12, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, ?_, ?_, ?_⟩
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_pos (by simp [h]), List.getD_eq_getElem _ _ (by omega)]
        have := hlt (z - 10) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
      · intro h; rw [if_neg (by simp; omega)]; exact h
    · have hk20 : (2 == 0) = false := rfl; have hk21 : (2 == 1) = false := rfl; have hk22 : (2 == 2) = true := rfl
      simp only [applyPermV, hk20, hk21, hk22, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, ?_, ?_, ?_⟩
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_neg (by simp; omega)]; exact h
      · intro h; rw [if_pos (by simp [h]), List.getD_eq_getElem _ _ (by omega)]
        have := hlt (z - 17) (by omega); rw [List.getD_eq_getElem _ _ (by omega)] at this; omega
  unfold isFreePair at hf ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf ⊢
  have hx0 := hblk x hx; have hy0 := hblk y hy
  rcases hf with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · by_cases hxy : x ≤ y
    · have hm := Nat.min_eq_left hxy; have hM := Nat.max_eq_right hxy; rw [hm] at h1; rw [hM] at h2 h3
      have ax := hx0.2.1 h1; have ay := hy0.2.2.1 ⟨h2, h3⟩
      left; left; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]; omega
    · have hm := Nat.min_eq_right (by omega : y ≤ x); have hM := Nat.max_eq_left (by omega : y ≤ x); rw [hm] at h1; rw [hM] at h2 h3
      have ay := hy0.2.1 h1; have ax := hx0.2.2.1 ⟨h2, h3⟩
      left; left; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega
  · by_cases hxy : x ≤ y
    · have hm := Nat.min_eq_left hxy; have hM := Nat.max_eq_right hxy; rw [hm] at h1 h2; rw [hM] at h3 h4
      have ax : 1 ≤ applyPermV kind p x ∧ applyPermV kind p x < 10 := by
        by_cases hx1 : x = 1; · rw [hx0.2.1 hx1]; omega
        · have := hx0.2.2.1 ⟨by omega, h2⟩; omega
      have ay : 10 ≤ applyPermV kind p y ∧ applyPermV kind p y < 24 := by
        by_cases hy17 : y < 17; · have := hy0.2.2.2.1 ⟨h3, hy17⟩; omega
        · have := hy0.2.2.2.2 ⟨by omega, h4⟩; omega
      left; right; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]; omega
    · have hm := Nat.min_eq_right (by omega : y ≤ x); have hM := Nat.max_eq_left (by omega : y ≤ x); rw [hm] at h1 h2; rw [hM] at h3 h4
      have ay : 1 ≤ applyPermV kind p y ∧ applyPermV kind p y < 10 := by
        by_cases hy1 : y = 1; · rw [hy0.2.1 hy1]; omega
        · have := hy0.2.2.1 ⟨by omega, h2⟩; omega
      have ax : 10 ≤ applyPermV kind p x ∧ applyPermV kind p x < 24 := by
        by_cases hx17 : x < 17; · have := hx0.2.2.2.1 ⟨h3, hx17⟩; omega
        · have := hx0.2.2.2.2 ⟨by omega, h4⟩; omega
      left; right; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega
  · by_cases hxy : x ≤ y
    · have hm := Nat.min_eq_left hxy; have hM := Nat.max_eq_right hxy; rw [hm] at h1 h2; rw [hM] at h3 h4
      have ax := hx0.2.2.2.1 ⟨h1, h2⟩; have ay := hy0.2.2.2.2 ⟨h3, h4⟩
      right; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]; omega
    · have hm := Nat.min_eq_right (by omega : y ≤ x); have hM := Nat.max_eq_left (by omega : y ≤ x); rw [hm] at h1 h2; rw [hM] at h3 h4
      have ay := hy0.2.2.2.1 ⟨h1, h2⟩; have ax := hx0.2.2.2.2 ⟨h3, h4⟩
      right; rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; omega

private def takePairsAux (kind : Nat) (perm : List Nat) (dLim : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | acc, [] => acc
  | acc, pr :: rest =>
    if acc.length ≥ dLim then acc
    else
      let u := ev pr.1 pr.2
      let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
      if u != v then takePairsAux kind perm dLim (acc ++ [(u, v)]) rest
      else takePairsAux kind perm dLim acc rest

private lemma takePairs_eq_aux (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) :
    takePairs kind perm freeEdges dLim = takePairsAux kind perm dLim [] freeEdges := by
  unfold takePairs
  have hgen : ∀ (xs acc : List (Nat × Nat)),
      xs.foldl (fun acc pr =>
        if acc.length ≥ dLim then acc
        else
          let u := ev pr.1 pr.2
          let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
          if u != v then acc ++ [(u, v)] else acc) acc = takePairsAux kind perm dLim acc xs := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons pr rest ih =>
      intro acc
      rw [List.foldl_cons]
      conv_rhs => unfold takePairsAux
      by_cases hlen : acc.length ≥ dLim
      · rw [if_pos hlen, if_pos hlen]
        clear ih
        induction rest generalizing acc with
        | nil => rfl
        | cons _ _ ih2 => rw [List.foldl_cons, if_pos hlen]; exact ih2 acc hlen
      · rw [if_neg hlen, if_neg hlen]; dsimp only
        by_cases huv : (ev pr.1 pr.2 != ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) = true
        · rw [if_pos huv, if_pos huv]; exact ih _
        · rw [if_neg huv, if_neg huv]; exact ih _
  exact hgen freeEdges []

private lemma takePairsAux_lt183 {kind n w : Nat} {perm : List Nat}
    (hp : isAutWord n w perm = true) (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2)
    (dLim : Nat) :
    ∀ (xs acc : List (Nat × Nat)),
      (∀ pr ∈ xs, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true) →
      (∀ q ∈ acc, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2) →
      ∀ q ∈ takePairsAux kind perm dLim acc xs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2
  | [], acc, _, hacc, q, hq => hacc q hq
  | pr :: rest, acc, hxs, hacc, q, hq => by
    unfold takePairsAux at hq
    by_cases hlen : acc.length ≥ dLim
    · rw [if_pos hlen] at hq; exact hacc q hq
    · rw [if_neg hlen] at hq
      dsimp only at hq
      by_cases huv : (ev pr.1 pr.2 != ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) = true
      · rw [if_pos huv] at hq
        have hpr := hxs pr List.mem_cons_self
        have hap := applyPermV_free hp hn hk hpr.1 hpr.2.1 hpr.2.2
        have h1 : ev pr.1 pr.2 < 183 := ev_lt ⟨pr.1, hpr.1⟩ ⟨pr.2, hpr.2.1⟩ hpr.2.2
        have h2 : ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) < 183 :=
          ev_lt ⟨_, hap.1⟩ ⟨_, hap.2.1⟩ hap.2.2
        have hne : ev pr.1 pr.2 ≠ ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) := bne_iff_ne.mp huv
        refine takePairsAux_lt183 hp hn hk dLim rest (acc ++ [(ev pr.1 pr.2, ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2))])
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ q hq
        intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hacc y hy
        · exact ⟨h1, h2, hne⟩
      · rw [if_neg huv] at hq
        exact takePairsAux_lt183 hp hn hk dLim rest acc (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hacc q hq

private lemma takePairsAux_lex {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {kind n w : Nat} {perm : List Nat}
    (hp : isAutWord n w perm = true) (hn : n = sizeForKind kind) (hk : kind = 0 ∨ kind = 1 ∨ kind = 2)
    {σ : Equiv.Perm (Fin 24)}
    (hσ : ∀ x : Nat, (hx : x < 24) → σ (vertex x) = vertex (applyPermV kind perm x))
    {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v) (dLim : Nat) :
    ∀ (xs acc : List (Nat × Nat)) (accS : Nat),
      (∀ pr ∈ xs, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true) →
      ((∀ q ∈ acc, a q.1 = a q.2) → scoreFromPerm G 1 accS xs ≤ scoreFromPerm G σ accS xs) →
      (∀ t < acc.length, (∀ j < t, a acc[j]!.1 = a acc[j]!.2) → ¬ (a acc[t]!.1 = true ∧ a acc[t]!.2 = false)) →
      ∀ t < (takePairsAux kind perm dLim acc xs).length,
        (∀ j < t, a (takePairsAux kind perm dLim acc xs)[j]!.1 = a (takePairsAux kind perm dLim acc xs)[j]!.2) →
        ¬ (a (takePairsAux kind perm dLim acc xs)[t]!.1 = true ∧ a (takePairsAux kind perm dLim acc xs)[t]!.2 = false)
  | [], acc, _, _, _, hacc, t, ht, hpj => hacc t ht hpj
  | pr :: rest, acc, accS, hxs, hsc, hacc, t, ht, hpj => by
    unfold takePairsAux at ht hpj ⊢
    have hpr := hxs pr List.mem_cons_self
    have hap := applyPermV_free hp hn hk hpr.1 hpr.2.1 hpr.2.2
    have h1 : ev pr.1 pr.2 < 183 := ev_lt ⟨pr.1, hpr.1⟩ ⟨pr.2, hpr.2.1⟩ hpr.2.2
    have h2 : ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) < 183 :=
      ev_lt ⟨_, hap.1⟩ ⟨_, hap.2.1⟩ hap.2.2
    have hau : a (ev pr.1 pr.2) = decide (G.Adj (vertex pr.1) (vertex pr.2)) :=
      (ha _ h1).trans (assignment0_ev G hpr.1 hpr.2.1 hpr.2.2)
    have hav : a (ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) =
        decide (G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))) := by
      rw [ha _ h2, assignment0_ev G hap.1 hap.2.1 hap.2.2, hσ pr.1 hpr.1, hσ pr.2 hpr.2.1]
    by_cases hlen : acc.length ≥ dLim
    · rw [if_pos hlen] at ht hpj ⊢
      exact hacc t ht hpj
    · rw [if_neg hlen] at ht hpj ⊢
      dsimp only at ht hpj ⊢
      by_cases huv : (ev pr.1 pr.2 != ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)) = true
      · rw [if_pos huv] at ht hpj ⊢
        let q := (ev pr.1 pr.2, ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2))
        have hacc' : ∀ t' < (acc ++ [q]).length,
            (∀ j < t', a (acc ++ [q])[j]!.1 = a (acc ++ [q])[j]!.2) →
            ¬ (a (acc ++ [q])[t']!.1 = true ∧ a (acc ++ [q])[t']!.2 = false) := by
          intro t' ht' hj' ⟨hpt1, hpt2⟩
          simp only [List.length_append, List.length_singleton] at ht'
          by_cases hlt : t' < acc.length
          · have hj'' : ∀ j < t', a acc[j]!.1 = a acc[j]!.2 := by
              intro j hj
              have heq := hj' j hj
              simp only [getElem!_pos (acc ++ [q]) j (by simp; omega), List.getElem_append_left (by omega : j < acc.length)] at heq
              simpa only [getElem!_pos acc j (by omega)] using heq
            simp only [getElem!_pos (acc ++ [q]) t' (by simp; omega), List.getElem_append_left hlt] at hpt1 hpt2
            have hpt1' : a acc[t']!.1 = true := by simpa only [getElem!_pos acc t' hlt] using hpt1
            have hpt2' : a acc[t']!.2 = false := by simpa only [getElem!_pos acc t' hlt] using hpt2
            exact hacc t' hlt hj'' ⟨hpt1', hpt2'⟩
          · have heqt : t' = acc.length := by omega
            subst heqt
            have hall : ∀ r ∈ acc, a r.1 = a r.2 := by
              intro r hr
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
              have heq := hj' j hj
              simp only [getElem!_pos (acc ++ [q]) j (by simp; omega), List.getElem_append_left hj] at heq
              exact heq
            have hsc0 := hsc hall
            unfold scoreFromPerm at hsc0
            simp only [getElem!_pos (acc ++ [q]) acc.length (by simp), List.getElem_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem_singleton] at hpt1 hpt2
            have hG1 : G.Adj (vertex pr.1) (vertex pr.2) := by
              have : decide (G.Adj (vertex pr.1) (vertex pr.2)) = true := hau ▸ hpt1
              exact decide_eq_true_eq.mp this
            have hG2 : ¬ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
              intro h
              have : decide (G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))) = true := decide_eq_true h
              rw [← hav, hpt2] at this; cases this
            have h1eq : (1 : Equiv.Perm (Fin 24)) (vertex pr.1) = vertex pr.1 := rfl
            have h2eq : (1 : Equiv.Perm (Fin 24)) (vertex pr.2) = vertex pr.2 := rfl
            simp only [h1eq, h2eq, if_pos hG1, if_neg hG2] at hsc0
            have hltS := scoreFromPerm_strict_mono rest (G := G) (σ1 := (1 : Equiv.Perm (Fin 24))) (σ2 := σ) (by omega : 2 * accS + 0 < 2 * accS + 1)
            omega
        refine takePairsAux_lex hp hn hk hσ ha dLim rest (acc ++ [q])
          (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0)
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ hacc' t ht hpj
        intro hall'
        have hall : ∀ r ∈ acc, a r.1 = a r.2 := fun r hr => hall' r (List.mem_append_left _ hr)
        have hqeq : a q.1 = a q.2 := hall' q (List.mem_append_right _ List.mem_cons_self)
        have hsc0 := hsc hall
        unfold scoreFromPerm at hsc0
        have hiff : G.Adj (vertex pr.1) (vertex pr.2) ↔ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
          rw [← decide_eq_true_eq (p := G.Adj (vertex pr.1) (vertex pr.2)),
              ← decide_eq_true_eq (p := G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))), ← hau, ← hav, hqeq]
        have hbit : (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) =
            (if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) := by
          by_cases hG : G.Adj (vertex pr.1) (vertex pr.2)
          · simp [hG, hiff.mp hG]
          · simp [hG, mt hiff.mpr hG]
        change scoreFromPerm G 1 (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) rest ≤
            scoreFromPerm G σ (2 * accS + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) rest at hsc0
        rw [hbit] at hsc0
        exact hsc0
      · rw [if_neg huv] at ht hpj ⊢
        refine takePairsAux_lex hp hn hk hσ ha dLim rest acc
          (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0)
          (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ hacc t ht hpj
        intro hall
        have hsc0 := hsc hall
        unfold scoreFromPerm at hsc0
        have hev_eq : ev pr.1 pr.2 = ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) := by
          by_contra hne; exact huv (bne_iff_ne.mpr hne)
        have hiff1 := adj_of_ev_eq (G := G) hpr.1 hpr.2.1 hpr.2.2 hap.1 hap.2.1 hap.2.2 hev_eq
        have hiff : G.Adj (vertex pr.1) (vertex pr.2) ↔ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
          rw [hσ pr.1 hpr.1, hσ pr.2 hpr.2.1]; exact hiff1
        have hbit : (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) =
            (if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) := by
          by_cases hG : G.Adj (vertex pr.1) (vertex pr.2)
          · simp [hG, hiff.mp hG]
          · simp [hG, mt hiff.mpr hG]
        change scoreFromPerm G 1 (2 * accS + if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) rest ≤
            scoreFromPerm G σ (2 * accS + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) rest at hsc0
        rw [hbit] at hsc0
        exact hsc0

private lemma symSpecClauses_eq_go (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim nv : Nat) :
    symSpecClauses kind perm freeEdges dLim nv =
      symSpecGo (takePairs kind perm freeEdges dLim) none nv [] := rfl

private def symSpecAssignGo (a : Nat → Bool) : List (Nat × Nat) → Option Nat → Nat → (Nat → Bool) × Nat
  | [], _, nv => (a, nv)
  | (_, _) :: [], _, nv => (a, nv)
  | (u, v) :: r :: rs, prev, nv =>
    let e := nv
    let pval := match prev with | none => true | some p => a p
    let a' := fun x => if x == e then pval && (a u == a v) else a x
    symSpecAssignGo a' (r :: rs) (some e) (nv + 1)

private lemma symSpecAssignGo_preserves :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (a : Nat → Bool),
      nv ≤ (symSpecAssignGo a ps prev nv).2 ∧
      (∀ x < nv, (symSpecAssignGo a ps prev nv).1 x = a x)
  | [], _, nv, a => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (_, _) :: [], _, nv, a => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (u, v) :: r :: rs, prev, nv, a => by
    unfold symSpecAssignGo
    set a' := fun x => if x == nv then (match prev with | none => true | some p => a p) && (a u == a v) else a x
    have ih := symSpecAssignGo_preserves (r :: rs) (some nv) (nv + 1) a'
    refine ⟨Nat.le_trans (Nat.le_succ nv) ih.1, fun x hx => ?_⟩
    rw [ih.2 x (by omega)]
    simp [a', Nat.ne_of_lt hx]

private lemma symSpecGo_nv_eq :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (acc : List (Nat × Nat)) (a : Nat → Bool),
      (symSpecGo ps prev nv acc).2 = (symSpecAssignGo a ps prev nv).2
  | [], _, nv, _, _ => rfl
  | (_, _) :: [], _, nv, _, _ => rfl
  | (u, v) :: r :: rs, prev, nv, acc, a => symSpecGo_nv_eq (r :: rs) (some nv) (nv + 1) _ _

private def LexOK (a : Nat → Bool) (ps : List (Nat × Nat)) : Prop :=
  ∀ t < ps.length, (∀ j < t, a ps[j]!.1 = a ps[j]!.2) → ¬ (a ps[t]!.1 = true ∧ a ps[t]!.2 = false)

private lemma LexOK_tail {a a' : Nat → Bool} {u v : Nat} {rs : List (Nat × Nat)} {nv : Nat}
    (hu : u < nv) (hv : v < nv) (hrs : ∀ q ∈ rs, q.1 < nv ∧ q.2 < nv)
    (heq : ∀ x < nv, a' x = a x) (huv : a u = a v)
    (hlex : LexOK a ((u, v) :: rs)) : LexOK a' rs := by
  intro t ht hj hbad
  have ht' : t + 1 < ((u, v) :: rs).length := by simp; omega
  have hj' : ∀ j < t + 1, a ((u, v) :: rs)[j]!.1 = a ((u, v) :: rs)[j]!.2 := by
    intro j hj1
    cases j with
    | zero => simpa using huv
    | succ k =>
      have hk : k < t := by omega
      have hmem := hrs rs[k] (List.getElem_mem (by omega : k < rs.length))
      have he := hj k hk
      simp only [getElem!_pos rs k (by omega)] at he
      simpa only [getElem!_pos ((u, v) :: rs) (k + 1) (by simp; omega), List.getElem_cons_succ,
        heq _ hmem.1, heq _ hmem.2] using he
  have hmemt := hrs rs[t] (List.getElem_mem ht)
  have hbad' : a ((u, v) :: rs)[t + 1]!.1 = true ∧ a ((u, v) :: rs)[t + 1]!.2 = false := by
    simp only [getElem!_pos rs t ht] at hbad
    simpa only [getElem!_pos ((u, v) :: rs) (t + 1) (by simp; omega), List.getElem_cons_succ,
      heq _ hmemt.1, heq _ hmemt.2] using hbad
  exact hlex (t + 1) ht' hj' hbad'

private lemma validCl_of_agree {a b : Nat → Bool} {n : Nat} (hab : ∀ x < n, b x = a x)
    {c : Nat × Nat} (hbc : ∀ w, c.1.testBit w = true → w < n) (hbd : ∀ w, c.2.testBit w = true → w < n)
    (hv : validCl a c) : validCl b c := by
  refine ⟨hv.1, ?_⟩
  rcases hv.2 with ⟨w, ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩⟩
  · exact ⟨w, Or.inl ⟨hw1, (hab w (hbc w hw1)).trans hw2⟩⟩
  · exact ⟨w, Or.inr ⟨hw1, (hab w (hbd w hw1)).trans hw2⟩⟩

private lemma testBit_eq_or_lt {w v x : Nat} (hx : (w ||| (1 <<< v)).testBit x = true) :
    w.testBit x = true ∨ x = v := by
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq] at hx
  rcases hx with h | rfl
  · exact Or.inl h
  · exact Or.inr rfl

private lemma symSpecGo_sound :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (acc : List (Nat × Nat)) (a : Nat → Bool),
      183 ≤ nv →
      (∀ q ∈ ps, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2) →
      (match prev with | none => LexOK a ps | some p => 183 ≤ p ∧ p < nv ∧ (a p = true → LexOK a ps)) →
      (∀ c ∈ acc, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv) →
      (∀ c ∈ acc, validCl a c) →
      (∀ c ∈ (symSpecGo ps prev nv acc).1,
        ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < (symSpecAssignGo a ps prev nv).2) ∧
      (∀ c ∈ (symSpecGo ps prev nv acc).1, validCl (symSpecAssignGo a ps prev nv).1 c)
  | [], prev, nv, acc, a, _, _, _, hbd, hacc => by
    unfold symSpecGo symSpecAssignGo
    refine ⟨fun c hc w hw => hbd c (List.mem_reverse.mp hc) w hw,
            fun c hc => hacc c (List.mem_reverse.mp hc)⟩
  | (u, v) :: [], prev, nv, acc, a, h183, hps, hinv, hbd, hacc => by
    unfold symSpecGo symSpecAssignGo
    have huv := hps (u, v) List.mem_cons_self
    set pneg := match prev with | none => 0 | some p => 1 <<< p
    set c0 := (1 <<< v, pneg ||| (1 <<< u))
    have hpneg_v : (1 <<< v) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.1; omega)
    have hc0_disj : c0.1 &&& c0.2 = 0 :=
      land_bit_lor hpneg_v (land_shift_zero_of_ne huv.2.2.symm)
    have hprev_lt : ∀ w, pneg.testBit w = true → w < nv := by
      cases prev with
      | none => simp [pneg]
      | some p => intro w hw; simp only [pneg, testBit_one_shiftLeft, decide_eq_true_eq] at hw; subst hw; exact hinv.2.1
    have hc0_bd : ∀ w, (c0.1.testBit w = true ∨ c0.2.testBit w = true) → w < nv := by
      intro w hw; rcases hw with h1 | h2
      · simp only [c0, testBit_one_shiftLeft, decide_eq_true_eq] at h1; subst h1; omega
      · rcases testBit_eq_or_lt h2 with hp | rfl
        · exact hprev_lt w hp
        · omega
    have hc0_val : validCl a c0 := by
      refine ⟨hc0_disj, ?_⟩
      rcases prev with _ | p
      · have hlex : ¬ (a u = true ∧ a v = false) := by
          simpa [LexOK] using hinv 0 (by simp) (fun j hj => by omega)
        by_cases hau : a u = true
        · have hav : a v = true := by cases h : a v <;> first | rfl | exact absurd ⟨hau, h⟩ hlex
          exact ⟨v, Or.inl ⟨by simp [c0], hav⟩⟩
        · exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or], Bool.eq_false_iff.mpr hau⟩⟩
      · by_cases hpr : a p = true
        · have hlex : ¬ (a u = true ∧ a v = false) := by
            simpa [LexOK] using hinv.2.2 hpr 0 (by simp) (fun j hj => by omega)
          by_cases hau : a u = true
          · have hav : a v = true := by cases h : a v <;> first | rfl | exact absurd ⟨hau, h⟩ hlex
            exact ⟨v, Or.inl ⟨by simp [c0], hav⟩⟩
          · exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or], Bool.eq_false_iff.mpr hau⟩⟩
        · exact ⟨p, Or.inr ⟨by simp [c0, pneg, Nat.testBit_or], Bool.eq_false_iff.mpr hpr⟩⟩
    refine ⟨fun c hc w hw => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.mp (List.mem_reverse.mp hc) with rfl | hc'
      · exact hc0_bd w hw
      · exact hbd c hc' w hw
    · rcases List.mem_cons.mp (List.mem_reverse.mp hc) with rfl | hc'
      · exact hc0_val
      · exact hacc c hc'
  | (u, v) :: r :: rs, prev, nv, acc, a, h183, hps, hinv, hbd, hacc => by
    unfold symSpecGo symSpecAssignGo
    have huv := hps (u, v) List.mem_cons_self
    have hrs183 : ∀ q ∈ r :: rs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2 := fun q hq =>
      hps q (List.mem_cons_of_mem _ hq)
    have hrs : ∀ q ∈ r :: rs, q.1 < nv ∧ q.2 < nv := fun q hq =>
      let hq' := hrs183 q hq; ⟨by omega, by omega⟩
    set pval := match prev with | none => true | some p => a p
    set e := nv
    set a' := fun x => if x == e then pval && (a u == a v) else a x
    have ha'_lt : ∀ x < nv, a' x = a x := fun x hx => by simp [a', e, Nat.ne_of_lt hx]
    have ha'_e : a' e = (pval && (a u == a v)) := by simp [a']
    have hprev_lt : ∀ w, (match prev with | none => 0 | some p => 1 <<< p).testBit w = true → w < nv := by
      cases prev with
      | none => simp
      | some p => intro w hw; simp only [testBit_one_shiftLeft, decide_eq_true_eq] at hw; subst hw; exact hinv.2.1
    set pneg := match prev with | none => 0 | some p => 1 <<< p
    set c0 := (1 <<< v, pneg ||| (1 <<< u))
    set c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
    set c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
    have hlex_step : pval = true → LexOK a ((u, v) :: r :: rs) := by
      intro hp
      cases prev with
      | none => exact hinv
      | some p => exact hinv.2.2 hp
    have hpneg_v : (1 <<< v) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.1; omega)
    have hpneg_u : (1 <<< u) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.1; omega)
    have hpneg_e : (1 <<< e) &&& pneg = 0 := by
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (by have := hinv.2.1; omega)
    have hc0_disj : c0.1 &&& c0.2 = 0 :=
      land_bit_lor hpneg_v (land_shift_zero_of_ne huv.2.2.symm)
    have hc1_disj : c1.1 &&& c1.2 = 0 :=
      land_bit_lor (land_bit_lor hpneg_e (land_shift_zero_of_ne (by omega))) (land_shift_zero_of_ne (by omega))
    have hc2_disj : c2.1 &&& c2.2 = 0 :=
      land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e
    have hc0_val : validCl a' c0 := by
      refine ⟨hc0_disj, ?_⟩
      by_cases hp : pval = true
      · by_cases hau : a u = true
        · have hav : a v = true := by
            cases hv : a v
            · exact absurd ⟨hau, hv⟩ (hlex_step hp 0 (by simp) (fun j hj => by omega))
            · rfl
          exact ⟨v, Or.inl ⟨by simp [c0, testBit_one_shiftLeft], (ha'_lt v (by omega)).trans hav⟩⟩
        · exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt u (by omega)).trans (Bool.eq_false_iff.mpr hau)⟩⟩
      · cases prev with
        | none => simp [pval] at hp
        | some p => exact ⟨p, Or.inr ⟨by simp [c0, pneg, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt p hinv.2.1).trans (Bool.eq_false_iff.mpr hp)⟩⟩
    have hc1_val : validCl a' c1 := by
      refine ⟨hc1_disj, ?_⟩
      by_cases hp : pval = true
      · by_cases hau : a u = true
        · by_cases hav : a v = true
          · refine ⟨e, Or.inl ⟨by simp [c1, testBit_one_shiftLeft], ?_⟩⟩
            rw [ha'_e]; simp [pval, hp, hau, hav]
          · exact ⟨v, Or.inr ⟨by simp [c1, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt v (by omega)).trans (Bool.eq_false_iff.mpr hav)⟩⟩
        · exact ⟨u, Or.inr ⟨by simp [c1, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt u (by omega)).trans (Bool.eq_false_iff.mpr hau)⟩⟩
      · cases prev with
        | none => simp [pval] at hp
        | some p => exact ⟨p, Or.inr ⟨by simp [c1, pneg, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt p hinv.2.1).trans (Bool.eq_false_iff.mpr hp)⟩⟩
    have hc2_val : validCl a' c2 := by
      refine ⟨hc2_disj, ?_⟩
      by_cases hp : pval = true
      · by_cases hau : a u = false
        · by_cases hav : a v = false
          · refine ⟨e, Or.inl ⟨by simp [c2, Nat.testBit_or, testBit_one_shiftLeft], ?_⟩⟩
            rw [ha'_e]; simp [pval, hp, hau, hav]
          · have havT : a v = true := Bool.eq_true_of_not_eq_false hav
            exact ⟨v, Or.inl ⟨by simp [c2, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt v (by omega)).trans havT⟩⟩
        · have hauT : a u = true := Bool.eq_true_of_not_eq_false hau
          exact ⟨u, Or.inl ⟨by simp [c2, Nat.testBit_or, testBit_one_shiftLeft], (ha'_lt u (by omega)).trans hauT⟩⟩
      · cases prev with
        | none => simp [pval] at hp
        | some p => exact ⟨p, Or.inr ⟨by simp [c2, pneg, testBit_one_shiftLeft], (ha'_lt p hinv.2.1).trans (Bool.eq_false_iff.mpr hp)⟩⟩
    have hbd' : ∀ c ∈ c2 :: c1 :: c0 :: acc, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv + 1 := by
      intro c hc w hw
      rcases List.mem_cons.mp hc with rfl | hc1
      · rcases hw with hpos | hneg
        · rcases testBit_eq_or_lt hpos with h12 | rfl
          · rcases testBit_eq_or_lt h12 with h1 | rfl
            · simp only [testBit_one_shiftLeft, decide_eq_true_eq] at h1; omega
            · omega
          · omega
        · have := hprev_lt w hneg; omega
      · rcases List.mem_cons.mp hc1 with rfl | hc0
        · rcases hw with hpos | hneg
          · simp only [c1, testBit_one_shiftLeft, decide_eq_true_eq] at hpos; omega
          · rcases testBit_eq_or_lt hneg with hpu | rfl
            · rcases testBit_eq_or_lt hpu with hp' | rfl
              · have := hprev_lt w hp'; omega
              · omega
            · omega
        · rcases List.mem_cons.mp hc0 with rfl | hca
          · rcases hw with hpos | hneg
            · simp only [c0, testBit_one_shiftLeft, decide_eq_true_eq] at hpos; omega
            · rcases testBit_eq_or_lt hneg with hp' | rfl
              · have := hprev_lt w hp'; omega
              · omega
          · have := hbd c hca w hw; omega
    have hacc' : ∀ c ∈ c2 :: c1 :: c0 :: acc, validCl a' c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact hc2_val
      · rcases List.mem_cons.mp hc1 with rfl | hc0
        · exact hc1_val
        · rcases List.mem_cons.mp hc0 with rfl | hca
          · exact hc0_val
          · exact validCl_of_agree ha'_lt (fun w hw => hbd c hca w (Or.inl hw)) (fun w hw => hbd c hca w (Or.inr hw)) (hacc c hca)
    have hinv' : 183 ≤ e ∧ e < nv + 1 ∧ (a' e = true → LexOK a' (r :: rs)) := by
      refine ⟨h183, by omega, fun he => ?_⟩
      rw [ha'_e, Bool.and_eq_true, beq_iff_eq] at he
      exact LexOK_tail (by omega) (by omega) hrs ha'_lt he.2 (hlex_step he.1)
    exact symSpecGo_sound (r :: rs) (some e) (nv + 1) (c2 :: c1 :: c0 :: acc) a' (by omega) hrs183 hinv' hbd' hacc'

private def symSpecsAssign (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) (a : Nat → Bool) (nv : Nat) : List (Nat × Nat) → (Nat → Bool) × Nat
  | [] => (a, nv)
  | (kind, idx) :: rest =>
    let auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    let perm := auts.getD idx []
    let pairs := takePairs kind perm freeEdges dLim
    let (a', nv') := symSpecAssignGo a pairs none nv
    symSpecsAssign autsM autsA autsB freeEdges dLim a' nv' rest

private lemma takePairs_eq_nil_of_fixed (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat))
    (dLim : Nat) (hfix : ∀ z, applyPermV kind perm z = z) :
    takePairs kind perm freeEdges dLim = [] := by
  have h0 : ∀ xs, takePairsAux kind perm dLim [] xs = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons pr r ih =>
      unfold takePairsAux
      by_cases hlen : ([] : List (Nat × Nat)).length ≥ dLim
      · rw [if_pos hlen]
      · rw [if_neg hlen]; dsimp only
        rw [hfix, hfix]
        have hf : (ev pr.1 pr.2 != ev pr.1 pr.2) = false := by simp
        rw [hf, if_neg Bool.false_ne_true]; exact ih
  rw [takePairs_eq_aux]; exact h0 freeEdges

private lemma symSpecsAssign_preserves (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) :
    ∀ (specs : List (Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      nv ≤ (symSpecsAssign autsM autsA autsB freeEdges dLim a nv specs).2 ∧
      ∀ x < nv, (symSpecsAssign autsM autsA autsB freeEdges dLim a nv specs).1 x = a x
  | [], nv, a => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (kind, idx) :: rest, nv, a => by
    dsimp only [symSpecsAssign]
    set auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    set perm := auts.getD idx []
    set pairs := takePairs kind perm freeEdges dLim
    have h1 := symSpecAssignGo_preserves pairs none nv a
    have h2 := symSpecsAssign_preserves autsM autsA autsB freeEdges dLim rest
      (symSpecAssignGo a pairs none nv).2 (symSpecAssignGo a pairs none nv).1
    exact ⟨Nat.le_trans h1.1 h2.1, fun x hx => (h2.2 x (Nat.lt_of_lt_of_le hx h1.1)).trans (h1.2 x hx)⟩

private lemma symClauses_foldl_sound (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hfe : ∀ pr ∈ freeEdges, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true)
    (hAm : ∀ p ∈ autsM, isAutWord 8 m8Word p = true)
    (hAa : ∀ p ∈ autsA, isAutWord 7 aw p = true)
    (hAb : ∀ p ∈ autsB, isAutWord 7 bw p = true)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ → scoreFromPerm G 1 0 freeEdges ≤ scoreFromPerm G τ 0 freeEdges) :
    ∀ (specs : List (Nat × Nat)) (nv : Nat) (acc : List (Nat × Nat)) (a : Nat → Bool),
      183 ≤ nv →
      (∀ v < 183, a v = assignment0 G v) →
      (∀ c ∈ acc, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv) →
      (∀ c ∈ acc, validCl a c) →
      ∀ c ∈ (specs.foldl (fun (st : List (Nat × Nat) × Nat) (pr : Nat × Nat) =>
        let auts := if pr.1 == 0 then autsM else if pr.1 == 1 then autsA else autsB
        let perm := auts.getD pr.2 []
        let (cls, nv') := symSpecClauses pr.1 perm freeEdges dLim st.2
        (st.1 ++ cls, nv')) (acc, nv)).1,
      validCl (symSpecsAssign autsM autsA autsB freeEdges dLim a nv specs).1 c
  | [], nv, acc, a, _, _, _, hacc, c, hc => hacc c hc
  | (kind, idx) :: rest, nv, acc, a, h183, ha, hbd, hacc, c, hc => by
    dsimp only [List.foldl_cons, symSpecsAssign] at hc ⊢
    set auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    set perm := auts.getD idx []
    set pairs := takePairs kind perm freeEdges dLim
    have hspec : symSpecClauses kind perm freeEdges dLim nv = symSpecGo pairs none nv [] :=
      symSpecClauses_eq_go kind perm freeEdges dLim nv
    have ha_pres := symSpecAssignGo_preserves pairs none nv a
    have hnv_eq : (symSpecGo pairs none nv []).2 = (symSpecAssignGo a pairs none nv).2 :=
      symSpecGo_nv_eq pairs none nv [] a
    have hfix_nil : ∀ z, applyPermV kind [] z = z := fun z => by
      unfold applyPermV
      split_ifs with h0 h1 h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0; simp; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; simp; omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; simp; omega
      · rfl
    have hps_lt : ∀ q ∈ pairs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2 := by
      by_cases hk : kind = 0 ∨ kind = 1 ∨ kind = 2
      · by_cases hidx : idx < auts.length
        · have hmem : perm ∈ auts := by
            rw [show perm = auts[idx] from List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hp : isAutWord (sizeForKind kind) (wordForKind aw bw kind) perm = true := by
            rcases hk with rfl | rfl | rfl
            · simp only [auts, ↓reduceIte, sizeForKind, wordForKind] at hmem ⊢; exact hAm perm hmem
            · simp only [auts, ↓reduceIte, beq_self_eq_true, sizeForKind, wordForKind] at hmem ⊢; exact hAa perm hmem
            · simp only [auts, ↓reduceIte, beq_iff_eq, sizeForKind, wordForKind] at hmem ⊢; exact hAb perm hmem
          intro q hq
          exact takePairsAux_lt183 hp rfl hk dLim freeEdges [] hfe (fun _ h => by cases h) q (takePairs_eq_aux kind perm freeEdges dLim ▸ hq)
        · have hp0 : pairs = [] := by
            dsimp only [pairs, perm]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
            exact takePairs_eq_nil_of_fixed kind [] freeEdges dLim hfix_nil
          intro q hq; rw [hp0] at hq; cases hq
      · have hp0 : pairs = [] := takePairs_eq_nil_of_fixed kind perm freeEdges dLim (fun z => by
          unfold applyPermV
          simp [show kind ≠ 0 from fun h => hk (Or.inl h), show kind ≠ 1 from fun h => hk (Or.inr (Or.inl h)),
            show kind ≠ 2 from fun h => hk (Or.inr (Or.inr h))])
        intro q hq; rw [hp0] at hq; cases hq
    have hlex : LexOK a pairs := by
      by_cases hk : kind = 0 ∨ kind = 1 ∨ kind = 2
      · by_cases hidx : idx < auts.length
        · have hmem : perm ∈ auts := by
            rw [show perm = auts[idx] from List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hp : isAutWord (sizeForKind kind) (wordForKind aw bw kind) perm = true := by
            rcases hk with rfl | rfl | rfl
            · simp only [auts, ↓reduceIte, sizeForKind, wordForKind] at hmem ⊢; exact hAm perm hmem
            · simp only [auts, ↓reduceIte, beq_self_eq_true, sizeForKind, wordForKind] at hmem ⊢; exact hAa perm hmem
            · simp only [auts, ↓reduceIte, beq_iff_eq, sizeForKind, wordForKind] at hmem ⊢; exact hAb perm hmem
          let τ := permOfSpec kind (sizeForKind kind) (wordForKind aw bw kind) perm hp rfl hk
          have hτOK : PermOK aw bw τ := permOfSpec_OK hp rfl rfl hk
          have hτScore := hMin τ hτOK
          have hτApp : ∀ x : Nat, (hx : x < 24) → τ (vertex x) = vertex (applyPermV kind perm x) := by
            intro x hx
            have hvx : vertex x = ⟨x, hx⟩ := by ext; simp [vertex]; omega
            rw [hvx]
            refine Fin.ext ?_
            change (permOfSpec kind (sizeForKind kind) (wordForKind aw bw kind) perm hp rfl hk ⟨x, hx⟩).val = _
            rw [permOfSpec_apply]
            have hlt24 : applyPermV kind perm x < 24 := applyPermV_lt24 rfl (isAutWord_props hp).2.1 hx
            simp [vertex, Nat.mod_eq_of_lt hlt24]
          intro t ht hpj
          have hpeq : pairs = takePairsAux kind perm dLim [] freeEdges := takePairs_eq_aux kind perm freeEdges dLim
          rw [hpeq] at ht hpj ⊢
          exact takePairsAux_lex hp rfl hk hτApp ha dLim freeEdges [] 0 hfe (fun _ => hτScore)
            (fun _ h => by cases h) t ht hpj
        · have hp0 : pairs = [] := by
            dsimp only [pairs, perm]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hidx)]
            exact takePairs_eq_nil_of_fixed kind [] freeEdges dLim hfix_nil
          intro t ht; rw [hp0] at ht; simp at ht
      · have hp0 : pairs = [] := takePairs_eq_nil_of_fixed kind perm freeEdges dLim (fun z => by
          unfold applyPermV
          simp [show kind ≠ 0 from fun h => hk (Or.inl h), show kind ≠ 1 from fun h => hk (Or.inr (Or.inl h)),
            show kind ≠ 2 from fun h => hk (Or.inr (Or.inr h))])
        intro t ht; rw [hp0] at ht; simp at ht
    have hstep := symSpecGo_sound pairs none nv [] a h183 hps_lt hlex (fun _ h => by cases h) (fun _ h => by cases h)
    set cls := (symSpecGo pairs none nv []).1
    set a' := (symSpecAssignGo a pairs none nv).1
    set nv' := (symSpecAssignGo a pairs none nv).2
    have hbd' : ∀ c ∈ acc ++ cls, ∀ w, (c.1.testBit w = true ∨ c.2.testBit w = true) → w < nv' := by
      intro c' hc' w hw
      rcases List.mem_append.mp hc' with ha1 | ha2
      · exact Nat.lt_of_lt_of_le (hbd c' ha1 w hw) ha_pres.1
      · exact hstep.1 c' ha2 w hw
    have hacc' : ∀ c ∈ acc ++ cls, validCl a' c := by
      intro c' hc'
      rcases List.mem_append.mp hc' with ha1 | ha2
      · exact validCl_of_agree ha_pres.2 (fun w hw => hbd c' ha1 w (Or.inl hw)) (fun w hw => hbd c' ha1 w (Or.inr hw)) (hacc c' ha1)
      · exact hstep.2 c' ha2
    have ha' : ∀ v < 183, a' v = assignment0 G v := fun v hv => (ha_pres.2 v (by omega)).trans (ha v hv)
    have hspec_match : (symSpecClauses kind perm freeEdges dLim nv).1 = cls ∧
        (symSpecClauses kind perm freeEdges dLim nv).2 = nv' := by
      rw [hspec]; exact ⟨rfl, hnv_eq⟩
    rw [hspec_match.1, hspec_match.2] at hc
    exact symClauses_foldl_sound autsM autsA autsB freeEdges dLim hfe hAm hAa hAb hMin
      rest nv' (acc ++ cls) a' (Nat.le_trans h183 ha_pres.1) ha' hbd' hacc' c hc

private lemma mapM_mem_local {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], _, h, y, hy => by simp at h; subst h; cases hy
  | x :: xs, _, h, y, hy => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h
      cases hm : xs.mapM f with
      | none => rw [hm] at h; cases h
      | some vs =>
        rw [hm] at h; injection h with heq; subst heq
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hf⟩
        · obtain ⟨a, ha, hfa⟩ := mapM_mem_local hm y hmem
          exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private lemma decodeTags_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {symCls cubeCls : List (Nat × Nat)}
    (hSym : ∀ cl ∈ symCls, validCl a cl) (hCube : ∀ cl ∈ cubeCls, validCl a cl)
    {packed : List Nat} {cs : List (Nat × Nat)}
    (hd : decodeTags aw bw symCls cubeCls packed = some cs) :
    ∀ cl ∈ cs, validCl a cl := by
  unfold decodeTags at hd
  have hmem := mapM_mem_local hd
  intro cl hcl
  obtain ⟨tag, _, hdec⟩ := hmem cl hcl
  unfold decodeOne at hdec
  match hm : tag % 8 with
  | 0 => rw [hm] at hdec; exact decodeK4_sound hM ha hdec
  | 1 => rw [hm] at hdec; exact decodeI5_sound hM ha hdec
  | 2 => rw [hm] at hdec; exact decodeI4R_sound hM ha hdec
  | 3 => rw [hm] at hdec; exact decodeComb_sound hM ha hdec
  | 4 =>
    rw [hm] at hdec
    exact hSym cl (List.mem_toArray.mp (Array.mem_of_getElem? hdec))
  | 5 =>
    rw [hm] at hdec; dsimp only at hdec
    by_cases hc : (1 <<< (tag >>> 3), (0 : Nat)) ∈ cubeCls <;> simp [hc] at hdec
    subst hdec; exact hCube _ hc
  | 6 =>
    rw [hm] at hdec; dsimp only at hdec
    by_cases hc : ((0 : Nat), 1 <<< (tag >>> 3)) ∈ cubeCls <;> simp [hc] at hdec
    subst hdec; exact hCube _ hc
  | n + 7 =>
    have hn : ¬ (n + 7 < 7) := by omega
    rw [hm] at hdec; simp at hdec

private lemma checkLeaf_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {symCls cubeCls : List (Nat × Nat)}
    (hSym : ∀ cl ∈ symCls, validCl a cl) (hCube : ∀ cl ∈ cubeCls, validCl a cl)
    {depth bits mask perChunkM1 steps fuel : Nat} {packedTags chunks : List Nat}
    (h : checkLeaf aw bw symCls cubeCls depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  unfold checkLeaf at h
  cases hd : decodeTags aw bw symCls cubeCls packedTags with
  | none => rw [hd] at h; cases h
  | some cs =>
    rw [hd] at h; dsimp only at h
    cases hl : loadTree depth cs with
    | none => rw [hl] at h; cases h
    | some t =>
      rw [hl] at h; dsimp only at h
      exact runSteps_sound steps t (.mk 0 0 chunks) fuel
        (loadTree_all (decodeTags_sound hM ha hSym hCube hd) hl) h

private lemma checkTreeAux_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    {symCls : List (Nat × Nat)} (hSym : ∀ cl ∈ symCls, validCl a cl) :
    ∀ (tr : CTree) (cube : List (Nat × Nat)),
      (∀ cl ∈ cube, validCl a cl) → checkTreeAux aw bw symCls cube tr = true → False
  | .leaf _ _ _ _ _ _ _ _, cube, hCube, h =>
    checkLeaf_sound hM ha hSym hCube h
  | .node v pos neg, cube, hCube, h => by
    unfold checkTreeAux at h
    simp only [Bool.and_eq_true] at h
    cases hv : a v
    · exact checkTreeAux_sound hM ha hSym neg ((0, 1 <<< v) :: cube)
        (fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact ⟨by simp, v, Or.inr ⟨by simp [testBit_one_shiftLeft], hv⟩⟩
          · exact hCube cl hrest) h.2
    · exact checkTreeAux_sound hM ha hSym pos ((1 <<< v, 0) :: cube)
        (fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact ⟨by simp, v, Or.inl ⟨by simp [testBit_one_shiftLeft], hv⟩⟩
          · exact hCube cl hrest) h.1

private lemma symSetup_sound_aux {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (fe : List (Nat × Nat))
    (hfe : ∀ pr ∈ fe, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true)
    (hMin0 : ∃ σ0 : Equiv.Perm (Fin 24), PermOK aw bw σ0 ∧
      ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
        scoreFromPerm G σ0 0 fe ≤ scoreFromPerm G (σ0 * τ) 0 fe)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (G' : SimpleGraph (Fin 24)) (_ : DecidableRel G'.Adj) (a : Nat → Bool),
      Model aw bw G' ∧
      (∀ v < 183, a v = assignment0 G' v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs fe 12 183, validCl a cl) := by
  classical
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := hMin0
  let G' := G.comap σ0
  have hM' : Model aw bw G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G' 1 0 fe ≤ scoreFromPerm G' τ 0 fe := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have heq1 : scoreFromPerm G' 1 0 fe = scoreFromPerm G σ0 0 fe := by
      have hg : ∀ (xs : List (Nat × Nat)) (acc : Nat),
          scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons pr rest ih => intro acc; simp only [scoreFromPerm]; exact ih _
      exact hg fe 0
    have heq2 : scoreFromPerm G' τ 0 fe = scoreFromPerm G (σ0 * τ) 0 fe := by
      have hg : ∀ (xs : List (Nat × Nat)) (acc : Nat),
          scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons pr rest ih => intro acc; simp only [scoreFromPerm]; exact ih _
      exact hg fe 0
    rw [heq1, heq2]; exact h1
  let a0 : Nat → Bool := fun v => if v < 183 then assignment0 G' v else false
  let aFinal := (symSpecsAssign autsM autsA autsB fe 12 a0 183 specs).1
  have hpres := (symSpecsAssign_preserves autsM autsA autsB fe 12 specs 183 a0).2
  have ha0_183 : ∀ v < 183, a0 v = assignment0 G' v := fun v hv => by simp [a0, hv]
  have hsym := symClauses_foldl_sound autsM autsA autsB fe 12 hfe
    (List.all_eq_true.mp hAm) (List.all_eq_true.mp hAa) (List.all_eq_true.mp hAb)
    hMin' specs 183 [] a0 (by omega) ha0_183 (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨G', inferInstance, aFinal, hM', ?_, hsym⟩
  intro v hv; exact (hpres v hv).trans (ha0_183 v hv)

private lemma symSetup_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (G' : SimpleGraph (Fin 24)) (_ : DecidableRel G'.Adj) (a : Nat → Bool),
      Model aw bw G' ∧
      (∀ v < 183, a v = assignment0 G' v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 183, validCl a cl) :=
  symSetup_sound_aux hM freeEdgesSym freeEdgesSym_ok (exists_lexmin_orbit hM) hAm hAa hAb

private lemma symSetup_of_min_aux {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (_hM : Model aw bw G)
    (fe : List (Nat × Nat))
    (hfe : ∀ pr ∈ fe, pr.1 < 24 ∧ pr.2 < 24 ∧ isFreePair pr.1 pr.2 = true)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 fe ≤ scoreFromPerm G τ 0 fe)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (a : Nat → Bool),
      (∀ v < 183, a v = assignment0 G v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs fe 12 183, validCl a cl) := by
  let a0 : Nat → Bool := fun v => if v < 183 then assignment0 G v else false
  let aFinal := (symSpecsAssign autsM autsA autsB fe 12 a0 183 specs).1
  have hpres := (symSpecsAssign_preserves autsM autsA autsB fe 12 specs 183 a0).2
  have ha0_183 : ∀ v < 183, a0 v = assignment0 G v := fun v hv => by simp [a0, hv]
  have hsym := symClauses_foldl_sound autsM autsA autsB fe 12 hfe
    (List.all_eq_true.mp hAm) (List.all_eq_true.mp hAa) (List.all_eq_true.mp hAb)
    hMin specs 183 [] a0 (by omega) ha0_183 (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨aFinal, ?_, hsym⟩
  intro v hv; exact (hpres v hv).trans (ha0_183 v hv)

private lemma symSetup_of_min {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (a : Nat → Bool),
      (∀ v < 183, a v = assignment0 G v) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 183, validCl a cl) :=
  symSetup_of_min_aux hM freeEdgesSym freeEdgesSym_ok hMin hAm hAa hAb

private theorem refuteLeaf_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} (specs : List (Nat × Nat))
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true)
    {depth bits mask perChunkM1 steps fuel : Nat} {packedTags chunks : List Nat}
    (h : checkSymLeaf aw bw autsM autsA autsB specs [] depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  obtain ⟨G', _, a, hM', ha, hsym⟩ := symSetup_sound hM hAm hAa hAb
  exact checkLeaf_sound hM' ha hsym (fun _ hc => by cases hc) h

private theorem refuteTreeSep_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} (specs : List (Nat × Nat)) (tr : CTree)
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true)
    (h : checkSymTree aw bw autsM autsA autsB specs [] tr = true) :
    False := by
  obtain ⟨G', _, a, hM', ha, hsym⟩ := symSetup_sound hM hAm hAa hAb
  exact checkTreeAux_sound hM' ha hsym tr [] (fun _ hc => by cases hc) h

private def cubeToCls (cube : List (Nat × Bool)) : List (Nat × Nat) :=
  cube.map fun p => if p.2 then (1 <<< p.1, 0) else (0, 1 <<< p.1)

private theorem refuteSubtree_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (cube : List (Nat × Bool))
    (hCube : ∀ p ∈ cube, p.1 < 183 ∧ assignment0 G p.1 = p.2)
    {autsM autsA autsB : List (List Nat)} (specs : List (Nat × Nat)) (tr : CTree)
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true)
    (h : checkSymTree aw bw autsM autsA autsB specs (cubeToCls cube) tr = true) :
    False := by
  obtain ⟨a, ha, hsym⟩ := symSetup_of_min hM hMin hAm hAa hAb
  have hCubeCls : ∀ cl ∈ cubeToCls cube, validCl a cl := by
    intro cl hcl
    unfold cubeToCls at hcl
    rw [List.mem_map] at hcl
    rcases hcl with ⟨p, hp, rfl⟩
    obtain ⟨hlt, heq⟩ := hCube p hp
    cases hb : p.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨by simp, p.1, Or.inr ⟨by simp [testBit_one_shiftLeft], (ha p.1 hlt).trans (heq.trans hb)⟩⟩
    · exact ⟨by simp, p.1, Or.inl ⟨by simp [testBit_one_shiftLeft], (ha p.1 hlt).trans (heq.trans hb)⟩⟩
  exact checkTreeAux_sound hM ha hsym tr (cubeToCls cube) hCubeCls h

private abbrev Key := Nat × Nat × List (Nat × Bool)

private def Refutes (key : Key) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], Model key.1 key.2.1 G →
    (∀ τ : Equiv.Perm (Fin 24), PermOK key.1 key.2.1 τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym) →
    (∀ p ∈ key.2.2, p.1 < 183 ∧ assignment0 G p.1 = p.2) →
    False
private theorem ofRefutes {a b : Nat} (h : Refutes (a,b,[])) : Case a b := by
  intro G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL _ha7 hcrossL
    _hM8deg _hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hModel : Model a b G :=
    { noK4 := hK4, noI5 := hI5, noTri := noTri, outR := outR, adj01 := h01,
      not0M := fun x hx1 hx2 => h0M x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx1, hx2⟩⟩),
      degL := fun v hv =>
        let p1 := hdegL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        let p2 := hcrossL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        ⟨p1.1, p1.2, p2.1, p2.2⟩,
      degR := fun u hu =>
        let p1 := hdegR u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        let p2 := hcrossR u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        ⟨p1.1, p1.2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2⟩,
      common01 := h01le3,
      hex_x := by
        obtain ⟨x, hxM, hc⟩ := hex_x
        exact ⟨x, (Finset.mem_filter.mp hxM).2.1, (Finset.mem_filter.mp hxM).2.2, hc⟩,
      yes0A := hA, not0B := hB, pinM := hMadj, pinA := hAadj, pinB := hBadj }
  classical
  obtain ⟨σ, hσ, hσmin⟩ := exists_lexmin_orbit hModel
  let G' := G.comap σ
  have hm : Model a b G' := Model_comap hModel hσ
  have score_eq (τ : Equiv.Perm (Fin 24)) (xs : List (Nat × Nat)) (acc : Nat) :
      scoreFromPerm G' τ acc xs = scoreFromPerm G (σ * τ) acc xs := by
    induction xs generalizing acc with
    | nil => rfl
    | cons pr tail ih => simp only [scoreFromPerm]; exact ih _
  have hmin (τ : Equiv.Perm (Fin 24)) (hτ : PermOK a b τ) :
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    rw [score_eq, score_eq, mul_one]
    exact hσmin τ hτ
  exact h G' hm hmin (by simp)


-- 自由な辺を1本選び、その辺がある場合とない場合を別々に検証する。
private theorem splitEdge {aw bw i : Nat} {cube : List (Nat × Bool)} (hi : i < 183)
    (h₀ : Refutes (aw, bw, (i, false) :: cube))
    (h₁ : Refutes (aw, bw, (i, true) :: cube)) : Refutes (aw, bw, cube) := by
  intro G _ hm hmin hc
  cases hv : assignment0 G i with
  | false =>
    refine h₀ G hm hmin ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨hi, hv⟩
    · exact hc p h
  | true =>
    refine h₁ G hm hmin ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨hi, hv⟩
    · exact hc p h

private def autsM0L : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0L : autsM0L.all (isAutWord 8 m8Word) = true := by decide
private def autsA0L : List (List Nat) := [[1, 0, 2, 4, 3, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0L : autsA0L.all (isAutWord 7 480904) = true := by decide
private def autsB0L : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0L : autsB0L.all (isAutWord 7 183072) = true := by decide
private def specs0L : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (2, 0)]
private def tags0L_0 : List Nat := [
  0x5d671000496710005d471000494710,
  0x49a710005d87100051871000498710,
  0x55c7100051c7100049c710005da710,
  0x56671000526710005a4710005dc710,
  0x494810005aa71000568710005e6710,
  0x51681000496810005d4810004d4810,
  0x5d88100051881000498810005d6810,
  0x51c8100049c8100051a8100049a810,
  0x520810004a08100051e8100055c810,
  0x5e68100056681000526810005a4810,
  0x5d491000554910005aa81000568810,
  0x5d691000596910004d691000496910,
  0x59a910005d89100059891000498910,
  0x59c9100055c9100049c910005da910,
  0x5a4910005e0910005a09100059e910,
  0x568910005e69100056691000526910,
  0x5daa100051aa100049aa10005aa910,
  0x5e6a1000526a10005a4a10005dea10,
  0x51cb100049cb10005aaa1000568a10,
  0x4a0b10005dcb100059cb100055cb10,
  0x5a4b10005e0b10005a0b1000520b10,
  0x49ec10005aab1000568b1000526b10,
  0x4a0c100059ec100055ec100051ec10,
  0x5a4c10005e0c10005a0c1000520c10,
  0x49cd10005aac1000568c1000526c10,
  0x568d10005a4d10005e0d10005dcd10,
  0x5a4e100059ee100051ee10005aad10,
  0x5a4f10005aae1000568e1000566e10,
  0x5a5010005aaf1000568f10005e6f10,
  0x49461800569310005ab01000569010,
  0x5d66180055661800496618005d4618,
  0x49a618005d86180055861800498618,
  0x55e6180049e6180051c6180049c618,
  0x56661800526618005a4618004a0618,
  0x494818005aa61800568618005e6618,
  0x4d68180049681800396818005d4818,
  0x4d881800498818005d681800516818,
  0x51a8180049a818005d881800518818,
  0x4a08180051e8180051c8180049c818,
  0x526818005a4818005a081800520818,
  0x5aa81800568818005e681800566818,
  0x496918005d4918004d4918003d4918,
  0x5d69180059691800516918004d6918,
  0x4da918005d891800598918004d8918,
  0x526918005a49180055c9180049c918,
  0x5aa91800568918005e691800566918,
  0x526a18005a4a180049ea180049aa18,
  0x59cb180055cb180049cb18005e6a18,
  0x526b18005a4b1800560b18004a0b18,
  0x49ec18005aab18005e6b1800566b18,
  0x5a4c1800520c18004a0c180051ec18,
  0x5aac18005e6c1800566c1800526c18,
  0x5a4d18004a0d180055cd180049cd18,
  0x526e18005a4e18005aad18005e6d18,
  0x566f18005a4f18005aae1800568e18,
  0x5ab01800567018005a5018005aaf18,
  0x496520004565200049452000569318,
  0x518520004985200045852000516520,
  0x45e5200051c5200045c5200045a520,
  0x526520005a4520005e252000460520,
  0x454720005aa5200056852000566520,
  0x496720004567200051472000494720,
  0x518720004d87200049872000458720,
  0x45c720004da7200049a7200045a720,
  0x4607200049e7200045e7200051c720,
  0x526720005a4720005e272000520720,
  0x454920005aa7200056872000566720,
  0x456920005949200055492000514920,
  0x518920004d89200045892000556920,
  0x55a9200045a9200059892000558920,
  0x59e9200059c9200045c9200059a920,
  0x56692000526920005e292000460920,
  0x49aa200045aa20005aa92000568920,
  0x526a20005a4a200051ea200059aa20,
  0x520b2000460b200045cb20005aaa20,
  0x5aab2000568b2000526b20005a4b20,
  0x59ec200051ec200049ec200045ec20,
  0x526c20005a4c20005a0c2000460c20,
  0x520d200045cd20005aac2000568c20,
  0x568d2000526d20005a4d20005a0d20
]
private def tags0L_1 : List Nat := [
  0x526e20005a4e200049ee20005aad20,
  0x526f20005a4f20005aae2000568e20,
  0x527020005a5020005aaf2000568f20,
  0x49462800569320005ab02000569020,
  0x516628004966280045662800514628,
  0x5186280049862800458628005d6628,
  0x45c6280051a6280049a6280045a628,
  0x4606280049e6280045e6280049c628,
  0x526628005a4628005e2628004a0628,
  0x5aa62800568628005e662800566628,
  0x496828004568280051482800494828,
  0x49882800458828005d682800516828,
  0x51a8280049a828005d882800518828,
  0x45e8280049c8280045c828005da828,
  0x5e2828004a0828004608280049e828,
  0x5e68280056682800526828005a4828,
  0x49aa280045aa28005aa82800568828,
  0x5dea280049ea28005daa280051aa28,
  0x5e6a2800526a28005a4a28005e2a28,
  0x5dcb280051cb280045cb2800568a28,
  0x526b28005a4b28005e2b2800460b28,
  0x4a0c2800460c280045ec2800568b28,
  0x568c2800526c28005a4c28005e2c28,
  0x5dcd280049cd280045cd28005aac28,
  0x45ee2800568d28005a4d28005e2d28,
  0x526e28005a4e28005e2e280051ee28,
  0x568f28005a4f28005e2f2800568e28,
  0x5ab02800569028005a5028005e3028,
  0x554730004947300045473000569328,
  0x5d6730005967300055673000456730,
  0x45a730005987300055873000458730,
  0x4607300045e7300059c7300045c730,
  0x56673000526730005a4730005e2730,
  0x49aa30005aa73000568730005e6730,
  0x5e2a30004dea300049ea30004daa30,
  0x568a30005e6a3000526a30005a4a30,
  0x59cb300049cb300045cb30005aaa30,
  0x526b30005a4b30005e2b3000460b30,
  0x45ec30005aab3000568b30005e6b30,
  0x5a4c30005e2c30005e0c3000460c30,
  0x49cd3000568c30005e6c3000526c30,
  0x5e6d30005a4d30005e2d300051cd30,
  0x5a4e30005e2e300045ee3000568d30,
  0x5aae3000568e30005e6e3000526e30,
  0x5e303000568f30005a4f30005e2f30,
  0x5ab03000569030005e7030005a5030,
  0x5e2a380055aa380049aa3800569330,
  0x5aaa3800568a38005e6a3800566a38,
  0x566b3800526b38005e2b380045cb38,
  0x45ec38005aab3800568b38005e6b38,
  0x5e2c3800520c3800460c380059ec38,
  0x45cd3800568c38005e6c3800566c38,
  0x45ee38005e6d3800566d38005e2d38,
  0x5aae3800568e38005e6e38005e2e38,
  0x569038005e3038005e6f38005e2f38,
  0x5e2a40005daa400049aa4000569338,
  0x49cb400045cb40005e6a4000526a40,
  0x5e6b4000526b40005e2b40004a0b40,
  0x5dec400051ec400049ec4000568b40,
  0x5e2c4000520c40004a0c4000460c40,
  0x520d4000568c40005e6c4000526c40,
  0x5e6d4000526d40005e2d40005e0d40,
  0x568e4000526e40005e2e4000568d40,
  0x568f40005e6f4000526f40005e2f40,
  0x5693400056904000527040005e3040,
  0x55aa480051aa48004daa480045aa48,
  0x566a48005e2a48005dea48005daa48,
  0x59cb480055cb480045cb48005e6a48,
  0x5e6b4800566b48005e2b4800460b48,
  0x566c48005e2c4800460c480045ec48,
  0x49cd480045cd4800568c48005e6c48,
  0x5e2e480045ee48005e6d48005e2d48,
  0x5e2f4800568e48005e6e4800566e48,
  0x5e2d5000569348005e3048005e6f48,
  0x5e6d5000566d5000526d50005a4d50,
  0x5a4f50005e2f50005aad5000568d50,
  0x568f50005e6f5000566f5000526f50,
  0x5a4e58005e2e5800569350005aaf50,
  0x568e58005e6e5800566e5800526e58,
  0x527058005a5058005e3058005aae58
]
private def tags0L_2 : List Nat := [
  0x5ab05800569058005e705800567058,
  0x526f60005a4f60005e2f6000569358,
  0x5aaf6000568f60005e6f6000566f60,
  0x56706000527060005a5060005e3060,
  0x569360005ab06000569060005e7060,
  0x5e6e6800526e68005a4e68005e2e68,
  0x5a5068005e3068005aae6800568e68,
  0x5ab06800569068005e706800527068,
  0x526f70005a4f70005e2f7000569368,
  0x5aaf7000568f70005e6f7000566f70,
  0x8906201005693800056937800569370,
  0x9c462010b146201089462010b906201,
  0x99882010b4462010ac462010a446201,
  0xb9882010b1882010a9882010a188201,
  0xbd0a2010bd882010bd482010bd08201,
  0xa44c20109c4c2010bd8a2010bd4a201,
  0xa4a220109ca22010b44c2010ac4c201,
  0xbd083010b5222010b4e22010aca2201,
  0xa1ca301099ca3010bd883010bd48301,
  0xbd0a3010b9ca3010b1ca3010a9ca301,
  0xa44e30109c4e3010bd8a3010bd4a301,
  0xbd8e3010bd4e3010b44e3010ac4e301,
  0xb4e23010aca23010a4a230109ca2301,
  0xaa0c40109a0c4010920c4010b522301,
  0xb4cc4010bc8c4010ba0c4010b20c401,
  0x9c904010bd8c4010bd4c4010bd0c401,
  0xbd504010b4d04010bc904010ac90401,
  0xbda84010bd644010bd244010bd90401,
  0xb24e5010aa4e5010a24e50109a4e501,
  0xbd0e5010b4ce50109c8e5010ba4e501,
  0xac925010a4925010bd8e5010bd4e501,
  0xbd925010bd525010b5125010b4d2501,
  0x8a506010bda85010bd645010bd24501,
  0xaa506010a25060109a5060109250601,
  0xac906010a4906010b4506010b250601,
  0x9c926010b4526010ac526010b4d0601,
  0xb5126010b4d26010bc926010ac92601,
  0xa4a260109ca26010bd926010bd52601,
  0xbd246010b5226010b4e26010aca2601,
  0x925070108a507010bda86010bd64601,
  0xb2507010aa507010a25070109a50701,
  0xac907010a49070109c907010ba50701,
  0xbd507010b5107010b4d07010bc90701,
  0xa49270109c927010b4527010bd90701,
  0x9ca27010b5127010b4d27010ac92701,
  0xb5227010b4e27010aca27010a4a2701,
  0xb4528010bda87010bd647010bd24701,
  0xbd928010b5128010b4d28010ac92801,
  0xb4e28010aca28010a4a280109ca2801,
  0xbda88010bd648010bd248010b522801,
  0xb4e29010aca29010a4a290109ca2901,
  0xbda89010bd649010bd249010b522901,
  0x8288311072883110628831105a88311,
  0x6b0831107ac831106ac8311062c8311,
  0x83c83110838831107b4831107308311,
  0x828a3110728a3110628a31105a8a311,
  0x6b0a31107aca31106aca311062ca311,
  0x83ca3110838a31107b4a3110730a311,
  0x8b143110731431108ad4311062d4311,
  0x6b1631108c1431108b9431108394311,
  0x8b5831108bd631108b5631107b56311,
  0x628c41105a8c41108c1e31108bda311,
  0x6acc411062cc4110828c4110728c411,
  0x7b4c4110730c41106b0c41107acc411,
  0x731441109ad4411062d4411083cc411,
  0x9b94411083944110ab1441109b14411,
  0x6b164110ac1441109c144110ab94411,
  0xabd641109bd641109b5641109b16411,
  0xbb9841109b984110ab5841109b58411,
  0xac1e41109c1e41109c1c41109bda411,
  0x73145110bad451109ad4511062d4511,
  0xab94511083945110ab1451109b14511,
  0xbb1651109b1651106b165110ac14511,
  0x9b5851109bd65110ab5651109b56511,
  0x9c1c51109bda5110bb9851109b98511,
  0x8ad4611062d461109c1e5110bc1c511,
  0xab1461109b1461108b1461107314611,
  0x8c146110a39461108b9461108394611,
  0x7b5661109b1661106b166110ac14611,
  0xab9861109b9861109b586110ab56611
]
private def tags0L_3 : List Nat := [
  0xac60a110ac58a110ac1e61109c1e611,
  0xbb14419073144190bad4419062d4419,
  0xbb1641906b164190bc1441908394419,
  0xbb584190bbd64190bb5641907b56419,
  0x9c1c4190bbda4190bb9841909b98419,
  0x628e51905a8e5190bc1e4190bc1c419,
  0x730e51906b0e51906ace519062ce519,
  0xbad45190b2d4519062d45190838e519,
  0x83945190b3145190ab1451907314519,
  0xbc1c5190bb985190bb565190ac14519,
  0xa314719073147190a2d4719062d4719,
  0xa31671906b167190ac147190a414719,
  0xa3da7190a3587190ab567190a356719,
  0x72906210629062105a9062109c1c719,
  0x7ad062106ad0621062d062108290621,
  0x839062107b506210731062106b10621,
  0xb3946210bad46210b2d4621062d4621,
  0xbb586210bbd662107b566210bb16621,
  0x62d48210bc1e6210bc1c6210bb98621,
  0x9b14821073148210b2d48210aad4821,
  0xab9482109b94821083948210ab14821,
  0xbc148210ac148210bb948210b394821,
  0xabd682109bd682107b5682109b16821,
  0xbb588210ab5882109b588210bbd6821,
  0xbb988210b3988210ab9882109b98821,
  0xbc1c82109c1c8210941c8210abda821,
  0xbd58a210bd56a210bc1e8210ac1e821,
  0x629272905a927290bd60f210bb58b21,
  0x6ad2729062d27290829272907292729,
  0x7b527290731272906b1272907ad2729,
  0xb31472907314729083d272908392729,
  0xbb1672909b1672906b1672908394729,
  0x9b987290b35872909b5872909bd6729,
  0xaad4929062d49290bc1c7290bb98729,
  0xb3149290ab14929073149290b2d4929,
  0xab1692906b169290ac149290b394929,
  0xab5892909b589290b3d69290abd6929,
  0x9c1e9290ab9892909b989290b358929,
  0x72928310629283105a928310b4d8b29,
  0x7ad283106ad2831062d283108292831,
  0x839283107b528310731283106b12831,
  0x73148310ac1283109412831083d2831,
  0xb3948310a3948310b3148310ab14831,
  0xb3568310b31683106b168310b414831,
  0x62d49310aca08310b41c8310b358831,
  0x9b14931073149310b2d493109ad4931,
  0x6b169310b394931083949310a314931,
  0xb35693107b5693109b1693109316931,
  0xa35893109b5893109bd6931093d6931,
  0x5a928390ac1e93109c1c9310ab98931,
  0x62d2839082928390729283906292839,
  0x731283906b1283907ad283906ad2839,
  0xac12839083d28390839283907b52839,
  0x83948390b3148390b2d4839062d4839,
  0xb3168390ab1683906b168390b394839,
  0xb3588390ab588390b35683907b56839,
  0x9c1c8390b3da8390ab9883909b98839,
  0x839493907314939062d49390b41c839,
  0x7b569390a3169390931693906b16939,
  0xb51eb3909c1c9390a3589390b356939,
  0xb414941083949410b3149410ab14941,
  0x7b569410b3169410ab1694106b16941,
  0x9b589410abd69410ab5694109b56941,
  0xb3989410ab989410b3589410ab58941,
  0x61082000590820004908200039082,
  0x64882000638820005b88200069082,
  0x6e0820006d8820006d08200065082,
  0x5a102000521020004a1020003a102,
  0x5b9020004b9020006a10200062102,
  0x6e1020006d9020006490200063902,
  0x5b202000532020004b2020003b202,
  0x5ba020004ba020006b20200063202,
  0x6da020006520200064a0200063a02,
  0x63b020005bb020004bb020006e202,
  0x6e3020006db020006d30200064b02,
  0x64b820005c382000543820004c382,
  0x4990a0004190a0006e50200065382,
  0x6990a0006190a0005990a0005190a,
  0x6c10a0005c10a0005410a0004c10a,
  0x6d90a0006d10a0006510a0006490a
]
private def tags0L_4 : List Nat := [
  0x5298a0004a98a0004298a0006e10a,
  0x5b98a0006a98a0006298a0005a98a,
  0x6c18a0005c18a0004c18a0006398a,
  0x6d98a0006d18a0006518a0006498a,
  0x63a8a0005ba8a00053a8a0006e18a,
  0x64a8a0006c28a0005c28a0004c28a,
  0x6e28a0006da8a0006d28a0006528a,
  0x64b8a0005c38a0005438a0004c38a,
  0x6e50a0006dc0a0006d40a0006538a,
  0x4c192000639920005b9920004b992,
  0x649920006c1920005c19200054192,
  0x6e1920006d9920006d19200065192,
  0x5c212000542120004c21200063a12,
  0x6da120006d21200064a120006c212,
  0x5c392000543920004c3920006e212,
  0x6dc120006d4120006539200064b92,
  0x5ba9a00053a9a0004ba9a0006e512,
  0x64a9a0006c29a0004c29a00063a9a,
  0x6e29a0006da9a0006d29a0006529a,
  0x64b9a0005c39a0005439a0004c39a,
  0x6e51a0006dc1a0006d41a0006539a,
  0x6c3220005c322000543220004c322,
  0x6db220006d3220006532200064b22,
  0x5c3a2000543a20004c3a20006e322,
  0x6dc220006d422000653a200064ba2,
  0x63b2a0005bb2a0004bb2a0006e522,
  0x64b2a0006c32a0005c32a0004c32a,
  0x6e32a0006db2a0006d32a0006532a,
  0x64baa0005c3aa000543aa0004c3aa,
  0x6e52a0006dc2a0006d42a000653aa,
  0x64bb20005c3b2000543b20004c3b2,
  0x6e5320006dc320006d432000653b2,
  0x2d063000630630002b0630001b063,
  0x72163000561630007806300069063,
  0x765630006d563000741630005c163,
  0x1807208b0007c663000766630007c563,
  0x1141400f48b1c02d28b0c02728b,
  0x1640000014c0000013c00000124,
  0x1a4000001940000017c00000174,
  0x1cc000001c4000001b4000001ac,
  0x204000001f4000001dc000001d4,
  0xd1400000cfc00000cec00000cd4,
  0xd7c00000d6400000d4400000d2c,
  0x100400000ffc00000ff400000d84,
  0x102c000010240000101c00001014,
  0x10540000104c0000104400001034,
  0x10a40000108c000010740000105c,
  0x10e4000010d4000010bc000010b4,
  0x11240000111c0000110c00001104,
  0x11540000114c0000113c00001134,
  0x15e00001164
]
private def chunks0L_0 : List Nat := [
  0xa78a529d000b2f31143d96b8b6580027f50947ee1d980009c13adc19df65c002875194f2cb00055cab2cad98b2a001562aeb2b65eca800b2972acad96b2a002ca5cab2b65400594b94ab957000b29729562ac00172aca594,
  0x586c118fda5b3566ed359eb4f682d45a9b556aed65a1b5ad2962000b28b0d622c50eeb0c00349166cf04f97d04aabda5000692d29a5a67692002ca5ca0782cd598b30016ba60cc1000a5934cdda78002e2d3aa760029d53b,
  0x3ae734f03af63e000be82a650b6c005069eea1d6d0005389fd474f755e0016cac313e5f412aaf2fa002e52d95b4b6c70ad90016556259c58ac1187d9ab36c10001c22c6bd182000b2acbacc9c261eb1400595558abaca5ca,
  0xae35cab9aaaa3c002bcd7aaf6aae8e800b8f3ba77800a9b53aa7aa19dc002d85b2b036ce76800b92d29a5800abd57eb02a9694002e0b2e65c00276cee9de9d997000b86c618c800a3b47a8fa856300018bb186327e58b800,
  0xab08311e5eb57c005ca5b8bb9652e729e28844adfabc002e5594586b65562dc5ba3855954e59cb85848ef1e62cc20aef692d3c8f54f000b0d6c80e026b6d848b3082cc6a70009e13c538d4d000cb951a7050f3468f800,
  0x2f8c108355f5eab61a48b6166d3182000b94b71652e71442258331a16c7057ab04001652e52ae5b8b7470ab2a9cb59672cda9e5f4152db68ed0d9197c082c12afd5e1deb29738a2112c185a0b66a0b6c003475d23ceaf55e,
  0x82d3c8f2ee5de42995b3b140c359508738ac7aaf000b95651570ef5645f4153475d25f079d5f5a2bb85114f5d0ba4002c35b3655a4ac4b382cd87d9ab3753c00594b94ab9562c35b2b716e8e15655396b2e12fa0a9a3b43,
  0x2fa291a1d7100172aca0e1562d11a2a4404cc215a088ac0000be82a687578002c35b2cb86b8bb0d8118c51a76bec1000594b94b716e8e1565539672d65b6c1077d4fabc5f4152e9686b6c005cab28b0d6caac1c2ac9848b3,
  0x1366d9dafb636040032eafb5f2b829e53b532a953caf60015a30d0515e80032e5b2b0c230bb1bc1d1b6d79000b65a8b770f55cc002c301c42d98d71001652e555eae2acaaf000586b65970d71761b023127286d4eb9000,
  0x1652e52b05a604169800558d248f34e69e99ed3800586d21a3025b4c000140a255ad40002d9586d41a70b369c0028ea8daff5f9495a50014fea0292b42001062578676800014b29d5fecf0005876518bd1d0e87d5dc597,
  0xb36b5400594b94ab161ab2646b5415106648ce8072d5001652e52ac586ac95887758d6a591ad50544199233a01d6a800594b94ab15887758c04809b3b5a841ad480055cab2ca5ca5643baaf91e5aad39698b45a8ac4095a8,
  0x587729565945ab69c598eeb523856e2b05a61dc1f01020d57d63acb5ea04c1fb245780a8d8b0860422ea7ad3000b66e52ac587652cada7166acad434d4cf6a85a2b00eeb1d6aad30264199233b04a0a9a1b08b387196059a,
  0x5b2b5569da8b32c5d60daa5bab50431c6636b4c005ca5b2c5c7088a5b8c6c435aa00172aca2b158022ad480055cb65565cab28b0d69da71663b88355f5eab3da68b65600f41fac7578af4d8acb43aced9c80eb50001572d9,
  0x62e038e12c223c001572c35b3655560eeb4e2cd69906b32cd98bac523cd3980267646bccc13096487088300055cb65565cab28b0d69ad5b4e2cc77106abebd567b3a69a2d933adc560c8c1e8a458ec9007106001656ca5ca,
  0x1e6b4c005cab28b0d6cadc5ba385592b316610598ac5000c698d9c320c001562ae384b0d6c8ee20d57da4b4c1663b800595b327088f2c53840019b33466a87562800b2b7296cd9962eb599bb3810cc698d9c338400161d94,
  0x5b36507721d62e418432c55b8b7470acd67470ce2ac05c4b956a0b469c2d964aca1e43cd7f2d5001652e52c358ab716e8e159aac959ad3646ca02002560ecf8502d400172aca0ee5b8b7470ab25660a99f17f144bf564aca,
  0x69c2d9648f3240b499197c054d1078800b29728772ae586b7470acd564280512c91e23cd7ead2168480be33f646d0ac80f1000b66e55941dc8759d31720c2196e2dd566385592d557e1dc08ab9210b7da80a0b4cb54005ca,
  0xb29729618ee43ace96a9c1570045632b05c4b75628e159a3c4e1ae55acb4d91b2804acf8500a260eb24908f1001728772dd1c22d1a70b6592b28790f35fcb58005cab283b95721d560b7470acd564b195a1085e03c5830b4,
  0x1dcb0d6cae2144c19868b613ec59900b35a60016caaeb29728772c55c42198e88b564b34b39686065f198afe5a6ac564040144c8da202a08000161ad916610598b31000c0d7f0b460cbf4c02d3000b658e31e10cb14001c2,
  0x1dcb558303d69c2d81faad668000772d96a0099a334813eb54000ee168d385b03f55ab4c002c304a0a9940f100070aca5ca1dc8759d2d5382ae008ab058c3c5629c3568420202d3590385592c9662c4d84920054c8c20000,
  0x44c75a2f33f0003b9772f01dece0000ee66ebd18590a5dcbc077b0b0003b96cb3764827d7a2ef5743bc3b8275e0af1700f02fc7197230b10cc2c000eeb28cd55d077026b1d9b8001dcb895c02866c0007710b214bc19a800,
  0x10cc695801020c71598b3b23d6ac0059410ec195fad31540016c8a81554885400063131cc9daa0014ea6a99ab50000850f25f369c0032e3153c27898bb32001975aeb84c66e259000070957162382bd51d1eb4c118aaf800,
  0x24b2d58887b5a00181964302bdd95906b58001618ee5b22cda7b175db6ad843235d804c79ace10cc6d8d1f9b5600077594b94b66d32e262e91014981562b00552dc5602198d5ab642b2c1f9665796ac00594b94b658badc,
  0x56209c43ab0b58002ca5ca4880a5952b10202a958010001651570ee3f2b0420b08054c28be2e1b5acc48f5ac1e6bbc77b012c860595906654b2c510a15936b0000eeb29728fcac1054b8409dac1e6bbc77b012c860595a1d,
  0x2c6b81808f31e4bc2e1800b95650772d962e0f933ab057ed385b0b55923cd782ca1e42196831b10f70400594b941058154e5e8ce090b3320c429992cd07c2d5585ad001652e51f95820a984841b58bcc098106568740932a,
  0xb956507711e5b8b75598130823c56a2bf5a6cf850350b4cb4c005cab283b96e2dd1c2b342033910e715602e25cab516b2d4000b0d570ee082c5d922f404ad1da197cb82ccae1b1b634418fcb335c048479af0b8800077168,
  0xb0c01803000cb9618010020015751d35b5febf1af35e0016cdca6122196eadc67cbc4505a6144602e1ad2b8a002ca11e58404d988f1612478002d3610c8ce21c7634b50002d9b284798bad310cb08098411e2c2569800,
  0x586108210005860f01e0005860d81b0005860c4188005860b4168005860941280058608c1180058607c0f8005860740e8005860680d00058605c0b80065cb0c0a014000b0c0700e000b0c0500a000b0c04008000b0c02805,
  0xb643e87d000b643d07a000b65970780f0001618740e8001618700e00016186c0d8001618670ce001618640c8001618600c00016185c0b8001618580b0001618540a8001618500a00016184b09600161b2e08c1180032e,
  0x1760016cb2e1742e8002d965c2e45c8005b22c4588005b227c4f8005b22704e0005b22644c8005b225c4b8005b224c498005b223c478005b2cb84608c000b6443086000b6442885000b6441883000b6440881000b6440080,
  0x55c39873000558ab8718e3000cb8710e2000b646f0de000b646d8db000b646b8d7000b646a0d4000b64698d3000b64688d1000b64660cc000b64650ca000b64640c8000b64618c3000b64608c1000b645f0be000b65970bb,
  0x5584308600055870882104000ab0e1102204001561c2200400002ac3843f47e8005587087c8f9000ab0e10f71ee001970f51ea001561c21e83d0002ac55c3b476800558ab8760ec000ab1570ea1d4001562ae1d23a4002ac,
  0x55c558ab00055c548a900065c540a80005584ec9d8005584d49a8005584c4988005584ac958005584a89500065c49c9380065c4909200055848c918005584748e8005584688d00055845c8b8005584488900055844088000,
  0x55c624c480065c61cc380065c610c200055c60cc180055c5f0be00055c5e8bd00055c5e0bc00055c5d8bb00055c5bcb780055c5acb580065c5a4b480055c588b100055c580b000055c578af00055c570ae00055c564ac800,
  0x3846d4da80065c6ccd98003846c8d900055c6b4d680055c6a8d500055c698d300055c690d200055c684d080055c678cf00055c664cc80055c65ccb80055c658cb00055c648c900055c644c880055c638c700065c628c5000,
  0x38483106000384829050003848210400038480901000384805008003847f0fe00065c7e8fd00065c734e680065c728e500065c720e4000384704e0800384700e00003846fcdf8003846f4de8003846f0de0003846e4dc800,
  0x1dcae15c000b9565159ab300172aca2b2564002e5594562ac4005cab28ac1580001dcab55680065c9c13800065c9a53480065c8790f00038486d0d8003848650c8003848550a8003848510a0003848450880038484108000,
  0x1dcb8d718001dcb8971000b94b756e800b94b716e0001dcb29650001dcb25648001dcb2164000b28b1d63800b28b1963000b28b0961000b28b0560800b28b0160000b28afd5f8001dcaed5d8001dcae95d0001dcae55c800,
  0x6e6dcc00594b94dc9b9000b29729b7b6f001652e536e6dc002ca5ca6d8db000594b94da9b50001dcbc1780001dcbbd778001dcbb9770001dcbb5768001dcbb1760001dcba9750001dcb9d738001dcb99730001dcb9572800,
  0x79cf38000ee798f30000ee794f28000ee790f20000ee78cf1800594788f1000594786f0c00594770ee00059476ced800594764ec800594760ec0000ee728e5000594b94dd9bb000b29729bab75001652e53746e8002ca5ca,
  0x83b074000ee831060000ee82d058000ee81702c000ee815028000ee813024000ee811020000ee80f01c000ee80b014000ee80700c000ee7acf58000ee7aaf54000ee7a6f4c000ee7a4f48000ee7a0f40000ee79ef3c000ee,
  0x58768eca800586b66d159400070acdd9300070acad9ab24000e1593b2200156592558001562aeb22ab8000ee85d0b8000ee85b0b4000ee8590b0000ee8570ac000ee8550a8000ee8510a0000ee849090000ee841080000ee,
  0x5b8b7470ab25662cc20b4f65c0016e2dd1c2ac959825054d1da197c63e000773501dc000e15a0384000e12e95d2000e154f5b20019731f5860016cac31662cc0032ea794f00032eb856880032eb7966c0032eb77668002d9,
  0x5c2c29a20b32c4cd9a7ae25604885c0a2592d000034069c2198b9625c4c498e97c16622da809f682d0800343684d05223410005f1a2345648910c01c7646b35339685fad400034e5b8b745a31f65ccf9a00a02f8d15a0000,
  0x684000eba84a46d000031b634b08fcac102010584825054d1c08000636c68fcac123cb0ad330805404184af3b560400034e684d00be2e264a7058db1a584714fc966b4cb2d78ac110e99d58b08052c9400342680d044fb09,
  0x13ed04be2e22c4c5c0808663e0028ed7c51d68c004f19e09d969800b4003809b3a1e20f99f33604e7058bad3b8a3c4002c658e1ded00005b8b75598e1026b36a7800698d3533b500005ac47b5d686000432b30c04dcf037b,
  0x6420fc1eb4eb960029d0cc0c1716e50009dd5446a5c90009b283aa24e747aba287b8e000230bb6d971400298a0ea995151eae8a1ee1000528a14a792f272e36de0005bab71a23451416ec0031f62e2180830a2f96ac0031f,
  0x5fb740002dc5ba38559302a9e58d675cf000b716ead2b9c385592b365ccf98002a2c770d815c30002d05b34eb9c0016e2dd1c2b45652d25923cd6900062f4e8f01cd765734005cab967058bac210d730002c758cae19b011,
  0x66cb18232b0144d14502c80c09106656061053c45aef5ce4dc93b52bac00159add5b8288505a6baa002664ec4fd750003026026c6e9800aef5d945dd2000b6a83577519744002dc5bab4ae70e1564acd6730301c04cd8b31,
  0xbaead2b0088170c7584886bb400278cf0251764000f42190c6ec00063f6acb12e22f8d119b2b0144d14502c858c91162ab259253d5a1f963ac204304161375c005ab2c4c7eeb0b861221845b1dbac002d596263eb88be344,
  0x5ff78c003496982cda6000a3a3783a36fbc4002aed5c527784004f19e02f05e000695591305e000134261a7dbbe001c34d00dd7780057fafcaaeee8003f87fa785dc000bc57b91f01ccc2ed800b565898fae22f8d119b2b0,
  0x5d0ba8772b066c0f4e0ac06356b0fcb08bce0007797d5d0ba9a08ee5d2ad0508886103b8000ef6485f56f163682cc9899c538972d9b3085b6ac0522e9bcc00192de3bc8c019c0f3605794000b3244d3ef200064ad3879121,
  0xbd0c4d8a14f5d0ba9a0ab058c28974887142b40b22f1386ccc0710b650ba4003022fad06f3ab058cba45ade80000fc1f2bdbce0019c14f1de3cd7990b214c919db332faba2f35e7bcc002f3ac658e0f6f38001de5f56f163,
  0x5d40018b963020b098d31b3f36b1842e90003cd810ef244b7984b242c642d8bae35f27056f0001e6c099c12124453c7797d5d4ba16f1635d2cd8142bdb415383bdad666af0e0da75bc00079b021de5f56f163244ce090b4e,
  0x166d2570b1e637648b11c1b26b3c44adc5600983bb445656745c59fb29656f45e9216ca99d80fbd000179b231e660581de90001dd7aaef5756901f8ef642be8079076737a000177040265afb3300008cbdb602f60029edca,
  0x1dec817780e24453c79b3d5d0bcd2210a656488002b8ac35891db4a670c45731635b653d73b1eaf43bc43ae85625dc0f899bd6628230bb666b6c004d19c36429d99a198181b2deb001592b1a3cbd40003a1ae6c17a400309,
  0xbde002a855152f7b8000a21122d9835ed0017aea700e57410194b26050289585ec000ced9c80ebd6001738ee1debbc7700067053c9131f5b2b9c77ade5d03b99b2b01dc0019c2e9634c6ed61213f2b8199800670c25708b3,
  0xbe97d0005a0576ae95e8f3bea000338606c97d0002fa57c03af5b3a66ecdc0003f050c86f98000ce1802a370be4000510b66437c40034113ed11a28a2560b2c140262fcaf2f80005b367043317b2564d6c8005b97545b321,
  0xb009fefd8003141185da69bf33dc61854326d76fd000176118c50cc334181af5f90016429ddae9a3375475f4bee9a2fb550aca9b14c4e2bf00028ed549f09fabfd7e526a7e97df70009a2a85ee4d938afb0003343306a1a2,
  0xba35debb2a8a713413a4c9bfd6cd342779f132400550aa2a8697cf64d8a16645fe00030c2a1936c37f4004ef9889e061854326d2ee45fb1a8689b1067bf800262278a834c2a85515429b26b2949ec9f6b22989b4a794eddd,
  0xb5d6bed8d90a776898cacf5eb7c5585f366f7d6fd4c99e534a6c4c51997d0cd0604ef7f6d9db55b5542a8db7a3c9aadc4c8ba89f93daaf9b5776fc000b44c66c853b9df7ead75afb637e2fe0ccbe8668305fd5b541a8f26f,
  0xbeb325633480000981fb2199200277d90a776898cdfa9937f26c348000d19a409f68c002c853b33433277daeb5f6c6d1319bf5326fa0609e534a62dfd4eeb6ad9db5a3d542a8db74d56e2645d44fc9ed57cdabbb7f0004ef,
  0x652b195f5fcbe6d195f00059ebd6f580e674cd409aba56c71ef609f6122cd978b607eac1948005eb6429ddc6bf0d19a42fabf97ac0733a652cd40989f56cbb1591c738c91051b0d5637a05180058cb1d5f4c9bf8001a42c7,
  0xbd94b267298a72c12b25635537e000530a589b2f60003040a95ede8000cb4beb473040a95e97d000bd55f348652b3c5b5f1642d1996a442fad1da4000be60fda332d6425f522347992001632c7beb7ce64b466900017aafa,
  0xacb586f0aa9c08002d75afb6380c004d99daa6d3f4f8c0400262cf852a9b2a8601001382b0d625538000053fa80a509c94f9a559526aa928af44408b28f77fc0031898f7f6ff0000d835cd3b6534e002a85514d57f000530,
  0x58421ae58006941183636e6dc001582dc022ae0e09c562ec684360600180aa826c9f161b02800b0d36676a7eb0c002d76034fd6d6c35b8b6f618005b3c056bf01000acb58554deeb676be9c5e1c056c4005aeb5f6c6d7800,
  0x50d830005a0564bbd5b107116adc838004e35213626aaa982c00575af0a1b05000a736c6d8800bd78216e2fa57c03820609000b72e5e08560cdefadf5000ac16e31fb56589713362f8d13040005dcbc083e0700172ce0b17,
  0x382b2d8bac010c5918d60f0018217aab05b8b2ee9cc9653324002b2560b73035a9582705712b866d7cd90b4e62a99f0700056222ed488a382c7ad48004d33bad9e034dd8027029ac0600136552aa6a87068004e09d68f577,
  0x50099a3026000f1df590078e001e38ea7c385400028be6c85a703d07a001711c162e0404361400183694613000bb978143c240006b86caf35e400540b42a4ec06110014e6b2d61c08aa69c6040014a295294c200016e606,
  0x2117af0c8005601ded06085b8b2c782bc993852f982869cc848fe19000b916fe172ff8600008b10cc8c5c32404ac330b8005e01010ee075f2be879e16000ac163df504c03c1fb2168c0019db39bd641c83800beab1d582dc,
  0x5bec2f0b000b400f820b32658000809bd6f24040032c65a6095a8005601ded0608c32ad55caae5eb7ae6483f3878598302804ebb1570005601df0cab95e0bbad06085b981b0a2cbbe774d57300166105a7aae0016830ce06,
  0x5f0c858360729e3c97c90b388add7588613e291860260008992945a572003042b05b981b0a60e5960f55c2bd382c5d608862cac681e800c10ac02404757aaf15c8f20900006d0d7ac98680015c1d4de70c800c1174d582dc,
  0xef74ed4e0f0517cd90de307cc0d74b153820f4002b007a1df042b857983f078005b9853036085600a2f9b2169cbfd33e0e000180cd1a78b40013c296a16be0001822feca8bf800c100f57aab2560b72fa82668c0fd9db39,
  0x9a97166adf4999836a95534e751943d74545876b24dc34ea4e6ee1e000a694cd65c3a002fe51153787000523a44a170d800b5d7f98a800732e08718e4630af8002cbc10b7181abe36383f0703e001821582dcc0d8501eacb,
  0x991332924c4b214ee7c5074df47943d7451533953279acb58cd3e210016429de1cbe93b94dd074de9ce8f57450f8800061f9e33c30f61e0002ecc50466bd87c0061cc3ca6e770d434419db261e0018713b4f8a0ea369d4cd,
  0x4d5890005f453554f118009896429dd24998a02646219f144548df49e983711000b214ed36268aa13bafa62100187ed1319bfb312c853b62a9fa924ccc4132142e215373bafa550a0d54550d059eca3310000c3f6898cdfd,
  0xa776429d60a50d536ba624001802b2a95c440028f57750d884000c618ab22ebe205a0318002d15923cb10000c3f6898cdfd9896429db15c41476d1a8e9bb5f4d3b4ac44a093bcc8ac98914f6219e9349489a700188e86d54,
  0xc52000618d40ce151ab628000b4ec2a7798f31ac1a8d9d73b142627000b4e664cbb08a36744e7509614004cb9993ae76284b0800169d84b056153bccc98b32d46ceb9d8a12c1000ae95d538e260018894b34aac6a5712800,
  0x39600163ac6564aed5b85310c22d8bab663a7acfa02676af099a1cb0a6001632b2a3c36c9ae2b0e2dcc29e2c5e0adc9c88b56d8ac0028c2744d1cc62c000aed5d13ac560018c0c3a3c36c380546e78a8005a00ae19c38371,
  0xa61c556ab8bea2259a0530009df1551e52b5506d8d463030f14d1250adcc25853396bbca393e25af3429800b96b1d632b2186350131305aa385e58e91fa4f97714fbb4ba17aacf13e05c5b344832c84b780f7b6cedfa209
]
private def chunks0L_1 : List Nat := [
  0x10ec718f1d73e479dde053000acd6e2dd1c2ac831867594b4964b1f2744c2ddb8c2f84f9715a65dc588505bc1541dd60071000a554a2a24ef44942cf44d555153626a3ca1e9931851836c6a0c3c52ac86862a58cb1c23e2b,
  0x9e29cf1358252a1c7138539b14ad438530014ea6aa870e2001514f04e76094acf1c4d53569aa6a3d89e6bcc59b09dd43b1898f31ac1d12a7ea154a4f4a649a951d549baa714257f0a6b716eab30ce1c02a071bab73983089,
  0x10c22d5b31d04c2259a2bb000c5d61086412000080cc17630c300466d215008000382589679cb000acc2a06008c72d6931fb765f17116262e04161810000acc230600a8b756e5d5b9cc1844887638c79619cb000a8a8f4f0,
  0x5aac84130005668255dab7b40acae5907676ce41310bc0e384a7accbb43c97c826000acd04dcb58cb3ce5b1f5c4cd9a217c41200151aa8a2cd18002c3546aa2bbaca00182ebc2c300172ed002668c41d61000b40ac963ac6,
  0x532a6a96ac20008310121187caec000a260cc8444ac538621cfcacc5ccacd5b800bc7795782b30008450120c4a49752bca94120017aacf16cd2178dd320e0015982604c002e582664abd41300058eb181300f412acd610b6,
  0x5b2b10002cd5e62d45c2fd58e0001304043a03966af35e82e15d80004cc958fe08332684c92bbbd6b19a4b4c16696526a5469ac919e447168038c62dd080bd96c98c000648d099964a9492ea5789eb180027d550d1a82d63,
  0x5195daa028656c0015914f250bbd5b389116220a1b3457eb9ce5888000ce53c5644faa6a82b3900140a8b2964fb5919c80004c1d03ad805b2001646205aa0001303ec138181f0009d16013f0b80000985c041564104002c4,
  0x5af7ad56acf992c7ed5dd7bb472c70ae258ab20be14f688b98c00a138cbc5918b53960017aadc5bb7bc70ad75ae00192af55ea000135eb592b5d6c3355ae00270db1c049a6773480002ee72a4d11a1e62db3b00147a9d2a7,
  0x9df0f80002620f3255c6083be558dcc457e80007c8e686ef34002604c55853100004c37af4bc20015febf5a17120029ed3e528dcc00026ab1576f48de66a0001328d52378aac96200072d6baf520f7c6d5ae22c441c00026,
  0xa4348134a859dd3194aa6eaa760c000263142ec23193186151aeda000009aa098a17611a62cf852b3b934e01bf15414c4da53ca3eeed8078560c004c14ef3e14aceea4e9a6c100012c1feafd1200009ad15906334eee35fa,
  0xb06d2982561ac54c61f4edb793de985eeb409751b1e65316c70dd0354ca928bd784e16f000026b06d298253187d3b6b0ac44d380e775534ba8d8f3298b63406d061ba156f00025244c75a2fdb100160a1f5834eec62d04f7,
  0xbd00157033d7b02ccda0f51cad45bb9523b70cd8a0a815000072910866394001df4ae8c2afdce00009ad0319b446285d846588d2a66cd960877d2ba3051b586b1600c198295257450d5c1e157f50948d2933fb96000132c4,
  0xbd744ae2861562af0781b1b4e66d7cabd5de819960571de2a2af9e25bec2d7217e04e2cd704bf67a718ed9d10da9f55489f60eedcffbd81f908c800ea2550c5bb90d0da000131b157a15d77dd36703c00d2325beca993164,
  0x3365f9ec2f957abbc7a85704e3bd7033d38c6d04fb075c2450431db620ddcf112a7fd78c000265ea41e64ab85af82165dd3588ac19bb292fa72ef85bcb97739b9da063368a6a53ea7b4e93bd22a468e9301eb3142ec23338,
  0x894ddc86c6b9b6a3d41a0b9b5565113c2bc4e6ebf9914cd0e436800920f60061ff76e7fc00026a74b5c83e085613259bacbba76818cda23142ec233292face15c1cb5eb7ac57a59b8ac85990310c28c820b2f578014d8da7,
  0x1761199c2c4bd76818cda2b967ad3023a4ef48e915cea754f69f3739a978e8906db8a18558abc1e06c6d399b5f2af577a0665815c778a8abe7896fb0b5c85f8138b35c12fd9e9c63b67453ea7c13ec1cff8fc8464007512a,
  0x69495d825310da0027ba69aa780d375cea7a9ddb99d198676c0052450a2a0e880004d6f1622954ba8d8f334a6094c4efa308c23f000507aa7549452a1a062a0000265eab5c83cc95718215833759774d9497d3977c2de18a,
  0x29e3cd721ff00174d8bae910ccb18d2bd5825947e00004c72d6b907c113255833759774d9497dbe0b115c2f5b781b6d74c19db7383680004cbd56b907992ae3042b066eb2ee9b292fa72ef85bc5881b67ba699dc76d4a8fc,
  0xa7ea51a5304ac3589cdcf4530a5e95d544d2e6c00026694c12b15614f69e70dd24b40e6c004f852b3b934e01aa13394c20b000099625ce6953b5825cbac358b0060cc14a92ba51850c9ee8e20600174d9c2b257aae845965,
  0x4ba8d8f35a099c9e690d24b631ac000265ae41d58608992b2d9bdd36523f0e597dbe0ae17a86dbf34ee9d59040d5029fa9473682d3bb18b414869028598cede8a5065449babc5055161b40028c4e144ee92a276e00013540,
  0x5c06d080e1988afd07316f7ee0b40028557024a301d90f8da82aabc1e06c56fabd04ecb25d87c00009942b181248a1b53210aa12d5e1b1328af6f3c510c6658d23aa124001292263ad1825f800a814fd4a2c49dd4ae79e13,
  0x59774d9497d3977c07e06d9a54d5825658d69a69cd40a7ea529dd90a746285d846670b12f5d065189c28f5d24c88f4f8cbf63148542a7998d3383e0ac4a8da99085505a12d112bc65e6c6d3994006be55eaef7ae83c138f5,
  0x1f81b66953560959635a69a735029fa94a776416202db40c61292263ac156672a9bc29f9414e605a0002add24e1531365504ba8d8f345f0aa0013984ba3d5d1380550009911e9f18c012c000265eab5c83cc957182158337,
  0x4c1b6692d720eac3044c9596cdee9b291f872cbedf0588ae17ad35a814fd82294acb1ad3482d9f13f2d0506a489c13cd1eba53393223d3e29b2a825d46c79a3182d0000997aad720f3255c608560cdd65dd36525f4e5df0,
  0x570bd416df9a72c12b1d640f82b27ba695353baa9a5d46c79ad8d2150b415542a7a295e13223d3e318c1680004d505625a04fac61292263ac24a985f85293d94cd514ba8d8f345f15800134a9aa1624800501c376803e000,
  0xa460b400540a7f3e54a10100009a692c4a401f2fcd40a7ea527a4c2c269b134cf84a4898eb0550aa000132c4a733de80b044d35927729aaa69751b1e6b621f0000260db3496b90756182264acb66f74d948fc3965f6f82c4,
  0x17611af157daf8a3e730008c157546a91af92ec00026bc4a1146d5c8c00014328aa3d5d1384510000998227dac82b0000260dab5c83ab0c1132565b37ba6ca47e1cb2fb7c15c2f59a40b42ada02037e69cb04ac75913e8ac,
  0x53d636862698c00013660d4d3552af80004d48a91d654f8c66d10bb08d2ee9f4e6a249c2afd07af0a2289a84ab8a6e775274d344c0028aae89911e9f1a26a12ae1f44cc90632d5f001576b6291a260028bd1551544800026,
  0x82cbd5e00536369cbf19b5f2af577bd804e3bc7aae067a7184fb07228feb0a8e3254f7860335846264188004a477d2ba3067f44c00026b40c66d10bb08cb1291d221595953e5135d53d2615368c0a5eaed5f51b392be60c,
  0xb8638c8bad062000d8d6566b575e15dd9b4aa4d44577c22c45780004cb5c83e085613259bacbba76818c319b44bd55c2c46525f4e5df01f80b689d3da7d3993f1d644c9483698a1761199c5eb67e2bd2cdc5642cc818861,
  0x992cdd65dd3b40c618cda25eaae1623292fa72ef80fc05b44e9ed3e9cc9fa6f3739a87592918a1761199c5eb062259195c5642ca83081a4b37a15e32636369ccd8055f2af6f3ae07b0cf4da47449a2bd820acac95622806f,
  0xdaca47e1cb2fb7c19c2c4570bd6f5a5244d44e9ed3e6e73993f096a740c43f9e2b8a1855e0f036369d6faf957abbd1930b65809c778b396cb912c8866200c4000263142ec230acabaf094257f12c0001306d5ae41f042b0,
  0x1f872cbedf0588ae17ada0632c62d1031bf372a89e1ba473e456096977594b12a9062000132d720f821584c966eb2ee9da005a1b5948fc3965f6f82b85ea0c70dc60062000132d720f821584c966eb2ee9da06336898c02d,
  0x54eaa3050f500009860564553492fcd3aa641fe28d1c1ea00013563acac106000004c2ec235e2ad02bc00270c19885464c39a09f1545650fe00279cf94d344a832700c20001302d0dab5c5d84620eac3044c9596cdee9b29,
  0x3be95d18461350000132699dc300c50bb08cb113e2a9229575e157f5414427b25d46c799b99df4ae8c23099b00009a9b2699dc6285d846523565e151d51aa6db9d109869b88a00004d49060304ac89f07acf75353da82b73,
  0x8a35d057aa451b33a6f6131ea000130f5a48300c50bb08d3dd34cee3366a08a2799fa2a148a9ba3b5f1e10f500009a7ba699dc6285d846a6ca448a5593a2f094dd1d228002772c4abb571e12a0afd54d41a5d46c79a7b373,
  0x3cd17cd40004d33b96243e3be95d18513a40a166326eaa69751b1e68c266c000261eab12fcd3ba75640efa5746144e90d200fea16834c64d29ba775534ba8d8f3461228000130c0a483d6fcd3ba756403fe0aa0d47134a86,
  0x87d4ee98df967e00018ccd9b344d3f60466a002d74ed0620001306d5ae41d58608992b2d9bdd36523f0e597dbe0b115c2f505a0c47a9149eec2e8999ba420b4002699dd305b9a5244c758d4553aa49bb0ecd06160012ea36,
  0x99a0c6899df4ae8c1435850dab2a28000a3d89951c23000a594d4eeaa69751b1e68c21b4000265ae41d58608992b2d9bdd36523f0e597dbe0b115c2f50da0b5a5304062cfd9ab48b963d416800c08d21a400004cd2982590,
  0x96d3b6e5a5244c75af1a965353baa99a88a0002fe54c35178c004ed98b471652f8b9600151aa8aef3b40029a4fabe17c000062d293223d3e32fe7c4c54d915e7755052d2d80025d46c79a31c57000d2a70cf19e108d69ce0,
  0x9c669eb5aa24df378d3800a3d476794e34df7dab5d114fd38c00550bdd5953bdc2bca000132c4695142d1590b5ec669ddb39dd2da68d61ac57d2f74b60009e26245a96c0001345a1991680003169538678cf05a738211c50,
  0xbe97d40002651d4746606033587a88d7fbe8a82a9de900009a5b4d10c0668663159c73754751d58869efa4ee4d073125a20aa6a82bf9f44cc9062e9a70007595cab9001396662779c6000134d10c0668663159baa396d51e,
  0xbed7d2fe25d46c7994ddb1aff48d425f500009a68cdd51d4743019a198c565b4e334f3c6782d3beb7dafa2dabf8a6eeed6bad29ccd380051d47677ceeb8ca6e6a57f5277d80002651d475625e94fd5fd49cd4b8d44e77df7,
  0x4fc7d133241a474893e5653d69811d464bea000134d19baa3a8e8603343318a9a7bfac66d14f19e0b4efadf6afe9fa83e1ba19812fa1a7001552fba6a9e940d45604000a4d424c3bec0001319a0c0332feb19b44a3a8eac4,
  0x7553c2f5c454152be1ca4d3226c2542f957b79c092ae09a0859eabc1676670b39939e0055cb2602a048000265eab5c83cc95718215833759774d9497d3977c07e02d96d190ae1bd88b2490560400009a8eac4bfb7dabfcdc,
  0xbd08299ec466586c15e81500009954af520f3255c2d7c10b2ee9ac4560cdd9497d3977c07e51305b2d93bdebc085d9d501f02485c0533a02400013107c10bd56bcc9570ac19bacbba6ca4be9cbbe03f016cb64eeb1289976,
  0x993822f5baa04285c0533a01400013107c113255833759774d6bb292face2f5c45415292232221db262090f60420001357fa3abd56b907992ae3042b066eb2ee9b292fa72ef80fc05b2d8bb3aa06c07e3332010c02891445,
  0x5ea41e64ab85af82165dd3588ac19bb292fa72ef80fca274753f57eaff7751302d96c9de784f16717ac0911a02a028ae40026a5348292b728bbd5d0361de1dd962bc362be50bca444409e4c33d1ec27e0700a00009954907,
  0x13c134000265ae41f042cbba6b117acc9570ac19bb292fa72ef80fc05b2d88d338bd653ed390a29aaf17c8772feac9918e0164f5010800670bbd5d0ef658055950124440480002604b7a19e8150010564c8f6024000132a9,
  0x4c0b668cdd51d474e5ad720f82264ab066eb2ee9b292fb7c0bd2f55703f25b0603343318aa77aca69ec82d34fd5fd49cd05535faeedf59c73c278ac4bd646810aba0eeaf0d8af942e8722304d2ec048108001662c5923f5,
  0x5f28713bd655273410baae55330e6a5dd9e2ce00517a0432be1ca4d1d65723d1cfc2c5d8090b30140001302d5ae41f042cbba6ca5584c966ece15c2f5bd653ed390a578be43b97f1e6ac991e18c2e104e7b328ec93426800,
  0x55d3c59c16088c3acbb012166c9199616bd0934e7ae08ec7e01080004c0b668cdd51cb5c83e085613259b86059774ccd0cc62b4753f57ebd75fd7aab86525f4e5df01f869ec84f096cb4eface3588948eb04d5741dd5e1b1,
  0x42e8701080a4ad12c53be21c0365fa80a00009816cd19baa396b907c10ac264b370c0b2ee999a198c568ea7eafd7aebfaf5570ca4be9cbbe03f0d3d909e12d969df59c6b11291d609aae83babc362be50e277acaa4e68217,
  0xc3d492bfd7e506a4e6180a00009816af55ae41e64ab8c10ac19bacbba6ca4be9cbbe03f25b4d10c0668663159baa38d3d905a77d671cf0a3ab12f5a774a47593f565bbb5febf2939a93415484d5741dd962b15786c6ccaf9,
  0xbd7878682b20eecb15e1b1b326517cba441f1000189e49a0ba24003000cc9978b313c002bfd7e526a0e6182100009816cdd9a2bd56b907992ae3042b066eb2ee9b292fa72ef80fc96c668300cc51cc568e9a7b20b4efa80a,
  0xba6ca4be9cbbe03f25b53bb2131e71d1d5a73c278d3a9bb3459c5eba48084fa28da814fe7e29300618c2f2b257aae8ff8481e653c853b9c3073c0180004d49016cf09f09b14a4f450ab4d6b907c10b2ee9b295613259baf5,
  0x98f38c175240060847316f2ac65cfa266482a36a029333abe55e90a0eecb177abc1df6662724d642cc9110272fc2ce3381538cb858388621ac41fb9cf0060028ed3a4fd44dc482e00009816af55ae41e64ab8c10ac19bacb,
  0x6bac844f00104ef5e338f836cdec0080004d4e946d40a7ea5262cf89f984d4da6c32630c2a5501a819cd13620900001351d05b4eec82d39e13c69d4dd9a2bd56b907992ae3042b066eb2ee9b292fa72ef80fc96cce1625eb,
  0x7280d85880004cbd483cc9570b5f042cbba6b11583376525f4e5df01f80b65b027a814fd4a53bb213c29d338bd7812320e62de558ce9bd5f2af48520f0ee18d77ca157888acccb3002178001eb4c08ea32027000cb053a4d,
  0xbfc3400300004cb5c83e0859774d622f5992ae1583376525f4e5df01f80b65b4d10154766ed3bb20b4c01df6afe7d133241a74a36780484fcc62d54c618615013ce59b95955485e23550278b38bd6398ceaf957a42831812,
  0x560cb1592ba1a02c8a7bd1162000132f520f3255c2d7c10b2ee9ac4560cdd9497d3977c07e02d96d47668cdd0154eec82d30077dabf9f44cc90413cf00909fa9d28da7f502f595c37a2c622a0f5f25fcd8b23578cb0032b2,
  0x66eca4be9cbbe03f25b51dafe7d13324104f59554ce59e01213f3180a830e635aaa74a36a053f5293c59c5eb0bc4680340026a410588b221485d5d0120c60d9ca0060000996b907c10b2ee9b295613259baf99285fc59000,
  0xc10b2ee9ac4560cdd9497d3977c07e02d96c09e9fd40a7764169cdc9e14e99c5eb21483d0baef575115fa07765818c7319733aaf2ccc4e0020040002605a02a9dd905a73466e803bed3717a907992ae16be0859774d622b0,
  0xc10ac19bacbba6ca4be9cbbe03f25b33858947401df6aff370fa266482a36a00484fcc62d54c618615013ce5aca018bb0015f25fcd8b2357810596047648cc9592ba3feda8128d0c2e1e639dff002000132f520f3255c2d7,
  0xb213c126a676293c5584c966ece1962ba29eb90e732404aaca6e8010e86b86f53a5705f4e5df01f92d962565bfe5152ba308b6ced113605d038a0215c37b1180300004c0b40553bb20b4e784f1a7537668af55ae41e64ab8,
  0x20f3255c608560cdd65dd36525f4e5df01f92d99c2c45f25fcd8b2357810596047648cc9592ba3fe095338d0c2e53c79b0c5c8c50e73b93ba7d0e04eb49a018f5a608f6018000265eab5c83e0859774d948416640b40553b,
  0x5eaae0be9cbbe03f25b2c43ba7d0e04eb3aa0dab2a1788c3acbb012166ccb0b24d39f1392b2518e81780053ab9c9de9fe01528a7309836000c6263a7f04e0001302d0154eec82d39bb34549cdc9ce0043a4f09e34e97aad7,
  0x5705f4e5df01f92d9620eb2b85d8c7012166cc926c4e4ac47528c0088e8b4731567fc0480002620f82165dd30154eec82b0992cdef5b3800c4295d077579664d8ad7652cb15702d5a737668a939b939c0082735d3c278d3a,
  0x24fd02f08d14e1e6272564cd16e232302de82a22806001371f2be41b217800026bd60181680aa7764169cdd9a2a4e6e56542f3942f107c10b2ee9ab0992cdd9c10a5741dd5e599362b5d94b2c9ce004139ae9e13c69d2f5,
  0xc10ac19bacbba6ca4be9cbbe03f25b2c400d7393b83698a0180002620f82165dd30154eec82b0992cdef5b3800c4295d077579664d8ab15aeca59602d5a737668a939b939c009ae1bd4e87e1cb2fb7c1622b85eb396b2a17,
  0x4f30e89a7ca454913f80600009816cdd5eab5c83cc95718215833759774d9497d3977c07e4b658802a9dd3ab20b4c0082700d502684c3b9d44eb2a7ca454913f80100009816cdd0154eec800104f3c29d2f55ae41e64ab8,
  0x2fb7c15c2f500d4e8d3d905a73500300004c00416cdd9a2bd56b907992ae3042b066eb2ee9b292fa72ef80fc96cb10030a3a80b4ccd060198a3aff5f5a3b5613f61e00c002b256500d476ac28d00c0026ecd151d4eec82d3,
  0xbc000468798b61e400523a449f05880004d37668cb63341806628e34ec568ed58b209f969e1ebea048000269bb3465b53a982668300cc51c69e8ed58b209f969e1ebea0280002605ab5c83ab0c1132565b37ba6ca47e1cb,
  0x7fd1887ca4e88f0ccc59b55781343baba08e0001302d5a739e78ad720eac3044c9596cdee9b291f8ce2f5bad0bc5fcd8abc0ee11c05ab25747fe2314f2143cd841c0c2f86020921772c50e700b00174d5e877562af02f599,
  0xe86b86f2304ae77d54ce29cb2d8238a749a02d90b3213c5707517631c888598417fd18a340151f2938e7c33620804d9c990160001302d9e2bd56b907992ae3042b066eb2ee9b292fa72ef80fc96cb103c80b2b83a8bb18e,
  0xa6b640efa57460b4e73a8dafe378d700b1cc6740a85e14e1e4030002b83a8bb3fe02a0001302d9bb344032935eab5c83cc95718215833759774d9497d3977c07e00101404a9ad3bb20b4e73a8daff596b22c404f44c58a7f,
  0x5893715480ba754cae7540a7ea500900004c02ac82d39cf37668cb63341806628e62b7d6bfa77c3c02c0053b34e028000260020b66ecd15eab5c83cc95718215833759774d9497d3977c07e4b6589396b28065260280953b,
  0xbe03f0168065892da68cdd00202ac801202a02e9d5cea80b4e73cf04ef3141b57f006120018005a6a4efb4d498731ee7277a8149147283aac0540000ab20b4e6ecd196c04949df69a130e63a7c4ef4900900001564169cb6,
  0x98e09d69a78aaf3193e8030000997aad720f3255c608560cdd65dd36525f4e5df01f80b65b2c49a3374008063d69811d00ab20b4c090159ce00c13d7f3e899920c64002000132f55ae41e64ab8c10ac19bacbba6ca4be9cb,
  0xc0264c6185452b3b86a067344d88268003d69811d0060069dc0acf05a739e6e0129d60d9474c44fe9f6918470014e81b5cea800d8005a2b20c669da7f51d3100a8003e899920c640240028ed7f3e899920c6400c0018c5ae
]
private def chunks0L_2 : List Nat := [
  0x9e8a5942a80a6541552a8cad81e4005fca22a544f00004d88efa2959dc234000269e12d96227da4664c618540bd73a9d5a80c0332fe87900009a7c60152b3b86a067344d882f00004d3c25b2c49893553edce98c9de91cf8,
  0x9b8136d15906334ec3ccc4bbedcee70a30f20001319a0c033046dfda0cb695451eaeea883c8009b8b125b047474980f5ce70253aec004d0f29de63cc64fa134004f09e32d962079a482794d08da7573aa04f8a7e9b14a610,
  0x6c43640027d5353d85900004d49ec5a95a0ea8a8f0db3561c1b18a70000997aad720f3255c608560cdd65dd36525f4e5df01f80b65b2c4b9c28c4680004c0057aad720f3255c608560cdd65dd36525f4e5df01f80b65b2c4,
  0x560cdd65dd36525f4e5df01f80b65b23a588980f580108e1e569daeb456413bb19a762345399a0c0332feccc39892d1045c0f2000134c432630c2a53d14e366772959f141d5128aa3d5d06d9ab0e0d8c5380004c350339a2,
  0x9a5b4c14ef4e91d2c44c07accd0601983dafeb19a4748ad12845073a2c00121f0000134b69829de9d23a588980f5ccc1d73c67809ebe93b94ad0754414e8f5740e23d8001cc4968822e0eb0000997aad720f3255c608,
  0xbc9de632849d004ac05a1525504cd060198c542f00004d3167c6014d8a567705e9f986efa4f4a82a502f00004c64c618540bc178004b6474b11301eb9829dc7c4c49aadced10ebbbec66790a75093d95026da4f5514a8f8,
  0x46c79ae926447a7c63188d00009800af55ae41e64ab8c10ac19bacbba6ca4be9cbbe03f016cb65887ad3023a0f23e2e708d9e017a624c74ef3e300a959dd7d2a061152604a7407900009969cf05892d87c5ce474980f5ddf,
  0xdaa196506d001490914d09875013e45aac6488000269f14916208d8b558eb227c20b7d14d4eea0a9751b1e65194731326447a7c631922000b6ae8dfca3c9911e9f14ba8d8f346320a0029ad3f846a5309a96a0d7f151a5d,
  0xc477d14d4eea0a9751b1e65198993223d3e318c36800a2241482800a4877d2ba300da5eab1d644f85fd436265194154d511bf89751b1e68c21b40051ca36a30bf800846a1a8e2a3519884bd00046095cefcd09869f2b1c23,
  0x4a4898eb53b20b88efa1a89dc488005065b4aa28f577096414000269893329206db214ee2d563ac89f082a689dd7d283551550a668286d00009b11d1120a00013524999311624f19e0b4c9106da753522d563ac89f0bf905,
  0x11b5922d53ba7564169cc79b934289a93b422e0368000db311621229e33c263a5244c75846905a7544e69535846b282588d000759132c44a462e9d5139a54d6a008d52d4ac4680004cb1311df43513b8c580004cb12d7590,
  0x244488005e3c4c12c910004fa9e17c42368c12ef19050001b5625644f0c658c5a29e33c169ce49b934046c5a9ab44ea0a945257b05c296508a828588d000c61292263ad08c25d3a9e744d4b53f5877495188d000b126206d,
  0x98c9f4828000dab1046a7d20b6ba632d311a0013ea5244c75882da26329e2b1aa93173ca6f4d224536a6729120a000e624b440ae4c58004fb3c678105ac648882800244a6a82aa854f89abc04b244002fe1a8aa8a6682aa8,
  0x3561c1b19b0000aa153e0a34e00169ddf5289e2b1aa94fa488c5d584fe668ca29aa0aaa153e0a3160001319a0c0332fe99a0014b6c5a99551414ca000522a36aace84fe62c00026b51354300ccbfa48800318b5c9e169d64,
  0xa830cc9ac49e33c169ddf99648a7c5353355054a5ec53436682cee550a9d2ea363cd89abc26447a7c6318d90000993ead39973c291a78ac615061993360488cd18b34f4154d299a595513612200009a9d1a7a37887120db,
  0xbe03f0168010f223436a7da469e2b1aa91b36429d99a24464e82cf6550a9db9e0a14628c0029a533552a8a68326002b1a91ab0056c028f3294f94d1a7a0a62c004f29bd32e62a769b5339489220000983688d4fb48d3c563,
  0x997aad739641d58608992b2d5c337ba6ca4bedf01f80b4008790da23451d644f0c670dd23a4568a782d39c9372682845073a2c00488b535546cf8a829b14a4f4002000132f55ae41e64ab8c10ac19bacbba6ca4be9cb,
  0x5eace0845da5f2ad416ac5386ad16fb3605a00013001bd6c5c83086146000135eb0021000721dabcc91a2345082911918790015903688d4f0c670dd22b453c169ce49b9341422839d16002445a9aaa367c5414d8a527a02d,
  0x5a000135eb60369c7e00004d7ac0084001c875a089f648d11a2841488c8c4f80004d7ac0084001c8757d2f463f822eb84165ac8cbe0a16881e400026bd60042000e0f20b57d31f2f8cb41680004c1e451deb0021000721d,
  0xb3b67eca5950037aed22ee5de4207e5da1f8000135eb0021000721d5eab716ead859c2d870dd559ac18448875cac718f1082c65a1730fc1e6c7d7588900009800deb14764ac982d13f672ced9fb29656d22ee5de4207e5da,
  0x2117697c8f320c094c110710c5a186107000098448791f8ce2f580143a422ed2f91e6418c13232421057231438641c00026bd60050e8890f23f19c108bb4be42000e648b845984110c5a1889060000984489f14764ac9d9c,
  0x2d03b82000e56a27c51d92b276717ab041802b2b227ca4349090d13228c2e7b921000098448791f841d778ef20c096f580143ace0845da5f2609701681dc100072b513e28d7a87ca6b7e49080004d7ac00a1d1121e47e338,
  0xac7591548d924464e82aa854f5d6bc26f0da000130890f23f083aef1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51af52421b416a7d05a000130890f23f083aef1de41812deb0028759c108bb4be4c12e0,
  0x28759c108bb4be4c12e02d03b98c1d60800395a89f44d64ac9d9c5ea94836b04ac8301542a7aeb5e02584b000098168890f23f083aef1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51af50da23691a78,
  0xa6a234000261f82243c86d6095906002d20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee0800395a89f14764ac9d9c5eac62918924a4898eb04ba0aa66aa55135012c0002611228c16d230f23f083aef1de41812deb,
  0x800395a89f14764ac9d9c5ea0b436b0418159025da011b3dd34a9a9dd54e82a5d46c799542a7aeb5e13223d3e318c1680004c2243c8fc20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee0800395a89f146bd6fc914,
  0xf2100070fc670422ed2f956a27d8234a47428ec9593b38bd5301075de3bc83025304b80b40ee3d69a677295aa554d4d26e9b8a7d5057db000482580004c2243c8fc20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee,
  0x5c05a07704001cad44f8a35eb7e6e54fc40c234000261121e47e1075de3bc83025bd60050eb382117697c9825c05a07704001cad44f8a35eb41a7ba70bf347a9dd3a54564103576aef5029fa8b0da0001302dbd60050e889,
  0x4b7ac00a1d670422ed2f9304b80b40ee0800395a89f14764ac9d9c5eac11a504b0db6818cb18b449df0d88db7973975527a24a5538507544a2aba04b0000998cda21121e47e1075de3bc83025bd60050eb382117697c982,
  0x2d03b82000e56a27c51af55a61782685e0000997a889bd60050e8790800387e3382117697cab514627c83aef1de418129825c05a07704b96c0b6c9593b393047c4d54ee11ed10a763211c0002605a2243c8fc20ebbc77906,
  0x1121e42000e1f8ce0845da5f2ad44faf514641d778ef20c094c12e02d03b825cb647564ac9d9c4c07ac2f5aeb4564075a776334ee6299ab9c11c2380004c12c168890f23f083aef1de41812deb0028759c108bb4be4c12e0,
  0x5a731c26a779f18054aceebe950308da152604abe82d0000982382dbd60050e8890f2100070fc670422ed2f956a27d7a8a320ebbc7790604a609701681dc12e5b23ab2564ece2603d76b875a779981780002605b7ac00a1d,
  0x13e28ec9593b38bd668cdd9e33c07b09eb9d3e14aceebe8a72a000652611c000261121e47e1075de3bc83025bd60050eb382117697c9825c05a07704001cad44f8a3b2564ece2f505a12e5b1eb4c08e823cc41ed7382f4f0,
  0x1f841d778ef20c096f580143ace0845da5f2609701681dc100072b513e28ec9593b38bd42386d4d33b94ad539f09bae74d4b94dcc2380004c0b4448791f841d778ef20c096f580143ace0845da5f2609701681dc100072b5,
  0x304b80b40ee0800395a89f14764ac9d9c5eb14266a06b78e6efc84b000098448791f841d778ef20c096f580143ace0845da5f2609701681dc100072b513e28d7a8474ef30663a060db60d34df99dd4ad4a84700009844879,
  0x5f2609701681dc28cf584001cad44fa3ab2564ece2f54c011c1684617662ad03184ef48f0d88db79739755124e013534d8d508f080305e000c613bceea18a542680004c2243c8fc20ebbc7790604b7ac00a1d670422ed2f9,
  0xf23f083aef1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51d92b276717a84b3d69811d0470bd3466ecf05a77d8058069ce09c0927706d6100300004c12c448791f841d778ef20c096f580143ace0845da,
  0xb456418cd3b0157e6d043e0f93dc7ab0b0140001302d1121e47e1075de3bc83025bd60050eb382117697c9825c05a07704001cad44f8a3b2564ece2f500d6bad15906334ec055f9bf56819fdbc9dc76d4a80600009816889,
  0x1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51d92b276717ad399ee3d58599ba274840580004c018168890f23f083aef1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51d92b276717adae,
  0x2117697c9825c05a0772f50800395a89f00c02c8a5f905b596690558d69a683270a3d4fea05d23e28f6c9593b389914600a6916c290d09b64a162bdb4a0b552db299b71784fa2664831941b00004c018168890f23f083aef,
  0x20c096f580143ace0845da5f2609701681dc100072b513e28ec9593b38bd405df92293482ad40a7f1ad4a269a0c9c28f5d24c88f4f883697f4927c2798af33aa826c016000130891461e47e1075de3bc83025bd60050eb38,
  0xb62a166197f52739d4d8211bc6b83a036a3c36cd58706d011c000261121e47e1075de3bc83025bd60050eb382117697c9825c05a07704001cad44f8a3b2564ece2f54c88f4f8c6306c0001302d00d594448791f841d778ef,
  0x1cbd423d11aa8948eb26a8ed43523a0395b200de0470000980500b9e33c2fe50605a01a72cc75a7376688890f23f083aef1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51d92b276717aa6c4ba8d8f350d,
  0x14764ac9d9c5eb7f023d24a1c948eb47648e436404022b26f0718f786811c0002601402e78cf0bf82243c8fc20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee05a01a72ae439f31d91841386c504f8a3b2564ece040,
  0x5de3bc83025bd60050eb382117697c9825c05a07704001cad44f8a3b2564ece2f5be8a701704b000098448791f841d778ef20c096f580143ace0845da5f2609701681dc0b40300b9cab90054f039f31e78b2308270d8a09f,
  0xbc0001304701402e63ad305b374035651121e47e1075de3bc83025bd60050eb382117697c9825c05a07704001cad44f8a3b2564ece2f54a4898eb1a809754ea92995413702a80004c11c0500b98e0b66ecd11121e47e107,
  0x4e60da81d1ec4ca146d9ab0e130d49ce75360846f1ae0e8da01b00004d4902382d00c02e7280a5a73c278cdd9a35947e0890f341e7c5e9c489ce9d286a3c36cd58700bd5486a067344d982f0004d540d42cc3a20a4d4ccdc,
  0xa853b93223d3e2a70109f44cc9063280b001372682930f80026197f0da000130891461e47e1075de3bc83025bd60050eb382117697c9825c05a0771e613e100072b546d64ac9d9c5ea974054f005a01a72a6c5a73c66ecd1,
  0xb4186c1b00006d4900580b00012c2acee06c0001300a016b4c16cdd9a201ab287c4f930d49ce708f396780890f23f083aef1de41812deb0028759c108bb4be4c12e02d03b82000e56a27c51d92b276717a85e0da9b139836,
  0x386c517aacf0800395a8251dd7b55800f5622dd592d30942eed05f9b953f30dd231632ee7c80f0000980580605a2243c8fc20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee0800395a89f146bd69ccd106c0d800460,
  0x1e11e6ecf0bec1f2738b13349fc2457f01e0001303601602816806aca3f04487908c2eed05f9b953f30dd231632ee7c8470000981b00b0140b403565bd60050e8890f23f19c108bb4be483aef1de418c13235c05a020ae4,
  0x2117697c9075de3bc831825c05a1918415c870d8a00a5a73743e26355202efb4e75ea0947709f14764ac9d9c0800395a80f66a99cb299a4ff4eabfa8da814fccea944b5158ae1760240480000b0140b4035651f82243c836,
  0x13e28ec9593b38100072b500c0281680f66a02eb2b23082b90e1b144ce5966ecf19e0b4e72df60f873e73aa94c60498c27eafea3a9d513a814fccea944b5158ae0ea8f70108681200009816806acb7ac00a1d1121e47e338,
  0x20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee0800395a89f14764ac9d9c5ea048230bb315682fcdca6300ba89bc22035754127eaf8048000265ea2243c8fc20ebbc7790604b7ac00a1d670422ed2f9304b80b40ee,
  0xf227ec9593b383f19c108bb4be55a9075de3bc83025304b80b40ee05a0180500b01e04a9ccd108c2ecc55a0630949131d6a26baa9f37361739a93a7e35025aaed549ecf0abfd7e53e0040002601e02c0500605a2243c8fc,
  0x682096ddb0a10c03c00026002706d36145b8b74500e1154ac9600290eed1d762bf04a71576b2a1e753c0580062e5f11b22600cd2459b5061ec38435cf2d0028000014228092925d91a01800026bd6bd40084043a038448a3,
  0xc1cb457fab74ce0d80032569cb896e2dd65cb48510b462cc1ae18876380b80032562e048432dcb86b4851012000004e0b1701603c0517c0242196e5c35a42881680004cd380797c666c698db01b587e559ae002400013317,
  0x488c21919c6144281642cc2ce53d7e2ef1de12c0023644c0182380004c2cda4ae7570b8982ae363a094779f961abf2bd31005059d582fb144ab05a2c806c0001703662c2cc20b4f05c0000082e64ad395c2e210cc74b408b,
  0x9816ae205c029a0825688ae0142b01441784331d2d022eebad10bc0001302d58a0b97100a682095848b30821542f00001411ec959cb260280002605ab9c172b85c4d2423b4104ad11a2828488c20fcd7a096ac02a800,
  0x6836ec128890000056e20c4045f1132305a42d9a62524af23044800540a7eaa07900147ab5a860ee0030554c554a1aba05e00148d8cda2630dce6a4f64dca7e93d540140b40002d5c40b80500a0000980534104a17add80a,
  0x11627c003096482198e96811671d668b7000d259e0b314e00044ac52f88991808d692b1059b02602c24b388663a28c00026112c7c12b4144c8c046b495882cd813016a0608b3b0813e00000a0c4049492bc8c11a00013089,
  0x5d505494c39ec9b94f879aa2028448005c402c0580011204817000002048171c10240000088913e7058b80f10c8991808d692c3c598890002255c2c513e28da2345050911580a2140b205b8b3082c20fcab429e12d64ae1,
  0x4823d5a4b4c1660fd87b4d5602185a2dd07e00000a19436991334931ea0000080b38203cbe0125b8b4af68eb0013ba93a691b2002a0cc59f0a6e77269aa0a79364da9857b94c294acb4e13e89f000c6005d7fafca129182d,
  0xa249c06ca9ba0f43145269a915d2aa2a107f648e0d93168d0412dbb688d15628b70508c922237082ac1840a01447e5642b429e4e09fc1f1120000080b024ab55c60fbda3d80000b0248f520d9c1ea2d00000b024c5c07a3d,
  0xc3748c4fa8da7d4f5b98d9a24a6d38507a18a2934d48ae95501faa1b24706c98b4682096ddb4468ab145b8284649111b841560c20500a23f2b215a14f2704fe0f83f000004133181ec02e8e8894fd86e9189f51b4fa9eb73,
  0x5ce218b431d20c0000581216c289830eb00002c092dd168b705b0a260c3ac43906168000058fc2f8b958e31e2c773d809681e4b988300004cd06dd8251f8000130461777887c0005a4c7cbe5bb168000008266303d805a7e,
  0x21a0005a2c521002c831073f2b998e8865ce3cd8131fbb45f0a7b445902888380004c2d05d846314f088400004c419588b41bc1d05d8461d6cd1642b429ebbd732c9116b9ca59276a841c000b458a38443dd71d6b25688f3,
  0x63a3cc432e71e60000082621a2d0058123837b58bdab10cc6d8d5ac10e7e5842c85a0b8160dad1e4420000260024345a00b112420839c162f6ac4330260374d8db1ab5859ce2b08582bc6e08890000047b00b024ac3035f3,
  0xbf15904916300148e910c7260145a88510014fa9ece624200273291a824500036f6c0d50768ef0003cd8133821a420832b11683ad9a2d156853d77ae61de22d738eb00043484106168b14799f92ce3ad680f30004205a2e6,
  0xbcc2cd7490d0169dda53045b7586b11ed42d1ca529c02ca0001310d210419588b458a3acfcae61e6c096231d10cb9d6f3081dc0957990b670429958295642258cda26302ec058469b35f49085105c9dea0cd2a73399820ac,
  0x5bcbcc85b38214caef30b321a02da5304ac4b6eb0c723da60800001168b107b00b02560d0a98e4c001c19c372fa000730e8a7c5a0000260024205a2c51d67e57331d10cb9c79b02588b797990b1dc09584338214cad2232a,
  0x328dbdb01913220001310d210419588b458a3acfcae61e6c096231d10cb9d6f3081dc0957990b6704299582956462844b19b442ec230ca7c386aae83faf8f106f99400009879b022102d1628eb3f2c74430ee04ab9973ac4,
  0x98840b458a3acfcae663a219739291e6c09622debcc43c77025610bcc85b38214cad2234421a419588295d26298c0461c6548b598e3221730fb9e0fa24db9bfa22512a2f24e2d6000130f36046298cda26302d05d846,
  0x4abcc85b38214cad2214fa834e5825dfac97a89ca9455251610994000098840b458a3acfcae663a219739291e6c09622debcc43c86906562c20770255e642d9c10a6560a4c500b024119ccb9e05edce2444715895e9c991,
  0x6c0e846fd7c07f6004b52305a0b81680004c4205a2c51d67e57331d10cb9c948f3604b116f5e621e3b8c50bb1ec02c090462d66440d19406711c5582f6ba3d8000261e6c085a0c0210b14759f95ccb118e8865ceb79840ee,
  0x10cb9d6f3081dc0957990b67042995a4429ec66d131817602c2302ec3748e910b12602b114cbb8322580002621a420832b1168b14759f95cc3cd812c463a21973ade6103b812af3216ce08532b052ac8c50896302ec05846,
  0x5a3d81680004c2d1a56006081700002621a420832b1168b14759f95cc3cd812c463a21973ade6103b812af3216ce08532b052b318cda208c5c0cc1683280b42e0966e6f0c1680004c3cd810b4180421628eb3f2b996231d,
  0x6336880581225217016d8342a9811d0df6e73501680004c00479b022102d1628eb3f2c74430ee04ab99622e75bcc217990b67042995a4468802c092574188c2480df000c66d10f36044205a2c51d67e57331d10cb9c9485c,
  0x12d86c65168984f60fe85c00009879b022102d1628eb3f2c74430ee04ab99622e75bcc217990b67042995a446885bc0d093c3e170000260023cd81108168b14759f963a218770255ccb1173ade610bcc85b38214cad22344,
  0x4cc66d131816802c9082ea837e2730960000980082d2102d1628eb3f2b998e8865ce3cd812c45bcbcc858ee04ac219c10a6569119510d20cb30c50896336898c0bb01611aaed3907f5f2be9212c6aac8a05c05c83077ce7
]
private def chunks0L_3 : List Nat := [
  0x304f14b461f7bc5f41680004c3cd81108168b14759f963a218770255ccb9d622de5e642d9c10a656c2044b18a3a0febfd7e4863d8b2d23a44a0c7b00004c2d2ac55d6083d800026169506fc53052802a7b550aa2a846f800,
  0x6336898c02d4ee5966c82d000226bed8007e3280017b138144000261ec0b48690820cac45a2c51d67e5730f3604b118e8865ceb79840ee04abcc85b38214cac14ab259862844b19b44c605d846a46144639301de270428ca,
  0x14212d842e7116170000266302d0058f36043d8168c00b8c1056564a462484b03f9bc37c173731b33d805299aa80b400319b44c605a00b242258174d212c000130f36046287b0461682ec842c51d67e58e8861dc14465089,
  0x9f986e7cc51a249c2b803f2295f01680004c17016cf34d34e98cda26303cd810b417602c230c01240bb0dd231633e4564bb0160001305c1e6c085a541a8134afc2941240005a10858a43405b1fbaf768be0b7688d1459841,
  0x3e2bed7c55739c90e0cad0a1ab81145053d14f29da995493482d0002d02e0f360402ed000b0000982e0f36044205a2c51d67e58e8861dc6285d846632c62d10891ec1440582d4ee5966c80b00017016d3a112c66d10b4,
  0x91c3000004116ac4d7e96416e0001355e613580208ac000098618bb0a81189392d6a22580000104c845012c4c2886444d5e6121057fa524ba9925608900021845b1d12400000a194228091323647b2744480025249d7783f,
  0x4c0f8208b75e8acaa710f0000041361462e2198db1ab587e5702c161047ad6dc421a0011308d46042000001496880fe48820c002b2d624ee3d80037351628ea08a3000098128a467a37c003fb93a6f0650000028653223d,
  0x68605cbe800be2ca96a8a12f6000130fcabcd15a22442d6001af3521c45940053aa7e2351816300009ad15906334ec66054186d5494800002218e0ac514828595b0d0804780059108010000026ae353859ab26122908a000,
  0x9d0a38ce8005debb8a7ae3570b887e345688b14432446135e8209f961066c005ae98e6680002626e181c1194000e65c10e73220016e2dd168385675d056553cc500004c005715a6c28705222dc5ba2a870ac05640a4c1000,
  0x1becf55902a0540001331d10cb9d7330904a3b97a00e216c9d942c73024500002604ac7c770f36043b8002e7bc8c585a8003f2b76f8ac829f769680f22c8b55812f116ac20521142f629000001570b8958606be66880051d,
  0x4cba8d880004c18c3180004c18030000002704d800004d578d700004c0941280004ccc4d580004cc10d40000020340680004c19c3380004d7d0c08000020f41e8000028546f80004c0380700004c1b03600004c10459825,
  0x286cef80004c1cc39800002864ed80004c1d83b00004d5e4eb00000201002000002814e600004d698e580004c0f01e000002808e38000026e0dc00004d7c8e280004c0c81900004d538e080004c1bc3780004cdb8d9800,
  0x20240480004c1382700004c0e01c00000284d0180000284501000003730ff80004c1182300004d5c8ff000003850fc000003770fa0000027f8f88000020440880000201c03800002838f6800003818f5800002830f3000,
  0x4c1d03a000002708e100004c1a43480004c15c2b80004c0bc1780004d65d0880004c1502a00004d7150780004d7f90700004d5c5060000036a50300004d76d0280004c04c098000027f0fe0000020080100004c12825000,
  0x1e0719029ab000b716e8b41c2b395900e0266ac130000028240080004c0400800004d8a90b00004d8a10a8000028690980004c0d01a00004c0e41c80004c1ac3580004c16c2d80004c1c03800004c0e81d00004c14829000,
  0x7942760c01443cd4a3709343400272ce44fa864002774fd378dc0003f0629711b82ab0ccaa800360c5ceca77631480eba17001334d831739a11ae6bb2a7a78a69582412001a79a2be2b41733084185ecbd8003f259ebd2f3,
  0x67cb59772e236060809b231e2afda3aed9853d14e9c948ca7a2fd52aa80749f37e392000130b459cb716e8e156553cc531f1f85f0e58a067cb5977325304b88d82d4bdebb1a3aed0f16429ddafb673bac31c89d8056cf57e,
  0x4c04d918f157e5997b15063e72c5033e5acbb9a83475dac943c590a776898cdae999311291920c04dcf04497be4304787a4349dcdc4dea3b68d47282afa72669291392000130b459cb716e8e156553cc531f1f85f0e58a0,
  0x140cf933afe5d8481a82d45dac94d30df4c086aa053f0c64e94a19c6f6e34dda7b88886c000261f8628be182168b396e2dd1c2ac809b236a0c94f32573330dd0d00010c2d16700e5b8b7470ab21f8628be1825c46c16a54f,
  0x4393326225238e6493f4ebc22664e121c0000987e18a2f86085a2ce5b8b7470ab2026c8da83254fb32d291c73249fa764ebbed360cc9c24380029d0fc3145f1711b05b8b7470ab2168b3aa782630404d918f157e5998f9cb,
  0xa814fd4a19c7461892d00004c3f0c517c3042d1672dc5ba38559013646d4192999384918001cd08cd28430fc3145f1711b00d87b1db21d0014eec84d90634e8130fc3145f0c10b459cb716e8e156404d91b5064ab4e70ce0,
  0x51b8326f60a4c4034352a44355d0d2a86a0ea60329a07560340053bb2136418d3a1f8628be2e2360b716e8e15642d16754f04c60809b231e2afcb33255a97bd56b1f3962819f2675fc2a9603504a471cc927e9bc9ec27a46,
  0x168b3aa782630404d918f157e870231cd43b58406bb63dd34a6f28d01a002b0d62a776430021c9b34e87e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf2ccc956a5ef55ac7ce58a067c99d7f0aa580d412d4c5,
  0xac358b052a4ae8a1ab859e552360e684a07ed28072e2360b5009b231e2afcb32f64cebf8552c076c7b8aed5c0ecde9c39f535f5faee87773ed9cc394213aeba150220ca0029dd909b34e8430fc3145f1711b05b8b7470ab2,
  0x4c2d1672dc5ba3855954f3962819f2d65dc6097659e5c46c009b231e2afcb32675fc481bd1f535f775d73971d8274000861f8628be31f5da0985a2ce5b8b7470ab2a9e72c5033e5acbb8c12eca776426cd3a51b3870060c,
  0x50d3b6bc2c3a9abe14b29aa3946277613aa663025000a776426cd3a51a2187e18a2f8b88d82dd5b872c500aa580c7d768e1565802b14e1ac20fc2560c39b8295257450d5c03286a13a1d83a57f094000430fc3145f18faed,
  0xaa85080004aa814fd4a00da77642e906543a9c300562ac2d206c5780d4a90350004d29ba9455353036000548a98a60350006954eec84f19e0b4e70e139c0a596506500003418b4aa776429d0863141290ecf19e0b4e11ce0,
  0x1a00035086168b396e2dd1c2acaa7826314c7c7e17c3962819f182026c8d33afe0955029f99c5c46c0552c00c4a51a553bb203c55f96608c7350ee00ac5585a42a63dc361db5ee28540e9427b0c93e1d41a10c80014c297,
  0x64b7bd56b1f3962819f2675fc2a9602d65d8481a83475dad2a6c80d0955029fa940c4670324f05a7385269cfc27380361ecc24a59db605bd805001389274e4dbfa61377170bb8996ca25644a568f47d442961b012d1b3824,
  0xd400169ce89cea4c32000a7eb756e53bb202f16998a64a2d1670e15643f0be1825c46c16a5ef027846adce7196fb9ea9040940029dd90a742185a2ce01cb716e8e15643f0c517c304b88d82d4a9e09809b231e2afcb32f6,
  0x338b88d80aa5801894a2d364ab52f7aad49b7b0010640d58466e2ca5529855145c2ec265b284a094002fe0b459c0396e2dd1c2ac87e18a2f8609711b05a953c130136463c55f9665ecd41929df4cc6b54dc32aa8611353a8,
  0x3602a9600621780396a0f157e5997b2ee094de4b28e212ae72121760940013be0110a0018c4c74f01a8000421f8628be18268e0529dd909e33c211826168b396e2dd1c2acaa7b1f3962819f2d6c241b009b234cebfaa053f,
  0x1f8628be2e2360b716e8e15642d16754f04c60809b231e2afcf606a10b348251cf094002a00fc3145f18faed304bb29dd909e14fd4a06a10b34af613a04c2d1672dc5ba3855954f3962819f2d6c241b009b234cebf8ce2e2,
  0x1402a960026168b3870ab2a9ec7d9f2d6304bb009b232403c576d40a7ea503104aa641b30906a7262149d4d2bd812800540a7ea529dd909e13c4068959a54d70984a094002fe60152a9eeaa4f44d42540053bb213c006886,
  0x8994b62a9851960029d53bb213c67842350c1aafe2d304c3f0c517c3042d1672dc5ba38559013646d42c2ce458d3b6a60cb00108d432c3594a8e68621ba4a3296d2c4d42640053bb213c0068861f8628be2e2360b756e1cb,
  0x2ba0026252d4faa66828d8000218c553a094665928261f85f0c10b459cb716e8e156404d91b504af4eec84f09e37f16980d63e72c5033e4cebf9711b0a9e3c55f9ec846a1865a4d39eb0d65099547340f1294c431dd4625b,
  0x168b3809b236a0360aeddf9866693e4f5a48a656354b2ba002b25635534c85a2ce5b8b7470ab2a9e098c531f1f85f0e58a067c60809b234cebf8d4d3bb214e9711b01e2afcb30aa580bb09006451b562b7ad9520e59d60ed,
  0x1592b1aa9a654e8d3d3bb213c278dfc5a60987e18a2f86085a2ce5b8b7470ab2026c8da815d52977e6199a4f9492872c653352cae800a75592b19a75b8b7470ab20de3f0c517c304bb18faed28d4eec84f09e37f169826,
  0x3a893a3a1610000987e18a2f86085a2ce5b8b7470ab2026c8da825b01cb88d82d4a9e3c55f9665ec669274742aa2c68895334313cbb00004c3f0c517c3042d1672dc5ba38559013646d4192ddf9866693e5244a45563a161,
  0x2187e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf09432eb25635534c8f131f3962819f2675fc6a69d1a70debb176946332c95a82573cd4eec84f09e37f16980d49a73cb0a941b018c9d37f37c868bb105,
  0x4c3f0c517c3042d1672dc5ba38559013646d41929a61be9810d0cb0000369d08604c3f0c517c3042d1672dc5ba38559013646d419284a1966986fa604341280004aa7421865d64ac6aa69915d50c585454de51aa46b30cb,
  0x8e85540053bb213c278d3a04c3f0c517c3042d1672dc5ba38559013646d414d15dac708c352965f0a1a775539db471631610000987e18a2f86085a2ce5b8b7470ab2026c8da832534f4153ea7c335491291c7324918ae800,
  0x17184e7c06727c9b1c897600012a9dd905a73c27880da742187e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf6a0c7ce58a067cc94f325733232cb0ce49a1591269cf0d4a5a79e133c47b13c477988938bd155,
  0x1f85f0e58a067cb59772ed98b3f3099d725a1503393e3cedf0bb800a7764169cdcb42b716e8e15655007e18a2f8b88d81cb1402a96053f0c4a5278026168b3aa7b1f67cb59771825d804d919201e2bb4cd4c40f81909d5d4,
  0x4c3f0c517c3042d1672dc5ba38559013646d4006b25a776427804a2aa615300df34cb4e6e5a12ec5dd3bcc65093a2c01df4cc6b61c9760015029fa949a54d709a9630a002a053f528218130b459cb716e8e156553cc531f,
  0x2aa0029dd909e003443026168b396e2dd1c2acaa798a63e3f0be1cb140cf96b2ee5c46c0552c0304bb009b232403c57684a2ab5029fa940c4614bb1a04ef3167c177c269b26206727c4e9c884a000b4e63cc64fa68000086,
  0x5642d16754f04c60809b231e2afcb331f3962819f2675fd5029f863528671d49760014e8130b459cb716e8e156553cc531f1f85f0e58a067cb59771825d804d919201e2bb465d40a7f3167c6010c64e94a6134d819c9f391,
  0x63e3f0be1cb140cf96b2ee30404d91a675fcb88d80aa580bb176955acaaa4d486e1625d8bbd244f930c3686450d89146d1e0e07c8a3d9e0421d0fab812aa0029dd90a757d93fce7afea34bb8001f8628be2e2360b716e8e1,
  0x1f8628be182168b396e2dd1c2ac809b236a0c94f32573326958c4c72ee750000261f8628be182168b396e2dd1c2ac809b236a0c95291c73250ccd2800a776416984a9a33743e4f001b4e843026168b396e2dd1c2acaa798a,
  0x5ba3855954f04c6298f8fc2f872c5033e30404d91a675fc12a68cdd2aa752a053f338a5176aec27418e9dd905a61f006ae23603c55f9665acbb8552c0240c62631d725a1510db8daca9e8d486e7527b80053bb20b4e9d026,
  0x304b3870ab2026c8d33afea9eb4c254d19ba1f0aa9d4a814fc31a943388687b4c73dc128000fc3145f1711b05b8b7470ab2168b3aa782630404d918f157e5998f9cb140cf933afe154b01549a90dcea50d00010c2d1672dc,
  0x34c32c27a7b2ec13c0031810c3f0c517c5c46c16e2dd1c2ac85a2cea9e098c10136463c55f9d73b3480f70001f8628be2e2360b756e1cb1402a9600e156415c2b5212aa0029dd9010c0985a18a63eb716e8fc2f872c5033e,
  0x59cb716e8e156553cc531f1f85f0e58a067cb59772ed24e11a9d00e304b88d82d4026c8c78abf2ccbd933afe68e91b060e431f419fb2694dc5a69539c0c663c0053a314c945a2ce5b8b7470ab21f85f0c12e2360b52f7aad,
  0xa0a8092ea954eb235f9539c1426145d292ec0002a18a64a2d1672dc5ba385590fc2f8609711b05a97bd5683068e05c02026a9ec7ce58a067cb59772ed24e118552c05d813eb2a7909863ea01760c64e8753842ec000130b4,
  0xa5554e829a1404976da2954eb235f9434b6d4504c0e4b714a5fb29b52818b081699bce76af898000b756e0c40a8629928b459c385590fc2f8609711b05a97bd5683068e05c0253a04c04d91b503965da7ba694dd3ba95553,
  0x9ef83027d40a6a18c9d06cc24e10020006303f0c517c5c46c29dd9008cec02a5215bab72900c42ab318c134702f6c2d9026168b3870ab2a9ec7ce58a067cb59772ed24e0396a0136463c55f9665ec2a96035064a9a5374ee,
  0x2f872c5033e5acbb97692739a118361ecc24de42780010c0985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbb97684a24e7342300da776429d325304b88d82d4bdeab5763183dcec0020300a85569052198c5d84c506,
  0x67cb59772ed09449ce684601b4eec853a5c46c0c10136463c55f966154b01a82d45d8c94022774a471cc9246a814fe9aa940c413c7b5394344eaf0b784fc6ed08c3faf8a080200010c0985a2ce5b8b7470ab2a9e6298f8fc,
  0xa7f3167c2940c482e9a84fa724e9c2b78c269b0dda69aa0685014422ec0029d0261686298fadc5ba3f0be1cb140cf8c12ce1c2ac809b234cebfaa7999a814fcce098000218130b459cb716e8e156553cc531f1f85f0e58a0,
  0x360a34ef2117715f41d82352539d2660c8bb5a30516950ca2d5f51ca3615c1180010c26002026168b396e2dd1c2acaa798a63e3f0be1cb140cf96b2ee5da128939cd08c035711b030404d918f157e598552c05d84816a540,
  0x5801894a026168b3aa7b1f67cb59772ed24e118071825a804d918f157e5997b325bdeab57612068e4e81db8504608c00564ac74c95498f000b716e8e15643f0c517c5c46c0e58a0154b0031294acb7850d03b000119bc5a5,
  0x466ed46a11afaa4a73e0cad163543269af74a01180010d4e8069761960985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbb97684a24e734231825d9576cf0743eade8dd8005b8b7470ab21f8628be2e236072c500aa,
  0x13b46c390230014db09a69a594b54b86600011a9dd90a746c15f96651a846bed7c5227d955bb89ce17f0656850d41ebd866a50ea1349a1aa017c00086a74034bb0cb130010251cd08d4eec80fc3145f1711b0529694c784f,
  0x2ec32eb2823314c94130fc2f86085a2ce5b8b7470ab2026c8da8257130012a7b1f3962819f2d65dcbb42512739a119711b01e2afc552c05d848133cdeaba6eecf57fbba1dd498764e0e2b0524d0cc78a28c79a389c713284,
  0x2ed4e8068cb0be198ddd7faba08d8f9cb140cf96b2ee5da49c233405093ec2a12d6ee1c800086a74034bb0cb1300102504fac958cc79a78a38868da704fb4703300008d4eec853a360a342fa1131f5f14885f00021a9d00d,
  0x1f85f0c12e2360b52f7aada9e09809b231e34e80684a39a2600217619617c33023aba6eebfd7e0ee9c039524a0ca0d504f60080004318a1f85f1712dc5ba385590b459d53c13182026c8c78b25360b52f7aad0947344c004,
  0x14728300410c0985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbb9711b030404d918f157ebb0902ed9874027b26e2821a569cc49989bc301373c15d1bf28a3cee45509e8aa403400086314c945a2ce5b8b7470ab2,
  0x154b0176d24a38034caa850ad4601184639a49c254c55153f4301373c0de006800314c7c132dc5ba3f0be1cb140cf992d184cab88d80e15642d16754f30404d918f157e599761204e6e0dcd1113111482500099932139823,
  0x98a129455128a35d1049aa0b0e9c2c0001f8628be2e2360b716e8e15642d16754f04c60809b231e2afcb32d4a7a798ccc3f0940000208604c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dc60809b234cebf9711b0,
  0xa069a544550a834f8d0a5d4b26662a85f00186c7e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf2ccb502c273ae86a8edc410b00018cda2c363f0c517c5c46c16e2dd1c2ac85a2cea9e098c10136463c55f966,
  0x4ceb88d80aa9089aa67c794f8932680690006298f8265b8b747e17c3962819f182168b3870ab2026c8d33ae23602a94427199f1e53e24c9a0198000261f8628be182168b396e2dd1c2ac809b236a0c7ce58a067cc967a50a,
  0x1cf06db08910b00007e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf2ccc7ce58a067cbb09038f74e3b03b00063368a685df9a82c7005651961c80018a63e0996e2dd1f85f0e58a067c6085a2ce1c2ac809b23,
  0x260b716e8e156415c020b459c039711b05a953c130136463c55f9665ec72c5033e5acbb933afe154b009032508c73493b7732875cdbd22c36655c1858a0f5e28b85f4d87a12f4c50947892c866ae81a466876044165c1132,
  0x4c2d16754f3962819f2d65dc04d91b5064a198ebb429a377d3c27d5a69d92634aac9782791a61be7f0c4c310cc0018ce1bb44b4e78cd0bbe1cb130b1c01346b2cd754571ebc503a9a198000861f8628be31f5da034c12ec,
  0x695592f01a61be1a6794c531a124f12591977629f3777063343c2532faf8e2f1700b0000130fc3145f0c10b459cb716e8e156404d91b5064a7f0c4a4b8621a40005810c3f0c517c63ebb4069825d84c16e2dd1c2ac82b804,
  0x2faf19f18a92e11783300001a010430b459c0396e2dd1c2ac87e18a2f8609711b05a953c130136463c55f9665ecc7ce58a067cb59772675fc2a9602ec240d41a3aed64a15c980580cd3c2d75a263275da14d19ad77d3c27d,
  0x9e49e0c684969419ab1d64244aa43480010c6298f8265b8b747e17c3962819f325168b3870ab2a9eb59772ed008d0a6b2595c46c0c10136463c55f9e2b5c0396a1665ed7bd761206a0d1cd30df4c032eec53e6eee0c66878,
  0x2fa1a40008604c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dcbb4231cd24eddc3b00010c0985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbba918545da010969d768460809b234cebf9711b0154b0169cd1,
  0x75f1d003a4e94f1dcdf09100148c2a0861f8628be31f5da0985a2ce5b8b7470ab2a9e72c5033e5acbb8969d70ecb4ed7004684038c12e2360b5009b231e2afcb32f66a0d1d92cd60d27892c98949713073970964fe80a08c,
  0x140cf96b2ee64b7bd56b5068ebb4068589874029185425a75da10765a7346d72786941a53b24c9e473cfe18913b4f52c891898050b84b201a000130fc3145f0c10b459cb716e8e156404d91b5064a95cccc4c13a000f1259
]
private def chunks0L_4 : List Nat := [
  0x3145f0c12e2360b52a7826026c8c78abf2ccbd992def55ad418f9cb140cf9a3cc49a22742a278a7ad292c891898050b84b20b000002086168b38072dc5ba385590fc3145f0c12e2360b52a7826026c8c78abf2ccbd98f9cb,
  0x930e805239ecb4d35dae3f862448a6fa3ca1e620583ae16000026168b396e2dd1c2acaa798a63e3f0be1cb140cf96b2ee304bb009b232403c576d07a369a0a50734e53baa806727ce5448800168b38072dc5ba385590fc,
  0xce4f9caaaa2220000208604c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dcbb5438703e451e6205425a75dbe89d0002187e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf39ec958f9cb140cf92680d,
  0x57e59933afe6a141ebbd76358aa953aa8a8d802b2e2234c982fe44d0ce619d5941000218130b459cb716e8e156553cc531f1f85f0e58a067cb59771825d804d919201e2bb6d131913b47937d07aef5d93426c2941ce77550,
  0xa06620002d3c01596e3aa22825040000410c0985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbb97685425a75eefb429a25d8004f15a662992b1f04cb716e8fc2f872c5033e49ab88d80e15642d16754f30404d918f1,
  0x5a61628f287989346ef85800003488ad39a934002058c362c439ddf551310c42870b000169e009a359543aa2a2e1cc0000d222b4e6a4d00b0010432dc5ba3855909d2ed492622854f862039aa828216000621aef3e139a6c,
  0x5b8b7470ab2168b3aa782630404d918f157e5996a27335476e209bb000218130b459cb716e8e156553cc531f1f85f0e58a067cb59772ed0a84b4eb8763580030dd17a2a9cca08009a130eefaa8a486214287300003402111,
  0x6463c55f9cf64a9340200e5a85997b2675fc2a96034732aa142b5203763dc3b194ae61ea80cfd1187892cc5b2e006849b61376000234c3a013db0626e9ee182e69de001478ddd07aef5d9362aaa066ec000fc3145f1711b0,
  0x67cb59772ed24e734230040c04dcf03781220000680410c3f0c517c5c46c02c270a3c504d61bb9873d8ef26b4de2442c0002826b29208604c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dcbb4938465c46c0c1013,
  0x314c7c7e17c3962819f2d65dcbb4939cd08c010071825c46c16a0136463c55f9665ecd4192b781ceebc3d459150d852c9a140497466c36a7c3e4ef0009873d9371bb000218130b459cb716e8e156553cc531f1f85f0e58a0,
  0x1c609711b05a804d918f157e5997b325bdeab533afe154b01a8347a493dd34ceea046eccaa850ad4827e8a83c4964d0a024ba7780381a86c39dfb88c2d35ccbe91096e2a0000919ee9a67708604c2d1672dc5ba3855954f,
  0x5c46c0552c098b3c83498d0929f4335640cc0004305898a2a2664f24ec1c8bb0580000353851e1222a0d661ba2f4494353d1500004880d4e0218130b459cb716e8e156553cc531f1f85f0e58a067cb59772ed24e73423004,
  0x5dc60809b236a0bb5929760a84b4ebb429a29e1a50664967f0c4a6faeeaa2b25e034c37e188660013c2d131910c0985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbb82a2ed0084b4ebb429a29e1a5182026c8d33afe,
  0x3c153d8f9cb140cf96b2ee5da4dc305a2632039711b05a83c55f9665ed7bda3b426aaf3ca9893192f7e6788c0f09e62dcce4b21a40000d0b13c2d131913b4780208604c2d1672dc5ba3855954f314c7c7e17c3962819f2d6,
  0x99092cc4a6f50a312bbd76987400a52740e4f3c3489b02f0740680004c3f0c517c3042d1672dc5ba38559013646d40880e38921c80052410cb756e4c818862a784cc312c94130fc2f86085a2ce1c2ac809b236a092c024c4,
  0x2f872c5033e5acbb8c12ec026c8c900f15da1600684624e24454500a0215c981ac70786c068000b00344318a64a2d1672dc5ba385590fc2f8609711b05a97bc13013646d4176347396c7d76cf0b5d6898c89da3c19a924cc,
  0x3962819f18259c3855901364699d7f54f34268ea8866000218130b459cb716e8e156553cc531f1f85f0e58a067cb59772ed24e119711b030404d918f157ebb0900767067642c00010c0985a2ce5b8b7470ab2a9e6298f8fc,
  0x13da61b2375f1d00381a49126e1a223421242510374c2e201b8000e419834a0286819800550aa2a843900004c3f0c517c3042d1672dc5ba38559013646d418f9cb140cf992a5d4bd5403480004c2d0c531f5b8b747e17c,
  0x2f86085a2ce5b8b7470ab2026c8da83254a4c66d1091a9ec7ce58a067cb59772ed24e734230045c46c078abf2ccb52f7aad4cebf8552c05d8481a38582613d8dd8720cd4c2aa24654268c344d399a964f112a06ee94ec837,
  0x122734230045c46c16a5ef55ac7ce58a067c99d7f54f1e2afda38370af3d8dd8720cd4c2aa24634734e66a593c49ddd900703526d1185809e3da602994b728a1a21006e002b25635321600000d10c628d631832471c130fc,
  0x168b396e2dd1c2ac809b236a0c95292e236153c78abf63e72c5033e9873d8dda4c4d619a965304b278a3a1d9a06a293954ca2c9c04d80001a218c51ac630648e38261f85f0c10b459cb716e8e156404d91b5064a9498cda2,
  0x943666a4cd4b2789263b200e06a4645b4462a2a9a1e97d27d2da10920128000fc3145f1711b05b8b7470ab2168b3aa782630404d918f157e5998f9cb140cf933afe154b01359a30d0e9454000314c60c91c704c3f0be182,
  0x4c3f0c517c3042d1672dc5ba38559013646d41929a14049761a0a8000c66d13180949a685553aa4a842500008c629928b459cb716e8e15643f0be1825c46c16a5ef55b53c130136463c55fb5063e72c5033e68f4c2aa246,
  0x646d4192a5238f0d0250001227340680410c3f0c517c5c46c16e2dd1c2ac85a2cea9e098c10136463c55fb505d8c7d76b25358c658c5a24a471cc903713615c980763b2128544ee1b29a5235504d93490ba9843b5841b800,
  0x39a2441bcf74d26ee7709b09554ea926ec073413be1d06e000c519204c3f0be182168b396e2dd1c2ac809b236a0c94d0a024ba1282500010c3f0c517c5c46c2d71ee2aaec04d80004c3f0c517c3042d1672dc5ba38559013,
  0x509476bfa7e15000006886314648e38261f85f0c10b459cb716e8e156404d91b5064a9481b80401cb88d82d4a9e3c55f9665ecc7ce58a067cb59772ec5db310301373c0de07144921843a784d449a91a6b89b00003443046,
  0x5c46c16a54f04c04d918f157e5997b31f3962819f2d65dc388c4c160920007e18a2f8b88d82dd5b872c500aa5806085a2ce1c2ac809b2304cb4c158498933c8c482b0002a2efa7d5a76898ca786955913b8a80013466ea8e,
  0xdedfcf61be3e0d2a34a7712758dac89a093350cea7e3708b401428930410248001f8628be18268e051928b459cb716e8e1564b88d82d4bdeab413013646d4024c490584320b0490002d16700e5b8b7470ab21f8628be182,
  0x5734024cdd1eca395486e353474d7a7eaff5faee8757580ac0008606e034130fc3145f0c10b459cb716e8e156404d91b5064a948c909b057341a3814009310f054f63e72c5033e5acbb9769370c0b88d82d4bdeab576146,
  0x3962819f2d65dcbb4544c39ecb4ed13190a84b4ebb429a29e1a5277ac816059066aa81240000d10c628c90261f85f0c10b459cb716e8e156404d91b5064a9481b8045c46c2a78f157e5998f9cb140cf933afe154b026209b,
  0x2ccbd9a83254a471cc9049056542248665a73c26a1cf48d35c0680010c0987e18a2f86085a2ce5b8b7470ab2026c8da832539292c3300001a218c519238e0987e17c3042d1672dc5ba38559013646d4192a5206e012a7b1f,
  0x5db31d69cf00a84b4ebcc6685344351a020b372f00cb1bea126c5419d0934e7a92761600011df4cd2a01580006e0358c5ae98e5d96980d0000dc06886168b38072dc5ba385590fc3145f0c12e2360b52a7826026c8c78abf,
  0x2f872c5033e304b3870ab2026c8d33afe5c46c0552c0a9f5069ca940c467027d64ac68681b800063306d731801a01043026168b396e2dd1c2acaa798a63e3f0be1cb140cf96b2ee64a609711b05a97bd568136463c55fb50,
  0x1f8628be182168b396e2dd1c2ac809b236a0c958c5ae9820ac489ac9ef48290a6950b3ba6326eaa66850125d06e7992b99986c0ac0002b122c60d64f74d33b818daea4148542cc64dd54d4a80d10c0985a18a63eb716e8fc,
  0x3cc628cc82b64a0987e17c3042d1672dc5ba38559013646d412b9a59ee9a677037a0f54aa9a864dd80e8f0cb4e01630e84f9b9631500490000987e18a2f86085a2ce5b8b7470ab2026c8da83253428092ec3606e00043026,
  0x3962819f2d65dcbb493846056010071825c46c16a0136463c55f9665ec99d7f3505d8d1d929e64ae664d284935948e9161b0ae4c0ca87636f0fe894514e141ebc0370bf3b92f2698aa610b999197c0681b80010c03448b73,
  0x80396a0f157e5997b2ec240d41a3cee4d33dc34d50358c66d1049224e16f64c59a49dd4c21dac21240031f64b154c217373b2faf609398ad792919214d11c2480001a245b988604c2d1672dc5ba3855954f314c7c7e17c,
  0x5fc03448837a82671711b0154b00312941e2afcb350135948e9161b0ae655d184f0002185a2ce5b8b7470ab2a9e098c531f1f85f0e58a067c60809b234cebf80689106f504ce2e23602a960062528dcd6b2ee5da49c2302b,
  0x1c2ac85a2cea9e098c10136463c55f96663e72c5033e4cebf8552c01220dea0a940c467024d304d354aa99a30d0a85d403700013c158860921282480010c2d1672dc5ba3855954f04c6298f8fc2f872c5033e30404d91a67,
  0x154b0070ab29a3362a0d3052818a6b04952cd293bd64ac6868248001f8628be2e2360b716e8e15642d16754f04c60809b231e2afcb331f3962819f2675fc2a960552aa7834d18687501240000d10c3f0c517c5c46c16e2dd,
  0x30404d918f157e5998f9cb140cf976120750e44748660007f0c4c2f0be000021e001a2187e18a2f8c7d769825d84e96e2dd1c2ac831826168b3aa79cb140cf96b2ee0ce4f8f3b7e09e0027c0fc3145f1711b05bab70e58a0,
  0xd20005a2ce01cb716e8e15643f0c517c304b88d82d4a9e09809b231e2afcb32f663e72c5033e5acbb97612068ec95269cf0bf3c45e5fc4d41982101d6f05949209383c1a4000fc3145f1711b05b8b7470ab2168b3aa7826,
  0x3c03f0c517c63ebb4c12ec274b716e8e156418e7c19238e0985a2ce026c8da83254a413eaa0699e53493b8754ed7f3014ec9d6a4c348009853393d8750000987e18a2f86085a2ce5b8b7470ab2026c8da83250d33c12585f,
  0x68e934e7c478e85a4711d96f1428010179101d4004f29a49b53be029d93ad49869000034430fc3145f18faed304bb0158370924e96e2dd1c2ac831ae236072c500aa5801a677552aa6a84340660cc0000208601a0ac1b849,
  0x32471c130b459c04d91b5064a948e58a067c99d7f2e23602a96054f9dd54d509a30d0e88348759e092c2f8750002d16700e5b8b7470ab21f8628be1825c46c16a54f04c04d918f157e5997b31f3962819f2d65dcc96f7aad,
  0x140cf8c10b459c385590136461992c294a5c1d576aec27418e7c1926a0c95292675fcb88d80aa58153da39a30d01a6279186fc720403581270810f45b49a916780680003f0c517c63ebb4c12ec0924e96e2dd1c2ac831cf8,
  0x140cf8c10b459c38559013646961711b0a9e3c55fb250d33c67826a49a73e3a1d9a069cd44d4b0ec000130fc3145f0c10b459cb716e8e156404d91b5064a92c2f8690002180682b06e010249e0314c7c132dc5ba3f0be1cb,
  0xac4318a9f0648e38261f85f0c10b459cb716e8e156404d91b5064a9481b80d008c7ce58a067c124f00664b0a529707509e2444d0760e41a0248009a53b13bd864fd6044d00051d7dc48800314c7c132dc5ba3f0be1cb,
  0xc6010072e2360b5078abf2ccbd8abad65dc39c15cf832471da83254a40dc34cf033a9f83458f4eed2a7086c3d9849bf8750009cc3351eae8a1c3400004c3f0c517c3042d1672dc5ba38559013646d41929aa3b69921a866,
  0xdc1580d008218130b4314c7d6e2dd1f85f0e58a067c609670e156404d91a675fd53e7c0493395043a89a51ca4e8ed7f4fc1240000d10cb716e8e15642d16754f04c6298f8fc2f872c5033e30404d91a675fc124ce541,
  0x168b396e2dd1c2ac809b236a0c95291c7324919b98750ec298344ec9e01a4340004fc1da8eda351ca0abecf453a1d8000a69d81a2b82875195dc3400051ca4ebf8a60017754028eb0026c0027e52368c3b000aa555027875,
  0xa0e034535809d82f03a8c49e29a939cddc4d5b2a42a255613eae55353432400068a0e9cc1b9114df5d0620009bb3c274da24dec668f287aeb5d1454c299ca01522a6a4958d3c0bc0001241b82b01a010430261f8628be182,
  0x1781d4624f14d42187e18a2f8b88d82dc5ba385590b459d53c13182026c8c78abf39e9ccf031f5dabb09d06301cb50b32f664b7bd569cb1402a9604cd76410c228c950f47aa31aa09eeaea80e92b4df8218000080dc24868,
  0x64a6a8eda6408a676d126f633330eb85425adec2280004c3f0c517c3042d1672dc5ba38559013646d41929df4cc6b61d0450001a28384906e034020a6b013b05e273086a1a8f57450e10c0000406e1243450701a29ac04ec,
  0x4c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dcbb4eb85425adec5e000a3ca1e8ed6851c1d400043008780068861f8628be31f5da6097613a5b8b7470ab20c61a28383704c2d16754f3962819f2d65dc04d91b50,
  0x24410c00319a476893ead39e33c270423197590228000d00dc0680410c0987e18a2f86085a2ce5b8b7470ab2026c8da82ec63ebb59286327478021845a3ca1eba575a9b6898c8753be998d68bc9987f12598986410c00086,
  0xdc0208604c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dcbb68f09dae95d6a6d90b8d3bee45450ce4f8f3b7c08a0001b80d10c1243450708731268b7350d47822a7813ad2aba575196a2ab25639ac9f552273,
  0x52a1240034a6e60985a18a63eb716e8fc2f872c5033e304b3870ab2026c8d33afe5c46c0552c0a9ea1951541ac958d4a0623388683400010c0985a2ce5b8b7470ab2a9e6298f8fc2f872c5033e5acbb97686727c79dbe049,
  0xa9e72c5033e5acbb896b4b08a1a1a5049197592b1a7d54f46c2480010c0341bcd19889e1b99d70a83f0c517c63ebb4130b459cb716e8e156553ce58a067cb597712d6961143434a087362a0a9451735a8ddec4fa126b24ee,
  0xce4f93638e08a00006b7306f3466208604c2d1672dc5ba3855954f314c7c7e17c3962819f2d65dcbb4eb85425a9e1a58450d0126bb57813a1140008601a0de68cc44f0dcceb8541f8628be31f5da0985a2ce5b8b7470ab2,
  0x750e44c21158981140000d6e60de68cc4086218130b459cb716e8e156553cc531f1f85f0e58a067cb59772e23602a9601825d804d919201e2bb422b19a4748b0dda20ac9f4982d39e33c26e2845073a2c029b51b3bafe4d8,
  0x10c1b82b01a2185a2ce01cb716e8e15643f0c517c304b88d82d4a9e09809b231e2afcb32f663e72c5033e5acbb933afe154b01761206a0bb592b7308a948e399209491a774d8a821a54a0623393c6785fc4d89343393e,
  0x9997456d26fa3c1980000408a780068861f8628be31f5da6097613a5b8b7470ab20c610c1b82b04c2d167013646d4192a5238e648254ee09e126785a26322f2e8ada0cd478158009a42693b8a6b0c15800550bf89b279049,
  0xa3c6a8eda6487027400066056010229e001a2187e18a2f8c7d769825d84e96e2dd1c2ac83184306f689343199982f034800056010229e001a2187e18a2f8c7d769825d84e96e2dd1c2ac83184306f3b8278499e16898c8bc,
  0x4e740c27e1b178010000370d33c021ad30561980204533aa6ec226c01a2a939d0314d6004318a64a0987e17c3042d1672dc5ba38559013646d412ea023434904e84fa8ca1d4056c09e0005357050ea32bb8aa000c96e8ada,
  0xc96889a14049744e8450003503393e6b010c004eeaa03503393e6b00dc0051eae8a1c1580018615096b5501a000432dc5ba3f0c50e163e5f1592ed304bb00200d06e10c22863274780158660d2b4e7819d537611360aa,
  0xb676d2db05f3716e03a8b4000c952585f0be0018c19a01a2740019d9e0c95291c73249f8534ec4e60acd51db4c90d443000a0e2a94d8690013329214f47e08d39a2750a4ba7826fa3ca1ebaaaa29107033000bae2eeeb04f,
  0x36066f045d7142384512c81a01809b83713a2f0620691933c0a0a7301b5182284308a0028f62650e32c001370c07e2d131901b3303326f0563240019d0eb606d7db8b696d8620001686744327e1542f00019238ec95295af,
  0x1e2002eb8d0c10384fc31f2f8d10512c81436acd819b68b7699286026e0dc2789d178310348c95a73c6780cb35476d320e214d61139845a06a1f0dd6c01a26e92045000c94efa6635b0e87100009f7698f9f82f8d15a25ab,
  0x2480028f270ae8462944f44d386e830962400014a28aa7e4600051e29eb4e78cf0bb288539d03c378986d87028e4469228544e4ba0691500030c2a12d6ae444003253428092ec3821c001929aa3b6991434f83428092ec38,
  0x20118e0495a22d14caa800c22e26b7a9c5195c0a500008b4eec853ac1175c709f863e5f1a20a2590286d59b0336d16ed3252486a8eda6450c3c6775504d33c0320e2712a726ed3c30ad29511240014eec853a24045662d85,
  0x9e0886ecab8682c96193d887a0b03c1a62b83ab0cbf8a6a07c0f80035ac940231f6122cda4a663be09820dab360c7b045d73f05f1a20a1610385919c659859d7e180682b847119630e57cbc9a486524e1ea4d4928d46f9bd,
  0x3c6a51a2d3bb213baa82699e33c1108671a0385919c65986015c028562c940f95130cea01901b8b693524c5303e0030400463ec24135d71c27e0be344144b20c00b30b9768208a16116acd831e646719029f468b4eec84f1,
  0x82285845ab360c79919c640a7d170b4908b4fcf1a9468b4eec84f19e0886ecd3a1a0b30fc99b64a8210a01f1cc5c41bbf706472244a4d49320c0f800008c7d84826b566c18f041c1175cfc17c688285842e1166d2422d3f,
  0x5f87e4c04838a6568bb0001cc5c5fb9660000118fb0916609820dab360c7b045d73f05f1a20a1610385919c659859d7e1f964a540e443249a9264195f0013baa8269c100118fb0904d75c709f82f8d10512c83002cc2e5da,
  0xa0f4e8208a16116acd831e646719661800b881592d3f98aa50f1dd23e8194a51df4cc6b40f9554aa97caf9662f29352497603e0025447737a5e40000463ec24598260836acd831ec1175cfc17c688285840e164671966167,
  0x2f866e775501a819c9f2690c807d46955ae0a32bb87028e36dad01f000a7149d7f2aa000a7d33a6451154a3b8285280031f008c24131f82f8d15708b36921169dd909dd54134cf16893c110e08bae384512c8bb576432124,
  0x6ea07c00124a0e1169dd90a756acd831f3f05f0cdb253428092e95fa7f3f262a949e85e68da85a4825832065536a56c717d000a3145d782f200192a573cc6661b15f0000118fae161209859b492481169dd90a756acd81f8,
  0x63e7e0be19b27c19c6a53a64aa30c3d77c426a8eda641c455708cdda79370c2b4a3409dc710000e051c6db5a30e0028f6260e036dba9820000118fae161209859b4908b4eec817d9dd5400fa691a819e8f4f19e1898380db,
  0x42a4b4ca80008b4eec853ab566c18f9f82f866e775504d23503393e9e33c0321821c4634c8a7e6306690a92d1c40029dd904d33c169955c233769e4dc30ad28d02773220014328d2ab5c0c6800a77641348649e0b4ed59b0
]
private def chunks0L_5 : List Nat := [
  0x3460000231f6122cc13041b566c18f608bae7e0be344142c2070b2338cb30b3afc336b84191162cade03c165000c94cc9c23380029dd90a756acd831f3f05f0cdb254d2190caa5238e6493f191332708cb00027c9a58c19a,
  0x1cc5c4b340c0f05409585182e1440000463ec24135ab360ae19282c63c107045d73f05f1a20a1610b8459b4908b4e8ce53f3c6a500f8e21a0596199761f2924d19172ca0000231f612098fc6082f8d10515ab360f4204080,
  0xc7c0230904c7e0be3455c22cda4845a7764278b449e0887045d71c2289645dabb21916981fa74106d59b063c2858432338cb30b3afc3001710294f570d0592a5238e648ce53fc22e254a1e39d73d0fa22891093416165,
  0x9e33c110acc2cebf0141161cc3e6181513085d8a996e7ec5d8003a57b2730bb0006300118fb0916609820dab360c7b045d73f05f1a20a1610385919c659859d7e36a0f02e5bb95336c595e58e61f2f64b30001d23f5ed165,
  0x688285840e1646719661675f854cdb1652ca0000231f61209ad59b0570c96eb8d05c22cda4845a754eec801f1c5820709f82f8d10512c8bb576569cc6334c60618543364b4b302c300170208a1610c79919c640a7d021345,
  0x9e2d1278221c1175c708a259176aecad303e38a9d0d0b566c0cd85163066a630c30a84b4b30422caf14bb4ec9d6a4c28800008c7d848263f01e05cb561d2595b13f62dc5940000463ec24598260836acd831ec1175cfc17c,
  0x1c41169dd90a7575c686081c27e0be344144b22d59b0336d16ed3255a73c678064bb288428a7e51b8098c19a98c30c2a12d2cc108b2bc522c3987c9764326986fa6086e1080031f008c24131f82f8d15708b36921169dd90,
  0x3f05f1a2228c1175c708a25906005985cbb410450b08b566c18f32338c814e619b5c22585d84659859d7e1f95700a158b4564af65f49533240c690b6a544a14184d298d178f89b4036ecc28800008c7d70b0904c2cda481f,
  0x688285840e1646719661675f8289641800b976902ab8050ac4cdb45682c944b506a1a9c1461cc45147abbe2135476d3253f21ca50f1d540a21e862d053d31c0b981d43c25dd43db037256461fb4a53182880063e01184826,
  0x166d25929653468092ec342cc0007e9178685940001f008c7d70b0904c2cda4845a74c948b0e61f21458c25238e64a198510000118fae161209859b4908b4e87c8e622c1080f9961c54eec85d71a0106d59b063d820fc17c,
  0xbb46582104624e2ec28b522ecc604b506a1b4853828c4504bb10bc5a7e1e8f181b7f41080053a008c7d84826083822eb9f82f8d1050b08b566c18f0b3692c95291c73246729f9e32cc5d8001663423a4d19660000118fb09,
  0x64a948e39923386700053bb214e84b2d30c9890bba8dae069000548a0c25aa6976000a302de214e051c6d99a2221440000463eb8584826166d240f8e208b4eaeb8d0083820fc17c688285840e1144b2158dab360c78cdb45,
  0x33866592a57a77640135d71a0106d59b063d820fc17c688285840e1646719661675f8289641800b976902ab8336d05708513354869004624e2ed4292e3988a1e2cc69190303d0302d2dddec1b40f40029d00d34814428800,
  0x2698846d87022207c0000463ec24598260836acd831ec1175cfc17c688285840e1646719661675f8289641800b976902ab8336b859299aa4348023127176a14971cc45131a46030ae6540da3d80600000231f6122cda4d3a,
  0x9866ef065060f4002d731812cb4eef9779ba10800608008c7d84826bae384fc17c68828964180166172ed041142c22d59b063cc8ce3205336d2570b251a01169dd3ab2007c214f3a50a5106d3f4ae6651919c0f40c0d228c,
  0x99010c331d1a389a3112870e61980014f63e5f1a234563368969cf19e17666a2213390470da329e86a4000cc26e1802100d63368969cc3bbf350544dd51b4894702134a0018c07a0841809b8cc01a108004c133548690285,
  0x34a6b169cd40cc1980004f199822eb8e13f0c7cbe344144b2050dab36066da2dda168326665074d06b0004d09876acd831f3f05f0cd84f1981809b837084310d2e08bae385a20a2590285a2dda339492662854f94367a503,
  0xa547454d62235e002685ab360c7cfc17c336c944b5df163802b29a61be9821b9af0014e8ce53bb2053d8f97c688d14d4ad39e33c2eccc3443045194f450b492ef9779ba694005ab360c7cfc17c3361083013719813c1b8c4,
  0x4049761b1be0014eec84f09e3891619b70014e8cc9e664a95e9dd90b566c18f9f82f866cd7e0cc146daa8176c373d228d073428092ec3635e00134a6ea546d80053a33279992a57a7764261cd035f49142a7ca1b3d134cee,
  0x5a73c67858534b30e682213e8456839be9dd5406a06727c608989c93965d4ad1868609265e81c464efa7a1dc50ae01ffd1a044088000288a89265881c464ea0e58005353754e2a0a3b5fd469c90016154311522a001929a1,
  0x5369a169cf19e13426a0cb1e36394ab4a9c372cba80003e0118fb0916609820dab360c7b045d73f05f1a20a1610385919c659859d7e0a25906002e5da40a7e55c02856266da2b495c2c9421066a774eac82573cc664ce1af,
  0x8c7d84826b566c0fc17c3362cda4ae164a07c115400c04dc6604f13a0dc62175168948e39924fcb4e78cf09a135c65986a5e724ed9aa4c90d40f8009e13c6c7a776953856529a392001929a14049761a1860015027c4c5,
  0x154aa99e96fcff40f1cd0007e30431f2f8d10515ab36066eeb965338dcce680d988118938bb6a459400608bae384fc31f2f8d10512c81437698c9a9b4483ce6800aa707c4b9cb0014c1e80431ad54cb28001d259411000,
  0x1c27e0be344144b20c005cbb410450b08b566c18f32338c8155899b68ad04ce53a6e74f43e8933da734e7959378720403da3ae0510f37893449c479a90280018fb0904d6acd81f82f866d70bf78d449ceb8006fcff40e9cf,
  0x6122cda4b254a409ad59b063c107045d73f05f1a20a16107e4708a2590ae014341bb49a433cc49a33614b05f694b4e785d94ef77d1153552878c49bbe7ee720d4800008c7d70b0904c2cda481f64a948e3992044597045d7,
  0x144b22ed0b3692c95291c7324050b4165a7b4f89c0140003e4894332ca0000231f6122cda4b254a471cc902203e09820e08bae7e0be344142c22d59b063cb84b2814a606a6a9553a567a43ec080280000fd4132471c0231f,
  0x1c27e0be344144b20208a16116acd831e64671966168982594890f9b5cc60cddda5c24e2a0a32352339ec83015673c005ae6301e84b4d15a777cd480003f8200231f61209aeb8e10827e0be344142c22d59b063cc8ce32cc,
  0xc1009aeb8e13f05f1a20a259010450b08b566c18f32338cb300f9683f2ae01419b5c2c94b29cfa593d0caa54aa554e941e9156f64eb87d156001df48306875c005ae04c2ac634c498c9b855800008c7d848b3693820135d7,
  0x5c2c9696195aa554e941e91ac73c0f3641d25d1fd81e0013d01a01e7f717c74a548a60780000463ec24135ab360c7820e08bae7e0be344142c20fcab805038558b456821f449bbe8dc078e7800008c7d848b3693304890f9,
  0x2d00c6d7318337769708ab2dc0789c5414646a6460ce06025a689054a06986fbcd03c0000a318008c7d848b304c106d59b063d822eb9f82f8d1050b081c2c8ce32cc2cebf0cd8e42dc54da4cc12242896401f2d060158b45,
  0x2f8d10512c83002cc2e5da082285845ab360c79919c640a66da4ae164a4480f1cca4025a6886a340416f01a61bef340f000008c7d848b3692052609121f3820135d71c27e0be344144b20208a16116acd831e6467196601f,
  0x600d2624f7a429a542d5398c9b80a0003f08a2d73181c22896400d12c4b668ad39e33c2ec86a20b77d10a7b19d03299093068002d7318a413d00689619d34569ddf0600000a0319836b98c01fc100118fb0904d75c709f8,
  0x550a9ebc5753b66a932435060002d59b063e7e0be19b64b3baa826932b31268a5238e6494b34a4ef58eb229a4fb415542a7af15d4ed9aa4c90d40f00003e0118fb0904d6acd81f82f866da234568376aebae1c10052d701e,
  0x9a22acb729a3533556999cbbf372a0aa05242e0d4800b456bd8cdb34f09deb21a90002ae6899238ec9529554a60671b9cd5bbe17d36cf22dc00268d530609e14b319a61688ce4d5156000c91c764a949a5277ac75913ed05,
  0x63d822ebb44142c2070b2338cb30b3afc144b20c005cbb48155c02868273e96554a607b4f499c4640ce19d3a91839cab819450ff68517303ae94ab800b566c18f9f82f866d34a6ec0754826858c3a7fa685396e6670e7800,
  0x1c2c8ce32cc2cebf0512c8300172ed20529eae0cdb4135255ea9a69a594c0f699c4640ce19d3a6e723073cf683e064e58c72e6075b10140000118fb0904d6acd81f82f866d708b369207c0f1a912c648e3b254a40880a041,
  0x32aa16a9cc64dc39c0001f008c7d84826b566c0fc17c3362cda4ae10293127ba69aa554d376034ee1630e9fe9a14e5b999c0280000231f6122cda4ae104c07c0f19238ec9529022028106d59b063d822eb9f82f8d1050b08,
  0x35a00192a523250d0ab80003e0118fb0904d6acd81f82f866c59b495c2c940a318b5d304188e712d3456986a340416efcc6bc1370d30df5093a0abd805255052b9e63330dc0a00064a77d331ad87255c005ae9893de90d20,
  0x3cc666771be3ae0000f80463ec24135ab3607e0be19b166d2570b2503c050d0a024ba55d8c4c106257d4ad39396258ff4f7a43482b256350aa6a82aa854f452bc1db3549921c014001310829cb00071cab9570000c482a95,
  0x2bf4f8f000029ec967bd01a489a6771d94ae798cc9bea0ea1a28d1e9e89c11392e50b82aba23e5545220e1de00149280cf76e74f69f1bb50b40d4428aa395d9381d90016acd831f3f05f0cdb256313044b4f7a0239d34a57,
  0x25a8549f1e700176b045d71c27e18f97c6882896414f1436acd819b68a7784b523c373d281d0a4d3540f0541a60a51189383c4a55a51feac35891d944553088ef000a734e13e9e200186d92d125149c283d783428092ea88,
  0x36066da2dda64b4f6942573cc666e31beb2141c8a9e700077a68cc4b566c18f9f82f866ea0cf898a79e6aad3bbea52964f4c369e1a51e89dca56b25635349f682aa854f5e2ba8f11e200096a1527c7a0005a24d0c6677550,
  0xac958e6aa7d5529a0911e900077a68cc44f0d2878dab360c7cfc17c336c94f41e73d26850125d52a57eb237316479c0034aa0f54aa9a8a0b15195157428e36c381113d2002778f13bd822eb8e13f0c7cbe344144b2050dab,
  0x3c4ef3253cec670dda29e940e6acf0b0a7b539a5733341cdf1e70003c4ef4d19896acd831f3f05f0cda7869479e961e9a0f551455483d8a8a8f1471b61c0889e70015902c27da207b00034a9a3311929a14049754a95f,
  0x9e33c2c2a6abf89b2e4867a0e6094301f0018200231f61209aeb8e13f05f1a20a25906005985cbb410450b08b566c18f32338c814cdb495c207c0a1de9883c4f3ceeaa07a06a06727cc670dda29e940e894d5a9a61f05014,
  0x3dcf381a8092be5680000463ec24135d7a473dc63841c107e0be344142c22d59b063d488ed61b0282cc70b2338cb30b3afc144b20c005cbb481558b456acf380c2034d8fee6115a46510e4d2073dc0007b8e51ca002774d5,
  0x27e56800523008c7d84826083822eb9f82f8d1050b08b566c18f5223b4c66d13189dc050598e1646719661675f8289642b157066da2dda692b859281f08c49c5d8d94d295cf31999ef5446393f46e395e3351030fecad080,
  0x36a231ecc5b0fa3d0004309125a4f900064a7d1259898607c0004eea033144b1e89a37ecf70009dc0500231f61209aed608bae384fc17c6882896414f142d158ce1bb4456aa0cf898a8e1364f09849a54a2312701caa8c1f,
  0x64b3100f8c325a7a2d7590a4f4ed2b9e63327c2795fc9ac8c87a10c78c2303c46a8061f4a99b57b223000590a776b80231f6122cc13041b566c18f608bae7e0be344142c2070b2338cb30b3afc144d04f91b21e900de3153,
  0x11e541ae81700154aa9aa11e80000231f61209ad59b03f05f0cdae19dc5684626912d3dc46000008c7d70b0904d6acd81f82f866cad1ee9dc0505984163d822ebb44142c2070b2338cb30b3afc144b20c005cbb4815a0b49,
  0x4c2eed59b03f05f0cdae124e118460141661058f608baed1050b081c2c8ce32cc2cebf0512c8300172ed205570d05a4b2512d3de80d244d23d0d0a024ba8e0afd3a6e74f69f1bb3da8c89c1da91e0cda907d8dede00b96c,
  0x3f05f0cdae124e1185984163d822ebb44142c2070b2338cb30b3afc144b2158ab868b769a4b252be0cdb9d3da7d35107a322701f5bc1503685687196d7f45680035d7ae0607bbfa2b40030dd019fb460f010c0000118fb09,
  0x360c7a919da633689708b369275c460141c2289641800b9769919c640ac96864f3a046850125d4709c0860c736457cad53d3da8ca4790c0014318cda2c3748ea0cc5c1b3094a1e2530a566f9b20000118fb0904c2eed59b0,
  0xb44b8459b493ae2300a0e1144b20c005cbb4c8ce320568ac94f6a323c06850125d36457cad53a2b4000a7d07aa91455093f46edce9f41f270780002024ba8e2479b200005e9100463ec2413041c1175cfc17c688285845ab,
  0x69275c5ddab3607e0be19b24e233040e1082d1050b0863cc8ce32cc144b219295aa7b3092b9e63326f872d0778ca1939941ae89c0ad000008c7d84826bae05e9190c4d33dc63d22083820fc17c688285845ab360c78ed319,
  0x4644e20f9e9001346623253428092e9e92be9e26ab19b44568004f898a9a1364f02180004601402ec6691e1bb4443134cf72b55067c4c54d93094a1e2530a566f8170000118fb0904d75c0bd232189a67b8c7c37489708b3,
  0x63ec24135d71c27e0be344144b2050dab36066da2dda166d257088c02f3126890c2b541c7a1e99ab3c6782864d589a8f55428e36c380d40ce4f9ad0170003d0a79f8b456418cd3b3d09e2aa34b5424fd1bdc8b8cdce9ed3e,
  0xc1175c709f863e5f1a20a2590286d59b0336d16ed5071e87d827a69a75446288969f386cfb0001e941c465543eb6429d8cc1927d8004f19e09a8fa8001a819c9f043a7589143187a3c2300006026e3302184300005304004,
  0x41000064d3ba75642785854d881c004ee0c04dc660430e5544249f5b443258c80dba3492644f650a324001f6b566c18f9f82f866d929a1404974afd3a9821809b8cc09e3114d9fbb446b18c80d35800169cf0b089b0fd800,
  0x118fae161209859b4902805cd64eebb47e0be3456896acd819bc1175c508e1144b20fb2074d37f1364caaa24fc27d3a33279992a5717649d1c041610c79919c659853da0d09a0c397063c68563143d86180623ce43fb,
  0x17649c4b318a47488728c778c8240000463ec24130175c3768fc17c68ad12d59b0337822eb8a11c2289640143ec2cda49ac40e13e9d1993ccc952bcee4d22ec93841610c79919c65997f1364ca4102598c5231ca31de3208,
  0x35881c27d3bb20c969d2573cc665042109dc9a6a893f17649c231800b81058431e64671902a03470b30fcab10ff4184b20963148f0d8e518e76a7cb514640bc0c48f7f6979249c88ea8200032553137cd30df4c10dd08000,
  0xa489e54c565ac67f90800002e0530400463ec24135d71c27e0be344144b2050dab36066da2dda166d25709f635881d04524a4425904000008c7d848b36920517082602e7daed1f82f8d15a25ab36066f045d7142384512c8,
  0x3254ec2f9869a42693ba9851d61a6d5dd4100000a608008c7d84826bae384fc17c688289640a1b566c0cdb45bb4b840ba089f1315362102183267853bb2005c004f898a9b2d59b063e7e0be19b09f5029fcfc52825a614ce,
  0x694a693bd6415600192a03411361361f49e16b9259894a471cc942f31200192a084d93ca692769ae2f1089a14baa54ab8314100027704932c844005d71a16acd831f3f05f0cd86026e2745e05617800192cf0b5d641291c7,
  0x3394e85e00064aa84fadaeb20948e39923394ec2f8b40ed49a760a60be001929891e82accb5545427d697d90a776b85e25238e6482f8ab0016acd831f3f05f0cd843a80658cb000b566c18f9f82f866e624d1a606554b0ab,
  0x9a25b8c4cee342974d69572dc0019296e4a471cc919c30d49cb70009a3312d71ad9e0124b70001e82f262189aa85b8fadae178002625ab360c7cfc17c336654f419c633356d11890003d2d59b063e7e0be19b0bf550ca843,
  0x31213e9d19c4ae798ccb1837c25a848ab000c94558bc4065b82f989aa26852e9572bf3042f800b566c18f9f82f866d929899826552b9e63333b8df1890016acd831f3f05f0cdb254a471cc919c30d4ea7704331200192cc4,
  0xbb5822eb8e13f0c7cbe344144b20a78a1b566c0cdcf712cc60ce373a7b4f91913883e2f0005ab360c7cfc17c336c94558bc6313044b2573cc6667b9be4d33b85580064a948e39923386186c8bc0016acd831f3f05f0cdb25,
  0x34297546179a2876cd526487043800520a42a1592d06a129c14651eba5414ed9aa4c8a848755421c003045d71c27e18f97c688289645ab36066da2dda1563d134d545424fd1b8bc09f4e8ce31808425a832705198845e000,
  0x6a55441901b27e8de5abfd346979249c84d91e0b30001cc5950400064a76cd526486a6a800325a3d748ed9aa4c90d4c48009dc3d0c316e00013e9dd90b566c18f9f82f866d92b1812d48290a8598c43934a6e9dc3d282a03,
  0x3fc68c0000463eb8584826166d240a017c1175c709f82f8d10512c8300172ed041142c22d59b063cc8ce32050be2f05d99b24e118fcab168ac9427d3aa814fc682943c6439291c73245b9349894e14184b101450820b33c8,
  0x60c60188969ee39e905214d2a16771bb52aa5269539c1a7fa675634f2050000bc64a948e39922dc9a6984f730c1c8180f6a725093bd61060002d59b063e7e0be19b3fc0c018000a835014a1a35314ca9b1fe3460029cd35,
  0x4f3572674da52005c000143142ec2300421a6c173a9499c9e6b1d5b3fc35c362925ded4eae14602e0000231fc1017184ae1166099a49f80836aeebdda2f86c070b44336c78c00a2142b2191b0838c8140a0170be2f0b3541,
  0xa30a20b3000008050c510d360b9c4b27da16098000143142ec23318b5c05c618546d405c000314d33bad75b0b656d2db0f452b30402014314434d82e7a41485429bb98c0fd375054eb452dc29b9bd8340bd41c149d2679a7,
  0x69e0a85d846008434d831e5ceae0fc2699dc3d00b8470aad05a2b44336c0c510a04888e0939fe5aaac58400669459c0ca284eec0ab2563c34a68f78262cc5b047b5d6a2540b492a6a6fe0100260013f685d024f89c27f519,
  0x6946cc6b9b30013dc59814314105a782a1761180210d360b9cfc0961861513c19b694154b7277390001131c74a53deb25634fa59823872a0aaa153d45af0300b7000aa94c1509089ecdccb3000b5cda82a800166050c5041,
  0x6be86c00004028628869b063c7e4fc2264ee2cc20b4f17611973ab8bbe0fda98ea2344a8a335fa70540b49087ed4f69f1d23c3215e00333c20028f5d218086800545af03010b8000e49f5a34f6a0b515458c0af0844000bb,
  0x1761180210d360c7973ab83f0898b706c3fc35d77aee41853c7957a604aecfc887656c2158829488ba0f0b73211506695305288cc9ca1a4d811d380724235150b8c01474150d83f9b8a114957dae09f8518006a704075169,
  0x9a57b10880003424da901a000050c50bb08c434b41122cb188a90e303424dbbb5e2a085c000143142ec2335377e4007511a036d7ca81697ee449e6a110007ac131c8630050c5319b446cd3b9c7166105a7a529ee02d8182a
]
private def chunks0L_6 : List Nat := [
  0xbbf3d950a6baa94b6674da53ca3eac5801bc52c3a3541460027bd644fb58db9a11a834b4d3aa1a0a84400373028010c510d360c7a7b80b60659d81564ac6aa4f78b3082d3c5d8463c6a52675324221381c02042e06a31257,
  0x21a6c17392717611aac55d1bc52c3a35438800059814314105a782a21a6c15c0113d62ec230045ce7e0134f7016c0ce4319631689291c73669dc51b4168ad10cd8a2140910939fe59188158b23611592b1e1a3889f554a11,
  0x9dca569cd654ae7993c9b2a6c8c8e4000008050c510d360b9da51c86316b84b4f71ce9a677295a7271016a9b388001a5004028628869b05ce49c5d8461ec9de9cd645534d8e227e523476be0de2961d1aa1c80000100a18a,
  0x2709ba54c1f066089c10e342e000e3a52008050c510d360b9c938bb08cae0fc0969ee9a6770f44ba00501a3891b4f69f0194485b047a32270d75a896925503d08800008050c510d360b9cfc3189820c44b4f71cf48290a69,
  0x1bc52c3a354434000e38b302862820b4f4a40a82310d360ae0fc0044ba0040353aa7b4f80c9ed4644e25483341ee083e8e38e30d0ac80600071d29046314434d82b83f09a6770f44ba00501a3891adce9ed3e9a8064f6a32,
  0x604c8ce32c8c41580849c45ce49c5da77a728458cda205a9f8dc55d42f3dd0d57eaff77542006aa81e54bcf6a6d3694a0ce3da7c5353ec00c000518f6028628fc2034709b0034dabdc01800004028628869b05ce49c5d846,
  0x547acfc345688288502445a0b2310323ac0424e40f600d586989c4a72a60a10f44d2018002973889a50bceeb5f6cce2000bdd550009c400028c59814314105a782a6887207b00421a6c18f1eb68a280fc0a25a091184167,
  0xacb4e402014314434d82e76316ba6089605b3de9052151a9a53ccdeabb8350d4dabba71000004028628869b05ce4258c03112d3dc73a6952b3b8a10001ec9deb0a982843d1349090000100a18a21a6c1739271462cc20b4f,
  0xa722ec2302d9a89f81fd5d6a2a102957fab8378a2a3c1de540b4bf87ec748290001462cc0a18a082d3ca134100c018001c42854e402014314434d82e73f04206c8471e89a67b96612cc66d102d4fd5750d284afe50800142,
  0xa7214a60a304ae7982acf74d33b87a25d46c80e47806000c605d8461861502a8550014e40a18a3f0948e3a262114f46cd3108e3d134cf72cc31c295a220cc666f1b8523476be27f0a400002014314434d82e72614c5b9d65,
  0x314434d831e5cebb97794f1e442d5a2c72c81000001431428c031090621567ba699dc3d14a8060007ac02014314434d831e054ae0fc0065debb8a7d7a10eac4209f9610b9c59a0c080cac14ab25983c9812445d066c51b4f,
  0x9ee02d818a33fcbb97784029ebdd5a16402e001a516e4ee28c004ee1e811c29000008050c510d360b9d5c1f83d60440330962c094773415e8100a11fe69405d3b96e4d33b87a04700c0000a18a02e1567b81700005181804,
  0x1dc0027b5056e669c51800028628869b0008c585984169e09800006008050c510d360c7973ab83f068af881768209584b456882cc208261413dcbdad059002cd58170000180a18a21a6c15c1f8be66880b80463cb9c29269,
  0x2f6002b6d6c5005b8000eeac89f6b1aa99dca682c52d2cc489342d39e177d36294a5859800564534162968ee4fb58da54ee9de50ac8193a7771a6c1b8a7a62e8ed7c02a598004d55a73c000ddf9a4a52f614200154aa9858,
  0x53d4292e81a7ac000264a471c0a18a3f0898601c8000b4c7a552aa74329629a9b8a814f8b838800278ad3028628869b004c688fc00468209584b4568810522221484288502c85a0b56b014fbb25320b98b001476ac29b,
  0x5341a2829f85515b0a617c21b648d859358b670e431d3f23ac603126000f03400044c71d290c0180000fc4f09e2b4da080f316094d831d68ad115c2c53f291110a42050ad1580a2140b20a7dd929905ca6000a3b3a14e211,
  0x2c00130b36240280004a3f0808f31c744c8c11b49a3160027427e9d9376784f15a7312ef868847899a5277ac89f5545050b0a6aaa52d4d8a529606800137569cc4bbf3567427e9d93c1398b850d5054a292bd93717c27d,
  0xb276708430004c2cd892170017f2aa00a318002784f14d4a668195d3f00b8c597c21b648d8593b3842180026166c48ae80005cd0407825360d1053a3245067046b0004c2cd8918b0001280526ca06630869b0316d04128a7,
  0x6949dd08a9c4fd5610d800a3d3c6786260e3376740688469f865b4a9d89dd39d63ac94d4c7aa82ba6314d161a887e00502eaa485da080f04a6c1a219b14eae01408c338ac1782e760628b100922c2000fc02e2f8436c91b0,
  0xa58dd9361b8014001a5277ac958cb0d1e9e33c3130715a663d4500a436870dc18c4d457681cd13a87e10b98b01400273d66522a426f4c3318a1140a6aa1a8700034a4ee63e8f0709dc3bac484a0143783a0db370dd805000,
  0x2ba00278540a7e1914a27ec26554250009e33c3132d36949deb200a9a54d465cc49a3505545df4faa5282dec5340280034a4ef592b1961a3d3c6786260e0b4c050cb989346efa7d1461614d554bf94b42517b52836c6f074,
  0x4fd5fefb29392c038e0b3070c91c734b88a85d0170000e8378a5b5c318002784f101508e70a779ca9ce68d1ec4d47cb0871094750fc21705cd0407825360d15a219b14eae01419c560c0c510a05aa2497088cc27834c5d03,
  0xc4d47c3807138e798ea1f81b685c1734101e094d834568866c53ab858a91110828338ac1818a2140b556409216ec2570b08ac0c8c599472ce53eec9c65f86ada79f44a40052bd5494c9a94c82c49540d1408d0388b0c651d,
  0x1d23f4ac1b97b6344002d1c403cd818f3000bb97817443a000fc34101e094d834568866d5c028560288501745ce24aeb9d44380016aad03a80006d87028e630ba0009e13c4aedfc01508e70a779ca9ccb0ad39a21f07b51e,
  0x21a6c162a94552249739745deb8ca294f2720f45a8a2be2ba16f8253f2c24598416108308f23c4670841e80043a870fc17c21b64ac9d9c360b168fd3fa803cc490d05ce5d177ae328a4e41e8b57a4384238d1102b41e8409,
  0x140028fd3fa807e10e17c21b648d859358b672ced9fb296550e8d107aac8318b52e96917380463a7e47583e144b7d830b623ed381e800570a5154aef5c6514a793904c68af88a2022b7dc98870dcac45a80043a7e10e17c,
  0x9a3506efa9207c0001703b2f8436c91b0b27670e40c0024c018903c07a000171f80760007e18a0285f18bae23600b8004f09e2b4e8f6260e258405423a3f346708f60f89de7295dbf80baa053f0c8a513f6137120f44c03b,
  0x49a7d24422844b45413000076c940930004cc481e0120013c169cc49a33553fddf50d40a6c541538a52f60b500002a782d3a3a9faeed694e66e266a867133626b8a61300001700a07ab4c38a1c50d4753f389aff5f943cc4,
  0xc17522a49f50780001703b0140f5a082568803cd82b8050ac051345140b2162b1d3f2ad0a7ac9124c24208b306c911919c662047d791ab5cf764538124a53c278a2133671d6989816a52d4753a50d500322934fd3ae0ba73,
  0x124c24208b306c911919c662047d791ab14e049294f09e2884e3ad3078a3a624d19ab77d434d8a829cd269f4529222f622853940f0683c0013c312540a7ea501e4d8bd984d4e03c001892a04f09e2b4c322934fd3ad3984a,
  0x620c8c8f9c65e4cc0d580e04c0f81e51d4fd5febf0b5042a4efb4b09a95354351845135e4b1f404c00169cc49a3356efa865255045a80005c0ec1303e0140f5a082568803cd82b8050ac051345140b2162b1d3f2ad0a7ac9,
  0x29eb9c538124c894a784f1442910cd9db38eb4ea04c39aea389b8a84e62620883e4554624722806c0001703b0140f5a082568803cd82b8050ac051345140b22784f1442911629db38eb4d8e9f956853d648926122cc20836,
  0x44266ce3ad306ca4c3227eafe29a758741bc52e9d53f4e6128fa1e3bf8226aa26aa068a24402c6a8e2c3c0626f4de0eaa087ec38c1b00005c0ec0503d682095a200f360ae0142b0144d14502c804c050ea004612106b05d9,
  0x4c00169d1d9ce8453fa8454142c1e000014b4c1b286a75350ce8a64fc0d80002e0760281eb4104a09802309166104079b058ad11a2ab8050ac0500a2028b41223082cebf1641d4ac1764a7ae70966ac538124a4ac6784f1,
  0x9e0b4c1b4c49a3356efa869b15054a5ec0789f81357fafc2d4130000760ba78036015355434d8988b4e68ddfa82a52f603d682094130046122cc2080f360b15a23455700a1580a01440516824461059d7e27f5393b8e2089,
  0x5a6a1a9d4d40c0330432d03a824973b0926e2cc20b08ac0c8c259f9357764fa09845140cfaa6cc1b550218980000ee4748845893416495620db0dd0787ee26000546c1a0f8004f09d89ceeed6cad2a1c38b8950c0d80000a,
  0x4eeb40ea61a124b9d84937166105e9308ac03a895167bb2f9d7e1708188a2819f54d9836aa04310c0001d82e9e009a7427e9d89cc3400a07ad04128a701e6c0092644a4d115c028560289a28a05913c510a4458a66ced9c7,
  0x3f26aeec9f4910934163106a41e1bc1b93bb25636a2e1a2000174f03ea9b306d540862a00003b05c262780269d09fa762730d13740503d682095a200f360ae0142b0144d14502c89e2885222c514e66d69d3a9a933466086,
  0x6f01e07e00005c0ec079b0682094cdb440c03309b8a81a340d140d10000f5a082514e03cd80124a471cc91aa1c20001703b9d003cd8012682095a22b8050ac051345140b22784f144291162ad03a8249848b3082c22b004b,
  0x591582ec94f3f22184c0260d13a13f0369e13b1398b814e049292b19e2884e3ad30966acfa0d1b435029f8d052878f09991bf8226aa26aa068a24424d058c40310f926b2560ba2f04c0007e01b0c41760638b25618800352,
  0xab11b44e0680001913f00a2f35bd49a921701880002e0760281eb4101e094d8345688ae0142b0140288709d41240997380a0000b81d80a07ad041280f360d11a2ab8050ac0500a21c27504930916610562ad0488c20b3afc,
  0x4fd0babf8741bcf59aa0dc1082943c4827ec8a04200005d4e89880a9e13c43227e26a18a9f8685270babfa8c0e837abc2c37acd52a698d1740f84300005c1913f2c504a02a6e8b8ae0a3310d6f1b6a8cfbbd669502d3b9ca,
  0x38e66d73937a7482071952344288502c8ac1764a7cf09e2884052d326c212fb0e014a271eb27ea3a870c6576aee0e6a69f39040e400578a315345280005c3746de211380001d82e144b21141eb18cfc04c00005c0ec514e7,
  0x5ce4dea053a1f2d11a2a44612105842c5646718091a214428164560bb33c278a2101471c4c0399bb3a05c5df4fc4d45289c550f5ab78c2506fc0420000760b8079b058ad0412b4468a91049309082c20fc8b362029c09252,
  0x5986acfa5d929e7e453a529e13c51099b01471d6991626f4e87c931411298a90e349a0b188086a8130c42138c261953b98f14a0e5140c67ecfa43c0390013c278ad39bb4f04c8a50000ec172d39a130c079b0682094cd892,
  0xbb253cfc8a74a53c278a2138eb4c1ccc49aa5a07c912411298a90e349a0b188084032ddc3c1507b00e40002e81afd8638787d22100003b05cd0412b4401e6c0091a2144d14502c8124c2420ac5488c2059d605ce12d919c6,
  0x73c63a1db9c0180300003b05c38ce3cc49a377c6707e8fc8a24ac0d7ec24d3e8c70f054032b5131c15c273a009c0001703b682095a200f360048d10a268a2816409261210562a446102ceb02e7096c8ce32cc3567d0b3afc,
  0x144d14502c8124c2420ac5488c2059d605ce12d919c65986acfa1675f9764a79f914e94a784f144266c051c75a63987c912411298a924d058c40271371a00311416c2db3e67d1380180001dcd0a8038e4abf6128070a8065,
  0x70c04c3f4960328a0274f42a4768faba39ea5c42700070d30eef8571ece0aef12a7081f80003b0500651438277638cab3a309c0001753a9aa3301c8000720300600005c0329d4d51980300002e076d0412b4401e6c0091a2,
  0xce7a28aa7e43661eb80840000b81d839682095a200f360048d10a268a2816409261210562a446102ceb02e7096c8ce32cc3567d0bf5d929e7e5588a74a40a2784f1442028e3ad31982b868540987044f30940392983282c,
  0x294a585d00005d74945d6eaf0a4951aa82e955c57000adea115050514a000054e81709f94956f1280001700a9e07d53660d9eb552e92111a84f94b0674fc86cc3d7010c0001700a9e13d0faa6cc1b52aaa54d4223509f296,
  0x5c0eda082568803cd8012344289a28a059024984841ac176573cf09e2885220a73360296983909d31268ddf19c211141eb10d4b05d0a59d02e04a27e5255c26e2a809c00169ddf0140f13f0a515c29400244a8223449e13,
  0x2468851345140b2049309082b15223081675817384b646719661ab3e8ac453a529e13c51099b38eb4d462a89ab506702573cc9de53564c340b036143110d640981c92e2b80000a9d09fab80b89bab4c4a2925513704a000,
  0x38f376740b84fd5c04a0aeaef5bc38aa328e1c06d9f7556d293bd64c3558d549ef1742ab08a573cd299e3a4d058c403407823b1b643024070ed41200005d31088ac21740001703b12802a7427eae13742734104ad10079b0,
  0xac986a5306c2860b0443590260724b8130000b9544edaeed28ba277a3b5613f0380000ec1704e682095a200f360048d10a268a2816409261210562a446102ceb02e7096c8ce32cc3567d2ec9f956229d294f09e2884cd80a,
  0x9e20281c2c35341b0a1af852cd66624eeaa618025001a741280002e076139a082568803cd8012344289a28a05902498484158a911840b3ac0b9c25b2338cb30d59f456229d294f09e2884cd9c75a61f2704d5a829dd2b9e6,
  0x48139a082568803cd8012344289a28a05902498484158a911840b3ac0b9c25b2338cb30d5dd99e13c5108a7336028e3ad30263681c5785875354d04a69486d3bceec1a3bab1d032f6a9e828984fa8366214a51c04c004f0,
  0x344281588600360729f8240000b81db4104ad10079b002468851345140b2049309083582ecae79e13c510a44336b4c1204a026a50314c414a212962283d621809800014b4e688f60c81f149a7eadea3153d780940001d82e,
  0x31cdedaa95617f12df3a570400003c3596fe2fcab3556c238c3c00005c6c1629001d44689548a862d54471510f6d96009560f00001d9c7bbc1f9c2068254065c10680012224b02c382e1834000076d0412b4468a03cd8012,
  0xb81db4104ad10079b002468851345140b21588a74a4ae0144f09e2885222c59c29de728f65a7352684c338eb99649f91167bc272b45cec245984164612ce32cc2ce6ad7e1f40d00b2440190f00823615185e648a90e3,
  0x28e36cba51d4fd5fdeb0e001e0001703b682095a200f360048d10a268a281642b8050b1425ae63f2ad2eccf09e2885224d15a7044100240400001d82e682095a200f360048d10a268a2816414fbb4b40ea0f21242b18104b,
  0x37cea2a80670500001702063f75ed5ae13602481000005c0ed7810d360b14092e65ce688fc8921e62885b3060400001d82e9c29de72cdd9a202a784f168203c129b068866d5c01234428825ae659222d738200184da8f626,
  0x63ed11a2a4468208177d8549a7d0f94300488cb099840507da839150d00001d82ea776427817c63ed15a24f1442b4e9d24414e08177d40084672c2a4d3e92c61802446584cc20283ed41c8a84e0000ecbe31f68860053a6c,
  0x68ad1278a215a74e87c8e614f4fd4a0629e80c66322818c950e63d90f13486fa60320f343d80049a7d2440780000ee9dd909e05f1a0b1f14e1a27c53f98a6f94a24d3e93b8f9430308090140280000ec1753bb213c29d17c,
  0x63ec248b0b3082b157317c688d152232338c228091a2144b20fca06668ad00a31023ebc8b3afc300171028a7570b4c270d005017c3d99c63066a631a418e15096a16268a304e286aeed5c3804e0000ec1753bb213c0be31f,
  0x1c5f18fb44300d06944f44d28a12a1cc9190cc121926bc154c23a803a0224f07e0000b81dd3bb214e8be31f14ed11a28bc33815690d2044e950e62859193191960ca514193487b0000ec172ef0404de9d0f91cd4eec8092,
  0xfcbbc938bb08d4e9a08a74207d8d623840697a7748f2be9a4122323095443939d6bc9a8ada6c1a0826650429ec395429da78c1863808f0c20001d82e2f8c7c5387ba814fc682940fc4392919238f0cc3f0000760b85d846,
  0xc22109c53f35e5f6775504d21380003b05c5f18f8a7040bbe944f44d386ea809637d444420000760b8102b802468962ae63f28199a014124c7d848b36205f1a2345488105919c6114289642b423ecc0c005c40abc8b3afc,
  0x9ee9b1048840000ee9d0f92714fe28a32a0e8e101a5e91e1f80003b05c2498fb0916610562ae62f8d11a2a4464671845012344289641f940ccd15a01462047d791675f86002e20566029d5c0205de4589bd3a1cc3e42707e,
  0x1083d03f0009f386c430000760b8092c55cc7e4d1206668ad0be31f688228512c8028249848b36206002e345488105919c640a138100a73bd4e88907e1f21188faf22d059d7e2b85de8e101a5e37d23cafcee03861134b9d,
  0x934f8d5f2827c91b93f2648aa0d0880000ecbe31f14f3b87a1be1080001d82e09c080be31f14e77962ae6114048d1344144b20c00926122cc2e1f940ccd15a345488105919c640a051882efa744483f08612d3de80a69,
  0x124c2420b2338c2cc45012344289641f940ccd15a01462047d982ef0fc3e82702014e778eb927176119791682cebf0071800b8815a08844d33dd04896a4586e918e518ed440c0889844e29f541a5b14519237a0f28101818,
  0x2d06002e205040bbc0c0882714faa099c156154738180000ec1717c63e29c102efa7a3e44401e9e86f92a1cc2ca6482a8e71100001d82e2f8c7c5383010815534cf711000089113a7a1f80002e076b996297c63ed11a2a44,
  0x5c5f18f8a70be2200f0880003ec7cd3d1160001dcd19885f18f8a737c6a6d70310d4414d05e01be69a1b8880000ec172c55cc7e4091a240ccd15a17c63e29c0a0926122cd8804e0fc229a20a2590d15220416467188faf2,
  0x2f8c7c538205df688f83199e47a2fe0980000ec174ee988038102ef2715040fa32b44c64f452d46f280fd43c92e5a4478000760ba774c42f8c7c538205de3c6a80673d03509f319c3768a7a503a2553545187af02380003b,
  0x62047d791675f86002e20566029c102ef09c5a03f0189893444588811e6f8f38f4a0f3e0f4cd59e33c0faa86aa947b130671a84f8c38180000ec1708b9885f1a0b1f688d142e08e11f3584c01f9f13613608f0000ec174ee,
  0x9e007e7c4d84d807c0003b05d3466217c63ed11a2a4414e081779be3ce3d283cf83d335678cf03eaa1aaa51ec4c19c6a13e30e1380003b05c2498fb0916610562ae62f8d11a2a4464671845012344289641f940ccd15a014,
  0xb45355699e6bbf3600988e03e1f80003b05d3ba6217c63e29c102ef3d15429385f3cc7b83f00005c0ee6200e2f8d058f8a7688d142e0205de220274ee11c07ed11f0130c6662cd63d08caa8a379407ea1e4972d21380002e,
  0x40ccd15a345488105919c640a051880a75700803f0889b022c2f88f5a73c6785df4428367a2284a87303c0780000ee6217c63e29ed726835223c0003b05c5f18f8a73ce430458003cc7b69e8880000ee68cc42f81f98cb18,
  0x14e0817787e3ce22ccc95a9aa7a43f000077310be31f14e1f8cccc14a4648e39a930c1f80003b2f8c7da23459b1504fa08f2e33c6784974421f80002e0773466201858ab98450123445f18fb44144b20c00926122cc2e1f9
]
private def chunks0L_7 : List Nat := [
  0x16610562ae62f8d11a2a4464671845012344289641f940ccd15a01462047d791675f8cc0071800b8814538200f01383f0980be0782700005d3ba620205de2380fda26327b8f4199a4e2600003b05d3466217c63ed11a2a44,
  0x50180660371921a05000005c7da7c0680000ecbe31f688d169dd909e33c110868a7f316a01f449a0a2449710500029d1990d01a00002e0773b8be31f688d15220a7040bbc2f8e2aa0654cb04334a2600003b05c2498fb09,
  0x760b8be31f14e08177866a746718c19a084144680510000ec1717c63e29c228660cc0001d82e1405f18f8a7040bbc14060198274620ac08a5d4330280000ec1717c63e29c861ac1580001d82e2f8c7da234548808177898,
  0x30d76569826a5f342161c90500001703b030080be31f14eb157308a024689a20a259060049309166170fca06668ad1a2a44082c8ce32050be14577d3ba7f502c80d052818aeccf19e02767a3183348840da2825b03057000,
  0x30d76569826a5f342161c90a20001d82e09c0604931f6122cc20ac55cc5f1a2345488c8ce308a024688512c83f28199a2b4028c408faf22cebf0c005c40a29d5c0205de2801405f0a22b8300cc08a2746225232471c5a27e,
  0xa381140003b05c5f18f8a7040bbc300cc08a2741b9751881140003b05c06162ae6114048d117c63ed10512c8300249848b30b87e503334568d1522041646719028a7040bbc2f89815c144300cc08a2746225232471c5a27e,
  0x5cc228091a22f8c7da20a2590d15221f940ccd15a0205de138140511301a0560a0050000172071933169da6cb213c050000040114f3066a742600003b05c5f18f8a7040bbc22d3fa813f0be9249dd542e90671a84f8f4187,
  0x3f6898c9ee3d095e938510000ec1717c63e29c101e711c1380003b05c0a00c2c55cc228091a22f8c7da20a259029cfca06668ad01005109c1152b866a741140003b2f8c7da234548808177868158280270000760b80c2c5,
  0x668ad00a31023ebc8b3afc660038c005c40ad0453ab8040bbc140459893443c0669b1504fa04e0be0783f08f878b4cb4ddf92ea500981b9e80d0140000765f18f8a70401384585109c0012ba59a7a1980002e98808177cee,
  0x4a87329401a069270dc8058de114c9154a420140003b2f8c7c53b4530c088e68450000ec172692f8c7c538205de1544b19230d54ce78340000ec17018124c7d848b3082b157317c688d152232338c228091a2144b20fca06,
  0xa72dccce04e0000ec170123445f18fb4414429c335415282b41a25232471cc3022a614bde80d608a00017055a433de902853760d00002e076080be31f14e07977927176118071f9028c2459b10682d118d53da593d134a28,
  0x62047d982f214e0817781e00a114270551ce0d055a94a820140002e076080be31f14e079a225232471cc304ea607b4ce232a7d23114503510a2abc5764e01380003b05c5f18f8a7040bbd34d53aa49bb01a771dd874ff4d0,
  0x124c245985c3f28199a2b468a91020b2338c8140a31014e08177805060156908e7a4089d1c2034bc950e648d00a0001d82e05006162ae6114048d117c63ed10512c8300249848b30b87e503334568d152204164671902814,
  0x4d806a6141f5281140002e03c0c2a0cc54d93094a1e252aa60d9d610600001d97c63e29da20880cc6f8d91720600001d97c63e29da24f7a029a4440669dc210d917203c0001703b050b157308a024688be31f68828964180,
  0x64671845012344289641f940ccd15a01462047d791675f8cc0071800b8815a0ab85de8e101a5e03c2598ce1ba47688184ee1b29a6a887227e114440662be666502093088c80e26c73a0780002e5de080938bb08d506629a3,
  0xcd3deaa2a146e4fc22d3a6e606a0f8050000ec172ef04025b0d927176118be34163e29e2899910d3090481a49a7c4f90450003654351ea8a9c01800005c0ec1017c63e29c140053bc1180c0926122cc20ac55ccd11a2a44,
  0xec1704f2f8c7c53868a0f3e0921af03c0001d82e5de080141271761180c09263ec245984158ab98be34468a911919c6114048d10a25907e5033345680518811f5e459d7e1800b8815a08a700a7780f0f4a0f3e134888,
  0x2f8c7c538aba7f5014a344024b14714f43428092ea284a8730abc5e30c1569095408a0001d82e0500142797c63e29c1001e08a842a017d9dd5413481e0000ec1702800a13e9d17c63e29c091e64ae664df0619dd54134845,
  0x96a259141010360001703b09e2ec232c5114048d117c63ed10512c8300249848b30b87e503334568d15220416467190281462047d790a71574fea00d052878da93c806406c22a384bc439362529852d5140450000ec1704f,
  0x9c0001703b040b980c0285de49c0281e08a13c5d84658a228091a22f8c7da20a259060049309166170fca06668ad1a2a44082c8ce3205028c40538bc1e94fea02691a043aaa3524a4648e3a3727e0c80d9897a09c058506,
  0x1c6002e20568229d8d2b81a0389a903204813a7a528450950e6269918798dd53f0a245de840812e6f24f05532462538548a988fd09c9d0280001d97c682c7c53cb543c25cb9c0c7a03f4111571c8c602880041aa503dd3f,
  0x280001d82e040bbd8f97c14e0a00284fa740780a5400846700280005c0ec0d8205cc060142ef24e0140f04509f4e85d846124c7d848b3082b14be34468a911919c6114048d10a25907e5033345680518811f5e459d7e330,
  0x1c5c4e10182a438e518ca1fc0600002e0774e90bc5131740c0f270c140a14426936d4aa94cd0c078753b845001542a600105000310d765540780060a0bc4cd15c250360000e9737500600002ea7408177cc39f78304b506,
  0x5c0ed7782008413a9d21735cd11620459e94a11426911a050122850300600053a4e183310cd0550ad87b04e0000ec175505894e90b9ae6893d11408da50d14bf3414ae79a9dd9038e948102efc155201423e2ec84e554fa,
  0x8cbcd5a014a0c25863caa9e73e51428511b3e812171456708a90e36a215c228084708deaa00800182915aef09e3fd01a1201006dc90080012364e9037f9068df917a8a13c0003bc1547b1085e3e68e101bfc93a40822800,
  0x46514446d4c0320051c351aa21c87193f41107c040009dc3d00081b0000b81dab802424962ae63f2c68d120666801475b032cec09778200854e90b9ae6122cc5b88a688289641ab03013b053452d6b112b9e638e948938bb,
  0x31500040080000b97782024e2ec230601984dda90180000b81daef040108e381200ab15731f91d6c0cb3b02588948938bb08c688490b740ccd15a31a114ae29d21735c5ada23091442cd641ab09c0600da69029418040c7,
  0x4502cd644f9357146a600147080ea88729524fd2f0356201081a8004e0a33108450000ec172b808cbbc10127176d480e53a3cc01562ae63f23ad81967604b104931a02425a7ca949f45b4e11567fa56c403a67de31c21000,
  0x604b100953a4ae798490354d33b87a2024ba6ca47b0d46c6b81a80005c0ed5c0465de080938bb6a407002ac55cc7e475b032cec0962012a7495cf31a21242dd0333456822a8305512c948e3a1711a06cd701968ad11848a2,
  0x1ed785521620840029052198ca142700005c0ed6253a4ae79a9dd900028092e831b614529052191ea56d9236b686badb344b702891429b5913789721f8181080003b05cae0232ef04049c5db5203801562ae63f23ad81967,
  0x58ab98fc8eb60659d812c4024689033345682295c3520c60701a8422ecc610b88d0506ba28b449e88a0140000760b80c53a08b82a9dd905de080938bb08c9a6774f3a502594a52908554d3760309c9dc7761d42e62cff503,
  0x3606c0003b05c0629d21735cd10b5b4158894822a573ccbbc10127176118c5a2811a091af1697ec540a883512d41934d28036090001c68fa78e7d3ec3d66d01a80005c0ec0c53a010117050d0a776417782024e2ec23005,
  0xa0aa56da1794e96da67db854ea6eae57052606c0002e0760629d0e608ab10fcb1a4a471d0b96535c54871b45688c24510b35900900dcf9464a5046cfa2da06c0002e0774e90b9ae688d05620205de258b650611a9a519528,
  0x5c15690d2006208177ceea574a14acd2a6a9b0ff4ceaca9e41200005c02068018a776429d2c55cc014fc8eb60659c091a21242dd79b0240ccd15a08a570117050280360c6d8055a294829084eb65419432854dc9a6a9d08,
  0x4fc3e2bed7c5053d26155f53a0d40002e0314fd4a2ef04049c5d8460621569052150a09134d064e0edee94d2a6a7fab2a7999c9cc14282ab35a43a0de296d501200005cbbc105353fc49c5d8467135746f14b0e8d5014000,
  0x9f94fea00965294900da0ba6a0a0ff5650489e6676134d89a6a829b1f15f6be2800360027a4c24d80900002e366d22b0d625309e67a01b0000b80c53bb200200dd3f5280901aa7736758484a7b9e80200002ea7764269028,
  0xac21080002ea7406f0553bb2008177a945162184b51ca0ca193492015f3b87a28d0500926f2955306ceb08350000b9348f49dcbbc1008612d49142d054dd80d50ccb52b57cc7cce3fc9e6b28280000ba9dd90040bbe62cf8,
  0xa776417782024e2ec234510a35c149d7f0e8378a5b540ae0001728d5223e2be0510000b8d9cd9ac2a354c4de09e0001753a03782a9dd90040bbc434f498425a8e506a30a1934a734e22be770f4a5333d46a979bd4c94a9fe,
  0x1761184b086a2514428a70ae0a12bf8741bc52daa0570000b8102efa494884b0420000b8102efc36a144b52406a000dd814028000170180374e8102ef08b8281a85710c1084b51ca0ca1890574050aa81400005c0629d045,
  0x13d36d41ce79d6a342f00003006c140140ae1081ad3bb214ea28851a0f4713860c0ff8840f56b9a0aa281ab653188a77269aa2172ad55953a1440002e5de080938bb08c1d06f14b6a81700002e06a06e9dd90a74bbc10127,
  0xae8aaa82a6e9969ce6727954d596b19fe02800017018a774eac80080360a00a03508415c28cf49841794351e4e141a8c0af4d29cd46cee1e813e6f295010002614f4a776429d507a380913860c0fe13f10cd052aada77269,
  0x5de05262866110a2904c90a7a5bc278000762885b30606a001432a299a0a00002e5de0804b5230302c6ae5645087faae81b0000b8102efacb58cff0180014040a4fda30a280a00005d4067b842040bbd429bb6e71454360a,
  0x695584ff04f0000b81d85100ab15731f91d6c0cb3b02124c34d72c402437d3023a4ee13c2780005d47938055a281440002ea3c9c2ba09258ab98fcb0d04a0147582a5e8039933032cec08d7306010228091a206ab2162020,
  0x44000170205ded2ab09fe0bc000170205dea89a50313fd4c6b0a8654d31484a7ba0615c0002e07602002ac55cc7e475b032cec096209202408177b0d35c13d5134a0627f86053198aa182780005c08177d1e4e15d15304f,
  0x5e6719812c440ccd15a31a9bc13c50857a3c14538574aeaaa95314847e1793b84298a05145096a7b3398ce1ba46134f3257c4d68a7a1da18e9a504cea15ef1aa29565064407b8e352b3ae3f022aa89ac8fc252570a591234,
  0x50d47938574aeaa902780005c13537aa23660a01885eac4a98279094f740c268000853e13ca98a0613c0051e4e15d2baaa64e733945288a821340003b05c0217782024e2ed62ae6114048d11f906ab20028eb60659c490b7,
  0x9e95d140042112156908680000b8102ef9b55b1382a807c9a67b8964fb4583080009a9cc2fcce9b4a2aeed410b8a3ec005f0000b80c0205deaa5525643fd4e6aea8a0b94f43be0a4e017c0002e03008177b4a0bc7fa9cd31,
  0xc2172bfdddafd5a538014036a1044cf60f21840002e6053dc0a269540226a98140000b8102efabb600ff28fac818430800a3d5d1380770000b82f84d60408177d41a727faac5640b960030a8f99d7b134cee07d83477270,
  0xa0786c110000768f5208f50360001700800ab15731f91d6c0cb3b021240817782209a0602f8770c2aa6ae5643fd4e6aea860b9305b98d9bbb5fab4a7002806d420899ec1e40a00005c17c3b84d6041a1434c16e74f69f0d9,
  0xa069a70685f0000b8102ef4fc15473cf75369a6770610000b8102efa022c44b05f0000b83baef04049c5d8465894ea60b73a7b4f86c9219a84e13f29b036d04d716b034d15a20224d29baa98220000ba7c0205df3dcf0096,
  0xac81340028aa7aa1946d1ea3a9c02e56809e000170205de1dc2f8579a413d43373a7a364115a2b5ec66da096b6d3dedc2693761854d9d104400017077040bbc26a6f03008943541a727fab22a90be186730f8af9339415ec,
  0x51f3d14ea9eaa5551348220000b8042c55cc228091a23f20d5640051d6c0cb3b0240ccd15a0140440500002209a0880004fa8213430d1d0b95f2bea8251f3d14ea9eaa55513484d0000b8102ef98b404268960314e4589fe,
  0x4d00b40002e040bbc110420c34741685cb455f18ca9150425a7e8220000882150709aa354d8d90840028e85caf95f548a8053d3d02680005c08177d4104541e62d0112cc670dd23b440904fce604400030d1d0b95f2bea82,
  0x1d84088e4359025482b8004ae798e3a52003540032036212a52f04f000dce6a04e0013baa38016e7352d7a68b666e02680005d6b82a84e08400017022040bbe8e82d0b968ac0570af8c65382ab12d5de7ba754d33ae77547,
  0x16ebcce3302588c68102ef4e15debb56b1ba9d4f9aaa084948e384d4d33dc4b319a2b688271e64ae420c59ae2d6d15a23094502cc46a0509f4b0035546208dd5093f23e15de98b01a72e9eb2852572ae0d22b00c00059d1e,
  0x9ee1556210835cc2459a0509e13c0003b05cb10210579dc3653490835cc2459a0509e17c0000109d6bd345b337015c0054c0f29a6a984d0000b81d8080280b41100558ab98fc8eb606048d1206668ad0450355903c0b3892,
  0x166a1141d1840a8a06288891927033033400c41a93ea0fa741bc04f0000ec172ef04049c5d8465893dc2a89663368827d3a6e74f69f0d999a4e1440474ee6e2a434135c5ac0c26c034d15a24da5525111dc220340001d82e,
  0x9a17c0d2695413b827cc10621541a1e652b486905a59bc062ac2834f27fa82cdaa6c9d0673ec3e28017b8060000b81da699dc2ec2308a3f20d5641c65888199a2b44a471c2380135d4e9b9d3da7cd15a23093764e144231,
  0x5301780d00005c08177818abaa9cff564030000170205df472b80960b948ebfa84034000170080280897782024e2ec02ac55cc7e475b03024689033345682281aac81e059c490b75e6719812b805a01abc5700b95feeed7e,
  0xafd5ad492700695e02682da73560ff0060000b8102ef4eed282f1fe5309ec7b5035480b40001a0455c138577aed7493a8180693413baa854f5880c00005c088102efa0e06938517aef5dab58965541727ba699dd5180c295,
  0x30006a08180013bafe296034000044f09e3344e5cc4040bbc52dfc284060004f09e3344e5cc4ac958d53a7da0aa6aa65fc1b05080a0009a272e625a202ac668ea784fd5600400005c081778080280880d006a820602e57f,
  0x54e9f68d82200186e91d034329b00c000077344e5cc4040bbc044d55a73c67854dbbe0501c5649c8a8d3c03eba54554b541210264c5814000022784f19a272e62014034062a603c52cbe13f553ab8a800a000011356689cb,
  0x9b015c268009a3312d70035a6a12630030000ba68cc4040bbe8382d4fe9e28eb4a52b3b8f71e8aa012693a9851b36aee84d00134662319a476894227d5a7370168009a33100a0224f0c6691da25089f569cdc028002b2563,
  0x9bc9f826800040bbeb25630709f6bc2a7a0aa6aa60722f6a3a9d5350021340002e040bbe624d10061340a578aec51c6d870546446b202d070050000039a3310102ef09a9dda527863368969cf19e13667001a070be16554c,
  0x340e28329653554e950010c54fc2f00005c081778601984ddac85c0000502b84d09e134005ae340b4c3e0570009dda527863368969cf19e1366705f64fcbe1654eb09e0000a10509a9e18cda25a73c67807cbbebe165064,
  0x52a1780002e040bbca38db0e04442680005c050102ef0ae1342f34a4ef592b1838af141953a9aa9617d470432f73b81c0006949de9dd3aa6b64000a1b9dc17c0002e09a0502b8205de35c361430b94ee9d5905a73c67807c,
  0xafeb6821aa09dd54c2380fb5e9a2d9ce301e0001d8380294ee9d5900be12aa000f21017c0002ea7764270cf09e2b4c102ef630668bbd3fa817494a04daf017a72e13c167a02f80005c0817785e32b3ba95a950bc002fe54c,
  0x1500841ba9b06e000172ef0404dc66060a0f6898c80d9994713428706f5debb56b53caaab48380000b80a0205de0e02f8601984dd4709da3a9f85557fad603efb00d5a6c66d100f0000b81da8e040bbc6606026e2768ea7e,
  0xa77642784f15a741c102efbed39c2fd84afe9fe8bcf39f85d14e1b70c20001753a040bbd4da8d9dd7f27e1e80be00017507040bbd4751d070b4e78cf006f7dabfa9b9dd7f0218380000b969a8ea3abbc1013719818266524,
  0x550a329a0380014928e4cc98941e6ea685a73a036a9bb00a0e6e56f5500500002e040bbc0a00fa0e0e29dd905a73c030ccca3949036a6c50b43681d4daec188ba4eea3a0854d80f0000b8102ef0ce3509f1870c400017038,
  0x2941e6e8660c21a026aa3a46d293ea95ac819800507a2f5d93c34a044a543400005c081779e80c545c33000aa0126a8ce953ca76c006100141e6ecc4a394900a4ee070124394c850a5fe7b0140000b8102ef0874f031577,
  0x9ad2abba775515900f8009bb41c0a01f9dc1a02f84d54748da527d52b5900a000ae01b42f80005c052838205de19abc5700da184f4319c3768a78cf09d15342fd0308607c0f8009ba6b54dce8b035a2d7db8b696d836800,
  0xa7775062066000b4c00d77550a3268001000a8c38a876940053bd350020001703b02401562ae63f23ad81967604b112ea0200c03c0a4dd5706b42fa5238e11c0fb19b44b4e745df4fd3b00980ca3c1c47c91295217c00278,
  0xf6001438aaaef341540780000b8102efb216be9ddb350e9debbe1a551590361430b81980019a9893a062590a7617c0002e00c04802ac55cc7e475b032cec096200f0293742fcc433419a740014fd5c000800335312c8268,
  0xbbf3a2784f1028081778d00709f98c4c1062415468660bc4dc3009d0700003d84daee198005dfb015c05507baef5bea584d53f3ceaa0380700000a4dd9886682fa7eb015c0332d30f75bea5a9faa55501c05f000aa1464d0,
  0x9baae169cf19e13a2ef8389aa1783327e12807e7654121004c064236949dd61564018000173180636c03521609b6caa3db4b7b6dacddb9b356e83300005d3a00a0205df5e2b854ca9a9f8cad6c1e8a0a8185e0000ba6ead3,
  0x2600017590a776898c8205de7a021cc40180001700602401562ae63f23ad81967604b10078149ba081778010be032d75a2b5ec66d9a7803e9dea60ee3d00040002e0760180900558ab98fc8eb60659d812c401e0042f814,
  0x58ab98fc8eb60659d812c40240817780f9ba05000cee0273c6784e80357f1a51954ee9fab257055018abb8010013b8078149bb6bad15904a471d8cd3b0181843954ca9607ecb4c4aed7443dd2fa4c9d0f32579e492cfe4a6,
  0x53804d4b4d10862327c38953604c0002e9e13c4102ef9dd7f0ca8671a81881318201ea7009a969a210c46540518a4eb50140000b8102efb15620219e898804c004dda78d2951564ac6a6954339a0b4913e00f0000b803005,
  0x3448199a2b41140d5645d900a3ad81967604b104931a03e9381c3ef152c1850a221210340f8009f0808daa0180a3a0893cd7b66781c0000253e12ea029586d6028e8224f6e3e15903e00017014040bbcca86242209a8f00f
]
private def chunks0L_8 : List Nat := [
  0x5917655c0205df4e95b286a814fc320d052678eb50271bc1d0a58262826213fd2450a4ba8283803e2e4693c96a8400013eb0040007ca0a7990245f1001d4f75f39970700001703b00c004100269f080a782d358ab98fc812,
  0xa3ca8a7281fa7400943535004000174f04e73c4102ef33a4dc300cc51c2a04ed69a0609aeee1bc380340f80005cb98032d39a21f162ce1003479515653df394090053f23ad81967604b11321db0293c0d1206668ad045035,
  0x3e000102ef0d850dad85f0000b81005704d3c1779745461c543b4a0714d70085e0000b803001026050102ef9a2008ba07150f4741c3895377dd8c19a09a0080051d5a6a3410d7f5277d83d52404c0e0000069c334400813,
  0x9b1506f629403e000030010260501000203f31001cd504c0b426a784ff479a52865454c0bd8020000b8032d30021ec3e0da0bc07f10d3a9a8a3949d6a03e0001751e04015c132ef98a07ea0293ad43783a14b0bed2a9aaa2,
  0xaa8034fae1ba253d02f00005c018014dd5a60040982d0f73a2784f1040bbd4328d139886118cbab051c3834ab0e444cd09e04c1780002e9d1376782d30413126addf03ea1946da5a3c85a7652d09a099399f5c3740c16800,
  0x5c018014dd00204c0a4f09e20817782d0bc0da8f42319651c6d8706954d6c391110a668168009d13741b29bc053e15100a3344141b00005c018008130040b6740149e13c4102ef0bd4ea6087107232c9b86004c0d94de1c,
  0x2544ec1361b7cef3216998182a6df405e0000bb0d00100cb157308a024688fc83559001475b032cec09620205df4eaa053fa6a3403514304cf4a7c0e81f24490125d86cf9ccf05e00108c65b4aa814fe9aa9412b4c81b000,
  0x6b3015e605b0ba6d4ea8c17832b1ad95e4a22a476c580b6000172c41d04c47c91226b0d8cfb650c616c2eb980be000170069e0004091a258ab98fc83500a3ad8196760408177aa2c353493985e26e180660a87a4276818ea,
  0x9bab4c3d82d9d0004098149e13c402ac55cc7e475b03024689033345682281aac81e059d812c4124c68102ef06c76d3205e6940c666e0254635c3614304d6027605c9f13f0c45a14e61ce9fa024ba9e0681e3a484b94005f,
  0xac958d548b101b3330e524a229cc5427ca064b84d8500de1ac26194720110763ab7183a4168000c0bbc101370b83a9b29987d0eb0608506aa1400002e040bbd518d70d850f1085ca741780034a99b08d4305d0000b803002,
  0x431869f582d000136915234faa0e6e04c0000b8cd216088000170060053756987b0b617800cf19e017416ce802605162ae63f2048d1206668ad045035591764028eb6063c0b3b0257008177d3a9820e4659370c00981461a,
  0x3f23ad818123448199a2b41140d5640f02ce2485baf338cc09620205de1ec2d85d0bc0b54328d3cc95f108cbb013b02202609827a92511ac958cc7a024ba9b13e4c3a0a3414a05895cfcc8f8b9626bc58302a3e82848ab2b,
  0x53e0b40002e040bbc09d3a9aa1c41c9370c1408068130013c143585a3d83426d0ac3604c000069e0b4c0082002600a6ece805b3126addf03ea1946d1e0896001304c004000170060053a26e801026052784f15a601562ae6,
  0x5cc601899a42c135514d24e60f81680005c04c054c1334859430130000ba782d3040bbc09cc499949139e0d07d40ca38db0e01c543a85c2730d4a064518a368282d5473741c18c02600017529040bbec4d332e8a66c04dc,
  0x9220dc0002e040bbc9b8cc7980b4004ee21940e7c4c59e0b4e6252450b30c3229b02626c1bd6c0280029fe1352804c0002e00d3c0008205de0500101305a098864c54e60fa819471b61c30d911988a1ea053fc26a5001000,
  0x334a8a691054e783668cdda917d83e03c4ff5fd4dd53aa58740500005d3ba78cf0c4c990102ef2193167c2734bb52281e1b02830c968370700f13fa9b7135febf02d16a0500002e0db5b2c02ab2980e00003b40476d1ea36,
  0xbb2b10102ef014050134c59f09cd36503a9186d089e898949021d4005a06caad80ad8a000500005c6b8b5b45688885139eb05a000174f19e1898102ef062655514d24e782ea45493ea050004f19e189969cee0280298c031,
  0x56808169cf19e000b1300ac48a18144c19ab3501c82601a9ce664cb4320080002e0c0bbc1013733b3c278ad3bb20528c50301a2a291a1901a000170605de0809be2658986c06d2405a06c4d8a6ad80500002e9e33c3132d3,
  0xb44c6402d1e0153c939d740561366200500147b130cb09b3100500005d6429dda26336bc102ef4df3327912d4ec4a215a19544d2ad981a9dd7f26884300a0001700100cb157308a024688fc83559001475b032cec0903334,
  0xac958d48aa99b40140002eb214ec102efa3c052624cc5b4a1c1580caeb3b9344f8515339532a41dd5946b86c28617016800a3d6898c84d01b5d2bacd6514a22a08140000b977820b44c6496d90a764dc3012901a002c853b,
  0xb660b53ba68aa754b0ed5c540a7ec000c0016429ddae4de036624c805a9f9415a301a002764de51c9eeeecda05a00137da263203668cd69b09e1a52a201137a74a9101a002d131900a0b537ccc98a03668cd64f0d29514de,
  0x59001800802b5d68ac85af6334ec0280c0149be7927602931268cd8bbea19b98010000ba790205de036775fc086050005b31886e006800a3c02a79273ae80ac26cc4014002c853bb5f6b806d1e028b6a624c80181d67727e,
  0x6a0000084b0400000300c024051730013f2b241a801000048031a2028000030120240000302e58a030000065700280000500564c028000046c0030000056480280005d6ac868020000b9628125cc688fca06114cd15a035,
  0x7833006a879dd5146a1c50780001c0200240eed70c038e94913106b44c6668cd84f0421a553d4ee6e1454deacca441e00000b6540280000b6500280000a0e01059f00a0001003800b67402800040016ce0380000801d97c,
  0x1a8714068000400e00903bb5c71d2922620d3cac853b98832c3acc84fc0b4168000700481d820b5c71d2922620d3cac853b1800f2620cb0eb3213f02d0780001003b0240e0175ae181478e3a5244c41ac853bb44c66d78c3,
  0xbe61300003560612c0002e1ae0b4000380400481ddae38e949131069e56898c82d01b3466c278210d29b9d3d4ef77c044de4ed3a54880d0000801c0120760bad131905a30e8f5ae38e94913106b214eed78cc01aa1e77545,
  0x297c4420000280485b07e0000b8d407a00001a0506f00001a0486d0000bae486b0000b86a0660000b8c08630000505e8620000b85d85f0000049d05e0000048505c0000049c85b000004a78500000197184d0000ec05012,
  0x14048198330000e0890950000481c2571200001d80aaf423c000065ce2380000128c2340002e3622300001419a22c000022ac228000010700d56f0890000b8208410000b868086000004790850000281d81c0380000903b,
  0x3de2a40000c3f22a00000c2c829c0000c1042080000c02821c4380005c30c5280005c31c510000400ed1d0a10000e0092521400001d82044c27c0003b0408c04f00001870c4e8000187604e0000047484c8000045484c000,
  0xe01c0001419e2f00002e1982ec000120717805d0000047745c8000400ed208b80000481c26616c0000094916a0001c25f1680001c0124c82c00000680e2b80002e3ac2b400005b480140000c39c2b00000c3c62ac0000c,
  0x3d43280000237a3240000a0760580b0000240281602c00002804809000008dc8c7000008ae0c6000030f28c50000e00925d1860001d82046c308000141aa3040002e3fe2fc0002e3fc2f8000356042f40000a0220440000a,
  0x47706e00006af986d0000024bc6c0000024c06b8000025006b0000240e1300d50000ec102201a80001c01249634c0002e41e3480002e41c344000014183400000663a33c000012163380000128a3340003823433000002,
  0x5c43c7400005c2584b00005c0a8150000400e00903b20c39c00002380008000022c03940003823a390000202f03880002e1b636c0002e1c03800000129c3840002e1bc3780000129a0640000a0760640500006af806e800,
  0x180505b80c000018170921240000a0120180041d8a4148000171211e4000170f81e2000170af15e000172151e00000903b0400e0238470000ec1c02002458c760000280b8031141d60001701458e3a4000353a80d40000c,
  0x240e0b30520000481c01702e000090200700ec29040000050200140000b82a855000004100383c20040002e3663e00002e08610c0002e3d03d40002e3043cc0003b0240801c10816e0000a00620e0180002e0901200002e,
  0x6562a1842445d024c4bc71040002d71c714027c73cf2b44c6668cd84f02dda5373a7a9deef8089bc9da74a91010000100370360001003802406c090000400f41e80005c874170000400ec090381800ec000200707207d000,
  0x1328004800b5c3dc718dd306369ed202070002d7db3b696dac853bb44c66e328db91476dc34b4ff47a8fd8d4f00dc00269b214eed131902002c25d3ea7a22c5e0355902482808511c0304b2f309a3382e0800fabd01508f,
  0x12da41981c00e03283a0218630a47809000a283b812b7003000590a776898c810a7b4f934cc501612c2a0a50be080458bc06ab204905010a238060965e63382e2f405423d958a8148c20442445d024c1c3c6246d59e701d,
  0x13d2400e80098b6429dda2632042d78099df3bae35b3b694f6db29101941d4dd1daf89fc0480098b6429dda2632041348091b20c2a828da0f4754f27faf80240026998b6898c85414b6429d8100be11ad7db3b696d81bd3d,
  0xa776898c81003a3669ea68a0e9bd45077060000f309013d2240e800b214eed13190216be628099bc076770d94d27984809e06154283a98040d2ab0a780120006f8d514324010000b6637c6aa9514341d510775154f4f3090,
  0x9ef6429dadaa0c0dc699fc1a89bee8d77aec9d43dcd054f596b10df1aa286450300016898c8090613e1344ee4d3542a8a6c07136af7298ac75953c009000a754f580afc9fc1c0009dc9a68f5454e00dc000091a87f069d90,
  0xb214ee88ada4d0a568f4deb70a6c400000134902f846b214ee770374d3446835500e53dc184c51013783fa9ea4d68ee88120600027b8bb0c15414c0806955841686c6d6200004f70e4a8ae8d263cc2404f02010000277269,
  0xc02ed39a8a99d309532791dd5941686c6d602400269a49314064de52b41c7a5535449b83bccb514a167a00c00131534d2411f4793851c0194f43aa9b1e954e7a26e50b32c06000b700494dd0711e000185afb676d2db009,
  0x4df47a7c0d43f834c04d90a776ba625241880ad43a73046a2abacce50aaa93cd05acb58d4d296aa4030ef8b617122c06000ab75714f80c0016429ddaf08c17c04d240616ceda5b61009a677dc60189a283cf81e89bcec877,
  0xb214eed1319019446aa0303d9592b1cd15520ae71273018000699fc1a89a27c01da0e9bc04d90a776898c80c061590770809a2dcc5900c00019ad131914b6429d8bb38a2000051e4f147eb2d74aeaa9139ce206000134507,
  0x4f141e794c5aa823d450924ec9b68827d1273a53fa84aae23c002919d97753f89300134662cccb0977d48b73acca34490009ad4b13508f0000ac65a8a54d33818000b5f6cc699fc1a80306f8d5143228060004d141d37809,
  0x632032660309ca9e2b25634faaa49100c0016898c8090193302a0a59e5316d7db3b214ed4ad075440c047892a7a7984809e0400c00051ea0f3ca62a8aae82486d87012f54ea926d124000338666e225c000099996898ccd1,
  0x4ff55c498003cc2404f020040000180099e53166600c9dd6898ca7d9969d8478b210024849000aa01c94c5101640013ea9a165415b9a74551828490009b53384988f000026665a26333953c564ac69f55492206000004da2,
  0xb5d332790309a2202fe4e211e0c0005e5bdd58847800060026794c5998032775a26329e1a502011f7f13b080bbedcc1800098a0c004cccb44c653c34a040248064eeb214ec4789310170aa808f001359b9d2712749a74aa0,
  0x124d2aac0df1aa286450930016429d8bb0c00c06a1fc1a6032770099baa3a8e88f0ce19840374a48074490a6afd5fe8028311e000ef8b617122c4900006003004d90a776b847ce209341d37a7305623c0000c9dc026c853b,
  0x1b42029200918005418590a769bc15a730473a54002300002460015060032c853baa154430a9da0f3a537a730563680008f060350fe0d30193b804d90a776898cd1d1255fabf8934f0a5a925110e4a0c30cf614c3000051d,
  0x9dc026c853b0c02ec6001503a2483ada3afa9bc6d5070ce1984029e6e94928e28050f32281988aecaa80e8000123000a88fb214ec5d860060350fe0d30193bac00da0ce1994b37469407411d8e1be35450c8a03a000064ee,
  0x16898c80906034cfe0d403b31268a7869408eb25634fa030c9d054deaa153d750120000481d9a3312d13194f00c0699fc1a8d2811d644fa24c0a80ca0e1841129aaf14155400c00037c6a8a191408c000301a87f06980c,
  0x3a000060cd0cc19c2a0a56e00c04c8c51942a5de3bd0b40c00000c0b62940e86d1ee38c450c77b20c00006614a2ece282b00019852a7dc4828c5d9c5046000580c303606c000f001816c9e06d0de2e40e8005dcbc07a80c,
  0xac81614d549046002b227dac6aa4910099e09ceba2d3bbe4145885469544136548a0606e7706701833508812ab09feb6d6c2dd410119859fea3e9283003a264628ca152ef067bbd0fa169dd01d0000302d81d0da4ac5c86f,
  0x373b934d51aa00e2aacda4fe9b2b64cb4e4074005640b0a6811d51aa89c00dd1e046002b227d012b4e78cf0bbe075545050b0a6aa8d5440430c6101ba3c1c4181e612027a4781d00007c1b0300015913e823a0a0740e800,
  0xaa09a430800ab8a0d425800b400262cf84e69b281853001602be81206c0013ead39e33c26e423506a12c057d02408c000096940755151eaea9c2780530e208262cf84d8a56a101d001592b1a7d162aa40e823a2141554575,
  0x258282d4f8530a9a8187500002411a854e147837e009b3336b0812c1816a7c29854d40c3a8005a73466e87c0460000481d4f148a91a7d0463e037d1eaeaa8c0e800012a882d0121e35f030cf850ca444606f00006d4f4ee,
  0x50a185f8f20255754227fafe2280051eaea9c040000012b4e78cf09a3374fadf64ff39ebf8121965de62cf84e6a6ea107d00007404a850ea9f2b2d6254547abaa709e01c4298200ea0014281d01208c3ad750df36666d61,
  0x12400040075a460740488f050a1ab28bf6e63ca7b012533572aea9f4ff5f8478001001d69181d98b3e00dcee4d35401c26c9b42caf756511e0000e8090eb48a8207d10022a62cf80373b934d500709b26d298bdd5943a800,
  0xa400278cf0c4d478380db0a8294320cb53604dc48974fe0c26e8750000240e875a4623d69cf19e13466e87d986192fb27fafe04865d432eea6e7c01d0001d40488011e249434f80373baa8a6911e0005f8d96e606cddd54,
  0x3623c005230a829404ad3997536784f1a3d8986d8700e2148f309013c1d6a955412e1480026ca84808618c291e1d4000099e33c31351e0e036e9185414ab4e65cc69875367c26ca841d668d4103f08d458976954154a852,
  0x26782d303b48e6185211f3e00dcee092844090929a35053c28b6954155129aac8148004c305655708d3f9bb37145a9aa0a2480053a9aa0e5ba06007200169cc3050a1a9d4d533a048534dd4f158eb22a7a0aa6aaa072,
  0x695590104c59f80c0098a50a825c498000a4025698929f143ea9554050a1908d3a9ab350090a60b53753e8920001480e809a9b3c00dcee0921ad088670240e4fda86a0786c47cd19ba0acaad401240013c27d6955915108f,
  0x52b5080c0000133c278ad319624e6ece1bed39c51899aa95454aa9b0315fd3f8180013baa94f35369fcbbb8914600004ad39cf47a78cf0c4c1c4338665383cebfa9b51b3e04c80001347a78cf0c4c1c4380db5a777e11a7d,
  0xee0dd4acf8040a284607d00007404d4d0307d681e1b0fa9e1a5052124a880c0000133c278d1ec4d5083882052b3e049000ac75902c2a74fb4142900003a026a6cf09e21484951ec4c1c40c4d18469f5a55640413167c26c,
  0xa462c42d0930015940c01d0134783b8374e0a905786f98b3e29ca7353736a6755dbbaa214753f1240014508c99ca3539cde0de0000c01d0123e03e8524f148a91a7d0de16a8f07706e9c057a9b9f0a294688c0a400004aa2,
  0x30074048521141f6b0d625481dc144f80373baf7269050000290180135944908a0373b934d50bdc264090611e35f0450009bc24d360389b4264000521255940c0099f0a185f8f20255744988a4ff442bfd7e53e22800522,
  0x4fa1682d0000300a02901b0ee22849009a3c9c057a9b03a9a451aa4ac69e17c522a46168518000300a02901b0ee0268f27015ea6c454de4e607437cce5114a69bd41126040518000121f5530f8ac2228004eeaa29a429000,
  0x91e0a0000180133e288a69aa554f01a6e0fb8766e29f5415f41b5800eea354508c03a0000c02803b54aaa2690300000c0280a40740481ba3c1dd380af536228494de4e628c2d278ac6a9037ccea6aa200852d03a00291523,
  0xa014154608a0000740c5240129a67701b40430c6151e0ee201382aa1142bd4dcde4e60a2808925100926728554940282d65ab69b94d2929b80a0002aaa6f4fd524dabbaa3ac055d5575714d27ca0a2480028a1187984809e,
  0x610cad2223c46708414000098044088000314900481d0513de830bf4e14794301b98b5403926c1141843ea981f15840e80050b3080d85f08c2494a537bdc9f26d06152157030800a814e0300bb4f9596b182d0d8dac49000,
  0x3b33004cf04e731278ad3a49446835fc4d806e86d1e196a1438cc30c8a6c141e61202783a82800004569a8598747a78cf0bf80c29fb899ba08f1129405c9e4280cd0b6ad05408719e010470a413ab30538eb166104150d0,
  0x6137410a9c0420002ec2304158c180000500600ecc40133c278d240c8a3417510aa65566ed3cb0017541820ab958d3e02e0000a00c01d988026784f105c174bd29a041590170000c8a366ece10465541061daa40b800018,
  0x4e731169d2401f462ba62450a6766181214c26eb600f0000a00c01d99802678273988b4c10a86a753503899d07c048078a601e0001401803b33004cf04e731278ad3a49478389e61202783a82e98734142a7ca0783508a8d,
  0xbbe060000090314900ead39e33c2624cc4e60a007cf80a69b142cc30c80844502e19750a9f813536a53129554f34f29900f00006c094ee2ab4f26eb4a534a8ab202e0015d00d8129dc5541b56c5000840001803b33004cf0,
  0x9d00740001d0133c278cc501f41c3228caef46c6d87050f3f29f81352809032a85a482942a097bf98054dd8e04200007d0798a0267826c5a75026a5009a006143d17aed5dc39d4d54f40c1f62250a1269202b03a002624d1,
  0x3a9c28bd76aee9d410d409a0a9d54565c0188a770524d354300a989b4a781c29dad7406c028e03a002bbdd25195041080098a03e838099e007410cc49a35040fdd252836c382a3048d2b0d8a50a825e772952f76393fa9b,
  0x7c1314ae02060002775504d2130005704fea12bf83e00009281a88060002805400be1180781daf14728380902148b0d89205140e85269aa0a547c561ac4a901700003b31407d074d8a626d29eae17754702800003e83809,
  0x960c13629899d3694429ebbb5c01f284a4586eb78530a03605a8855682f4540a719e3a40221a0b83a00a0eb6100a995a444808a60d80b0001d06f05f08cbb978127296d502980001e0768e50005c78aa0d7898b41c1861b
]
private def chunks0L_9 : List Nat := [
  0xbc091b4bcc41a0bc3f02809830c614b90500029fd4117621c540cf0082385209d98a03e83a6c05080d4f0c1a6f369f9a970500000781daf1472b803e5093f2b78aa5175041700002203c0ed78a3931683d0005c02ea09e2,
  0x641f817a6c406306673f152ea62b2d634f00bc0004c18630a5e02f0000440781da381415a0875622a06780411c2904eacc14e3ac20b081663401532b052ac85124410abcc6b80b05c17c234c5a0f3fea0d3f50a8a4300bb,
  0x562010470a41ae2756608514e3ac59841054341842f36560a5222b21440a14a05b4660930da85408151a882f060132960c224b078140000489b2672984f54e6b22780600000781da3931683824c361500585f08c219b4bcc,
  0x9e2b0e8e541a7e190158aa5373b80800001e076bc51c0160bc14523a36a2ea0d3f02002c0000b0be1180781da3931683aee5e049c4b61b9f80914a5410c02ec2f35205e0000880b0be1180781da39316838505682a0438cf,
  0x180adb90500b6ad05408719eac40208e14835c7a89d1e0b30428a717a3ac240410544640a3086560a522233564ba0433707980c82c87e0c425e5e3c51065cc930ae6c42600600001e076bc00901753683cc59e09b281e1b,
  0xa814000c02b07c6767729b0160000781daf002405d4da0f3167826ca06b4e8e01051746c064d14fb37140a84ad80300001101e076bc01051746c17294ba54700480ba9b41e62cf04d940f0d85414b3c5618645373b833866,
  0x4f940e86d4d03ca1c0801d51b3a273a115414a806000add5bd4181d000a943dd61aca08008000012b4e684d498602eefcdd9c2a10104e7acaa3458d7f4fe0300000fa0e0266281da395e005ad39e33c2a6a6c58740f0d80c,
  0x3cc2404f01d0980794c020ac20780000fa0e02cf309013c074260520135954b89953ca36ac8f103c001010c318523c0e8000122fc0580fa494703fe0c0403e30001000002c07d07012b4e784c39a9342c2a6c0194928e285,
  0xaf00881580001802c07d070127984809e03b3b82904c4d2a867bcf603c3e13e820ac89e02d28d53c3c6be02800002c07d070120305f9e61202780801d0a413150cf603c3e13e820ac89e02d28d53c3c6be00c00003e8380b,
  0x99aa569f08ca7417c2300b057596ae8934fe2942a56baff5f938284af146c038191a40cc0e01d00e0000580f1162f0642c806a2d40c8e07ac0640000b01e220038846d222c642c806a2d40c8e07ac01c0000f0d016938278,
  0x9bb5c29e580518d2a8dd6f040a0eb25244fa064000099e13c40380b01f41db9cc49a27984809e03a069a5020ac7590d3a7da360300000901801d6981800e0000600f0120a027007a389c13ad7700e0006c80fa0e0247929b,
  0x320000600701603e8380917e040f309013c1140f01daf03e0260200449e02d28d53c3c6be01000001c07d070133c0060640334e834cee09219c33039018000038090181927800b01f41ec29e612027946a6c03b54277155,
  0x4eb5c07a29b01600003a7e16f5c1380210120000480fa0e02c0380c020dccf309013c076770520989a67b81e1f00800ca8d9bc1693627807158e6d29700e0000600fa0e02c038106e67984809e03a130290091e35f2bea9d,
  0x1c058344fc10134cf701f5c138576aee9d6685df54e3d80580000e0ec3b83708f4c05ba8a11803c000076e602c062699ee1545b83ba600dc2380b00001e770401e806c2880c000dcc0485508548290cf750a9a684505,
  0x380000380c4d2a84058bf0209f85b83ba3c1dc4027055541a8281c1f09f53b9b8ab89cd494daa6ea5c0e00000e426ae81c00001e7b01916e0429783b08e0dc080000ab48290a8503200003a7eae09c2bba750f6426ae810,
  0x160000385201810023a69aa8030000520a20400601b4d3550060000321082a810aef4153826ea0c04000275af15b155010000a84058bf020070048420334153ad78ad8aa80580054202c5f8100189a40e05503341a82a8c,
  0xadeaa01400000e9c276d1e0760880000703a9a6a9e034dc9de6e61d03c002aa5524d207400007016032c029d0a4070200474d3550058000ab48290a8003800003a7e5041569000c0000300580b00001c05d804fc14408036,
  0xd80b66f55c0500b8210a038e27c7d0221ce1dc1b88015e11d5500b03a07807d0617e0ad3eddf16e4629fd050bc8cc6b23983c088000115e02382800456833c5402f00017c2308d07ed4c170000be118300bb6d60ac00570,
  0xd80b6608510840414302eb434e015a92a820b8000074ee1440e2a20200c00002f00e2f82686c05a3e2c85afa776cc1584c02e0a00001100e0bc5f2ee0a0ad05408709a0105209d59829c758416102145e87a0280a995a44,
  0xa0ad05408709a0105209d59829c758416102145e87a0280a995a445d0ac41486c05b600184de044aaebe02e14071c4f8e70161302381d53f54d348329ee03c00b730120240000717e0ac5be1106400017d800500c0112ab,
  0x6e60040000705002412277044024000070aa14690282af8040090240000bc0380917c1343602d13e9fabe57d556a081102ba743b05ba8f9a40927a01d53a0880000750405c264f408ea440f5300440000882f00e0a05f2ee,
  0x1c290c703f96da0087283a8720080001105e01c048ada3a0a05f2ee0a0ad05408709a0105209d59829c758416102145e87a0280a995a445d0ac41486c05a280e389f4fc6e2bfd7e1ce0c80b84c08e1e6a9a699ef4c0008b7,
  0x40000882f0be1181686c17cbb826850008ad054087148ac44eacc10a29c5e8eb0f410415014610cac14a44564ba01400915b4740084207ed4c8d9001d4d7ca816900477c5b0b88723b472bf900200017d1d0be11abfd7e,
  0xa414841f8029b55546f0740a63bc282b4150270048cf0140000882f00e14c282b410e2a00304b10a2f41f85f08c3783a3544ec0110d0145e8104150a42a0c217989d3facadf6a44258ba2b9969014fd80480000e9ed3cd63,
  0x13e9dcdc5641ce0894701705013134847aa803ea605855152c0b80000ed293bcee1dc11c1400000ed293bd3aa6a2dc1100000ed2a8e8f1b5d68ac82776334ed57cee1dc11c0600000e0bc0885f08c9f8ef80c6316b82a842,
  0x10aad05e8a814e33c74804434170670e81d6c201532b488ba00bb18b5c15421520a420fc0109c1ded50b48e41da410048291be35450c398263a80100005e912b25ea11b04c1480002201c298505682a067801018d28501c7,
  0xa0a9f56d51eaee0f40480000e005a500200d58eb22a7550202bc03d014000038720b011eaa00900001c18277b000900300000e005a500c01400aac5dd4ef5542ad204f60080001105e0040634a0be1186f07400c14c25850,
  0x6330400a6e0e53de835b44e09d7065b6aef6e0092a20375940ea99bc34e001000002d2801006ac958d54809b5c1440c824b013780e57c02136805a730995b00daa803b4142c00100001c00b4a00401ab20220509a40480a,
  0xa3b5ed3f8f1633688030009bd5c2ae26c50936a674f652001800001b5d30418db00aa14421019b6400a844f6a0b6d13adb6a0d6e134d53036808618c2536a56bc565516a9ef0d413cc2404f48f004002d75b0b6410828855,
  0xb316880500000e0080080aa975dc23a700980188480600001c010010135e0032aa2129de81d614f6028000070049c13ad769a0a2d46021a7c2dc0480000d532a9a6900c00003d640020087b0479dc1482626952f4180327e,
  0xcaa6b0a7713e71c5003ba3c1dc1ba7008f4180527e37157473a7301e1be67091a5e4600580000e004010f600c0ee8f07706e20138047554a92a9d05ac29a53bd060149faaed5c50801800077100aaa8f270a3a2beb4567,
  0x3a0794faa0b015f53f00b00001c010064d33baa984700c000038060020087b00b0189c2bbd7654e01800007016018008021ed5e28354c54e11e8284c0189f94f51daf89fc78b19b4403000570adea100600000e008008f6,
  0x1ec0180587208e0754c80aa989c004d77002000038010043d80300b0e411c0ea990774783b8804e0a92835610149dd3f00cabb57037d3801ea4c0500000e0180587200427ce38a0b5e39ed99b8018000038060049a677047,
  0x51c06aac00600001c0082f0222804f9c79bc39e782d39a208c7b04a5533505bd8fa8011d474ee093776bfd7e0863857704d0a0334022b415021c5209d598214538bd1d618c7402a028c2195a434789121380200001c00802,
  0x9bc39d69cf19e000afe047b1e2de9d4d59a82980100000201c010a013e71e6f0e79e13c4034d516f63c23cee03486c0100000201c5009f38f37873ad300c2de9d4d414c0180000100e0085009f38f37873cf09e363cc2847,
  0x4ee01a620085a73c26681816e07c0300000201c0127769401969ce19c013e76d0600c000038010049dc030b713e71c50590b5e05473d3bb675aebf8560e4b69424f600c0029d4cd14d6bed9872a4c0180000700227ce38a0,
  0x34ea6a99d01000000807a3a05569ce7422a827755308e0180000100e0093bb4a00c022d15af02a0358cdb3b6b476b5dc09dd6dedfdb9b7d6eacdd9a00400000807694b4e78cf09c33800d29653411ea980800001c00802,
  0x817f0358676e80080000700200a6ead39d09fab800616f4ea6a87800c000008070053a13f5705a7374030780315044a0060000040389f1d95004a006000004038024fd4740acf19e001afe0470102de980910c950001000,
  0xe0056980c0000080099a01600001007b60028000020620240000298202000002b5c01c000026300180000100e0bc0103c04c0080000100e27ce38a000401ac80e7a773ca7609a4fc2debe28252330a9ecf41881d8300bb,
  0xbc4481e00003c06dfc03a00000cdd0380001785e036000048df03400008ab40320000b80b05e35c0c00001800803cc602e000058060a80540000b00c2940800001401c015b2014000038019e003c000070033c406800,
  0x6600004a14064000048b40620000a8186fa060000070033a01800001e0345602e0000245082d000060080156aa0ac0001880c0a40001575e0a000002020055b9026000018e9824000018a98230000204a822000031da01f,
  0x5e34021000016032ef8400000248003f0000246603e0000246503d0000246483c0000bc9b83b0000209a83a0000207c8390000246303800002073037000004fa0360000214683500001acd834000024055b4014000040b9,
  0xe0041382700003c06e260a20000100b0024142780000d668270000136d82600001a5a82500002e93c0a80002a041b08100000206e04900005c05a840900001793d08e000064dc08c000048d508a0000100100e34421800,
  0x11e018000080120800400001e04c01000004004220010000440a01100005c06001016864060000040042b8540000040380234001c0000700400435053000008008030060000780d5860340000c0f81480002f1480bc00002,
  0xc150078000060182900b00001e8e8090000182400800001801803000018138070000040e00709e1002300800c026b8580042a4ad0a87a820180001c09e0b40d0070a62e8181df16c2e2490090000042880100002c0b806,
  0x3805c078149240681e03f019596320330da0880dd400c00ed770500322a04382e5631dc1601f7621b809800026024008120240000980906a080000130122e00e0000260245b01700004c049df02800004007afe04c00003,
  0x1a0180001c0120041000302405c040130620f822c000741b42481ba814fcbc8ab19f21c0204103cbd0258111d0014028000061805d82b0360000081402e0240e0130620f81e03292638a1d0ed1cb0000d00001600c10009,
  0x2405c0400b08b594548cf0080f406031a814fc015352f2090f24870820780ab095e91fc1280e4b8c800400001e02c0481402e00410006024116b28a919e0f4060311da0ea1d01b2055029f802a6b748121e40300a438047,
  0xcc098008000141300300001e02c0b80100601c0e01403404c22d650180c41f0050700f454c6519e388020060102ec0d8370720edee2ee1022082842603209417b0913a0d8598415992621d842094cac0280000203c10003,
  0x260180000f00602c16d650021805d81b06e0ed7704d0a00100c8a810e0bc4eacc10a29c5e8eb0863a015011610cad1e002000080090070195029f802a6b74ae0001002002df80100200000809b7c0d0275bab720180e867,
  0x213400800002bb80480001601804810006000050010060ec008000140dc0580000206c0500000200c5d8090000040186000c000030010020000300c010000028090660140000608a0180000200a0140000203401c00002,
  0x105e804000008040160040000500910a0100000400e0500e0029300080000a016b30050000080201b0040000100509d0140000500b0080bc020000140b80600001421c05800014064050000020100200001214005000,
  0x2008004018230020000100c00c01414002
]
private def tree0L : CTree := CTree.leaf 11 11 2047 63 2847 99 (tags0L_0 ++ tags0L_1 ++ tags0L_2 ++ tags0L_3 ++ tags0L_4) (chunks0L_0 ++ chunks0L_1 ++ chunks0L_2 ++ chunks0L_3 ++ chunks0L_4 ++ chunks0L_5 ++ chunks0L_6 ++ chunks0L_7 ++ chunks0L_8 ++ chunks0L_9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0L : checkSymTree 480904 183072 autsM0L autsA0L autsB0L specs0L (cubeToCls [(43, false)]) tree0L = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0L : Refutes (480904, 183072, [(43, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(43, false)] hc specs0L tree0L autsMOK0L autsAOK0L autsBOK0L check0L

private def autsM0R : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0R : autsM0R.all (isAutWord 8 m8Word) = true := by decide
private def autsA0R : List (List Nat) := [[1, 0, 2, 4, 3, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0R : autsA0R.all (isAutWord 7 480904) = true := by decide
private def autsB0R : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0R : autsB0R.all (isAutWord 7 183072) = true := by decide
private def specs0R : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (2, 0)]
private def tags0R_0 : List Nat := [
  0x5d6710005167100049671000494710,
  0x49a710005d87100051871000498710,
  0x51c7100049c710005da7100051a710,
  0x4a0710005de7100051e710005dc710,
  0x526710005a4710005e271000520710,
  0x5aa71000568710005e671000566710,
  0x4d681000496810005d481000494810,
  0x518810004988100059681000516810,
  0x51c8100049c8100051a810005d8810,
  0x4a08100051e8100049e8100059c810,
  0x5a4810005e2810005e0810005a0810,
  0x568810005e68100056681000526810,
  0x496910005d491000494910005aa810,
  0x5d89100049891000596910004d6910,
  0x5de9100049c910004da9100049a910,
  0x5a4910005e2910005e0910004a0910,
  0x568910005e69100056691000526910,
  0x5dea10005daa100049aa10005aa910,
  0x51cb10005e6a1000526a10005a4a10,
  0x5a4b1000520b10004a0b100059cb10,
  0x5dec100051ec10005e6b1000526b10,
  0x5e6c1000526c10005a4c1000520c10,
  0x5a4d1000520d100051cd100049cd10,
  0x51ee100049ee10005e6d1000526d10,
  0x5e6e1000526e10005a4e10005dee10,
  0x5a5010005e6f1000526f10005a4f10,
  0x569310005ab010005e701000527010,
  0x594618005546180051461800494618,
  0x498618004586180051661800456618,
  0x45a618005986180055861800518618,
  0x45e6180049c6180045c6180051a618,
  0x4606180059e6180055e6180051e618,
  0x5e2618005a061800520618004a0618,
  0x5e66180056661800526618005a4618,
  0x49481800454818005aa61800568618,
  0x45a818004588180041881800456818,
  0x4a0818004608180045e8180045c818,
  0x526818005a4818005e281800520818,
  0x5aa81800568818005e681800566818,
  0x4589180045691800494918003d4918,
  0x45c9180045a9180055891800498918,
  0x4609180055e9180045e9180049c918,
  0x5e29180056091800520918004a0918,
  0x5e69180056691800526918005a4918,
  0x51aa180049aa18005aa91800568918,
  0x5aaa1800568a18005a4a180051ea18,
  0x5a4b18005a0b1800460b180045cb18,
  0x51ec180045ec18005aab1800568b18,
  0x560c1800520c18004a0c1800460c18,
  0x45cd18005aac1800568c18005a4c18,
  0x520d18004a0d1800460d180051cd18,
  0x568d18005a4d18005a0d1800560d18,
  0x5a4e180051ee180045ee18005aad18,
  0x568f18005a4f18005aae1800568e18,
  0x5ab01800569018005a5018005aaf18,
  0x5d4520004945200045452000569318,
  0x598520004985200045852000456520,
  0x45e5200049c5200045c5200045a520,
  0x5e252000520520004a052000460520,
  0x5e65200056652000526520005a4520,
  0x51472000494720005aa52000568520,
  0x5967200051672000456720005d4720,
  0x5d8720005187200049872000458720,
  0x49c7200045c7200051a7200045a720,
  0x4607200051e7200045e7200051c720,
  0x5a4720005e272000520720004a0720,
  0x568720005e67200056672000526720,
  0x4569200055492000494920005aa720,
  0x45a920004989200045892000496920,
  0x55c9200049c9200045c9200049a920,
  0x4a0920004609200049e9200045e920,
  0x5a4920005e292000560920004e0920,
  0x568920005e69200056692000526920,
  0x55aa200051aa200049aa20005aa920,
  0x5e2a20005dea200055ea200049ea20,
  0x568a20005e6a2000566a20005a4a20,
  0x460b200055cb200049cb200045cb20,
  0x566b20005a4b20005e2b20004a0b20,
  0x49ec200045ec20005aab2000568b20,
  0x5a4c20005e2c20004a0c2000460c20
]
private def tags0R_1 : List Nat := [
  0x5aac2000568c20005e6c2000526c20,
  0x4a0d2000460d200049cd200045cd20,
  0x45ee2000568d20005a4d20005e2d20,
  0x5e2e200055ee200051ee200049ee20,
  0x5aae2000568e2000526e20005a4e20,
  0x568f2000526f20005a4f20005e2f20,
  0x56902000527020005a5020005e3020,
  0x554628005146280049462800569320,
  0x5186280045862800456628005d4628,
  0x45e6280045c6280045a628005d8628,
  0x5a4628005e26280052062800460628,
  0x568628005e66280056662800526628,
  0x5d48280049482800454828005aa628,
  0x4d8828004588280059682800456828,
  0x4dc8280045c8280045a828005d8828,
  0x5e082800460828005de8280045e828,
  0x56682800526828005a4828005e2828,
  0x45aa28005aa82800568828005e6828,
  0x51ea280049ea28004daa280049aa28,
  0x5aaa28005e6a2800526a28005a4a28,
  0x4a0b2800460b280049cb280045cb28,
  0x5e6b2800526b28005a4b28004e0b28,
  0x460c28004dec280045ec28005aab28,
  0x526c28005a4c28005a0c28004e0c28,
  0x49cd280045cd28005aac28005e6c28,
  0x526d28005a4d28004a0d2800460d28,
  0x59ee280049ee280045ee28005aad28,
  0x5a4f28005aae2800526e28005a4e28,
  0x5a5028005aaf2800568f2800526f28,
  0x569328005ab028005e702800527028,
  0x49673000456730005d473000494730,
  0x51873000458730005d673000516730,
  0x51a7300049a730005d873000598730,
  0x59c7300051c7300049c730005da730,
  0x4a0730004607300051e7300045e730,
  0x5a4730005e2730005a073000520730,
  0x568730005e67300056673000526730,
  0x59aa300055aa300051aa30005aa730,
  0x5aaa30005e6a30005e2a30005dea30,
  0x566b30005e2b3000460b300045cb30,
  0x5a0c3000520c300045ec30005e6b30,
  0x5aac30005e6c30005e2c30005e0c30,
  0x5e6d30005e2d3000460d300045cd30,
  0x568e30005e2e300051ee300045ee30,
  0x5e3030005aaf30005e2f30005aae30,
  0x5daa380059aa380056933000569030,
  0x5a4a38005e2a38005dea380049ea38,
  0x59cb380051cb380045cb38005aaa38,
  0x5e2b3800520b38004a0b3800460b38,
  0x5aab3800568b3800526b38005a4b38,
  0x4a0c3800460c380059ec380051ec38,
  0x526c38005a4c38005e2c3800520c38,
  0x59cd380045cd38005aac3800568c38,
  0x5e2d3800520d38004a0d3800460d38,
  0x51ee38005aad3800568d38005a4d38,
  0x568e38005a4e38005e2e380059ee38,
  0x526f38005a4f38005e2f38005aae38,
  0x5a5038005e3038005aaf3800568f38,
  0x569338005ab0380056903800527038,
  0x5a4a40005e2a400045ea400049aa40,
  0x460b400049cb400045cb4000566a40,
  0x5a4b40005e2b40004e0b40004a0b40,
  0x4a0c4000460c400059ec400045ec40,
  0x59cd400045cd40005a4c40005e2c40,
  0x5a4d40005e2d40004a0d4000460d40,
  0x5e2e400059ee400051ee400045ee40,
  0x5e3040005a4f40005e2f40005a4e40,
  0x49ea480049aa4800569340005a5040,
  0x5a4a48005e2a48005dea480055ea48,
  0x45cb48005aaa48005e6a4800566a48,
  0x5a0b4800560b48004a0b4800460b48,
  0x5aab4800566b48005a4b48005e2b48,
  0x560c48004a0c4800460c480045ec48,
  0x5e6c4800566c48005a4c48005e2c48,
  0x460d480055cd480045cd48005aac48,
  0x5e2d48005e0d4800560d48004a0d48,
  0x5dee480055ee480045ee48005a4d48,
  0x5aae4800566e48005a4e48005e2e48,
  0x566f4800526f48005a4f48005e2f48,
  0x5e7048005a5048005e3048005aaf48
]
private def tags0R_2 : List Nat := [
  0x5a4d50005e2d5000569348005ab048,
  0x568d50005e6d5000566d5000526d50,
  0x526f50005a4f50005e2f50005aad50,
  0x5aaf5000568f50005e6f5000566f50,
  0x526e58005a4e58005e2e5800569350,
  0x5aae5800568e58005e6e5800566e58,
  0x56705800527058005a5058005e3058,
  0x569358005ab05800569058005e7058,
  0x566f6000526f60005a4f60005e2f60,
  0x5e3060005aaf6000568f60005e6f60,
  0x5e70600056706000527060005a5060,
  0x5e2e6800569360005ab06000569060,
  0x5e6e6800566e6800526e68005a4e68,
  0x5a5068005e3068005aae6800568e68,
  0x569068005e70680056706800527068,
  0x5a4f70005e2f7000569368005ab068,
  0x568f70005e6f7000566f7000526f70,
  0x5693800056937800569370005aaf70,
  0xb1062010a9062010a10620109906201,
  0xa9462010a146201099462010b906201,
  0xbd462010bd062010b9462010b146201,
  0xa9882010a188201099882010bd86201,
  0xa44a20109c4a2010b9882010b188201,
  0x9c4c2010bd4a2010b44a2010ac4a201,
  0xbd4c2010b44c2010ac4c2010a44c201,
  0xaca22010a4a220109ca22010bd8c201,
  0xbc8830109c883010b5222010b4e2201,
  0xbd883010bd483010bd083010b4c8301,
  0xa9ca3010a1ca301099ca301091ca301,
  0xb50a3010bc8a3010b9ca3010b1ca301,
  0x9c8e3010bd8a3010bd4a3010bd0a301,
  0xbd4e3010bd0e3010b4ce3010bc8e301,
  0xbda83010bd643010bd243010bd8e301,
  0xaa0c4010a20c40109a0c4010920c401,
  0xbc8c4010a48c4010ba0c4010b20c401,
  0xbd4c4010bd0c4010b50c4010b4cc401,
  0xbc904010ac9040109c904010bd8c401,
  0xbd504010bd104010b5104010b4d0401,
  0xbda84010bd644010bd244010bd90401,
  0xb24e5010aa4e5010a24e50109a4e501,
  0xbd8e5010bd4e5010bd0e5010ba4e501,
  0xb4525010ac525010a45250109c52501,
  0xbd525010bd125010bc9250109c92501,
  0xaca25010a4a250109ca25010bd92501,
  0xbd645010bd245010b5225010b4e2501,
  0x9a506010925060108a506010bda8501,
  0xba506010b2506010aa506010a250601,
  0xb4d06010bc906010ac9060109c90601,
  0xbd906010bd506010bd106010b510601,
  0x9c926010b4526010ac5260109c52601,
  0xbd126010b5126010bc926010ac92601,
  0xa4a260109ca26010bd926010bd52601,
  0xbd246010b5226010b4e26010aca2601,
  0xa25070109a507010bda86010bd64601,
  0x9c507010ba507010b2507010aa50701,
  0xbc907010ac9070109c907010ac50701,
  0xbd507010bd107010b5107010b4d0701,
  0xb4d27010bc9270109c527010bd90701,
  0x9ca27010bd927010bd527010bd12701,
  0xb5227010b4e27010aca27010a4a2701,
  0x9c928010bda87010bd647010bd24701,
  0xbd128010b5128010b4d28010ac92801,
  0xb4e28010aca28010a4a280109ca2801,
  0xbda88010bd648010bd248010b522801,
  0xb4e29010aca29010a4a290109ca2901,
  0xbda89010bd649010bd249010b522901,
  0x8288311072883110628831105a88311,
  0x6b0831107ac831106ac8311062c8311,
  0x5a8a311083c83110838831107308311,
  0x62ca3110828a3110728a3110628a311,
  0x730a31106b0a31107aca31106aca311,
  0x62d4311083ca3110838a31107b4a311,
  0x9b9431108394311073143110b2d4311,
  0x6b163110b41431109c143110b394311,
  0x828c4110728c41105a8c41107b56311,
  0x6b0c41107acc41106acc411062cc411,
  0x62d4411083cc4110838c4110730c411,
  0xb314411073144110b2d44110aad4411,
  0xb4144110a4144110ab9441108394411,
  0xabd64110b35641107b5641106b16411
]
private def tags0R_3 : List Nat := [
  0xabda4110b3984110ab584110b3d6411,
  0x62d45110b41e4110ac1e4110b3da411,
  0x73145110b2d45110aad451108ad4511,
  0x83945110b3145110ab1451108b14511,
  0x8c145110b3945110ab9451108b94511,
  0xab1651106b165110b4145110ac14511,
  0xb3d65110abd651108bd65110ab56511,
  0xab985110b3585110ab5851108b58511,
  0xb3da5110abda51108bda5110b398511,
  0xb41e5110ac1e5110b41c5110ac1c511,
  0x9b946110ab146110b2d4611062d4611,
  0xab166110ac1461108c146110ab94611,
  0xabda6110ab586110abd66110b356611,
  0xbad441909ad4419062d44190ac1e611,
  0x9b944190bb1441909b1441907314419,
  0x9b1641906b164190bc1441909c14419,
  0xbb564190935641907b564190bb16419,
  0x9b584190bbd641909bd6419093d6419,
  0x9bda4190bb9841909b984190bb58419,
  0x9c1e4190bc1c41909c1c4190bbda419,
  0x728e5190628e51905a8e5190bc1e419,
  0x6ace519062ce5190a28e5190828e519,
  0x838e5190730e51906b0e51907ace519,
  0x73145190bad4519062d4519083ce519,
  0xbc145190bb94519083945190bb14519,
  0xbb5651907b565190bb1651906b16519,
  0xbbda5190bb985190bb585190bbd6519,
  0x9ad4719062d47190bc1e5190bc1c519,
  0xbb1471909b14719073147190bad4719,
  0x6b1671909c1471909b9471908394719,
  0xbb9871909b9871909b587190bbd6719,
  0x9c1e7190bc1c71909c1c71909bda719,
  0x729062105a906210b4dab190bc1e719,
  0x7ad062106ad0621062d062108290621,
  0x839062107b506210731062106b10621,
  0xbb1462107314621062d4621083d0621,
  0x6b166210b4146210b39462108394621,
  0xa3d662109bd6621093d662107b56621,
  0x9b986210bb5862109b586210bbd6621,
  0x62d48210bc1e6210a3da62109bda621,
  0xbc1482108394821073148210bad4821,
  0xbb5682107b568210bb1682106b16821,
  0xab5882109b588210bbd6821093d6821,
  0xabda8210bb9882109b988210bb58821,
  0xac1e8210bc1c8210ac1c8210a41c821,
  0x5a927290bd9cc210ac9ab210bc1e821,
  0x62d2729082927290729272906292729,
  0x731272906b1272907ad272906ad2729,
  0x62d4729083d27290839272907b52729,
  0xb3147290ab14729073147290a2d4729,
  0xac147290b3947290ab9472908394729,
  0x9b587290abd672907b5672906b16729,
  0xac1c7290abda7290ab987290ab58729,
  0xaad4929062d49290ac1e72909c1e729,
  0xb39492908394929073149290b2d4929,
  0x7b569290bb1692906b169290b414929,
  0xbb589290b35892909b589290b356929,
  0xb41c9290bbda9290b3da9290bb98929,
  0xbd5ab290bc1e9290ac1e9290bc1c929,
  0x6ad2831062d28310829283107292831,
  0x7b528310731283106b1283107ad2831,
  0xb2d48310aad4831083d283108392831,
  0xabd683106b168310ac1483107314831,
  0xac1e8310ac1c8310b3da83109b58831,
  0x8394931073149310a2d4931062d4931,
  0xb4149310b3949310a39493109b94931,
  0x7b569310a3169310931693106b16931,
  0xa3d693109bd6931093d693109b56931,
  0x9bda93109b989310a35893109b58931,
  0xac1c93109c1c93109c9a9310bbda931,
  0x72928390629283905a9283909c1e931,
  0x7ad283906ad2839062d283908292839,
  0x839283907b528390731283906b12839,
  0x62d48390a412839083d28390a392839,
  0x83948390ab148390731483909ad4839,
  0x6b168390ac148390a4148390ab94839,
  0x9b588390abd68390ab5683907b56839,
  0x9bda8390ab9883909b988390ab58839,
  0xa41e8390ac1c83909c1c8390abda839,
  0xb4149390b394939083949390ac1e839
]
private def tags0R_4 : List Nat := [
  0x9bda93909b5893909bd693907b56939,
  0x62d49410b41e93909c1e9390b41c939,
  0xa41494108394941073149410a2d4941,
  0x9b5694107b569410a31694106b16941,
  0xbb9894109b589410bbd69410a3d6941,
  0x390820bc1e9410bc1c9410b4da941,
  0x61082000590820005108200049082,
  0x5b882000538820004b88200069082,
  0x6d082000650820006488200063882,
  0x4a1020003a1020006e0820006d882,
  0x6a102000621020005a10200052102,
  0x639020005b902000539020004b902,
  0x6d9020006d1020006510200064902,
  0x532020004b2020003b2020006e102,
  0x4ba020006b202000632020005b202,
  0x64a0200063a020005ba0200053a02,
  0x4bb020006e2020006da020006d202,
  0x64b0200063b020005bb0200053b02,
  0x6e3020006db020006d30200065302,
  0x64b820005c382000543820004c382,
  0x4990a0004190a0006e50200065382,
  0x6990a0006190a0005990a0005190a,
  0x6c10a0005c10a0005410a0004c10a,
  0x6e10a0006d90a0006d10a0006490a,
  0x5298a0004a98a0004298a0003a98a,
  0x4b98a0006a98a0006298a0005a98a,
  0x4c18a0006398a0005b98a0005398a,
  0x6d18a0006498a0006c18a0005c18a,
  0x53a8a0004ba8a0006e18a0006d98a,
  0x5428a0004c28a00063a8a0005ba8a,
  0x6528a00064a8a0006c28a0005c28a,
  0x4c38a0006e28a0006da8a0006d28a,
  0x6538a00064b8a0005c38a0005438a,
  0x4b9920006e50a0006dc0a0006d40a,
  0x4c192000639920005b99200053992,
  0x649920006c1920005c19200054192,
  0x6e1920006d9920006d19200065192,
  0x5c212000542120004c2120004ba12,
  0x6d2120006521200064a120006c212,
  0x543920004c3920006e2120006da12,
  0x6d4120006539200064b920005c392,
  0x53a9a0004ba9a0006e5120006dc12,
  0x5429a0004c29a00063a9a0005ba9a,
  0x6529a00064a9a0006c29a0005c29a,
  0x4c39a0006e29a0006da9a0006d29a,
  0x6539a00064b9a0005c39a0005439a,
  0x4c3220006e51a0006dc1a0006d41a,
  0x64b220006c3220005c32200054322,
  0x6e3220006db220006d32200065322,
  0x64ba20005c3a2000543a20004c3a2,
  0x6e5220006dc220006d422000653a2,
  0x63b2a0005bb2a00053b2a0004bb2a,
  0x6c32a0005c32a0005432a0004c32a,
  0x6db2a0006d32a0006532a00064b2a,
  0x5c3aa000543aa0004c3aa0006e32a,
  0x6dc2a0006d42a000653aa00064baa,
  0x5c3b2000543b20004c3b20006e52a,
  0x6dc320006d432000653b200064bb2,
  0x330630004b0630001b0630006e532,
  0x4d0630001d0630006306300053063,
  0x780630006c0630006906300065063,
  0x766630007c5630006d56300036163,
  0x1003918b1002d18b1002718b0007c663,
  0xc01b28b0c02728b0c00f28b1c00f18b,
  0x1c00f28b1401728b1400f28b0c02d28b,
  0x1807238b1802738b1c03928b1c01b28b,
  0x240000000c000000041401b48b,
  0x54000000440000003c00000034,
  0x840000006c000000640000005c,
  0xb4000000a40000009c00000094,
  0xe4000000cc000000c4000000bc,
  0x56c0000056400000554000000f4,
  0x5a40000059c0000059400000574,
  0x5fc000005ec000005d4000005bc,
  0x7740000062c0000061c00000604,
  0x9a4000009940000089c00000894,
  0x9fc000009e4000009cc000009b4,
  0xa5c00000a4400000a2c00000a1c,
  0xab400000a8400000a7400000a6c,
  0xaec00000adc00000ac400000abc
]
private def tags0R_5 : List Nat := [
  0xbec00000bd400000bc400000bb4,
  0xcd400000c2c00000c1c00000c04,
  0xd0c00000cfc00000ce400000cdc,
  0xdf400000dec00000de400000dd4,
  0xe5c00000e3c00000e2400000e0c,
  0xefc00000ef400000e7c00000e6c,
  0xf3c00000f3400000f1c00000f04,
  0xf7c00000f6400000f4c00000f44,
  0xff400000fbc00000fac00000f9c,
  0x101c000010140000100400000ffc,
  0x1044000010340000102c00001024,
  0x10640000105c000010540000104c,
  0x10a40000108c0000107c00001074,
  0x10e4000010d4000010bc000010b4,
  0x11240000111c0000110c00001104,
  0x11540000114c0000113c00001134,
  0x15d00001164
]
private def chunks0R_0 : List Nat := [
  0xcfb67ed0000b3f682d0aafb3e001512aecfb68744000d0b47151683cfba1c0029a53f60b3de86000a2d48679a9fa14002a254f69742000544a9ed0e83000b0162dc7c1800305682c1783305800d0582b05e0b001a0b0560a,
  0x70aa0993b28cbad19a3971650000900ad080b301f800c1587b1603f0240ac761076420480068259ab684202b0000fc0902b6b604800682c159345611f07eb341f800562a129d68900159aabaa2cfa0015c2a953555ed0800,
  0x660741a800069ed41a89f669e000b60855eacc00012d26e501da32f000cc19732f370cb8000125ccb980062fc8204809000708e1420ae800004c1635a5ce001732e75d01b173000702e09c1a82702000e816c640d1800384,
  0x6da001b636d6dc8b1b6000b036095058100168ad19a0c5e00173056280315c562c0002c89284559787800682c142b08facd086e09ab82d05ee01c1800028059b9b8200182c092e6c1ab8da9353058c2476b316645b5a8800,
  0xaf75fd52e1a0002c98e311114ce98809c1363c5b136e2198500068212c2b19e61300185998618c3560400580b036000060b5cd82b41012c1adb31e630c718fb18e37c7f8cb20633c6d8d31ad82000c7d7a0b26dc00309e14,
  0x2d98d8002efc683b58e15d60c5bd8896c67cd50fb635000c698915dc6800305012c3f8819730120eb35782ef1da3c98d2fa2bac48179855b78cc0060a702e1c8fe316123b47931bc64000b61716938c40055dac186b18000,
  0x62c9dbab0123e2b5b5e370018280906cc6787f1032e6060bdab843084e1d9d0ad6d641d77e341dac70aeb063ecb84e7b116a85b319800c140497a2d05f4cb8c161fc40ba56d83130b8d4838f06e6c180b96f5b85b5ab354,
  0x70ee19416410000497360a60cbd8762e95b6b24b71b82ded559d2dc2d8d58433045e68b00bb5e6aeb8809a82c4647db5b8615b8e00060a024bd876300606b431bae9c6c0631b000024b9b052f61d80543635e6aeba821013,
  0x606608c3e5d5b78e0786380000498064d6079757506c596b50796415b2740b8b3ecba000092e6601935818136e7905162d46ae05c212dc5a6ce9ba9b82e25c0202f26962bb2e8006bcdc51664d000dcd80a2c6ae10db58ad,
  0x5a0cf8c3e36000049802f6c6e615bd1815b60bd6a0150d80b98eaf25d4b4c210181302b99d3736727531c0006f4ded2737a000df9bfa4ec6e0000930060660b1c2d0c6d8ddbfae90638d80060a024bd87661fc4188711300,
  0x5deceb198f22e3835889cfc66003050125ccde5bfafa5e86070fe2020eb371aadb02a1b1af6335d404f2e80030eb4018e3800004818ae95d41b0188005cc048c1300c719371b2efc683b58e10c6e604d74aea5b21b0e81d5,
  0x8ba2f1a800c1582c83e0dc1c73f083116db606c08005de3c98e15d60c3c71a96e5f2cf84316c697a2c0037f6f3a2b198166b2d5c2163300004b052d259a60483e1fc41a2800012c1582c362ea6fe0540c36f6ae41c212cd,
  0xc6a0017360a02597719ae9c6ba2f46107216db1830133a6dc1ab1d1c66001778f2638c44ae9d360da300016c2e2cfb458005cd8280965dc66ba5bcb036bcd5c09b6f20ebbf1a0f263857478b065936056de352dcbe59d0ae,
  0x24b9974aef1e4c718895d1e2b59649d3c6a73db636f0278d40060b025835a9adb10c6157ce35000049736335a0b2f458f25b38d74631c622d78ae81360cdbce7b535c47db19800c14b9883b6c026dbdb810b60c74ce8b56,
  0xc7360883aef1e43c58e636001a080964fb0593ac1000d058e0c137f6f78cc4b633000048c16386f6dff1b633d140bf2eafa3026156de3300004b052e6c66dfdbde8a05eba745e3520edb009b6f6e042d6b1d33a2d5b2e800,
  0xa9d53d48d4d000b985b04925ae29c5000c1441c762f6c6c003410125cd82f1c63365d83707610c6c0b174aea0d8b41658f2598b644b971606bc4423435c8d544b1d0c24dbdc1633001a0b0532e6fedecc08965ecbe999b03,
  0x5cd5345b04925ae272e8004ca8f5074dec700010c2709bf53c0054db4ca111bd4e51353d57e3856d4e55eaadbcd7a54cd4e00167acd296c700028dd2a56ca56cf5c852553c005bab6c86121a709bf53800679a9b5340054d,
  0x63a26b1bb25158cf04208869f835a932e2d8b799902c306e0192800c15a09ab89a6cc41d85084110d15928005cc04b05e82c14e05c20405d4ba724e4812cc7592814c1ad8c42186614c8876322000b98281371799772e800,
  0xc7b8f083b0a10874da2b45001a0973012c14c944b09a6f8de59c02c110ba5750160d80516d2e45ca41cfb36c6e0d50e82e5001a0b058125cccf0421d369f835a933865d8dcb62de664cc416183700d9800682c1604973357,
  0x25a0b0560b12c26b17658c90df316e57c679299964bc1d933086125f0000092e65ca2c0578dd70eb3d798145d2101a2b4d69c5c4452f859e0034101210874d70345000bd18f8af64a00192ae568ab9400682c14049b30ac,
  0xc8e0b321e46c89915972de304be0006825cc049728b059e6e17c33c12c269be379058ba5750160d81057234c2e0b3c00682c16210e9b4fc1ad49973312d8be000682c16b94582cf5f0cf0421d369f835a932e6645b167800,
  0x59eb970696b39ecd57db2d6d8dbcdc01363aba57504170cde056986606d6457af8000cc9989b85ca0034160b5ca2c192acf5f0cf04208869f835a932e2d8cc9989b859e00173682c140484b09ac5d9632135c6f8de716e57,
  0x6dad49a990710cc0b0ab511dadfd8c9875f0001736820258297c1cf6d988327e3c6df87f270132d78f974aeac7f901a2b5763b8dc169b8700ccf03b450001b020b886f0cac169866b22bf19acb2444958ab4500182d73012,
  0x5f000057acb2444958ab660018ccc38af6b2d700060b025a0b0534fc1b83f16b2ec3f8471716cc40db5a935310cc0b0ab511db85984e1830f86dafe1cc3ad140060b025a0b052cf5f0d15a7e0dc1f8b59761fc238b8b6620,
  0x5f000305ae6024b97069cf2d6db1b7ad25f604c56ae970c10f0c000024d98228425d2d98003036043770b000c14b98092f859ed14e7b6cc40dbf0f8132d6ba5752d205e1b1ab841710cadae3666b26199c9705b03c479316,
  0xc17835a2b3268a003052e60258dce7b6cc40dbdaee1f0265ad753356660b703b80c3000305ae6024b3f0b2f85cb834b59cf5a4db1b78135d2ba82184165b8617c000c14b98092cf68abe0e7b6cc40dbf0f8132d6ba569043,
  0xb980960b59f858c22f464a375abb04132db9b42f8026ba57506c05ab770696b5a40bf1bb8012e6100036c6be73c4bb4f6762157c0005cc04967af86aec74dc18468a73db636f6ba04d7498400073daee18d140bdae800,
  0x24614c0adb6ba001852da05f8597cb351bb8d4429716aab3c002e66d8dbc09984000b98c22cfc2cbd1928dd6aec104cb6e6d0d1409b5f12ecec4288a6aa264000125d2ba816af812edf5c068a05ed14006376f5a2817af8,
  0x3e0017301b0360017354d032064002e602604c002e6020040002e601602c002e6010020002e600a014002e6004008002e6a9a00400800a9b07dfc0df83e00129a2f3f73731a800cc94628c000c15a088809f4bb0070c000,
  0xa0140002e609c138002e6a9a12424800a9ab9823046000b9820040000b981e83d000b981d83b000b981c839000b981b837000b981a034000b9aa68320640017302c058001730280500017302604c001730230460017301f,
  0x11622c0068210821000682100200006820f81f0006820f41e8006820f01e0006820e61cc006820e21c40054d0da1b4002e60d01a0002e60ca194002e60c4188002e60be17c002e60b8170002e60b2164002e60ac158002e6,
  0x1582b0006821502a00068214c298006821482900068214628c006821402800068213e27c0054d13c2780068212c2580068212624c0068212424800682122244006821202400068211e23c0068211a2340054d11823000682,
  0x1d03a00060a1cc3980060a1ca3940060a1c43880060a1c23840054d1be37c0060a1bc378006821a43480068219432800682190320006821823040068217e2fc006821742e8006821722e40054d16c2d80054d1662cc00682,
  0x2324640060a22c4580060a2284500060a2244480060a2204400054d21c4380060a20e41c0060a2084100060a2044080060a1fe3fc0060a1fa3f40060a1f23e40060a1ec3d80054d1e63cc0060a1d83b00060a1d23a40060a,
  0x2985300060a2925240060a28e51c0060a28a5140060a27e4fc0060a27a4f40060a2764ec0060a26c4d80060a2684d00060a2624c40054d25a4b40060a2584b00054d2524a40054d24c4980060a23e47c0060a23646c0060a,
  0x4a89500054d4a09400054d49e93c0054d4608c00054d45a8b40054d3f87f00054d3f27e40054d3726e40054d31a6340054d31662c0054d3126240054d2e65cc0054d2bc5780060a2b25640060a2aa5540060a2a05400060a,
  0x7a8f50000127a2f440001279af3400012792f24000125d4ba8000125d2ba4000125c6b8c000125c4b88000125c2b84000125c0b80000125bcb78000125bab74000125b8b70000125b6b6c0054d516a2c0054d508a100054d,
  0xc0b8140060ac098100060ac0780c0060ac058080060ac038040060ac018000060abff7fc0060abfd7f800682bfb7f400682bf97f000682bf77ec00682bf57e8000127dcfb8000127c4f88000127baf74000127b4f6800012,
  0xc7d8f400682c7b8f000012c798b800682c5d8b400012c5b8a8002e6c5589c002e6c4f8940060ac4b88800012c458840060ac438800060ac4187c00012c3f83c0060bc1f82c0060bc1d8380060bc1b8340060ac0d8180060a,
  0xcbf8280060acb593c00682cb393800682cb193000012caf92c002e6cab92800012ca99240060aca792000682ca591c0060aca391800682ca191400682c9f91000012c9d90c00682c9390800012c918fc0060ac7f8f800682,
  0x60d960002ce5e405b2b8001e25c18854d00099450112c30e280054d714cbc0054d65eb9c002e65ceb98002e607e0fc0054dd139540054dcf59500054dce994c0054dce7948002e6cc594400012cc204800682cc19400060a,
  0x68e0019617169c73da93533ed9cc002754fd39272000a5768ad1a9855f4ab3100046e97684661000271822fe1bb98000550aa2a472f8005f4bbc78b1c1e4cb42012570f968002ee609535a72fa6582cb2c8001dc5b56b02f,
  0x12cc0b0b2c95f84848530f62022593800702101c2b84c858ff25e4ec9e41d9035a058d1d9a327c1b96c159cfcbc10d8560a12d94009651cc7859762ce5937fc90b1cce800319e42c7e61d9d37f2e2259a39cf6ac5c044af9,
  0x80e11c2a8264e04d733206b4d1da3800658c9d93800c1b97194328000bc5852da12d859766575f86e00b3355923b490b1c5e2001c0e42c7f90f22e46c8f92324e4ace804f2b04070ae1083b1f64e06306adf5a073c21b0a,
  0x2e15358834d63849593800c1ec996ee202e18857162364c0032163fc9793b27b8120e101941cfc46c2978981c1f887102f100190b1fe4bc9d93dc084065073dc238550590f22e46c8f92324e4a20ec9da3e565e2bc400381,
  0x636c2076987612c9c0038671010193000c1acb9a7ae35bc5b1718005e2c98e7b4fc1ab8d972de2d8bc4002f15d2ba8362e8c858fdc0907614b684b02f02cd5c20843698c98c0b2b64ecb17d0af16595d66658240c6993000,
  0x110001a93532dae14002e3c558b706b2e69e5b1a93533a67d9713851dac25a38312dece96db1d084d1c0031a637854aeaec5d6221c2800638c2416633062ce98437f2ba25966b47084be1abb47000b6d64e581babe5a3800,
  0x660101c38ac59ac0c2188a670ce81708800183598b3270ab956eae365cd3ce996d2deb84360885923b983830306d5f2e6746582b17d2fb1140c000045088e21a30ac5f8bec42e74000ce984122cb8000e98991100630b330,
  0x63e061903240805bdc3ae023e2201700020e73da7e0dc5582d9762dc22db571b475cacc5992dd70a0c17002e63e06190330080e1c56015c2c2200a80008a10990346670060c182e6be0b1c009605eb341700063e061902fe,
  0x110000b663166ec7c160186cad84c2830000bc80a82e108bd8b796b65d83d72ade6658818fe2103189190373c441000be2670f8948f82b060d21a48433a8b596b8ee05c0019862b5f8bb313e290600017934fc1ab8d972e5,
  0x39e0b319831114cf84400002a0c0e7b4665c0b822b201105b017000c1a5ac422f668c000e7813030dc81800039e0541716c060d3d7b08405c00174aea0d873c0016c5e40c020088026061b9030000d697f02cc660c44533e,
  0xc817aae56dc0b800015060dcce7b4665c0b815b31640c9172b322de10022b1f70e05c8f8ac59b8599834869210cea2d65ae3b81580006073da332e2d8d3c422f6602221ad3656c21002298570eb6d8e91f0860ac15800,
  0x1108b08631c23ed6d6b8b26078cd6a3476c2b6cc288800190417b47000d259d0ad30ec0d81316136b5c003016002c9acb6a69261c202e95d4e0c4400002ad19971cf060dcc15a2c05c5b1a7884602221ad04008adbb1882b,
  0x214b5d8e9225ae001a32dd5b0b88422f6706b94796335a8e173a02f62a574852f25aec75b3349000d256b840598b5c0035b63247f3a0007065bcdc0ef5b8c18c282d700e14002db2de3bd6b383000bd96eae55b03c9b9b01,
  0x5a405b4700018cabe0540a000da458b6a6d20004435ad1a002cfd99551a300052ca86aa28c299a4ca4f3dd86ca8a632fd42d12002e5153b97a080067bb0d9514c65fa739e8001503df1333c800608bb46eaed0003c87795d,
  0xb04e37f6500008391f6b66040060fc3f88310e4b70388f272e3c9e1019416b0018370916b1d8605850ec00183707610c999030964bc7d8bb1ee12000228b6355d20000b608a3042719f33e000920f7c4ad1e000b5b46,
  0x5a05c7088003058cdbf89cc1600172ade5ba0c1b282c062dfda88002d783f0f981614055ad8acc16b8f08b6d6a2c05b282c650dff198315cab75940005c783f0f981614055ad8ac65c0c009add5c4bf5b02e52e3855a8b51,
  0xc5cbc4006121225ec11b9e0460012a1fc31a6d11427f8f79000002f05ade31f000c24d5d8e82fc6e0b703b80c0e0019e30a20e47f22643c7a001c00ec68cd131e96c6aa5c4eab2368800199b3430c5c5a1e3d0005b348355,
  0x86d9820b87656e20dc657c2c2b568acc6083c86eacb6cc001692e9086ba94132b7118f8dc657c2c2bdb36335a2e1856b66000d5d8e82fc6e0b4dc38066acccc1691000db1160166e0ba409e4c0003c89231cc880031e2f1,
  0x6b8001b62e9026dc30fe0f1d8b48c264cb04bc70b639c74c95410af64c47d779225ac74ce8b566a8d419280064ad719ab200818ef1938723ec940031b6343c71900064ad71ad632080d700061fc1e3b1691845d2ba8e7e91,
  0x187f07e0d087a3b039845d5a50002f123e2b1856921dac6d8d15d59210c0b02f6afa4c002f0623a4349000bfe6e077b35636c40769716223bc003336686e2ff8006d987cc2013c1edc2c1109638c6b1d8406417fd7be39,
  0x2a41d96b3c69cb68b635461996076b1c6b800178b5c658caf49e135b8b74220440018370961310984c002fa5f22c74980066b7fd788ac23eb497d2f91bba4c0ab6cc3f83ec16945d2b24c20136b8dc31d1095d8c7076b5c,
  0xc1eb770f9cf08a05483e955f6c80098186becec4535510ac0b0b0b15f8ddc0b183136b25bb65cd2c0001609c6bed7c0030ad243b58d30ccb05b1ab695000c9996b4e163a4182693000112ffaf115984d9660f5bb87ce7845,
  0xca99ef3e67c000030e3bb2d30000456975b02c9788136d8055aa88560585858afc02cb249110a6bedddbb183d2e000450b25e273c0c0136bedb00ab5510ac0b0b0b15f8ddc0b183136b25bb65cd2e001ae2fa5a4112ffaf1,
  0x68d7ff48b42c0eb4191ad1138751a1e9f000e008f8ac5d8c5d8d8972ba570a9ad16098cc6e8d5d35a78005e7bc6a674e800534a4ee55cbb7eb194cdbcbc6b234e000cc997e9069b00036d6440ed34002f4de749ba6400664,
  0x674420452d960e0015751c53ea6b4dd86525a8c005cab96357510004c767ed2a654c6001752e909463a0a47a0dc439d66a100073d7631b12eb45660f2304b759a0ecd4000174b5705eba816b8063a73f212f1c7ed8cb58ec,
  0x1daddce7ae35d2270c160b674d65bdb131124344b0f26acb77473466debc40aea5000ba9748b1164ba1c411f158b3421b7730582d9f02f5b23b58de346ee001752e96eedd816b77000b45660edd480006eb076723b858aeb,
  0x556a728cdb50016dada5b557d6d0005c7a7ca4f2a67bd4a002fa66ebe8001bb8dd39eba974ad9d4ba996c0896acd044d82d6b2d00e92f26ae5bcb72df65810da080039eba9748f25bac7c7610d5becb021b82c0fa98002d9,
  0xc245d51a2328f142d2c50b0002584230ad5a0030960dd55088bd967895ab0001a8089aac00612c1a1e848c4ad540030960d2ea384b1446d52000e78180300017d2fb658cb4596a800172ee3a92d4e002dbdb850b6d800548,
  0xb6eac5562a5a9169d48d2553172ee3abf49c000b5e0fc3eb95973366f4609bea4ed5c61711adb5e40b44c2d3130000c0b196303cb570004ea94e8550a0000bcc2adbc46001bcb7c304cd80060fc3f88310e232d6cd8b5800,
  0x5ec3b0182dd5cacb84c336458de8c2b71304b6c09b7d5d40b759800636c68866b200169ad1aa8d62001b8e28636c68866ad001ab44b60d650ca0002f12d6bd8766b00014969ca98d5e0015629caa9ab80051da9954a9d5b4,
  0x4fd2ba5700015024c404aec08001241ef4eb2b5bd8006f6ca166b3a6eac7c2022cd64751b434bc0810d64ad610eda00003039edac2284070fadc003526a67d8b79d1674bc98e8afd6c000ed1ef889ad4000f21dac6f5a000,
  0xc518a713e2b6aacdc4482c5ded8701b37001808772f2c040032c2db5e410ce8b38cda001971cf5bcb775a31c5b25c745ad830e5758ae6b000c017790cbe80018de34bc800334e6bbe99b6f1800bc578ef22c8bc4001261f4,
  0xc44c8313040c4b8af14629c4ecdc0031a65cc7076b3261ecc4b6ae55babb98333866e0617a31f11248988122000c699731c1dacc987b312dace1832e55bab797760fc3f88310acdd60c8017045080e1c21ae0c4988b13625,
  0x2ac29972cdc460bd6dacf371960772fa6acd5164e95c2cbec42acf000b358502f088cd75a0ef5e0b2567acf00183f0feb002ac2b1062165cb358e31a5dcc3c76ade5cacc998add2da48b1182f5f5a597008963f891aa818,
  0x5e605ce8899132000e78166ae10c2132669a484fb30608400199331cb0cc00060fc3fac00ab2e6acd50b62de5cacc998add1dcbd1648166ae10c2134d70ec7cea840640bd00061610acc1820181babd17a00066f83f0feb0,
  0x244000212f665cb3585623244cc17995d60c7d9aa96c6223b75a6345ba608183616e67444c800c1f87d972cdd600558533759ebd1982f32bac18fb3552d8c475a2dd084b6f2c2dc1321080031b5de3b7492f3000c1964886,
  0x109973515e83b75a3145ba608183655e80002135165dac178674c16bd000099084bd9972cdc46cc18316f3ecb6c912f062a60b19e6b138ce98412464c10dab9d16e2dcc09acf000cb876eb46378d16e982060d85b99d1,
  0x4a749c9ec4f3cd6763baae7740027f25613d0dddd00096b1308db51000400a95c89f42459b8001be43879c1516c1b663b32000b64b00010931483696182a580003ba756580379b982a580000d41ad72d8a0000562296c02b,
  0x9bacc80053b2bac6c76b09138c20fb3383a8d64578b25b24859302c212d799eb5266cc52e65c40d00a6f15e7bd16fc08ac81b87d4db8a50f6cc99bb511237223bac68a2581dd00c2c0000369613730563b800236ee8dccc4
]
private def chunks0R_1 : List Nat := [
  0x4ad400009b9756eac000b6092e2da8800b8804c6f90e1e74023d8b60923aadf86235ae599b800a76cb876af05e81097b2cdd601a014de2bcf7a2df8111b86de1fc770167188040f236cc9d58df21c3ce3d8290000041981a,
  0x22ccc8005e5b894ed7b1ad2010fc400936653faa418d16ce599900031e959cb0b60db3227f000b9572cf84fa0017969d8136a2eaea4256a006e66408087e718e3dca75600031025b9572c062c687f3e849bba00004da8d48,
  0x8403084759f0e62825988e001541299da990fb0004fe756eac0001300212419d00774001f63a40daeac0043f81e4059b800b897a476ad9242c998482c212d799b6b02b77948db37774ead995cab976fc8095235e3aae2c82,
  0x5b988310e24c4589b12e29c4f8ac90b260537a408b32b894ec21813b9572edfcfa35eb181edc566e205dd3ab04a0304718f4ac30a8041416ceac000f33731466211618400040d37a50fb0c68b68283ccdcc5122d20a5a99d,
  0x52001dd6039fcee8001f51037a0408009fcfb27f00031a2d9cb6030010fe079008a200166b2e084bd17b623660b3caeb1b1dabc35860fc3e2657782b61227184089604bfcfb3386a4b641633d3a8d645910915ebc9af602,
  0x5e8cc1972cf2bac6c76eb0c1f87c4caef5e00ad84ad90581097b623138c20fb33d112bfc84b5e6a588310e24c4589b12e29c4f8ad9c1d46b22bf012dc5e42c890b2660458014de9b88045993ab0c46b6288817742a054de2,
  0xc04b71790b202648593302664582e55cbb7f3e99bac635e2a6e2bba04a0304718f4ac30a8041416c238005c4a76cbb5860fc3f88310e24c4589b12e29c4f8ac76ad95e01097b2cd0c46b628bba1502a6f11600014ed6eacd,
  0x2c0fb0c7a561853220a06d184000c68b6093050799b9758580005c4a76b357a33065cb3caeb1b1dbac307e1f132bbd7802b612b64160425ed88c4e3083eccf444aff212d79a9620c4389311626c4b8a713e2b670751ac8af,
  0x67a425af352c4188712622c4d89714e27c56ce0ea35915f8096e2f216448593302b9572edfcfa58c6bee2bab2c030854c0f22cee9f60f337314c610005e50521b18f7d80004f06d8a637c79c7a77400080e9875600076ad9,
  0x35b4ec76ad95e01097b6b02c0fb229c1413c1b5dd4c822f03c548a8bc4580001611bf14e298001e66e629bec0017a4212f459e57577acd660cb98d8ed5e1ac307e1f1320ad8489c6102257f88e20d7129dad9058bdb119f6,
  0x81ecde288ffb8c204005c4bd2b357a33065cb3caeb1b1dbac307e1f132bbd7802b612b64160425ed88c4e3083eccf444aff212d79a9620c4389311626c4b8a713e2b3a8d645930211c418610622c0718803b211c001975c4,
  0x8583f0fc0f66f1447fdc611c00166af4660cb96795d6363b75860fc3e26577af0056c256c82c084bdb1189c6107d99e8895fe425af352c4188712622c4d89714e27c56ce0ea35915f8096e2f2164c0af488e39a2059943f,
  0x5b8c08611c687e238b01f51d44723b80c73ccc99bbbab99148e388e00037c870f38f6ee8001af35b72d9b80031a2d824b976640000580cb94030005e7bd07d4fa800396732f11c60004047f900b8c580000da10178861000,
  0x58271840895fe425af1f038f70c6e40f87e41082de218400040d3b59abd19832e59e5758d8edd6183f0f8995debc015b095b20b0212f6c46271841f667a2257f9096bcd4b10621c4988b13625c5389f15b383a8d6457e02,
  0xc4389311626c4b8a713e2b605730611c61b4cca0791c20aeea3bc521840029db2e1dab65780425ed83f0feb0bc57a06e33281e4108dc77775148e300059a1097b2f4c46cc1972cf2bac6c76eb0c1f87c4caef5e00ad84ad9,
  0x5ed88d6c82c212d78fb3383a8d6457e025b8c086133738d7a2df8dc0c4e78610001b503dcf1050190fce3000a76b357a33065cb3caeb1b1dbac307e1f132bbd7802b612b64160425ed88c4e3083eccf444aff212d79a9620,
  0x66e7186d33273d0fc3102520b72a7d152b8a458f806d95a5d00d47a7583cc128000da584dcc140da00129a56aa07c0005e8b7e3703139e38c000408425e8b3caeaef59acc19731b1dabc35860fc3e26415b09138c2044aff,
  0x112c08409c611d4ec212ff3a8d64592d95ed88c161096bc04cfb338242c999e8c22c0096e6152b904599943f3e13fc79801372eb082904bc4004000da1b97a0e30003e131e7f9b90da0029d92164c5744e308112c097b6b0,
  0xf6aa6d067ca7e2903d06d98f1dce61057560040053b3e1732f15bf3ea2943d86d98eeae3b9040f6000db9b4bd0094002cd5e8cc1970810026dcda5e80020017a2cf2babbd66b3065cc6c76af0d6183f0f899056c244e308,
  0x520016eacd5e8cc1972cf2bac6c76eb0c1f87c4caef5e00ad84ad90581097b623138c20fb33d112bfc84b5e6a588310e24c4589b12e29c4f8ad9c1d46b22bf012dc16404c90b266054ec14801629732e21c604acca959f0,
  0x16dedc2b918400142289b696e9580a500155f18284512a2d485ad11c0029da9ab42aa6da5575616e944abda9620400536bc79973387b0014eef154c0534db2fd46d4746d4fd21a4ca4836800cc99533e67bb40a6954d1c,
  0xd68c6d8d2d02ba4e4ac0bd1ba362031cc000b35970ec5eccd2ff8f2caebbc6e9b9000bb076b2e5ee3b0db80014b78ab3d7257ea6ac329fb9ea42eedde58e5800053b0f6a4836de9bcab22a58a5184ac2b3abfba173d48152,
  0xba974af602cca981b02c2d95d980b1082cb348b2a000e21958b2370cb1980005d4ba5a2b57082e21c303f654001752e965c3b17b5ff5eeca80b0ad63ae2020b14000b78766a866b8c8fa80058ea80e7b045e0b44dcea4,
  0x5bcb74178edcd6c716c9822e2c556c15d3ea00166bec628ba58db1a3ea57628ad92d8c14c131962a0bcfa80039fad3532d0164491c445100199333668bdb7baf5e6acdd9b21f800608bc1689b91dac6d8d6a624a491c43ec,
  0x3f8a62b32845136e8f5a706555f14da97af7729472c243f0d995000530b1d6257b9a97294aa8743f0d9950003ea73d74acdd603b58e2d9c23a500ab465e8b7417971cd6b60c115d62ac50001cf5d2b35f63143eaca8762f4,
  0x3e5712e18d665514963a8f58972a94a1f54d55944daf50cace1b32a000a40fe3ec8a2a1144dbaada7ad384d4572a1eb229baf68161809f0e333e29000b616bd5cc51000a41472c2a50aa952aa4b3955944ab5b60fb000290,
  0x1beeb0afc7750d6ad0b43da0828e6380086cb1a94aaa41a30e19c7700087dd5dca8a6000d88677cf14800566b5eaf9432b386d4a10fa0055572aaaa1c53740a1809f400002a39fcbd3795645461710fca907b5217655fa79,
  0x2adbcfe31d36abe309069bc51490028baf331cd517d85a209facc001e8d679cbc40a6f4efd87400002bcd65bd37956443f0f77615fdc3b88c74da8ec5ed84b58152bc4f9c2400f92c73482a0291e5d4c8cf385a24a29c14,
  0xacaa24762f602cd5c17e3dbb07cb48ad0113ac00ab6f3f8be30906987f789fa80f0cf14545d7998e5f6602359e72f1029bd3bf61d00000a8f7a6f2ac8a8d59544c3f0f77615fdc3b883b17b0166ae0bf1e9f2d22b4044eb0,
  0x406182e505f0773710ba1649f2041d800b576b5432b386c85c002035175f2bda9b40600101c8e42c85ed620300080901d784060007642d81e399d1800bb0afc7608239b0b61a9aa018f9dd184810400100547bd379564546,
  0xa8c1eef149620b14dd183b82837dd615f8ee17d0ba8bacd5ed449d85376eac3a704ba77e6603b0010fc3dde2508858c4c93902a1927a6b4e158e6e5725368c92ed090be003092ea5d21a571c3f0f7788c897b2ce398d1bb2,
  0x46a8dabb95f00087c06682716180003968280302f80059b7a6f2ac8bb0ba4e7aea3ea10c762f602da45680890d2fd43380f87e548245c3b88d5c16b58d600bf1e8156de4216c9d063a5b5a45473f8be1c023062e6d7092e3,
  0x63ab4017af805ad14da8b8c7ae018bb02c2cbf00a89c6dec60fe3071125b59d1246b0431955d857e9e4f95c4b86358413f540012033a980766a8becc00be37cc586042ea112115f2cf5c92e9df9620ec001eb4e12d0b3800,
  0x5d47d42188239e0ed7631b634574afaf61d8bd16f2dd05fad335b153040ec002e902cd15ab95f000cb8762f666805b48882000ba5669f50877a5755e50d273d71eb059151aa3c3f2a41eef13145bd848762f666a05b48b57,
  0x554ca80024346c8d800290516a1144dad4d6001382189c68d8005bbae4ad54c56542e0012ea37409381018005d98550000002c611ab81505ec28ec00059aba5751cf3ea10c4103b5e0b475a2dd1d981d7b01607600166ae9,
  0xe1da6840ce7300002fb66acb72d040164e1e5e0004948893ca03406002b929852761a4b00086d14d0bc77000a41625668a2a61f6453000a1144dba86c002ecdd8520fd40027949488950a0346d561d9000b3f8b2d1da2,
  0x9fc0025e3269f46dd8834dc886dc004bc64dac19a32c98ebcd8d2fad25a4f034fa0005c5889b7d698e4db800085837076101d984b580156dac290020364d2f2604c7c88bbd882f31625c599b56cb3320003345f43b7494c7,
  0xb951dc006b059a760210ec6d960b260136e0c697db35640101b71b8c6595d94e3bc2d8e99480037242564ad6c2c74ce8e396acd50b631a000c718d2ee1da6e4dc8006d804db8042b043b25e1b73a6b5884b1c634bb8769b9,
  0x6c20b018b7505c001668421d9401b658230804c0b329c98dc192b1acaebed9ab20370dba800000843b3096b002b3218547746cc9a5e4c09f591177b105e62c4b8b339ff400006596ad3fc0024a4449e51b2360010da3bc96,
  0x5e988c171b9c1f87d976b06aeda0dc6b41e2b6d792f05debcc2182b64cc9c9088761ac34002f61d8b357a6236ae0b8dcb2ed60b74186b7602dcdb0843be86099f0315b6da0770af592da0002e55ba0c0173736408b020045,
  0x8ee9751b9df962b980050061abd8762f465cb371182e66c928dce0fc3f88310eb0c65ad078af05debcc15b0964e61cb8353c487cb11626c4b8a009b73458d645936b4f2da23ba5d46e77e58b2700090cb3b68000bd8762cd,
  0x132d58360001d8bd3582c8b86c9da93532de0056d86c0d80013ca4a3e4da23ba5d46e77e58b270014017b0ec5e8cb966e2305ccd9251b9d60c3593add061add80b734f28b084df46e4db967ae66b57919f0ed622d4cf9368,
  0xc1ebd30fe23c41884171b95ccb7036326d6eb7400eb45e0c9cb8b53613890c1633c4579313625c5004db5840164e1c008005b1910aeb3a62a61d938001d8cb966af4c46cd8dceb059170c3616c69ec9c4cb540d80007606c,
  0x76a0858b576e8bfc2022c6d6dc80983b001add74aea5b23b4792cb5b01b1a018230ec4c360002dc21d791d2028da57f86c000da9c3e4d08004db583b001ac2f4de55910fc3dd47a8cfd55fdc3b885496683ba00bd87632e,
  0x7788cc2ad45b65b96ab4160421dc438615a21c006b75a8c98438dd162bc9b522c6e2dcc0996e000bfd69814082c744380064cc259d84070e2c70f3040d80035b86c64c0ed84b3b1e410165b871638798203b000c98c1633,
  0x80a8d68b47423ab98005bb5d287d10a1db94ad6dd5659f2a600456f7e2149a08008f5370d508c03309dcb8cc5cc003069f2c24555252d38ee8dcef936890b4c00612c1a7ad21949896b4c006b023f83f0f907302bdb5badd,
  0xd600048fe365ecb49748166cccb17d2ea082e205930439eb6492ad8112d58f915257f712e1c773be5549b448464234bac36b76ae569b39136c4d958afcae6d52ba786d8dbcfe069bc52fa25a8b52045072cb414cd05732eb,
  0x1d8be84dad81126d4fe0ed5a4bd8c6eb0590afee1e0161670e4dc7a23a87ee56a28a70b63a095386003069660f10daddabf5906b4d55ca84f14d5a8a67cf6ea3800f386452409c30010fc3de12bd379564547a8cfd7068ec,
  0x3e45495fdc4b871dcef95526d1211908d2ea3b59c89b62660857e574ae9e195b6c6de7f03498d5cc1e0b31c35d68766e08c033049ca0043860021b5bb5731dd0fa21b9514d5adbaacaa62b7d660a4875cccf901087400436,
  0x6ad834ef9f2672db1b79fcc24634aac482ea234e18902f4089cc8040a40760955416eaaa8d01d0010fc3d80110f84af4de559151ea33f5c1a3b35811fc6cbd9692e902cd99962fa5d581c20b88164c10e7ad924ab6044b56,
  0x43a000680ccb74e7c2400f04ce5e0cc1d16680a02a1d0018484817a84e70c005e9bcb51d6454686d6ed5c80187e549fa87b57f712e1c7726c21c766b023f8d97b2d25d2059b332c5f4bab038417102c9821cf5b24956c089,
  0x2aa54af14368ef6ecef9365720744917d5cc874c8c9b8f487ee56a28a6ad616be7aca2a413a975d71630081d0010fef121d8f027d0e800cae6d4023af01e19c13826ac6a6e2c5781dc80975c7b83a2a57300043b00a138e5,
  0x80ab980060d1c258a2aa1d000b647680110e3b35811fc6cbd9692e902cd99962eac0e105c41255f42c9821cf5b02259c89b6277a6f2ac8a8f519fae0d6ac7c9958afcae6d52bc3f0f6afee1dc44f0e19b636f3f81a70918d,
  0x2fa916012e6166bada0e018250662f0b70de03e633e75882cc0036973e1201382672e2ced60b30002a44a5166d20022aaebc02c2e2f1bc04f61a02be753078145ac7af6d04002b9198e7c2400f0ce099cbc1983b6ac59a02,
  0x22585c5e37836229586530782bdd775168b4004788250603780a95ae644622d06900c5b80087e1ef06c553ba1c50e8ec658e2092ad8112ce44db13bcacaef4e5736ab22a35474aefd55fdc3b889e1c3069c2454af1092,
  0x164c116c08967226d89b2b15f95cdaa574f0e19b636f3f81a70918dbc5154389df3ba2ce25a3f1205ea010d216ed0575e016168b4de2b9b0d00d4c1e0509108598006d30b4d6dca5cc80a0a86f1192b5a0800b0d6154bae6,
  0x3c0002f12028f63b17b2d2caf84b06c3f0f6774de30b1dcbada08a92f70b4de00035a87e3d0b70010fc00de9bcab22a3d467ea557069f23d65250e9520f6afee25c35a63b4766b023f8d97b2d202cd9996607082e2092afa,
  0x5d473d6c816c0e3b5b7b660827f17d32c710cadc363e15e9e12b92516595d6c30436a225ab3393e426d89982680b4c0e9eb292874599362211e07c5875362dee56a25cca5c011bc3c159544d6f7e217801000520b12bdbec,
  0x1f0001b7b7002c42d6b1d33a2d505980065c3b31b2f7b058e40e80000221c766365ecb49b600230804c0b10b6e0b58e89d36ac0080000110f8d9b60ec5a4bdb06d4731bac08fde9bcab22a33f52ab0fc3dabfb87710a92e9,
  0x16604cfe2e95d473c0b6070d2d9820afa658e2195b8615e9e12b8b2cae2dd822cc36ba8892ad83b87c444b4c5a60fc9030b5d63b81f8001d984a1f87bbc40fd829bc2f6da65688c032e5c1f8009370b4549bc00038488478,
  0x170c11768dd214bc8f8800d6eb756c0f235fac0441dc378da910ad73fabb46b0b882878000355d60c01a49dc0002c9822cc162c98de0000020740116ca8e6375811fbd37956443f0f7519faabfb87710a90ecc6cbd96936c,
  0x5da374852f25da0017b16c5ba5c5aaad8706a08922d3162c117faca67c051c2b1d6820016a633c46dd969800710daf5badd5b03c8d7af6d60da9c3b3a4427f4c3c7a70a2920a1f15a8c0f118b662add98210abfabc916800,
  0xbed968ad07e0000081dd6047ef4de55910fc3dd47a8cfd55fdc3b886340116c07f83f0f907302bdb5badd35e5c5aaad87063c8f036b710d05b533a4427f4c3b855dab5169e23082c556e15d30cc58010003e30506b304,
  0x5ba41f5b801001ac08f83f70f834766365ecb4b542fb66acb5b63661646e00b10b60795d74ad6c3c11409acb6e02cc789d1bf4c3965800d6047db48ec5ecb4b5433507e6e30b65707e00307ade5cb87c202dd20ec8018369,
  0x856381c858ff1e62ec8791723647c91927252f12d63b192040026e11b8e561608b17e30e00000876613642bc401000c1e5ad6f2e566387d6eeb720e055ae328614b6b11b7c6f20b001000d600048f80259783d72e1f,
  0x68c3b19409666ac90181d2370b7d911862462c1a12c92e010d72002000d91a19703aad596f8000042b17896b1d8c9018642c7e259a32d05bec8d872e95d4b4421ae8165a7d163716c60b59c1d2674d556c09c3a0435849d2,
  0x68860b05b6067f98f0e813c39a930de19c2e0480016b1d800b2163f12c48d91b34642dcdb2a2c30582f1bafe6ae2c05800068c48db9b6530ed91a19713a8d589180068c3b1a21876feb7cc1333246000010acc84bc4b5e3f,
  0x13588c17e575923bdae00200000809613158cb990eb76b6b744b62d66d8a84d62330ade8422ce5c8608b8b7d6ac0b4b82dc0240000163cc8592dc096bc5d8ff2760d1d9839a3096c9f8432db6dcbd82b28012ca248d9a0b0,
  0x6d83b17d2f398fa497630c6a0cec92b1fd4d930c209a00000b06e0ec203b3096366db31d0009600000b07842c3e41c420000050fc3de6ecd99a800e65cce00400002d6004800002024bc709b2ec1f87c83815650c296d336,
  0xca6a8b43a93ceb9ff3f5a3b44aa891800bb576d638b0001712e1ac51580009661245f83524150d6a26800012004210762fa13447d9606c2d9a41aab5460822436000004ced84b560d8494591cf5b0c104486c00000842096,
  0x3de79929a754cb30d6700065d6d0170650b86c0d3be23a8000ed1ef3cd2e4e9000c1b848ed1ef3cc8bd2423d9725ac005e9bcab2000dd0b9e2c145d3a24751c0080059173c5843f0f79533e665cf768333e6acd99c339652,
  0x3f6879074ea4ac00009265a14bc40000265c2656d3566a8b78b62e800183571ada5be0000101259ab396d34602a6100b3299fc9593aa655bf8352b0003b47bcf34c35be000012cd084bd17b1d4c46b6800002024b8cfa9da,
  0x66c21f11e115aa958001da3de79a27b0c0000480113f2a047c961d46b78f4c088430983485e8e3a6b58ea000004bfb090845ec753119852dcb6cea00045e9211ec625fc00001256614ba3090ec45e9211eaf65e27d4dbd82,
  0x45e9211eaf65e27d4dbd823f6879074ea5d00000900225847c0e95027e751719cf618cf17f612108b797b33610f88f08ad53a80005828db4ea1eac2564ac000010124ac4b08f81d2a04fcea2e339ec319e2fec242116f2f6,
  0x36d2f4de5184a12a3e7cb414e96443f2a41eef9dd0b9e2b0582c5524a8a9ca56a62aaad31d43a8000090023a8b7d6d30a5e8b38ed1ef3ccd180a984d1d3f929a754cb30cea0003a8ba16716b5b4b68000023a8ba3090ec,
  0x6782118660d5b40000900227e5400e91f258bfb16e12c54211862f6d6eb7572b3610f88cb8ae45b4000012cd65c1084caf66acd531196c5bc0b84c800004049852f459d835a31da3de7980a984d1d3f929a754cb30d2b000,
  0x5debcd880b16665c67f9b7000b68b596b0000092b16b1338487622f4908f57b2f13ea6dec11fb43c83a7516b0000096d25659ab38b5b2e084bdb1182e66c8bd2423d3a4bc5a7eb72d8b741d96b0000489611f2a04fd6d35b,
  0x2584917e0d3b494dbda5600000966899c243b17b1b73a560877ae908605817b573a40000136c5ecb34c201365205b2637064ac6b2bac95f6c8077b6e1de0000927549087b1a9d2000008762f63eb2f1931b79f560a60644,
  0x5c0c4000024acb34212f6c460ed971d2372cd96734f2d8d49a9acf3ec574912e2610c241883100004917a533b4ded67000004109971f564dadc172dd373ad01db272e20ec0001200474b06b4602a958fa984d1d3f92b000,
  0x929314e6905096eb1eb0df4ac0000900268c056c136cc1a610099d2d1cdc18d1d200000966ae93ea10c0b3573ec000090021d8cd57db4602adb306acd30804d94e8ec98c8192b6ecae6e0e9000004b352b0425ed88c18ade
]
private def chunks0R_2 : List Nat := [
  0x62c297a60dc243b1a31da3de055b61d25d2ba8fa9f60860584106905a94d3ae376ded9b03b1d700c5d7d2fb66a6d750097138421813185b2c1c4516d674491ac10c4ac5ee56973032f592b000004ba57508239ef9406864,
  0xcaecc1821cf7106f092ad8112d304d339136dfd3eb2b36ae19b636f4321a709292cf96832a67bbc45ed192457cb44806a5a92945d0120c47890a7820c0005cc4601945ce5c54894a2e2500001200551ef2ac887e1eef12cd,
  0x136dff5227d6566d5c3069c25834a812cbc5ad4b98191168b84a3975d62563951723a064000020250fc3d9520036d2f4de5184a12a3ac83a8a2aecdd81594e962a5623eba5752cb1d8b480eaf602d81c20e366ccbe9960af,
  0x13426dbf8194649150651244c96a71d17484064000020250fc3d9520036d2f4de5184a12a3ac83a8a2aecdd81594e962a5623eba5752cb1d8b480eaf602d81c20e366ccbe9960afcaecc1821cf7106f092ad8112d304d339,
  0x2d874dab019000048015e987e54800db4bca309422c8a8e751455d9bb02b29d2c54ad8d9b60ec5a4bd965e1203a47c3da92ca99eef12e95d473c0b36f6cd81d0cafa6582bc20e57710e19981bc24a9f538b045b0225a6339,
  0x2d85c5a7b555b03c84408bd66c01b51bc710d040080045e9235a88b00004801084d6edac4408800000af4c3f2a4006da5e5184a11645473a8a2aecdd81594e962a5603a3b165e365ecb49b601930804c858166e02cd6b1d1,
  0xccea6840aa9b4355eda67f5079ab3f5bab730db365a257b4e7372b656b73ee60b0524a2eb3d60bbaa940c80002400a1f87bbd3794a92c80036d061284a7551cea28abb3760562c54ac4b08f81d2a00644235bd6eb7572887,
  0x30fc3d89aa8c206e7dd857e2040043f0f6a4af1094accaf44aab8134002da5ba5602540029a53f6184a00087e1ed4901900397cb00a55616dedc5f250ead15fd37bc2ae547d4510200000c3f0f778b2a67ccca0a73dda0,
  0xae555d582a955d7c2d293f3cc8f747a2e000048012f61d847f5badd5cacb8439715b03cb07e1f302c01b51bc710d050600087e1eef12b857a254ea000cbea4145ddcbc0afca90000330fc3dd46cbea42e7dd857e47400019,
  0x3e455625ace0015ed472a4a329680022eb0e7f55029711d731549af443638d121290c9080029ab0cb994c5cc45c0000c80187e1ed4915045d5188ee5f2c02055851dbe04fcf323dd1e5800043f0f6541490190037884a1d4,
  0x46e77c9b2e45bf762f0a8f589516e61af3c0885c44896828a318b3a45adc4c3832218c59ea186022b70c3800b9eb69720004947c8aac485be00117566afeae144db44855956d436486524f5ace484002eedde58eb680024a,
  0xc4988b13625d6eb75c1ae51e4dc57eb67c508b112b05304e164ab1d364b7020b26710b30569b2000048012f61d983f0f98165c47f5badd5ca21cb634f2e2d544420cd665816c0f20020940cc3f0f778aa35c3cbe7f4c6a42,
  0x240097b0ec1108adaaeb75bab61c1ae51e4cb812ac4b99708d7a215906c809aea5988b5a4ad3710104d78001ac3720e22d0000487660fc3e604701612e910c7000031a7f244a25000048012c75ec3b19734fc1f87f10621,
  0xd6eb75728872d85c5aae0fc3e605a7888419accb053b1c000515ad87063c81281935e8b69565f3faa3ea2ac836404d752cc5d0d2569b880826bc000b81b90557400027e7991ec46484001572a6b476989f9e647b11916800,
  0x5716d1219493d711d7f000024009062f61d847f5badd5cacb8439712d800412e0fc3e6040cde2cbeb4c248687a8bc400012004bd8760883fa8adaaeb75bab61c1ae51e4ba9662e8692b4dc40415a6000090025ec3b19711f,
  0x69e5c5aa888419accb053b032006f10e035ebc58651ba5ea7d21566bf2ae2da2432927ae23b0c001784b0019003789573084856997f2ad55f512e1528a32a7160d6557aaead7b0c00168ad1aaf6100029ddf9b4ca1d57d90,
  0x51d511645c25834a155aa3b4b69954b1a0000480118723ebd87632ed6eb75728872d85c44460fc3e605066b36aad3c00c3fbc4c38ef9366188dd860001295fd8700002400af09875ec3b307e1f302cb88feb75bab944396c,
  0x1d8cbb5badd5ca21cb617111183f0f981419acdaab4f87e61d863213bec68c38002c14ec0c801bc4252b32b857b6d2dd2432927ad675dd5b4a3ab2d445398c154aaeb1cc8400160a7606400c3fbc48dc9b2dfbe3776ef242,
  0xc3e6059711fd6eb75728872d8d3cb8b5511083359960a7606400c3fbc48dc9b2df1c17c578a42618abad32ad55f738d7ddc5175428e28e53f736b2abd57564070000a5546ed2a9f553472cf28b58b771860000240088faf6,
  0x320061fde26354aa8dd2f53f61d1b9361c090ad2aa9a3967945ac5bc0c8400012004bd87611fd6eb7572b2e03397d7898d5e20029551b52ea7ae131a000ab984560a38a85458b0618002ee0b01600000900230ebd87660f,
  0xc3e605066b36aad3e1fde2bc177d535a627e7991eb2257155c4a23726c6bcd7800b696b9219493d71259100064261c00de21c0251860e0000048012f130ebd87660fc3e6059711fd6eb75728872d8d3cb8b5511083359960,
  0x26cb7cd7800024008c3af61d983f0f98165c47f5badd5ca21cb634f2e2d544420cd665800c80187f78990aae610380d7a8baa14704a23726c9097f0e0000048010e06420055730823ebd87632ed6eb75728872d85c44460f,
  0x302cb88feb75bab944396c69e5c5aa888419accb053b0320061fde21c151ae1e5f4d6a42e7dd84947c8aa9af45cbfaabaa155367c70000ac156154da4b4aabd6fdb7b70a1d5f528a335954aafe00090ca49eb896b7c00237,
  0xa8830ae12b2a5155d54da4b4aabd6f8001288bae1afe000048012f61d8cb88feb75bab944396c2e2d561fb4f1c077cc3e0fc3e6044420cd665800c801bc567d54b08a614bd35af1aaf70d172f1000048011875ec3b307e1f,
  0x1c077d78afeb0eb7eb3df827e7991eb21b68ae2dbd5750f54145de0520a9ea331a1c0001219493d712590800bc4004b02feb0e0656f8b051797ea331a618b7c005e20025817f53b032928f91555435616fdb45716dedc287,
  0x2e000e79605ba580000025ec3b17a2cdc460c009add2c0b7c00372d5a61c000025cacbb5a2f0372c5335b1bd405758a960000048012f61d983f0fb2e0320061fde223e6075badd5ca21cb617169ed544420cd665829d987,
  0x648000092434e14359180003397ea3551aa00061f87bbc4252c3d1c55cc68ea572b6cac0ea00065c63424bd46440000c801bc567d54b08a5f4c2f843f0f759d582feaff55d35af10000097b0ec5e8b371196045805d86adc,
  0xf6a4b2fd460da26554aaeb3f6969551b47a9954fb2364b6ed42d6f64f6e80d3d42c25d0c7989a107c19c1e195e798f39657dd288f224f970dd0c10330000481981acc2068002b557970993800570af6dd3250016d2db2b8,
  0xa38a7e8dd50aa2c921fb363a88dc1da5d0da2640d3237a8c94ba5bbb29421429f0b20ce0f3caf3c358d4728c54975eb2abc2e800001012bc40040caf61d83817a2cdc465801706865c6d191550aa2c921fb363a88dc1da5d,
  0x6525d2d332855ea1ec8033000008090195ec3b0702f459b88cb002ebc40043432e368c8819d3066c0ed1ea652e85d0002b857b5b59480064b651940000040480caf61d83817a2cdc46580175e20021a1971b464597ea3033,
  0xaf2cb4005afb60a8cba00050eaeaa20e00010fc3dde200355c4a292a76a7c0caaf55b642e1287a894a28caba528acab2d6454c1b400002032006f12f61d8cb8702cd5e988cb002e0d06d19106daa197ea3033a38a694fd1b,
  0x5eba4e94c81df609a100026c524aac67688000010841d87d8e94c8b043bda180051eb1ea2daf50eacea2528554d080028b5215e59f800bc4006aba9ab296980cc3f0f62514fa92a761b68dd9daad97d938e0b205d145a90,
  0xa894a15cac6b84d080001987e1ed49152a3a205a8000032cb6a365fbc4006aba9ab2969a9dafeb3d70d4c33f684af944590b5f51551aaabc3511473420000097243f06621309237033518762d2b7090ed8342bb0929a2343,
  0x24213091d236e975b0204a9cd8c001d21d960877b600000084261246e90c762d2494d11a182f5d274a640efb04d100029a5315b5ae000b4c06400de2aaf6514d32da8d97da853bb3d70da1298aad5959faaf54d642d8287,
  0x32006f1546cbed8d74aea02c0bdab9f60861040e907596e21c336c6df901b180000578800b42570066a365f512d42cf5c36b89ae1f833b690d972560689786ec2c7af6b12e50840d01243136303ab2cc69ad368f41b1800,
  0x5a407483acb292db1b218402642c0b370166b58e896c3a6d59b2000024008199076d82116581d23e3b16900187f78974aea02c0bdabb6f6cc1057d32c710e18591bcc81a90929d4a384d94d29f8ecd9000002066210762d2,
  0x128da4000121098491ba044bb37db28000922d896b8c666000013603a43b0dc8965f2ccc78d4d620d58b8af9000008e936012c6e70960dc1d841b6a001d8bcc76e002babc188af95acb24b65fb6a8be400002b680cc420ec,
  0x3908c91fcb0390000fe4ec43e72006682d451cc8f0ea775376220320e0e2ce4000534a7d94b29000008198841d8b4800c3fbc4d095c5b46c6ca15eb646d2d95b02e93ec0bda10000242130924302a860dbb654e0d9400560,
  0x6de105c4386c80d8c000120040cf1e884c1a7ae1f9df0f6a480ab6c1d8b4b09001bc474974aea3ea7d80b04305a9c12ee376ded998e882700c5d26a285f41134a6a05f6421a289c5b2c0983b183a0228b6b3a690491ac230,
  0x9ba18019060000048010151083b16911f03ab2db1984216058e9ad66c80000900287e1ed4959e066d0b1e8151083b169001bc4ca196ab8b68ca68e1c823e07565b6330842c0b1d35accb4000026d8210762d25d2ba80b607,
  0x674d20923580c0925195ca6d4b1aabd94530daedbdb850eafa9455655e18000012c25834f5a7047f2c1b580000404a1f87b06621309232bc40040ce5f6c8748fae0d5710dada1eb4e08fe5836a0013b10fe828e63a88e3ba,
  0x2400819b42c7a055b65a61083b169612c1a06400c3f0f7789491dfa7767996d46b8797db21d25d2ba8fa9f602c10d2ee3705adbdb331d10581dc03174507f17d0445f7a8126a30170d144e0d6210c0983b185b2224b69d0,
  0x684d810f20e9c4da8000021083b1692e93ec0bda100002400963aa01083b1690153a4ba5751f53ec7300b043d280bc16b4563acd5c0317606c0b0b0ee1382f86c3182725620332d00006400de20c1581b4afea8cd4030000,
  0xbb1785bcaf10002c14589a5c8d900001987e1eef8af157ebc400012004210762d223e07483acb6c8db1b1813308dc05990b02c5b16b3563a2d8c000120042107636a02acb6c12f7c72de400012109849851b74908f53aa65,
  0xaad595842da542df0005874d6c318d37b00178800af15fd55d5c587a767500cd67afea2d35ddfbc15198d2c7b56a1ea22c855770aaed28528de8005e20020ccea3630c10fc3daf16c8a86b3ab0b68ae2aba9a12961ac291d,
  0x2a74974aea3ea058218580bad998e882c0faac2262f7bede80000202421306b44c7a748f59f23be7d52ea704f3331788000c006400de23a8bc57f557b0ede9be54611c9ad44aa05c955950b0811c002c3d5757adef182a0,
  0x218168d19a6312f864480c6fa001753df01216a48bc31f416800012109849851b768480db02030000480cd46bc400419b6311c1804261287eb9150df0b44a9578c36b776bdbd30a36ed0901b606fa00009002b44210762d2,
  0x3351ae1b7d5169ac58557542d0d4d59fbe0c22d133fac4bc54c5bbb98ad5018153a47c8efb6c5d2ba8fab4202c10d7c05805a9753cb6f6ccc7441607700c5d141fc5f411317afbd40270843185b254ce808a99cceb02b58,
  0x70200000b7daaea7dbfde2066d8c470600330fef85f161168978d5654b6ed5f5af702001bede20020cdb188e0c00661fa8b160a86f83085e34be1b557534a7d9fb7f000008095e20020cdb1c3f0f6239490601083b16960d,
  0x590aad605c2b9d642e5ac4575595be80087e1ec47292a7618019819003789b1b7d6fee055c32957ac96da2f1bbab6952a8eacb576a229c6fa001bfb7d87e1ec47292a761800c801aaea7dc0aa1bbab6952a8eacb642a22ba,
  0x25849bfb0a36e8f51ba5d4cac8dbf80000404b069d23be7acf31f54ba9c132cc96fe0000ce5f00351a8e29fa3778994dbbb221b43680087e1ec47292a761800c801bc4df6a865fa6147295a8ea8ca854fb29b9b76aeed1b,
  0x70800009612c1b0fc3dc543d21e0b338411e8e5ff89f11ae5e244b12327a4000021d98343e168858e5c0043f0f711846a327ff1285f94c804e1000084c25835bf94926c4fdc0e3d3be7acf34547020011ea4346f195c0800,
  0x2ea235f0bac0000080ce5fa8d78800d50aa2c90198841d90fc3d8c885a33465b0319a000015e01603b1f0eaa85af88d999a5f5094623e1000008094a7858299f1000c245dc47c257c200223448472eb0000121d83a08cca7,
  0x160e5f093ac6788df2fd46a38a7e8d87b5243b306b847c45f4cd4482c41c61287317ef8601145708000090b087e0cc3008e0334c2f1001aa154592381cbf51a8e29fa36df43da9210984b069df3cc7a48a1451cae11cbbac,
  0x58158aa85516494c0300331098488f81d5964d89f9ad368335d633c47a8dd373841ca5ea328cd0000480ce5fa8d78800d50aa2c90198841d90fc3da6a9529b936b874dc000198846fb0fc3008e0334c2f1001aa154592381,
  0x19a6dd3763d02a748f32e95d473cfb01608612c2c0526ccc7441607088639e7bca2f038b548cd000048421b74bb849a12376c08131c26e000008fa9b73a46dc0001200578800d1c5354ae1f87b11ca480ce5fa8c1b593dcb,
  0x4dd8f40a9d23ccba5751cf3ec0582184b0b0149b331d10581c2218e79ef28bc0e2d525e00001200578800819cbf51a8e329aa354036a85b20a7d4d52ba60df61f87b11ca4a9d860066210762d2c1ac9d5e5cbbaeb0146577,
  0xa76066a8551cbf4c2a351c53eca436a85b2146dbeb24702336d92a4ac65e0db81d5966d295ac5b966b49f936580aaee6dba1d9834ef9e67587a46414585a32d81b02c2c3105a3f925e499758c4000048010841d8b4b0691f,
  0xa76066a8551cbf4c2a351c53eca436a85b2146dbeb24702336d92a4ac65e0db81d5966d295ac5b966b49f93658045072b8472e000090ecc258343c0a31212ca32a611cb29e6a9683d200001001bc40cc4243f0c02383da92,
  0x1098483007b5254ec0cd50aa397e98001a8d4714fde26521b542d90a36df59238119b6c9525632f03119e23747a6dc9f93655773706c463ba1c4f4b978caffd1f8a08952cc8b1e900000809001bc40cc4243f0c02383da92,
  0xb2146dbedb254958cbc08436eb2e95ac5b96074d68c46958499e23747a6d09f936580e5dc24652f4e1000002024006f10331086dc0eacb3680672fd46aa1545920ec87e1ed354a94dae1da52812d8d39a50000250fc47033,
  0xb64b15525cbb9b58cbc1b703ab2cd69b4188cf11ea373d2789a53841901e04842d9aa32d392616072a6868ab4b8cb1a6b4e2e21b40000287e1ec472920661800cd30bc4006a8551648e0466dbaa7797ea351c53eca436a85,
  0x378ad9b2586d518558006fa238300330320061fde2aa15472fd30a38c92a33297021b6d986d0000480143f06618047019a6178800d50aa2c91c0e5fa8d4714fd1b6521b542d905574adbe87b5254ec420ecc2583466dba,
  0x3a0228b6b48675815ac0cd390370f4a5c9d90d4489c800172ce7aea87e1ec8000c786f80899913472792e000004ba86a95386b03c0613e7867a4005c3bb0b1066800b997290fa499d832c0001202ad95850c40001b5be819,
  0x156df6f088e87e0cc425e20021b5b19b74ba1ed490601d8b4b090196fe9c2cfb08b4568e978c46d8d8174aea3ecd080b0430b00b71bb6f6ccc744138062e8a0fe24d46181d7d044d4032d7d8b8340421a289c5b2c098c307,
  0x1b2d144e0dc210c098c3075b25604496d3a10459d3482b8478750b1a8b37673c2e0646a8c63d2912030300006fb0fc3d88e5254ec0c801bc5784559c8b68ae2abdb7b70a1d5f54418570866ab253f4a2ab2ab15600001012,
  0x51777ef0060588b16e6060000048010191561b5bea8bbc0a42a35df1600cc425e2002d8cdbc3f0f6239490601d8b4a953084dd8f40a9d26d8ba5751cf3ec0582182dc6edbdb331d10581dc03174507f17d0445f7a8126a30,
  0x49a8c0658ab000048015e20020cc0c86055367d600b00db78150da555d51b2fb631083b16943f68680c0a9d26d8ba57534202cbe016b6f7008a0fe21f49a8c124cec11c00153ac5a5597d4806d0010fc3d88e524df4368ab,
  0xa76006f106055367c198841d8b480cc3f5802c036de054369557546cbe9adb188eab0478e463d02a749b62e9156059b788e000048421b7c24d09d9360390000615b7a88a1c8f000004d8c09a283f8ba5751f6684be016b80,
  0x65a55dd5c8a396454469a00009033108c29a136036e006f106055367f0901987e80dd92a1ab16d08f2b8694000010121086dc762d23b010cec000004049b18841d8b480a9d26d8ba4558166de9700000202572ae15cc,
  0x3788302a9b3e0cc0cc3f69b542a8e5f3a8c9146546bbaabad2aa17036cd92b4d00023ae153b003788302a9b3e0cc0cc3f6c69718534d69d51aec28fa52a9ad2a6e5fd5fda6800003788302a9b3e0ce1fb0e55c9bad2b4e,
  0xa8d70d722c6543692d2aafa50a46a2b4a02a74974aea3ecd080b0435f00b5b3082c0ee018bafa5f625c4e0c7604c606a9432a702da6800a76006f106055367c19819b84239a6de1bbca86d2aaea8d97db1a5c6942380008e,
  0xa8ad280a9d25d2ba8fb34202c10d7c02d6cc20b03b8062ebe97d89713831d813181aa50ca9c0b6940004753b003788302a9b3ed35575a5543776ef28e582a969434d000048010331086dc4753b003788302a9b3e3b169019,
  0x2b9a69b280011c006f1060552d29a6de119aab9a7566534a7eadb4a000ae15ed8e69c00145ddfbc0a9d482c4a54d34000120040cc425e2002d8cdb88ea7618154d9f1d8b480cb4d5162c150da4b4aabd57546b86b1a94291,
  0x20edb0422cb03a3b16910b02cba564ad602674c430b36ac5b043000004c11810da1af0b9be800024009630841d8b48dba6ec7a054e92e95d47d80b0435f00b5b331d10581dc0317d3cbe8222fb12e272ff302c2cc606a953,
  0x538219472a1b9a21800012004065a565fa8c004302aea5578954b4e87e0ccea550aa2c92cfda57036ed93d1b53f598470841d96c9625dfbaed948f81d20eb2cda1b06fa219b32fa65836c58c2e710e193f8a795621800002,
  0x55c250a928bb4b46ec3ddfbc0da94f0153a551574aea39e7d8e632402c10c2eb45a894a1b331d606163558dc1b2f78ce99a85c23800001bc418154d9f0660661fd3b695542a8e5f3a8c92a32aeb4ad3a8db8153f6ed42d6f,
  0x87e1eef10010320cc302a9b3e219491d46c6d915fd675616d15c08ea8c476ec350103786b328f535492c33790020000900287e1ec43292002751b22bfaceac2f15b45716e2dbabe5680cc4236336e18154d9f1d8b480c89a,
  0x63a209c03174507f17d044d29a8126a305f6421a289c5b2c098c3073a0228b6b48675815ac10c9de2e00ca8b521780198000043b1692e95d46dc21882bc4ae30943facca6ac357a17c4e5fc41f24c4a4babc58d40980c800,
  0x5d47d9a10160bba517c02d6debedc03171382e3503182100640c800516a42f0060000008095671083b16900187e1eef12b0b68ae2dbdb8576ad29ba87b6d54a9236336eda80a9d26d8ba5751f66840582185d5f00b5b7b66
]
private def chunks0R_3 : List Nat := [
  0x6dcd7d9d885d2f85b2b8810000083408a6acc444495a604ccc6d08600000886b1c622574452c95acd570b5fa102000090021083b17d334acf78ada2b8b6e0055dc3f0c15994d67bca951143d856c66dedc2d202a749b62e9,
  0xb0cd8c4260dc1d84076612668be80cb0a6841a1b01d86da259002fb66a2e05f0866aac404088ec2c36ac0b332b4064000021083b1696575937f89731c7f04e8470000042107630a684d804b3355f67617d2d2c1a04c40b1f,
  0x5f6cd46d0f1638569998a7000048010841d8b480a9d26ccba40b11d000009b1884c1b83b080ec5a5849853426c0761b6af9400bed9a886370c432b8f11babb85380000559ef15b45716dc00abb87e182b329acf7952a2287,
  0x9fa40d0e46a9f68c8ea000024210dba704cb849a123d486d81072189c2730005b433b5180ce5f032002f101914e0640043fbc59533e67bb41684ce800004d8c4260dc1d8407661223ac2853b42606bbc343603b0db57ca00,
  0x87f789b18a70c06dd9a2fabc35fd7229a45d61ac29ccc7a054e925c3cccb5b62e95d47d80b043d28be016b6f63abed9ab8062e8a05f34549a2718131860e4e444b3a248d60ea0922fa8e603c29277aa4198006304321f87b,
  0x95e5d446b998fa01019800004210762d2c245dc47b9b83401da50004de93e6ea6f0001821b5b341c0033e19db419fada67f3a80000c833a8d9f0ceda0cfd9fc19800bc40cc14e5f066000090020320ceb38841d8b4b0960d,
  0xcbe83800c3fbc421306e121d8b4819b6314e6dd373345f497532e3d02a748f31df6d8ba5751f602c10f4a2f805adbd8eafb66ae01141fc68ba8126a30138c08843075b25b4e83486ff6d15c5b7b7017755a6f9921e4e2b4a,
  0xc3e4d87b4316fa000012cd5e858017b64001789971b40d0c89a80000240097b0ec65d788b78f023eb357a34a30aba43402e6446d1a5000004bd87635b30ac181d8f01e0000090021d847c21af4670615a5000024008ea546,
  0x5ec3b1a81cf5bacb9b20872e2b60792cc41847cb60883fb83f0f9815d4636f11b487f88c16ad4170cf98b0f12ba4320b37163c375bba2870ecea0aa31176368552eb8f6ee8193d46fb181c4a3709f49027800004bd87660f,
  0x48012f61d87532fb4a5b6cc5a82ea39eb75b211f418cb84396c2e2b60792cc1762ab07e1f3024fd719e60037891eb21b68ae2dbd665775114384f09e00319b3e176000010f262ab5dc43760822a800012004a46a2e5f,
  0x13388da5160662d416b800004752a365f41c18019af61d813d18af41320cc00012004bd87632e23fadd6eae510e5b0b8b55462000090025ec3b307e1f65c7532fb4a5b6cc5a81cf5bad908fa0c10e604b617111013f5984f,
  0x49a7f1146126ec00548a87a8a479381eb99aa75becec6ee71d0e2399faa346c2c48812fc4188300004a1fa5dc1a77f0907b464dadbe800bc56d08f2b823c00237cecd04401bb80087e1ee9651d524dd80000259abd8762f4,
  0x53b5b15c26fb6f334f5a6f000008095e23a951b2fad787e1ed4925c1086dd2ee0d3be749a12e95d47d816b171d829d7d33459a0574a2fb7002718c345604059b7b6c66a10d8eb07112ce8923582185b57c6a0210b670b230,
  0x5602f89caa945d006d359d18c06400002024752a365f5ae210dbacd3a4ba4218156d8059b79f65f0d097502d701a80842d93a03b2f10a7669a519ab1d5f4beda2b02138c1cb6b48460934fe228c1a0061f9df4ba20ea22bb,
  0x41c181725e10030fc0cd66afeae0efa5d1076d2a22703d6aed4eccd032000090023a951b2fad7108749a10ecbc429d7d33459a6dc0aae9d28bed751f605ae004e31868ac098b83341c181725e187e1ed4d26f03361ac2d5c,
  0x107510259e4588356f038b8569406f99192e9bc005cb97e87cf259e3c80015da9d99a20c00002024752a365f5ae210765e214ecd1669b702a74974e9466a05821b1d5f4dbdb61f65f6d15812ea05ad09c009c60e5b706833,
  0x4e0064711123a4ba5751f605ad08760a75f4cd166815d28bedc009c630c5da2b0202cdbdb6335086c7583889674491ac2f8d404216c9d02dad211824d1707f1140336ec181725e100277d2eb7d9933b0399e238e404064cc,
  0xa889bc00012004064ea546cbeb5c421d26843b2f10a75f4cd1669b702aba74a2fb5d47d816b80138c618b83341c1821f87b5609bebfa2e535676ae1435536980c80002400af11d4a8d97d6bc3f0f68395825c109834f59b7,
  0x694b7598b5010eb8cb61713d677c446b34868de23819001788ea546cbe181070336ed0fc3da6f560e116b8191083131eb606840640057f45ca6aced86b0b571502a9b4cabeaa51950ee1000001bc56d08f2b8a8b6dd48abb,
  0x3a21cb8ad81e48c5c196c110635ada0ca8cd29a80603faba96657f176a6855586c46665042d48247c4f880026c77d1bc470660000900287e1eef11d4a8d97c3020e066dd937ab07080648f81d6c68c4a49366b7add06346,
  0x6c6bd9062316b7adc762dd5ca21cb617169eb60441eb7063cb59a43066cc6a33503e2181752ccafe2ed4d0aab0d88c5f2d43e20021f87bbc595332e7bccea6b3557fcd8a2f370b066200009002bc4d8d7b0ec23fadd6eae5,
  0x87e1ed5859db962107633114ebe99a1b7c24b36d10153a4db174aea39e7d9a1016087a502c05e5f00b5b7b1d5f6cd5c02283f82e317a4d460f78d198a846f804880b9d8e100059f5520a6983310000480114903a47e1fde2,
  0xc1b83b0859f55368ed1060bc2a8c760a75f4cd30943f0f6ac184001afea6917586b0b675502acac751143b84c7ad08343603b0259b6afb66a8005c0be10cd558808111d8586d5812b4ccc4b00002400943287bc567d54b08,
  0x3ecd080b0435f00b71eb6f63b81dc03174b8df4f59df4507f0222fbd40935180971393b084302630c1d6c96d112741a4083675510922916b15150e39707c98c8e4c975678c4b0009bb41928a50bc0e5c00002bc4cc56b884,
  0xb16ae00c800bc40659891ccdd0fc3de6ccd478ea309641c25800665cce78c000b05c8a2c8e00000404af10196627c566c3f0f6ac2cfaa9b4768984001a8cb5c3008414f787068ec36ecd17d2a34e02586225d6d8d8174aea,
  0x6ac744440000240089601d23e5433e5a04c6831adeb768cb75728872d85c5a7888117acc44000004074421071d8b2db62d233e658d39f16de42c0b1d35ac98c0020543283e469f100168ad1aaa12c002f1019b3eaa44b5b4,
  0x52ea628d522518e5c002ac554a754dd5e5c8002f0ddf54498c000120056d2f2de6184a12a3e7cb410ff2a67ba759543dde0afca8abfa98b969588f81d1108c59e08420f84965b6cd1467ccb1a73e2dbdb80b3216058b62d6,
  0xaed5cdb2b62b11d5800b69796f30c250951f3e5a0a7595400c3f0f625931b97b10aeeb3a92d4f7295b2c4b64e5c005b4bcb79861284a8f9f2d00964c74eb2a80187e1ed552acb12dd95cae4ac6b1c44292d4f7295ad65,
  0x51eeb0005cab96b1172000003795d5d675776d2f30c250951f3e5a0554ab172376b4d58c4426358e220005b4bcb79861284a8f9f2d053acaa0061f87b524a7753dca56ceaeaa563554ab2d32635895954ba98a35489463ab,
  0x23e2cc1facb640e1d6f2e508ab74228000040480e91f16642f5bb46602b74438bb2d85c7468b3000008421071d8dbd6910b02c74d6b10b0000480101d23e8c59e08420f849b7b70d1442c0b0b35ac5b0e8b56166002a96af,
  0x5309588f81d08a0fccb1a71163b31b2f65a4db009a05432ba5750166cd81d960414bee21c347d4e22cc000120040fc229502580748f88410e83118b5b2d9acda788b1160000900208a47c1facb108b79b381307e00009002,
  0x48016555094e94c5cb87f51f2a67bbcc1ed2b11f03a1141f88b32c69c766365ecb49b601340a86574aea02cd9b03b2c08297dc43868fa9c48580002400af2de653761e1fa84a8f9533dd3acaa1ed723ac2d75795355f,
  0x4708fa78370000008091d359ab2c761b75ecda8e911d02aba59a6943a6000012cd65c1097a19f32c69d7b6232c01702b0507aeb2c000120040749f95033e658d39f16d98d88398110e8311896cd66d3d1ea483cc7be251d3,
  0xaa4a46989d3110000090023a611566acb1d8bd9b51d202aba5b78163a6000012cd084bd165af65bd88c172cb000008e983f6e0109728305ba74c0001200474c1f8ec5ecda8e90155d2ba8fb3426d8be016a0543283dc0244,
  0x6de00085a933a6002b629d53761491800b96b914c565216002f2de687e1ee9d5473c79ab3666eba048c59800033796f300187e1eeda0c2caaa129d547ca99f33dda072eeaeb3abb1115514dd87afa2cebf298a7372c85d1d,
  0x72e0000104559b837090ecc1cbdb0836f6c0124ec0560a0db57ca005eab9db8657c2c2d8628bc740bd40000208ac70762f66de7617cb35c25837076106c0db5005ffbfd60564e166e00000101208ab3574b4202d8f5b7815,
  0x5234b97b0301d8b75972e5320664cfbab79a15974aea6c8831041fd90801802b71786000012f61d80c16eae533264024ae96c812d062d45aa820fe8b817d049d580000411566af565c1097a2f6c46580170490ac634cfbcd,
  0x638c45f108a6aac40408f15ce000012ef5f43c5f1000004048420ec5a4a12c60070acba5750167c27d8fab425f00b5380430718f40fb80a06055182383eedb2742053ee0000101d07e41cc699f32cdb1029fc908f8400002,
  0xb187dd739f7000a12c652d523491cbbc33eeb9dcb8005ce41df0b6c41eb9c00002108b9db636040a83cfe2e95d47d9a12f805ae011823847d3a1738000240084260dc1d8407661202adb585200684124ec0505f2b9d7db35,
  0x822af559abd1970425ed88cb002e0921582818d33e659e42f50000094258c3eebd8180ec5bacb97299033267df28490a0f202b1f7000048012f61d983f0fae95c6d90a493f4188c4c0eb33cc7ad1ea43892f9400284,
  0x5d4059f09b768410f1ee9110581c0aafa5f6db05c0be18e815079fc85e7dc002f55ce41df0b6c00af84000025eabd8180ec5bacb97299033267dcbae96c8831041fd425211f6000092158283c872e0014258c5eae5cfb9f7,
  0x7cc47c0e83f20e634cb36c026814fe2e95d405b03b66082cb1c42574c11e1f8800024008420ec5a46dce663d3a44740aae95d4cd34a0160d410c31b3563a6d4d73e67cc000090025096317a9f7b3afb0422e71d8159692e9,
  0xc46580170490a06e4c6996be82e05f394130000013f15ec0c1f28ec5ba04d972e5320665b63726e2820fea2c130fd75a1b95e17d05c0be82426000002024bd87632e27e8c4439812d88f5a7b213ccfd400012004210762d2,
  0x1e4dc57ec495980185b08f72a26000012004b9df08565d2ba8fb3425f00b71e81f700055182386d8815079fc9d0b9c0057eaaca3d5351a3ee002e62bb50848cfbda2b3d6684c0980000084c04559af997b3016e63b1972f4,
  0x576a10919d33ee2604c000130aa95655e13000009002b98aed42123b1826163528b34a457ad24a34b9d7b030786eac762dd65d83d7299033387ccfb975d2ba971b6429283118887302820feeb33d65c521c845b083c7c9bf,
  0x3a67dc4c29daa958d552ac58f692cf5655eab9d7b0301d8b759760f5ca640cce1f33ee5d74ae36c85249b20c462607599df3d68dd21c47130000e9dcc537552b1aaa558b1ed259eacabd54bae7b3afb0fb8000c178544a0e,
  0x320664cf8335bfad0dcb715fabc2fa0b618a2fa0f1f7000048012f61d80c16eae5c1f87d971494188c443981d665b121b4f0667ac1980002400800819bca22059c3f0f64733766ccd478ea320e576182f0de650829544923,
  0x6c0ba5751cf02c1a4218666ccc74221b5362f9de1800108115b78c46c0eac00002024bd87632e3ee11580b7359abd31183b2c00b99b2704ba1242b18d33e6e51ba4379b7d05c39511e282869f70000097b0ec65c0c16eae5,
  0xc0ebe99604115ecaf2b9b136af9df300002400800abb87e1ec8e66ecd99a8f1d4653b551552acb487dc420ec5a4eade191f03a0fc8398d33edb009a0f3f8ba575016c0e105c43864a899a3c9f7000008420ec5a4b1c621b7,
  0x5f2cd57d9d26141245b3f125acab1665d39957195000638c45f1085114d55f8800004210762d25d2ba80b0690861998ee9110581c221b136afa1f6000024008420ec5a4b1c8f81d08a0fc83b6c026ba5751cf02c1a433366,
  0x67d98164e5c242225a5840164dd59f000212e0964c020000097eadf6e6c0981af61d8b357a6232c00b9970ed3720ef07e1f61b9b70122c592c542198267c271ba3590802c5a5bf900000842612c1b83b083606da800761d8,
  0xbca8395d898b5eb1ef05e6086b6d649b62b6574ab921644bbc15b1e0542f984909304271af474124916038f62630e6391f95cd048cb02a0000097b0ec59abd31196005c6e41db2e606c097eadf6e6fe56e4026aed8421982,
  0x12541e1ca723fd414548006e4dc51602a0000097b0ec59abd311960132b70153576705bd6db8202804db8814000048012f61d8b357a6232c00b8dcb2e0322205998d66c0ec4ce0fc3f0fc3d91ccdd9b3351e3a8c182f0801,
  0x5bedcefa1094482f98a9821382a5648431d6000010120337957b0ec59abd31196061b798152df6e68a4171b91102cc24b2e66c26707e1f87e1ec8e66ecd99a8f1d460c0006f13382deb6c353223003adc66416e93f4200a9,
  0x1316befb9f758ec34152df6e77d084a2417cc198a96f3042716d8a90862a4000025ec3b166af4c465801732e1da6e41d819bcd794440b387e1ec8e66ecd99a8f1d4641c182f0801576262d7df73eeac2e62c767c0518682a,
  0x15ec24c109c6bccf72e3596eb8242034b080000012f61d8b357a6232c00b8dc899054b7db9b82212b6d6b16f2ae000012f61d8b357a6232c00b8dc83b132cb80cde6bca22059c3f0f64733766ccd478ea320e0c178400abb,
  0xcd99a8f1de5bcc0056e0142aed5c21a805b65bcdb30664457490aef056c7857b090226084e35e6eaee80a0000040497b0ec59abd31196005ccb8769b907626707e1f1d785854adc2aed5c21adb2dec197015d242bbc15b1e,
  0x41c182f0801576262d7df73eeac2e62c7bc01009481461a0a96fb73be842514a2c4482f9833152de2716d86a6446027e89287301c7b014000008092f61d8b357a6232c00b9970ed3720ec4ce0fc3f0fc3d8880322cc8e66e,
  0x66c90cdc83b4e02644c001bcaaec200145d8c6ef215d058c198a96fd68b6d6e84306145720b6e028000010b6170c0c20000004bd8762cd5e988cb002e65c3b4dcb3613383f0f819bcd794440b387e1ec8e66ecd99a8f1d46,
  0x68248dc3a4f028000012f61d9add6eb04598c9809e28054c14163855e4c74570a90000097b0ec65cb357a6232c00b80a2f0603ad0182dd0280000900203222059c3f0f64733766ccd478ea320e5ec3b17a32e59b88cb002e,
  0x2400800819bca22059c3f0f64733766ccd478ea320e5777997b0ec65d83f0fe20c420508f84507e83118887303adcc6eb34107f4b61d55bab8921ad83323cb121ebc4589b128a90810484f88d0e22fa3c4b06067705e388,
  0x1664733766ccd478ea320e5617304c060bee006f2abbb5f786f31f7028211f30ec59a6ddf61d2092761952f9606c0b0b2ec5eebed9a8b817d95d64dfe638c3c968896204e9c48505cd6154dd54559572ce94018f0040a000,
  0x3a1141fbe6d6e634cfaf64183b1041fd424b764219924200000abb87ea74758ed0003ac22be60663ac00002024b35e1af61d8cb97a099c460ecb002e66c9c12ea3748744021adb2deb80ef9eb9603ac0000287e1ec44019,
  0xb5eb1c76d7e028a62e5a93b0aa6eaa2aa55969ad259d242b34ad8841d86ddf60493b0189950565f3859762f766b95d64dfe6385449694076e0500000259abd87632e5e988cb002e0921882b1ad31a67de615b0000480111f,
  0x9d8c098c3072b82259d1246b071c80c4c8c65a86fae803200000c3f0f6066f35e51102cc8e66ecd99a8f1d460c083af0abb0295fd4e8edac60500000287e1ec440191664733766ccd478ea320e560006f2abb0c1786f3098,
  0xcf8750f1da0cd4aa7365a3b459b951dcd0320021fde26c611419888000009645e587e1ed585e259ab5c420a7756310761b7668be9b63601567f1142e95d47d9a1016086be016e3dc0ec75c03176fabed9aea049a8c04b89c,
  0x6c15113825d5d2ba8fb342576a740b0435f00b71ee0763ae00ef9eb5f6cd44b89c99ac098396d0320021f87b560006f167c3a878d41da0cd54b154e6cb4768b372ac5477344c0000c17850701487e1eef12c8bcac3844019,
  0x5ae21053a6e1d86dd9a2fac7a7480aae95d47d80b043d280b58eafb66ae018b8dc68a27077302c2cc606c15c2b104076800024008305e141c05000c3fbc4066f330e110b344c2d7a8a21053bab188a47068ec36ecd17d36c,
  0x588268000145916d2f299da896dadbdb857d786b35b3134a7c8f565a855056204f00005000de20c083af0819b68a12dbdb8accaed5f5e5134c38cea9fbe151137d65b6d4b2a28ed6c68c427819000048012c7bcb0fef12cd,
  0x48015b45096dc0c81487e1eef12c8bca676f8544b6c13d45ddfbc026943d6752447aca0ed23ed8c9b04507ed6d7b20c4623b359b5046eb8d211df09e00145de00dad36e611e0010fc3d89a52549292a9e134002a1541,
  0x1b263b5009c1dcc0b0b31860e562080eaa8412df486e82a3a8000120050fef111f6c64d82283f6b6bd9062311d9acda82375c6908ef89a0000061f87bbc56d1425b709f798ced456495115dd67b66a494e91ea336515604f,
  0x240080c8140030fef128b23d77ef055758ea694fd77a36a7553308a8969ac8a85b2026966ad710829d3760d1d86dd9a2fac7a77cf325c3a4055622e95d4dbcfb36c02c10f4a0520b0be0169fc450c757db35700c5c6e345,
  0x2dace841924a88d614621cb9b1003e0a699820c00019002a2eefde058f6ad5dd4450f50962ac4b983a800014bc43818709423d55c7000009e0640a43f1d5786b35b353e2228dad755cc21c0b76b4ca9957d65b2038070000,
  0xace3800000202413c0a00187f788702b864a3aaf0b0e110b356b88414eeac6260d1d86dd9a2fa6d8d813825d1567f1142e95d47d9a1016086be016e3dc0ec75c03173d6df4efafb66a935180971393b06e302c2cc6183889,
  0xe0e4a568a407c0000a08359179427c3f0f778b2a67c3c7a1ad066a5539b2abe6e64a2c04c28bbc22600004f0290fc3dde2bcc20f2a67c3c7a1ad066a5539b2abe6e64b7384c083001798278e0a8a20c4180087e1ed492b0,
  0xbc422166ad710829dd58c41d86dd9a2fa6d8d80559fc450ba5751f668405821af805b8f703b1d700c5dbeafb66ba8126a3012e272760dc210c098c3075b25704496d3a0ce9a41246b0030e390189918cb50df21ceea0a83e,
  0x31eb6c21b383c279e57883000210bc1b709e0000a5e203213c700835917944c0eaacec96d9a8b23d77ef0557b28a7e8db081343b40c80013005041ac8bca13c705e207cc384a11e1d555d420ea000008092c8bca0061f87b,
  0x6583d5958af91395cc709a0000480103f08a4d80e91f5ec83118eb76b63b359add10e8dcb8ae23be8b44c00000404a95de2053546a865f6630fd6684f5ec3b1972f4c462641d96005ccd92ea650d0188da1ad46e8f40d3d0,
  0x4ff20c750000240080cde2053542a881464b6ed42db3acec907065f6630fe8e594a576414fac5a3772ea12a458158eef88323e0749b04507e4fcda1ad130210838ec6d8b4809a2843eba5750160b012c296076cced020afa,
  0x2c263d6d843670786579e53ccfb87680002400a1fde223e0749b04507e3a97b20c463addad8ecd66b751b8872e2b88efa421d40000900203a0fcda1b008a47c421071d8db16901345088d74aea02d81db3041658e21c327d
]
private def chunks0R_4 : List Nat := [
  0x86ce0f0caf3ca799f701a00000809019bc40a6a8551028c96dda85b6759d920e0cbecc400c3f5796c84d2a90daabad2d43b9955a9529f5895beef8ea59ad957b0ec65cbd311899076580173364ba994341b446e8f40d3d4,
  0x28c96dddb30320a6a85516483832f81ab644855adcba54b015752b034002e65ca5804840001287f59d1ba5d1d988c0cde2053542a881464b6ed42db36483832fb3100226836aaed0950e8da6547aa7c0d56f7a8584c7adb,
  0x496f2d816169f86446abd387c0300d000004b34b0de21d8cb8212f4c46264b002e66c1a0da01a034002e5d2a580aba95980000ad5625b22d4002f101464b6cc0c829aa1545920e0cbf77ef009a0daabae652a588584005e2,
  0xaa15440a325b76a172fb241c16ccb0921300ad6d909a55d46d4fd6fd08007572c5a865a9630edacecc61f87b034bd84226ec7a7488e8155d2ba9b79f6668be9b601608612c296945f00b51422363abed9ab8031cd146e24d,
  0x8a47c421071d8db16901345088d74aea02d81c20b8870c9fd3d483134002f1019053542a8b241c197d98814acec96d9dbb2c2484c02b5b6426b4201a1d40680000259a068db83b084bd311af60340000900259a066f1029,
  0xa875096299d000116f10140323b40d029aa15459233187f7858728c0676bdc0a876ec58400329a38aa55734e1da0002281abc406414d50aa2c907065f0290fc909801340cc4a587a38a5d5751b1d40000900203a0fcd81b4,
  0x1d57880a0191da06814d50aa2c907065fbbf781462e433a6d943d2aac6ab95351cb216984a29f10620c0001abc406414d50aa2c907065f6620521f8452c23aaefde036d4a9572a6a396984a0337023a8002c458b730db000,
  0xb216994faafa36794002a955d694ee00000404966b7f702cb97a2f6c460ecb002e66c9c12ea654868dd1ed0d33a0000101259ab1695aaed0946d4fa97b0edfdc0b2e5e8bdb1183b2c00b99b2704ba99521a3747b434b0800,
  0x6ec0640001403379af2ac80280000c81487f78814b31aa15459201a1d4794ce88361c064005e20290fc0cb31053542a8b240343a8f299d12961c7065f106484c0161afca5c41800bc40500c8ed0340a6a865f6eca1cee51c,
  0x33e581cb8e000179af2ac8a8c005bb2aca5b55148a9ba4820c005e5bcc052da0c250951c0d28a03349927588034002da5e5bcc30942547cf96829d655590052e80b0b4f73d512c5d0f4e6e5a8d4ad4c52701a000051452a1,
  0x700c5d81e161dc2f84e3182604e5fb990000008421b759a58574aea02c10c416072c2000421d85f258400002b3eb357b0ec65cbd31196005c1242b18d33ef3475000004b36c3d855eab9d7b0301d8b75972f45ca640cb623,
  0x605859761f24d66d51809c47cbf0843e8630c1cfe20f2fa3a0980892cef1d9d23f27c492314ea6b040441800024210dbe123a4d81852363ca000010841d85857d84066a6dc702cd5d2ba9b79f668405821ae705ad158ed86,
  0x8095e6bcab221f87b002aec0d0b32399bb3666a3c7519582cd02978acf8961063814dd54ac6a955528ea5d67075084c1b848761b74f25857db353caba57536f3ecd08c80160861a833af805ad171ed6f63ae018bb03,
  0xc7a7c8db8434f29c0f58ec2c2cd40b31d23abe9b78156d8becfb345604ba816b80138c1cb6cd40cec61761085f08c0da9fc62e1ab092a10f79bb3666a3c7519585e25089ac91be82fa3a0b3bc747e4149f1356ef1991a901,
  0x3e49e5381eb2db351470ee3f8bb30b2f80f79bb3666a3c7518202b01c08f94dd5455567080d6f5ceb9ac3123b3a2f89c8c7860fde009bd24c4ee2a901000008092cd028006f2abb035799640b323879574884c1b0fc419c8,
  0x51c406d2da418eabca1d8c866fe8e09268b44040001200405000de557606af32c8166470f2ae95d47d816c3f1067218b8841d98f48eafa2c2bedc009c630d158136f02adb19aacd02c6dc21b1d60e2259d1246b0a85bb60d,
  0x2400af35e55900055d81a1664700a083542dda1f87bcdd9b3351e3a8cb34421c82c2797068ec36f8f57db355d2ba9b79f64e09e48e8153e47ac200160860b5a2afa6d8c75c0317605859761fc1dc2708431860eb64b6cd4,
  0x49252793e4da1120006c2c54849fe000008091f75ec3b166af4c46580171b913383f0fb2e060b7d6eb726e3ad32690cbe80b015b093f2000012f61d8b357a6232c00b9972f0603ad0182dd3ee0000909f11b43cc8000,
  0x5d4dbcfb560b3d698f91eb4e09e48e81502c10c16b45554be9b631d700c0ac809c508c1c9196d527352e55cb51cb1a9408300000966af61d8cb97a099c460ecb002e66c6e4fb9f96e77d11234f2d9ad9a935313848984922,
  0x54aaa9bb5a6b488914554720248ada0c250820c005d0160a891200010779af2ac80290fc8e2f1b683094210100004801001bcaaed66de65900521f87b0342cd5811c106a85bb122108720b09e5203834761b7c7abed9aae9,
  0x800582186a0ceb9d079fc63a48cdaa2918ea91f399b3545f609c2b9626245c8c82eb09491800b276755aa2900000966af63ee3b02032e5e988cb00490ac0b8c699f72a3170b2ec67c404005e5bcc05000abb106a76aa563,
  0x5159eee80b0b9e47343d3a526b175392300004801001bca20eac29d87e1ed492cdbccb200a547a8c4721b0c2b776515cd54ac75bd555a4b3840442161407837090ec36e7488e8153be7c97db354ba9e5749cf6decd17d36c,
  0xc465802b05c05c67cd3bdd084000015e500248d5629da3220ef35545736eedca8402951d45552522b356443f1d86dd7b161406cd4e911d5d2ba8e78160861a82531d36a639ea99b00020ef35e55900521fb76ab048f2a67c,
  0xcf806ae5e8757295ad43ac336002f2801246ab041de65910fd4ed545736eedce55509a9e9d042ba173d6284200000af2801246ab041de653b5515cdb9b779561f87b52572b53ac6b2ca1059acd028a844b19b65c1097a2f6,
  0x62c3c48637190a81421000bcd795640140030fc3d883246ab02119bcdcafd50d9f12c8b55cd54034a6c59e6c1c19aaa31e3034002ddd70b73955425cab974e95b297ae28b400042bcd795645d016173c8e53aa8e2cd602c5,
  0x462d6c766b310e90cb634f3d6b38418000240080d01d07e6373704523f79af2ac80280061f87b558a86aa59f12d6214d99fcd961ec2e6a7c2658f1af6419addcbd46a5a3b0feadd5d2ba9488872d85c56c10d5982ec5502d,
  0xaa8aaad319f4cd27c21000ac161d4dd54555690cfa0f4cd1e4cd800b68309421230000480101d07e658c684523e210838ec6d8b4809a053f8ba575016c0ed9820b2c710e192ba5e8f0380000120045241f84503a47d7b20c,
  0x6ed621560420000480101a0285541f84503a47ef35e55910fcc68426ed561455462465244188420f8347636c5a404cfe2e95d473c0b6076cc1057d32c710e192b8b2378c1092ad8112d30f91eb43a66c70585b0d5714da60,
  0x5dcb38000025feb3400002604a00000026089c8000120560ac0000268a98000012a1695800002848938000027fc8d800002be88d40000259a66c005e5bcc05000c3f0f6afc212bb5728b421000bca05000842a8e2cd45019,
  0x5debbc000025f0be00000268ebfc000025ecbd800002d40bd00001223e47c0001223646c0001295cbcc000025e8bc000012c0abb800012bfaba00000259eb3c0000285ab94000026ccb7c0001202a054000025e6b5800002,
  0x600c00000124c498800002816ca800002856c8800002878c780000284cc3800002868c34000027f6c24000121482900001222c458000124b0960000124ea9d400012c08c1400002842c1000002d14c0800012c48c0400002,
  0x7240000144170e00001439704000014096fe0000142a6fa0000142c6ea000090a31460000925d4ba0000954f6e4000014286cc000014316bc000013f869c0000911022000009002c30d1c000124b296400012c4cd1400002,
  0x5ee000016167f200001303606000090a8150000012d55aa00009181302000016367f0000012fd5fa000094e47ee0000927e4fc0000140f7dc000014047ce000014077c2000014297ba0000140d7a80000142e7a600001411,
  0x13e0000926a4d40000926c4d800001401802000092654ca000091122240000141f804000092534a6000016b37fc000016a87f6000012d25a400009349692000012d45a8000012fa5f4000012fb5f6000012ec5d8000012f7,
  0x8af95f00000841082000048b3967000009d1ba30000098a314000008fa9f5000048f81f00000488c919000048530a60000488a1140000493827000004930a610000493ca790000480138a714000090a01400000909f,
  0xd4e2cef987b002b1dd65a72d6aeeac2ed00000976802000009a09e0000008f01bc000008de0f80000487c0120000080e81d00000843887000008b716e000049b4368000008dc9b900000a64403000049d93b200000900200,
  0x90cd040001a87e8902113602855422833292211a260dc7a77cf91eb8aabb4005e6bcab200a5d0b9e4729d547166b173e539b4089176da857369d46d3154aaaad3224001740585e6bcab22e791ca8f9f343d3a58ab02e5c3f,
  0x5becb000de54481094ec3f0f60515fde6590ae6aa56354aaa9bb5a6b496714519fa8f518c69235da8a4fe20f4ae9a63c8420008902101a07e1140e81487efe08398110e8311896c7fcd3cd7bac0006bcef9af0007f10fa0f,
  0x7e891d636cc3e04f07ae95d43b17b2d202d81c20b8870c10aa38b3cf8066da0c2b40258d3a194e267d07a668fe06400042bcb79891aedb776e5420420000688f845758db009ae95d40fc0ee1fc1e3b1692f602d81c20b88,
  0x542a7c585cdacca3952d26524486a1ac658165859800bc406414e5fa8c3b6a8d5000206956042b21ab95751b0340015da85b76108005e20320a72fd461db5400a0016ec771475946d2aed4ed63034002f35e503447c0e845,
  0xbc40a598e5fa8c3b40d0b3a38a7e8d99db20abed32a154b7340d000bc406414e5fa8c2ce8e0941db542a8b246630fd42dbb50edd89199d000675c084506648c0001abc406414e5fa8c3b6a833187e1ec0a2a955c7729551b,
  0x1100000d0190290fef11d45422c08e5f25177796d5dd54a2cd92b2957a48eb2d8753ca82a2d195182cc000145420685828bbbaa956d5de032752f911c0030fef1566128a7c91d65b76af15f545aa8a314ed441660000c814,
  0x44820db1a2400005059819bc567d54da254ac200d43f0f6ae2da0015597373766ccd478e97a89aad0d84426b33aa6ac2aa0ac6afd175445aee10f2b0a6848900057bb0ea80ce80087e1ef3766ccd478c0d0190282216baf1,
  0xcd478ea2308a5f55d4d2bf03422117585b0ca82b1a575aee10f2b0a68495c000b303378acfaa944962c00da255805152dcd03420db1a5700000459819bc567d54da255805152dcdcdcc200d43f0f6ae2da66ccd478e97c36,
  0x6da80043355620205900b26dcce84e2ed500fe70a09bcae5689693a6c5aadc638940e3301b3669c05d41b000bc4064340841d806853b34c256046d15a666bb400001166066f159f5536895643f0f6892c581454b7373766c,
  0x198e81d40461860000d0b303378acfaa96110fc3da24b16006d12ac028a96e6e6ecd99a8f1d2f5ae210761615f6100dba79c1b83b0833514ebeb0919b4af6eea2291a8b55d4d2866f555901b0a17d615a124a0d0125b0222,
  0x6869752e1d202a7c8efa605d2ba9b7b426d8a01fcaec0861600b0525f00b5141fc21195dc03175b38bd2689c4607404531860ecea6716d248d60618467403022021c9d90d448836001834230327bf374b326d9a8118000c3,
  0x177048550bec46b501b00044895eddc3f0f62cc0cde2b3eaa6c5801b44ab00a2a5b9b9bb3666a3c6c2297d44523516aba9a57f68c0d19b5ae21053961c1b848761b75f4bed9aa790800dad7d63516cfd505ab17d616bc203,
  0x506ac2f8d9d1108b8598000340661f87b028006f10b3b3eaa5845a2558a96e6e6e44962eabe6c5359a8f1d2f06c47c0e84507ed8cc6af64188c75bb5b1d8ff8feb4a5ba21da82db2e25b1752e35b06bc79586598820cc840,
  0x6d377aeeda6546a3aaed4453a30c000366ec0680cde2166ae2da0c32397c592a83166002f1019166ae2da59f552c201b3760350fc3d81457ea2acf59da5eada1b35c1115806180003378acfaa96100d9bb43f0f762eabd94,
  0x576a1ea20c300030ef10195716d00d0b33a881ea3436110a261f87b028afc1b376b4d5814d22eadb616ceaa055f5528ca8718600061de2032ae2da03664a771b488840e0000c8b33a80d9bb01a028006f10b0238a2d949dc,
  0x3d67c93ca7008631c0b26005a0558ea805d8e018bb6c1384218c3075b250efe347675330591620e3285870e52f45dcb244940e0000d01902978841b6340e0000c8b33a80d9bb01a0037895c207a8d0d861aa9b4b69157d8c,
  0x49a27118318286872763772005dd950c86fedf472a240010fc3da3248b2c50e0000357881b0193b8470599d4a8caa6d25a5186dd80a43f4de222ae29a40e66d6b88414e584f29c8c1b848761b75f4bed9aae95d4dbcfb63d,
  0x8a0fdb1af64188c5ad8ec7fc6bda82e34ae0001b207ab0066f12a987e1ec0a01a3b84715fd99b49694599d45ae2105396139080da1e0dc243b0dbafa5f78dce90154c07c8efa794ba31d74aea6dedb17602d4507f1c0317,
  0x1d86dd7d2fb66a970e90154c0ac8f91df4f297463ae95d4dbda136c500fe57621c5f00b5141fc21195dc03175b29344e2301dc22a7631860e400a196d6541e86ac5c3c87900003640f5600d5e20327708e0b33a80521f91f,
  0x364157db7b2955c0cc3f0f6052f12bf111675170140000d8619e4b28064599d46ec0055da87a88004000c30322ccea0360350fc3d814bc4aa4ee5a5b4847157abfb3281eac5bb4ae66d6ba2410829cb0a036876df06e12,
  0xa38a2eef5dd546a3aaed2852a064000b0a3755b2fa8951777aeeaa351d642942b3028002f143f0f60640d036166750619e4b4d55eca001b216dd578145616745811cb3c8b94c28b07d46eab174a8aa200080006c792d30c3,
  0x46e0f821adb2deb80ef9eb9600f8000451340cc3d8003f2dcdabb382ae744f0ae19607ac1f00016154145adaaccae00d2a9b48abe94519b18a5559d6506c002d359e55eadaaed28acaa540d000161696ceaa9b4d6780a298,
  0x773424fd11000000ab7a76a0c0c8b006ca3943dddac6a2c90d1ca42aa6d207b07c210b08c41d8bedb02e95d47d9a102d4c0e018bb03500270638d563054ca1b2a06c000cdaf61d8cb978099c460ecb02704ba0b99b243,
  0x55ea629456556cacec80880004843dac63360f842161756313068ec36ebed9ab6c6c08a111ae95d47d9a1016086be016a60104c75c0317606a01fcaecbfc9344e24b1aa4218c3075b254efe33a248d6086088b4c50e0507b,
  0x2ade9da830322cd57aa93b970c1b07b5355641b000b4d691548b30000041b29ab00ade9da830322c03ddde5b577547550110aa6d22afa50b045987b0002cc22bab07c2cc000b36c60cc5980007c31055b6c166002d359e,
  0x6630c0004575666d7b0ec65cbc3119600d012417062368634d6bd00f6002a5d3455a0d800001160ade9da8306d6780ca8b581542e5a8e50e1eeb18190000055bd3b50606459aafbbd77547519a501ed60dc3b84ab40c800,
  0x24681c000b05619a4619e33a84729fdc8516b0eee9e400171ae3dc558c750000c33c62c16007bbbd776a855151847000664ccd9a0618000f630cfc884188db1b02283f887d74aea3ecd097c02d7008c124a4d9d81ec00363,
  0x55b819bd14ed419e4b7e2c2a828ebbab0295aa255d67ed2923448000581e45174874da9f3c80016d576aeaa7cf20000022c15b9e4a7606541a1c2476014d576a42a2c0c80016167d98aa951768aeeaa543800293dec,
  0x3c889145ddebbaa3a9bac1b9895ece2ad547696ced1952a05137a240009bc22bab07c9bc0026f03a0fc1999f31a6b483b416d89bc0003e108311b63603f887d07ae95d47d9a12f805ae011f2304933a937800246a9696a57,
  0x70c2dd3b2ed0019a4619d45aebb40e83f06667cc69ad20ed05b62d7000b5f348c33a856c420c46d8d80fe21f41eba5751f6684be016b8047c8c124cea5da003348c33a8115d595b5ae00000ab703379ef42c81614eedfa83,
  0x807f10fae95d47d9a10160869831b82d104c7581aec700c5cd88dc210271182495b2c604515c6748d86f90f49d370c99a54e92813a000cd230cea11f03a0fc1998d10841c7636c5a404cfe2e95d40596fe07658a092ab88,
  0x5122b0cd230cf1a0756e066f45e7160a2eef2dabbab0ee453c51ca3299aad5460dad2ad74e8115d583eabb5514fa86aca064000015619a4619e35874f1475c83a8add7699b3f2210b08c41d86dd7db356d8d813825d,
  0x322c15bd4ca74a0f2fd5051ca1eeeac03a9a9d582c54e848eccaa2b4d4714c565a36ad957d90648002cfd305449d0002c0b32a8ad351c53042e8dab655f64112000160891586693a830cf1819aa15469fac0bbd77546019,
  0x66adb1b02e95d473cfb34202c10c338524c18dc16e3d5bec7581aec70077cd89081388c1edad92ea229f94b73b2ca4000457560f844000bbaa396d5deb4ca8e8cd2852c06acea95028050005a655b70c4456603406800001,
  0x5bec7581bf95d8e018b9df36231c8409c7b70cd6cb18326384e09438a4eb42aa6f00047c0e83f066634d688420e3b1b62d20267f10fae95d40596fe076589dd4147a710e192a277000220cd9f91085846260dc243b0dbafb,
  0x31a67d1a8c772a2d9fcaec67c3ac002c84ee0cdf3277000b20fcbc34ee00000a8e56ea8e8cd2858372937da555b70d4a8884ee66cfcb291085846260d1d86dd7db356d8d80201fc5d2ba8e79f6684058218670a498016e3d,
  0x5e188cb004905c188c69ad7a23ac00001160c9145ddd5b57795b819bd2a380a0eb560b0e9e014000005472b7bd371137da4b38b069bac8b869dc22bab11066d7b1f7202dcc758ec572cb978555c46a5cb051b092158171b9,
  0x1d2415f44ec050ca4000db2b88d93b8001d98493ba4e4de36d378000023b0c999c34ac124f0a04ee00000de849d148498109d89bc0000156f7a0d88671d8a182f3e334a62927452150041dd18a00075022bab336bd87632e,
  0xa76ac1619d4a4f7229e28ca660d875aed3367e442161189848761b75f6cd5b63604e0974201fc43eba5751cf3ecd080b0430ce9831b82d5be2098eb03500bb1c0317362271182496309bc6fa77bd0ca63223612605000001,
  0x32000008b056e0640a664bd8ac2e2257516b0290e9bb96a600a000b00b6abb575526a62e5a570000055b8143c6a0f34d3b56005000001160c9145ddd56e05103a57560a3a9d814000004583245177756d5de56e066f4814,
  0xa7d4f5876a00016453758367151aada33676afa956940029da8eb8973160d37a50a95518b3bcf7a164329000004582b7b01992f62b04dea2ebb257b88a68f25e864800332580a43a6c0cdc4534792f426f000a4d4c5cb,
  0x4425c59bb975b1218869fc598bf45e0b618b079bb00053161d50297a3386951d9c6ec001b35e8b86bfac3d6656d59550297a3386951d9c6cc001b32feb0f5995ed655418c28ce1a3b8d98005e7b7ed42c3565526af6b3366,
  0x7ca831ad8137fcdb1fab81000bd8762f065c66f1196005ccd91e83b4ca264fcb736aece2899573a27b170cb23ccddc00376b0d5955b56652772960d2854aa8eafd99b4cbd573af63f20c07601d07e8316e88731a67ccb212,
  0x4c18dc169fc43ec75403f95d8e018b8db2117f84e230492b658c08a2b8ce8923582193b4203fd86e4a408bc77400008f81d08a0fcc69ad702210838ec6d8b48099fc43eba575016c0e105c43864ec9523d3840000fc2291f
]
private def chunks0R_5 : List Nat := [
  0x652d9af4b76b8772da52a5a5ae10cdba05ec3b1972f013388c1d9604ca9c01733647a90dbb8435b65bd701eb3cd2c9b3000002e10cdab7bd2b2145884398584761b7c7abed9a91d3a40559a2fa5d2ba9b79f66d805821867,
  0x5f6cd4f59e64ca9c08e9d202abe974aea6de7d9b601608698016b1d9a2a01c016d138c1dd0000336bd87632e5e02671183b2c09953802e66c8f521b77086b6cb7ae03d679a593770000055bd3b5060505828bbbcb6aeea8e,
  0x3604872f85400e07c104d2168694d1bac581710c009a1ab79d728db040002e5d9658ceb0000841d8b4a409f801504c5a8b473a2d0000841d8b4b09449d52240bd4a090227c1a80a7320d40019b6ee210e6161c1a3b0dbe3d,
  0x9030f4d29a3194321728b40000055bab0a76a0d3a55050ee81c0884c2423cbb81d08a41db60131d8b49748165bebe88fb2c5d40ff038417102cb520f824a9c8e7ad8112ce44db13c1ad30f31ebaa2cac57e5731ce193d223,
  0x7f81c20b88165a907c1254e473d6c08967226d89e0d698798f5d516562bf2b98e70c9e825223c246c09f94924358f2f8146480d4bb88f16807c103ac5817129589a4d379e8db5003e000008841d8b49582b772aec05a80a,
  0x56e08224a3f48345810000002210762d2c24ac15ba3b2ee23e8b0912f68fd230248412a67c3cc16a6940505473a0800000156eac29da836cd541438b051d7753a3a003a115c09076d804c420ec5a4ba40b2df5f447d962ea,
  0xaa0a3aee9214e8a1ea8ba023e0742283f2924fdc09b010841f06e121d8db169013446ba5751cf02c1296fe075f4cb0208af7118f995e571643e0c727224ab6044b4c6727acf301f1469a93602047ac840f800002213092b0,
  0x75e0700e000002ac1920b056e47c0e84507e5249fb8136021083e0dc243b1b62d202688d74aea39e0596fe075f4cb020b8870c2c87c27a4e44956c0896987acf33218920d51fa414d49b28b020000005580b056f4ed41b66,
  0x3364859208439858706e121d86df1eafb66a9953811d3a4054f59e65f4ba57536f3ecdb2590160869831b82d47e9058ea805d8e008409c496b65839d02dad200e4b322d12a3993d03800021d633ba7ba64cd42204681e448,
  0x3360717b0ec65cbc04ce2307658132a7005ccd921824086b6cb7ae03d679a5901c000bd8762f065c66f1196005ccd92183b4e0264fcb736aece0ab9d13ceb86591eb04800000ab75614ed41b66aa0a3aeea87ac62c13a020,
  0x36e5df1eafb66a474e92fa5d2ba8e79f602c10c2c04b4c00b58ea80700c5cc709c79cf3d8c2aebd37106d95c581a8b413ee3dc000cdaf61d8cb97862347a5819b02e06a000008b0560d995bd3b507541475dd4e8a1eb1820,
  0x8a0fca493f7026c042107c1b848761776d88f447ad202688f1eae95d47acf30160b012d6fe07760be9960410142bdc438665795c5927a31c9c9ca8b416a28e1e81c0000055bd3b5069d2a8d50cbe66c1a884398587090ec,
  0x5cd61e958194d400000ab75614ed41b66aa0a3aeea87cbe0505801c03e91ad2d9d5448929581c000ab6f4de75fcc312300055e15de70b400169ad22a203e000008b0560d995bd3b507541475dd4e8a1ea881f0387b88f81d,
  0x6487b88f81d08a0fdc09b032c21083e121d85ddb608f5a404d11a055d2ba80b0580a2b7f03b9865923d3389f4251f1338006188b986000b894ad573b0000c6a8dd2ab0ea554e29f5317019080024207d235a5b3b57d8d2a2,
  0x4ce080cdbc35ec3b1972f013388c1d9604ca9c01702466c10d21adb2deb80f31eb96499c0019b108730b08ec36f8f59a91d3a4ba5751cf02c10c2585163a638cbbca786000008b0242addd82c0544eb2e5a9858b4ed41a74,
  0x65810457b2bcae65cc73c803800000aa056eac29d820336f0d7b0ec65cbc04ce2307658132a7005c0919b043486b6cb7ae03cc7ae593cc0000055bab07602c1605cb58a4869da834e9546a865f5315955e2b6ac9645513ac,
  0x65795ccb98e7907b8000015602c15bd3b506d9aa828ebba4853a287ac75472f8140389a990a46760b02dfdcb5ccc32f4a67b0f471513ac7987b88f81d08a0fdc088420f848761776d8b4809ae95d4058258580a2b7f03afa,
  0xa26425031127151ac7e9459bf1b9191ee0000055bab0a76a1c581ee040f31d00200007b9c08353dc00000aa0242ade9d884787848763f82ee47c0e84507e2696936cb8804d602e95d4eb00b04b0b01456fe075f4cb0208af,
  0xa37470c71b832ebe8639bf9c28487cb6e68f264f7000a37471c54989329a4df800336ac17b1f93ee3b1b9b2ec1ebc30f899c460ecb027005c6e59b23548631cf70435b65bd832e02127ae5e9bf9e884e7b31e12224400357,
  0x40081981a807f231c6ae57592638dc2f7bfc6fd8e30f3e094844b55620204a2320654db8730ff21522e821fa37e0019a9973706397daa0a37470639ee37ec82708b21f3261a39bf000fc46b8da2ac569c9a06000cd57daa0,
  0x96ba98e85131c65de5891000005922b75614ed41b66aa0a1d475631617753a12103970d63014b0f4732faa0a37546f42a204007d578911086dd3860dc1d8407616166abef0919bb32b02e22e93a4d8032868614861b6a43,
  0x1add6ead81e4bd9adac615588c16ad462c430a995d286b346e8d58146fc0000156eac29da836cd97ea828e50f58c0a58754146c585ddaa29d00e5e8a38a881001f55e486e1ac664866c488842c23b0dbb3537e058ec043,
  0xc46580170650d06c0da1fa7f2bb19f1fa00035c6d39f3f40008f81d08a0fc4d20c462d6f5baf668cb77078872e387cb62d85c5881c18f2c42c0711345c4a2a45db8537eba96e3262dc04c78e235fa0a9b3aca6aebc9741ee,
  0x36e5dc47af62c2cd509ae95d40582184b0a2c74c7197796244000013f43b17b16166abef06e0ec21848cd9213a4761b00650d0db500206606a01fcaf71ab95d64b2232f7f87330e6382e8ad3ee426000cdb2e108bc17b1f7,
  0x606a01fcaec700c5d7e09c4968e111a05210c6183cf35b25b44490c3a0d219d3585dc84c00001560adc0e5c3bd02c29da836cd541475dd2429d143d63aa397c0a324b0f471502a2a360800fd99581710f719b1227eb090ec,
  0x6cd97ea855151ca1eeed634e84840e5e8b86245175c4158b014c565a36ad55b267040abec83ac544070000b0aab644102a20400000fd9955ea8ac826700066d74aea3ea10db20ec5ec585b79f66840597db354c18dc16b1d,
  0x5f6cd71e91d3a40559a2fa5d2ba8e7b6f3ecdb0218164c00b58ea805d8e018b908138b658c3073a05b5a426753c4e45ed4b080d38c518a001496b2a864ce002e4dc8582244001d4516b029f8200000040a0b056eac29da83,
  0x314a8d56d19b4aa596bd9d52b46eb2ab351364135000b4d6916b98a0015febf29f038001920b0028073349d43c749c105de5b57744898aaa14f1b32c302800000ab751ca328ed24a9554952b846ee66dd00842c2730761b7,
  0x3367e4420c42c23b0dbb6c6c0bed9aae95d47d9a10430a40583326005ac7581a807f2bb1c03173623708409c1dcf718c1931c2571e9bc11a653b4d0d300146eb2a86513641700000039a4f18913a8add60d3d5195403dde7,
  0xa78a32a88eb1a647c0e83f066bb48398d1094f9b60ec0267f1692e95d405b03adf082cb1c43864a89e05b8d30000040a2b7bb2b6aec01c6499a4f1dddbc281d3553c519544489d423979cc52adb4ab5d51ae053f57475d3d,
  0x56f4ed41a8caa23ad4383eaa8a8e9712316769ad25bf2b64700000156e47c0e84507e0cc83b6331a211b65bf1d804cfe2d25d2ba80b607082e21c32544ec2dc758000020515bdd95b57600e5ddbc2c93349d412278d03a6a,
  0x66a9c12eae95d473cfb34208605833260c6e0b71ee9163ac0d402ec7007acef9b11b84204e2305b2c1ce808a2dace9a44cd162148a73f27b61f4c9bd3238000008ecc25786ecaa053ef70c99757a74243ea5099853800001,
  0x2c1497c06605ac0d402ec5bec75c03171b8420d889c460b658c3073a0229a433a5dc539f93db0fa64de987d0000055b8d35614ed41ddd0297854655150f7656d5d8038c90580eb336470423ab188587068ec36edb1b02fb,
  0x606a017631d3d677c8407d3ec0b58c96d138c1c3e80003a0fc19907108db0760135a4ba575016c0e538000016700515bdd95b57600e32411034d5853b507546eede116066c1f0841885847636c6c0bed9aae95d473da115f,
  0x62676cc13066803b8b630b0fa00000a584bef6cc9991936960002a032ef6d038003360f8420c436ed8021ae93140000081456f7656d5d8038c904414e3360f8420c42c3834761b76d8d817db354e097574aea68457c0b63d,
  0x2adc69ab0a76a0eee814bc2a32a8dd95b57600e3241101f4c511f03a0fc1990731a211b660d1d804d692e95d473c0b0520cc1056fb8870d8f995afa658951408af1643e32ba72d48494d8ad840e96044b4c67277c4dcc2,
  0x4b004d2c000108fe06226a000210762d25d20597560d756db16f9fc41ebe92c11f4e0974219613ecd098eafb66a0b71e95f7007acefa801393358396d4b0000420ec668eacdbbfb658538c699f504955c43868f29992c000,
  0xb983acad8c4108eadb636043e7f107ae95d47d9a12f805ae011824947d3a88e000002adc69ab0a76a0c0a5d95b57600e5ddbc2c9146287aa24703ed5454746a97123b3d6915731a4b01f40025820211419a58000ead3536c,
  0x3c6a0f34d3b5601f400001028c915bdd9bc2b6aeedd803834d5853b5061f48e01a2474b6d1aa3034002cf5a6547466942c1b8406acea95acaacd5b5900340015711cb3f6949191c0000055bd3b50754154de7b7eb229bac1,
  0x4b00029d3b0a36c694fd87448002ec5c319ab16bed2b52ea9e8d91c000a2c69dd8b87a1162d2b1a60000fa8b1a77a6e22adb4b6768daa2531470698001a6a89575a51a60014598003f4ae8e22453f75e8daad1a600000ab7,
  0x63a638cbbcb5d0002c2d8653cb8000530b4ca856b80003577ef057a5c81b549d1c50600090ac0b96b152c57e03400000ab7160c900a01a5161f410274cbf5415853b242a1c69923238891605cb4b0b16bf014000a5d4c587,
  0x2440000a0831083b16928751d58ec3a9e5d047c0e84507e41db60135d2ba8e781609614703adf5f4cb057922caeba0000841d8110cb98e7944880012210620c000841d8b4943a8eac6050f296136eba57533502c12c21851,
  0x55bd3baa0a1ea8e5f02889141a8eac6c85232d70daabaf4ae010621174019acaaf2aaaed7f0054f2b42614ba000014106a1d475636d8488f281308abb4000841d8b4974aea39e058258515bebe89165763a2bc21b2c,
  0x9cf547497f78c5a62682704e0017728751d58d502ed5da0000a0831083b1772d25d20596fafa6deba9b660d2c26dcfb3425f6cd53ca700860b71ea6063ae00f59f25002726a3072dac3000014106211fc0153cad09852ee,
  0xb882b14c293acb7295ad6404e7940984504e00000aee02820c420ec5a584b0687daa0a395bde850f5472fae95d473c0b04b5becd17d30c23e0fcaa94965981c57a82caee2195b3031c3e1391255b0225a63393d67c90ebca,
  0x5808b80000104eade9d87daa0a1f2fd3aa56471d852f24634cee5d423800000d2ba74adef45d8662aa553923b4a470000010fb97d5bae804ea0c8e5cc04e00000ab70faba2e1de8aa35432fd3b02820d7736c5db61ec2a2e,
  0x10621306af1688554a4936c7a7acef9f28aa34c0001404e34c418845e2d13069552924db1e9eb3be7ca2a82700009c3ee5f23834eefde00dab169852a246a9ad30d300000413ab7a761f6a8287cbe9d0699231a6002dfdd4,
  0x28a3841aee5da34ec3d85506a4c0cdbf5fd7a6ea84e3cac3027000590210762d26d847c0e84507e04ccb2e95d473c0b04b5bf81d7d32c0822bd95e5731cf28271b57aa1380053a448a6af428300069d38a198fa47000014,
  0x4cd29590800002add575e8bb0cc554aa62476918d000506ba18729f5e2ba0005e8b86ae1ae2b661c00076abdb7f5b558af1001732958cd55ca7e8dae8000a6af45bf53eaf549d56760a0c0000104eade9d87daa0a1ea8e5f,
  0x63ae018b8d61b86384e3cb63064cae2e57dc39d90800002adc1384ebb21f72fde1a7754143d515196bd7451cafec6a97923b4aaa6dfd2aac62208f81d07e0cc8394e35a67c4236c1d804d692e95d405820adf710e1996278,
  0x63ae018b8dc1aa6384e3cb63064cae3a364200000ab704e13aec87dcbf7869dd5050f545465af5d1472bfb1aa5e48ed2aa9b7f7a2f3d2aac6c84cd83e314310b08841d8d817db355d2ba8fb3424c0058258521040b581aec,
  0x90e09c0003f03a4bc773aa61676cb634064800000b21b981f69fab704e13aece5fbc34eea8287aa2a32d7ae8a395fd8d52f24769554de8bcf4aab199b07c628621611083b1b02fb66aba5751f66849800b04b0a40b581a80,
  0xbc2a32d7d635d15fe8e0886354bc91da564247c0e83f0664d88394e33e211b660d1d804d07ad25d2ba8e781609614820adf7118f995afa6582bc590f8cae9cb5212531cb6044b4c67277c4db13304c91831db7d4ea8ea8f5,
  0x8e01029256ac73a543847000eb9f484708e0000091f08a0cc83b6c026ba4a72ea082e1813b884a87f00e83f31a34c3eab723d765b1de855c13acfda5246ba00019f41e99a3c84e0000055bd3b0fb97ea855150e09c275d9,
  0x23ecb05781d5d4105c40b2d48baf1f3065d03e092a7239eb6044b39136c4f06b4c3be7af2bb8604e951959fc07e6349b1491a6ade9d87d24767e93da3b44c2297e2f0b079c30454bb37847e3635471e6f40a150304c3788c,
  0x5f4cb0578b21f195d396a424ab6044b4c6727acef89b6266097406f24611ed10ee284c2e2a16c3ced0023800002ba06982756f69acf0ebbb2a2c305dfbc0b155352a0de00000845066210761075a4db009ae902cb7d7d14e,
  0xdebd8460ec0de000379f96e6bd8cdaf06c988c1d82e0866e5ab909118000cd8842c27600b0ec36eba8fb34266a10c16b1d62e3b83780023e0742283f2920cc9b10729c211b660d1d804d692e95d473c0b0415bee231f32b,
  0x21200000e0d3d66dd3861256edae582411d71509a1318e63f00000128e516398eb0007083ac131420017488c1089a9b008c000ba4249233361f57b0ec65cbc16d899c465bc781a105cce12ea6831acd9e6a3764608446000,
  0x4e0974219fc05a9831e8405f4c75c02805d87acefe2f13842183ad92da741a41093841d498cb01205e9cdc1a01450800084c245d446c2f73001098800003834f59b74e18483ed27b3eade649131f88d1190eb8a84d098c73,
  0x6114bc305e1546230379425ec0f87656365cbc1b2099c460ec173064e0974219b966c7b1abacf46e90cabae196077c460002476882399b04e2302c07d6114bed18844d4eacb09d802d837090ec36edb1751f6684b456fb35,
  0x2c2aa706e121d86ddb6360bcf7a2dfafb4ba7f107ae95d47d9a12f805a9831eb8062ec0d761df1388c11f3182b85091a2328e73a88008c000007069eb36e9c3092b76d72c2752412011cca100024611ccd8d304e1f6d1da2,
  0xea00000d27b3e66c0b08436e10d8e9fc2c23b19aafbc248d119100b476898462f0ea7002bd2f262100988004607f08f20f47d766752a9bcf7a2df95c2011cc8000000211c698270faadc91d9fa4e2308f0eabb2211353ab,
  0x5d47d8169611d8bed30280606d09c009c756db19a99b02c6dc21b1d60e2259d0b16b05b5761085b2741a4318c1b8f4ef9eb62ebe12ea70c2434c1387d56f67e93909262dae582411205e8805a3b458bc3a9c00aee6e0d00a,
  0x6d8cd4cd816086c75838896742c57c027460fe4379fc1a60515bcc92249847e4cc3a81f0b421f493282751931c28e4bbbd32130685d057015001ce9970a7444050001401ce64931000e6e0d00a212000008471089a9b02e9,
  0x2c10d8eb07112ce8592f804e8c0fe01401458cf141a99846530c9e9463850a2408913a91c80a0000044659eb4c2130960d08e9a9b0342c7a7acef9b74ba9c25817a1201d4989611d8becfb260500c0d74aea05ae004e3ab,
  0x60e2259d0b16b0be013a3062e7f0462b7b4d678051c01f63f0ea21f4933b106de9bce1ec0500011967842612c1a11d353606858f4f59df36e975384b02f42403a9312c23b17d9f64c0c0d74aea05ae004e280756db19a99b,
  0x9609040511ebb37842bdccb9497124de8200abad280a000335571dc1b9676f39531aa571f705700000442612c1a11d353606858f4f59df36e975384b0482ba5751f605a584762fb4c0a0181b80138eadb633533605821b1d,
  0x8e68e4a6c75196000b08841d8bec4e318c7a47aecde10af732e525c4937a0802aeb4a15c0000108e21135360684584762fb3ec98181ae95d40b5c009c6318371e9df3d6bb1403175f06dd2ea706d9849d588c1a609c3eab7,
  0x36e9c12ee3d3d677c3a931138cd4cd816086c75838896742c5ac01419772ece87b55b79c3a800bd0334558fc000004b08841d8bec6b09c630370659537dcca89e8cb0008c31e9fc10984ae525cb8432d0fa49ba857106cea,
  0x108d81a12e93ecbe17502d700c5cb08ec5f698181a805d9848052340af6783adc3bb03f162de10ea0000088c56e1f4138d308eead3536c108d81a12e93ecbe17502d700c5cb08ec5f698181a805d9848052340af67ad360d,
  0x3eefe57633e0ea0028cd5450e15c0000111811c698270faadc4226a756587090ec6d8d817dae95d47d9a12f805a981c0317606a017600a46815ed359e0eb76545ddfbc0b155359d0140000088c56e1f4138d308eead3536c,
  0x118000dcb5a6c27f85922cd68c7c3d8001d8211b9b2e69e5b35b3526a6270e8b6108e0002399b014bd8fc9f71d8dcd972f013388c1d96005c9c12e9b966c8d51ba430f6d3cb66b66a4d4c4e1d16c2028001eb3bf2c03d800,
  0x3d60ed381f96e783f0fcbb9646ed32a681d568d9c357420092780fd048000761e62caf3480000336084658cb00066c76623bc80ec4c8842deb6c21b740b079c6582489299489d9f0480007608406a5e5e68cb000ddc755a2,
  0x13388f0f8833f27dc3a83b2c00bb105f86e62d8249b931b88423b01c44d17129870f60b2f208c196090f31e72ca402cf8eab46c199e83800a5043a32382627c880f37ec0140007d1d866f11960092cb84202e31a32c46099,
  0x5ea0900059f61047aecaa955d7a03a00022027ce9049c1a180205d9afebfaf3de8ba8b802839471258894c597c21f01600023d766bfaa95cf79ef42e00480001c02100f3841080000290ccd80a04e1f40a2b71d8cbb07884,
  0x5ee3632bba63166e31786b7a6f60c986b0000043057fbb2bfadfde8bceb8149dcc0a17517b1615f610042360092cd4cd82c9be3d8460b9178fe72be2f35cf217299305800000af6108e51c49933224a572be11a423000024,
  0xa761f40a24300abd842161685837071b75f6cd4249e53b0d80e96104e17e10c36d398802cfd270421d297860081766f0d7f5fd79ef45d45c0b21a80dc038142ab2c75136bd43d370480b035bf1cba014000015ec211403f9,
  0x20b12199b028add7b0833f27dc3a8ecc477e1b98b665c2641d96005c1ed3804931a11c659eb03d5fd4586023d77ef01b6a54c21329e69640780001e2ece500f000337849970845ed88cb002e66c0b00000133602813ab7,
  0x48666c0502756f4ec3e81400a2340f0842c2d0b068ecc1c6dcbaafb66a124f29d86c074b08270bf0861b69cc042802cf874a5e180205d9bc35fd7f5e7bd1751702c8038a7c6e050048b1eab3945136bd4386b7e397402800,
  0x5fc3f2f381c1b8b20ae2c72b03620801700066c050270fa01581aef03cbd8fcb001d8dcd7f817132e0d6e8050000058181456e210b0b421d8bed9a9e53a4beafc3f1c647303a52f0c1766bf8a7cbb79ef42e003c0000082c
]
private def chunks0R_6 : List Nat := [
  0x287028120005fcdeeabaa93b967d508210000040ab6cbf005ebfa8b0c047aefde036c36563958b874a9841e603d7a46e39226851c9ebe18a81c40b8005905706dc1003c0000ba8bba977ef057a5fcb9149dc402e002ecde1,
  0x56772d0fa499d41ac00308a3755935ab3aaf72d4986b000a3952d2d04800145d3b048086f3ac86a17454706b542a969682100157d57246b4c1ac002303f97a2e1afe49a8a0559531ab61e77ac652e9aeabaa9b3ea86af8b3,
  0x48d692d359c41e8f9635cb43e9267506b000a1d4730c17200000d9f118b8145ae93ecbe1b7ab7a761ad8628e0494b6afb4a48cc215255eb38b9eb2a945795bed62840d60017001953d61c46000b3e8c0fe06b0da83d1f565,
  0x43e92465aa104967d862b3acb6b54c284aae83d1f4ea1f8001635ca49287ece0cb530a56b005755f69507a3e9d432c00586abe50c633476553309907180232c0000156f4ec5cae93ecbe11836f3f80516408ca6e1ad50d5f,
  0x2adc0a07d04e02802af0614d18e936f1d84757d0156d8ba4379f65f0ba816b8062e58568a60500fe44e31866a66c0b1b7086c75838896742c5ac10cc1a7ac0b821b897a435dc31ac2b145a793e48c1761fc4e14ed635ca,
  0x66a66c0b04363ac1c44b3a162d6086021b894ec5c8fca784029bde90d62b2e1aec2108c0fe59f12c83d1f0fdb95a092c2e6acab9d5b5875375bc2f4ea3ff3a11a01b8e63ac9a3bf2120011fa472ce4000021f4933a87e800,
  0xb863f29bd28a78aa880109543672d255eb4c54d07a3e9d51bcff93e9d11cd1a02100000402b0a5e1837091b73a4ba5a31f65d40b5c001456e1f41380a3d6dbcb0ad11d84757d06f62e981403f9138c600b9f24f2055b62f8,
  0xaaca9035800002ade9d8055e0c28e907d04e02b06b463d6dbcb0ad11d84757d2e90de7d97502d62e981403f97002718c0171726dc0a2793e4055b633533605821b1d60e2259d0b16b04317c2305d87f309021bd371035de8,
  0x59025884dc35434a06b0cb282002f4de7d328a276131000aa84b5a6542424005bfb97729632585cd4de940fc0d6401508966117a68dd565fca26b306b00169aafaaf200002cfd995423f0002a95cf7a6c3d66536adabdd65,
  0xd687d249311963f4a0942a6e40150824baa536f45c3156b18358005c0df14994d00169ab010055ea62ce90000083d1f0fd1fa0013cd3bb3ea86d2da455aabee1d281ac32c658000af68950d60527616c32a02840013cd3b,
  0x3f83b19aafa5a273d752e9336052cf2a104949e96b08c5ec302c52f0bc10058dc36f8a7eab2bd574f7e9b9a30c6f805880000367ee25cc162d60842e90deb18a98d5a6eff04b13021f79f4cd0c4507a4540b10008c0fe53b,
  0x60ec6044b3a02e7c85c8210d7732e20b1196401635372834a087805000b9aafda552eb9ec3941000aad57de816643c005c3b3aab880000542092cfaa9bcf7a1642e06a0abae8ae7aad9f55e8cb0000055bdc4b994ec5ca30,
  0x2d81c20b8870c9502759f1f8a86d2817b882dd3b021000d8d575e802e0000080a04eade9d87d02866c02af0615834761b768c7488e8153d69c0b0ae95d4dbcfb2d15f4db19a86f02c10c16af84c0c75c0317500fe57609c,
  0x12c07115ad336404c3a0000020741f98d08a47d5b821bf047aecd7f5fd79ef42e055cd40cb51b1c0bd9c08306b68307659f5ba21ccf8252d8755cbad30d60000081d07e6342291f028adc41aee108db0761fc026b4974aea,
  0x2d81c20b8870c95058b63bb371145ddfbc0b905ba760e80012a1fc31b79ef45d45c0a2ebf99640a97a3c0b10000055bdf80d60741f98d08a47d7b381060d6d062311d81d297add10e180b61d5bb3786bfad804abfaf3de8,
  0x710e18590f84a89c892ad8112d30f91eb43a32ee259e6c779ef42e06f82dc0280016372ee52e64b02deb0557542ad98455619600102a5e8f02dc000b74ec2c40000103a0fcc684523eadc3a08420e3b1b62d23f804d74aea,
  0x2d81c20b8870c95058dc9b90b195a53e01558d4a02752c02800585b0e38013800582b0ef08600140000087d028adc1380a00a47c0e84507e524c686b0e820d77155108db3068ec3f804d692e95d473c0b2dfc0ebe996041,
  0xaff5814586dbc0028000743a81ad4986b001726e42c60e8002c32e65317243580008a830e7ad821ab308fb5b03a0fcc6860081766bf8255a77a14d585b0c2f4cca0882409c00045026ba9749fc03a0fcc691f3a83b17b2d2,
  0xc42d3d6c30121ae0c8662268b894548bb15ae15c42f263a2b820aca0140000083f08a0748f87d00aac29381456e7f009ae95d473c0508410eb7441b81066d6d0616c2e2b6086acc1762a81782d5a8c58862cd04f4f83a06b,
  0xc1f87c8c902a0227d2eb822820000a07c124299b40cb0007dcfcb735ec3b0cdaf0c46580171b946acb83d89c176430aeb5959e4905934b04e0008f81d08a0fc0536c7f041f078875ec0c1062315fa0a9b3b71c405b16e9d5,
  0xbb2719c3902392e489a1478aa77c38be119600145860bc14f83a2c528400000af61d8bc01609933788c1d96005c7e4fbb733728d4238cb4e183f0f8141061f402ab0a4eadc8220142a82ca0b921942e860c382820017b0ec,
  0x6e52c07b16629ae4a2c8e92d0f4c7b0001d04648148129a000008ec2823a1eebd332652400001724f849a1410000040519b00aac03e81456ebd8419f93ee1d476373c1ebc30f82c13388c1d96005c6e51a8473d632ca0942,
  0x138c60ab8e8232561e9dd83266940e4a04ba3d80000156e050050cb1083d9b034261455f069eb1d8e487493428ef4e2a9682ae003069df0e2524ab8000020286588436e9c076612c1a0515b8151888618524329227c46871,
  0x4bad1e41d7f39840835b0a6d8d829f11d6de7d8203343f89820abf65d837cab80000384b069692fe64cd2cb6940964ab8000021f402ab02857855bdd901432c421b74e03b0b0afb0283d9b02e95d47d9a126005ac0dc0317,
  0xc2424b0687c0146dd382b796890521c7596c51cef4552f2000b2ca02ec0030960d2cc5ea5a16700184b069752c52c4b280000232c4200a36e9c00a60d1ec1f30909214c3a0ab87d00aac29393b17e508761615f627d2c910,
  0x1242985f9672ae594bb19a93c988bcccc96877920cb617e000009ea0f12da12a413205e4000010283d8530cb1098484960d0f80283e80556149d5ba5922055cbc9ea3d72da2fa3448251c9ec6547655c0000102829865884,
  0x1278344000a36e9c25b17d2ed330f596661509da11931c2d82418c4204f84810001962107660d014589ee9df4d4c29b03422ec000008a8c2424f068800f824a5b157000004050cb1086dd38612c1a1f402ab0a4e0507b07c,
  0x60e228e533a6b049081000002050658842ae2e8051b74e01f402ab0a4e5e664912d53280e18e58925e400001174328050cb1086df0960d0fa015585273d6599854272ebaa5919122f2000008141962105f95717432854612,
  0x3d659985427684385b03e11883100000117e2e8540cb1098484987d00aac0a15e11d8028b0b355f66df0699ba4e050ab9022d0788bb179473398e4b6c6c0ba57536f3ecd08218164c00b58eb03500bb1c03172102716cb18,
  0x18917ce911d02aba57536f3ecd097d36c3f8be13002d1b8bb1c0317bb04204e2305b2c626e88a67449128b589de430620000023045d0ca26851c9ebff2ae000008ba1940286588436e9c30687d00aac2938142d0788bb4c9,
  0x1884412e902614731a393b7c317c3e0bf000210761615f67488eae95d47d9a12fa4c00b46e280700c5eec09c1b0c61f09582040000087d00aac2938bf2ae2a065884c2424f0688056e50aec8ec0145857d8142042988ca61,
  0x38000008bf56e1f402ab0285764658841d8028b0afb188db1b036f3ec8a1305e7bd0c0d400db1880000087d00aac2938c11743290c2014170e0620000021f402ab02857855bdd901432c421b7c1b49c0a0bf1002e860957,
  0x140000080a196210dba70c258340a2b717e3107b07c124298b381c6c07490c1cb20917ca681c0000040a0c41ec29865884c1a1f03e80556050af0ab7bb2028dba701d85857d9f6684981853035007ac6c5d803877d2eccc,
  0x630c1dac9d039c384ae16d249359db69a6b03cc73917023a841f0000d75fc5f800580b16f007c0000155807d01597e9f551aa149c0a0d35421ae8ed875da0700007d00aac29381401432c0e0d33caa868e8b9a78ad161b0c,
  0xa4e2fc91de163569554de8bceb22a853450f5454657b110a5ab32b13360f8c50844d4587068ec36edb1b02fb66a9c10fae95d47d9a115f0de058258521040b585303500fe57631d700c5cf58d61b90f88418e1388ad6cbcb,
  0xa4e02b2fd3e0387529f87c17e48ea8551bc2a315bdd9a395ed8d088b4a0f88f81d07e0cca719f35a210838ec6d8b4809a1f41eba575016082b7dc43866589e13348006600000ab70154700e0055607503ed3fcbf4f83e5d9,
  0x527a6e905bfb94a69635e901420d770fc108381b036f172b9e9bd2821207000060bb20280000156e1f402ab03a949c0565faa15469fd3e0381f2ecde15182fc9183353146d8d535b4ca1d535afacaad8028000021f402ab0,
  0x210761615f66dccdac65d2ba8fb3420de10c0b6914c00b57d2807f2e018b8d5138c60ae153d340f80000156e01732666cd19a55853b50f6000a0835dca38420e06c0c3019800002adc02e64ccd9a334ab0a776000a019,
  0x402e64ccd9a334ab056e072e25805357a14fe9b3362217b0ec65cbc31196005c1242818d32cf244400000201732666cd19a5582b7039712c029abd0a7f4dde7b994604203e3a4c28e659e55d6943e888000b9d7a87d,
  0x1dedbc55800584a369b8bf000182f0d66513596ab28f588a9a9488800000402e64ccd9a334ab0a316015b81cb88a6af429fd374804411f03a1141f8e06b7adcc69965ece05060ecb3c21d6eaae2d875412da55a6e5ccf81c,
  0x1889ad48557aca084f296136eba57536f3ecd09688b966a1bc218163f898016b0a0814dd8eb03500fe57638062e7ad598c78664204e2d9630c1ce09432dafea2d128188002b35d55122feb28c4000210765826d897055b63,
  0x70c2c6dfb63bd37554d8ef0000040a08356e01732666cd19a55853b3ca2e469800a6f4a14d90fbd232c0000102807002e64a4360ec22a0a40220418841d8b4b06aee6d946150ab7ccd9a334ab0a7770ace29b55eab6f40ab,
  0xb4600e664a4360ec22a0a4022150ab718832d630c40000040a01c00b99290d83b08a8290088106210762d25dcdb28c2a156f99b346695614ed470d323e0742283f04204cfe18db3d55d74aea4d60596fe076581052ab88,
  0xb07612b32a05135584400000201732666cd19a558518028adc0e583a436115052011020d772a16d83bc625a5aaca26ab8213caba57536f3ecd08fe2f805ae01180f358d4dd4dde9bceaa40e000b997287e8f300000477814,
  0x3367e4fb8275e188d7782c13290c1d82e08e7acf32704cb2c87780000b461748c45ece04763641880017481400b46150e64cbe182f0aea0cc144e7ac7b00210701cc1d866cb09b76140599a84323ac75039b11880033265f,
  0xcbe1800508853ea6aab5e7ba99e144abc5914dd48a87a3f6bc7b0c4aa85d2c8902b1a1f57abe51880033b6772040000281ca559932f814a3199b3466956167550860111600778841c0730e930a1ec00002d185ece041a8ec,
  0x560adc0e5c3a3160174aea1ec210701cc1d8584fb06f5f698016b03500fe5c03171b02718c15803c410002e900b4617b3811d8d907b00000201732666cd19a55801cb96adee1d800299ab3666fce394b29d3ba31676952a1,
  0x21e0007790f08a41c09b6c1de0007788400b460e61d261443c0000100b99333668cd2ac15b81cb86ab6aaa9ea41a6ee5d18b00a4c19dc4bc2abacf591513594820ef108380e61d26140cc0000158e01732520d3799b34669,
  0x138c60ac01e066000008c400b99333668cd2ac15b81cb86ab6d30ef5d23d8420ec5a405964537a7612d7505102946150a9ed3772c8f81d07ee108398dc0f6696f8410b0be9963886562bc596574e465c6d8d8790670cd3d3,
  0xb08a8145d20acb785469581b00788c80000201732666cd19a5582b703970d64537188ab68c014aaaa7b4dd205160cec1d6651359546dd555d69950de11deba5750f61083b0879613ec73037afb4c00b581a807f2e018b8d8,
  0x1de3d8420ec5d4ba40a005a30a8732666cd19a5582b703970cb09f63981bd7da6005ac0d403f9700c5c4e119630464000011de05002d1854399333668cd2ac00e5cb56f70ec0293b88ec14fa8baca412f0904001992c1d21,
  0xa6e0ceea5d151c43c0000100b99333668cd2ac15b81cb86b229b8c455b4ec19da603e402ecdd551c0cc0000100b99333668cd2ac15b81cb860cd5e2c8a6e3128c014542412c1d21b08a8145d65bb37848caae21e0cc00001,
  0xccd9a334ab0a77462c0014106a8410de953560e90d846c632cf28b90420000081400b4615090f18999333668cd2ac00e5cb56f70ec02c855b4dc59da61a771010a93a420840000100b99333668cd2ac15b81cb874eef3ac8,
  0x54ca3c598ef5d2ba87b36f0a2211b18a7c243b0cd9613ec7317d0165f6be13002d1b8a01fcaec700c5c6c2fc21027126a304507f16cb189dc228ac33a7244907491b26af4e863c12fa944074e61720000090f188adc02e64,
  0xcd2ac00e5cb56f70e9dd8018843c108b95900ce9bddfbc0a1d63dab1a6ab94d2b8aae084005c4bb39554986daae34c0000104243c62005cc999b34669560adc0e5c3a316000a5e9baeab94d583a43612abaa057b482b2860,
  0x6620d772a1b3a2e54d583a436114a0ab106002c05e9b88ab549d9cb076114a0b9001992c0033b88a4ec1d21b08029505200660033258053560e90d84528a82e15200c0222f0d6655aaf694d6551e0cc0000100b99333668,
  0x280168c664ccd9a334ab0038086f38ab543752e1aad55c2e4822bd5796445c800cc960e90d84aaea5145aa057b4a6f0d20acaa3c5c800b9770ece8b955a402d30ab00000410805cc999b34669560072e5ab7b87462c0014,
  0xccd9a334ab003808441de71563bc7b0841d8ba974814a30a86e1ac8b974eec00b9a5597c30088bc2a4d4f8e0b99558b09f63981bd60abd5f698016daf080c0dfcb8062ea1c6e09ca3cc614a15ca3eff49808800000441ab7,
  0x6f23b08f81d08a0fc83ad231a659b61fc026ba575016c0e105c43864a82dc0e000bb37111701458c1f2e501400170ee583302800000ab702801732518ccd9a334ab003808441de7156a84445c4bb28b802800002adc02e64,
  0x6600000821551766f4a9ebb14e562d3a516072ef81c000bd8760213367e4fb8275e00d711aef0582652403b2c00b823a754ca7bcf34b30420017b0ecc1f87d9704507e5410623110e4fcc0bfe2d88f5a79e6d1e08400084,
  0xa2eefdae58ea12b1dbbb28af953d931100014c539a54ab6d301f0db7804180000346332580aceaa2f4dd9028a58a9583a3d4800e51f0674e94c539a54ab6aaa8557958eaa5b25480500028bbbf782d72c750958edda85,
  0xa74a4d4c52a188a16b1d54518abef0ddf03e38000001cc947ac05b1b72a333ad73ca79bf29671188002f0a8cbab58d5d0b9000222f05b25176cef0a84b72afab1d54518b0551d29156000445b3bc2a1163dbab7358d5f088,
  0x5ec3b307e1f65c1141f9364188c4439817fc5b11bb4f48477c7b00000b59ec0664ccd9a334e6acd805070296bf2a7477a0ea40a82c2019b99679a6de1baab0470000cc960290e9ba7406477800cc9602c1d1e157a6f2fd51,
  0x3a1141f90731adb0fe0135d2ba80b607082e21c30b14a8410000841d8b1cb0a6e5f6c28e911d5d2ba8fb2fa0de980168d9500fe5c0317138c60ac01e21e0017b0ec65c3d8cd9f70eabc3118d42c00b82486235b80c82000,
  0x5ec3b17809905e76d83119001a9ee52c62460028e5c4bf3766f4d670f8b0149dc3bbf782d72c858eac6a4577b76a142959075a1608c80000359d4cdc4bf3766f4a0e51777ef02e41586da952ad54f68c820841d8b488791f,
  0x5d4be99633c0d981d4102f304e21c33121f04809a80021e1bd7b0ec5e0264179e760c4a000001acea66e25d95816b958dbb20947149e7bca9546f487cb86b22a4285b217e42c5dfbc0b1ebb852a7612e981197d24fc8786f,
  0x2764fc97bb42320008786f5ec3b17809905e7858313b00047c0e83f1ec4bc4201620f834761845be77d752fa658cf0366075040bcc138870cc487c12025e0002c04b25047c0e83f27e3d9da08402c41c97e0d1d86116f9e6,
  0x59152142d90a6177ef02c7aef4eefc84b0a41608c93621e1bc9413b5ecfa4762f01320bcedb0623200000d67533712ecac0b5cac6dd904a38a4f3de54aa37a43e5c359152142d90bf2162efde058f5dc2953b0974c09a919,
  0xa38a4f3de54aef54698285b204a08cae925e43d7b0ec5e0b6c4ce232de660c79a1076ce12ea653e125c8c80008a3d8099076d84bc002d23363b07b08425000000d67533712ecac0b5cac6dd904a38a4f3de54aa37a43e5c3,
  0xbb24d5496693a878ca165fa7f4f83e0e0000006b3a99bb37a6e21042461f1605c3bc16b9642b1a916ed5e1190daa9f2a52aaad9ed48a9e52748c9a80000359d4cdc4bb2b02d72b1b76412f487cb86b22a45dfbc0b1e9ddf9,
  0xbd8fb8751d8369972f0c4658017068368cc8a70006c6260a6800b67785425ba57b70c66ab6b9850800005cd278c9a93b0004d507142a7d6cc3a28456d6e89a8003a94ff2fd3e0f96cd58ab6b744d40000100b59c70299,
  0x5337e50714251647aea5dfbc16b8db2c757170e955bbaaec214d128aee534a708414e43cb0a6ec1a3b17d2fb614798ef8dc1b274974aea3ec14816b8062e2718c158b84e495913427b641d68582ae000008ec338669e9950,
  0x2516cedd9b650b70e9556355cec2c804f5ec260fb8751d83686a32e5e188cb002e0d0188da1ad73c13c00001a38a7d989285334ec4204f20e5e07601d07e4bcda1ad5d2ba80b607082b7dc4386658a053b4a909e00000d67,
  0xb98486d9ab156d6e89780000359d4caae7614716069c53f6cd788da0000d44212f3a49b9850980004a17b0f63f27dc138351d8bbd7802c1328df1183b2c00b92ea6508e798efcaf06a00000d675337e6ea5dfb5ccc5462b8,
  0x24655f2a67ccf7680b392fb865a06d52a2e96cef0abd5076caab28fa460a54f5e71b4001602a2a565d0001425165a0005d4b5d684b3800ace48cabe5faa1544b3de009e55c000012af97eb39235324bee1d2a1b459c002c6,
  0x2aeaa332583a3c2af4de5faa2a7e9ca98a565daf0db14c607d42da555f550ab80051958d42ab3b256cac9aa62ec00332580ace4bd07168a40a5ac1a9a53f7a0ab800cc960290e9b534a7ef412f00000470005acea649da92,
  0x3e2380000841d8b480b16136ecd421e9163a638dabd51b4000008051c036ac0664a305e6c1d1e2aea6aefdd45502af4de5faa2a7cbb5391560033217841d4814aaa0a736114f97900199290e9bcbea7d4ad392f000000d18,
  0x7008e12223e9e05e80001d08a0fc8399634e67db61f12f200000af61d8cbb07acbc3e1141f9594188c4439817fc5b12424c69f9e4fa176000114838136d855c000841d8b4974aea39edbc3504b1b40741f90732c69ccfb6c,
  0xca661c00001a31a6f325215314e897aa8b00a6a95d51aa04d6efde0b5ca31625d1ac773142842b24a9ad297630800000976109848bc9b72f40550f227614921263f72ec000bc8846d8d8174aea6de7d9a120543283d7c02d,
  0x5f863c000a0224ca8c50000039bf389870000068c69bcc94854c53a25eaa2c029aa57546a8184cf061ed2da4b1eabeaa59650a40ad8e5351994ab9e71cde61000001cc9546a858054498d465ddac79bd42e71b7231329102
]
private def chunks0R_7 : List Nat := [
  0x210cc36c6c0ba57536f3ecd0911a05432be016b8047092d224f1330000420ec2c2cd57de0dc1d8416961202adb5852006841403285c3b0641fcaf7caeb26ff31c26e558a53be3300002e0650a02f06b8cf752640003f9,
  0x4909301d96005c11cf7a754fc7d25a9a10016c6dda8c54d6caee9985ec3b0d099b3ee1d578623320580c80005ec3b19711f08a0fd066b732c69d0421b424b76469a2342000cc01d08a0fc839b032c69db622340a86647198,
  0x1d8b488f81d08a0fc8395732c6c1b62e95d488d02816c0eb7c20b2c710e192fa7a8fc6c8000015ec3b19760fc3e6848f84507e5650623110e6075bbfe3aa921262e2cf27d0d0800002bd87619b3f27dc13af0c46bbc16099,
  0xae85a9465ccbba684421b2376d80dcb6f320000009a11086df0901543c89d85248498fdcdd800002684421b74fc9d47616166abed6960d6d8d8174aea3ecd080b0434c00b58531d606a01c01f43de2726bb072da6e400084,
  0x7e41cab99633edb174aea40a83c0b6075be1059638870c97d3347c308000d0884376d80dcb6f372002efdd151870000001a31a6f325215314e897aa8b1f692d2d8053559cc229db78a8295d51aa04d73c102ca7948c3990,
  0xaa8a3157de1bbe07c620000026854e9b93206caefde054ca9f589c2001786eaa8c32000332551aa1a6e90935b0159d4c53aa564bd4d18453b6f0e0678320a8931a8cbba61f296532056e4b55cc342210762d237247c0e845,
  0x10755410abc108256d90ecceb94f291871615d146573364da8b09d223abed74aea3ecd097d0d90de98016a807f2e018b89c6305600f09500000732521b01a6f2f984a72a7e9d2931df4aaa8d5026b462b3aa838431142d63,
  0x1d8b486d11f03a1141f9072ae634cb36c5d2ba8fe016c0e105c43864a82dc6d000042210762d26d474974aea39e1a4258da1b4001532a7b363100066426b462c0521d3797ea85513094e69529fa743bd498c4bd37654f2ad,
  0x72e5b0ea9b35d2ba96c10d5982ec5502f5a82f86cc1936600332520538a82c251fa316006d594b4abd43e9f9060bd80e83f4183b0c699633e821130875bae5cea9b35d2ba96c04a21af25660525a82f86cc1930800010884,
  0x1c64a5411b150e48070000646320cb9a01c038004127aa1c0194c3064000420ec5a447c0e84507e41cab98d32cdb174aea3f805b03841710e192a0b716e0017a87d3f20c17b11f03a0fd060ec6b6634cb19f41089843add,
  0x188612942aab366ced2821109834762d216eda8b09b73a44740a9e63debed9aa754caba5751cf6de7d9a13345f4db05f0d902c10c348524c00b4fe20563aa017638062e6d48409c5b2c61839d0114560b6b3a69049059358,
  0x41d4809ad18b014e6f45d8a96a614d088b81712f481c1b547c19000cc825507520b00a82c200e534a7ef400e0000073209541d48150584a3e4d68c580acf7a6eca8b16177ef05ae30ea1329653ceaa4c69dc05394e6a5ac4,
  0x53b4dee001953070a950330000068c2a8cc883a90135b01478445e0b64a2ed9de15096e6c7abeac7551462a3d634a43e96a3434e69501953eaaee00320019904aa0ea4003ac1d1e064a7ef4dd953c0ce8f80e0019928f583,
  0x41c410b4142bbf782d75d436cae29cd2aaaeab81980015601732666cd04d73566c12a83a9000e06560ec22a001c0033220ea404d6c0567064a7550537a3e0cd4d29fb787029ca935176cef0a84b725aae61a13722dc19000,
  0x2500d44c0845d2ba9719cf1d805869dd7b62d955e11f03a0fc83db236181d6f8415f4cb1c425f5022c87c1254fa9c96c4ab112695a64a73be28e683750fc1f8000952426d8b55b2b76af469800bbf780db095000006b3a99,
  0x201407567276a4819d1c5321fa9d5d91a7a9e952c054f7803f00058b6c993ab6b7634c0000100a03ab393b5240ce8e29955d4a83f5b3bc2af476db2b756fd622b1b981f800001540016b380e5324ed495f912a4855159f,
  0x56c1f800001533762f4539a394ec5609558ba0ea012806a2604209a5d2ba8e7b6f1d8585371b73ec0582904b5f6cd5850434c00b48e88263ac0d402ec31ee00c7108450271e5ad960e64c709d02daf55db34807aee869800,
  0x254db121b62a155ad6fb74ae076800bb1764560da0000040280eace4ed49033a38a6455aa0a461fb2fa91cf94ded029c4c77614787e0000055000501d59c9da9206748d4cdf91561fa9cde81a76ceecde1570336dd5cc,
  0x359d4cdf906a4a04c2e902c210762ea0664d6911b62436c5b2a8557847c0e83f20f58eb7dba36181cd3adf082cb1c43864f89c65396a00148814e5faa34a8768ed00148ae1de8bb036814d511da4d4000edbc35ed638ed,
  0xbd21f800327b76af55b53a31800000a99d4f4a9573b0bb2b00b500000359d4c83326b48a8e1841daa9e9d5e958aa7a955235223b40000130959d4c83326b48a8e2ae1dba76ea29ea46a46956832d43b4005e1af6b1cc2000,
  0xcf7680b3d3abd376553e87aad6b95e2b1b7659c002ae2cf55b3eabd2ce00000833a3959d4cde0bb16c8c616acbf9f2d02a2cfb7655e8ed0000040280eace4ed49033a38a643f52226a3b6f05b23185a948a86a475bd4f2bd,
  0x402d6701ca649da92bf22ac19d1c0fc3b4b396abd03689a829cbf54469db3bc2ae066dbab98ad83f000319559572a7bb25a8000011da0ce8e567533a9ee1967cbf542a896aa5413d53dd92ce00000d1cacea672a67c,
  0x54eb14db09513546ee61614dc6dcfb2975f6cd58525d4ca10d7c26005a474f31df63ac0d7618f700c5cc710845088d26a4b138b658c1d011454e6533a248d60860ab2349423acc11d26ea460d300000688ce646446e398ab,
  0x1db4eaecac51a600000d67532632d929f2d54af4e2c55e36cc7680000359d49299bd17606d3315340a72fd50aa234e95b0e58b6cc6980000359d4ca92bf20d4940985d2058420ecc24dbd71aea1b5762f453b55354d5c5b3,
  0x1a770efca0e2d14aaefde0ba8ab8a6b08336538b0a6e13021053ad1614ba5752e33ec3b17d1e63be0b46c8dc700c5c4e3182b0e489a14727af522a0780f000000d67524a64699042d05084a8d3000006b3a9253234cc65b2,
  0xca80380000101c016b393b524a643f0d3b86a7c27db3284a0d5eaf1aacec02780000203802d67276a494c87e1a770f5387809e5d0c05a0cbf9f02780000359d4cde0ba80a72fd50aa213c2780000203802d67276a494c87e,
  0xc46bbc1624a1328dc1d96005c11d3ca5d3e477e58878000bd87660fc3ecb82283f4188c4439817fc5b0d7b4f0f0000070050db65150d30610a429504f00000402d6701ca649da920fc34f5384fbb37108cac05277833d86d,
  0x5d4dbda12605f4db00b06f0a416021af805aa01fcaec17cc75c03171b6420d009c492b658c08a2b8ce8923580fc24a0814c206fba200c842d0f43f000003848b2cb17308d0604738205303f0005ec3b03c19b3f27dc13af0,
  0xaf15896467bca94ec02d9454349e98024aef7443f11f03a1141f9072ae635b62e95d47f00b607082e21c32541621f80000e00b65150da2b461e0420ec5a584b06dbb590d0cb0a0336ebed9a9d223a055bd1f23be9e52eae9,
  0x674490481129c54388ba348e640c000058de51a36b7f120240000841d8b48b091f03a1148395735adb174aea43e05b03841710e193b0c8190002cfd5a542ab6ce8ed00067d07a669003200000eb00b80580781083b16929e,
  0xa4e27124a3e2b8c1d9d16d248d60864f718e292711134c80dc48024aef3642916939ae35d1c82a0c384691aa01ee681b80022e291f70a4000004420ecb963217d83fc2570c072a1b3aab4e463718ee018b89c4928f98c15c,
  0xbd34ec075c3b96b81642c016158b2a84faf2a783c084c1b848762d20fc3b46403f5f6cd5a1a0336e7488e8153e477d3ca5d5d2ba8e7b6f4c0be9b60160860b5402ec17c87d07b1d1b64216c9d01153388182f5f0e018bad8,
  0xea3432b8842c2dff06e121d86dd7db352283946b1b86fa628ce17733458ca2caacd22c861b47d5328427800b880141b81952772ee52c5acaad95adbb06e002e200506eb154c579aca4855b2b5b760dc00001b019ef2a5c4,
  0x1cec502486272c13c0000e54266e9da8a0fd99b346691a4211782de5ec0bb118d2000004890a000a3b17d8d6314398a2b226fe670652e51a40003c343406210e92d14c01f8000014c2988890a001ca84cd80556d6ed403f9,
  0x1a8f888ee32638c28a892d684d44310d200003950805b88adaddab5b9413d81aef04e210b08ec5f6cd57d0d47c58c8c531c2a213c0000e542016e22b6b76ad6e5327ae413c691615ec1e0fb8271d83bc6b0b6636cb8c698a,
  0x108760e906259280eff0efa40c702484025ae2c82000109837076101d8cd57de120fc3bc789d26c0fc5b6a002a24b4769030007d9300f1000189a88ed00066c789b859d95c6e8e6000c0d778271085847607e5f6cd57d0ef,
  0x3ecb64c7e376322290f89c492b619d14b2304d6d28c7286dfc7700041e8fa71135000210762f75d8fe6ce5ca1a466c822e95d4dbda11f602cbe01698f700c5c4e31822f6968de5f3f88c07991900031ca1b2a22e000cde57,
  0x5ed88c1702e000348b0af60f07dc3a8271d83bc6b31b65cc50d686209380c9d8003363b97b0ec5e0b78176231dc00002ab6b76ad6ce00eb94348cd8841d8bed9a8d6206a01fcaec1a195c8c951638dc0772c93b0058e7b42,
  0xa3077df900f0cf6ae820390120000700556d6ed5adca2760b8762f65f6cd4690d6206fe5762f72087d9a16375d2ba816b80492dbccd81631e87c7713554367ca10001d8bd8cde573b041164951bfcc7082000336211782de,
  0x56d5caddab5b942c09d82e1d8bda9da8a5f6cd4690d6206fe5762f72087d974aea05ad098bb80138c61b799b02c63c842d9114ce89235836e10ce8657500c1cb6b48297835851f257d5bc291cf4f355c9911877e024a104f,
  0x5d2ba8e7b6f6847d80b0430a40b58563731ee018b9f243e4204e2495b2c61839d011452cb6b4801246550824b3f46293dab3befc82a04f0b244c9f1351491cc49809000e45c80590b2000450c70eefc02780001d71002d65,
  0x19067d7b0784183b077d203fa8870798dc3f219e4a0b3292242c800b3f4606407809e0000080ea762c1455c4acaad802dbb57d5bd5adca64f7a2b95573363489d82ec1b848761b75ecbed9a8d6206a01fcaec5ee3432b904,
  0x4181140eaf61d821ceaa31a76a282c848092b8cf93f20b20001f81d35a1148f8efa406343b88420e55db62e95d47f00b607082e21c32541621dc0001d07e63422af64183b0fea21424b76431a20ee0000083f09e074d6845,
  0x952d319ca593be6bc4dcafa28c4d1990300047ce7eb72ae2b80003f03a6b42291f19067d7b0784188c5ad8ec1df480f0e2310eb74c68f060cce0b61d5682b6f2e33d5b06f015371c102a8863885e4b28570a40017101f8c8,
  0xa76a2881af60f0831188ec1de1dc43addb4a754522d80b2e0c29059000004575c407e13d5081d35a47e9da8a10841cab8c8c1b848762e95d56940b6070821dd6fb8870cbe9962761643e1349204e449652ad83385dcb1889,
  0x46616400583b08a8004800b88b141bd3b01c016b2ab6b7755eb932756aafaf45ca2435bc5828a01247c0e84507e6b4570595a4b507608410e1e1062313aa3be901fd442b60c690d0043c0b78020002bae203f09ea842281d,
  0x8401d80003f03a6352a49a1480008fb4c996fa557d2d64876d8307700047cabaea5d2210762d202c0741fe07082e1883adf5f4cb1c40f82404945927215cb6044b39136c4f0960d35a13c642a1b4a9a6528e42ee58e23514,
  0x112ce44db133058370934c35e7c8ef8afcaf8f9b61362ab4ed500524beebc078762f66b0c89a38f92790126ca2c24d1a17f89107449077000b482411f698cadc33885152955085414997ea8551a5ec90c70775d72683b09e,
  0x31ce8575c9a13c0e8000ec5a5848070052f6644d183a9491fc2a3d70ba022dc83a0000040726c075459eba3c0a94501d0000020fc0e91f01c1e0abaea5d2210762d202d81c20b8620eb7d7d32c7103e0901251649c8572d8,
  0x3e46bc4db130b2752e55bf1f9a88cfa0f4cc1dd4b83a00806c1a4489bd1f122a3c3266468b2e51500e80003f03a60b0680e23eba9748414e4225a61f21d8cad6963e70ce20aad3b514ebc24067ac60e852076aa15444fb24,
  0x3cc26dd6b130a406eb1c4650a5deaa8b4036002b925856d72add6550900000080e2aa2b81f84503a47c0487826c21083957c1b8487636c5d2ba969016c0eb7c20afa658e21c30af4f02c87c120cae9c892ad8112d319c9df,
  0x508adadd03a0000249b0ae07e0748fd3b01c0e85828b58048551297b4167eccbaca479f09f89806a4a152e5faa0ba5752e310841c258160b181f090ec5be1057d32c710e19958af1643e0906574e4494c72d8112d319c9df,
  0x8c62900000e00b67d50d93b4845c49000138c607661201c016e50f349367d50d93b3831ca191712039cbbb220ee000070051a052d5a8f3b3ea86ce5a518c50dbf87600003802dbab72ad55f0f3b57632c7aa50b20028e557,
  0x542412751c70180e05093e7dd1cc4980c00102a3144aa5e37cb204014228400124a3440e3110e26136e97838144e441c00046491e589040000048993e9b74388723446518c8180000364c8b8c765444c9f4dba1c4391a232,
  0x108584e911d02b837090ec36e1f974aea6ded0968b345f4db0ef9f266a9e52ea807f2bb0378435f00b46b1fccae421c03175b2271181d0114c6183b3a2da491a43580b2a12dd8760eeb194b83e2a77a04920f47c3f4ea0a4,
  0x1d86dc3f2e95d4dbda12d1668be9b61df3e4cd53ca5d500fe5760435f012d8b89ccae4218c30731cb644496d3a0ce9a44cf248149ac3cb326384b2bd676c92c348117757441e838000004cdd3b01c015458b05141e1a1a03,
  0x5e892cc7b1d66abe9401084466384e2d960e7404516d674d205903d3b3305f4a5200814a810040018492eae90860f52911a9325d470c4807a0017496599ef2c2903d000004cda8a0f0d0d01d50aa2210b09d223a0554760d,
  0x65d88db9aef0f61ec0019b0860bdab8165ec7e4fb8271d8dcd77b2e05c1ec3b8003360241c0b058048551297b4167eccbaca479f04c0354dca96a82e95c6dbcfa9f61085858563702c10c258583be975328ec5a2474f3097,
  0x684749018b0580a8acfd994dc1ec002f0614d18e92e95d47d81687700066cdb8845e00ed7b623076000cd809008e003d82f0ee6dc1d804000ba43d82e1d87497b203160b015159fb329b83d8005d266cb0af95ec7e4fb827,
  0x1900fc3db434061df1b9d202ae01b7b6c0707f07ea30036002cfaa1b3b691568920003bc04d65a40af21b5bb0360001bdc4bd34ec070050040242403a036030020770f60080007b1081e0582c054567ecc8350f6000762f6,
  0x256285510b08ac7c851000b95569d61a01682840001b00560002dc406e0eaf4d3b01c1ec0607700803000037bd2016e1dcb12f956abd7203606c005bab72af04b80001d7a6e1dc4b96b0058092a76a281b8050da06c3c084,
  0x5f4cb03638870c6087c1208d21b000580cf7952a8e5f26c2b81f81d23e6059e35b10855f068ec5d2ba8efad202c12c296075be1057d32c710e1b1f32b6f02bc7c0b224195c92a7231cb604d889626609923063b6fa9d516c,
  0x3a47ec067bca8a2d51274cbf542a8d991300d4942e95d42108381609781c762df082be99632b15f95cc70a11420014706caee28851000b004d81f81d23e2c03c15510841cabe0dc243b174aea46e6bd2530202d81d6f841,
  0xc0eabd6f841ab2be9963885401493c0f84d35e1d7ca50a6390b1bad0740001f84503a47ec05ca52e284585f50d81e0c08842aedb0762e95d4b480b607082e21c30a231a7f12a04e14200050d80cf7952a80a21440005703f,
  0xb7203000005b880dc0d8020a6120060020000301d00c000b16b2d7956c486ddab50a60001f81d23e06c0158000b7101b83aa7603824136142b00d68b00d81e0aa84f302cf042157190a87068ec5d2baad2da43be7c969016,
  0x43eaf55ec7e47611f03a0fcac9554188c443b5b7fc5b12624a69e7c8fa44d06e001425bab1e1f57aaf60607e47601d07e8316e99633e8210921b3532340d800002a673200e00ab194bdc0a3ea768f28eac610942a84,
  0x9d04507f20a9c6288000011d8bdb0903b4f29f8e936061489d1124c495398360002c2bd8fb87504e3b05e0b6636cb98a19631a14024b940900000091f03a1141f95916e555062316b6ff9a324c49421cb634f3e47d22683a,
  0xb976740ddbb06f63ed203a3360ed3f2790900bb06e121d8bd97d86c5d2dbda11f61e205985077c6ec0d7618f3e47d1c031718e421029fc4708c04e2d9630228a1b3a248d605123a48a240510000021dd8b80596c9051dc6d,
  0x57d6aeaa2a514800000aa8b3e0669d5cc5162c01d0373360ec24308b440b9560ec0d97017b3355d2ba8e7ac60c610c0b05863ba47179ae7c018c0000100403802a99b019928c666cd03bc04aa8cd2a2c0cd2c161732cf00c,
  0x69e7c8fa44d1c2000cd95b1083207606c5f6ba5b7b423ec3c40b077c6e63dc01fc4603f470800a319ef2a53a4e997d4c577a840905a00000b56007572b0ea805251ca4d4895128e16158d45285aa22900000e00aa2d425ba,
  0x31a390421072ae3b1b62e95d4b48fe016c0eb7c20b2c710e192a84e1fc000009552b20fc2281d23ebd9062316b63b1ff24c49421cb634f3e47d2268e40000047091f03a1141f9592aa3217b20c462d6c763fe4989284396c,
  0x1d49f93c8842c3837090ec0d8bed9aae95d473db7b421e2100218160ba19c350826141dd81a805d8c774898f3e47d1c031717c420d409c5b2f8d8c3073a05f4741b12725b65b3b3ba4d39a417f20aee83180023e0742283f,
  0x1a052ed2da418e50d57c0814800000a794fcaa2cfd185336181bda2558a966c8a20000040100e00a28aac22d55167e8c0a40c79eec2e545402d1458b0aeea94125a2a5b55142abea82b99595cba84a4070dc05723f8cd83b,
  0xb574941228a206000008b00c600807005d374e94cd5845b5c6b9526550af95b28ab960932adab168000008630040145269ba74a6516d71b0ca4ee5dca56a2900000101c01451558a58a6545580a410d9485bbb295941babe,
  0x630c1c4516d674491ac0a41687f1181035339928c520b0761154436520a7429197a596eeabd659b21d86814b51c19eced377e4f6c63a940e46f8cd37fb3905c7d8720000045a0b00c600807005ab08b6b8d72550af94226b,
  0xe4bd8fc9f704e3b177af005c2641624c49588c239f23e92d8390000020385803b4f20093f19b0c601442161c1a3b0362fb66aba5751cf6ded08fb0f10de10c0b30a0ef8dd81a807f2bb18ee9131e7c8fa38062e4204e2d9,
  0x5d2ba969016c0e105c43861482d0819fc31a9514ce64a4160ec243653b55c270fc163732e02940e4000008721600083187601c0141d69ba74a6549a2dae372ee52b514800000d80b0ca643b0000022c00100e3360ed3f279,
  0x5c6b4cfb140c4159ce0b400021036342244c280a8a40000fc720c80e4002ef5dd582a95475280c60000080500418c3928b243a6e9d2995808b6b8dcb56a008000010c6008070051601c88f81d08a0fc7208420e55c7636c,
  0x5e67687d8000021d949d1c55167d4507204997ea8551af62917b1f70ea09c760c51a8c6d9702e35a67d8a0620ace70390000021d95459f56b72d49e89a3961c31a8a04997ea8551af61c8522f63ee1d4138ec18a3518db2e,
  0x66c1d8fb10858476335206c288e9d25d2ba8e784302c19c28b1d40e6c47d8000eee0177b18138410000011f62130903b4a69f92634245ed81139fb9ba40c0000107694ccdaf63f27dc138ec5debc01709905988d17847
]
private def chunks0R_8 : List Nat := [
  0x69368953172c89800ca8a2b3dddd032a3ac3d225404140000100b5615459f01c1dab8abe16972949e89a3961c395debbab6952824aa83ec8f81d08a0fcac92c190bd9062316b63b1ff24c45e21cb634f3e876a228b4,
  0x1265fd1a0239d13a8ff82300001516d58232008071320ed5c549dcbb94ad499000002aa28c59f032a633ddcbca8092eedd51c2ab2d11320000040100e00a3be9d299ab08b5540b422641412550aa3754cea85d5c0673d119,
  0x70c1392a13200000693d18b3e66c1d8ea4fc9e442161c1b8487606c5f6cd574aea6ded08fb0f10860583505d6141dc82637606a018e98f3e47d1c031747c271839a841e7f118089674491ac02396c5f4133e404c00000e12,
  0x1e2af95cd1f0de1dc823037f37598b8c754c50eb293917d000210000024640100e00b56116aa8b3e4cae6063514092eaaacb440deb75855cca12e5daf04c47c0e84507e390c688420e55c7636c5d2ba9691fc02d81c20b88,
  0x51cb068f5debaca501d03712547c245a4a720b9578ec0d8bd97dae96843c42006f0ee41181bf962e31ca19307f42480000153346154664b0003802a9da3ca3ab9d630740dc2458fb480b9422af1d81b2dd8425ecbed74b42,
  0x199004d201240000091900403802932533603325185500312b8195274834643606f65021000002a668c2a8cc846401005b99678492c60197029004286c8a6dd80c0000054cd1855167ae6664b004640100eb3a10aeadc0,
  0x26aba4ab86c26a000420ec5a54b40b04b26a47c0e83f15c41cab98d5beba97d32cc0e14457a8279595d9599726a000420eca5b4bd842be1485843606fa5cbeda10f10ee41181bf962e3446394b2870209a80056c386e5932,
  0xab161d5459f26aa2aef5dd5b418d52a8eb9972ad15546ec3ee9511f03a1141f8ae31a6b4cf8c8682bd9062310543b10da125ba6a6480f02de108000015502494cd8757d5981252fbbb754ced63610ab09a8e41d44d400084,
  0x7e83043add31a67ccb16c2e2e5d6c2e95d43c9660bb1540b58b10c6e283cfe2059080c00028486d6eab7525a840655adcc27c002b35875090dadd52557ca830d5541e00000091900403802842acca121b5bab72af849299,
  0x2c60002b0c57e2cbca015900021306e0ec20584762fbc24bb1000f16dad80a60002c2210763355f666c8ee32370c2b2bb427f2159f88c565e500a2800b3f776ea8fe04c508002ac54b7543e8000fabd57b1f90603b08f81d,
  0x658e21c325509c59c00518b3e0c33de543360ec751611083b0a296466858cb28001083b19aae95d40582e867086c74d89a87c85900014c061618b08841d8beca2afa17c1019a99b3b0748aca807f395d6488ebfcc4187889,
  0x4188c5ad8ec7fc820fee0f10eb770f96c2e26671034f5b1213108f241ec04153676e2bf71120968b894548401762b5af38571027c46b1d4f73823f17e13e0001f81d31a1148f88420e55c7636c5d2ba9691fc02d81d6f841,
  0x27c001422b6b742b400001004038029190854b15459fa30a65168f027c1f6d1030cf761ac2e545414b6aa285a82a5d595cba845084fddebac3855cdc00840028c59f0619ef2a285a5d618b291f03a1141f8ae31a67cb3af6,
  0x7003cd180f300155ab2aa42d20029da8ea3167ee1dcbb3aaad56d37b38b06ef07809e2101f87e1d866da1a037f2cd40a9d2caedb174b6f68460cfe2f87008c07e965000a1056897b86508005c4bd3755645c315b6eed7ab9,
  0x76975298847d9848e9360614810fda3745f368b2800a3167ee25e9a760080700527ca38a1566b760c33de54a5a092ac1655305a55adcab38a8eef07809e2101f87e1d866da1a037f2cd40a9d2caedb174b6f68460cfe2f8,
  0x51577a8c654cf77a6a42c8b8801552aaaab164ace2b5b7474eb316523e0742283f26c4b1f32f64188c5ad8ec7fc8dd178872d8d3ced1df8864b000518b3e5957b1f70ea09c760cf18ac6d9702e62867cd38560b8e6cb2800,
  0xd2638dabd62d4000420ec5a447c0e84507e41cab99f34edb174aea41e8640b6075be1059638870c9a538c7f2ca00079d18b894ec0100e51d5432a28acf6b6896519a50b194adcaacaa4d5b5662580000100ea763cd47550,
  0xf05bc1f96509f1457216a0001e0420ec5a4a2aa8d502c280c3f3353a4fe574aeacae12c3498e36af58b780001d7754565fa5f546a85d5a3167c02d66af6ad94ddbab0e1e0420ec5a4594b0a030fccd4e93f95d2bab2b84b,
  0x1712f4d3b004038028f3b4425aeaa8e54b522ca1421e6002f4d3b0040387992cb86b22ead4851c3cc005c4bd20080292cbaa5a95b5bbb5eae496000b8800a9dde91e64b0b529801d7754565fa5f7568c59f00b6eab2d71,
  0xb897a69d80201ca3896548a62aa952da62580000753b51c014a1566b776515086354b7792badab956428ca9357d595505851300d4942e95d4dbc5883b2c25909600002c2108f81d07e41cc6e076d8104fe38870c2c52a0b1,
  0x1df5432a67c3c79eed067ecd39ff40681caaa4eb30ef0003cef4d3b00403802dddbaa4f9452a15903bf2fd50aa35603c16f10847c0e83f15c41cab8ec5d2ba9690160961a703adf082be99632b15f95cc71b57aa5a8000f3,
  0x1d866cdc2fa18e358ca658bfcd51ab2c910afe442800638b3987951112ca988144328001642a11300d6ef3ec7cc0ecc9000b956647e06331400018293b956647e0633000032a67ccf76801817e00003a9d96a51c3cee2002,
  0x3f8c04153715fb8890d345c4a2a45d8d416ce158f49018269a1102a0006517b1f70ea09c760d4636cb81731435a124316033280001d99b108584a63ec1d8bed9a9d83a43b5fcaf7cae214ca0001a8fc4969511da3b40030a,
  0xf0210760b13904ec690770fc3b97d8c762ea01fc912208574a58d08100a8000841d8b48229575d2ba8588b10000055cac832847c0e84507e2b9f318d35abd9062311d88850960f10eb770f96c2e268b1034f5b121b108f2,
  0x1401cf2bcde95e6d47c9dd5caec4738a0000210071c868680c3be3702a749c036c6de8c0fe0fd1dc00007002bd23ccb553bb884b077805285598c058059170d4c5863256ed5cde82fca3aa9d5b31569157d28585594155de,
  0x224000008841d85857dde959170ee20ef0545a8961455f43599ab34c25834a600200a50ab329801d4ecc0586b000ed2e99b1e6648bf5bb1dd7796d1947d95968da293a4d802b0490c4a202030a2b2811d153d46efe46088f,
  0x8a0fc570b131a67cd6af6462d047636c5fb83c43addc405b0b8e2169eb61808f2c44d17128a91a83145b420054000b500ea76a3802de9b883bca15bb0044b2b3180b00b22e1a98b0c4481515b140280005ca246ad694169,
  0x6aa61705c32240008f8454620741faf61d821cb60ae5ba5c56c0f269f83f0fe20c42c0711345c4a2a4c699f682bf46a0c516d0805000001c00a9ddc42d44b077805bd250ab3180b016ed472c8b86a62c302a2242808f81d,
  0xc42c0711345c4a2a45db85706830553152ba429652f21ba2a80001d07ebd87608723e1151896c15cb74b8ad81e4d3f07e1fc4188580e2268b894548bb706d6d062d469388dc41e0154c559d2dc2ba6198b123001602d2d5b,
  0x1d8b741f81d10e5c56c20c23e8c4b60f269f83f0fe20c42c0711345c4a2a45d8aa706e15ade232dcba816b16218dc4fe33731a2808921234487e430a900048d18af61d82b96e83f03a21cb8ad823e114b60f269f83f0fe20,
  0xa54b8156898b384ec001d253125a8d89810a4ec000b61083b0b0b355f65317790468474876b1050022844b561a80017b1f70ea09c760d416cc6d9702e628634d68490c4e585b0001622a454800b9772963112000114572f6,
  0xe0001755c4bd30506b5c32b836dfec37252045e395b00044802942acc03a9d9801522d8cdbf9cae210762f76065859aafbc245301dd803b0749b00490c4c29d95de5824ec203961ad70d70098b39675569590016009ddc3,
  0xacc600548d416c2107616166abef0960d29866ec05bb606a01fc8e6cae56574aea6ded08fb0160de19c16b0ac6e63dc03174927f10f9084602716cb07114ce89235821856c20070914a6161496aca77d93cb74692ea761cd,
  0x1d8bdd8196166abef0914c077600ec1d26c0124312c9614ecaff5de638b04a893b080e2c6b5c35c0262ce59d55a4ec000b61083b0b0b355f6530788ed3a43b4000010857107780ea765a94702aa6e44af48f325800802942,
  0x1d8bdd403032c2cd57d94c0776ec6f98b276ba57536f6847d80b0430ce0b71b98f7005ccfe1081383f56cb07aa6228e816d312ce9a43e416416c1cbe894c3a48d3c72b2000890052855980753b3002a45b19b1dafe72b884,
  0x1d83b57b8e7336fe72be122c34eeb3180bd2ba57536f6847d80b06705b8dcbe18f7007f1180fdaa6691f205b7d03a4bfc732b600000842b883bc0753b2d4a38155372257a47992c004014a15663002a45b19b1dafe72b884,
  0x6deabd5689c0cf466e1b070a4a61610897e41c00000201c0142153bbd37107996a51c4b077942acd6ecc002aa6e4485499b16c210b094c1d8cd476bf95ef95cac87035656cec13b5924b6ff31c08400000dc42242d8a6084,
  0x4070051c367d54558b1ea6542580acca4c690001083b0b0b355f7834cd84216000807005a777a6e20f32d43bc152a151c50a9bd58acc448691801db601403f9686721018eecae60c0a9d23e477ed25a5700db1749cf,
  0x5f046401005b980315407db3f4614ca2d0b35981b8a2b0aa82bbd54564592e05d65721640000100aaa28c29945b67c8ca303f81085800201ca121b5baac41641854226aa282c80000246401005ab14b14c80cacc24a1b00c,
  0x15b72d4987d0000055407db441c0000010842c00100e00a1c08c8591a5a32e58adacc0dd4c0760b2000008841d85859a99b01c108580700d8ba40b03b086c757d8f1606dbcc7a803ecba816b427002718396dc1ac28f91f4,
  0xe01085800e3360ed3c8595ec7e4fb8271d8bbc8202e1320b311a4a08e7c83ea7e4987d25b0590001c02c80ea77710b50ef054a385b5372241f4000702d44b038000002008070052321c2ac5945330dac00920fa03038000,
  0x4568a2f400c000038028020e01640653bbd37107996a1de0a8a128eacd4dcc0112152008000010b20fc2281d23e1c0210b001c4647218d10841cab8ec6d8ba5752d23f805b03841710e192a04eb3fa31540b101803000001,
  0x25f4ec02dcbb956fd9882955262acc8fc0da2c04d0354b085eb2ab60540029d80cb7eaa4c50fc5162c01280015c0fc2281d23e2c4d6af6418d6c550ec7fd88dae98510eb74b717104aba96aad805a2ec79316218dc50fa25,
  0xbd179c4baae5636ed5e556b26a7c465665802c15084f04a0000112fa7603998829aa0a38210591617756004200003802aa10f15602c80007e074da1ad23e210ab8ec5d2ba969016c0e105c43864fe9da5484200000807025,
  0x8d80881100055c402c998c0fa0005800e00aa1145dbb0c68a4380000057a1575e75900144bd3b01ca2815284b76af114d56542a7ecf824acca8ae884f00003a9da8a00b97e97d2a542632c982a0000fc0100e00a09415042,
  0x3a47d752e902c2130384170c3b083adf5f4cb1c40f82404945927215cb6044b39136c4cc12e3698799958afcae63b1f04bc244fc2280e00b6ed42d6f0a4eb59205400ec18edc4e7d44ac7a96c3aaebd85c873e649cbbbc4,
  0xa7600807005bd179c4baae09e2c03812f0fa18cba68836167f3e65faa15451251ba544d81a898250a7cc608420eba5752e31d8db00b607446b7c20afa658e21c30f81649e892a725b0225a61df044864d3a719020880003f,
  0x10eb74b72d52d85c5750bb37e1c00002501c2c02a28bbbb779948540002c0012a9b419f2cf825b994ec0700525f97ea828ebba26827835201694599ee0a8002e62fe4495cae1ab8b756e55a84f000096e60ae07e1140e91f,
  0x26ca151401609781eb1adf0821497d32c710e1b1f32b15e9fc7c0b224195c92a7231cb60448d518cd319c9df136c4cc132460cbacedbaa1eb2323da1213d0edd280b0160005703f08a0748faf6418d6c550ec7fd88dae985,
  0x160a2c3182500002e958420440000100e0176fd548541f802c00025b982b81f84503a47e9d80201c014111b4553682cfe7c0a8a86ac1003b963ed28b358cae157dbba50a38380846c641cabe0d1d84bf2fd516d8ba5752d2,
  0x535414c29a51c14eeeaa1b28ca18702200008ae55cb01600802b63085652cf0ad0840029d80201c01412a8a5434618452f0f10d97f55708400005d3b00403802822018d8ee659e04aa2950d186114bc3c4365fd55c11000,
  0x5422c16d28b0440029d80201c01405822bd16fef3897084031425ccb3d6eeab825578a7d50d5661002c0000512e03897d1ca56a4d4fab1cf76eeca6545794c2b2aa15b42c16004200002e9d80201c014115cb08547295b31,
  0x34060cfe22821010d7c0582095894fb8062eb65185c349a270a988a3a0a606aab560ecea6716d248119ac10c0b468cc485f08c000cd94e4380953725c6141080000201c016f45bfbce25c21284b7755eca2bc53f55ab2b08,
  0xb722b55adcc0a80000102201666ca70841d829d7d3342c2cd57de0d2980ee9d80e00b6eeabafe5356033da5dca810950a796861f901d9fb46c22d1024a5edea93a807f2054e925c3be7c8205afcaedb174aea6ded0945b3f,
  0xc243b1a311d700df98b961298cd17d2495f6358820c722e50c738906445dc23000a760080700504411a8e52b6620a54d55051c14d50d94650c3811000161775605cb53014c2980004400802854b281182300064aae2e1dba,
  0x1ab95d649b8bfcc71878896aac4040944640ca85936e1fece88543b13826d08b620b4000420ec2c2beca62c623a054e92fa6d8ba5b7b421e242037904500fe58e1432a6356050530000880110000b5600580e0f6bc185077,
  0x1200000753b04400954da0cf95414755125f67c05805ab040059d8fb4b6655c5bb50b6bc235cc0e81697b0591d82c0fd05f000b1859aa9b4aabccd8842c2530762fb66a14d852036842c0341d86c019503303500fe57b8c7,
  0x3bebde9d84b0de9740728e2a63554b89a9fa3714fbee07a3a48d93427a765dd44e1340000587762e3b17b1615f6410a99246145330900ea76a380112f076b12b20ab50a9488d273983270ec9d62f71747589a000ab953cfd,
  0x500799c031731ec752689c4968a111b07112ce8923582182428d89aa5413c000010161dd8b8ec5ec5857d9041e2c0dc009c500dbccdae902c63d9a83b086c7583889674491ac10c1645b4a61085b2741a418ec1a00897b0a,
  0x114c7526a4b60e798c74fd120f386e3eb3385dc7106ed582400000b00403a9d8225536833e55051d67c2faa1bba2c0fd0ec5ec5859aafbc1a4841003b4cb5472f92f336014278984dcba5b79f61e2c283b90402c10d7c303,
  0x9610bd7156c268001fa1d8bd8b0afb120db1af815684c28480000027e8762f62c2bec4e2a9242eb19a94cc25836d067c04167c1d99b0268a0842235d2ba8e7b423ec3c58e2d902c10d7c04b0b00b585104500bdf00682,
  0x4b8c2842b423b011800022004aa6d067cb3e02e9d80e00a4bf2fd50aa2a382faa1161774fd1211d8bd8b0afb09e1b5605cb134261370f10ee4118bb806de2418184f0007e8762f62c2bec4e09021a4316cb581144919d090,
  0xb7602ccd94e044aa6cf80e5162c150d5820169553846b981d02d2b5b015954d00908c0001100255367c0704f5162c150da554e016c78b32003f00599b29c210760a76685859aafb0a96eca60ed08cfe6c0657534026b2ab5,
  0xaac118000220174ec0100e00aaa6cf84f0a811ab32fe5356002faa1084108002a9a76628cd94e1083b053b342c2cd57d94c2002ced285ab9897076b0a7f2d0b2b9d810a17c002af58c14e9420351d7742d00000a00827854,
  0x1617455e28ab26a841200b00013c010220857a1575e7b7e02c0292f0fa0a858121581a215167cb3f97e952240a802c0036506a150000050857a2f3897004089575bfa76038232bd508ac4155cc0c764c27800b775995e29f,
  0x2016dd00b00560332518ccd9a0f22a8cd39aac9e6c55c61eca59eca4ac729e7509e00000822054a668c2a8b26abad32ad08400011350ae20a8002bd5796ec1100000403802d3b04410af45e755c25d6404f016a1145dbb,
  0x8400000a9f0ecaa2cfabe57aa229c2b5b96a4c2fda2a56ab152dd1b5ea2c2f80006197ea967c5142c031e880be0000080b00403802dba09ea66ac571550a7ecfd72b0ea115051ca4d4895728e33aa885828acbf4bc27800,
  0x202e8c2a8b4b992c000e00b6ed14dccb94a4f3ed211603842780000202c0100e00a13d5edbb084a66c0664a307915459455d69514dccb9438549d210840000080500413d5edbb01610807558ae4aa04a29f0bf46d57308,
  0xfa002ca59e56d4e61b65f0be0000080ba30aa002d9d09f652cf2b609e0000080ba30aa2ceda5cc999b34669cd59b2965800840080700555213d5b5cc4536e54269baa0a5d4756458974f3c2a2bba61f29653cea40827800,
  0x2014216640174615405f09f99b34669cd59b2965800040383ed201254e54c01b535732a82b552ea3ac95b9ac8b12e9e7810b94f29187bba6617b0701d87dc3ab2e05c2f0678d736069ccb4270fa0033a90210a0021b65f,
  0x40287db76af8216640174615405fccd9a334e6acd94b2c000201c248c3e52ca628ac7885cf0a6a90d66516248002a2cfb6bc1828eaa028800664120ad69ce5f510a2e8fddd5b4a3abad1e540248005cc24295c48000,
  0xa3e13c00092161992c000b0040394d521152391b18a900000732002b00a6a9080ba30aa0598921600143edbb08417c2780e3365384216114e3b0362fb5f4ba5753423ec3c46382d208a018b8d028652dbf8a9000390588a2,
  0x55167c2100eb441f418572264a12e65b956b0da9c8920001dab7585508a82ddd5457c1f4002ac54b7442f8000021080580e00b603325185514b02785f0fb6ed5f09215374d53d66b5ea3952550a3d4a0c02c2b994e54a288,
  0xb2c7606c5ec3806900000374c582a8540a6ee92e4d12a2b2fd2fa72a9d62072b981c800076b0b5dd500ab0000040580509ea66ac2a8b3e008072a50be2a6d0876b0b5dd500a90016e6d5abe1520000080b00a13d4cd58,
  0x496e439072000006e5d39d1397d450e0000ad6e65ca92cad86900000202c27a99156016ac2a8b3e00854da2553744215d316024807072a335515f286b774e55b5cca86b114ba8aba546ea8aa7af6348390001a4390bc8d2,
  0x58cb994baa2a8018d4728acbf546978a91d62105206caf6d08bd30a02a3b8002f63ee1d4138ec19e3158db2e05c69ccfb140ac171cd8eb000390b28a90000040580509ea66ac2a8084038580a9124380695bbae0adaa1a8a,
  0xbbd776b92a35261f4128000021080280b09ea64778d2a7372c3955855167c07174cbe18ee60b420a2d0000010e402c0284f5335615459f08403adddb9ae0a10775cb1c1a24ba2b10c773077800002a115459f56d732a1d2b,
  0xa13d4cd580e43bd5f0d2a720947028b1250d952daf04a000008ef0840140584f53234a9ca880e55615459f01c096a928b1e177552da20fa0c0128000023bc2100501613d4c8d2a72a22e5872ab00385a0255170dae6529,
  0x5becad7d32c15f95f179a87bc1f4000013360ed3f2790e4bd8fc9f704e3b17790405c2641624c49588c239f23e92d839000002aa04237a0d8c29a10720000055459f0600e82402e1d81b17b3426f4c28278000021080580e,
  0x224ac8395cc12400000aa8b3ea46972af0fa3f8cd83b1d4210b09451d81b19aae95d473c0b0430b01758e9a0350f783e800002aa2cf8e11441c839000002aa03911f03a0fc570e410841cab8ec5d2ba9690160b181c2e841
]
private def chunks0R_9 : List Nat := [
  0xa720987f026000004492a8a319ef2a299b3f6f0395cc5cd4e47f19b0763a93f279108584a2e0d1d81b17d2fb66aba5b7b421e205821b0a0eea00c7b1d3e47d1c04d91385b5838b4000005542aca6ea143ed2ea5eabc3e800,
  0x51a66c1d8ea108584a6145c1b8487606c668be97db355d2ba8e7b420802f80b0430ce17585077208c74f93173504e5f1c022fa3a0ba9628901f4000015514614cd9fb5e13f3de54b0a2483ed2db44a15548b45734e1735cb,
  0xb00a2d53d65ba60254d00900000402825b74a12dd842016008072a8b3f4614cd71ae41f41328b1560c2d0da20be13c000015514614cdaf04c13c558260000055451853367d52da20605fac2d2d048a82aa285a82b9a9c8fe,
  0xab14b2c9d94532a2ac0666cd19a73566c30f94b29885013598c00305340eae65a4cf174c242af54c0b87606c5ecbed74b421e21bd85077208c0dfc85362e31e9c94308017d4751ea50fe898294a3e024005d2ba31442f800,
  0xcbf4bc548eb5965e836015684c282f8000020380584201238012805b7759827a99ab15c55405f53013c005cca86b1945540aa209142daf0be00000e64a31546a82a850b4b2d7a8e09e0000080504b6e82100b0040394204f,
  0x1255629629951560333668a43a6ea8019cd39a9475cccd8a5cc3e52ca62173c5d3ba2b114edd2ac958d5c84f0000042780e016108048e000a096dd2a8a30a66b885fa4c6754502412400000d1853367d4c5cca874ad7328a,
  0x5702155459fa30a66b885fb0f47293297544a2ae65d30da17c0000109e02402825b741080580eab14b2c9a9951560333668a43a6c0ce69cd567b362a730f74f29678ca6214428000020380584201238002825b7400827ab8,
  0x360658328507b413c000010160080700501213d54558a582154ca8ab014854d0090000042f84f01c02c210091c009401005b3f46198a99ae35c94c543a56a295165fba74bd5384f0000042780e016108048e000a096dd002,
  0x2c23b19aafb29866c638be1cccd042a807f23572bac931d7f89c31c2ac511c7b2a16a39c7f916841208ce09200035df8956274e3c428005dec405f08a6acc444495626ea01c78d70be002c00b05ec7dc138ec636cb817314,
  0xa43a6c4865faa35414d53951cb1ab9ddd53a07ede04f0e06c8010000022c00f89052f5d2c0019b3d992f65180769f8278842c2530298ec614bed9ab426c0194282270be249818bc10a13c0000103e14d853420ca211b01d8,
  0x519552a089f5cd4e412000002024580250160380280255167e8c299ae213f2a67b0be44c0c905a38a8801000161732a1d2b0c6a882f800161546a8274bbd7754604f000004048b004a1080580201c016ac52cb26a66c0664,
  0x58777a942a3b4d69004a92cd34f0f180b0002c145d80aec0c0048000020380280b084096dd0091600094228bb777796d5ddaca092ac52c532a3b32090a3cb054ed3700400000d66550a96cfd18b440c14c97eb0b4b4122a0,
  0x6847d8fe319c6e8c07e8420000741f96735a280128003362d8768d4108584a6145606a01fc8ec66831b2bafb66a100122c902c760c7b6f6847d8fe108c6ec65180fd048002ff12e638c24a0024000016ac00201c2c145ddd,
  0xacd6ed51802586a4acadc83a8094cd8b61da350120842c253181a807f364f06e121d83432bafb66a6c4200be0844b4a013a7ec304478731808db5494784e70cb34490480005b19b1dafe72b8841a8c71b815d592058ec18f,
  0x5ec830762124107f56e9a2333210120000020161b59416c3b46a0842c253181a801d83197daf70801958e14361237c933046fe6706524e0ca000969446121940000100a0385828bbba02d4755853377946533a940da1b594,
  0x4b0c02809b4b6580da93b76214d088416e66c1d848376591b001b0015294f2b9bd17014d0850000045828bbbd77405a8c01ca3a99aa300b560012c3532a4aa51d4b916541b436acd650125a5b1e1940e84507e2b85898d,
  0xe68d87494749c0900ac508b6578ebb550e60004214c6d8d808436f0480005828bbbd77405a8c01ca3a99aa300a0933251f5415500dd945096eadcabe0360005828bbbd77405a8c01ca3a99aa30499928faa0aa95daf6580,
  0xab002d4728ca66a8c0dd65aeaa654954a3a9722ca83686d65039da5b1e1948f845162d6d7b20c2462a8763fe4247f5ae985c465b96a84018ec34058000020161b59404a2d821161298210a292d281834763345f6101848c1,
  0x518752cb009525490028a5b775981809fb0d551500650000fc0e8b0517776ef00201cb0c05aa5a50a31472da00a6b4588a0b4167f3e021a7b7b07b5241354fa1b56652761aacaa00360000080201c2c145ddd586b6aef005,
  0x5177740700b54a00961d960e6210839571d8db174aea5a47f00b607082e21c325409c2140000e160a2eee80258602d52d2851d779461d4b2c02549524042686a5065a4b52d4f0730000385828bbba0096180b54b4a1475de,
  0x426868c54a52423e925e8a9687052dc0b76ae54dd540360000083f03a6342291f10841cab8ec6d8ba5752d23f805b03841710e192a04eb3eaa2a508fbd0f9b205c012000164097b80a115704611e0001f81d31a1148f8b0,
  0x8a423c0000201c2c145ddd58602d52d2851d7794609110a016a508fbd152c52dbbacc242e02a9535602aca9254161848000572a6eaa09000149149664a3e214000b0517776ef00201cb0c05aa5a50a314700510a06c48890,
  0x60ece8b6924690d608608fa70248bf8238a4fa032aae9d608c00358a192d4872328c33a07b8920000045828bbbb778488021206840d99b1086edb02e902c0ec21b1d01cb0cdc86a2c23b19a9cf016aa2cf9455b4014479b5,
  0x40396180b54b4a14628e5b42453a885120685541bb3729f84216129967e8c36c6c009306e121d8515492e95d473db7b423ecb4478b1c5b2cd57d01608619c3502d3f883d851046338dd4008a3a0c74fa1ef1388c11f1b1,
  0x2c2530a2b6c6c009306e121d8be974aea6ded08fb2d11e2c70212d966a058218670d40b4fe20f6144118ce37500194451d063a7d0f789c4608fa9cd2a362c1d9d2ae2da491f43482fe2484780000206c1d99b160a2eeedde,
  0x124000420ec66a6c4dc2a5130ba4e79640cf551038521240021b28415a25e9c8910016eedca84120000008230360eccd8b0517776ef00201cb0c05aa5a50a31472da00b4e2a52a84fd67e8c5955249d4429a13766e44d084,
  0x2c955032800acc0eccda8e16c3b5498842c3618762a05ef566aa1632c8268000b05160141188f1235980d83b33603aee80258602d52d2851cb6aef090cd2752ca8c316c3b5498842c2fe4766575ee24ac32a0ab3550b1964,
  0xd5e19432800002008070b05177756180b54a08c0288f12359804d2851ca494c892a961cc00580012a4ecb0090002485828b00a08c47891acc06c1d99b00403aeeac3016a96945de12026acb0730ca0c0421616d5618e92a0,
  0x3a82d93730a02a0903bb172c226168aea1daa018194c1a8a6545891acc2402a2ad2b9a94230404ee4a4933c578e16c2300011e2c145ada00a24032a9e57959432800160a2c0282311e246b300ebba0096180b54b4a147073,
  0x1da35149a654dc26042161606fe5850775d2ba9719cf6deb447665723a054f31df700df98b86766a6c5b60241388c1249fc43e1096cd531147419d4ca248d60235e8051148c99a5338f924f039012000088289d80a000001,
  0x760742283f1626357b20c2462a9ad8ec3fa82017add5aa6645f04082406c0011f3362d8b0964036000008b0517776ef00201cb0c05aa5a50a31472da00a06ccd83b04623c48d660125f832d24a342154ca5d3a96569e8b6,
  0x4b0ecd5dea50a31475a255152848d9057d59574aea39e06cea0211083b16901607241c11adf036000420ec5a40ecb0964072000420ec668b41690160ba1995f11f07ecb303a8215ecaf2b9b1350f8c1180039eba6b301b,
  0xb44aa2a5091b20afab2d660360bc1c8843b0584a60ec3a4bed9ab6a0819a4ea0c31da3504c3037f2bdc5f08e0360005b0213a80e40011f08a55d7b20c154d6dff35d30a0bcb702f0000045828b5b4014485dd01c02d52809,
  0x9663a67bd552c5fe1dcec41a02c0000100a2400100e160a2eef2dabbab0c05aa5a50a3946009b456695454a12359ac82beacaa600dd2aa96a7956d1a012000008b0516b6802890bba03805aa501200961d9abbd4a14628e,
  0x6de055b61c86878dcea0777009250f9315d4ab6f40280763b1692e908673cb0b355a3834ef91d3e49753cd390a635a9e80b0160029451952c06c0000101c0095fe6918678e93aa100b5614c8360b2210762d202d95f0928e,
  0x3f887d6c89c4609249888a60ece84896d249651ac042b4b692c7aaf18c50c0d80b5221029e828192dfc7294624cdf63117701600000c3241b3b21a8930500000080200a0395fe6918678e93aa1ab0abc0da990b2211019d2,
  0x403802890012aff348c33c749d50d58017722e4ab252cb0eb180900000407002012aff348c33c749c2c8841d8b4b090055435614c9d41202c4768d468680ce4161298c0d403f9c6e054e90775a2cd72bb6c048dbdc0317,
  0x25f4874dd51aa00a14b01b050000058020134e802d585244bcd0e64aa15472fd21b000395f8b0a575cd4728ca697780faa255f63eaa19850b6ec14000342a4ac00b053aa80dcd74364a32ee81b00002734d3f18678c05800,
  0xab000807292036a5961d730360000480200b56149664cbe0a290e9b5314aa9cd50aa3601498b001c06eb9a8e5194d6ef01f544abecb01b000a7d490b054006eba5e9518ab6ee81f03600002d580120080753a016afd49664,
  0xd622400000153223c000011742380000127a214000015502000000160a1cc000014681980000112619400001498118000013e80e4000011000d800001d180a0000280122c00de693a830cf1ac0aa3542ef5dd51806c00005,
  0x57f9a4619e3aa197e93aa100b5604789f51c1669f00b3a8abaf4ac855b756c95a454eaf06456507ea60e40777000e052800a994d6a5d3455c27c00001338004000013262680000115024c000014fc2480000144e24400001,
  0x5b0225a63393be26d89982648c19759db7d47a1f4cc113ce86d205574e2382a80001c0095fe69186014f1d2754356047de93a802c04e5fa7c2a2a809f51d546dda85b5e164e40777000e01c000562adadd0a800003804802,
  0x1c0095f80bcd230cf1809cbf4f94c550a4ea8402d5811e27d475513a82a2dda85ac76502c8841d8b4b06de907047c0e83f15c0bc83936190ba5750160a412f03adf082b419638870d8f9958af4be2c87c26924195d39125,
  0xee1f97db6c048ba5751cf6deb41c0317500fe4820d618e87d6c86f02c1484e2492870ee0508a6747048c133248eb67280600c000420ec5a447c0e84507e0bc839ad368ba57536c02c87d14607082e21c32764ff20847000,
  0x3a44743b87e5f673d6831750041063943296341bf855000038012bfcd230c029e3a4ea86ac08f3a802c04e5fa7c2a2ca0a5bd15404fa8eaa36ed42d6352c164420ec5a58342a8b355e239a1a0339058429e3702a7488e9df,
  0xa412d0fe075be1056832c710cac578f8cae494c73c076af28308f5134f424481000c0000700257f9a4619e3a4ea84029d40160272fd3e151652a855811e27d47551b76a16d7aa700d59452de80b2210760b311c80ce4161,
  0xa363214c03f070aa6f45e75780180000e004afcea00b00b9a4619e301397e9f0a8aa149d50d5811e27d47551b76a16d7ac0ac76502c8841d8b4852de854e01abca930aa0e08f81d08a0fc5702f2aa41c9b1ad5d2ba9b6016,
  0x20002f45e76a00e000006b68ac6dc5b757d55ac508fd3b7a06129e53f55eb32c0ba974550a03b4a05412042a476daa8537514b0e9d81000001407002012afcea66901630cf1e5fa4f4f950859ab023c545bbb2801ac9da5,
  0x43e8a0fe2304929367606100001ada2b1b716dd5f58aaaf59954ac0b416973e2a10db7802c8005435628ed9d50ead15fd3c0aa000035b45636e2dbabeaad62808038101562d2d1d576a1e9bab4b3aa614ad66a441f070d60,
  0xcaeb26ff31c25a544ad3b90b2000035b45636e2dbabe1083b0b0b35298b4aab0100b2a4d4c67ba559532f8a71dacd1fce570c2124311d80d0b26ff31c2a2569dc92d020000768841d8b4974aea6de7d9a101605abe0c7b80,
  0x134000248620f967d840420ac5009695176e1f00007e11f5628ea8711c002f45e755cab6d307e00001ada2b15422004c5d4bd179d45ae0acca4c3e000aa1546db0610002107616166a531690a71da1859a3f9092188ec068,
  0xb20003b58554027c002aeaaea4d4f87613c00076a806061646a01000d6d158db8b6eaf8420ec2c2beca62d20f8ba57536f3ecd080b02d31ec5c8409a542202ea5e8bcea2c6e15cbc35994fd651b0561c907c00167d84042,
  0x54f74c3e000aaf599572a7ba6a2d51061b419f02c80000d6d1588100b21872a67c0539eed0293cfb55eb32ae54f74c0800002001ada2b1b716dd5f0590f81f84708fab0aee9bab256967157d1913ea4eabd87acca8153d65,
  0xc7a0545a800530adab29d4216b1153176b2e2b40001000d6d02ca84a38abaf45be11eadac3d260f95432fd5114b5fd4719daf629054000aa0abaf408fb7ca9eb2dd34b0a8151274b2e2015788eaa82940067c515682bfaa2,
  0xbd16f847890100a6157d581816dd5b56558aa9af0abf0d9729a1053c7a3040008ea504495a0c00002a00800655d7a2df08f5316185adb7b70afab8abbb784495a0ba000a60ea08400d6d15b56554e2b6f0abf0d83f1a117a,
  0x54daaea57eb78054e911d568090fb3424c0beadbb1c208a006e1982b9784ac0d87240a80029f61075042006b6823c480800ecabd56d58b7a302dbabdacaa9ae9198bc2afc365cb68414f1e8c00002e9840a802075042006,
  0xd6d15c0103a8afc5d29a1282a33d57abb02cf42aa6bc23040059f610aa460000aaf599572a7bb02e80029a1299eac3585af576145b79bc22a0000103a8210761615f601ada0a8174c2060a9f1816fef387e57ea49642e0,
  0x180168478801675628eaaf50f4a0892b4054000150c000d6d15c5b8b6eaf8081d4183a9d4953bb942e885a98acab16f0aa10b42cc2d00000d6d15c557174aa47e0ba00001ada02a57004060afeaae2e9548fc182000150c0,
  0x14f4aaf0b345f4101968be614d08249d80d0219aab10102c80590b325a5689d38c71224ce303609afe66c3a40f4134000841d85859aafb5a4dc1f8e577f22cc0008f10164e8eabb50f4dc892b40b400008006b680a95c5b7,
  0x5716e2dbabeaac04026dcbb94960268000200a8035b45716dedc2beb1416aab1d4076afd3ad6756813454557accaa6d0598cf8b1430de051613400567570210761615f653306da5a3aaa6d0a87aaeda73d585af4a62ec685,
  0x16fa9529f0c14706180054498ef02c758b746df2bb53958c60800b3f694400ba00172ee5258150000ea08f5256fc2d000054040ea006b68ae2dbdb857d55826ea7524a62e5557accaa6d00fccf8d343084d0000a8035b4,
  0x58aac6bfde115aa98480ad000aeede112568134005b4192ac55c2bd56d6f81500000c0401504d0b430eab0c957aadadf0100016dedc2be192000ea006b680e0542bface30ebfa9853f6f86180017430461a98aaf471420c3,
  0x194349b18290c2328005b705555af405911e1dab8a9309a34800006055596ab01023e0bd752e907e210762d203a05b0384170ce2083b6c08b6d1422b1570864d3a713a816af45beb0c2b55f8fc153471029964bd1f465000,
  0xa3816ac320532c9788e0ca000210762d220e0bd748165bebe81f81d5d581c8fb2c15f95c20b2b0556dedc55735035c6fe7b0ed61b2a05a0c20306f800b6ea4ccb05a958136dfde756830ade0df000d8c148611ae00008006,
  0x20328528d70b437c618591c00000302ab68a1158ab83a8168618a857e37ec3d7fa3949852aae0f82940029853f6f86f80002047c17aea5d20fc420ec5a40740b607082e19c41076d81140302ab69558652ae1bea1158ab8,
  0x3fb88cccad517c102090e00000417b0ec65d55eb32c01c02d81f80c35a288505e0174a9c7000000d6dc3082919423c3c5d41c0002b9587a4ca8143d221940000301007e328528e01621872a67ccf7681498c8aae04000006,
  0x530a7c6fea7a72a6b3d040336538708005ec3b307e1f65c1141f8ae05e830918aa3026356ea083fb88cccad517c102090400000417b0ecc1f87d970061c0a614fa93a739ef2a06116c1141f8ae05e830918aa3026356ea08,
  0x187596ab0101d35987029a0f16187000054eb1753d57b0ca68748000c20a4738003a959af0a9a217619490e0000040030e01c355eb30c35536833e06d1ca186f028b186000ea2bf1f8394000101c0384030590b430c61800,
  0xb68ae158aaeb7d7a0568e51c83ac3b000020018150c3aad5947009e1ce2d80607652755eb32a7018000155561a41655709e526c203f58606a2780000605430eab5b7020750700d20b4abab8b0809b6fc3f0211c00000302a,
  0xb7eab410da6020000035b405404006284562ae0529d40b555ab2d860ecc228e09e5061f81080c00001ada2b13a8bd87632e342242e5dca15a1c0cd83b3f27dc13af005d88d3c8925deb581604649411c1c9f296c27800006,
  0xafca9ebfde12eca9acfda4100294001d4b7eafebf5d954e1f800006b68ac4ea0100ed6fd5fd7ebb2a9c08000b0c01ada2b13a8686e582856c3aeb28a915a1d80058600d6d1589d40206844f5cbacaad808000610752f45e7,
  0x186380000841d8b488f81d08a0fc1790732cba57536c02c81703841710e192f11c1a4000420530d8c29a10c3000042c3006b68ac4ea2840fc296e5912050adade165aca2d553ae415b61e9325abaca6c3f000b0c01ada2bf,
  0xa3822cd0880b44ab2a428dbab744cc0e9000a12a65d4bb26617b0ec0fc22c0008b5e00c43f000b0c01ada2b13a8a100807ea38382dfabfba9764cc01000001ada586509470690901c15f9535e1bbe660700003a8afee5dca,
  0xa90128c705879e22c001da4a731077800bab58d4e0ea00159d588a83a8306ecd7f2ec3a4002a21837506080000d6d1589d45096180851baad57f2fab6b976facc2bfafc3a531ac751f526a92c82d7756e8e830200014265f,
  0xaa827d50198b0e1340029c5575507800009a2035759f610640608e9000ac42d56715075142654cf99eed00e9a3822cd084d10834b068ec3360ecb09bb1249d59ab605d2ba9a104302d8f58e8393de3be8ed52101abad162f,
  0x5627514200c0b4040542bface1354c258a395fec3d26b7a3055029eb2e15ef42af174040002b10b42a0ea284b7c22ea865faa34a826de7ba97657029e55a9d2c381f04266026800aceac4541d4342134748f03207000faaf,
  0x14a00040284cbe6844260da39688692ac0766eea40924ead8148b42aa58f4ed2530727be6208b000750d08a51c0168002b1508ad826d86afd5585684d00159d4c258a395fec3d2658aa82f005754565c5d2af09a000035b4,
  0xaad46c56aac14b522b1a8614a000d088405ed80dd8ad000ab0d08841d8b4974aea39e0582c05114a47c0e83f20e67f03adf7b01057d32c6562bccbe5714a000d08841d8b480b03b2c26ecdc84366ab7d4a31d32f4a4d03d8,
  0x5a40594211f03a0fc838d234f81db651c08283d0c99f710e19332718fe304001a11098341d9031249d71e8393de3bc528003a8afeb3806b68a12c357e0b546eab55fb30200459764c761d47ac714b621432bb5694dc2d000,
  0x5be0b53063d63a8158cad95f4a00f789c1142f9838e910147452d50cbf5454384b31d4e4781b90c8fb5e91ba0dc6460906400167d841761d2000ea1a115adbd752e95094aacc65fca99ec608a5a3b49845976116000420ec
]
private def chunks0R_10 : List Nat := [
  0x54015ef02af54407ecf8800b40015884d11759cea2840c99ef3d57a13f952dad511d22013a190577ab832000acf4742baaf55607cc80e9000684420ec5a42b5748166de73d7560d5083481d9613767d9a10435f6cd5b6024,
  0x19e2f062ba809a000035b4562a100605ab97728140a856c13573565aacb15725d61162783b16516a0a000006b68ac47009e13c002c3d264b4a6ea45d551c22c00006b68ac4ea284018afeb384d0b422c3251caff61e932a7,
  0x1d63b08f81d08a0fc5702f41848c5535b33eb7509221c46cdd6a8d618f06c2d000108348bd0ec336584a601566ac29a105c3b01402b04d7f2bdf2bac9bfcc70a0137294ef4268001a45e80ab0a6841582805c1083b0b0afb,
  0x66a66f2b9b8614d08ec2c95f6359b014cbfcc71878896aac40aa081654c807c8e310adba443a32147e06643a0ec000678bc7e24dca538e0ea0017b0701d866cfb8755e00b99762319e2f0d39962c0170283990e000026af6,
  0x6d41d8005e900d6d14254c5627515b298ae361ab2ac5bb2afc72a8ab9442ea855150ea3ab1dd55375902d5305ae425508701083487619b2c253029afb66ac29a105c0a01d581a807f231b2b98e36a1d97b85a00021076161,
  0xafd78041a7404216800308b4c0845a800508210761981a45843b2fb02a748122e96843c58e06f2082143b000cf4b804f0007f2a0181de0bbea9c6cac754c5629901e51f4e442800508c2818e5fa72b8156998bc0a9e985a6,
  0x6d8864aeb7e489834ed3354a6532b3e12bd33caaf8d12d768b178960b15214384b818f3ca41727241cc3980056ca62ab0bc000752e5d2a0fd97c3b000bd201ada284a98ac4ea05ab96afeec8765ec3b03f65fa72ab45aaa7,
  0x7658418ac74eabef1e877208054e911d3dee01bf3176d8dbd7d2382b08146c87317c504498361de04000284a980c43bb171d8bd8b0afb2098f48eafa700270e9015048b644533a248d60862d25d20581d84363a3c5fcb6f,
  0x5f6cd71e8772087488eb175d2ba8e78f15f4574ac0160861442c3f91b23458ec0c32e52dec58934014400522ac6a1c2d0000180a2f4806b68a12a60105627504f05a17972e955980ecaff2fe0d1d97657b1981a4136f05df,
  0xbd201ada2b13a81455b556150a79502bfbb06116285100161c035b4509472f4d4c3a972e955980ecaff2fa631d959eecaf65457816385a540a6eafd4850e1442282f5d2ba8608510005aec42a0aacb1c762d25ec0ecb0831,
  0x710e1938a7a9020a000006b68ac4ea2840180a2f4810a381cc28e7bb0cb832a0a857f766ec06d020000035b4509472f4ab13a81cc632bfb96adab2aa71161cc005d9afca9c63000b0e7505429e540afeec18454e1cc00587,
  0x70c99938c7f0a200158a84a380a047de9a98751496a70a21ec020770080014251c08a0bc50ae95d4304288003a8a4ae508fbd3a9eec8da12aa8acfd9906a26094054108ba57536f23e0741f90702c69cd836cc0e86511841,
  0x5d2ba80b04b0d381d6f8415f4cb1958afcae638dabd5008000035b456204353ab601823ef4a84a99470140781caa2aa828e0a25beeaac5009594020001083b16911f03a1141f82f20e69ccfae95d4db00b21941f81c20b88,
  0xb15484ed0500000200601823ef48c21936dcea6a7524a629d912acaa2a9bac50c2a394393e02000006006b68a115881011fa9ea65e956c0114c56558b7643c28a1095432fd511d8a39695d55905bc8f81d07e2b817907,
  0x43e7f18e3195b210d7c05d1389251808a3a0c1d9d16d248d21ac10c0cc1a4145d57c819c080001083b16900f7c6b0033dd50d20030917d1d12c4334ec20c73626866000210762d202cf8c3380fba324d0b1c4a0d3313680f,
  0x248d608624943e8c0fe0280500014c2c5aca19c0000400c03047de9184326dc5b7b681e04260d1d8b4808293cf7950308b1076584768d468680d3ca5d5f6cd581a807f23980a9d23e477f2bb6c048ba5751cf6ded08c19a8,
  0x55f4742b869000018020c901823ef4810bb219f53a935819eef05dfca81b430a90b174aa9caa6b4c0d4878b10200001d99b5d2ba9b20431d8bd8b0b6f3ecd080b2fb66abe016904d22c7478b8062ebe94018f138c1c44b3a,
  0xc37655d88b0d21cc3d88016d67c0e83f1406b434800b6eaec64d8a101476cea875694dc45800162532dbabbb701a439880b3e268968242805440ab0a6841243105676e1ec0051d50e15e9baaf564ad2ce07300162c48080,
  0xace326dbabb12aa6033d65bc3755638950016dd5d9d4b9622cd0ab415a210dcd375d2ba9b78ec23e0741f907b6ca1d6936ca3b5480b1fc10063703d9f610105c43864a81384a800acf6e2dba93cf761ac2d7aca8a61502c0,
  0xceafeb2d71bab4ed61287a6e2680000400c032f48c20201a6dc5b712aa4f3dd86b0ab832a2a0b86afef7aa10ab5603989a000752e5abf12a00064db7ace1a44ade9bb230833dcb5694dedb287aa549005539a4aa7834800,
  0xe61c83480000c012dc5b70180403489a0d625549e7b13f950308721455605b08b0f60400009a00c030020100d2326db86b53019d5fd86acb5c549abb2257569b8bf50f4943580000c030020100d2326dbde918426835a98,
  0x5434754506d0ab59439aa004a00061572b0f59aab8c9b6f67ec52a7aca3294f5c3a72ad29b82504a000128b6298108968242805440ab0a6841243105676e09400095020012b9587acd55c030c9b716dd5d88b54f595500ca,
  0x58b5952c2a0194154211d4b94afc12800b3ea868eda4b4a15d578550001085b0550840005001d07e6b42a8001625302112d048500a8815614d08248620acedc21000020012b9587acd55c030c9b716dc060950d37a461025,
  0x1841e008566aae326db9d4d4e395492c5a77728895655154dd4b861b6ca1e8d04240614ec5593542138000841d8b488f81d08a0fc1790731aba57536c02c7f303841710e192a04e08400002010acd55c030c9b6f61eb9025,
  0x1936e2dbdb41620eda1a031da350b0a794ba054e911d3e477d81a807f2bed9ab6c048ba5751cf050dbda165743e7f18e3195b210d7c05d05a6a04e249460228e83076745b4923486b04303300f01e0000200601809447de9,
  0xa540280008fbd230864db70c3532a467c50f682d92c554fa9ec559306a260642e307e0ed3725d4a69971e9df3b479a608250000100600604a23c07861a98a2807800008042b304e5800943c0841d8b4b0680601823ef48c2,
  0xcbea6295019106084421981a43b0b0b6a5f6054e90f1048ba5a131c0de4104280c0006844819854d77c0500000c030025b7192042abd6601e028128caaad59553804000a2c305e058aa9e9502500023c1280a51778162aa7,
  0x16e6e40600000c013325eaa31602da061aa34874dd50cbeac54c01912b4aa9ca9f015766f09903422b54e0f01a4ba575342172a155d99b07610f1ed69b642099680a00197d4c53953f4a80c80cbd2684cc5e00da02805000,
  0xbd4012e25e9185701592b4188052c980a00001ada004b019928c5ea014a12b5db7192a4eb529803225407810516094a95e0bbf4a953090b4d7a40e0c2a3f6da9bab4028010005b3bb203008000526a686f80f000ad0d0abb,
  0xad402ad9810bb2a694fde80140004000c5774b2e62875654dc0800000d99030db7ad77aac0004516042ea00a5340280028bbc14633208002047acf0100014604058001959c1908852c04000006cc818545ddfbc0326dc5b7,
  0x17c31deab077de6540086e83c0700000400d6d14252b540a5ee61a115a5d8420d25d2ba8fb3421756907619b2c26ec3781605aabd7dadf62e3c4822fa2864e5403f917a31e0001400001b325eaa316000256bb6f6e064861,
  0x5926e2ff31c61e4dca508971cd55880ce10251190401654db94e8ff2150f8128003422b4bb0841a4ba5752e339edbcfb3421743b0cd83b2c26ecdc81608612816e3d5f6cd5b60245be1a98eb800723c56cafa31c2714008a,
  0x5ab87db88bb05643086b1605000012af60e03b2d232ec1eb2f0f84507e0bd06123154604cb19f41084b11ad517c31e0b8250002106904d1d866cb094cb48bed9a853614d082e1d80a0d803a891606a01fcaf717c31c6ae57,
  0x397301281c000010035b4b019928c5ea014a12a8d21d375432fd3aa564bd4f880a72052b4a85ad05e00e5cc04a028000251740a01280009a3ad7b11f03a1141f82f4188c4918aa1d8d6cd399633eba575623c1e21cf882d,
  0x159c5d52f4c62014651dac6a1c1900053eaf557556056000035b450801295828b419f2a859fa74ae00508f1002ead208e55f5500e57e54ea9af082500001ada2840094ac145a0cf997e9d0ba55d4e6cf880aa15469fa95,
  0xb0e0129d2b8a56ab83e2a7aa15faf0287540a893a554100abed203200001ada0045094e95c52b0140aef408f04b59f3d89fca94fea8d50cbf4e5735cc3420c826880b3e98c28a8cac6aed5a1b904a002ae08e4c758d4604d,
  0xef8dc826912be055c03175f463c1209c4888f90ca0f5b33d44510c674d609204d000094035b4008a129d2b8a5602847d87acf49abf83217498d515e058e16ae8aa057757c402acb100c80002501423ebf806b68a1293567,
  0x26c4fcd3e076d8b7c20a195f4cb1c4386c7ccac57a811643e0906574e44946dad8112d319c9df3cc26dd6b1300e609923063b6fa8eac9133c668a84ab14c0f8000351083b04c2e9250059b7aea0a20ecb0a6e3ec10d7de3d,
  0x700c5d0ca0f2102712223e5b33d44510c674d609204d00001ada28404a0129d2b80657a2f3d2b55caf6ab29ea460e2c500a1304a01aae95d4b8ce7b6f0a4058420ec09b6833e53faa197d4904aa554eee603e23e0741f907,
  0x9cd55880e610204c0008a6accecb836e09c000268130a2210e90563b01707616166abeca601809c528a010d784060003f1622fe4c788a5924298804e000210760512c2beca619b5d2ba9b79f66843c40b2f805a4118198f,
  0x1b804d900b3164528a001809ca01fcaf7caeb26ff30f112c419d10a13826db122a1aa8821f013000a494b5c80a0000678c5720138000841d85857d8b266adb9ac8e6138c40270180001444204d3a43b0b0b355f604c0c35f,
  0x2462a843b5b5baba5756233aa0b56aad81b82ec793162a6574ae10c59a3746ac0e026001572bd10814476161298bed9a84d0b8158e9013606fc4a514009c04c00051108af55704d3a4158ec05c1d85859aafb29866d632c8,
  0x23e0741f90702c69db6607432105c43864e20f8d82234f520409800bc35ed4603e00098d5128caf60600003200d6d002284a74ae295de855caf6ab038bceb200503eb4a142e659d58c04d7b0eb1d847c0e84507e2b817a0c,
  0xb6623d515d4052000035b8b6e01012d40b6ca1ea9032000ac95a5cc04a002f05d158e0600000a00801ada284a754ad5c025065752f45e757aabac5556070a7a91813a44a46950745257300c5a51304a01a8545d2ba9b7884,
  0xac000020060276dedc00a1920a41f03304a23d4953bb8973143857a6e30aeb8cd5575594fd57accd3427000acf6ced908f51777eea2c7aeea4ae20335340cc005c8b92ac81f000026028020060c34ea95e7c05368019567,
  0xa3b4904059fb176281817e55d6197352ea721882010106000157830b0c210210ec2c25157dafa6682f8639635d2ba8fb3421e21bc169047f2c5c9c9438001880000400d6dedc025a7771143afea6f79c6105c00155eb334d,
  0x7241980051d0422014f838a977606b8606f378434800192d36f086253eabaab06600018acf8800437a2ec0d76f2a6ac3062000aa6f41a13721083100009c01003013b6f6e0050c90520f819825b981582e2bbb814dedb287,
  0x536dedc03e0676d943866184aeea506600013809806b6d6dc0200a1920a6dc03e066a1e9251d060096e0066b1620010d4a1083b034d864cf4954d0b70c17a0b0b6abc2bec0a9d223a091a10f15f4c70822801b8570ac0d8,
  0x5cd7629ca8f0802106b8a7c1b8487619b076584a62fa6689d57db3517c2e196b0a684920249d80d0219aab101022cc9695a274e31c48930ca7181b4b57f21eb2bac97497f8263bb0800002019b29c1000000401404c030c9,
  0x2c2beca630a684219aab10102c805933a166568ec33566866f0960db6f6e01f0930ca7181b4b5500fe4f689bcaeb262fdfe29f1c41b000060138020060276dedc00a1920a41f03304a19a9b8c25777a6ebde7534252c3585,
  0x80012e084ebce2529c5d7bb0a3e9ca9ab0b618180060276dedc03e052028420d714f8487603b2c25317d3344eabec5f32d614d092406810cd55880811665681b1496663614003600021076029bce012e08a75f4018098d7,
  0x19367ec5d8a4c61895704900010027029009706ebde7534252c3585bb0b1c1b2f61d8cbb07e1f0921141f8ae05e830918aa10e6056eae95d47571182d5b0b54790be176c589c95d2b0431668dd1b10181b00033653824800,
  0xa702e9a854b0300001804e00801809db7b700286482907c0cc12836576032e0537b0d61543869a3a124060000800c02700400c04edbdb80143241483e0660941b0c2b814dedb287a53476920490d361aab29a55b7a01b000,
  0xaaf59ac385651778153818b817046100c000326ab58a51777ebd5e00c16deda018184aeef3da1b4a084420d714e3b0b0b6a5f4bec0a9d21b23c412342500c70820bd272561f0818000326ab5dfaf56deda5370316d943da1,
  0x1e2db0122e95d473db79f6684be9403f940ac656c8430bc0b45f657138228d43072db34c2c3f37bc1e4e29771c50635483000155eb3056517732f029254f61eab2a0030000020060276dedc03e0523240503304a1381800c,
  0x5760cc1b000b6f6d943d2406c002f4de75340cc0000400c04edbdb8ace094050c90520f806018b15559505850201701851d50f4dc615e75357a418000aac084420b7c1b8487619b076585b52754cabed9a8153a4474f79e6,
  0x802864db7b700f80c56704a0d9505860814dd43d250c1786bf28db800c14d08e0b80cef40490422105b8ec2c2da97d8153a4474788245d2d097d2807f2c70379041b0078ac01e0016dc612bb066100005b7b0a0da9b8c2,
  0x14e148218160ba3b18eb3532e6a1ec80a0016dedc2b21934de940c2bae3354e2abaac0940000401404c030c90536dedc03e018062b38250600d950586afc1029bdb650f494305e154c07808090a5c5f80f00005203003013,
  0xa6a86d201300002802006b6f6e01f2bfb3d62d5080c0000100300a0276dedc0c90520f80601803c23d495cca7771159025b6ca1d075b3b6434cb45f969b4e6955dfba966ac5a9f29aabc4c12806a0ecb0d1a5d2ba8e7884,
  0x5d47d9a151f1e21bc16904540c0dfcb1717c31c9c94380004c0000c014010035b7b700f95fdc455c04ef4580ad6a680980001401ac559354205c0000a0f0018025b7b700f95fd3b514186e200cb9805d57203bd170c602a9,
  0xa2d820181700002802006b6f6e06483e57f7315900c0276280baa1a5969543d37184aeef4de755204c0000c00d6dedc0040140f95fdcc5643240988fb019928c56bad418440037075690242af05d4a07606cb6cbd97dae9,
  0x14010035b4026a129d52b57005d575e811f60332518bd54874dd51aa197d5081ca735a00a285ad204c0000400d6d009a84a5605c478bab019929082802e00009806b680114253a5714ac0512fbd01e15e884b14a86d284d,
  0x1860bc839220380000980a0099ef2a53fcbeafe9cdcc5cc06000006b680114253a5714ad575e80140a2d059fcf8a869fe5fb48afe9cdcc0e034861817000010035b45094ac0980ab019928c521d36a841401cab01540a000,
  0x2e000035b4008a129d2b8a56abaf401e0260500c017a4c1f32fd39b0e02a9fabfb98a5ea828eaa35602d0a40382a6d201c0000297b0e43f27dc138ec3360ed7790405d88c492790582642324a08e0e4f94b603c0014b80a,
  0xa7404c050ba028078288840d8d0826e3d57a0540c17aa4d61d4553fcbeafe9cd1bb98a5c0a00000d6d002284a74ae295813014abaf401403005e9307cb0f4fea8d50cbeafd47539b98a5c0f01c54367c548c3149626b1a85,
  0x140f95fdcc56403009dc4a7605d575e85fc30154d72b0ea842aa8719605c0000a0080180a5b7b700f95fdc401832409d8aaaca841c5a555205c0001300801ada284a74ae00b814bd00e15ed560280000b80400d6d14252b,
  0x296dedc0040140f95fdcc56404e8ed58576a1e9b81c00005c020060296dedc03e02602ad059fcf8a8430d58ab80400800000c052dbdb80080281f2bfb98ac806013180aa550da4a3b56157a87a50060000060296dedc004,
  0x1401003014b6f6e01f2bf01832409aae03016408025ae20dc3e8ab04ca2c0800001401003014b6f6e01f2bf0c350d450270000400e01700c052dbdb80080281f2bfb98ac8060c90260c95d837a6f6185a07d04a0000b806,
  0xb140100001401805c0f00a038a86cf827084210363423ecba57502d62e3b0b0afb1e2fe48206f28abea8c006b6f6e00203e57f731590c9026042e02bb5595cab8d2818e2f8bf037b6d4bac289f27250e0000400009c0e017,
  0x5161872a67ccf768151174a5619f53dcb015476ca287080ad29b80a000010035aa5161873e5a02e83255152b0cf72eb0ea73a962f2a67bb6e5ac4054c06603c738c2ae36f15a00a000010580060000180501419207150804,
  0x51c1faee8ec544bd9695a201847c1f90715c0bd74aea02c1600e85dc0eb7d7d32c15e04d7900c000c217b044d56f7b178130003b17b2d202d81c208100000100107e1d8bd802dbb0360c5bd63d01800002006b55586db8c9,
  0x5226e69ce625863a951017000024010840fc686a60140000bd752e903a0fccb04523e3b1fc0105ecdb1c438640a9780999f41e99a3e0130000100300a036026fb590364a96b18130000100367cb40016dd81b01200942d52,
  0xa90a600d802cf96833f00c0283b009af65a40ecb094c5f6cd40ba8e0637771e877208a880a9d223ae018bb08b20db0122e95f42702c2d902c10c2588a63aceb1792479ed606f188218ee1ef8fa0112440400000d522a954c,
  0x4b60d2833894a41ba61817000d617561253c004bbbd6a1c04488a5b069101dd49da0ce244e801000011ac2ea5d23b16961253c06c04d900b0f3c009771c4f5a873b802296ddd00c0000100300a00b6e9499d4d03a000480f,
  0x2c10c252f805a411403f917c5704e2384967404531d1b6ce8c73072482c8b6b58690030368c70020447a10e8f330c0386e72a00400004a90ba97484a086b64e7a8ebbaef02d8118801fc0bce04a40f261bf43ac04400111,
  0xaa401c0000400c02802dbb0360240129353003cea54801013ea8e5f10008542d39a540cea608455aa3b068ecbbb58d691b2076584a636a4ea9957db3502a7488e9ef3ccdb0122e95d4dbcfb3421e2be99a205446c718cad9,
  0x526750278141d8b497b59f010016dd8ad55829574aea39f68809bf802ca896fdde5b57741180c0000180201b01200aa954c100ab2cfda254577aeeac35194a00400000c0129d52b53ea6af4080b3ea8aef5dd5875014628e,
  0x20000200a03602401007526a60078013a8020060802d60cf2fac8a72004000060080280100903601c0780852675002dbbb3e13c0a0ec5ec03019ab912c04d5103b06377aeee3d7d87480600000c0100500201206c0380f,
  0x23ac5c122e91e2be8ae94b096161403f91b23420612a278ee00b80000c47c0e84507e0bdfc196360ba57536c02081511b8870c9793d47e0220004016b06797d5e5390100000200601402401005003a6eb8d65524b6805e0c,
  0x6d484ce9017000018010141d80457b0314278f4e901c000a4cea2c502e05c00552a4aa200c00000801805005b760055f01b0120080459f09fa0c0a308b203b2952a55ecb494454912d520089612980c57de3d0ee4100a9d2
]
private def chunks0R_11 : List Nat := [
  0xb7606c012933a8a480c017bbab0d52a8ea5005c0000401402402dbb00200b4da933a8a480c01b02e070401a109e210088a502e0014d033bd00880e0000080180500900b6ec00802d36a4cea29203006c0b81c09e08442011,
  0xc5e440923cfa125c80080000d54aa628810198acfaa20300000201b01200aef5dd586a969428e5195480b80000c0100080a00b6ec0d809005a6c0b80ba754ad4901c030202cfaa2bbab0d475400160000200a013a6c00805,
  0x40055f00b00ea4d4c00f3a80600459fa3013c062a2d4e052a4662b218487601351ca217b2d207658418d634a6bed9ae3d0ee411500153a4475c037e62e091748f15f42711c14b5b212c2c016086a005f08a63a341f3b3a,
  0x6d80410ca23710e193d27190201c0000100e00400006acd9f545da0cf81841052100a0094957200e00002006014014010090376ec0b801b019ef2a551aa008142a92b0d61550563aa8a94008000080180501700b6ec0d809,
  0x48938c8a00b8d02340580000c0544260d51c9488d4c33b26e83700c2440422b87101e030000f70240400060d2c46f60900f001835500bd27315cb11bd82403000005146451f380b0000188f81d08a0fc17bf834e6c174aea,
  0x20ecb094c6d49d532afb66a054e911d3de79878b6c048ba57536f3ecd097d2807f288d8e3195b21bc0b0435f00b48265713892ce808a31cc1d9d16d248d21ac00c01f58d42db90164407bd020160015012201e00002a19,
  0x4ea7bc064e322a93e619ba0dc0423408d2eb049e580300600003004517471515a0cf94841065faa1546cf80100a0080da9204349ac388451c02c17bf800e03edcd6350a03c0000400c0080d8211083b169612c1aa3949005,
  0xe3b17b1f605ad098b9615f641078b03700270a636f5a4058c79085b22299d1246b00ec219d066ac75403072dad217c244496a2e8e2a2b419f2a855131c86511e0da4ca3ad3a87ab167f1e9e60961bd32d87c254841065f,
  0x496910c72d960e7404516d674d205903d3b33052924f9c6040000060083b17b00101f6d003a8ba38a8ad067c041542a8d9fa4ca3ad3a8550f5604000c45ada8019d20060015c038bd15c55e80c000010032ea5d200407db4,
  0x51d69c085a5b339555c08e0060000328ba38a8ad067caa00829080352423e9da8e00203eda007076974762f62c2cd57d94c5a5836a8d9f4ca261372e96de7d878e3d0ee12c0b0435f0c0d4018f3be799c031d4468648409c,
  0xc01000a8ba38a8ad059fcf9546a8020a4203eda0031080429328eb4ea1543d581000840622d006000025b4b3e00447a9206b4eed2d9951d956d3ab811c0400000600803eda28ba38a8ad067ca42082a800100623d4953b,
  0x100080302f6d14251c5b56a6eeddea4d61d47522aa0a833e5a001f57c082c3a8032d588fb3a8594d080f000a10082b156d72c08000b995016081000001000817b68a12eea8eaa19f2d02a50c74a16185fb94ac407800,
  0xa5759692e0c5240480000602623e8ed2510198acfaa202800002518ac22000d813001532a5abd024000025debbaa314755201e000020010077796d5ddaec05ed4db450803c0928c51d5480180050948808050524ac4ea012,
  0xaa397c4219800f61ac280bb5369dbca85b5002c0000600800542003b019928c561bd804d3799803608409800002a100188f0294ea95ab80577a00c00000cb0033ea70280000300f006006a92910295329dd4b0244bc15a9f,
  0x61002c002840194eaf48ac118088000063a8080ba67cb4008000004002a100928e01e04c0c01e03a02c2780b0000100dd58b4ea1c0f00000c04c01801ca81fb3d8ec330bd80e80000c01000a8401e04c0c01251c00cb5821,
  0x42060cc53abd22780580050823c0c53acaaadb53822000ae15ede803000002006002a100928e00569d4380b57ca180f57045aaf4065391dc0300000400c0054200f04004c0928e03007805802b5369d43d71044202c5683,
  0x2c253018a534eabed9ae3d0ee4100a9d223a768f7b8062edb0122e939ebe84e2d909605821858114c759d62f248f3dac0de2e4431dc4ad1f45ee493e001a0200000400c00c00a8401e0494701304002c1101e01807427880,
  0x40240b820011602b72920100000200bb680240b82002406c01003010200d084f108294088080000100300bb680240b820024016dcdba036008018010660704bd3a56d4e40465fb3e1f95160dc243b008da2610bd96903b,
  0x50800c04550cc99533de7cb400a295ab13a86600e9a1a6b530108e1030c22ab005000018040030036d33f8050040240bdbab7354010664ca99f33dda05459fa95b0856d4a9445520fc0445283303825aa400200002eda005,
  0x340280a02201000001004ac201400002b6800c0000101c0080000100602001284aa19932a67ccf76801452b56202402dcb56c19c008000080200080250800ea8664ca99ef3e5a00514c6ef5dd54aa8ed300900001800802,
  0x6a1504200700e0000100400c00d458085456833e061b3e026d4e840da2029d2b80577a00480000401400806006a2c042a2b419f32f861b3e4841101aa74060158801754e40fd5c0e06600480000c0040100300aa2e95d1c,
  0xcf99eed00190514ac038000060140300100800945921010a8ad067c0c3546a865f01201c11567a4c06943d3ab4eaf546539b50ad40380000401003005006a2d515a0cf997c30d9fb53a1036aa71014eaab52a5700e2f45e7,
  0xbbaa1004551aa0a3004000002008020050076a942008a56b6ad4822aff9533e67bb400a0040000080080180500e0056d5aab5208abf57f054192ec8080000080200100a00c03daabbcb6aeea84b520880857fafca32a8e54,
  0x53d7a40700000a03001809bd19e95c53a01e0000100900601c05806010005515a0cf8186cf9983420841981fd0969556dd801c00006001ace0340000b00a01d4900c00002004820016000040065160240000200800ed55de,
  0xc02007526b0e0415005754567c5d08055e07c0880000c0240080c010a8ad067ccbf5fa8daa702000003002002020018095456833e061bb17a036ab8a7403c0000800c0080480c5456833e061b3e03aae586b0a2000782b,
  0x6102d410aaf55b47698dd803ca3562d39020000070020140280000d00c0216000f00001004d1c01c00002009a56034000060100240600d00800800aa2b419f2a8d5001d49ac3a87b4ea3008011bae03d4f0040000240600d,
  0x100658600c0000300a0060200700201601ccc033342010000050180180400d01c03c0200900e02c05003004278cc2f63423b0080bc0ed4d6a60210316280100000a0380180a00c01c058040120040600801a278cc1a1,
  0x400200af4801000010070070020300500600a034018640020000200601ca7c020000080300680501c0273d004
]
private def tree0R : CTree := CTree.leaf 11 11 2047 63 3015 107 (tags0R_0 ++ tags0R_1 ++ tags0R_2 ++ tags0R_3 ++ tags0R_4 ++ tags0R_5) (chunks0R_0 ++ chunks0R_1 ++ chunks0R_2 ++ chunks0R_3 ++ chunks0R_4 ++ chunks0R_5 ++ chunks0R_6 ++ chunks0R_7 ++ chunks0R_8 ++ chunks0R_9 ++ chunks0R_10 ++ chunks0R_11)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0R : checkSymTree 480904 183072 autsM0R autsA0R autsB0R specs0R (cubeToCls [(43, true)]) tree0R = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0R : Refutes (480904, 183072, [(43, true)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(43, true)] hc specs0R tree0R autsMOK0R autsAOK0R autsBOK0R check0R

private theorem close0 : Refutes (480904, 183072, []) :=
  splitEdge (i := 43) (by decide) close0L close0R

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro pr hp
  change pr ∈ ([(480904, 183072)] : List (Nat × Nat)) at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ofRefutes (a := 480904) (b := 183072) close0

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1.closes
