import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy and contributors, H3 graph checker and soundness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/35a2b9cb62597dc85b7c29e289cff78d3b115ee3/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e9d1f0c6f99790afbfc6ab9d94d7b253d721b44/proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.lean
-- 24頂点のグラフに対する既存の検証器を使用し、下記の分割の辺順と判定条件に合わせた。
-- https://github.com/lefttosolve2/open-math-agents/blob/eacf946b42fdf4cd80dcf0bbb392f0ee33adf682/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean
-- 条件を固定したグラフごとに導出を生成し、Leanカーネルで各節を確認する。

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1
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

private def autsM0LL : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0LL : autsM0LL.all (isAutWord 8 m8Word) = true := by decide
private def autsA0LL : List (List Nat) := [[1, 0, 3, 2, 4, 6, 5], [2, 3, 0, 1, 4, 6, 5], [3, 2, 1, 0, 4, 5, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0LL : autsA0LL.all (isAutWord 7 746529) = true := by decide
private def autsB0LL : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0LL : autsB0LL.all (isAutWord 7 183072) = true := by decide
private def specs0LL : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (2, 0)]
private def tags0LL_0 : List Nat := [
  0x5d8710005187100049871000496710,
  0x49c710005da7100051a7100049a710,
  0x51e7100049e710005dc7100051c710,
  0x526710005a4710004a0710005de710,
  0x49881000496810005d4810005e6710,
  0x49c810004da8100049a810004d8810,
  0x526810005a4810004a08100049e810,
  0x4989100049691000494910005e6810,
  0x49e910005da9100049a910005d8910,
  0x5e691000526910005a4910004a0910,
  0x51ac10004dac1000526b1000526a10,
  0x5e6d1000526d10005e6c1000526c10,
  0x526f10005e6e1000526e10004a0e10,
  0x5146180056931000527010005e6f10,
  0x458618005966180051661800594618,
  0x5e2618004606180045e6180059c618,
  0x45a81800458818005aa618005a4618,
  0x5a4818005e2818004608180045c818,
  0x45a91800458918005aa81800568818,
  0x568918005a4918005e291800460918,
  0x526a18005a4a1800516a18005aa918,
  0x45ac18005aab1800568b18005aaa18,
  0x568d18005aac1800568c1800526c18,
  0x5aae1800568e180045ee18005aad18,
  0x569018005a5018005aaf1800568f18,
  0x4965200049452000569318005ab018,
  0x49c5200045a5200049852000458520,
  0x5e2520004605200045e5200059c520,
  0x5aa5200056852000526520005a4520,
  0x49a720005187200049672000494720,
  0x51c7200049c7200055a7200051a720,
  0x526720005a47200049e7200059c720,
  0x494920005aa72000568720005e6720,
  0x45a920005589200045892000496920,
  0x5e29200045e920004dc9200049c920,
  0x5d6a2000496a20005aa920005a4920,
  0x4a0b2000568a20005e6a200049ea20,
  0x568c20005e2c200045ac2000568b20,
  0x566d20005e2d200049ed200045ed20,
  0x568e20005e2e200045ee2000568d20,
  0x516628005693200056902000568f20,
  0x51c6280045c6280045a62800458628,
  0x5a4628005e2628004606280045e628,
  0x496828005686280056662800526628,
  0x4dc8280045c8280045a82800458828,
  0x5a4828005e2828004608280045e828,
  0x5a4b2800526a28005a4a2800496a28,
  0x5a4c2800460c280045ac2800526b28,
  0x526d28005a4d280045ed2800526c28,
  0x5a4e28004a0e2800460e280049ee28,
  0x5a502800526f28005a4f2800526e28,
  0x516730005147300056932800527028,
  0x59c7300051c7300059a73000598730,
  0x526730005a4730005207300051e730,
  0x5e2c30005e6b3000516a30005e6730,
  0x5e3030005e2f30005e2e30005e2d30,
  0x5e0b38005a4a380049ea3800569330,
  0x5a0c38005dac380059ac38005a4b38,
  0x5a4e380049ee38005a4d38005a4c38,
  0x49ea4000569338005a5038005a4f38,
  0x45ac40005a4b40005a0b40005a4a40,
  0x5e2d400045ed40005a4c40005e2c40,
  0x5e2e40004e0e400049ee40005a4d40,
  0x496a48005a5040005a4f40005a4e40,
  0x5e2c48005a4b48005a4a480055ea48,
  0x5a4d48005e2d480045ed48005a4c48,
  0x5a4f48005e2f48005a4e48005e2e48,
  0x526b50005a4b50005a5048005e3048,
  0x526f50005a4f50005e6b5000566b50,
  0x5aaf5000568f50005e6f5000566f50,
  0x5e705800527058005a505800569350,
  0x5e2d6000569358005ab05800569058,
  0x568d60005e6d6000566d60005a4d60,
  0x567060005a5060005e3060005aad60,
  0x569360005ab06000569060005e7060,
  0x568f6800526f68005a4f68005e2f68,
  0x5a4f70005e2f7000569368005aaf68,
  0x568f70005e6f7000566f7000526f70,
  0x567070005a5070005e3070005aaf70,
  0x569370005ab07000569070005e7070
]
private def tags0LL_1 : List Nat := [
  0xb106201089062010056938000569378,
  0xb9462010b1462010a94620109946201,
  0xa988201099882010bd862010b446201,
  0xb44c20109c4c2010bd8a2010b188201,
  0xaca22010a4a220109ca22010bd8c201,
  0xbd083010bc883010b5222010b4e2201,
  0xb9ca3010b1ca3010a9ca301099ca301,
  0xac4e3010bd8a3010bd0a3010bc8a301,
  0x9ca23010bd8e3010bd4e3010b44e301,
  0xbd643010bd243010aca23010a4a2301,
  0xba0c40109a0c4010920c4010bda8301,
  0xbd104010bc9040109c904010bc8c401,
  0xbda84010bd644010bd244010bd50401,
  0xb24e5010aa4e50109a4e50108a4e501,
  0xbd925010bd525010bd125010bd4e501,
  0x92506010bda85010bd645010bd24501,
  0xba506010b2506010aa506010a250601,
  0x9c926010bd906010b5106010b4d0601,
  0x9ca26010b5126010b4d26010ac92601,
  0xb5226010b4e26010aca26010a4a2601,
  0x8a507010bda86010bd646010bd24601,
  0xb2507010aa507010a25070109a50701,
  0xa4a270109ca27010b4507010ba50701,
  0x9c928010b5227010b4e27010aca2701,
  0xbd648010bd248010aca28010bd12801,
  0x6a883110bda89010bd249010bda8801,
  0x628a3110730831106ac831107288311,
  0xab1431106aca3110728a31106a8a311,
  0x730c41106acc4110728c41106a8c411,
  0xb314411073144110734c41107b0c411,
  0xb4144110b3944110b35441107354411,
  0xb356411073564110b31641107316411,
  0xab145110b41a4110b3d64110b396411,
  0xb3945110ab945110b3545110ab54511,
  0xab565110b3165110ab165110b414511,
  0xabd65110b3965110ab965110b356511,
  0xab166110ab546110ab146110b3d6511,
  0xabd66110ab966110ab5661107356611,
  0x9b544190bb1441909b1441907314419,
  0x731641909c1441909b944190bb54419,
  0xbb9841909b9841909b964190bb56419,
  0x9c1a4190bb9a4190bbd841909bd8419,
  0x6a8e5190628e5190bc1e4190bc1a419,
  0x72ce51906ace519062ce5190828e519,
  0x73145190734e51907b0e5190730e519,
  0xbc1e5190bc1a5190bbd85190bb56519,
  0x83547190735471909b1471907314719,
  0x9b98719073567190731671909b94719,
  0x7b10621072d062106ad062109bd8719,
  0x9c1a62109bd862109b9662108350621,
  0x7316821083548210735482109c1e621,
  0xbbd88210bb568210735682107b16821,
  0x6a92729062927290bc1a8210bb9a821,
  0x6ad2729062d27290829272907292729,
  0xab147290731472907ad2729072d2729,
  0xac147290ab547290835472907354729,
  0xab567290ab1672907b1672907316729,
  0xb354929073549290b3149290abd6729,
  0x73128310b3d69290b3569290b316929,
  0xab14831083528310735283107b12831,
  0x735693107b169310731693107354931,
  0x629283909c1e93109c1a93109bd8931,
  0x6ad2839062d28390829283906a92839,
  0x73548390ab148390731483907ad2839,
  0x73168390ac148390ab5483908354839,
  0xab56839073568390ab1683907b16839,
  0x7316939073549390ac1e8390abd8839,
  0x3a1020a3d894109c1e93909c1a939,
  0x621020005a102000521020004a102,
  0x5b902000539020004b9020006a102,
  0x6e1020006d9020006d10200063902,
  0x621820005a182000521820004a182,
  0x631820005b1820004b1820006a182,
  0x4ba020006e1820006d9820006b182,
  0x6db0200063a020005ba0200053a02,
  0x5c382000543820004c3820006e302,
  0x4a10a0003a10a0006538200064b82,
  0x6a10a0006210a0005a10a0005210a,
  0x5a90a0005290a0004a90a0003a90a,
  0x5390a0004b90a0006a90a0006290a
]
private def tags0LL_2 : List Nat := [
  0x5218a0004a18a0006390a0005b90a,
  0x6d18a0006a18a0006218a0005a18a,
  0x5ba0a00053a0a0006e18a0006d98a,
  0x5ba8a0004ba8a0006da0a00063a0a,
  0x4c38a0006e28a0006da8a00063a8a,
  0x6538a00064b8a0005c38a0005438a,
  0x6d2120006c212000542120004c212,
  0x6c2920005c292000542920004c292,
  0x6e2920006d2920006529200064a92,
  0x64b920005c392000543920004c392,
  0x6e5120006dc120006d41200065392,
  0x64a1a0006c21a0005421a0004c21a,
  0x64b1a0006c31a0004c31a0006e21a,
  0x6d41a0006e31a0006db1a0006531a,
  0x543a20004c3a20006e51a0006dc1a,
  0x4c32a0006e5220006dc220006d422,
  0x64b2a0006c32a0005c32a0005432a,
  0x4c3aa0006e32a0006db2a0006532a,
  0x653aa00064baa0005c3aa000543aa,
  0x6d4320006e52a0006dc2a0006d42a,
  0x470630000f0630006e5320006dc32,
  0x5c1630003c1630006306300033063,
  0x1000f38b1002718b000741630006c163,
  0x240000000c000000041800f38b,
  0x14c0000013c0000012400000034,
  0x19c000001840000017400000164,
  0x7840000056c00000564000001a4,
  0x7bc000007ac000007a400000794,
  0x9cc000009b4000009a400000994,
  0xa2c00000a1c000009fc000009e4,
  0xa7400000a6c00000a5c00000a44,
  0xac400000abc00000ab400000a84,
  0xbd400000bc400000aec00000adc,
  0xff400000c1400000c0400000bec,
  0x102c000010240000101c00001004,
  0x10740000105c0000105400001044,
  0x10c4000010b4000010a40000108c,
  0x31e0000046e000010e4000010dc
]
private def chunks0LL_0 : List Nat := [
  0xb8c0044d2e992e2002f1b8ae365000bfaf1c62ff5d59450ee2b8ee9b92e5b9ae7ba17500309c2317c2ed3b4c00bc718bfafe002f1c62f2bc800c62f1bc400c2317c270ac2400c2317c270900317c2308,
  0xa5000a96a6a9d2ca9400c5e91b2e97a611fa42cc44ec8b2541b2c00c5f08a62979c672442cc00308a451a43ee29c672b22c9452cb00317c22cbb329143e719c914a4400c5f08c3ad6b5800b4e7ea292d,
  0x5108d003179ba94c228c9a91943e97a611f9a800c22719c91946400adac64c29600294c5d1aa5e9847e8da313b502bca5400c23179a68c50270002aaaad2c9bc00c226e9be704666e00317a5295a591f,
  0x590410016459566199640018cbc6f063400632f1ba98c00143c62eb63000bc6de50d430018c6358e3855400153c60d71056110400c619b6719d3bd53002f15495355037548001c47f5e28c000262344f,
  0x64592109462bd7f2dc705b0af00175c62f1b4d8c50ee6b96e465307c1b05c1303298b21ae0559800c2317c26d3b5ad4c330d59400a51539b8ee46acc38cba331ed59000bc718559556799f0401000041,
  0x645922bce1545876141d384005d71850ef1632e6b96e465307c1b05c130312156554ab1017f5395c0454609c2869da613d460018c5d995b741d6954600175c62f150d8c552e6b96e465307c1b05c1303,
  0x63150539512ad8e002f15595509c28699870017554f1850ef16301035d50b9ae5b9194c1f06c1704c0d5655448519835458764c4f2dc470757f57185b70115d8270a1a661400bc555558375a95412146,
  0x14c0054f18631435d6f104156554e135d50b9b07b9706b930565304c0d856399266c4f5bc11654270a1a7384006316f2dc475716f001435d5995bc8c5bc00649876819b002f1559550701d68d92002f1,
  0x2f1a51539b81046acc38cee559556499b0459509c2869d0243a1623400bc6949b953c6152631435d51ab3155558370405318d643847f534d72bd542ad46b994e602e56488db917c6504e0a15c65411,
  0x54d8c9b81046acc38cee55955610b70755c0459509d8769d0243a1613800bf94363175c0301c0adfb82e1100471398411c00bc575bf9436315352700c0702b7ee0b84105107f5a96f35c8d52951100e1,
  0x46acc38cee5595514d4451d492e8ccb7f00b8301b8702384b811d4a138ab570111d19509c2861da74090e8584e002f1559550701d69474001435d5530407f1388c5b57335c7420d835dc8e13800bc694,
  0x5587460d95144275ed7a33949001755495350d8c14ef9be847bed575747038400bc55304154540d720c00bcafe5d543632f1c62dfbcf00b82f4c06e1bd702bdaf8bdc530029454ef1bf97550d8c9b810,
  0xb919411c105347f3844e55c705716859c6623155045595248d5fd7c338515ed4900294c61436326e20ee6b96e4650473844e55c705711ab30ba330b82348d0031850d8cbc55520ee6b96e46504757011,
  0x1d0ba3319509c2861da74090e8588d002f1c629454d436326e0411ab30e33b883b9ae5b919411d555347f3844e55c70571480454951cba3308d1d183655874090e85949002f15d553c614363083b9ae5,
  0x2f1a5153c61436326e23483b9ae5b919411d480411ab30e33b956554270a18769d024384f574ba3321633000a52f1c6143631539b883b9ae5b919411d485555c0441046acc38cee5594451c7f234e1,
  0xa5317c614363083b9ae5b919411d1aa6297555560a88d120635fdcd59d682f466564e10017550d5254c53be6fa11efb574cc002f1c61436308d20ee6b96e46504752155570113319564874120b857448,
  0xa531750ed35d4831c0485f08c46a98a5d7fb9ae5b919411d485555c0448d18d675a066564bd55abaa28e18a82f2204c771dd448ab00175c62f150d8cb9ae5b9194c1f06c1704c0cab2dc705b070002f1,
  0x1217f5701123707c1b05c13030414935ce3a62970a837ae83f1184d18d675a23a108661944a53159608511417c65981230282b5575c1881fc8428c8240243154ab2c86b59a412500670046002f1c618c,
  0xb4d539ba941ac83b9ae5b9194c1f06c1704c0cb2a6297555560a8101fdc023c9482cab000270a1a75ec5118c00c5ef1c61655d5539bad363143a511ab3083b9ae5b919411c7052074648f15541d5581c,
  0x7f04d11a3a374234023405c003403a7bd50000ce0dcc9500327394a0000701aba4380054e6e5d71850ef1b4d8c20ee6b96e465307c1b05c1303b301038d562ca412ac0701aba38400c5d75c62f150d8c,
  0xc188d122e4c157f538af65304100ccc0d5c1381159d6810866531592f4ce18d950701d648743c4ff12982144505f1966048c2b5575c188208e17350e9041711016ab69552abd0ccde4255075d3f90c55,
  0x1c17857c51118005d5436116c2304000318bc4ce67d9e3bd4f52c701c9795f8815c9741c42300317c6153632f150d5259575b4e949b91aa193ba5e9847ecc5555604083524370a8ee38ee6c1c7035ee5,
  0x104460018c50f1867d9e3bcce5697711994586e4146e55e2e608d542b441640230031850d8c67d9e3bcce5dd5ab7ee011ee1118702b5795f8d964d912b17857c5111800c62f167d9e3bcce5dd5a53c23,
  0x5dd972b84a6259abbc46b9870b957d5fee42b194618471255e06c0054d52637186314303d9e67cd83bd786601b129a269197bbcb75f446b9ae5b919411d5e570503658b644ac06c00bc543bb154642ed,
  0x3d9f678d81201b56d61b7c47b8163b84d91c1936457d2b01b0031850d75631535499e67cd83bd60b7c4714ee05a162be6e1366fa1c193646fb5fcac1200054d52637186314303d9e67cd83bc1b09851,
  0x5140f67d9e53d4bb9870202e5b919411c533315cbe481be9585c97419a8c5a026bf2fd08c0054d52bc7186314303d9f6782306d4f52ee61c080b957d5fee465047570815c9741c41b0015354b1850d8c,
  0x440f0015354848c618c50c0f67d9e36046b987009ae5b919411d5c5201106d4506c0063543bbeee12000c618c50ee61c2e5b919411ccc570d964d912b15fb6d675a06609800bc718631435d5535481b,
  0x1200009b18c1c4600026c62e61040006c230dc370000f20c260000f040100000fbc55608c0003ef15541b002f11214306c0fbb15463eed1040f0015354b186314306c2303d9eb9870b96e46504757148,
  0x134110440011c485204e000471215c1340011af1c0c4600041120cc124001044711c0011826107041180010594104001197550f051180010543632e41040011943633061180010543632e51040009870,
  0x3eb4ac8171c4001204e03c1b08e6e04153c229454aba0bc746497f43ce53ce719ca64980bb468531c422abc701c000a526e8a21840071002b2acead4f4700004e03c1054c74648ec3f64714c001381b,
  0x2886544a127a2973c85c3951e920650001106c4e099655d595074403810d8d8810004e03c1b08f170415354a949baba0bc7464870a5e98b328a38cf12007108a2a8e5001c00003d1b472d0b481720000,
  0x208401d192194833811c43683a5e2f4f4e53ccfbac61191c531f2bd1940003eb705ed0b454220c005d4230441b1382650d8cb4c0fc5c10a51531aca6ae9950741c2317028c7412ab498817206d0b4665,
  0xa507120c7464a8aa1d0f394f34f660ab4531f00006c111380f5d543632d304153a506b231951d19207465a28e53ce3c83c851940003c230441b13943632d3099655d71704153a506b299950741c23170,
  0x439475657f33863628d76217c65592ae82f1f022194702c0b920e97a60bd1940004153a526e43ce58a23c400830004e03f1704153a50746487120c7c47283a5d3d394f3abeb114c7c0004e03e6e04153,
  0x138480440fc22d35d995648742e17f0701d10147519675a04a231571fd4d10982141812b697a611fa18ddad26220417442d0b453f9d92a4ae57ab1201c00054c100444803c4d1382306d52a526e12717,
  0x59708a526e200814f53a9ced59a126442e39c90f20400c5ed3c22949b91f20081a1e78481299e6564b510a4a7243e86a4d39204005966aa393a2040003ed2b40171f000c5d7550c1054c2611c1b08c49,
  0x61da75e8af51c4f59d6819863564ce2bc0054c1006c231380f9b84961c270a1a74290238cec2e8c8854af00314c54ae0026ea52d3a46cf4b4ac001530400f13a94394e93b1921d0f63f4f39108300317,
  0x441b1399507474648b851c4051968128b0231710717028d671992c16898794b7000230981106c4e1240f11c486541d101921d0b851d465a1675d97f3381c6857b140b00000f11c1b08c4e1201109c28,
  0x38cf13a4f68f8cc00011a526ec20cc656a543c83964830002306c0f13b08a501054ceca94270a1872bda7b325940d05428e53a64c33000c5e6ea5308a06584650fa5e9847cb9000235d543098471240f,
  0x7440648742e147519685fd6719959338632c08c55cb9a96508f9f9800b34b1f195c6a149f078076364001380f041531d1923b0fd8f8d80001103c4ec5e6e04153a96bdafcec33195648743f483b3282,
  0x6ac200ae387301e2106b6e42b0017550c230981b11c111244e03c48648742e17f0744051d465a16719959070ce18cb0231701c84a5c52c261e338400120235d54311c2606c4e03c111198cc2049a5153,
  0x5d7080984e1240f11f170415308c1b0dd529bad36314307440648742e147519682e6a916ea53d8e9a02575fd6719959338632c08c55c7f534d70704a10982141812b58865a97b311038cf1974d948809,
  0x984903d7550c2306c4ea526ec216511c1d071921d0b851c40519685fd6719959338632c08c5c04a5c4a0500602e6a916e8095ea59402b43e7146510a0d2298d3f4fa64b49214eab9791233b80004448,
  0x120235d54311c1b1384903e6e04153c22940998c07440648742e147519685fd6719959338632c08c55c7f534d70704a10982141812b5885c07243ce59c6177b8bb440850ec52819f429cef0031704448,
  0x8d529b81d101921d0b851d465a0b9aa45ba94f63a68095d7f59c66564ce18cb0231571fd4d35c1c1284260850604ad621965c0725c65021c6a3be97b311038cf13663834c09078846c9de0e41e00011,
  0x59c66564ce18cb0231701297128140180b9aa45ba94f63a68095d571fd4d35c4260850604ad621961c81e78cee07c0104e3b081ab025fe149f97647500400044485d543c202606c4e03c471271704153,
  0x338632c08c55c7f5344260850604ad659701c97194060500a0004682f4a478a06148d329df97c4751a9d900400c2317040111202611c4903d7550c1b13a94548239b9530741c648742e147101465a17f,
  0xc228095cb907d1f4428595a5d4886a00317a526ea5e839d10f4891997c1f0017550c2312011c23170401b1380f11e940998c9b9531241d101921d0b851d465a0b9aa45ba94e9a025759c665657f0704a,
  0x12317a526ec202306c37a0257648742e17f0744051d465a167199593386a3243221e9743e71464292edc70c800120261384903c470441b08c1d101921d0b851d465a167199595fd1f0a8bd5288700317,
  0x338632c08c5c41c5c05a17ca0384560017550c230981b11c111244e03c48c5d921d0b85fc1d101475196859c665641c338632c08c5c07212971a0032181402800147c56255e20040009847044491380f,
  0x2632551925400c5f08596722e52caa2a59e6503325e4e933490954ad2ab48a4002d198ec649d18b1c950013f4aad21a8000444808d7550c2611c4903c1b1381d1d1922e147101465a04a5fd6719959,
  0x3c4706c2313848044270a17a69d8713d675a06618d593384f00153040499b8e33a4c02ea133b80046538462cf38400a1e61448d90012b4aad234c00c2317594b94b2a8a96799413a4cc954ad2ab48c9,
  0xc5c112e6a54b2569fea818d95158cc3252429284440a400140158560002306c4e03c1054e94124e909c2861da74144f51cc018ecc395032f21718c0008c1b1380f9b84f51d870a02769d05408ee18c00,
  0xc226e11e509e5334e8c0a96a918d95074b023074648b851c40519681297159c1c5c28095cb9442713b8954aed2b1ca219113b3acd184a17a8ee001254887c9891b3b800c2317a025795a7f440c000308,
  0x2c08c55c7f5344260850604ad5c5701c8f63a4b92552b4a2d2b1e6428864486b937499b38ed3fa4525400b4d4311c4859426630627a86e264a17e2a32a92382099000230984903d7550c1106c4e59717,
  0x292a92e6a59413a3ba9743c9549664981274fed1264005d54311c1b08c4912165c226ec5e940444e03ed30981054ea5aa463655921d0eea5cf33950f942794cd3a301762e17f0701d10147519675a04a,
  0x1384903c47c5c2306ea5292a918d9507440648742e147519675a0993305f2c08c1297107170281403017f5da80a5d1f0a8bd0ac2b0002b0782b0026ea52869810f3c80049522ac0ef0030859717a526e,
  0x2c01c075921d08c100b85c1475fd46339675a15716c4a1fd715344260850604c0264cc005402805f3bcf2486b93742b43cf39c5190a4bb4428348c30791c574c1e2c86b3686880801000485d54309811,
  0x18acd504a12dc2b0030804565c5e949b8012e6a5942a918d950c8cc4e8ee256974950f991274aed107800c5c115d44854c1003c269bb0808c4e06c470dc46b4d8c50e94124b9a94a495e80aa46365576,
  0x792caa063655921d0f63a483b30e33c4d80ac00c231708c2611c4903d7550c1106c4e5966ea94b90792caa0636541d2c08c1d1922e147101465a04a5c41c5c2799413a4ccc934d25b46c649e64b1d13,
  0xa91f38ebf21c2b9f2768fd38460ac366510b4c17282b0012515a850ac0007ad30070d07800006d3c270c07800c23172e4010792c95a7faa02b3c925a165f44401000111380f041539b8010aebea94b9,
  0xa5e9851c4f5d8bd3382a47c2d305ca0c800047171201054c2611c4903d7550c4e9ba9408c1b0dd0f9dc1d071921d0b851c4f2c08c5c040519681297159d571fd4d10982141962097fa5e985d8bd338f1,
  0x487130c80054c1008c4712049c5e6ea501106c4e098015d44103c466310fa341d100de648742e14713cb04257fa5e985d8bd519675a0660a8e3945fa0cc3c12dcf8b0b30f00003c11c5c4808c1b0dd7f,
  0x3d7550c2306c4ec5c1e596949bad30050fa342b4ea770741c648742e14713cb023170101465a04a5c56755c7f5344260850658823c697a611f38e7c8fc5546291c3d33c4293c47120c83c44a65482ab,
  0x12971a5e9847c2b4e83216d25260d398eb60f290b19330ac000984903d7550c2306c4e006d39ba9411d200741c648742e14713cb023170101465a04a5c567462912b133284617983c0001054c2611c49,
  0x240054953020080004d1380701c0008c060180054953014050004e134040100008c0300c0054953008020002611c4903d7550c2306c4e9ba945971743e8d9dc1d071921d0b851c4f2c08c5c04051968,
  0x6c230701c001520681a0015206419001520601800152058160001b05415001520501400152a501304c00138120480054d520380e0004e1340d0340008c0c0300054d5202c0b0004e1340a0280008c09,
  0x6c230bc2f0001b1382e0b80006c230b42d000230b02c0001b08c2a0a80006c230a4290001b138280a00006c2309c270015209425001520902400152088220004e0842100152080200001b1381d07400,
  0x415d6d31304300041118450fc0011841b4c440f80010446004430d800104265943f0d400104260f8230001b08c3606c0006c4e0d4340001b08c340cc001381b0cc32001520c4310001b138300c000,
  0x54c7b1b80054c781b00054e941d86b001539b8751a40050d8c5946f1a00050d8c1b867000491b05e00143632d31ac5800143630011a44c00049a506812c001266e19c45000411784100041006d316044,
  0x22c0050c01b4c9622000a5094218009b891214009ba9423c840017550c8c20c0050d7522c7f001435d6d32207e001435d4012187d002942147b0026e210780001054c7f1d80054c7e1d4000407d1bc00,
  0x2d4a40018c118b327c0063046b4cb22780063046004b126c0063026594aa26400630262a4970018c098a72580063026b4ca62540063026004a52500050c9f2440050c9e23c0050ed326c8c0014300497,
  0x124ca2e800124c82e400124c72e00063165318b600049314b50004930cb30018cb4cc22c80063001594bf2c40063001b4cbe2a800126942f0a90026e124ba29c00124b82980063046594b62940063046,
  0x398d100153a5010394cc0004d390ca001539b81038cc9001539b8e23200009965380c70002637cc600026378c500026b4cdd30c0009801370c200153040d730000040d42fc00040d22f800040d12f000,
  0x3e0e400046b4cf738c00118013d4e200046006d33d0e0002943ccdf0026e3c4de0026e3c0dd00153040ed0400054c103b0dc001533acda00153040ea35c0054c103a4d4000103a0d20004d39c4d00010,
  0xb4d203c400a511a3c0009b9133bc009ba9443cee001755950d3b4005d50b3b0005d5093ac005d6d341cea00175b4d063a4005d401410e80029440ce70026e408e60026ea510039400118fc1180011ad3,
  0x41c001217f418001217b414001217a410000457640c0011d694080011d684000011d673fc00045593f00011d573ec0003d4d3e00003d473dc0003d443d4005953a3d000b4d2d3cc00005654980100001,
  0x4ec0003dc84e8000ddc74b40003dc64a4000ddc549c000ddc44980003dc348c0003dc24800003dc14680003dc044c0003dbe4440003dbc43c0003dbb4380003dba4340003db842c000ddb04240004595,
  0x5480011de95440011de753c0011de15380011ddb534000ddd80dc000ddd6530000ddd452c000ddd3528000ddd25240003dd1520000ddd051c0003dcd514000ddcc5100003dcb50c000ddca4f40003dc9,
  0xa2d5f003089c95e003089c55d003089ad5c003089a55b003089a15a0001193811000119355900011805580001180157000117f556000117e95500047121f711c0011c487d9540004811df554c0011dea
]
private def chunks0LL_1 : List Nat := [
  0x984903d46098000996659800a526eb2d6c002949ba915a8009bae25a4009ba94c49680026ea531159c0059710594005941ec3c1e00317a616400317a5d6300317a416200317a3d6100317a356000317,
  0x4004a5c6c73bc62b3552284ab001185a933386cf94917234003b9603d27758d6447d624cec6b392b3bec705c0003c1703c0003cab1d0001200f234480004e03c74138001380f649460004e03d8712400,
  0x8e1de1e16d002c9a78f3486b9384003b9635911fa15609dc1d07146138a63dc4f2c0835c04009900129713fcf405c8d98d2bb48a2190ab4cd6a3bec8b25412ac000741c5184e298f713cb020d7010026,
  0x484e1c4d385a16259c1e5956d000f12b2a33bce138400074405184e298f70984f2c0833ec763e0c040d06070ff4004a10982141812b5885c1716588228c66378ee58cc9366b99452135cf99be423a055,
  0x6588228c66379635902a47cc90ad6d9f2768fc5523518afc872805f4e0ac365de558840251a0ac000acee9dc1d07146138a63dc4f2c0835c04009900129713fd635911f496852aebf21ca017d6d3c6aa,
  0xae64235d6d00146138a63dc4f40d060701d100263fd00128b020cfb1d8f810982141812b56ab3cec319338d4d94da51234003b9600741c5184e298f713cb020d70100264004a5c4ff3ec763e04260850,
  0x3e0426085065882418ee58d6440cbd338660a91f9f27688d3daac6b054213c4c25b48d504a1185205600c030000741c5184e298f713cb020d70100264004a5c4ff3ec763e0426085065882378c94c518,
  0x5c04009900129713c6aa15898afcf405c3c34e63084000741c5184e298f713cb020d70100264004a5c4ff4e1412846145cb7948150003626ce00741c5184e298f713cb020d70100264004a5c4ff3ec76,
  0x26c363d80c49685086b935e42155eb1143c3d0abad8d30ac000741c5184e298f713cb020d70100264004a5c4a33fc6659163afcd921ca017dde0f0003b9635911fa15609dc1d07146138a63dc4f2c083,
  0x16d25a1421ae4f990855186bf3643c21ca017d562111a02409000ee582773d0abad8d3184003b9609dc1d07146138a63dc4f2c0835c04009900129713fcfb1d8f81098214196208de58d6447cc90ace0,
  0x20981418ee58d6440cbd3382a47e770acd42f0d1026ab0113d52caa341508905d024003ba770acd13501d07146138a63dc4f2c0835c04009900129713fcfb1d8f8109821419620866379635902a47cc9,
  0x8ce2b25c2b0001c074405184e298f7098ff4004a13cb020cfb1d8f810982141816590658d6440cbd3382a47d3d52caa540210001d07146138a63dc4f2c0835c04009900129713fcfb1d8f81098214196,
  0x2fcdca6540af6bc3ac0c8ca383940c000ee074403082101146138a63dc4f2c0e85a9635911f9f02620cfb1d8f8301034181c3fd001284260850604ad621705c596208512f4de3249b2aa3f8e15039501,
  0x6050640cbd33866378c90842e0102b88cd0031fb0e4558c0e00da4055cb47c40c00146138a63dc4f2c2ab3a01d100c23b9635911f9d809098833ec763e0c040d06070ff4004a10982141812b588378c9,
  0x5184e298f70984f2c0833ec763e0c040d06070ff4004a10982141812b5886ce331ec210001d102ab308095184e298f7099003b9635911f9d8609f1390704f2c0835c04a5c4ff3ec763e0426085065882,
  0x5184e298f709900174ee025635911f9da7c4e67d5a81c13cb020d70129713fcfb1d8f8109821419620981419032f4ce0aaab3c4c23a00c2f8d135eb84c09d01acf3b0c6084d00ea236bcaa0840007440,
  0x4181c3fd001284260850604ad621705c596208a3198de3b9635911f3267c9d9395aa7d0796559d680aeab084f1006b9a26b6994d73e5124fc0c90ad210c5546ca21923977c7803000487130ac0007440,
  0x40d06604ad620ee58d640a91f11478212391f843089aa7b03a2554c0880058d6447e8528c663c401a2665ad9124ac6ab493e46ca21925277c93084000241d10146138a63dc2613cb020cfb1d8f830103,
  0x129713fcfb1d8f81098214196208a3198de58d6447cc935cf990855086aa9bc98089da535129fa893cc210001d10146138a63dc264004a0704f2c0835c1713fcfb1d8f81098214196208de32642154c0,
  0xf039156639086a278ed31d1c512360c043000451e2398509e0f0000741c5184e298f713cb020d70100264004a5c4a33fc667694d4483900146138a63dc0c07440099003ba7d16d6a0241c13cb020d70,
  0x16c21ae4f130cf3aaa6fa4c4301cd15114c2a8d00e9ee084000741c5184e298f713cb020d70100264004a5c49830cea3c4ee58d6447e853ec763e0c040d063fc4260850604ad62196208bd338de0a8c9,
  0x46ca2191df084000741c5184e298f713cb020d70100264004a5c4ffaaa6f2605a0e4450000c0241c074405184e298f7098ff4004a13cb020cfb1d8f81098214181659063b963591032f4ce0a91f5aa7d,
  0x8ad21551b2886477c45000ee58d6447e85030090741c5184e298f713cb020d70100264004a5c4ff3ec763e042608506588228c66378c9084ef4e6cab38f3ae68935cf9908221544500665ad9124fed2,
  0x58d6447cc9ae689484d73e6ac908224b098168550e422000ee58d6447e850241d07146138a63dc4f2c0835c04009900129713fcfb1d8f81098214196208a3198de324f1006b9a2665ad8d73e5124fe42,
  0xa8c955651156639093c27a6251030154005916344112968430001d10146138a63dc26400ff4b05a10c39000450840c0741c5184e298f713cb020d70100264004a5c4ff3ec763e0426085065882378ee,
  0x16cd40ad6859c431545f0556207965054003b9635902a47cc998e424a09e989440c05f000ee58d6447e850741c5184e298f713cb020d70100264004a5c4ff3ec763e0426085065882419032f4ce198de,
  0x2f4ce0a91f5114c2a8d00e839ab143168027b8390005b351ee0e40008845084ee58d6447e85030090741c5184e298f713cb020d70100264004a5c4ff3ec763e0426085065882419032f4ce37839ab0e1,
  0x250aa540370d00d8d60708067446251ac150000c0241c074405184e298f7098ff4004a13cb020cfb1d8f81098214181658ee58d6447e8508445088c30e4070567e3cd6a589390240041963590f713d03,
  0x20981144a3419032f4ce3782a4b098492b835c02a743451c372c950008003ba7d3bece1d8f8300f713d03418ad62163590bd3382a3241550c20008148e22939402001635911f588b03b0763e0c06202a,
  0x2f4ce0a9431309b4462d1aca451e250340d00163590bd3382a47c3432d47054003b9635911f0240c4967d4c562074403bece318f35184e298f7099001741c13cb020d70129713fcfb1d8f81098214196,
  0x13840298f74182613cff401032c04a338bd20d715c0fb1d8f81098214196604822b40c025259f5313bd62b38ec31802ab0c23a00d0ba350d01551e9e2901493c02001635911f588f713cb03b07641903,
  0x5a9624c4150001e59414000c9009071242809da713cf7398a7030ee58d6447c09c4cafa7677581259f276aad414d9313c6cfb26514ccd90340035cb38510803000c4ed7024003b9635902a47c1c07546,
  0xb640d2bc489be77580f100525ae2d29f1304c91b4c6cf989333640d000c9009071242809da713cf7398a7030ee58d6447c15051675a3132b8efc5a7d12125aacf1006b8996d2b1d3246e62b111607800,
  0x9da713cf7398a7032b92b0f15a8f33ba7d18ea0051675a0aec5848a4d63b1d1cb1141aad6447d1044a5505cf42be70aec1e000c9009071242809da713cf7398a7030ee58d6447c15051675a31307ad7,
  0x3ce9db25410080058ace3cc1e0000d3240241c490a02769c4f3dce629c0cae4f13b9635aa7d2b0143cc6359e93aaea09bd682bb16122c7472c45041e946624d52fab8af05ebf05c00034c90090712428,
  0x80f3b9635902a41d032c01d5184e20c40378a63dd06098bd3ed451d8581d1130688648c0d002c9b2141030003b9635911f3240241c270a04913da73dce629c0c036b9a14f105cef079399dc63a826f,
  0x232145c9731e873239770840005c023c8afaf83213cf51d8303b9635911fa166a0a8c3315d536d6b081b62309c5cc200004f3dca71242809da7398f5008f23246d1bc8a854200002809c1c075a105c00,
  0x506ba3c6e3a8080b000fad2b548830034270a04913caf18da7410f53debeab0e629cf44aa6c44a510c820100e411821088916fc906e60a048120004f3d47609c28411a75c9731cc8e41422000761607e,
  0x588f244112366654cc019c15b10ebb158af41c2100163491329891210e6500420000ef008f23b9635911f4e5189aa85030123cd33a2aba364804ca6204800030ee58d6447e859da6a008f20a8c9b3530,
  0xaea8a200219882f9f0f2a72bd2bc0db0ac04a92fb0437000023b9635911f3bc1207abaa2880086620be7c08285b39623c93356937502c0af00d2bc37000ee58d6447c129f0ef07802a2aba20020a16ce,
  0x23c8ee58d6447cef04a7c07a8aae8800828508401adab74fc12000023b9635911f3bc1207abaa2880086620be7c082850dd409466f4b2ac18c0db0ac04f92fb042100037008ee58d6447cef0481e,
  0xa669b4dc2000002ae8ee0496a086e358ec0b09360e532082624491596c20000ee04a7d58d640a91f98d1598a510be6f18d0740d46138a6418ce2f4c451039002b7b440f0dc003c8f1006b703d3fb4421,
  0x3c8af18eda0e8000e4125a8023c80fad01e2b2cfb16ba0802f4f80d2bebdaf13303400008ee58d6447d414bc1eae81e0001200ac4b000f0e400008213b8129f4f2ae82003eb4b102f4bc0db3caf18e6f,
  0x581e0010358d6441d46138a6418bd3382a47d410cccb51c1e000023c8ee0e40d0e90740cb05184e2990607ab44fc203a870034003b963590bd338120082a47c1e2b2ba4c82f31144078003b8129f402,
  0x4004a2c0833ec763e04260850604ad3b0c68dc200010341d46138a64181c074403dc263fd00128b020cfb1d8f810982141812b59614571198ee58d642f4125a8020a81e2b2cfae834520b25142f19471,
  0x888a11309b8400d000b020d07074405184e298f7098fb1d8f8301034181c3fd001284260850604ad620513b963590bd0496a0082a3a4241fd48480b21ee2a0900040d075184e299060701d100f7098ff,
  0x6400034ee0496a00821b8e7d3c9635902a47d0740cb00701d5184e20d70100a63dd06098ce2f4ff400fb128765c4f81098214196604822b41eb100f4fed13b4c7082cf0923725cd552011064ca34a25,
  0x5a8023c8c907ac40e40f4ac24b44013b4c73d0208debeb3c9708cd55501126cd236011000125a8023b96458c21b8c192000d03400008213b8129f56a3c8af18eabaaa6fa669b502bc4ccf4b1c6a03ed1,
  0x3c8125aa7d0366a9d819044afaf9333d2c703d2bb4402000023b96458d1b2047c0640040d075184e299060701d100f7098ff4004a2c0833ec763e04260850604ad658ee58d6447c0d9d8129f45b37a6a,
  0x2e8104321a0a4000441e13cf72a4490a02769ce73710a2e6190900003c0d440d944a7b4c162a493308000044cc078000340f0a419000024641200002b3011000025780f000025740d000ee58d6447c02,
  0xb0c130a6a2451309ea920b9b72402a1004638a0c04c00314c26d02a001334dd6105c0003c1903422ab08b13cf51d817b0c29a89144c27aa482e6dc90249bd5b81304c000441e13cf72a4490a02769ce7,
  0xb40003c0d048190b52c338bb305260a800aeebc5002200001a6e6f3d2999aabc50020002acaa86307c000440203c0d064f2092643c0221f2d14fd1e9aa76a152b4aaac3c48b99eba0801faf8910c817,
  0x502740e400088013d01f9542d0cc34000023c82404c0107c2018e5c0b43304c000cc223d2beaf5400cc009a8220880003401aee743d1129e0330000f034120644f408270a1044b02d0a8fc1985416509,
  0x340f048021151404c29b3a9d4c46397e544e446002cfb34291140003c0d088390e8439f9129e914b3c29b343a001374cd6ab202910c000343908a999d06344a7e45933a86c80a43a0000dafa78af512,
  0x2a4490a02769ce735d082ce1809c000081104a659b66c3c4f007e5bb412a11800034340883a3c44645a7a120d94cc3a0016ab20291200003c0d044454527a44112a229611aa1b112b47a7ca253011800,
  0x811034460a0249506309c13ae6b3494f00e916b10294c69f10c0004427accf0ae2b9116c74c029b383a0001109c220d0460e82d07cf1ae6b3abeb84c8f0ab443116c74c029b3828000110781313cf7,
  0x20482804c010d01f0902d9515c18cf4aae78afd254725f9d14007c000080d048130a0249515c18c43004f49beab9e255afd2544a5f9d1400a000008120a0249506304c433c41faacd34966310c00,
  0x1182d50a63024249515c18d25aae533c6b80e932458484cebf36540a0c09000120a01f0b54298c2704c340a531b28090516859c09000110881f0a02d50ad13c0275aac74ccf3abc3400011b42d23c02d,
  0x100f7114000a01109cdf10c000a027298400001d1003a0001c0a41d5c0340002420c2900013138280001351827000130741d000130701c000092c0240000940c1f0000941c13000020480d04c270a01f,
  0x4a0a41d5c45a000261d85900054114281284a0005413c6615400098293ec260002640054000263fc4f0004607c341c84e000460340f07cbb124001181f338480004009c450e826098001010611800,
  0x3c9254c69f1940018c0917d8817c000704607cad18c001845a0d082140001401c6041c0005007196184001845413c50140001844515051144001084a608610005b11454108420005b3005f000593e05b,
  0x97e6319c621aaa0b34012842d2886454862000020344607c0c570f34cebf365404e274a782a1a800008130315cb3a9f4cebf1593eaa82d004670000cb280c0001459d68c4c65ae4f13cea01980000a54,
  0x2108654d0f5449506c35820660000dafcd95028319400168341504f1544e508a2191e8154000081204d5c9525fae6633c6aaaac5634ebf3d05600002950f20306648462188000a44f150341684504865,
  0x8307d198000082809c4307a54188103f866350f69146200012150450d05a0440d09819008590a463138f21892e572541585d49531aae539f0f100457ae02d4c89d156c6196b3995164ccf0585125384b,
  0x5a02b13077aa8f1004040b5264965fae6633e53e92275474670002707802164190985f10c625a8dd38cfa91c6e0210e1a4840f20e1f83c00027078021641917c2610e45374fa9106e0210e1a47821238,
  0x85f09843078625aa543c8663443c1ac4b1ee3d3a63c8609e19800098021641910c2719cf2950d10f0625a95c8348523d0e830181ac00008610d049120190482809c4a10c1e140f2950d11896a05167,
  0x15a4735c4c000020982710c1e18a543c866320da1d46b1306d3e83c910d10f0000084910c1e5704c19e1b9109f130000082616c430795c9520d8104b250bc8864427c6d0003a1841c5a8c6356cf1ac00,
  0xeaa0100009c19008401255c0609f4e818000020985b1843c3ca541896a051675a02b320da02c751ac4c2f0676d40400eaa02c000085004848124430789b380f2950625a81459d680ad5c8721b4949f,
  0x17c26124430445b1143c3800402c3626c181896a5706e0213a438962d4691e0847ca1380c411f43b780040005b10c1e098190084012461060f2950625a81459d680ad5c2f0d119e471b8084e8966d004,
  0x2044123ca541896a051675a02b15ad9494f0aae53a7c011aac702c000084307811048183ca541896a051675a02b5703c3800491cd72b856c59253c2ab94cf1006b8b1d324cc65010001000216419,
  0x10530f89e371b20f5ff6a5f3148962a15f02c0010c1e04c1106402100493c00414c9e3721d2e21e4ec0e020000a027078021641917c2610c493c8180100b35cf991c6e0210e1a4782120e1607e85004,
  0x4a4080000c051675a313b640b000110984012419008593c0081a40b0c53b43c680200010c1e04c26124480641215045010530f89e3700b1792d7cc6002c0010c130986116c450781903c4f0704633c69,
  0x2809c4317c2612458278043f4dc1e0848385e22615060000a027164191000210c5f09849010fd370d71b005435291a4782109e8385e226150140004c1e10c2809c49064400080414c9e0200b3e416,
  0xaad2401c001840701ab8018000440216c2603c6107019160080140b3c2642f8031a4cf6c403000110085b03c1c13c5411449064612a8580200502cf0990be061b10e1a81105d7adacae4d113403ab003,
  0x20050180302cf099127175ad0e0be0301459d68c4c043f4dc275b11a47801d25346448709b00c00044451505a0d02414448048500640210049275323c26417407004e80b626154b18813b03807002ac,
  0x996c745ac406ccd4ec03002aaaad240200003c0d5a8f13ccac9be7eb1d14b127a470070000c051675a0080171300eb83c4f3a80030002809c5b044021145413c1c03c341681917c2610c1e1401212049,
  0x1533b1ec64c40700003036beaf4d9502830140000c220100004c1e10c2809c49064400080400c0514c9e058f94a403000110341f11819008401240400d345a81459d68c4caec58f001eb8ae4080042d,
  0x4c5690329da7d334880504c000482809c0312843078501181f0440d0802d97e63085424f8f935e9a9202a4780845ac4a756902c00b1c624e569b38080004f15034168110102d4c85c27455b44373c16c,
  0xb452e508a21916ab3d5145058268475489908e09058000440400c2001eba0b4133c2dab452e5a933afabd4f8130000d00c1f118190084012420995160b413b101b3353b04c0003403010209951601eba,
  0x7850ab275350f647646058000092aab1214ae6404c0000c120802d9941398c0baaaab4a80b000030442001eba04c163c2c74c569b38130004500c5a0d05413c0f034260a44e18c1308007ae85d0b6da
]
private def chunks0LL_2 : List Nat := [
  0x48648478080580001003034160042d0213e50916af6c44cd69b20080001f1180305aac0cc2a0580000c4607c0d0102d4fabd04c160a80845933a86c85a4160001200a6397cf29913f060000a02712843,
  0x150450a41e10c5f00851124400580b06c0894ebe3d02d01ca219013ae8e83e4d7175511607e11e3c2c4e589807000029513f02008000029965c0041b000120a02712843078500440b97e63998183e4d7,
  0xe1ec01400046d13c2c7b1931088001181f00c0404eac0a8394cea4b19310840000c4607c010ceac0a81300004ae8374c8f401408000020480b01d213ca644fd2b94c070001200c041683413c240a027,
  0x27c3f3963133c3892dae028070004913c1c03c610641210829168341145418c0900c3a090040340202c1601c0835c5d4865406c13b456c084e830822459333b0c6afabd01635180a04882e53d49160cf,
  0x4a4582a90d870690580000812990f24fd2b94c0b0004607c0300811048053c654ab25c0a8130e42d01e643c2d14a93f94c0a000240e82809c1e10c0417c6103c1c13c19124c53ac0530cea3e4d78ba3c,
  0x3ceab5aac8350f64c4103fa4901c0000c053c40a06d2101e9b014000081100c04028053c6643c00bb44203d0d405a5506c000100303440064021645004848124263d2beaf5403c6780603344a830c122,
  0x13c540d05aae2b94c85c274550280004803014040d05a044541140d09819008590a42798ed108a6c174f045807abeb84cc9d0556115d125384b2108654d0f544952781a0d60501c0009c2812850494f1,
  0x97d3eaf6ae08ead0c942ac8f0314eb028c33a8a2156080f89935a2e4ec9f0fc256b9590e006528060004607c48048191242f3112708c00150450480301434168070b45d496534faae4c89d1541b00005,
  0x5a0900301411184341245012012098190085917c090b407508a2028ea06e5f4faae08eb23c0061607987c6943c0e0955901c000d05a0903a0440318c4e184021000417c490240f0704f0141210819,
  0x1c090042dabeb3ae2b9028f01709d4c822ab53305c15448575384b2108654d0f2781a8480a0000200665970f1024000080104e5c00400078430a0270140301c20c4cd43d96859c145a80c040fe91407,
  0x1019008591245f0996a028f101c09ab02a0e4eb3a80198ed14c4f00313b264a52d86843d6689c78030000a027128500316a3f8100381a9280c0004f0d05a00c050100d044541142606402164270a41d,
  0xc05184341245012012098021641901c0a3c6ac0042d4aa534faae03406160881e52787c2c1a50b018000480500c5411434168070042d028f1ab12a94d3eab85d275321540d0001f118030901204440,
  0xc0201d3f0080000c0602c04000090280400c06022d13c4f4006553501600c000280500ed800c00008113c00a00006060090000600a6400800018f201c00048070240a3c40698c0c018000840c03000,
  0x200404ab001000013c4010000200c064a8020000102805acc01000010b4060000204a53008000100100400
]
private def tree0LL : CTree := CTree.leaf 10 10 1023 63 722 105 (tags0LL_0 ++ tags0LL_1 ++ tags0LL_2) (chunks0LL_0 ++ chunks0LL_1 ++ chunks0LL_2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0LL : checkSymTree 746529 183072 autsM0LL autsA0LL autsB0LL specs0LL (cubeToCls [(141, false), (99, false)]) tree0LL = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0LL : Refutes (746529, 183072, [(141, false), (99, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(141, false), (99, false)] hc specs0LL tree0LL autsMOK0LL autsAOK0LL autsBOK0LL check0LL

private def autsM0LR : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0LR : autsM0LR.all (isAutWord 8 m8Word) = true := by decide
private def autsA0LR : List (List Nat) := [[1, 0, 3, 2, 4, 6, 5], [2, 3, 0, 1, 4, 6, 5], [3, 2, 1, 0, 4, 5, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0LR : autsA0LR.all (isAutWord 7 746529) = true := by decide
private def autsB0LR : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0LR : autsB0LR.all (isAutWord 7 183072) = true := by decide
private def specs0LR : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (2, 0)]
private def tags0LR_0 : List Nat := [
  0x5d6710005167100049671000494710,
  0x49a710005d87100051871000498710,
  0x51c7100049c710005da7100051a710,
  0x5de7100051e7100049e710005dc710,
  0x5a4710005e071000520710004a0710,
  0x4d68100049681000494810005e6710,
  0x49a810004d88100049881000516810,
  0x4dc8100049c8100051a810004da810,
  0x520810004a08100049e8100051c810,
  0x494910005e681000526810005a4810,
  0x4d891000498910004d691000496910,
  0x51c9100049c910004da9100049a910,
  0x5a4910004a09100049e910005dc910,
  0x4d6a1000496a10005e691000526910,
  0x51ea100049ea10005d6a1000516a10,
  0x526b1000520b10005e6a1000526a10,
  0x5dac100051ac100049ac10005e6b10,
  0x5e6c1000526c1000520c10004a0c10,
  0x5e6d1000526d100051ed100049ed10,
  0x4a0e10005dee100051ee100049ee10,
  0x5e6e1000526e10005e0e1000520e10,
  0x5e701000527010005e6f1000526f10,
  0x594618005146180045461800569310,
  0x558618005186180045861800456618,
  0x59a6180051a6180045a61800598618,
  0x59c6180055c6180051c6180045c618,
  0x5a0618004606180051e6180045e618,
  0x5aa61800568618005a4618005e2618,
  0x594818005148180049481800454818,
  0x45a818004988180045881800456818,
  0x45e8180059c8180049c8180045c818,
  0x568818005a4818005e281800460818,
  0x5149180049491800454918005aa818,
  0x458918003589180045691800554918,
  0x55a9180045a9180055891800498918,
  0x45e9180055c9180049c9180045c918,
  0x566918005a4918005e291800460918,
  0x596a1800516a18005aa91800568918,
  0x460b18005aaa1800568a180051ea18,
  0x45ac18005aab1800568b1800520b18,
  0x59ac180055ac180051ac180049ac18,
  0x568c18005a0c1800520c1800460c18,
  0x5aad1800568d180045ed18005aac18,
  0x568e1800520e1800460e180059ee18,
  0x569018005aaf1800568f18005aae18,
  0x4945200045452000569318005ab018,
  0x498520004585200045652000514520,
  0x45c5200051a5200049a5200045a520,
  0x4605200045e5200059c5200049c520,
  0x56652000526520005a4520005e2520,
  0x496720005d472000494720005aa520,
  0x5d8720005187200049872000516720,
  0x49c7200059a7200051a7200049a720,
  0x49e720005dc7200059c7200051c720,
  0x5a4720005a072000520720004a0720,
  0x45492000568720005e672000526720,
  0x45892000456920004d492000494920,
  0x45c9200049a9200045a92000498920,
  0x4609200045e920004dc9200049c920,
  0x566920005a4920005e2920004a0920,
  0x496a2000456a20005aa92000568920,
  0x49ea2000556a2000516a20004d6a20,
  0x568a20005e6a20005e2a20005dea20,
  0x5e2b2000520b20004a0b2000460b20,
  0x51ac200049ac200045ac2000568b20,
  0x5e2c20004a0c2000460c200055ac20,
  0x5e2d200045ed2000568c20005e6c20,
  0x55ee200051ee200045ee2000568d20,
  0x5e0e2000520e20004a0e2000460e20,
  0x5aae2000568e20005e6e20005e2e20,
  0x5e302000568f20005a4f20005e2f20,
  0x514628004946280045462800569020,
  0x45a628005186280045862800456628,
  0x45e6280051c6280045c6280051a628,
  0x5a4628005e2628004606280051e628,
  0x456828004948280045482800526628,
  0x49a8280045a8280049882800458828,
  0x45e8280049c8280045c828004da828,
  0x5a4828005e2828004608280049e828,
  0x49ea2800516a28004d6a2800496a28
]
private def tags0LR_1 : List Nat := [
  0x5a4b2800460b2800526a28005a4a28,
  0x4dac280049ac280045ac2800526b28,
  0x4a0c2800460c280059ac280051ac28,
  0x45ed2800526c28005a4c28005a0c28,
  0x4dee280045ee2800526d28005a4d28,
  0x520e28004a0e2800460e280051ee28,
  0x526f28005a4f2800526e28005a4e28,
  0x4947300056932800527028005a5028,
  0x59673000516730005d473000514730,
  0x5d8730005987300051873000498730,
  0x49c730005da7300059a7300051a730,
  0x49e730005dc7300059c7300051c730,
  0x5a073000520730005de7300051e730,
  0x5aa730005e673000526730005a4730,
  0x55ea300051ea3000596a3000516a30,
  0x5e6a3000566a30005e2a30005dea30,
  0x45ac30005e2b3000460b30005aaa30,
  0x460c30005dac300059ac300051ac30,
  0x5aac30005e6c30005e2c30005a0c30,
  0x5e2d300055ed300051ed300045ed30,
  0x520e3000460e30005dee300051ee30,
  0x5e3030005e2f30005aae30005e2e30,
  0x49ea3800516a3800496a3800569330,
  0x5a4b3800520b38005a4a38005dea38,
  0x520c38004a0c380051ac380049ac38,
  0x5a4d380059ed38005a4c38005a0c38,
  0x59ee380051ee380049ee38005aad38,
  0x5a4e38005a0e3800520e38005dee38,
  0x569338005a5038005a4f38005aae38,
  0x4dea400049ea4000516a4000496a40,
  0x4e0b40004a0b4000460b40005a4a40,
  0x45ac40005a4b40005e2b40005a0b40,
  0x4a0c4000460c40004dac400049ac40,
  0x5a4c40005e2c40005a0c40004e0c40,
  0x5a4d40005e2d400045ed4000566c40,
  0x460e400059ee40004dee400045ee40,
  0x5a4e40005e2e40004e0e40004a0e40,
  0x5a5040005e3040005a4f40005e2f40,
  0x556a48004d6a4800496a4800456a48,
  0x5a4a48005e2a480055ea480049ea48,
  0x566b48005a4b48005e2b4800460b48,
  0x560c480055ac480049ac480045ac48,
  0x5aac4800566c48005a4c48005e2c48,
  0x5e2d480055ed480049ed480045ed48,
  0x45ee48005aad4800566d48005a4d48,
  0x4a0e4800460e48005dee480049ee48,
  0x566e48005a4e48005e2e48005e0e48,
  0x5e3048005a4f48005e2f48005aae48,
  0x5a4b50005e2b50005ab048005a5048,
  0x568b50005e6b5000566b5000526b50,
  0x526f50005a4f50005e2f50005aab50,
  0x5aaf5000568f50005e6f5000566f50,
  0x527058005a5058005e305800569350,
  0x5ab05800569058005e705800567058,
  0x526d60005a4d60005e2d6000569358,
  0x5aad6000568d60005e6d6000566d60,
  0x56706000527060005a5060005e3060,
  0x569360005ab06000569060005e7060,
  0x5e6f6800526f68005a4f68005e2f68,
  0x5e2f7000569368005aaf6800568f68,
  0x5e6f7000566f7000526f70005a4f70,
  0x5a5070005e3070005aaf7000568f70,
  0x569070005e70700056707000527070,
  0x5693800056937800569370005ab070,
  0xb1062010a9062010990620108906201,
  0xa988201099882010b94620109946201,
  0x9ca22010b4cc2010b44c2010b188201,
  0xb5222010b4e22010aca22010a4a2201,
  0x99ca3010bd083010bc8830109c88301,
  0xbd4a3010bc8a3010b9ca3010b1ca301,
  0xa4a230109ca23010b44e3010bd8a301,
  0xbda83010bd643010bd243010aca2301,
  0x9c8c4010ba0c40109a0c4010920c401,
  0xac9040109c904010bc8c4010a48c401,
  0xbd244010bd904010bd504010bd10401,
  0x9a4e50108a4e5010bda84010bd64401,
  0xbc925010ba4e5010b24e5010aa4e501,
  0xbd645010bd925010bd525010bd12501,
  0xa25060109a50601092506010bda8501,
  0x9c926010b4d06010ba506010aa50601
]
private def tags0LR_2 : List Nat := [
  0x9ca26010bd126010b4d26010bc92601,
  0xb5226010b4e26010aca26010a4a2601,
  0x9a5070108a507010bda86010bd24601,
  0xa4a270109ca27010b2507010a250701,
  0xbd128010b5227010b4e27010aca2701,
  0xbda88010bd648010bd248010bd52801,
  0x62883110bda89010bd649010bd24901,
  0x62c8311082883110728831106a88311,
  0x83c83110734831107b0831107308311,
  0x62ca3110728a31106a8a3110628a311,
  0x730a31107aca311072ca31106aca311,
  0xb314311073143110834a3110734a311,
  0xb398311073163110b39431107354311,
  0x728c41106a8c4110628c4110b3d8311,
  0x7acc411072cc41106acc411062cc411,
  0x834c4110734c41107b0c4110730c411,
  0xb3144110ab1441107314411083cc411,
  0xb3544110ab544110835441107354411,
  0xb3164110b4144110ac144110b394411,
  0xb39a4110abd84110b3964110b356411,
  0xb3145110ab14511073145110b41a411,
  0xb3545110ab545110835451107354511,
  0xb4145110ac145110b3945110ab94511,
  0xb3165110ab1651107b1651107316511,
  0xab965110b3565110ab5651107356511,
  0xab985110b3d65110abd65110b396511,
  0xab9a5110b3d85110abd85110b398511,
  0xac1e5110b41a5110ac1a5110b39a511,
  0xb3146110ab14611073146110b41e511,
  0xab946110ab546110835461107354611,
  0x7b16611073166110ac146110b394611,
  0xab966110ab56611073566110ab16611,
  0xabd86110b3986110ab986110abd6611,
  0x9b144190ac5ca110ac1e6110ac1a611,
  0x9b5441908354419073544190bb14419,
  0x9c144190bb9441909b944190bb54419,
  0xbb1641909b1641907b1641907316419,
  0xbb5641909b564190935641907356419,
  0x9c964190bbd641909bd641909b96419,
  0xbbd841909bd84190bb9841909b98419,
  0xbc1a41909c1a4190bb9a41909b9a419,
  0x6a8e5190628e5190bc1e41909c1e419,
  0x730e519072ce519062ce5190728e519,
  0xbb1451907314519083ce5190734e519,
  0x73165190bb945190bb5451907354519,
  0xbb56519073565190bb1651907b16519,
  0xbbd85190bb985190bbd65190bb96519,
  0x73147190bc1e5190bc1a5190bb9a519,
  0x9b54719083547190735471909b14719,
  0x7b167190731671909c1471909b94719,
  0x9b9671909b567190735671909b16719,
  0x9c1a71909bd871909b9871909bd6719,
  0x62906210b4dcc190b4dcb1909c1e719,
  0x62d0621082906210729062106a90621,
  0x731062107ad0621072d062106ad0621,
  0x83d0621083506210735062107b10621,
  0x9b546210735462109b1462107314621,
  0x735662109b1662107b1662107316621,
  0x9bd66210a39662109b9662109b56621,
  0xbb148210ab148210731482109b9a621,
  0x73168210bc148210835482107354821,
  0xbb56821073568210bb1682107b16821,
  0xbb9a8210bb988210ac968210bbd6821,
  0xbda08210bc1e82109c1e8210bc1a821,
  0x62927290bda0f210b4dcc210bd9eb21,
  0x62d2729082927290729272906a92729,
  0x731272907ad2729072d272906ad2729,
  0x83d2729083527290735272907b12729,
  0x8354729073547290ab1472907314729,
  0x73167290ac147290ab947290ab54729,
  0xab987290abd67290735672907b16729,
  0xb314929073149290ac1e7290ab9a729,
  0xb3949290b354929073549290bb14929,
  0x7b16929073169290b4149290bb94929,
  0xbb569290b356929073569290b316929,
  0xb3989290b3d69290bb969290b396929,
  0xbb9a9290b39a9290b3d89290bb98929,
  0xbd5ec290b41e9290bc1a9290b41a929,
  0x62d2831082928310729283106292831,
  0x731283107ad2831072d283106ad2831
]
private def tags0LR_3 : List Nat := [
  0xab92831083528310735283107b12831,
  0x73548310b3148310ab1483107314831,
  0x7b168310ac148310ab9483108354831,
  0xab988310abd6831073568310ab16831,
  0xa31493109b14931073149310abd8831,
  0xa39493109b949310a35493107354931,
  0xa31693109b1693107b1693107316931,
  0x9bd693109b9693109b5693107356931,
  0x9b9a93109bd89310a39893109b98931,
  0x9c1e9310a41a93109c1a9310a39a931,
  0x6a928390629283909c9cb310ac1e931,
  0x6ad2839062d28390829283907292839,
  0x735283907b1283907312839072d2839,
  0xa314839073148390a39283908352839,
  0xab5483908354839073548390ab14839,
  0x73168390ac148390ab948390a394839,
  0xabd88390ab988390735683909b16839,
  0x9b14939073149390ac1a8390ab9a839,
  0x731693909c1493909b9493907354939,
  0x9b9693909b5693909b1693907b16939,
  0x9c1e93909bd893909b9893909bd6939,
  0x73549410a3149410731494109c60a39,
  0x7b16941073169410a39494108354941,
  0xa3969410a3569410bb169410a316941,
  0xbb989410a3989410a3d69410bb96941,
  0xbc1e9410bb9a9410a39a9410a3d8941,
  0x4a1020003a1020b51cc490b4dab49,
  0x6a102000621020005a10200052102,
  0x639020005b902000539020004b902,
  0x6d9020006d1020006510200064902,
  0x521820004a1820003a1820006e102,
  0x3b1820006a182000621820005a182,
  0x631820005b182000531820004b182,
  0x5b982000539820004b9820006b182,
  0x6d9820006d1820006498200063982,
  0x5ba0200053a020004ba020006e182,
  0x6da020006d20200064a0200063a02,
  0x5bb0200053b020004bb020006e202,
  0x6db020006d30200064b0200063b02,
  0x5c382000543820004c3820006e302,
  0x4a10a0004210a0006538200064b82,
  0x6a10a0006210a0005a10a0005210a,
  0x5a90a0005290a0004a90a0004290a,
  0x5410a0004c10a0006a90a0006290a,
  0x6510a0006490a0006c10a0005c10a,
  0x4218a0006e10a0006d90a0006d10a,
  0x6218a0005a18a0005218a0004a18a,
  0x5c18a0005418a0004c18a0006a18a,
  0x6d18a0006518a0006498a0006c18a,
  0x5420a0004c20a0006e18a0006d98a,
  0x6520a00064a0a0006c20a0005c20a,
  0x4c28a0006e20a0006da0a0006d20a,
  0x64a8a0006c28a0005c28a0005428a,
  0x6e28a0006da8a0006d28a0006528a,
  0x4c2120006e50a0006dc0a0006d40a,
  0x6521200064a120006c21200054212,
  0x4ba920006e2120006da120006d212,
  0x542920004c2920005ba9200053a92,
  0x6d2920006529200064a920005c292,
  0x543920004c3920006e2920006da92,
  0x6d4120006539200064b920005c392,
  0x5421a0004c21a0006e5120006dc12,
  0x6d21a0006521a00064a1a0006c21a,
  0x4c31a0005bb1a0006e21a0006da1a,
  0x6531a00064b1a0006c31a0005431a,
  0x4c39a0006e31a0006db1a0006d31a,
  0x6539a00064b9a0005c39a0005439a,
  0x4c3a20006e51a0006dc1a0006d41a,
  0x653a200064ba20005c3a2000543a2,
  0x4bb2a0006e5220006dc220006d422,
  0x4c32a00063b2a0005bb2a00053b2a,
  0x6532a00064b2a0006c32a0005c32a,
  0x543aa0004c3aa0006e32a0006db2a,
  0x6d42a000653aa00064baa0005c3aa,
  0x543b20004c3b20006e52a0006dc2a,
  0x6d432000653b200064bb20005c3b2,
  0x71063000650630006e5320006dc32,
  0x40c02d28b0c01b28b0007c663,
  0x12400000034000000240000000c,
  0x174000001640000014c0000013c
]
private def tags0LR_4 : List Nat := [
  0x564000001a40000019c00000184,
  0x9b4000009a4000009940000056c,
  0xa1c000009fc000009e4000009cc,
  0xa6c00000a5c00000a4400000a2c,
  0xabc00000ab400000a8400000a74,
  0xbc400000aec00000adc00000ac4,
  0xc1400000c0400000bec00000bd4,
  0x10440000102c0000101400000ffc,
  0x11040000106c0000106400001054,
  0x1144000011240000111c00001114,
  0x11840000116c0000116400001154,
  0x11cc000011bc000011ac0000119c,
  0x121c00001214000011f4000011ec,
  0x124c000012340000122c00001224,
  0x127c000012740000126c00001264,
  0x12ac0000129c000012940000128c,
  0x12dc000012d4000012c4000012b4,
  0x133c0000132c00001324000012ec,
  0x13740000135c0000135400001344,
  0x46d0000139c0000138c00001384,
  0x31e
]
private def chunks0LR_0 : List Nat := [
  0x8dc8a5054fc437112432049fa00236c394093f0005219b73480054d9a1344004d09a33491f4d000141a7e4fd51600289d06aa345137a8b4833f27ed039fd3fe80501a049bc00506aa344e89800a0d54683d0700154683506,
  0x46f1a27e00042688a36d0200154280d33a3b47a8fd209a73527e5219cd39d194fc00082d1543ea02002a8533a4684910c688dc8d11da294153f105a2a89b3f0004df9f888a7e000aa14ce8ed1ea3f48118a389a548d09221,
  0x4248863acec001112432049ca002a7ce39c800271ce49ca8fe718009d73b276a409d6002a82124428de345140011aaa2d030008c680d010014ce814d29c548d14a0a88b3f400550a674768f51fa413f680cfca0534909221,
  0x1de002a84ef9e484912a3b8d11800043743489622c5f00151a2f45e00117a2fc604231780054a95f2c0004af9612c5144af00132264cca45f32000550a6b4ea9bd38a74002a84e2424886375230008d10722c87f3b400550,
  0xa6e96c0024e4b69380025b4b89745b25b00096a835044b400120d51a0a968005069f090520800508a154319933200126d512ea1b92d24e00154547a905226d126800a0c93126a4e0b2930000c61b89ca588000683bc49a44,
  0x4e695849273000906a8a5a526a49255009ff3f9459765144ac369774aca100025a4829bc6ea6e18a3b86f2734ba002a8a4d49941925287510051492932ec928004648d520a76cea4188c915c3c4b8002a8524a674e69a538,
  0x4941b6804ff9fca2e8e51ba354668c508a1342a85d0ca1b43a87a7348c05523a4b1ba9746f25318d2c52aa7906944a88a5f12c2d938a452be1f80055148296a8326fa013fe7f28ba3946e8d519a301b43f0924fc1b40026f,
  0x4ab3ecda06e0da2492f25f48c9593c89616c05538a452be1b80024a1241f83f00049a9303f0dc0289243f0004df546832414b54027fcfe5174728dd1aa334609593b18a98c49000a0e96a8326f48354526a4c508a49499b4,
  0x8b318a30c7e40b26503a128ba4ec0024d8bc678f01417084b0000c92be90d2a0b61920012302604ea614b13c0fe96495800aa29284906d4ac91949293508055238dd1bc9b06280049a906a8a5a49c5d4964f99f4a4949a72,
  0xdc47c97bc723e0012645e05020d5827e0009362f19e3c0505c32730013c278a404e40022f53b4b718a3093b8fc88902cc093285a784f148094c0050649e9402ca2f0965496ba4b000934d01e3288e20ba8008bd5429da5b,
  0x4994192c2785240512824f48c2d92f12b5180d84a276128001269513507c5c728a00113624a1a510001269a03c6511c5287001542a454950c0012601f0f4a9d428008bc935263c702c1c97a02b00afc80f87a54ea100045e,
  0x4994184906d48c9580aa9202894013296528a609593c4bc97d2c88112aa5548800aa2935265061241b52325602aa480a250534a653a0355184ad2f25f12a9d0001994941b9480008991210d28f0010ba1ea204f0002a8a4d,
  0x4ae000cca6fa274552700033296a83d084940012d241aa2a2e7f4ffa006652524e332001482910da09d2329100141ea8d06a2696937a414989368ad16a2f3e67d4fba114268550ba194368750f1241b6882574ae002a8a4d,
  0x51693a86a4a00092aa8d06a189280006d1249592b0000da2492324600092945a4ea169280028b1242480028b0da1b40024e4b545d27000494968ccd0a4940012ba90516001272414b5459270004949bd20d09494000cca57,
  0x49a93036892524051278364a00d53aa9b4e837077a444bc97c4b0b64ec950af8ef0014192624daa2959278145245dc6f2471bc0012b27b5185dd3d8004de6644788d8a023c0024a49893687a4a00092937a41a1c9280024a,
  0xa0c9192824f8de11c244b419200145a46aa2935265060da2494901449e0d9280354eaa6d3a05919024d2ca60488324792761900012355149a9328306d1243bd4901449e0d92f25f16c9452a0c81e09d86400051691aa8d06,
  0x280954929318aa380a86e0683793326c2ee375320dd000905378ee1bca046f000a0c9592328b1241b62f25749e9400a859256a301b0351909d14da7548624d2ca602822da30c624a8509480005169392d122262d7078000,
  0x49892836a5712493c0a2925266d06286e04a0d13d0dda254452f25f16c90922a5d18c9553c8962be9c4128004ae1f8628c50015468324c4ae9352b24f028a3812a9352498658a5d48e5dcbb28904a00126d5148c95d26256,
  0x4ae4c4994af1bc0012b24649a9306280400400e4c803000906a828b4b42e890b651ba002a828b4b4e9dec92118c000628250b216400014a0c94062800068935260140280000ad515240d00002548c9580a81500141926d51,
  0x1a0006280c01800126a4c01602c002464ac0280500018a02404800498934040080009192b00700e0006280600c0012624d00a014002464ac010020004989340100200093126c5e002004003a71bcf02119232ec0012725a,
  0x4a0740e8004980700e00004a06c0d8004980680d00018a0640c80004a0600c00049805c0b8004991780b0160009192b0130260006281202400126a4c022044002464ac0400800018a03c0780049a9300700e0009192b00d,
  0x9301682d0000941602c0009301582b0000941502a000930148290009322f0280500012302504e09c0002518a0981300018a0901200049808c118004980881100018a0841080004a0801000049807c0f80018a0780f000,
  0x4a3141e83d0003141e03c0011792603b0760012303a07400062839072000128380700012645e06e0dc0024604a0d81b00004a3141a835000930198330009301903200091818831000314180300009301782f0000941702e,
  0x98000128c509612c000c50941280024c0921240024604a1202400004a31423847000314230460009302284500091822044000314218430009302104200091812841082000128c5080100000c507e0fc0024604a0f81f000,
  0xba000cca8b0b41680002548c1602c00004a3142b857000918128560ac000128c50aa1540024604a1502a00004a314298530009182905200031428851000930280500009182784f0003142704e0009302684d0009181284c,
  0x3329383e07c000665270790f2000cca4e0f01e00024e3321d83b00033293aa80750ea0022f0720e4000cca4e0e21c4001995161ac35800332a2c34869000665458650ca000cca8b0c4188001995161782f000332a2ea805d,
  0x15c000cc8aa154000cc8a514a000cc8a0140000ccd50138270001994de244488003329bc480900006653788d11a000cca6f11622c001994de220440003329bea808610c0022f083106000cca6f1042080019949c1f43e800,
  0x4ac32c6580049b178650ca0009052d0c418800120a5a18630c00257182304002414b4300600004ae2f85f0004829685e8bd00095c5e0bc0009052d0bb17600120a5aaa02e85d0004af1785c0b80009052d0b716e000cc8ae,
  0x4829bea80e31c60022f0e11c200120a6f1c03800003449a3706e00006836c6d80049a3646c80049a3606c0004ac35c6b8000683586b00049a3506a00006834c6980049a344688004ac3406800049a3386700049a33066000,
  0x20c4180024120440800241aa0400800004835407e8fd0009047d0fa0011787c0f80011787a0f4000906a80f31e600137a411dc3b8002414de3b0760004829bc758eb000905378e81d000120a6f1cc398002414de39072000,
  0x4b4a2c941280009694592624c0012d28b2484900025a516488910004b4a2ea81212420012d28b23c47800241238470002412324640024122a454002412224440024121c438002412184300024121642c0024121042000241,
  0x2780012d24e2744e8002572724e40025a49c4e09c0004ae4dc9b8004b49389b13600095c9a134000969271332660012b9322640012d24e2624c40025a49d5409813000095e2f12f25e0012d24e25c4b80025a5164a895000,
  0x2ae0012d1562ac0012d1532a60012b9512a20012d1502a00012b94e29c0012b94c2980012d14b2960012b94728e0012d14628c0012b9442880012d55028650c002578bc504a08004af178a014000095e2f13d27a0012b93c,
  0x934b8170000958b796f0000d0b716e000934b616c000958b596b0000d0b516a000958b41680000d0b3967000934b29650000d0b2164000958b11620009362f1602c00012b95d2ba0012b95b2b60012b9592b20012b957,
  0x3346600028b33065c0028b32e6540028b32a64c0028b3266400028b3206340028b31a6280028b3146200028b3106100028b30860c0028baa060cc1000517540c117e000a2cbf1780000d0bc1770000d0ba174000958b9172,
  0x4ac6b4d50000686b0d480049a6a8d40000686a4d380049a0d0d41a60000d0d39a50009341a1a63460001a1a5342001269a3340001269a133c001268343406740024d8bc0d0cf19c000958ce99a0009362f19c33200126c5e,
  0x39670c0024e3947000024e38e6f80024e3866e80024e3806e40024eaa06f8db80049d540dd1b5001178dc9b4001178db9b3001178da9b20009341a1b3362001268343646c0000343626bc0024d0686c0d68000686bcd6000,
  0x4de7b4f10004de7a4f08004de794f00004df540f11df0009bea81e13ba0022f1e03b4001379df3b20022f1dd3ae0022f1da3aa00137d503b274c0024e3ae7400024e3aa7340024e3a672c0024e3a07280024e39a71c0024e,
  0x2a951220000da94921800028925210000b292109000028911058000b290d02000aa0849018008bc82d000008bc810ff000aa080cfd0004de800fb8004de7f8fa0004de7e8f80004de7dcf68004de7d0f48004de7c0f2800,
  0x4b00000a2b54ac0000a2b44aa0000a2b24a80000a2b04a40000aa8c4a00004927949e0004927749c0004927649a000492754980000aa7049400036a6049200036a5f49000036a5e48e000368924b29180006d12496122800,
  0x4f40002cad74f20000a2d44ee0002cad34ec0000a2d14ea0000a2d04e00002cacf4de0000a2ce4d80000a2cd4cc0000a2cc4c80000a2cb4c20002caca4c00000a2c94be0000a2c84bc0002cac74ba0000a2c44b20002cac3,
  0x58e0002caea5880000a2e95860002cae856a0000a2e75680002cae65640000a2e55600002cae45340000a2e35320002cae252a0000a2e05260002cadf5240000a2dc51c0002cadb5180000a2da5120002cad95020000a2d8,
  0x5b40002cb005b20002caff5b00002cafd5ae0002cafa5a80000a2f95a60002caf85a20002caf75a00000a2f459e0002caf359c0000a2f159a0002caf05980000a2ef5960002caee5940000a2ed5920002caec5900000a2eb,
  0x1b5912eb0001b5902ea0001b58f2e90001b58dae80001b58c2e70001b58a2e60001b587ae50001b586ae40001b584ae30014182cb070b20002cb065c40002cb055c00002cb045be0000a3035b80002cb025b60002cb01,
  0x5fe0003689267cbf40006d124cf57d0000da2499e2f90001b44933b5f000036892674bdc0006d124ce57a0000da2499c2f30001b4493365e200036892666bc00006d124cc9778000da249982ee0001b5932ed0001b5922ec,
  0x249d631e000249d2b1b000249d0b18000055a8b14000055a830f000055a7b0d000055a7309000055a6b07000055a6306000055a5b05000055a4b04000055a3303000055a2b02000055a2301000055a0b000001b44933f,
  0x560a33f00005609b3e0000560933d00005608b3c0000560833b00005607b3a0000560733900005605b38000056053360000560433300005600b32000249dc330000249db326000249da324000249d8b22000249d7320,
  0x117aa3ba100117aa135100117a9e35000117a9db4f0015429b34e00117a9834d00117a96b4c00154294b4b00154293b49001542933460015428f3450015428ea5a0009052d4f748200120a5a4af3d9a2000aa20560ab41,
  0x5080000a2844fc0012b91f23e0000a27e4e60012b8344e692c000144965d4000344ae5d49600006895c9612b00095c128920da314958c500095c3706e00095c3f07e00117a72bb100117a80bae00117a7e3ac001542a43a5,
  0x4ae00127c6151250877800278ee8979b47483240024f172385d23ba3682e4000145200500001419232000015190054000151de248002571240954882500009545a741280000a86d1242503680006895d450340000d12ba87,
  0x27893d2307f48e9205b24425a1bd090151029f44b2820dca0232c2d2f2324140955283b934a43172a34b185d243281791670c2ca94e0de24420a11caf1de670da3f71a895ceac783cc86ca3bb3172001d69fe8f0798a3baa,
  0x5a4fdd2b8d44e80009e2460fe92040a4f48e2d92215f2ee259274d79a87c1d69fe12a0d9280264f83b813a633265d8da19c4861f83712d500fb4648d424118c15a575bab481ca710009c53ea4d2ee3b83f2432ee0014b298,
  0xfc1b84a8264f84b54028d77c4c03a9764e20a1411c805668d3a3f7240351e2a570c2b75950034e200257cb43c2a08001b43384f12307f49020527a4716c910af97712c938772430fc1b81b0954a00993e12d500720159a3,
  0x5009a9468dc4dc37d411c81ca0acd18b97ee3513a2a00531e0f321b976ecc92934784a1c000e30c22a55cbf90528224d2740012823293c48c1fd2408149e91c5b2442be5dc4b24e9af350f80ee06c94013a633266d0ce243,
  0xdc0d84aa5004c9f096a8004e98e118de3912be5a49d310351c63ed00e0a1692f2240a280013c48c1fd2408149e91c5b2442be5dc4b24e3be21871ca085b1966bcd43e03b81b25004e98cc99b433890c3f06e12a0993e12d,
  0x28eea9388009410b49e2460fe92040a4f48e2d92215f2ee259274d79a87c0770364a009d319934861f83709504c9f096a80514a09438e50569c45c87f0010b4da19c2789183fa4810293d238b648857cbb89649c3b92187e,
  0x2cd2d8b300001402666a8700009813a965304f1230c549091c4d09b8c4268004c81dc0d9280c54861f83702604ea594c13c49e9292424748c2043827d12a9f096a8051aa70650e170ce88069e5116b5666b28012a08001e6,
  0xd9280c549091c13027530a589e2461023b92187e0e09f44aa4a49e57e5c4232ea0825ba8a000ee5f59662d00025ccd50988fa5b9670000d92802618a92123827530a589e2461023b92187e0e09f44aa8d4f898cb3968,
  0x49493cafa692cc48c914b3a490ac30c32538269409178ca25d48879162a243f87f000acda3803522000770364a03152187e0dc09813a965304f127a4a49091d230810e09f44aa7c25aa00650e170ca400000d01802e6aa8b,
  0x5606802bf24fa00230c62422ed8000ee06c94062a430fc1b81302752ca609e24f49492123a461021c13e8954f84b54000102c0a1f6bb4000b09690364a009862a4848e09d4c296278918408ee4861f83827d12aa353e212,
  0x49c0000b07254ef1c000254a0054492044920d50906f4f82013409405020d42a850000952803553625123a49126924000c0183341dc0001dc0d9280c54861f83702604ea594c13c49e9292424748c2043827d12a9f096a80,
  0xa483a06004808f2ce50c0129d02128036058c881600004e0994c296279020000e818091927a4e1dc0d92824a04e3141315f5309a5242431029a88ba819ac2686a2a74fa1e60080049e9184a24949c24d240b612c9112695f,
  0x9ae940d682704c9f54c2963a80b0005240590c65934ea6a014740c029d0212803606a2480a8944929314da044da0ac5b322718e7c95a4476c57d40c3349a259058d69af0fa2a8b043688153cce106110862514ba3ec16000,
  0x4a0928138c504d0214c24749090d2324f1021f8af9770dc2554027c25a2500000577149299ba14b6a19a7d4b0855316acd128c351c64010003b81b25018a90c1302752ca626acd71a87513ea5d0003a29202c49d0041b4d5,
  0x368ca5aa05c8140004a0ee06c94062a437184c45d9229911e25b94681c795d11d5818ea866121260d620780099d33517c0e000e399688b8160004a02b00ae31404c828cb5543b8e65a22e0500008451d6aa8000025077036,
  0x4ea604097712a9f0772430fca58978b86a84808f462338171a04100002501b25004c315242474950212795f48c09d4c0812ee255468ee4861f94b02b00ae3098bf21764894840a03e0819e84808f2da0784228e86d3d19c,
  0x1281081580533901d2802604ea58978c549091d2540849e57d232981025dc4aa8d1be2d99eb0209011e5b42d15286c8bc667f2824ee20681921c0113d533048000940020a203c110000d92802618a92123a4a81093cafa46,
  0x8140004a02b1803a002b8c2442ec988ee06c94062a437e41e608c0a17009813a9625ed503f40848c4792424749493cafa981025dc4aa7c2411882e4104d49a42114782607c10412824001588a088e28855c2d59045e09800,
  0x16e479aa11f0002507402b00a301c61317e41e45d9228223b81b25049409c62826810a614b24749090d2324f1021f8af97712a9f146c0a25e2e20835424047a3119c0b901e094c828d02c50287562a740f8e68f04f4eabaa,
  0x1764c5f907981409524a4e4a05381a89202a9314da044249b5258b60de4553e0804d04f08fc14501320a340b5aa02a674cd5f42ae0500004207e6ac140014cdd0a5b50cd3ea5a80a9807e68c120009109791f4ca31d28814,
  0xb1218dc12482d2802718a0994c2474909f04a9771020b0002431249420424f18a09c6e26e4d4d10bb97700090d368c502a94121800129028740050570447711504a0b12841406a9f0160001283a00282b822301c6122,
  0x2ee255468df4950212795f822e300f82067a11e59c3268845d4546508451d3ca1d8f30ed02a8a000e593c43d43a6725b84228e9e9a2000134ed99499c4da0004925004a3b8138c549037105826530205352694bb3588ba5d,
  0x8651942d8976aa6ca0acb368e2a62f000124940130c549091c128ee1b882c13a981025dc4aa8d19858dacc15000b5605a876880004a40aa483007402b00afc83c8924a09b6198251dc09c62a481b882c132981029a934a47,
  0x822301c607e1b824905a50494094138c504d020772905309a523a4849e204af9774d425546a6d866a2953a8050245da20bd2484ce2f1d45126d02e3550580029234ea6a4cc920bd1249420424f18a921238dc4171e25c149,
  0x49091c77027530204bb8954f890c5c29625e1e46e26e0fc92a920e8822301c60472470c59eb54820508104620b8d10a4843144ab5a2000879108230a6226a7da20009672c823a8a0002507402b00afc816079815491a7535,
  0x1703152424748ca604097712a9f127a7d6890c8903548223713728d0f302e2f4b149450a30861338d004dc33862258382b75a03990ea207670ecea0204babd4c9ab7000618c6ccf962000b48d2012ade2f00006c940130c5,
  0x6c80b000094056300740057190294514e49c0d92802618a921238ee48c09d4c0812ee25546a7d0f3491a7535816adc2128756e0004a40aa48d3a9aa8a05630074005718539270ee4861f81b25004e98c132960340b0978bc,
  0x3645d421aa78ca25d02c1560afbc459d57aaadc00094056014740c071902a9234ea6aa28a724649e93877036486941250dc17809c628264dca593ea9848e9206381a0582045c17712a9f096b448645089043156e2f492148,
  0xaaddaa8ca1c2fad5b8001280b0740d44ba35c4925004c09d348c549091c6e20b530204bb89551a3553e24a81093caf8b60fc1c13199352c068069332482f415805180058979b45eb00544bb68c3188212875a31e25c0b1,
  0x49e57d4b00d0563000b12f36900544bb68c4a042d8b154ed54000941249292840849e57c62a4848e09813a96530371058ca1c22e1c23eb28c058da524512eda312810b62c553b440002504925004c09d4b01a2664905e82b
]
private def chunks0LR_1 : List Nat := [
  0x6c800071886668484983598140004a3648c50b61e19c0b852421beb64e0a05129d6c80004a28d4f816cb0beb050a9c3cc2378017c91b276c80004a0924a009862a4848e0b0740d44ba35c6e20b04ea604097712a9f125408,
  0x1b82486a20b4a0974138c504d020068d7530a5931a6948e9212788103464cbb8954f8a346aab7688d55b252423d004a302873eadc000944f84cc920bd6c84823142d8786702e149086fac1429d116289e1079814e9dee921,
  0x56e90c7711504a9252725006a0552629b4082d92215f49a259058d6688518a728a56e0004a4d704a9401aa9b49c0ac0292b6450be2ac3e09086da7a5b76d1863127847d19102a07937264963440002501602b00a3a06007e,
  0x530204bb8963fc7549ebab7560013e42385a1e4902ad5ea189b2000128adc160e8181020a72505140d81a89202a9252629b4868108a8b648857d2689641635a6bc2f946768a0848434e8a4fcbe3e68fa5eb550000b0740c0,
  0x4ea580d298368fac7082818a92123a461025dc4aa7c49e9286e26e18e57c368bc084a010db6408e48de03540f248156c3c116289d5c8880238c431df6272690cbab000ea9ec9218020004a24649c0d9280c54903b813027,
  0x8525d83caad66e10e16c6512ea9d8614230c000af86d1744849813d7b2ef89187985b1955394512ec5e14800495005d51232424f632bdd5aa514c304b85261800062116ea9ee92182a0004a24e1dc90cce0050560d928026,
  0x4f80acbb07955acdc2134f97096c21c618c5194a109754eeac0009449c0d92802618a921238ee48c09d4c0812ee2553e09652c06927a4a486371370c72be1b43f02b00a670da3eb050385d5cb88f07f8eac1530c7947340e,
  0x78048e650004f8484983586ec48c222d56c93240009400a0ac0d42951a37d3e0c72be1b60abab174484983d977cfbc919220f30b632d2455a4fca299b76c10943aa7970e544b84b21ac5dd58001280040b0287d70a400094,
  0x494619d58e310c77e648629caaa814ba58f0e84212808c4bd49018600090c6e26e18e57c3687e2424c1ac3760c248c24465626516728001280ad4b01a9941e402c29486371370bc55acdc214c99713397390d9920013e423,
  0x4ea580d4ca0f2928772431b89b86395f0da2f0718863bf324502e6090c4dd5aaa2424c1ac4c900025014840910eac0009405693d270364a009813a96034315242471dc9194c0812ee2566507900b0a53e26a486371370bc,
  0x73ea9ca288512ee558b90d6aa0004a2b70580ac740c06aa91927a4e1dc0d921a501b8350138c504c9b92ea9852c98d23a4801a2040d1932ee9a84aa8d1ab3283c98651448a64c157b24842eb3730c0004a1220560d928026,
  0x1d030077115689354d6cc9000250158c030c3a1d39301740b145ab700a370490d44169412525d04e314134081aea614b26348e9212788103464c5b0c72be5dd35429836fbe0a8df0f2ab4212879711e02184b27a66216c65,
  0xa0ac1302752c06a14a4a81093caf8dc416a6040921261395d2c78911269d084228ab5497b6427e11e3143c338fae769dc55afe458a1f5913b4000924a031523a4816c1883c35914440d89ced000250ea93d73f3940002c,
  0x1bf3da72ced8f0ec02121b592adc0009410c0141581a8533d8ea82973eaa89787982d3d8000944f80ac02c78911268212195aab85b200308ec102fbc00f2ab4310a25eb0f0904f60002504925004a77c430e318a92123895,
  0x2eea344aa5d00061a64a431b824905a5004e3141329848e9204097712a9b946ab756e0004a02c51661a64a431b882c4925018a92013027530204bb89648e255350b61d03512ea6332702127a9604a9295b82b180d54ef8c7,
  0x4088485b06f4889f0af88049a9a04b01a4170a46b34428e53a17ca32821216ac9f0a69080002c1d0300c32b74ba90c7711504ad11280d602a90905a044241c0c30001b82486a20b4a0974138c504c35d4c26948e920408d5,
  0x8c50b61e0471571215bbd9242608bd2e193600c203396720004a24312494062a481b882c13027530204bb8253be754ee49a56e0026acd735a9740009430d3202102c056014740c04ba90c7711504a9252725006a0552629b,
  0x4ca59cf92f170d5db9beb2c4d540041c71a4e5a200012890c4925004c315242471b882c13a981025dc4aa8d4f801415a960350a60424f4c61fa99b46a4b1028a4c808451c910bb994a003c9ca25e2e156b736a8588903eb,
  0x1b882c13a981025dc4aa8d4f898cc9911a283a0603a718c2e8909303106102f41b7de72801b5539f38d181c721cdfcc2000128249280c548e09813a9653075e0e34439e0889c9aa1b13a97cabc0d473c0024312494013a63,
  0x97732ca9381000e7c97beb339186311426880004a243124940129df10c38c62a4848e09813a961b87564d1cf3ae4e4d49aa1b13a9c1b815d02c90c4e1352001c6bf32724e4004e39268c0e78001ae90c4925004c31524247,
  0x12932127ac370286c16cbb996ecca9186000250740c000a0ac16186990d1a99c400854968a111484974068d74863704920b4a0928138c504d0214c2964c69212788103464cbb896672d11c09843520b00024f990ec10dac9,
  0x1b882c13a981025dc4aa8d12c92a0424f2be0b40404971e6b2793b542e0491528c59a50024800a6710088b46a4b4506ba431b89b84925004c3152424741609d4c0812ee255468d512d0212500d0583a0601863086a4c2000,
  0x5090c4925081093d2502618a921238dc41609d4c0812ee2553e12d12c9b8638250fc034719df3ba7555bc8893473e2421930c0b424bb34370aa17c6729e5e9b3849000b55569201570f0c300012890c4925004c31524247,
  0x124940130c549091d05827530204bb89551a3553e263327021278d401a0b0740c0990d1a99d2530851c910bb994bc83c8497b30049085d05acdd6a98624112216c3c1342894e04900025299b46a4a2ec91440297320a3d14,
  0x1249420424f49409862a4848e37105827530204bb8954f84b5370c716c53c91b136ce2a090c3366e280c30001293283c8284f8b5556b640c5054a7af51c6218ef9d52412224d43c432289899840002506ba431c20a06e26e,
  0x48e098128e33be754e79d71b026652c2538ec48003126903606c00015426652a42000251218924a009862a4848e37105827530204bb8954f902127825247004718863be7555b9d3911268c321930c0009005b54e6a400243,
  0x51aa58018177de61800094486249280c549091c6e20b04c09d4c0812ee2560424f4c664e650791783841428d4f89b9250c716c0943f1473080b4c342d8ca6a5791229661854e09756600d893aa7de4c0c2000128249280c5,
  0x502492802618a921238dc41609d4c0812ee2553e2633270212787e1793283c9848f0754c33120baf649192285b196598970c2a70c2000566aa890bd924648830cb3624001218924a009862a4848e37105827530204bb895,
  0x530205352472ee255468df4f90212785f18cf01792b73a61e4d4c2d8c42a0ce3f90c2001218924a009862a4848e37105827530204bb8954f81f83085e0bf2cc2f8000ba1d4433d98361e5560610bc17e59b39000251218e1,
  0x332e9e0d9300920004a2431b89b84925004e3152420b04ca6040a6a48e5dc4aa8d1be92a0424f18e2d94b0251c677ceaab793473e442193ae4e4ccbf92148a189999000251218924a009813a96050b48978dc4dc3152420b,
  0x96184718863be7555bc9a8f12210c81c62eff086849000319ec9492421759b861000250140d7486371370924a009862a4848e82c13a981025dc4aa8d1aa9f13199352c3503f00d0583a060049308b4897b390c2ab03cc23,
  0x966318542b7866610000941ae90c708281b89b84925004e3152420b04ca6040a6a48e5dc4aa8d1be3553e24a81093c638b64c664d4b0251a81f80682c1d0300248ce2cc68de02f24b21e4d499c36817216c3c538288d12b1,
  0xf22c4cc976092000bb121260ef8bb0001280a1218924a009862a4848e37105827530204bb8954f82583f0704c664e0424f04a77ceaab73a673d689d7280481d9462400664002431249401302752c37862a4848e1d82fd24,
  0x31523a4816c1d40c3050300009093077c664000940501c15a88a5382142e2d13080004a0281ae90c6e26e124940130c549091d05827530204bb89551a3553e0964c664e0424f52c034160e81801246f1c85a4ec0c22ac,
  0x96c14c2000128665218e51c20a04925004c315242471b882c13a981025dc4aa8d4f892a0424f2be2d94b07e1bc721692c34b261058aac0ec2282fd249672ca19af21344821e0a2438ac404add006061df4200ba10182818,
  0xba66472a9604a1f9692dd25e100c229c654598d1bc54b2170c20004862492802604ea589785d332315242471b882d4c0812ee25546a7c12c1f8380b681093c4408a0bf4916dc3378a269db1202f50b61e3ad1442c558809,
  0x94062a474902d92530469052025c1555ad900025018a91d240b6674c1445b4800090c4925004c315242471b882c13a981025dc4aa7c0fc16c2e4626720004a243124940130c549091c6e20b04ea604097712aa353e163,
  0x4e2d3e644b84b6e044408a0beb6e19af276c5e52bc2d162524513370300004a243124940130c549091c6e20b04ea604097712aa353e1630ba664708280fc1c20424f04a9b94e085673179792d12cc48c5c8b16c8aa820381,
  0x8cb2200badd5f648cc2000486249280c549091c6e20b04c09d4c0812ee25531a961d06080c49b933080df8180002502e8c01d00b00c19948639470828124940130c549091c6e20b04ea604097712a9f04b07e0e102127984,
  0x4a009862a4848e37105827530204bb8954f902127a960583a060199030ef8c22578f0799d53dd268496130180001d5218924a009c62a481b882c132981029a92540849e57d4b26e02e6fd552fb56017c58aa05344052b800,
  0x1025dc4aa7c25aa35370c75a4ab09f85f85b0f17db672d200d0e33a802000a392424ab4a2393f7060004a1e64e2ea9561241114d5a7381000251218e526095dd2c787429c4f32ac754f7444124a4ad18c200012890c72892,
  0x49091c6e20b04ea604097712aa353e40849e98d4b24a0fce963c3a13ccf75c08ba28ae0e009326b048c9105f85b2cda729c27f4d44bad5962acc0484b006ce9c18004862492525081093ca28ba04c315242471b882c13a98,
  0x18a921238dc41609d4c0812ee25546a7c81093d318254949b83f13d28aa9d69082672bc8b312324417e16cb369c25e9aab30070065c45e6c9004000944a0094b31e628ef756acb1012d9200800128611218e5124940130c5,
  0x12a9f13507e0e102127a964dc4ca0dc2d8c448d793580b84054e3cd11506c00243124940130c549091c6e20b04ea604097712aa353e40849e095371a95e5178b305f53825d55003080d920d8001280a1218e170624928026,
  0x48e37105827530204bb89551a9f03f07016d02127a9669f3225c25b836b496eaac0061004408a0bf0cd7909a76c480ff42d144ac40484b60a279e6c6c39084236984000251218e5124940130c549091c6e20b04ea6040977,
  0x96f0cc4d3b6538b9158b0c3fc17e4da0779b1b64ac943467202522d39cb7e02171094001002109c73a5183cd000f75d51257060004a2431c20a2009847020004a1843ccf75d53812494ccc2000706611218924a009862a48,
  0x2ee2553e26332702127b818cb1ea4404a7bae0cc293d5e4a9c2d33930a0004a0794863946e26e124940138c549082c132981029a92397712aa346fa7c495021278c70fc1c05b29604a799a7cc84b6780f28e611733a071e7,
  0x18a921238dc41609d4c0812ee25546a7c81093d2526e2a4cea2f0092f2ce616a9c5622896f8004862492840849e92a32c7a91126c251fe75518631149284b48e70001281e5218e10502492802618a921238dc41609d4c081,
  0x11703982c5e012ce5589ce0004842eaaa08090c4925004c315242471b882c13a981025dc4aa8d006ea96fadf000251218924a009862a4848e37105827530204bb8954f902127c3c9706a538af255817dc080048624928026,
  0x50249280274c664c160e8180060c29ce0300004a2431c224928025a48764410883c2b8d6f80012890c4925004e98cc9879242e04130c549091c6e20b530204bb89551a175550033043953e0b604a9b8e70405be79a641e5,
  0x538b9989b393c2bc9a752586659a9ab495408a29400385b2cda58d813272252a30a544383e237222dfdba9b50300015614729ecde16a42702001218924a0315240dc41609813a981025dc4408a866614000944863956f8e1,
  0x8f1220e7d354507986c42d7aa9089218d744bcc9f8490002506ba431b89b84925004c3152424741609d4c0812ee255468d5495021278c716c98cc9a9604a3500682c050384248e55be060718863be7555bc8893473d0c985,
  0x4e800146c3c8342883cab101212d82a4200025040c2d8cb2ccbc9a33909d09f80012890c728924a0094ef8861c609862a4848e37105827530204bb89551a2d93199381093c4d33930abc9732a02cc78401bab052c11a7433,
  0x5a51e0f3147744124000944863944925004a77c430dc4dc09c62a484160994c0814d491cbb89551a37d3e0b681093d4b24a0fc2202f9855e4ed8ce1b427e9d20d0796ea00dd5a4227e001552fb242dd400120422b4a1894f,
  0x326a587284902c4fc4505f30ab6ddb3cd4e8bedba9210f22c5dd2b02f41240003775726a43a099312511a27400021871aa006eeae443130730b60d14f0f2ab09f80012890c728861c6249280274c664c2493f538a805c029,
  0x73e4bc9014085b189210a83388001da7458e68ce43f9076001e927c780379cf92f24106a0d8005f6dd4908795baf0099401000251218924a0094ef88618a921238dc41609813a981025dc4aa6e495021278c70fc1c05b263,
  0x10c3713702718a92105826530205352472ee255468df81093d2527c25a31d3199352c17de9339802eac14c7891106c3c83b17851d210393520ec000861c70b61e14f144d9d9b9214840004a02939eead4680310c9f05b24f,
  0x54132a14b4e85a00dd58290f34d58247839eabc6c0997032949823021c1f1bc8d800090c4925018a921238dc41609813a981025dc4aa6e495021278c716ca59e941b6721e5562af1780589f93f00025024a43124940129df,
  0x41609d4c0812ee2553e26332702127a960583a0600490764fc6c2ac73e1e497bba8344801d80012890c4925004a598ef8861c609862a4848e37105827530204bb89551a9f05b26332702127a964940b0740c01784c891123,
  0x5540de4449a2f210080c2d62653c248004862492802604ea595613218a921238dc416a604097712aa353e40849e0943f16624448e14b4e85b19557d3512ec48019867df1e09814766f054248004862492802618a921238dc,
  0x6e53e4442d072360002af5e4ce5210005f6acc2e93f0002501bc789109c4200ba242d9c6c0004862492802618a921238dc41609d4c0812ee2553e26a4dc92a0424f18e2d931a962ec1e5560bc092f49ecb39242174c12af,
  0x52c094990d80f266538cb88f04fd793395382e07a2822930b6329796b095c6c0004f80581bc1a774bec1e9822f31864d9fe27e0004a2431ca2492840849e928130c549091c6e20b04ea604097712a9f096a6e18e4fd210d8,
  0xb6001218924a0315242471b882c13027530204bb8954c664e0424f52c36156079332b749f81606f06a440391b00013e2d25e44bc9041a27e0004a24312494013a633261247282618a921238dc416a604097712a9f20424f,
  0x4f81f83840849ea58160c02469c632c7827e5e45cbba1626d168bb6172000ccbbe4ae4fc0009433290c4925004a5987282618a921238dc41609d4c0812ee2553e40849ea5800816834ee82d92064e48d38c658f05e5df257,
  0x41609813a981025dc4aa960f216c5cc1a8c46d02d8000f290c4925004c315242471b882c13a981025dc4aa7c81093d4b02c1d03005cad225e481dd0b90002507407933290c728924a009862a4848e37105827530204bb895,
  0x964fc000947aabf8f308b50e12d80a570002525c4b13ccf549f8001289420424f55848e32c2d2452cc1296618a91d579a912eacc018401732e2589e67aa2e4003640125a57a8b90003007402c09290c4925018a921238dc,
  0x12e4fc902579712c4f33dd0920004a243124940130c549091c6e20b04ea604097712aa345b2577babf8f308b50e12d80a5700090c4925004c315242471b882c13a981025dc4aa7c0c649198a570004fd2b8632485a556b01,
  0x2c2ca05c8001290f25c47a2405e5ec8883ccd39d13dda6a4902d8001280ed218924a009862a4848e37105827530204bb89551a9f05b2633270212787e0583a0600491b016d56122246d3a59c2d8cb4d45c80107a0e55985d,
  0xc212c9fafb1b12209e837706128c20002421759b93f000251218b8124940130c549091c6e20b04ea604097712aa357d803080ce8f347827a0dcc20d800090c4925004c315242471b882c13a981025dc4aa8d4f902127920,
  0x1702492802618a921238dc41609d4c0812ee25546a63326ab49f809096bec6c3dd9101281b837000ce5218924a009862a4848e37105827530204bb89551a9f13199381093d4b0632485a45cc2d8c4670da3288342e03caad,
  0x30af341b8bf2a44cca4b0c0940255883e5c8795eebe4242608bd2dd937260202349280dc000944862e06e26e1249292840849e31c62a474902d98607904c09d4b12f4c664c12bec3cc7963c2e407c738250d80940003ca43,
  0x4949420424f18e31523a4816c82d110a74e4c8c3080094d39a73a3f0940002fa431249420424f04e98cc982618a921238dc416a604097712a9f02d98467292896a8d4dc31c5b29604a1f8978b824106a16c620f2288ce061,
  0x85b194bc8870009f0bb0c67b21e4a485d54edd616c6507229c00094486249280c54903710582604ea60409774c664c3f0e8110228c2d2576cf35a4d286961291852a46e446710618da7f8bd4787ba7983080048637137092,
  0x1b882d4c0812ee2553e03b09217c2db3952c0941618406e21e0ab317441e4f28e6836184f340e06e0019c85f4862492802618a921238dc41609d4c0812ee2553e26332702127a964949b8160e81802fca90a70c221c513dd,
  0x46e444e537f06e0002485f07690c4925004c315242471b882c13a981025dc4aa7c4c664e0424f52c3a06005b06f321a35251105d8633d90f251c9f8a285b194bc837000250600e84862492840849e09d3199304c31524247,
  0x9a209c6282653091d240812ee255468d50300de9253374296d4334fa975300c000486249280c54903710582604ea60409774c664d4b02c1d01242f8377a4bc84408a30a059a752576cf35dd53569212a9423021c71da5d2a,
  0x8cf27cce1fe316fae454871a0400c104157221c0009405020d538610009555614e0b60029253374296d4334fa97530248004ba90c6e0921a882d372509ac09c6282622ea612426a1020ec0000d1ae90c6e0921a882d37250,
  0x966400c1041176ae450800129344248140ee2260b39f0e453a17c673fd1e0509476621dc000941dc92412a5002a8105b0924a3344248144c40d54da4c48857d268964241bd3e0804d0a0d273c70b61dc4486173e53a51c2f,
  0x2a2490224906a84837a7c1009a043c1416c946688490289894da4e0ee285cfb2f3d41ca17c673fd1e0f33a28304d00a0001dc095280355360550224c4922d92215f49a2590906f506938a74a385f19da99fe31653e45487,
  0x1dc0952725002a2490224906a84837a7c1009a09e24c16c9114d95f49a25905a414ca1b93fa8394719e4f9093fc62e4548720060820ab910e0004a4d10930be2ac6187c68cf514e4371e09648f91681c3b8001283b812a50
]
private def chunks0LR_2 : List Nat := [
  0x29f2cc2f0a14ca90528a6278eee4c043b43c5225f40e7447c4538000161b8b62dc1420004a1a33d453895b9f87d1490d94269f1892d887000250770254a00550203553693924cd647c2c03b9da02821cd19ea29c4ac0a000,
  0x29d189691421040004a24e04a9401aa9b02a8112624916c910afa4d12c02d2e8b00b68f9058924241bd3e0804d04f1418879470be4f94163629c44a51482994370a14fe62c4380012891043c2f28327e5180b4a0249cf932,
  0x56a0581f1eb1150c52a9880f2195dd2dc3030f4f3ba28304cc9a4c81420004a1a33d4538958890010be1f21b4f0d3ddb25b10e0004a00b04a9401aa9b02a8112624916c910afa4d12c9392ea3e16021c141da4a90be29082,
  0x744050004b296653c6a8001284c8a3ba205ab55640161190595687917e0004a0a728e799d10a70007f9d2ba199029d04c669007acf3cb27445185380085ca061e9eb07c79e18ba228c29c004673fce95d0815424811cfad2,
  0x1263b81b2484a0258138262eea6040818000250160e81800612e83b1dc09524a4e4a00d449015498a6d0221216c1bd2227c50657c4024d4d0259058d602802c410873b45058d88994719c508a717f3206aa1a97d338f9946,
  0x55ec201f08c000e181b25004c315242471dc90c6e20b04ea604097712a9f20424f52c4c8910bc170d509026e0fc1c10928d1be928af9e180f05c414c828e679c732d73a2304100028c86a0599e3453344100012892d2324e,
  0x7c2b6c100930000d92840849e9286a92204c09d4b1321dc90c5e42f5306d131c673fce95d099c70cfb45c0796a8ce4414a36e12d8c994f93e2301008c0000d9280c548e9205b40849e928772431b89b86387e4161c16d8a8,
  0x1dc90cff3a5742302644402222945f8a38911ed048bf000cb5858d117e000a394699029c0042e8cc8245080006c9420424f4943544412204c315242471dc90c6e20b04ea604097712a9f09687e0e098e51cb632653c543c0,
  0x81093c1302752c3b92187e4950be339fe74ae840a02c1d03005e1321aa488460281c2ad99c97a538220498a71ac1e432bc0118000440ee06c94013a631d03005fa1a140be8c9bd91c6219ac337260358000a106c94062a48,
  0x1d0d3a92c33a6a26904bcd6931b24d04aa50440c11df460d2defceaa5410459237222b5d769660be2b9a00930000d9284081d03000a42f03119c160a1118ec1618933c32ca59a2811800251cb60a88a24f8930002501b250,
  0x1025dc4aa7c25a1f83832c2cc3584d339870b381403e7ae360000364a031523a4816c3b921b2f6042e171a9c07c358000ee06c94013a6332702127a4a04c3152424748637105a981025dc4aa7c25a1f8382123fce95d099c,
  0x1800500c4673fce95d099c058ec1618e50a927d140933c22206c079768fb470a9c134ce44c4384ecb38b33f72130ee3ca0727cbc44980043870a5dbc87f45a8848001280d92840849e928130c549091c772431b882c13a98,
  0x70e69b38ba2200004a0364a0315242471dc90c6e20b04c09d4c0812ee2560424f769329f6bc51103859ca9c2120004a0ee06c94013a6318a9212187e1b882c382124dc2308bcd73272812540849e57e1782652ca60da0e8,
  0x1dc90c6e20b04ea604097712aa353e2963690212787e3fce95d099c6522e1aa17a2410f0880a265aab4049100000d92802618a921238ee48637105827530204bb89551abec018b881093d2527c25a2d9370c7820909841a2,
  0x8ce7f9d2ba1338050160e81803b81b2434a09283f0dc04e314134084169b94c2964c691d2424f0e0204da2122ee2553e08c22f35e501931262f0990d529e48c53c9f0a84243c910672d505c2901180001b25004c31524247,
  0x49e0b02e09b7f22a5960bc21248891d248645b232c6b22e43c4ca785451f0270985221700009768e00c66aa02d800077243170a4088000820d51481090000954da5006a24c000141d0302178181180954da5006a2300042f,
  0x6802a5fc85f6524413e40849e2f1aa11e2410b61911714e22050c667d71f0ee0a47b24fc4c0001d03000a0181263b9218dc4dc0d9280c54901f90587042409923827530204bb89551a37d3e08c3466714b1b4390fdc3cc08,
  0x15217d949104dc1f83821248e204bb89551a37d3e24a81093caf898738e308b8e585ad50900980003a06001403024c1b25004c09d4b08c53072062a481dc90c6e20b10268cda19c4dc1f83821248e5dc4aa8d1befdc3c85c,
  0x212221c64117d62f0a7ab656ecf5ecc0c0a8484bd0035602600052469d49425535460438e3b49a50d2e95237222729bf909000250740c0028060498ee486371058364a03152408c3466701302752ca60da1c87ee1e42e340,
  0x1522626b917142e72478bc30477dd68ba260d602e0001d03000a0181260d92802604ea5846298390315240ee486371058813466d0ce26e0fc1c1092472ee255468df7ee1e42e340152fe42f91081093d31a4a05864de6898,
  0x76d0ce3146107a21c0a02c1d0300a70bb49c3b8882434b03708ba6e130000461a30283a06019c03024c770364869412507e1b809c6282681082d3729852c98d23a4849e1c0409b439057d091777ee2543ca8d1be171a005f,
  0x220a6123a4849e204a115f2ee9d84a8bb24429d3e28d56c5859cb93504a1c502a61300004a05c1190f90db4f4b6eda19c628c20f4439a30280b0740c0130e30f50e41263b8882434b03708ba6e1300002e08c87c86da7a5b,
  0x4a09283f0dc17809c628261de9b94c26348e9204098d0e02a4bba6a5382548bb394f935d6812d0a864c263e42ec0002e08c87c86da7a5b8c51841ebb6990050160e81810cc4c4d722a90c6e0924169412502504e31413408,
  0x6c440f2a4330a9403f0dc1cacb14e02718a099058790cace54c2964c691d240c931a1c058084784b41fb13350ee382e0001181721f21b1308826734f4b718a3083d76d320438140583a06014e48c93d270ee06c440f2a43,
  0x658a703c8651630f5e51e725e6d1cb2774f11262218944489d6a4eb9e28dd019f70b11a23ec8d91c6344ba19336f998221e1080004a0140583a06008c3461721f087436d3e6425b76d1863103d130882671767187a8498ee,
  0xbef48460001280d92802604ea594c0ee0b8050160e8180210008287680f59b1d40413541b8840003b9218dc4dc0d92802718a92105826530205352472ee255468df81093d2527c25a57c3f07016c98d4b11056c5982fb8c,
  0x87a2315b1660bee31961e70f2195e512f3689dd3c449888625112275a93ae78a374067dc2c47d31af09f313303a9e8420001283b81b25018a921218dc41609813a981025dd31a960020a1da03d66c1e4ea0209acab0c988a,
  0x1be9f13187e2210f5ff0793a9358c988c56c0a1e91e7812f54b496a2d733c4c0001dc5982fb2c1180001b25081093d2502618a921238ee48637105827530204bb8954f84b53507e0e098d4b26e1803a00a1100b80b042117,
  0x18a92105826530205352472ee255468df52c30074014220170160848c4670da09816245c4642d878d51140a843e7225932c890688dcbfc1080004a0364a009813a9852c6d0ce0ee486371370c549082c40a6a48e5dc4aa8d,
  0x49090c6e20b04c09d4c0812ee91c3c865768a705488a15017de04b30ec3240005a672260000364a009813a96530300740142203b82e02c108126689d4768ad8b305f118e314e0655be1c5dd0840003b9218dc4dc0d928027,
  0x6525a4000941dc90c6e20b06c94062a4815291c544b30ec050600e804c09d4c0812ee229c608c1309b93509551a37d3e40849e98d4b05c3386d19492085b05c8bc3d7fc28cea3429ac678c9c7818c754b48001dc0d9280c5,
  0x1b882c13a981025dc4aa7c25a9a931a6e1d030259c2d3c2a3c8bcd6326319f08e310c875504790700e0000e8058050601101dc2104c0c906c940130c549091d218dc41609d4c0812ee2553e40849e2a4541694b30d800920,
  0x49091c772431b882c13a981025dc4aa7c81093d4b24a1803a00a1100b80b042098192230b4b2c558a71979a30020a1da12023c750103361ac0e1144b28c87849f3a76682181c00007c0d92840849e928130c549091c77243,
  0x48637105827530204bb8954f89aa0424f4c6a593705c658ab14e32f346004143b4240478ea02076ccd86b0844512ce169e122f358c9bcd18d1b4ef9fe413268b480006c92a594643c24f9d3b3410c2100009406c940130c5,
  0x4a009862a4848e3b9218dc41609d4c0812ee2553e40849ea58600e802844016098192230b48a91142a2598762ece9d5bb9f2404be0b9690002e8909306b05d8000941800507402c2203b84c0c91180e01b25004c31524247,
  0x2200d92802604ea5862a474905a4bc83848637105a981029a931a6e0b8ad800816050ed1c33540f2750e42ac9a208024b361340f46b1e1108f491419385b3588b88400090c6e20b1522a02fcb356c1d80b3542f20001c036,
  0x558228540767192ccd1884000050160e81803b81b1104a009c6282652c91d240382d25e46b08c658210d1cb29668a01c0001dc0d9280c549090c6e20b04c09d4c0812ee1e4328c910a269dd0711ac0004a02c1dc30074014,
  0x9528015124811248354241bd3e0804d0ab20a184174484982b97e30840218500009528092486cd19038a0ba400022b9308000450a871868e598762ece9c71886656bd0021825725a40009456c0040b0286a8fb43cc14,
  0x49a84837a83126060b4b2c346610bb185a490d0b48006686104318400025012a5002a2490224906a84837a7c1009a1564145f06f8c28e310ca8014ba574262d0d1b984e39845c0a5f4490c280012824c0c24e9911241a18b,
  0x4a0055020354989245b2442be9344b2120dea0c490181744849819957221814ba574318a3098b2850d0dcbce248188c6b248fa78073004718e7e0127333cc58cd80012868cf538c30800012a5006a931248154082d92215f,
  0x3c0e30df1ce0000952803502a81124a120dea0de112431ac90e10001286e44998404a9400aa0406a931248b648857d268964241bd41892030c89d3b9f4346f8718864e67561fc272c439845bfa62c678df00012824cc2025,
  0x754868862731c6218eac3062c588cf3910b40004981830816a1a19b39c7380009404a9401a8154089250906f506478bc05a636a701405a0000952803502a81124a120de9f05b24449824c0c4628c262c1e942372a70399c2,
  0x16c910afa4d126610b48790ca738492120de9f040268108168420001142a1e04b30ec7380009412661012a5002a8101aa4c4922d92215f49a2590906f506249218180b518a3098b868738a1176780780e11330f0c91c73a2,
  0x3066cee32218c6f90d3d287e9cce9a518c23eccd800a6662cc5800372780e11dc00025012a5006a055022494241bd3e0b648893049818718318432a8052e95d0c628c262c1e94254a6f8399be00092412a5002a8101aa4c,
  0x108002924343a60004a24904a9400aa0406a9305b2442be9344998439c62d270924241bd3e0804d04f04b01833647de01eb3c10d4e11337449cc7125137c0004a18b12661012a5002a8101aa4c4922d92215f49a25849243,
  0x49284837a832d2180c42f82d20004981830874cc58254a0055020354989245b2442be9344b20b4241bd418924869384206031060d914308d07acf01003050d5eea0710cc4d50241008995821651080004981830874c421be,
  0x4161c10926e9ad3548b9be0002500a0e81800e0420ee4863946738c0700000a0e818009449a50030610491d348639084115644210000140583a06003804a9404924322a5a43c8651080e000093030610e98254a00d40aa04,
  0x5442fc000ee06c94013a6304ca594c05c1d00e0990147e4750df1939a21243cc1118a921218dc4162f06011005848853ab62ec2614e0a94b2770500a317f12236bcd17e0019b93f10cf64ee00006c94062a481dc90c3f0dc,
  0x865194b624b0003b81b25004e98c1329653017074038264051f91d437c64e688490f304462a4848e90c6e20b1025dc4aa8d4f81f83821281093d370bc4943008802c22e2fc6a8a9538ce44d2b65a248e1916c8d643c4c84e,
  0x18a921238ee48637105827530204bb89551a9f01c29626502127a63178928600e80284402e02c822fc83c9d49a2124df19317e92c910a756c5d84c1dc538280518a88910b53692017e001218dc4dc82c6a8a9538ce55b123,
  0x10cef09f8001dc90c6e26e06c94062a480fc82c3821204c91c13a981025dc4aa8d1be92a0424f2be28051cc873a679258001dc2601b25004c3152424748637105827530204bb89551a9f20424f240585949200000d928026,
  0x4c63a00a1100b80b04c1205390b4008287688a1949d423c6f8c98377c20801b8000700d92840849e928d18d514e315240ee4861f86e20b0e08492382604ea59370bc1803a00a1100582a0bca4b24045e16979000cdc9f875,
  0x2ee2543f0704242d9370c727e5e49003753845c0081605105c412286e0c201f037000ad9aa0164960004a0bf1800e01b25004c09d4b1322cc3b9218bc2ed02127a4a3463545393f2f2315242471b882d4c0812ee2553e12d,
  0x784f989981d4f40740003806c9401302752c4c877243178300740142200b05f9664962601b8c906e0004a0ee058300740142200e1218bc06c9401302752c4c85f9664962620424f49468c6a8a72ec315242471b882d4c081,
  0x9ac670ea3fe0780001b25081093d2502618a921238ee48637105827530204bb8954f84b43f0704c6a585e0790ca2c464bb4130ad86b12287af2a9234e1aa79d1012f3694d62218944489d6a4eb9e28dd019f70b11a23e987,
  0x4f9021278c01d0440b31222474921903c538d000083c000300901661dc90c6e26e06c94062a480fc82c3821204c91c13a981025dc4aa8d1bf02127a6352c928741101345b232c6b22e43c4caa209c0f03fad125e508c9c61,
  0xb8050160e81803b81b110486941250dc17809c6282681082d3729852c91d2424f18e204990b62ee0dc4501d07892c4c29c002059a01a31aa7865b3704500f98401d0000d92802618a921238ee48637105827530204bb895,
  0x4889f0af88049a9a04b13c23e0dc3c865780738f59e086ae39d13aa648708eda731c6218eaa1a2181e15046862c010cf30403a000bb03727e22c503aa1c62195032b5e80101b800114781d50e310ca8195af40080dc00038,
  0x3d474c721e03844cc3c324434430c6ca28731a0581fa200609f2c6276d185ee83d28481c432582ea3ed8b8380002500a02c1d03001c01d04a92527093316940a701806a2480a9d349890d022122622ec910a722a2d837976,
  0x781684208200149219bb60fe00012a5002a2490224906a84837a7c1009a14198b078c88c421a18cf023ec3f1c62183b19b5401681d2b60b4000991227800f00009404a9401aa4c492055020b648857d0906f50624921893,
  0x4a10212782604ea59250bf2640f06abf23462fc000364a009813a965303b9218dc768441c60ce2cc68c6325956e670da3ed17e0003287903a050160e8180095248933169400c03512405521a0442445437a7c1009a01c07f,
  0x4a01f86e02718a09905a984901c0588817890b85f8e51922214e09813421438bba104000130c549091d218dc41609d4c0810fc1c1e209551b0b94b408a481fc4d19c3682854e3ed0beadde8199714378e400352632400036,
  0x2059da1d49a26f8248d6130d506f2ac04064c6c0d600000462a474902da0424f486371370c75c6d001f1a3604c225b02029eab06b000538ad84c0c9000488460bf0002500e85c0280b0740c00f2194410ee06c441da243,
  0xe08481324704ea604097712aa346fa9634672201909000289a10d2012a74690000ff492198364a009813a965303b8ea1be79a4246c0001283b9218e506c94013a6304ca594c24a1803a00a1101040742e02c1107845f8c9,
  0x48e3b9218dc41609d4c0812ee2554687e0e08492540849e57d370c01d00508808203a170160e51ad4921987f1346706c3b453817d5b12086434a1e44222e2988491353e35428ab514c000772431b89b81b25018a9203f20b,
  0x81093c1302752ca61250ee1040742e0140583a0605248661fc6c19c368fb55b88c264355f91a31180001b25004c315242471dc90c6e20b04ea604097712aa35c63a71183385d121260ae5f88031180004a0364a009862a48,
  0x4860d92802604ea58530d819cad94c0d61b8964ce098652478648762ec481370c54901f90587042491c4097712aa346fa4a81093caf93f1413222399e1442ae16b9d22e43c0038c7e44c86c000346721f90d60002981b250,
  0x496482311137b2e28c117a2c726c898001c6219958034c8ae4bd1130003000a0821182fc530ee06c94013a6304ca59218e82200b1da0d819c3243b3c02ec64c878a774e218efaf421e000600141042305f8e82200b1da0ee,
  0x49e928130c549091c772431b882c13a981025dc4aa7c25aa583f06e220338d19131bc1d8630c955821800828040cd1c33362433949f3ea0400001b25004c315242471dc90c6e20b04ea604097712aa353e26352c1f888176,
  0x1b809c6282681082d3729852c98d23a4849e1c0afa1214c2305f90f3a9344df049326081c64112642f0538c956c5d8899dc140260900a488111e65911a282945104b53f0b6098519e53c1110200002526884917e0d928408,
  0x10821000094492095280154082d9220924860d5260930302323146128432c7db2970c9444188c0010c21fa1a14c00012a5012490c5b8fa1c0c6c4600076d18a30a5807a170000820b8050160e81803b81b1104869412507e,
  0xfe1700a9184a082c128c54902c45f92056c0800053314c7ea3447d434074000c01d00b00a01d104080128933169400c09202a1fd2191514c2304205c3f51a23ea1a0280009105e6583e80001d1d03000a0201260603f8bb,
  0x4863a46738c0700004a1ad04a24d281fb124e31912431a00e0000940293403f81d8a26b61d0a676d14230820058095248934a07ec4901511890d022120ce3ec5b2674a21e82d0380400004a0ee22090c7482c00118a3083d,
  0x1183ec3d2510400001ebf24a00d40aa044241bd3e0921009a20a2d50e6a9c338b07c411c21c7a9786d90280a098cc9c9c7e33020800094029340d68ee06c90d280e904e0993ea9852c7502d000128052681ad1763901c0ee,
  0x1bc5b2430ce2c03d3e24a211c219168f5191028840002503f8149a0075db4628c31421d45107a298d68380400141585a04a92449a503f60d44901571893121a044244c4910a716c1bdf92444f850840268828a004136f,
  0x8529389e0b6498e306c41229c4888f88c000250158050401fc0a4d076d18a30c508751441e9ad0b4095248934a07ec1a89202ae31262044244c4910a716c1bdf91764889f0a10804d007d6aa8010902c9f80a99b33855820,
  0x4ec34000094126939d09fa74b1dd4208c0002503f8149a021cd6805056168499fb040e305d8200002500a4d010e168499fb0fe6b41008c0400026a4d310e8f8438001280ac028254a0054492044920d50906f4f82013401a,
  0x1269383f98421ee852dba569ea101a08c43521a269fa2260021c88c11800012a5006a931248154082d92215f76d18a3094207a9d88780004a9401aa4c492055020b648857c492431261fc5d9083090e4463b68c5184a103d,
  0x8b28e0680001286b44646149c09528015124811248354241bd3e0804d04f049a4c16c910afa4d12ca0d218cb1f6e1931251300a153f27332c221e0118000250c589349ce852d88c74ad3d0d28406921a269fa1180004a18b,
  0x49009813a965303b9218dc41668c848d61622219611800090c6e0bc244964648d611044c0007f9a021cd6825492938c5a5006a2480aa4c4088485b06f4f82013413c1a044ca713124447c463b68a01708c43843511510ceb
]
private def chunks0LR_3 : List Nat := [
  0x261218dc4161f8340b123eb7c38bba246001db45023e0006e1d34b2390670d82300004a1fb1d224d218ee1a00001007f029340439ad1a03b81b02c4869406e02704ca614b1d476844c8c2591c83386c0200000d9280c5,
  0x8164fc1b99e14022d293aa74438c431d53b620d8e47e22d03a3221a4512d81b800265341c60d826229c5d81f2ed02c9fad501002a66cce1565e8000149a0340d69321dc0b02d0bf24090d5b0bb1c8339c617900149215932,
  0x442dca759c41a600128015425185db176780e9ccb1db4ff1e63218043b0e5479870002500a4d010e6b46843a8c51841e979492095280154080d5260b6488508492120de9f0402682f468c4995f49a259218202644c453976,
  0x35a3421d4628c20f4bca4904a9400aa0406a9305b2442842490906f4f82013417a34624cafa4d12c82d2713c50690c8f820264ad81b9695a4e7c0f85430e1d8dca524e61cd28a414ca1b8b027f7f46021ca1a51111469914,
  0x508580004eb8b28e08a00002821e3146107a5e412a5002a2490224906a84837a7c1009a1260b648850921a4e8753406802035a4c8bd1a31a62ec1c1085a4e7e5b4390a88a2321db40a81dd3c9b9325106980012805268087,
  0x8c809528015124811248354241bd3e0804d0a0c5b2432006095c8196b0c4c6f18522c66c000942bf1963d17543f1fa2183447b110c480004a9401a8154089250906f50624921a052c0400c104157261c0009412693a4cc9b,
  0x1072d994a8f1960dc0009402821e3146107a5e4498254a0055020354989245b2442be9344b14249c47e1d3b69a0340101ad2647a8451eb1c8948c3c648e71a91f2844186244b99b36c8d275493462228004688fa868db000,
  0x4d0228bd1a3486080990371760e0842d296c1511446406e0004a0149a021cd68d087518a3083d2f292412a5002a8101aa4c16c910a10924241bd3e0804d0228bd1a31a690ddb0202640dcb4ad273e150714648f29451421d,
  0x10f18a3083d2f209528015124811248354241bd3e0804d09305b24428490e1d4d01a06b49908a2f468c1ba0530e580842078720dc000149a021cd68d087518a3083d2f292412a5002a8101aa4c16c910a10924241bd3e080,
  0x4a00d40aa4c4088485b06f488a0ca10370c0620910fa5f061002cb6872b49140548c88150396006e0004a01410f18a3083d2f209528015124811248354241bd3e0804d09305b2442850ea680d035a0dc0282b2f40dc00014,
  0x2260e0000149a021c681ad2642307703605816921a5004e0994c2963a8ed08c060000052680871a06b4990053462307703605890d280dc19c09c13259530a59da1d40700000a4d010e340101ad26518a3083d2f209524893,
  0x4e3141320b530a59240a90f6ed06c0e553848c4180049c24ca71840700000a4d010e340d68370c00e12709329c6101b80006e1801c0149a021c6802035a4c87703605816921a501b809c62826416a614b248152751963b4,
  0x4d04f13fa4c16c910afa4d284a0d2183d3d6390f00d359e61cc046414c458710004f860cc43c27cb2d89981e43e9e4698001dc0d921a501b831505a481622280009406e052680871a0080d69a30703b81b02c0b490d280dc,
  0x4a0054492044920d50906f4f82013413c4982d9220b14169053286e4ff18a309425062c033a4307b0e9db4d01a0080d69321c43601e16573e319f12cf3b68a0c046414c4587100004a93928015124811248354241bd3e080,
  0x4089250906f5069384927c1009a09e24c16c91058a0b4829943727f2650ea681141f4601218fb8c45081e8d035a0141581a718360910a717607daa2d5500210410820010e50d22188a3e80001410e0dc4186023e22812a4e,
  0x1080000a1321061821d4d010e4507d03723e229270254a0054492044920d50906f4f82013413c8c4932308b6488509418b14160f520a650dc9fcc00821c4b3c0f9225a4208000941061823081410e0dc8f88a04a9401a815,
  0x1a00801b8830c0eda3146187447c8a03d11409524a5006a2480aa4c4088485b0b10ce2c037a444f8a0caf942100935340fa104989289800f41cc0282b1b0080000944f8210e72734a4ee8398730002502f1221a69ccf039f,
  0x262811093eb16c1bd3e0804d00dcfdcd30c03a9288370002501787211ca9c300001280509902b1dc24c0282049c4ac538893b40952819c9a101dd100b35a35d402d58cec6e6402e3fc6da3f20706e0004a014265340439ad,
  0x3e57d1f1774d4d504aa8d1be00dcb05923c00c0001833901d5bbad81882401a9a0060001024306e3b8a0a4e06e0004a0149a02486a0e94a09f412872000250158050406700a1329a090c7702549293849a502567681a815,
  0x49293849a502560d40a93140884a1486f4d09f0400030002506a0e9822060000940560141019c0284ca680371b82486a0e90e482d2824a71901c1282718a09a04131178488708ee0b4a614b26948e921279769a934c409b4,
  0x70ce88059ad1aeb563381d6360b4171fe8751f8db2070300004a2431dc095280154089241aa120de9f0402684982d92215f49a24e681fb05f34cfe0ea5029892897f0c0ee40c0001280800a1329a00141580303090c77025,
  0x70cc6c6b83700025128015425340fdcd38ce7f0751fe4c4e94bfba18a00b80009404090c770933b4938a08030284ca6802e2620600c000128b49cf82f05c0004a0204863b927093112768a08254a06700a1329a048853818,
  0x251218ee126095280154080d52624916c910afa4d12c8483782049c224ed1410066700a1329a00601e83e06e7ec1782e9a719cfe0ea1429442cbd411c2a02d8030000952803502a81124a120dea0c91188630164000ee,
  0x250f187a000250ed073000250eb872000250ea8600002507685b0002507485a0002507383700025072833000250708320002501982f0002501902e0002501782d0002501682b000250158290002501482800025014018,
  0x8109401b24902a8105b24406a932681599a934cad0940002501a034000251420e7000250960e5000251008e2000250ff8e1000250fd8d8000250fc0d7000250fa8d3000250f888e000250f7084000250f5083000250f3082,
  0x46846104a068cf1a844a2896a4600046690a87c8c0008109401b0933625747138722c0020425006c24e75cee3625747138722600299c3a1da0020425006c24c5321a88a8851dceb9dc6c4ae8e270e3a8001ad1b0e1874800,
  0x86e46091c6e2593aa572321132d4f62280b2c623513117610503176534164002004213a4960008109401b0932826725752311245a5acf144c4ac0023445338e7320024600108c378109401b09328267222c4b47644d01c6e,
  0x70a5a4004949cc81d032298cd215101690004b24c49440e5940023241d3a89611800102128036126e95431fe96119c448ea000670991419a10212803612625074cd31da3a8534d447c14c1aa4c492055020b648857d26a11,
  0x9a934d1f0ea7431402c91807c14c1a8154089250906f5069f0492431da4c8449693fc28504c9a20060903c6a1908a1694702624885dab96b0064bd0008109401b093112504ce47c2ca5a5002109c72a514a2099c238d3151,
  0x4ca6819c8105052803606a2480aa491269310221216c1bd2227c50657c4024d4d04f04a0e99a934d1f0ea743141088592305ea339fe1428264d2078d48a0f5cb6310f50c01814fe1640019c9a05060425006c24c4a0e9,
  0x312002350364a00993e02752c315238ee4c690c6e26e3c26210d04882f33d578de372434332d27b22e0a005a1a6b15d43e00564c0c53bd312001270364a0315242471dc91813027530204bb89552d2d8f084882eb0c6f17a,
  0x89f1aa4822843a8023cc7e9cc5682998996c5e8f084835a7520bbed1bc34d693b22805e80046a43b1e429a2806c94062a4848e3b813027530204bb8954d4a59218a94406265a1c882e0ccf0029538f787c183314af9ae822,
  0x3360001b25004e0994b0ee4868a25b1e109105c6f076372b485c29c6e2408cd80007c8442ca4e06c94062a4848c26d27a4a04c91c77027530204bb8954f84b44b29636898c769329a0670ff0a1412e964d47b74277cc1207,
  0x1bc1d8dc90254adc45c19b00093d27036494940130c549091c7724604ea604097712a9f096a430fc1c131a0740d26e3bc8690a514201e13102b16cbe30ba12179a9328c7080003e4220d92515f3371cd03a069365142029a,
  0x17066c0024f49c0d92525004c315242471dc91813a981025dc4aa7c25a98cef9827c071000188090b6ce100007c845270364a009862a4848e3b923027530204bb8954f8a5931a4349e66c939c28e68a25b1e13101220babd,
  0x3aa0014f2a71707380017a2ca0f90885949c0d9280c54909184d82648e3b813a981025dc4aa7c52c6d12187e0e098d278ed265340ce4678da6b4ea2007db38c1685a4148a4ca9f489e66e332068e67123b9c224e1a14f2a7,
  0x5aa2c0fbed3aa0024da4e06c94062a4848e278772431b89b813a4604ca6040a6a2027864317712c2543f07052c98cea8d40b4e19f693d3a8eb55802827a000241884f890ce7066384af51422020505e672e737269845bec,
  0x8cd2151013d0011a82413249c3b81b25004e98cc449b9293401329618a92123a46530204bb89551a75527a4a4f84b5352430fc1c06e26e18e57c368ed2022789e927182568e12bd9a6c65b50a91762b490b3563430c56800,
  0x9381b25018a9212309b1dc09c132981029a94b1b449e929218dc4dc31caf86d48e98c7699c8d5251002109c72410522932a7d2279c49372189e90113c2b4ebca9437336074ce21a2ad8b8ad0008a1104b499c86ceb800,
  0x48c26cce4d004e0994b29836891c770812ee255469d54f84b44b2431b89b863a6393077cc11fa40f13c8c4d335a751f685a1a6ebc5d36a24e198e717a0000f9088591da5e8b299b15a81d034668f6882432299c7399000ad,
  0x9137e0bc451bc1d910aac9d6198ec1b17b2fb8fc9da000836492004648d27519b0011e63221d2f4001088ad2f47f850a0974b26a3dba140f13c8c4798c8874568000b29381b24a49e838964ea2b88367483e42294062a48,
  0x74b26a3dba130513ced0415b25b493866534ca49f1da000845d2ba189e165270ee06c94013a63934608ef8ed264298ce4d004ca594c1b418a92123a461025dc4aa8d3aa9f12524f2f4568cdc6a9208a1004378be784c421a,
  0x4350dc850a81e0bc49b80089643455a2f6dabcc921dc00057cc10415b25b493866534ca49f1db0002b50885949c0d9280c54909184d99c9a009c132965306d1238ee1025dc4aa8d3aa9f12187e0e098d27a4a2be7f850a09,
  0x1da4c8532119a119a3d9e34508762fc37904869104458ce88675cee4707980017a8e71a9102344b84b0f180085b0f10f9dc000845034668f64de16c3c43e4dc0047b8cc4b46395f3b726ca28405344dc609272b4b642e9dc,
  0x92879c000a642226d218dc4dc78cf3a1a3d448d14c799c68b1004943c6000964ea95b2511f9ea00090c6e26e89643455a2f5c82e07baef62e4902eb693ce000532113c68a10ec37904869100ac8971d08690113cc5cf1800,
  0x8e0ec1b18cf1f1139a6399018fa800486371374372148a05446a8c8b8d1a0b81ef1b977182244d9cf880014c3b81b25004e98cf2a1a31b0dcf392c9d51b8f54943be609143de8c88ad1943c3dc00091a298f338d16200,
  0x1be93d2527c25a1f8380c72be1b5318ed2642b4531da26e798f19ee88b12e671f13ea7e110a0396b21a3ba1b15a00275cee470760d8c7c34c731fd9f80003b4990a64771e63245f4387d4001f14433acfacee476896321f1,
  0x69e93849894068360f300089ee852dba550cd3da84b0a7d501a8d43a884dea29e30012da5a1a3390fdced00085b0f10e1370008442ca4e06c94062a4848c26cce4d004e0994b29836891c770812ee255469d54863713726a,
  0x75d3991a43b45e8b2679a63cc3b81b08a4869406e0c5416920561ee3ea000772431b882c1b25018a92013027530204bb8960fc1c131c08a48784c43a059c4b800bfa3e20023bc7633a27da51ee000e85434b0093344d6a5b,
  0x398e85434b0436698f8ace2620040b1682d000230ba150d2c024cd14b6d3e99d244708f675cf188745101a218dc7d50dc4a45f33d14a2c9c7399d71f80011ba30ba150d2c024cd135a96da7ba5a480761cc3596c829144e3,
  0x3f4764bc1f53c26210d0484433c6792230ae578b421d8768fa3289d7402e0973fa002965309072d0001d0a869614ce92131178518bb2f35fa2744e800a483b81b25004e98cc41e14861f86e20b18a9203825b69e0994b298,
  0x742a1a580499a26b52db4f49c24cac8341b07c4005219b5349171e6001184fc4443cc3b9218dc4160d9280c549009813a981025dc4b3a150d2c024cd152c7512db4f39910c5640849e91d31a4a4370d4d345a35b4ce920fa,
  0x3e20d92802604ea614b1d4398212925334b4d168fd208865a0f30840003b9218dc4160d9280c549009813a981025dc4b26352d021d0a8696012668a5b69f4900ed33a9c7c0c9ce44faed1fa3ae3c02101e3b24ee50042000,
  0x2bc8e63289d7402e0973fa002ad93090713a00230ba150d2c024cd135a96da7ba53f11122d1a64370d4f88364a009813a96530750e60844813ca77a0344b1dcce9bf80421000461742a1a580499a26b52db4f3f1110d321b,
  0x9b9399d70840002121ec2e8c2e85434b0093344d6a5b69f4ce9227834c7c61a8ee06c8a10ea434a092a5b43b882370138c504d0210d04844a78505a984c691d2429649f115390ac102730c41d43f4764bc2382ef1804b057,
  0x280000770363e077cf0a5004e98cc4193304f64970008df5144e8008c2e852da8669f2c04242f87c86c420008c2e85434b00933452db4fa480769988485d0f44ec448948e10ea2f9d70d6164cf44e86a78a034771b91a229,
  0x11c389931e60004b812a4921e940910bb06a2480aa434088488a9000dea0cc99826ca5a00043e85e86e9ed3fa82d46a1d4413b2c1433a18a318a579a640b1c24ca2840f2d62aa1e88b452759b125c938499512ba2387138f,
  0x1090fa17a1ba7b4fea0b51a875104ea1e280322582867431881ec5195e6993c4712d135d1f48b43110e2c5149e2798770364869412507e1b809c62c0841698d2424f1581c0c415f284b393b0982902e4b400049c24ca895d,
  0xa82d46a1d4413b18e34bae960a19d0c518c52bd0f1688fa7e10c49493122d1a0c80008781e9a68871628a4f13cc3b81b2434a09283f0dc04e3160420b4c6921278ac0e0620af94259c9d84c1481727e00022044f10cfa800,
  0x47c8150f0484411f63894004a9252709321e940a888e17652c4901564c90d0205c3da4005b0b013c3ed92319180320000ee06c7d12802781098ce21952800021f42f4367d4644b51900021f42f4374f4fac711085006453f,
  0x12643d2815111c4c4910bb2960d44901564c5d921a044247748006f712a0c021825725a00043e85e86e58286743146314af4f02129ed3f8c71a6a0bae6a350ea209d1911668a5238bb3c9074e69be8c111a409af1c25a443,
  0x25c0025a4b544089a219fb0010fa17a1b95f2c1433a18a31668a4f21091881e9a64f08f91e4648f310d104b50905a0770364869412507e1b809c62c0841698d2424f1581c0c415f284b393b0982902e45c80034c09524a4e,
  0x11c0d449015486811091152101bd419883263758f0e310c775b2af364c5f831078274f0cbf00085f0f90dcaf960a19d0c518b3452791fb17335c970b90004b812a494a00d4490154868110911521040037a8331064cc1365,
  0x512eb5458542c8cecb20004863728a4f23fed9decb65090ee088ab97480a0194994c20fcff800486175008a03fec4ddc048748324191ff00017490af35ce2f50080014018845b117841e4ff8008fb45012a4949c24d28151,
  0x4372be582867431462c97e06c9420424f49409862a4848e3b9218dc41609d4c0812ee2553e12d51a2585b47d4c664cc42963989b86387e3c27c28a1ff17438c7ebd90ba5909b0c06b86e9be8be1ccbcde10622c800128408,
  0x17c39886bf072a180b0bd22c2000dd1ca7805900042f87c86e57cb050ce8628c59a293c8fd8c86a14e84246207a2e63e97e1dc0d8f81e14a092813826810a6131a9649e730c4193284590811066fa6e8e53c01720021f42f,
  0x7431462cd149e47ee2e8c86a14ea311a61082e502a0793326e4247d2fc674770363e078521a504941f86e02718a09a0420b4dca6131a47490a5927870102730c419337e57ca12122ee2553e28d2c8585beb781fa2e4000df,
  0x51a37c45b7d17c3988116126c300783f44ec03403a5f72432845800512e394596100090c6e26e1b43b07e906222fd5b288b40222c0043e85e86e582867432bc64350a751462cd149e47ec5ca1a17200217c3e4372be58286,
  0x1160026b9b647c8f103c798c8120fc0e60010fa17a1b960a19d0caf190d429d0b93eb2d50d0848c40f6289a625c5f8770363c290d2824a0fc370138c504d02105a6e53098d23a4852c93c38081398620af9424245dcb2095,
  0x4372c1433a18c4211279422be3705c9f596a0f6288ef26c301e025f1bc3293b39200e590004d736c8f903c792c20021f42f4372c1433a195e321a853a1727d65aa1a88b146312781083989717e3e03b81b08b4a064c13a63,
  0x6a14e85c9f596a86a228848c40f628a789e1314f30ee06c78521a504941f86e02718a09a0420b4dca6131a47490a5927870102620af9424245dcba89551a37cb092e3267fcf82052c91e42a1640012664da133fe0021f42f,
  0x4188cd1a4a99d48a8b200090b1b24d22e42725245a331cc0021f42f4372c1433a195e321a853a1727d65aa1a8a31893c08488a5907308b25d3ae2c1ff40a85e42c6c9348b909c949168cc4580087d0bd0dcb050ce86578c8,
  0x6c388498c80002d8910bb2625d8a345129aaf4cc0c01d0e25d106029a000af86d0da000afa454080005b1e62be57c002444940d80aa494082d85b00049f0212803606a930f30008a318a178bb28caf5ca0c029a3bca6800,
  0x6a05524a834241bca68003cc57c5b43e85e9e0421a64363205c88b95ed40faa5ba752d6314514344b91083d2853ae2c1b13fe814732189161511d9649b11aa4a2300908a93b1cf9d251917279056534930ef8105752838f,
  0x8bb3c9133e2318b4d3f980318000f320416c9184b0dc85f0f920bb63eb165104438c3188a103d10e3bd2f9362ac0ca11ba63d07a0003a14b6a19a7cb0436904000878a32c1d0a8610e000a6a5004a09c7726329a00102036,
  0x3e6115f2a8c45e50cab253688e9c302440005366423a42f1b23b2333044026fb6845c43267244000810af94d87d0bd20bb64f09401b24d3f81511f24e02a249248354241bd3e0804d04f0439938c31881ea203eb10e2ca37,
  0x306911114eb46f3093910c980afc26244000810a695f16c7983fc3e85e905db27847c21cc983649a7f04988306a9240aa120def88c40c899060e328924f82013424e29c43c0d24302868e30c622840f62ca379e491221cf1,
  0x1ca5d52998c000816352334691b270a174940026440e0984315fa48000536641939d68de6127231a432602bf0989140014d40857c3fc3e85e905db27806c934fe05447c9240aa120de24c418924860d443814191320c9be2,
  0x2be2d8a6cc82840f52247981c5d4c6cb849007c1680d7e49140020540f2324c8e5488000f315f16d0bd2803612620d2714e12490c438143470f920bb61911863114207a9e11f05431843d2204748a88a2ca379e492a4647a,
  0x106938a71a387c905db0c88c3188a103d4f021e2ca378bb3c830a7644110d1323c8ca9110bc8b900395220003cc2d8a6a042be1b51ba4302864ca103d0349151e0b09e211546156188980658fb708e452880d0c2184001e6
]
private def chunks0LR_4 : List Nat := [
  0x304f7cc60004090bcd1c3e482ed8644c84f1186310874a00d81a89202a925270934245384186f4f82013418c4887d51107f21f3ad1bcf09841850d4380c2000f30b640857cc625002a2481b24906a84837a7c1009a217893,
  0x45d0112280029a0d8ef9827be910002043cc57c5b14d0c209862a4704a3ba0424604ea604097712a9f0968873e00da17c3e482ed8644c83271863114207a9e0faa220ff3ad1bcf09853c53921a479300bac7a40a85e3b1df,
  0x3061e5ae3c01c89140014d3cc57c5b1f006c64ca103d31a868f2be42ea9163d23c88693103c6e41c8c271ce63ac6c11740448a000f30b62bf1912247529e11d3b24c000534f819340a9123747641c8c10bce39cd10ceb1b0,
  0x48926a5c19d37e07e0018c0005345b1e64081b4c608785f0f920c5946f3ca2e86104a3b8130274d3021232981029a862a472ee255468df4f84b54b1c818e7c00a1a376c322641934f11863107f48b336074ce21a2adb6b21,
  0x46f3c8f4000408534f315f16c184130c548e0947740848c09d4c0812ee2553e12d85ea58e424310e7c01b0143470f920bb6191320c9c618c45081ea783191651bcf248a88221cce44c8f0c69e58ca7a1f220542e034bac8b,
  0x4e314134081dca6134a4748c90c408dc2ee9a84aa8d1be6302a0ef4be4d8651e80fee485d8f00c20010218c0a90fa17a4176c9e11f06118a91c128ee81091813027530204bb89552c721218873e0051101f53d110e2ca26,
  0x7a919270ac1dc0d8f81e14869403f0dc04e3143826e53091d090c7102434bb8954f84b4c60ba1c63d1eca5f0ba15179b6d2487a0002e7402219ec98c000798a6a0416c57c4399385f0f920c618c45081ebb634605030825,
  0x3011168a4eb8b1164d895d1c47fd02c798d43990623442e27a6cce89d4bcca81b01c2e40730004087a20425006c0d40aa494f8848379e8000535021e616d0be1f24176c3226406195e8684392e90333a074cd31064e30c62,
  0x266ef5228002be1b41b24d49cbcca51242662f5af1360f2cd190b151107f071ba7402000a6a040c32be5a98810e64cf40264a0249219081bb0be1f24176c3226421a99d3341b24915624d2701581c4b93c4618c4171b0848,
  0x10e4ba40cce81d334c41934f1184f40264a00d84901549293849a4d486848558803e62588406f4d03749e2455e6804a51242662f46390f6bc994039360f21b99a3154fe220718e61cae9c7ab523f81b80005d0ea2198f124,
  0x16c18657c2f87c905db0c899021cc9c618c40f65aa1a25c62266cce9021b8600e822a90c3f0dc12482d372501581c012c084247847790d3180345d0e3198e283700029a57d021e616c1b617c3e482ed8644c80c32be5aa1a,
  0x8f25d63c47f05a3d92f8e60002d8af9e685f0f920c618c4509db03d4f01866ba3e8ab1a103c792ea1b8facb543688a608c8001166792030dc00217c3e482ed8438c89901865786e4407d6674594348dcfdcf20c2000a6a04,
  0x9e28884381430515630a0747d1881e82504e314134081dc794efa984d291d232437ba204638dc2ee2553e12d6d43f4730f44be984288e60002d8af9e610f0be1f24176c320fd8144371863114207a9e030cd747d15634207,
  0x47d15630c6840f1e4260c83f60507710c49c24ca70830eec897c02d140a8c3b80029a63443c2f87c905db0c83f605030c6830439928092486430803681cc000a6a043cc2d8c6c2f87c905db0c83f69e030cd74791a22c203,
  0x4082da17c3e482ed8641fb4f01866ba3c8d116101cf144510d1f4558c281e3cc622840f44398d098398931900ee90c3f0dc12482d280ac0e1020778515a8a384c0c454cb005e87700021c7306524d0fa17a4176c9e030cd7,
  0x126538728831cc000a69e616c810369a347c1f86e0924169405487004a09c628265a03b934a47130588638b064ec745e0c80010fa17a4176c9e030cd747d15630c6840f1e4641fb47886e21a2081d3203b87f0ee000f314d,
  0x96e3bc770363ca7dd21a501b809c6282681082d3729848e2a4638811605dc4aa7c25af9912058190c258ea8e08802c5e1565582f0001a349c24ca70e51063bc001e62be2d8d1a3e2840f4ba84c43d19102c7f19090c7724e,
  0x9ae8fa2ac618c421e3ea078f319245c0e09086c5c88b95e7d4fc5144313ae38a130c2000a6a043cc2d83687787d0bd20bb64f01866ba3e8ab1863114207a21cc6a1a95f0ccd1a1b028880fac438b28f0374f291e65c73253,
  0x8811269d3b68c518510a1b6a11201e942a7b4fd104638d31c6a0a316a350ea217513a8782444598a9d8a594f8e085cfc28ca4615d074df0ee00217c3e482ed83b861179321a3440117495108610001de1f42f482ed93c061,
  0x41d2a27523119000043a78436880fac43478899202179792764292e13a2e50620e9513a9188bc00137d18a369c73a4a00b90006b5270931283601a09d0007985b15f45053d3b08b00081503c8410e000f30b62be18699c3a,
  0x2be5350d22188a21e6294207a6207b4d093a8f91e4649e21213b146296a30178110a2e51c7962056bc96a9261ec000f30b62be884a103d1911a8242762963987acdf48015d460f60008e11ecf11ea00118a369523980020c,
  0x9e53c0ff98c00057d1e4f15187fc2bcdf1ec000f30b64348862294207a9e10d9a698a21c5e47a47c8f2324432948807b0bc0007985b21a44311443cc52840f53c21b34c2f07b14a8c88f9254bc1780002408b294000f30b6,
  0x25c3d8001e616c57d200572bca31228004548da54a010008f4ffcf13f800291cdf41c7cc001e616c8fa3cc9c40e3987ad2341c3da6f95e1ec000f30b62840f635c654188d51f4a98f28a90398c4783da7895e3ff37cf4000,
  0x1912145ca4e1265646c034178000f30b64425081ea011ec8163c9649e47cd228f60008f900a3d1eb3c631cd54265924a1640007985b2014425081e9e82943da7918c1eb3424e12e47d3547b0004423d9229f31ea7f2684d5,
  0x8c73590992e90c590004440c33ad1123896134231a86426e86433b68b04b91ecd61ec0003b861482eda314614f02f22c45947a320001e62be2d8a103d4f086d0d22188a2f0ba8f64407d621cf24788992046593a8150b9ad,
  0x3f4e96432139e28f50c2278cc1dc000f644313622061108e84fd3a590c84e78a3d44f0b8420003cc57c5b44d1080f87b22199f11030c622845d4b223d1eb3c51146342721a412071080007b2218881848fc2e44f3c511238,
  0x5a4928000ee486e85434b0768fc93e910066a71b70713d0001d0a86960126689ad49c24cac94e1b0610b2000742a1a580499a26b41b1094a009c1329852c7507b00089b218fd0c80001843ba1a191112268f6442211db3a1,
  0x40b3f7002001d0a86960080308499a26b45b8420523808f36e58a4bc5f2d516e0005c0ca500e448f0001b94cc5d9024bc3805c0ca708380000dc4161f9250bb558b483411e16eae05b8001b882c3f2a15841a05c0f0,
  0x4453ad20d330ee89e78a03152058608b77ee0c4650e4204dc47001c02c00121ba174a4bcd9071800660663276ec2ec5b8007eedb865031000185d0a86960126689ad06c9401302752ca60ea0011dc90c0e82016e7a018816,
  0x8ec478d907116f000440a0330330ceb426ec320050e002c0010207e1b882c382127ee662001300ea6fd95b4793630450101062c548111e000811d0a8696068c308499a26b4b20364a009813a96530750e40011dc90c6e20b,
  0x2ee255468df8c51841e94276d2d53b39243640c210ca4bc1c4002040ee18699ba1482e95434b009268d114d19d66b4b20ee06c90d2807e1b809c628264169b94c29648e1c0409d4390848bb89551a37c008168063d445203,
  0x1dc37105827530204bb8954f84b54b2690fc1c1094618c4ed83b8bb1c8fc838a2721510e78cec40665cfba058d11b8bd1f64768d1f44dc2e44e4388003cc2d90215f124940128ee04c09d3487e1b882c3821218a91d4c081,
  0x29a1b5960c1124940129f732efc8169f65422dd8497a08e816760b70008105b1e629a2492802618a91c128ee1b882c13a981025dc4aa7c25aa591da347d1370b913916e001020b63cc53430a3802c4504925004c31523825,
  0x89310e78d143ee47c450b728c52d3d28c05602009b8f16e000f30b640880e37468124940130c548e094770dc41609d4c0812ee25546a6907a509960c116e322394990525b1528b70002492802604ea58d94006e833064000,
  0x7a509db07785d2d51e8f54367de248c14ece48210ca4f49785e8420007985b15f89318a3083d284ed8a314b4f4a3015808026e3c608003cc2d90215f0e21851c0162282492840804a37105c628c20f4a13b60ee7d5138a9,
  0x44489e5a871000810492508100946e20b02ced8309144701c4211f544e2a45bcf1063450fbbb823e3044532c084000f30b640857c0b061228249280251dc09813a690fc3710587042431523a981025dc4aa8d1bf02231461,
  0x32e7dde18e00005366849e3e064de10c10007985b14d1249401302752d0201281676c1845bc430ee1c63146107a508214d0a293c51149e9692d4f819343e7d5f94cf892780c6bc22660713d0420008f513c2e16e00275c58,
  0x1249401302752d0201281676c1845bc430ee1c63146107a5087004235b3428a4f14452d25aa1f3eb33e2498d3ca3049981c4f41080014d04c09d4b29804aed8308b78861c4e41c69692d50f9f599f124c69e53723051c4f1,
  0x274311af842000810a69e6124940130c548e094770dc41609d4c0812ee2553e29676c1845bc430e318a3083d3a81ee68136a293c5114b496b27a31a2843e7d4c9a1393933e24c830a8635029a9904bd4260c10007985b14d,
  0x272000f30b6408534af81676c1845bc430ee1c63146107a5083f0dc12482d2807004a09c62826810848772984d291c4097712a259468df182108b31a33432d25a8a843e018679f599e3262498d3ca0c8653a372e4cc5e92a,
  0x29a430c68ee126938999b903870cb22382b236278ad5848470292c00a4000a6cb59688a26849e93864c8a85457e590002042be9252689504a9400aa120de9f09c9b53744e9460230493c5f3a033a07760f024000f0daf8ec,
  0x3d933e2498d218470121330385911c1599e2b54cb81f0a40900014d2bf10e5acb443e3b84982432e4aa78a8c4706c4710232c8fd40402400057c770254a093449a4e0567c8b21ad4705646c4f14071c8b00e740b2088e000,
  0xcee0160c90480003b86102ced8388b708490c7724e126091114f1a293404a1ad1b00e00b0003cc2d8afa0429a109218ee04a9400aa4949a2550906f4f82013409349c059db06116f10c3b8718c51841e9429692d50f9f5,
  0x436eda314618b32d25aa783f60f5142209e41ba21d148d11ba6809d35a3b8452430fc37105a6e0e02a50910a0488e91a4df94e8a80b00016c7990206d06c940130c548e3b9218dc41609d4c0812ee25546a6e18ec258e966,
  0x4861f86e0924169b92807004e31413212530a59238812ee255468df39010a681ad46275271a2999c8821c46c40e47a4d9b233b00021000a288c2794e344c6c0eb404084000fdca79e48c68a4d0048001020610ee05a22241,
  0x59a7a5b8b2ed93c4618c41841246ea461b901a368bb2b503a268d52b106024000798af8b602cd3d2dbb64f08f91d4598c51841e9420c28d26fc6a40b1ea32975276090210ee1df26d03a038ba090002043469e11b4c8,
  0x8e22c0014d30463514ce34633400a19308490c4925004a77cf29f07ba3240014d02cd3d2dc5976c9e2640618dd48cc106e46c7ee74cad46275e6818d02864c21243124940129df3ca7c1ee852000534c6982200431b4042,
  0xe406c001b03469384994e2b6385c696000068d0bcf2a29340d691c1dc938a7094658478002044861f86e0924169b92807018a8492390113cb988e0003cc2da3146107a509db08b9681853c2360dc3250b9d78d83880008b,
  0xa88f81205246937d1b08b9691947111e8d875d14ce34633425c0142eb3000daa1048000f30b602cd3d2dc590c28c66851436068e3146107a508148452c03b81b1f04a009c13408036a614b28e3ac4a89d14b188559f9b55,
  0x7985b06d07a50a074ce8f288102cb587068d03b098ea22cb60009c68c6734e74185900040e3af1e61c20540f1d48f0003cc57c5b4d096f450bacf29708f0710003cc57c5b01669e96e2cbb64f118a3083d28532030a3a,
  0x35a38e683ef0280a55096c0006da50a071171a8710003cc2d80b34f4b7165db2788c51841e9429901847123a47c090531b694281cf986e1168991b46a95a838120003cc2d93c03d285320711ad2c85b114d2346c8c6748e2,
  0x2ae7f41c01b0001840a0209a02505ca4e040000afa0496b1d88e0ee04a9252709349a9404f14e106258492f14162e98880318400c0020496a68d02a079372663b19d1de3b81b2434a037013826416a614b09f3906fda3ae6,
  0xc21b903a458f20820722919338d748ee1265804182000148e56a36184000f30b62be8f80b34f4b6eda1c4b58b318a3083d28532030a0e1c4150b646a1171940186e406916789f3040a842281b51938d181409a024d269ad,
  0x65911da29981038018003cc2d80b34f4b6ed93c4628c20f4a10618b209221a2096b0e06101b0061b8102453e606c001e616c1b65a9a38700f4a14680071d445c646125b0068030007985b34f4b71850746207a509db4c8,
  0x34622858a4949c24d26a0b160538fe88312a37079276486848378674f82013401a0361e40a3f235e975c900d2c432d5c02000093a6809435a0e00d80002cd3d2dc618c4eda640610361c45b9f596a88a78d144073423446e,
  0x4dd336670ab21abac1c0002bf2d40a4c804a93849a4d4a0538fe88312490c121b6644498ac8429720900014d04a9404924396a24c41814326091072309c7398b0024001322374ad0848da66cce9d48b41200040857ca6c2e,
  0x530204bb89551a37c30cb50fe059a7a5b76d0e2314612840f4104c8346280560035a02ecb1392140000a68169906d8c10942042f401b7b0be4d8bb13f0be00121b6857e0b63c0f46c6c284c0940008112187e1b882c38212,
  0x9906d8c12073be0e0c69e57bc130ba8a00be498b70bf240f19670297784c03a9b227ecae3f8bd19ac542f80029a05a641b6304f744a05f2042200185f0007985b20429a57c772431b89b83f20b0e08481b25004c31523827,
  0x5eaac44c0a00007c01b25004c09d4b2983460342a0d63a84da07894000810a69e62be2d83087f02cd3d2dc6176d0ba1c02406c940130c548e3b9218dc41609d4c0812ee2553e12d51aa5a5a9c80fc1c1370148c45081e820,
  0x18a09905a6e53091c380814245dc4aa7c51a37c2f9933e000c4a0cb5700c8653d27244881000029a798af962352e489b0bb1e032c002b87aa0c8648003cc2d830cb50fe059a7a5b76d0e2314612840f41003311000c01800,
  0x4245dc6b0950b4a346f9f41282ec188030003201883100057dc919a7e6e349c0940011b8612031ea17c000bb1e0090001e616c810a695f0c32d43f81669e96ddb4388c5184a103d0410b8d18140483b81b2434a01f86e027,
  0x6000af87f02cd3d2dbb685d2d43082000624d2681b3fa00c001e616c8103f81696a185a7a5b8c5184104d02c9321db42e22817d14c0e4a66b4a14383463b81b2434a01f86e00304e3141320b4dca614b2470e0204e41d4,
  0x8ee06dd2c99742865db4628c25090708b8d40040002604ea594c19d37f0000d80096a1fc30816346d3e6425b76d18a308038881c45ba229e345101cd08dc6b4b222990d204ce8ef1dc0d921a5018209c130e0800a614b1bf,
  0x8ed1dcce9bf13f009953471a22e845377738ee00080016c79a314612840f53b8200008105b1e60c28e2758364a009813a96530750d68ee4863713707e4161c1090c548e204bb89551a37c01cb68721fc00c031ea17d01c76,
  0x53102001c390fe378dc82074296cfd3a569f1dcce9bf33d0084a00040857c308364a009813a96531340ea1ad1da3b9218dc4dc1f905870424315238812ee255468df81000e1ccb50fe0046f01a0ec6e4103a14b67e9d2b4f,
  0x81000e1ccb50fe186680ed35a7511c4eb00259867005128305db4628c247c1014207a5911e8f50be52cca9f432e7dd0728c7d01600080029a0d92802604ea594c0ee7427e8bc3a58ee92cdf8f36ec304004b500a09813a96,
  0x810f30b62be535db4588c51841e9421dc90c6e26e0fc82c3821206c940130c548e09d4c0812ee255468df8101fc10122296b39cb962128001020b63cc534af8364a009862a471dc90c6e20b04ea604097712a9f096a96,
  0x925e0ec9933e1344d69d40489f5dd3b44ee4bc008004082d8f315f29a3b9218dc4dc1f9058704240d92802618a91c13a981025dc4aa8d1be1fc30bb68c51861714207a8f62c5149e26c44a00508aa309514b5a8e48b10c1,
  0x52d264df99d8ec27e344b635a750b22301da8a6420c899c2b0f71a2036d1c3b01b000730d3402190001d0a5b0927e9d2b4f9a31dcce9bf398698d69d48043040014d06c9401302752ca62040038732d43f8610020506081d,
  0x4a01f86e02718a09a0420b4dca614b2470e02050917712aa346f801888305db4628c31661714207a3084508b41d1aa5520540e8da3401b9a08c2719b03ac06810131244b39e897d0020000281a8080680020404c09d4c49b,
  0xa0a60638835a6bcb79aa0793400d40d38e3867181a0005363146107aeda170254a0055090924861fc3090f2442ec2e0fb1f29893798009eb3d791960b8002554ae41c06c0020416c798a680396d0e65a87f0c23b81b243,
  0xff2d40180149c24c0d0499a26b4ac8d81180040015f4082d8f314d00209528015124925268954241bd3e0804d024d2700396d0e65a87f0c2eda3146185c5081e9fd11606d1b4ad8d883a3520540e7924dc998d0510ce85c,
  0xc28c631164228ed9140ed23e8da74a0e32a8a63508740e87e21cce90a8f50aa268893c84e9973ee3b81b1f4486941f40dc04e3141312d416a6123a7c102254bb81a000e852d9fa50cd3e374b041412671cd175c00c00061,
  0x89333cc6842486249280253be7c0f2bdd196001db06146c3051ea260dc32c004589c3450608009ad3551f09d0010e400cb64510d40d8038c4184b2231034232374e840e8323501a0008391846a8d081c4600029a7985b204,
  0x1a1454612a188bd96016217ae59c99a71e000275d149e2631130e00002d8f315f0a8569408ce00057c5b1e629a06a6800196c8a21ac3903600e3114276c0f8e9c6e30481e3246a4193a04e9930a832e1ea8143e56a5c22a,
  0x2b00914605108a92010243810249280f20007985b14d2be8a21ac6240a81ce9cd01c07fe2cd149e489a64444326050a13b607d0f50f8878f433a5b98d0983c0ab1365180902884549008121c081249407800029a57e1ea81,
  0x41c232354e340a81e4dc998d0674c98e03ff1122ca2aa29322792261e110d0f8878f46351f4b70983c87980d09e1454612a28652c622f6730b00be80521840960a431f04692c84f000b555f8bd1e6000f315f028ed8e9936,
  0x76d188a149e93821c462268e71a909a0e0dd1b8370009a1189db22886a74e2c443a2887e78c7a97081639c6a426831074449d08a84600047c338438003cc2d8af94d03534000cb64510d61c81b007188a13b607c74c0a0cb,
  0x6eda3114203534027c9e8c72704388c44c1ba75cf0a2800c001e616d2d800c394510d40d80303413e3183e76d188a149e93821c462269a074c3720540e630ffd148b21b8001e616d2d800c394510d40d80303413e3183e,
  0x7985b21107c5080d2459d600c30cd02643b48f96402d302072298dc80c7acde3e68c4278009d600c008619e080e3446e46f340990ed2c805914cc181d33a6021f4773b0bd2050340005b1e600274e1ccb64510d40d83e
]
private def chunks0LR_5 : List Nat := [
  0x4068de3401a000798af8b64225080d24500600430cf144e89a2221b4f13011e1759432e0b22309bd3891881a000798af8b64220f8a101a48b3ac018010c205a8a4c09e25d513a268887cd3c2364792865c1644628c27486e,
  0x7c185072309bf38cb24b82eb2dc2a06e1dc24cb00831180010214d32600d11444436005104ce31a050d18614863704920b4a02a4588258107c0f28c92c426193aaf2981154706e00080d1bc6809e0001f4eb09e1ba5781a,
  0x118816560524191a82900029a798af8b60345090883e00600430caf69c051115358891650da204f110e6704f9e49151e226943194c9a051191ba7104246c1ba748544631e65c175084000f315f16c84401a228889e10d942,
  0x23e450b223802d111104ce45348d1b2319d2068001e616c068a121107c00c008610840582922244e8e25a44393c8a10fc9c97021c210003cc2d80184202d3200d1424220f800c448b28813c04f8873c922a3c44c7ee50c65,
  0x8b88dc2900000610a31461034ed80086102d320291f544e1c626c5c407452374d04525900b00000605a640428c51840d0010c31122cc5d44080e8a4ce8dd341149640a40029225b02cd3c210000060043081a085340990ed,
  0x52ca38118160012bce9c444361fd104cea48eda21c5969d4d692b49a50d2e30c62002184b2229a574b1a652e9324ee4d49340a8790ba318d5381060030000040184276d18a3081a860058990528b31751b8010010c113871,
  0x612f0d2f1af3584e865397034000a69e62be2da924618c40f4a134ea6aed8e987f2652bc00c448b31750da204f080ccba37887338c68039153544e9674792dd3ca1e2ea4cc5ec649828164d8ef06c7952813904e09a0413a,
  0xa5d4be49b4da654c40d0003cc2d8a6a040da57e923b60fe74c0b2278b04ca2e2378a865d01b4ea6a7d62698d8871863103d2852bcd18010c32284e9672f52dd02a1e9363bc77036114794fba434a03720420b4f42a4998bd,
  0x35a9384994e2b2360c206e000534f30b640865cc68ee06c794fba434a0f986e02718a09896a0b4d691d3e08112a5dc29000a48ed83f9d302c89e2c45c4067d626caf444d3a9ad256934a1a5c618c41840d1644534ae9634c,
  0x2c89e2c1328b88de2a19769d4d4fac4d31b1863103d2852bc0a1a30c26b4370ee06c22921a501b809c134084169ad4b0a93a82302c0520989e8998bd28ed79961260340010215f1dc90c3f0dc4161c16a28c24055846000,
  0x8b880c9923703522a30c62886274bd2059363bc1b25004c315238ee486371058274d6204bb89551a2a60407e0c31504534ea6a7d62698d07a5080a1a30021310f27a6122f4b728b57e32c001e616c5350201aa48ed83f9d3,
  0x2c7d513c4d8b110e2e18d4068de2a01a914274bd2059363bc7703611490d2807e1b809c628264169b935a470e02a4638814245dc4aa7c25a32c29225612c74b71056da058001e616c5350206d3a72be923b60fe05913c58,
  0x7a509db309118275138031960005b1e64081b43f0dc4161c1090c74a03152393295e050d6a5d13b3585846463a8141990a8d6830d5ca467cc344801a000535021e616c1b69234ea6b186313b62652bc0a1d33461fc00861,
  0x7a509db01434600430a2503432c450680f623d3c3c21ac4cc19a7a06207026253038000f30b629a810368610fe74e579a3a4918a3093246e0d8772431b89b9058a94a009862a4704e9ac4097712aa3400a25034160cba03,
  0x4d6204bbc080fd49230c6207a509a753576c74c3088a0d01ec47a787849e8998330007985b14d4080d92802618a91c772431b882c13a6b1025dc4aa8d3a6a5a579c80fe2a5374080fc80c992378fb491a75353ca63630c62,
  0x76c74e579a30fe004308ee06c794fba434a01f86e02718a09a0420b4dc9ad238701522050917712aa346f81c0a41310f01a066c244e8033ea89d3d08c2662f409bc34bc4e865397006000f30b64083b9218dc4160d928027,
  0x12a1100aad24244d837b5e4f80780d00044e88a7881300149230c623a72bcd193200218501a378fa00d270930dc53841c8a13a3964da058f31910f0030007985b14d4081b4afd2469d4d50193246f1f4c69978c31881e942,
  0xa6a86e6718d02c0f4a113202868c008619ab2e0c99758f21500d2431b824905a501522c41282718a098f81e54d691d4b0c9102720b10982ee73957b2712a4d814cca02c000a695f4086340a0ee21809524a4e49aafd2814e,
  0x69600e79d2a0060029234ea6b495a4d28697186313b63a61fe5786100604e224f24368813c44347889a32a179014b9a60162c94ae9600300057c5b14d40879a924618c52bc3f9d30273c9db4444f088221a3c44d19502b4e,
  0x75d3f5d601a0002d8f314d2bf3ac018010c2eda314618b31608a14207a2dd1ecd085d0f66b12e3267fd0297a0a8a049b0c0048058244734268624481a00053400803310af41010881090d2809202c0029234ea4b4d5a4d28,
  0x35a96da7ba53e2698770364869403f0dc04e3141320b4dc9ad23a960e0204e61d44245dc4aa8d1be07236a319c682a74a3645d0140e00033a6fe0101c00000e7581a4b4e852db45a66e954334fa3f4825852109338e914d1,
  0x9e33c13943d99e8bc5a8ab23a435918330006b5270932b23607381e00000c0081a44218699ba14b61090d3a550cd3da80fa9614f8fd049a81345a881c88933e432381eb3c5392188f68bea1c41038001023a150d2c024cd1,
  0x4193a02480003918401801034885394de9b8838220000c26b4ce81e1dc0d921a501b809c1326b52c750df833190108000b63cc810368ee4861f86e20b0e0849370c706c94062a47038ed80180103488430c448928e07aa1a,
  0x1dc90c6e20b04e9ac4097712a9f096a96398698008033c21dc0e4618c462064198198009fd07b0911cdf1a054186e24dc223be008000364a1020772431b8070018204c82ec3d800038ed830a3645d0f4340000391863120e,
  0x534308030021dc2146d46207230c622c86b41e9881dc0d8f0833486940d30dc04e09a0426b52c730ea0689d2654fa002364fe86507b936816398480409645d802000534c11df7b41ec0014d4082d8f30364a009862a47,
  0x4a00550906f006004492432109344a81a44286a2281c8c31881e94276c6224d9b640a8c239c7923e120a505410e171691eb262519f11760ce4fc210000c26b40e0030021dc2146d462009270932b23601a4445108e022002,
  0x29a8103081c8c3188b200303400510cc84351166123876c0f4a14f248a7cd18c440d13a4cacce81d334c402549293849a501565646c0924864208c8440841b9102781cc1080014d304401b3044000534f30b62be81124825,
  0x200c0d2210053210d4450c207230cc2470eda3103d2853c9229f3462124c40423c2592220689d2654fa07b9368163504836c8c08f8364a009c132961dc90c6e26b3a9338d6a201cc9d8d18d63902ec2d031062000f30b6,
  0x16c535020610391863116400606800a210053210d4459848e1db03d2853c9229f3463110344e932a126671880843b81b1e13e890d2807b1b90224da0b40a2b235048062080988bb28c52cbb2fd5e62701880029a7985b15f,
  0x99086a22cc299c8e2224f248a7cd188680933a4ca83103c3b81b1e13e890d2807b1b809c6282681082d35a47158204bb8954f84b5f18480849d810220004000a68030028680d2213104c45d9462965d97eaf3138108001e6,
  0xb88e10c4f10ce000f30b60391863103d284ed801801034886794df48a1700001c8c318902a079320c4000020060040d2210c33210d4c281c8e09d81e000535021e616c57c3081c8c3188b203d284ed801801034884c4002,
  0x683b9218dc4162b05aafd106000d6a4e1265646c034068000f30b60060040f0770c26b40e4618c40f4a1020810565282d206c0b4498340fe0000f01c8c31890720c0933a9d704900000c0081e0ee0080d2210c3241d746d,
  0x50214e3514a49a095281eb126361248953100550906f7c41953e0800cf26849243200420971820906b5bd3581bc1d8c288c0008100e3b60c200c0081a4420783b8fa09200818c9075c1707ac3d4713c6350484341fca314b,
  0x3043d61743d2f420c1982549293926a502b22544901550290d0905321040037ab94f823232819032000a6a043cc2d8af81c0c200c0081a4420783b8fa09200818c9075c1707a91f76d0ba1e97a8c31881e9421060cd27159,
  0x3452d3707e4161c1090364a009862a4704e9ac4097712aa346f8968110e8d694276c885cb2901ea7b5d30330007985b14d2be8100180103c1dc0101c8c31881e94276c069109880c23e8188499211a833bae09052a4d05c,
  0x25d2664d2170040000081e090008188498d40780006103c0700cc490680d92802704ca58772431b89acea43a0061fc199261800900f0003cc2d90215f0c20780e0198920d0772430060043b8dc8c31881e87f17696465032,
  0x8f01de318140391863103d284ed80d22126c558120160911cd0c4f15181140f000006004014780ef3400e3b603488430a888b88f66b48925c73d0c22a8da0640001c76c00c0081a4421840101987407a2e45d4703d678454,
  0x3cc2d8a695f0053400e4618c40f4a13b600200cc40618c71e00a0770320c64389d0a864c0f28147a0ce3504802caf45d8190000723080300206910a0e467384198003cc2d8a695f005340008030320c64389d25d268c9854,
  0x9000a6800313a1504381e3272745d8144440582e0003cc57c5b001090071db44300534230c6207a5080197a8f2878bac0e99e7e0248003cc2d8a6801038eda30c6207a508a50480053400198813a21cc9c9d57a0500f000,
  0x60043ba789902110d05c000071db0030020691086147b170338498d51901984900019c0180103488430a3d9e21702484900000c0081a442071db06147b17230c6240a81cfe0670007985b14d002071db4618c40f4a114a,
  0x2a049b15504805803b991744849835a0fe000f314d2be2d82485c0053426b193038eda1ec2e0331863103d28400c0081a4425ea39c6a0a867509a0c468a06754de26c300aa1b004805803b991744849835a0ce0000e3b6,
  0x9540691098c48b370d807f01a64e1e98800e0a441931176090538dd26c1e49fb0914620c0014d33a64c41b98718510f824e106000f31362aae645d121260d684180016c534af9e60b800a684d632607230c6207a509db003,
  0x10000a69e616c00a680140391863103d28400c0081a4426205d94b04829c6e9365ace680400a9840200014d3cc2d836a040041266b0199a00040192e0391863106740b26ccebb685c7fc704658d60f4a10879380502e20c,
  0xec9484ca5666a56c050003cc2d8a68490b800a684d63260040192e038eda170198c31881e94203488433a0531926cff8e048a67632c6b10e8324e4dc954050d807f01a14427083010082041442b69416f03605424dc58e1,
  0x534f30b62be810018010348840ca134e4071db4618c40f4a10082941202485c0053426b19387b0b8c40208105112803606a2480aa4912693521a120f4258f590822a1bd5ea7c0a85e902c658d6f7010a0c09c175ae4dc,
  0x1803a08ac9d50290c4380d1b85e8c3a59520028001e616c5340180a262004c40bb2ec064ce81c76d1863103d284020a504800534024cd63270f61702457a4d8e587901a1519597a0ba1d443205778e2a329e10600854a019,
  0x14000f30b629a57c014d00391863103d284ed80180109335a1743d25c64c2e00809002a4da052f41514081e1802ec0b008000534f30b62be0040e3b68c31881e942010528240490b90f6170029ad340019880142ec0c814,
  0x2f510e42a1702c000f30b629a07230c620053400080325d26d029930111100d2218baed81e9429e4914f98680a8028244738d49e11a03392e85c0b0003cc2d8af80888807230c6207a509db0030029d80b0774413226721a,
  0x60040d2210113c80101c8c31881e94276d3544ecd647910e3217a0909d8100000060040d2210111740e4618c481503c9b032000f30b62be00c0081a442022790029a007230c6207a509db12e9368140b4648f21210f276,
  0x554cac0682a0007985b204486371058924a009d358812ee25a0400803918631142034774303a6042000f30b629a064014d00391863114200200cc40203260580a0c01d045631a43124940129e173e318300160007985b15f,
  0x43c522219f26480a8001e616c535020029a0052318e818000c0b1310026205d97603452d108089e407230c6207a5089719322b26d218dc12482d2802504e314134083c29ad23a8e7802041f8792ee2553e28d042f642e963,
  0x34058a5819002884044f28bb1100101c8c31881e94276d3544ecd68c91e51e04843d10e78a8c81d1f4bd0110ee5a04a03000057c5b01603200c0081a442022790029a0071db0c01d00a8df4d513b35812a4d8c91e51e250,
  0x48ea381f8350a8a9d5509706a000a6a0406c940130c548e3b9218dc41600a680300060581519304872d358812ee25546a7c3e0004f093625d26c989881765d80d14b03319243848042af5ec80d2c6e281a8003cc2d8af803,
  0x24ba4d8bb0320222201c8c206910c5d76d1881e9429e4914f98680a807940c6a4680ce4ba17066000f30b629a00a6800302c0a8181930481e49b00125d26c989881765d80d14b4420227901c8c31881e94206c94062c08,
  0x2853c9229f30d000a684e39d28c00c80029a2d80444400534001801034884c401902c2eca582a0604b8c982426c0d4498338c91e42421e290af60717e01a238c5b263da058001e616c534af8029a000c0b02a06064c12136,
  0x176390841062049d9218070861184933e58c1c865384054000f30b6004022220030391840d001443175db46207a50a792453e6065154c843503a5b854090079690bb03c000f30b60111100181c8c206800a218baeda3103d,
  0x3400510c5d76d1881e9429e4914f98194553210d4cd99c87c0140e96e15140cd0326184038435aa490a32f52c4e49c89af060000f30b62be022220030391840d001443175db46207a50a792453e68aa6421a99b3390f9b0,
  0x51ce64ad80a000534f30b60391863103d76c5080100888800c0d001443176792453e6065154c843503a5b8870a91e26819325c6200f46a40b194150305a4af4a584228c3a08a82182a078001e616c534af80888800c0e461,
  0x328aa6421a81d2dc0520c4693864b49742e0280014d3cc2d80e4618c40f5db1420040222200303400510c5d9e4914f98194553210d40e96e21c2a0168f0674d84d03266200f1361805581200a00e122352058ca0a8230dd,
  0x7985b15f0060040d2210113c80100a9ab3591e4f1038eda2189d8bb11230c6207a50a324792f40802421e29703a3ea8c0ee5a00889402c000f30b60111100181c8c206800a218baeda3103d2853c9229f30d000a6812e,
  0xa811d1a894aa8751239d4501000000c9b9327f8018000026700100016c798008030348840e3b68c5184a103d005340044448bb3c9229f30d002a6acd64783050701640e0c4db47d9914e9a853da7d501a8d43a8887a81801,
  0x7a5090880302c02a419758f332d038a60140026421a14d03903c7902c000f30b60027f81e94242200c0e8086a14e8532078c922ca54658d71d1062784362f24a2018b07d51e4ef014000f30b60027f81e9424234f69f21b,
  0x8df1f90d80a0007985b00107a5090880303a7f8050190102990381a2951ce352784188cd074ea9d2800040008cb1d11f2780340026453a010d40040003cc57c5b03d28484401c832eb32e410a640e064000013cc57c5b1fe,
  0x68784fa07b03c000f30b60025340418807a5090880303a2740d14a01519e36c732c880103a8f14c8ba644e9068654f09f40f6070001e62be2d81e94242200c0ea7847d1e8bad4301481c534c8a7486da8b50a7f50405000,
  0x8b94fd0c215a8337e91b5145950c0f0003cc2d80403d2848440181c02c078a54748e086c0e00002c07632207a8aa3c534548814e910b508b80790dd3fa82d46a1d4403c0000094d31119e36a3d4008ba794e39d28f0cacd5,
  0x2be8f82995a502080001e62be2d81e94242200e6447f14c5d503c7e03c000f30b60100f4a12110069e00f0160148f8a5465014000f30b60020700403d2848440181d4371a6382002951bd03a8f14d0fd10440a751c510b50,
  0x3986d0ec3fb0620000100149c24c89873060000af8b6002008100248f339a3504834c9da361480545004987311ce141500005516270a210540010c23ca473bc150000022861e97a04800000a0c41d246752000420005b1e6,
  0x9e06c418a462a2575ca031000810368ac16ac3c18800002798af8b607a5090880340e0863549029480232c6b0411e4ba82446a0a8bd4434488f26f83143d3151082a000004011a69d66c4180ee06c90d280dc04e09935a96,
  0x8a90fe202218b80c41a4d70668f0a54f28d68611ac6c0140000080234c8f67923c9aa9741a0ee06c90d280dc04e09935a963a8730da3fa0680001883347b3c91e2268ca0c4004d793e08019800004698a521e4491951e4f2,
  0x1000001a070431a8108003cc57c5b00a0320f4a1211006074a5465040070150318b08862e2078f2878baccf0660011e23d9df3c910831001150122070540025f4ba43c070001e616c0200f03d2848440e81c0140a9478a6,
  0x47889e620080007985b00107a844a100886002845c6b419284104b496c00d038199172513c21b4008da6411e9c73a51481900000401a070431a8ff20c41d25674200014000f315f16c0f4a12110100281982114d33265975,
  0x13a8fa168e24505042fa4e0e31605ca3a032002754ae26e8d656a1d8868f113a248ae7cc050003cc57c5b001006844a103d0110c10380a1172da5a4a18d6081064792ea064ff02a03d2411aa1b40133e664e64532b50ec43,
  0x1520cc004ea03b2b51ac2d9af3542fceb8ae8e111cdf04200000c3040f241004ae9280741080a03332e3f4484368825a819000006574501428a25a01e8b013e9181304200113a249be0780000195d0c10383e03a028b0c79,
  0x4133aa574e603a0851401e9690b4d1a3e46b1e64397a9c320101a1b9d71022ba229be160af03397d34cc684c028b285e9462a0b301700e09ae355f8e41100a432aa101c000012043466b43708a1dc0d921a501b826905b40,
  0x8f68a11017a43a7725a4cb0a656a3f1a303c9192709b1dc0d8efa434a01f86e02718a0983826b48ea58409b43905ddfc0954f84b4c48723885c4c8b3c5b20100700000302044a501260d80f0000027985b14d2bf24100494,
  0x8d886d0820d97d39810a2904200000c084a00d8498190688a251cb51121080009d90e0d4000010041cca08e92b20d00000112693a5b4b41120640014d002009021e616d0c103c9040139a4a03e3052ba7501941203850cd6,
  0x1b826d04c7b9002c10dae96812f88180b0989c02180040800800cd794600e1820706a109270ee486371372460fc1c1090364a009862a4704e9ac4097712aa346fa963680200ea2896b288e41a347cfe63cc8b43882623c7f,
  0x88417d06a3c8b00840004985a8a2514ad4661240023e46528a5622809200000c3040e0d42124e920039001409cc038002049462a66bc3040e0d63c97a91734c0a04305510d1e2278af3c82782a0000050200294668e6ba43,
  0x4a009d3582652c6d0d69d43b40840000100400e182070100741a84248c938770364869406e02718a09935a4752c6d00720e0920865a46b47f2b4151d435a7680700001000e1820701c83824c7926e0d40ea28042872514ad,
  0x931e49b80e3fd22cc101d96d2d2358193460791fa2b1dc0d8efa4695b3a623c8348694054a003ae1f86e02718a0982618d4d691d4b1b4390fe010cd637c2c0052e9136391a01865165b97f02a000004010191dc90c6e036
]
private def chunks0LR_6 : List Nat := [
  0x43911e41a29972238d315170a0280000101c7f801c3040e02a4a1654013a27482a9450f50ea2e9040280023646b35c15000002038ff00386081c0401d0931e64582a45128a569ea46c0280500029a8100080201000e18207,
  0x6c940130c548e3b9218dc41609d358812ee2553e12d991338c69e57bc170000010046d0d31cc7f41380024e1260d0248009d13a51f80e0000040100386081c0401d01c7f80520e9288027194049c24c0c9410841cc4ec79,
  0x16c57d0723301c802750552b8b102f80029a0040100800660a182070151923509d41c039004ea47e8ca56c3c9ae974ee22b0923b81b1df4869406e02704c9ad4b1d43681700d84e4b87fa379a3390fdc050004082d8f314d,
  0x2ee2553e12d52c750ef9e135a620c142d8a681ded84826e8a0a7c790c01864104e9901710d4c24713c911cee3e6801174e39d2838a0061000005038493fc2842fc90401398a04e21ea1840022144b3ae772380c0000009e6,
  0xce001020020023b9218dc4dc1f9058704240d92802618a91c13a6b1025dc4aa8d1bea58da47947c8e5ff4c39dc13a6447e14c7f88c1f32ca800a04e30ce000a6a043cc2d80084906c940130c548e3b9218dc41609d35881,
  0x310609ed8600ce3d51c4f19e09c88e8b40d1300274cb4352f6678ab21abb03380043d03a5e84e45f33c340004082d8f314d3c20d8c41df4a009862a471dc90c6e20b04e9ac4097712a9f0969827b6a5a7906743d03a6384e,
  0x4c82d35a4752c1c0409d42ee2553e0610ce81c208a687f3222384e99613117a8f40c26e3dad81605ac31b420c2000a68b63cc810248364a009862a471dc90c6e20b04e9ac4097712a9f09687e0e08494b1d44dc77cf09ad,
  0x4699270932825443988e70a1c0002040fc3703820b0dc000f30b62be008a6a210988bca928f40d1ed4aa3c27c50e78aca0a20bc08b9470e5ac0c2fe5aa49833800002810a6802304074d68491dc0d921a500fc370138c5,
  0x4169ad23a96102730bb8954f8a3438c5440c268ed80c03e1380600016c79800a040041b4130c548e90c6e20b04e9ac4097712a9f14b1b44dc31c3721247c8f22e09a22e2c1728b8064bc1f613624c0ddaf3210c61c400001,
  0x294f63807a00000502243124940130c548e371058274d6204bb89551aa58da26e8a916d368da170dcc3b800408008f30b629a1866b98203a81c208a687f3221d44088e8862d867996698380ee06c90d280dc0dc09c62826,
  0x558b0d518a40ca0005b002002810f34c84862492802704ca586e26b39869a23c4087456829a3e18a91d058812ee25546a7c368194c816d09c729fd87707c1e84d898890f245612565a1940000212494062a47684abce70a2,
  0x12aa353e0662dad083b800408534f30b6006020050619ae0323c95a0a690c4925004a784c41df30409862a471b882c13a6b1025dc4aa7c25af6c2440803b3221d440a7532d10b5034c195ecafb0b4234022bd6742ec15837,
  0x1b882c13a6b1025dc4aa7c25af6c244080c335e3ca3e0a656832a1a97d2f45607a0ccbe8a32b55868803280029a1204925004a7860406e310f64e105a440af5618bb0f4001020024862492802618a91c6e20b04e9ac40977,
  0x4249b8331272da1380f87739c2b08bcbd1060010200100490c6e26e0dc8484925004c31523a0b04e9ac4097712aa346fa9636826c4c3fc59c8743f80029a2d8f32042be029218924a0094f098800677c0400c30409862a47,
  0x97a7090e8650000045b1e6408af45da43124940130c548e371058274d6204bb8954f84b546a963689b863a3e160da92129e1741d81938882e33c3b0003cc810d3243124940130c548e371058274d6204bb89551a9f14b06e,
  0x9900590d23e0410388c47e3fd19cb4884000810f30b629a00c0400a0181866b988304075218dc1241b905a5004a09c628263c277d35a4752c204bb8954f84b5ed8480ca87a1fc0e97c0f8d31cc0fe20dec85a05abec02076,
  0x1b89ace61a63040750384114d0fe2044744316c338710e20000089d06b22cff08400000405008006184060651dc9384987310e1c26408414c194000019ae0763e4be43511e65a2f43d1223220947d1ec438000020f8a0cd7,
  0x1b809c628264169ad23a961027305817712aa3438c648f22102421e0630fc1f07f112232630ac0eed0975a8b204af40b000002008da22144b3ae771d8362fec4600088111d10a2f98c2240014d0e00d92802704ca5877243,
  0xe281c208a687f10223ccb44219e2d808000004018080141940b4d613b354438358c91e4189fe43d20e1fa1c45f1ae6344345688512cd82ca501270302821c40014d4080084e8169ad3566818803a1c0d30ee06c6f921a50,
  0x19e1c40002d3daab57086317450d5d3b506e18c001262acf656582d08cbec3380029a004af8dc00660a3da095322e8982668403448205a73ad94930650002d8f315f47c14cad2c8014000a68033040740400a0cb3426a816,
  0xda620040033040750d21e0993221d44088f0b11795213b1200542d9ae974248ee06c784efa434a03703702718a09a0409a4169b90926b48ea5863881368750bbbfd12a2586fa7c0ca3d4454f20ce9b45c063768349a0308,
  0x48ea58638fc102750bb89512c9f14692d1be1947a88a9e419c31920768d88690cf680194004be99f31d17cbd98c8f44480003b1062343b4e48684ecbe98e8e0438000e32fa67cc745f2f66323d0e2000a69e616c00502002,
  0x14000380364a009c132961dc90c6e26b35a75027067000535021e616c008c40080066080e8870e22250d21e0993221d4409990b11795213a02a244d74bb194248ee06c784efa434a03703702718a09a0409a4169b90926b,
  0x1511c3896d076f657f08d0c8ab5518be0e200000a0416c7980107006c940130c548e3b9218dc41609d358812ee2553e12d51aa58da1cc4dc31c3f1a609c1e4e53fb240f4c1936220cd5cba1739e41c4001e616c8bca900a,
  0x11cfecd70da6fa2f81bb9365ae385c08f15e2698808f0006d4dd3bc11c000a6a0416c7983298801000cc101d434878264c88751021607013a3b81b1e13be90d2807e1b809c628264169ad238812ee2553e28d0cf35c2995a,
  0x2ee25546a6e8f5314d70da09cdf43c837604fb03f818128000a680116c798012040db038380364a009862a471dc90c6e20b04e9ac4097712aa354b1b43989b8638033be6980418203a27433cd747c56a5ea2f1593151cc56,
  0x8581204a08e8ac6f0e2bbc0e200000802859038380ee4863701b25004e9ac13296368730d33fb1288bd0e4bd98d1951e4f29e06c44a0004080043680281c1c01b25004e0994b0ee486371359cc368699fdc2c18a91d05881,
  0x41609d358812ee254132960dc8493709d4e400cc11d2378ef0ec1b99e48e5204d78f5082630d021adf04c8000020084ea7249c24c249410e735c8b2399e425c0014d006104329880106080e87181c1c01b1e13be94047c4e,
  0x1343f1860a30002d8f32040da00a20c3b12e0d92802618a91c772431b882c13a6b1025dc4aa8d4dc31c3721213a9ca6bc7a8ca19d1c4ce9e42b086a234811604d30161868819333144000a6a0412e0d9280c548e3b9218dc,
  0x486364d237d7ee6e45200029a00c20982148288510004091061d89706c940130c548e3b9218dc41609d358812ee2553e06e4249b84ea7247c14d1ccbd8af3be628ac21a28e2c21516ab6576066224bac5200016c798368c7,
  0x1eea685380016c79800a040da0080444187625c772431b89b83721206c940130c548e82c13a6b1025dc4aa8d1bea58da0c713a9c80ec469af1e92ec653a819d1c4ce9e42b086a23480291ff89a602c30d103266629800002,
  0x4e48684b8ee06c90d2807e1b81b8138c504c82d372124d691d4b0c71026d0bb8954f8a346f9e13be2884c8a647c14cad23997b316790ac21a6c453c507fe8545aad95d819888aeb0ca0000106d2be26980b0c0125a95d0ba,
  0x3689b83f3fb35c5cc6d0126fa0ddf6018064d5c4c29f1222bde1b420c8190000010046d2794f03b06c5fd89900080d0b4560e20000400303a19510a168ac1940014d0022d8f3002408620018410106080e8650e31062343b,
  0x18a09905a6b48ea58409cc2ee2553e28d132190da93a1447282716d0766b9df37c3da2f81bb8f1440026844e0ce8fa51ca297a88051000002810011a60e03b9218dc06c94013a6b04ca58e609918a91d058812ee25546a7c,
  0x3982641d8ed31a795de83b0000050206d0041c01b25004c315238ee486371058274d6204bb89551a9f14b1b40fa6d4e504e2da0ecd73be6067b44c3386ac0c81d80029a81220c563050384487034c3b81b1df4869406e027,
  0x986081dcc831a299218dc12482d2802504e314131df3ca9ad23a9677a204998782eeab84a82351b3c678012478c0e5109b44c9e25b0bc000534c69822004315d0a6000534da9820e0698770363be90d280dc04e09935a96,
  0x18a09935b7b48e2047217783a2545e00029a810f318231a299218dc12482d2802504e314134083be79535a4752cef4409330f05dd570950469f278cf04781466b4a25fc898938215923000014d0041b5020010fa4e8dac41,
  0x12494062a471b882c13a6b1025dc4a82652c00c129df96d2d00a1c883a3904437b5d21e4600004080222081d006194388a2099158209b53744e83e8bc1810ea661ca0150b10e4b69680640f0141dc0d8efa464869406e027,
  0x40761d4c84862492802618a91c6e20b04e9ac4097712aa353e29636800c129df4dc2f0044410ca1c45104c8ac30060ccc88e730d309983efecd71731b40dc2737226c1e4191102407b5dd8c60000290e42c18200102243,
  0x8ac106640c6260321179521831214acb69688250da9917800000a040050ea64243124940130c548e371058274d6204bb89551a9f14b1b404a9ba664473986984cbfb35c5cc6d04e26c1e490357064441dd9ed19000000a04,
  0x196002794f044432800001408009218dc4dc1b9090924a009862a4741609d358812ee255468df52c6d221c3d7f28f113cf219200000a098870f50c23c9e4318001e616c57c00a43124942040bc0111040e8030ca1c45104c,
  0x12aa346fa963680222081d006194388a20992da5a46b346720658ce40033271bf91928a454a1d4413a61602a16446c4e8538a0ba8108142049c0678009c537d160ce0000050012c9c68a46600096d2d0652220273c65123c,
  0x95c34a5aa272142a2708b2236ba86b00019488809cf19448f069000002811218924a03152386e424371372009c68a6744e90542c88dca22142a1750d10000040120417890c6e26e0dc8484925004c31523a0b04e9ac40977,
  0x382688d04061820026aca19ae8e07acf19e1289130bc0000222081d0061c4328411441305e0ee14c066640c10e13305300003a00c040650e228a208bc19e344670d64588a6730bc000811218924a03152386e424371374ea,
  0x4e9ac4097712aa353e09652c752041df8f412ca922f9428722b0413053221d4480ce26c962104593725381418328a3608a412a645d130840d68319260c6001020020da90c6e26e0dc8486fa0b4d6204850a844cded801ba,
  0x14c0000e8030101c432c4114d35e6a8bc0c731e070670c60003281d006020388a617935e6a8491dd286208ce0c63443180029a2d8f3204002074018080e3104328a6178339004f29af354248364a009862a471dc90c6e20b,
  0x27985b0024081b4772431b89b83721206c940130c548e0792326b1025dc4aa8d1bea58da1c818e0502621b5962f89a1524eb3302d9071b27960cb7b7fe0c84287961c16c0024081c2266322f8f48e61621d4472d65b21b,
  0xae5792027208260a2742c4472da5a01903c3b81b246486301280dc2601d4db9bc04c9ad4b1b40b7320c68851825485f47f19e000afa04594aa4560c10002d89a8bd5743f87a37217c000f30b6002b2ca94838fe7f842800,
  0x98c2ac86a1f96b288452eb1a0ee00a3b489e5e4678003cc2d868ce245339a738552b8b346b0003cc2d8af86303a00c040719e415caf2400ca298260cf4731e91795259433c0000129a7985b0080ca074018710c73c85304c,
  0x18e428409b43b05dc4aa7c51a37dff89b610c00190062ccfb97d8d72da440680003cc2d90206303a00c040710cb3c92015e0ae33e2343b13a25d1c8ee06d35e50c7a4ba90d280dc0dc09c628268109b90926b48ea58ea0d6,
  0x362094138c504d0207708a48ea614b26948c204da1d818e5dd3509551a37dff89b1f8c386b8003cc2d9020010da0085e0cb4e46c44e89747c14cad2381dc0da514a3486941142271b81b8138c504c82d372124d691d4b0a9,
  0x2f53150095e0af2502a95c598194002234391083280029a0200198203a104328710c69c8678bc1963422743b85888d1421c96b28a210ca02928c6b863000004010d74a00d927093282458398d70007985b00240800436a3d,
  0x218d1c0359aa0221643b03b138018658ad45067c9e19628a8121c4008da23ce39d28a43280029a608c421e81c2243207036a6e8f09df77833c000013cc2d8afa3806a7fa6aa3d0cb1ae3a2354452d10f22581c2266322f,
  0x486371059fe94610c54843000004120a14125ea3d8240000221643b0cb358249ad1dc0d921a501b809c1326b52c750344a20428a0328000100762723d0cb3ae78d140ca000010010108e0328d737c9384994122c1cc32800,
  0x10076270639167fa162288e0050bd02410935e1d8033043b81b1df4869406e06e04e3141309a4169b935a1248e31c408b061c5dd810fc12a02d3e28d2da10cc404843c7857dc3f0080e83b043000005020364a0315238ee,
  0x8e31b2402359231ad0021c9d539d14cbe98a86d01ca38ac8943b0000cb35c0442c876076270630065e91404388689113c5696d450678680000040442c45018cbd48b3fc826400430321c00e043000004f30b60041b50214d,
  0x12907cde81c00135e51cb544434a75a031a0000008680c6196458243fd35c0442c87600c0e8764131c6364804208d6754e71a128d110d29d680c3b00029a654c11880381c0ef9f43c2f68680000027fa6b80389110d1e218,
  0x32510022e25938e5494003c938328000025350206301000c0ec4e8770b032cd79167f8120680ec8be3f8d03101200e21e0e0698770363be90d280dc0dc09c628264169b935a1248ea585608139845c582eb2ee2301b895,
  0x8e08a06c0008f919d100d70000040e4d747c18c0400303b0b850c7c8ce1da5e8650d08c901c959d6801172229521a00021a9914ea2321b6a087a37d3d0ec00000a3e1430b8018654652550022e95286d114c898433034000,
  0x8f68263e4670ec1a0000019ae18c018d73fc366352328d72450fa008ff3aa7387b0e12fa6621a1ba000a69953107d0f087b0f60000086301000c0ea2843b1ae20c464648911289747286a484c54008b6734e12803640046f,
  0x8cb1ac6ca328d43640000103818c0400303b35d1f06894528c6ec7c3fc360692224073ac340000028f801a203eb2f63da090ec800960cc9c7322230704585006e800929255190760000040e4d747c18c0401d0d03765ec3d,
  0x923b81b25004e90c6e26b04ca58ea1b4416204d68034713ad018f54dc1b9090c548e5dc4aa8d1beff80427288218c0e8764004b271cdc0f68b0510d90000040e09d0d08e001ceb4073c2788f50c67f850a1844e89a3dcb6,
  0x1000cc101d038274340494706b4770363bf3ad21a504063703702718a0987aa729e33c105a6e4d684923a968824745a0c71026d0ea17712a9f14692d1beff84d3101f83645e137310785ed81c000810010011b20704e868,
  0x4ca58ea1b4811106232234805782b8d698f31833a1f8fd2d4ff47339068dfb8d90008105b1e629a1241b25004c315238ee486371058274d6204bb8954f84b4c41e17b6870304419e488c34000002810f30b60041b4a6863,
  0x3cc2d80198201018c0e4d78f5194249df0d09740ecf21b28bca904b4391a86ec561bc89a510c245931e070671b200000cc68868b06712c1bc000f30b62be900af057594374001e616c004014f20923b81b25004e90c6e26b,
  0x1c03850f90d15728a5a8a3602c304544f0120c80a2a33aa024000b63cc0050206d8d4274248ee486371370c706c94062a470dc8482e0679048263d88a4671b0850a8610ba4163b81c2000f30b62be8bca904b5943800014d,
  0x3c223c0000a096028004ef9e480c7100029a004f30b64081b40109d03818c040033040766bc7a4bb194248ee06c77d21a501b81b8138c504c82d3726b42491d4b0c71026d0bb89551a1a06ca038ad3bc2c22348057a2c09a,
  0x4004b274a369450f4bd08f0000040181c1c418c0401d13a0251f2398ad1050180a11e339004e31cb1aa480cf0847fa5124e9068a0a001a2580240022c01c3940014d0060200e8090383891cc56407106638a281c6203808f,
  0x31033c241e11591604a09a38a1ddde2443763a0468358e0bace89036b8234000080130b21d81c0c600c0ec564063986c8cf144288004d51b2364000010063390f2009c6396481fe91623d149409900643821c90639800001,
  0xae02004c3b2bc3821622399f03846a259692d90d88d0002d8f314d40800c0e0e21449002b8080130ecaf0e099f038380364a009862a471dc90c6e20b04e9ac4097712a9f096a963be69a162238ca076270633049c8534c6,
  0x4d60d92802652c6d25a4b603c13235c6548015caf0e00c73ae204581986366da2912920d659fe048520a803546acc010843086000a680336e0994b075260079230e030486e3f9bb02e2f8608940002d8f300303838851240,
  0x1313a1dc2c144900af0574463823288d0988780ccb496c3b81b01e486301280dc36e09935a9636810d019b54e416c6408531a250040003cc534008b62be02004c2c006070710a24470ec46a1e0323b80ec4e1806dd218dc,
  0x18a91c774b496c07923027486371358812ee25546a7c4dc31c372124372863443006a086458241600248bb19012000a686d40890c372121b89b8c10cd202c1a4000b2da2b0502fe074024001e616c004a681d0060200e0e2,
  0x4d6204bb89551a37d4b1b4437320c684c3044c03a9b501205c5f2a915802c60ae0254024000020ae048673ff19802c0014d0032da5a0ca94232d0dcc831a13004a1443233a4020045d2480480016c7990206d0320d928026,
  0x57d2186e424371372ae5941ac528af4412888bae92044196003a000534f30b60046342612a274578058ce5c0331103f9038000a68014091a101cf196d2d0654a1196064772431b89b83721206c940130c548e07923027,
  0x120025b4a142e8f25147b44002c0014d0028125b4b48d080c654a1196064772431b89b83721206c940130c548e079230274d6204bb89551a37d4b1b439086e641e531a68cef84c3040227880977a4cc3c01c07408c05809,
  0x31a9b935a1248e204bb8954f8a3404ceb44438a7700b4288e42bc581343326da299d40708b8b046b2b4bd0a91bab81a00bd328a2d5f80900135812021916070004b496c86e644a18d0021018cb19402c04a3e4729e0670cc,
  0x19938e21a2945d3842d8000032d6340d04700d68120011f38d148430012d6344eb881162770cc1a14091c0350740010a2238c802c0014d40800826468010076508199692d8770363460790da434a091a640dc0dc09c62826,
  0x51922c01d3a90005b000026344300100740583b8c80e91423c9440e8001e616c57d0c94508081e1604745053d4903b0002d8f34688611911421c07480c2dcc888e1c0770c80760f9089421160e8000019e210c67200,
  0x9aa19c24cc81dc344318784805782ba238d48b27523f0aa5716603a0013566bc680f080e75cee4701e0000bc19c1e0004688600200ea1440e1c45e0ce0c60005b1e62be0240403a47c14cad4a245016e3521928a1014d03a
]
private def chunks0LR_7 : List Nat := [
  0x1c421445a3813b2781dc6406a8a28104340023e644e31ca1c0a00090011a07106386128c681f545088045c420140ee3208b0008450442c8f68f8458009d73c1018850011a26bcd51788e101ceb0c6000f30b62be0241d4d7,
  0x12da5a4a18d032d112039d6234004681c42141d4b496c8881d00016c798afc681c418e1803a1168f82995a0b71a90c945080a681d000077190458008d0388318858608a10e4a29988f82183b07400000c688600200483a,
  0x3be0750e8a9192ba46612c1763921d1403e8be0a2ba82a6280004a20388750cc7b1440025b4b40320d92802704ca58772431b89ace41a39420291f4cc9443310e8c91400005b1e62bf1a90c94508081e1623e0a65694d094,
  0x968079230274d6204bb89551a37d4b1b439068e3400840138c503f9258840a046c432280002040022d8f34a10320d9280c548e02218468128024500a21603b92186e4243713711740138e5b4b404e0994b26b390079231a3,
  0x18e234504409dc634f2a144725782b81c59645c5813517aef53a8751fec640e0000022345022c01d48d000a00011a10188d0320200483a1413986752342850050000408008008191dc90c6e26e0dc8481b25004c31523cb6,
  0x9dc81c318a20b68f84a4a2450280004640868a0510003cc2d8afc40428900af057447162350cc4593a91f8552b8b305000029a799020b60da0200483a0991a0c101d9420665a4b61dc0d8ef81e4869406e06e18a9b909247,
  0x52a298000b63cc57d1f0532b4a685100016c798afc6886018c21a1928a1001da3e0a65694d04300018c1d46886022d1421c087330218001171a82d88b00018e5123e47810e78843000070040090751a21801d9d710050456,
  0x12000f30b600213117952438376350ce458039000bc0007985b4d59ae1241b2508103b8688782bc15c6b0780007985b15f45e5494a8b00007985b15f0860e8264688608510c9450800ec6709d14535c248ee1a333117952,
  0x534f30b640932cc69821c530d0a00b13a8e66b8491dc0d8ef9e5486941ef0dc04e3141312d4169ad23a7c102254bb81c000006344300100241d01c14080c218a61793303c08b45088e510ce40138c72c904527f86147c,
  0x1160023401c942234714c34288e63c81c00000665c68860070318788830ec1d09d47c2165123845128e3e0944447f91946908680114ce70380023443040f1e51f4a24511a91920e0861e0000019d13a90004300002d1c83a,
  0x48e9f0408952ee02c0000801222c0e4308833b83c1f39af354338499903b8688a0000535021e616c072341828600665a4b611a3b81b1df436078712434a1321230dc04e3141318d3ca9ad238812ee2553e12d7bc85103c41,
  0x3b0c23400903822c058630f11062343b0742751f0859448e1144a31287d5190cc08739d14809000534f30b64080200488b0391a0c10e214002c1d21413b35c338499903b81b1df31a79521a507bc370138c504c4b505a6b,
  0x9900769d3500102741d4468f350d0ca056a205a4d53da7d5000b00016c7982621e8c90b10c945080814584470740005b1e62be864a284052a070000010046c4381a61dc0d921a501b809c1326b52c760da1cc7f602c00008,
  0x29a64c6580016c798a78c2000810540a8000009a00c10001b58e8c000057d5a8be000004508a1000004ff0bd0008104b0960008104a8950005353d8bc0002d8f30d514c000008730e6000009411400000133611600004a1a,
  0x1b5880f300057d490f20002d8f30c718e000013fe1e0000f30b62b43bc00204100200000013683a40006d61839c0014d304398000b627c364000b63cc4b46b0002be9346a800004fe4688004081bc3780029a5bc68000,
  0x9ff910000810560ac000799c190f0001b58c90c0002d8f315c20c000a699220a000a697d20800000bcd20600000a101fe00000a001fc00036b131f6000f30b628a3e8000b63cc5487c8004082ac558000da009800f4,
  0x2beac89a8002bee6c9a0000dac50368000da0098192f0001b58f92d0001b5929270001b58392600057d62125000534ca91f0001b59191e00057d6611c000009a111a0001b582914000009fd913000009f71120001b58b911,
  0x29200000a0928e00000a0413626c000027ee514001e629251000204102204000010e81d0002041622c4002041522a40000270c5080014d310504001e616c5089f800004d0c9f000004d049d800004e1c9c8002bee789b000,
  0x49592b000004919230000088b1160002d8f315e29e001020b3166001020b2164000a697229c000f3129252001020b4168001020b516a000a6997298000a698d2940010209f13e0010209e13c0005b14829000000981,
  0x132e6604c1602c0000474503085f0ad0000210ca0501926a478bd018000008ad002000009e729a000009ea16c000a68b63cc008ed802000004cd9520000042c859000004b29510000048c118000004750ea0000049612c,
  0x1dc0d8f0c8e8f690d280e63be3703702718a0984720b4dc84935a4752c320560c71023a4e610d2ee26489895472a34cf8da2284784e09c0008781d05b8d40e8000094353200401d4323e8200b002c19e6b80c1451181d00c,
  0x6a28e50bcf101636a6f8fe9214f69f5400740026b80c03a02004a1a0751e51f4461393206407046410d0745428f23c3dce39ce3f86d0009973310f46a4588ac218c80000300481d43510110cc82820201d4cb8f21c0d323e,
  0x52c50404c7d1cc075edc7909023067cc68811605609a0eebac8d102516af40600001286a6400c1900e80b06701200004a1a990030641a603b101108701dc90c6e0364a009d3582652c7304cd3a6a00226b83a13911a3cd43,
  0x8833090a2381c40e8001410131f47343f010074381a60ce3b81b1e13bf3544ecd637c90d2808a0623703702704c9ad4b1cc018864202078770b03884898cb5d0e816000940130c548e90c6e20b04e9ac4097712a9f06b28d,
  0x4a009862a471dc90c6e20b04e9ac4097712a9f06b47d3be7847301d0110fc1d3db0c13091c4f281d1e53706e424a346fa963a83a6674cd21a2b0d6c410d09011cc2d1471607808e1144401c173770f2c9006800103903871,
  0x50404c7d1cd0fc0401d02d2e4249ad1dc0d8f09df4869406e06e04e3141320b4dc84935a4752c204749d42ee2553e28d1ac37c1d3db0c13091c4f20d00f830a1127e590782450f62e421a0c02c0000481697250424836,
  0x1cd0fc0e8491dc0d8f09df4869406e02718a09905a6b48e204bb8954f83581d0607b681c3883a000124772431b89b83721206c940130c548e82c13a6b1025dc4aa8d1bea58ea0e935a05804c7d98e224438f50c23c10883a,
  0xb53b95ea40472408064d36f81e4060000131f61f81699e0ea6a89d9ac0c430a0706b1923c8bd1128bd01a258861a26c151280938180a002c00115a0e0861a00003a13a05804c7d03b0ee1608944a80e2b06100050404c7d,
  0x2622ec103541700c00023e40f19c6ba780ca4601680002c0261fc7d40e2101f4be9ae5047301d81c1c0d30ee06c784efa434a03703702704c82d372124d6a58409cc2ee3c53e0d67b61204607f19e26441ceb880f640582d,
  0xe03b81b1e13be90d280dc0dc09c1320b4dc849358812ee0c078bdb4f83580600001205a5f00c87f1f503cd78f28fa5e82d17b1f8380ee4863701b25004e9ad05c083be285100ef0a62101f1411cc1203d08358626c4c074,
  0x81082d35a47158204bb8954f81997d03e29051a2303a0002f961a2007c0003840e8828944b83a000504218300f647c12a5012490c841190880c4004e39ce3f81800001205a5f4d72831f47343f40e0323ca3e97a0b45ec7e,
  0x180c41d43b859038381a61dc0d921a501b809c1326b52c730460cf1331590a24091731a2c0242f451d1ac6c01800004c7d0620300b4be9ae39a1f80803a2751f0531df2f5190940900e8770363be90d2807a1b809c62826,
  0x18f1b51b46c2022788601600003004c3f8fa0e81f01696a81e3cc0e0e086c3383517b1b47f08f9c6838a004400075d144b607c0023242c40e0e80000997c03251c3f9452d50dcc881d0ecb08160000263e80803a05a6bcbe,
  0x131f61f80802d2fa6783511a084714c79ac80e772160b053e3c8e09428f00b0000740ed0e47906a00004c3f8fa0e80600803a0fa514b502c1122743b0290383821b0ce3b81b08a96c90d2803b1b81b8628354dc849238bd,
  0x3687e5146c46606c000359040263ecc7406074714c3481160a381613b2f8248364a02685e80c04288e37c6a3be6b47343f97a38519a0e8d84b01981b03600004ccf02c0323e8890148bc7c84b40618e774ef1ba0d40000c,
  0x9dc7cd018fe9eb38d071408d49382103300081d0a44103a00004c7d06a07663cc30368580d80006a0584e80c0132f810c7d0c68e03c0858828e40e80006b2080b09d0180265f02199f1f40e8e298f30d01a234811aa2c147,
  0x1218c46a3e9452f51021f9473343381d00006c0b09d0180263ec3f0103880e83347335d2ecbc94212433a231dc0da6747e4869410f8bd1b809c134b58e69ad4b1a33903a4ea1450100000400987f1f47101d02c27406441,
  0x1b809c628268673b905a6b48ea584d203102730bb8954f92f03228d36a1f4e504e35c5b49f3ce0c40240047d1c533c44a2f1f212d018dd9dc024000090180584e81b03a022070679af28d1f4a297a880040000360584e80c,
  0xb68ad0643c0360029234ea6b495a4d286973ce95016001491a7535a4ad269434b95f0cc6604a4534aa95ce2a5880da6498a5c51e4d00c0000229234ea6a4ca57c7d81c398710090e06990d8ee06d2ca59a434a08a111a1c,
  0x102720bb89551a37c1aa1e86210a6bcd54ba7511ec030360011e46642e81a32076084000044af0c63481a8009652b90f033000022578ca44404e788a14788f66b81d00010c0b132a4880c278039308785ec319348663246a,
  0xa48d3a9a81b1fc332718e58668a421ce90550f62a21d8631a90380391c8640d800011491a75350368b114ce60360000452495e06e71033346078652220260752324e9e30cc770364869406e06e04e3141326e4249ad23a96,
  0x701e45737c5d84cc622fd03a000040168fa80e1f80995e06d114c24e486e20c8240e06c004678da8e07f12c4e537220a0e0360000401695e06e3ec0e01280c44a1b0172ca598859e2871144bc479358508678ce02400008,
  0x47c17e6b8491720cc00008a490cc0b47d4070fc04cd697a2840dcc79e407659c678da88c248fe25910671a0741c5000d80001005a3ea0395e4c80a52469d4d40f21b48c93a668ac1dc0d921a501b81b8138c54dc8492390d,
  0x200b47d4072bc0da2896604e63a204373380d8000130fe3e83313a0200b2030360751f0f59ae06c0047987681c1980001005a3ea0395f31c19a1b03b3380e80001005a3ea039e406e1f80914d2cd4522388281e3c89d,
  0x69d4d46604a4520750184314251e362359af3547a8350012605e9479340740000901005a924af87f1f50183313a06e5943103c81d2746a1dc0d90700e486940218fe1b809c1323f46538935a969c335d2e8133a88f48481b,
  0x44b0c5018030b089c6621103a8a6524e741c159069068a6471191438c8ad0200420012ca59a280700000d80901005a9234ea6b2be198cc0948a40ea0306b1b5114f14e51066021b9051f10323d8cc0d40000802d4921981b,
  0xa6a06c0485244a9185490a0842f64d09f4324047d842000022920162640d65783802613da7535036079270090a489618a0300689c211f58872090fa1440b108210000114900b13206b2bc1c01309ed3a9a81b03c93804852,
  0xa48d3a9a93295e0d41c1a303c04d2705240613c7703644a00d21a50862370138264d6a58e40e90850c90893f07a8163209d04135d2e9d428a0800000895e0d41c01e49c3b9218dc4dc31c3721202c04d0180326413e9234e,
  0x860c1148420000263c89d07a8f810008a490c81aa328d410a20cc34229e01a8008c08e4210000112bc0f24e1dc90c6e0364a009d3582652c3a4e41a39ae974ea14507a0000d808a48d3a9a84394a8a41a80003602404016,
  0x2d491a75351980767120309c0001001b01005a9234ea6b0cc6604a4520767120306a000210200360240447913a0d4224d707b2c81c00c0cf30d11c600180011f0531de8c856c6a088000044b306a0d40001b011491a7535,
  0x65c2d0090000840229234ea6a06c152299c63fa731060aa8fc060404323e89a83d0000302103d0068664d48e92e2f4154980540002700806a0e021020012059018e29c43fa7482a9ad1513c03d06730d1c83d0000800d808,
  0x98681903a0c44114c648090000301e803082080710e60840229234ea6a06c152299c63fa731060aa8fe57835070079270ee4863713706e4240d92802618a91d230274d6204bb89551a37d3e0165b44d4a706a286b3409136,
  0x6602400008a48d3a9a81b040108152299c63fa7323f0aa4181e8031c40252014f0ae470040000240200b03d00680e9234ea6a06c152299c63fa730350712bc0f24e06c9401382652c3b9218dc4d6720d180c08408004c41,
  0x436030000083f439a1ea7885d14117cc743a32e6604c0745282a2fe024000040e688b1706723c1fd0f53c42e1ca8bd0eccc90729ca50bd03ce95273a13ca77e280cb3e0f740600001310661a074f11711e0090009011cc5c,
  0x18a099372124d691d4b0813903a4bb8d112a37d4681200002020809018900a7a398b87e90381289c8d670a309c63fa7305520c470048000100242080c3f481c0923e4788d61644e8873850ea3086738c970fe96a33a074c7,
  0x9a1350249ad1dc0d921a501b809c1326b52c7507487b96a68ce414505400271ce61fc0800000888330d03a4188b171134388664b90d0ed0360010e22f1f212d15c431bb37d130fe94e68c0f24649c3b81b2434a037037027,
  0x2ee255468df0246e8880a4024000772431b89b83721206c940130c548e82c13a6b1025dc4aa8d1bea58748d12cc689e311a130048000080131963d01203690221c5c45a87cfd0339c30cd1a020054024000080548c015000,
  0x8f2d81e8000111963d22b0670ee2e20c44d13e1c12e06a000042309a03b514c4598e7e903c5089c8fa32c7a9a8124d68671143b81b40e99d30921a5088287c6e06e04e314132404169b90926b48ea5a2c0ac21a204ea0e9,
  0x1cc8d61ec2e45a8ba63ccc906868a50bd96ce95132287431722803a1961511cafe9861301e800010024094e30403f91a23f0aa41a36cdb17ae95d083507a8f21745044c4ba5b03500002020c5c23881c1d1432971396f12e,
  0x4360d40020342d3b8148000120a69243307002400008012104730359c43fa7483d8cb1e916c3d8868d9202269193505e8cb25ce9634c3874205103c4888212d0e49f0a8bf95d94a30638e63c0e5f61c0149f07b20a400008,
  0x9e002208350853407684e1fc3307f92c9c711663c0e3f486c3806789d2a43dc8c4640fa5384f00002220ce29be3391a44589c7e82700001040c974e29be3391a44598f0381d21b07d2d4210000112bc991038da33a63c0e,
  0x9c711663cc63f48822702a47214c000084811b633c741fc40c962239c734076a2985812622cc798c8e4770363f419e3d44f486942070dc0dc82d37212158434518520000222084f8db19c7f10325938e680ed45331e07067,
  0x1ae1943080047e1548311c0be00004219052024a3a0609e900a78520a640e712300408fc2a90623816c000081da14e7102a2468a61d82045814c0000826490222cc798c7e91044e4728d015020054000769324803f8960cc,
  0x324b0a003500002030cee0cb1b6714df4691e41a8ce085114271f306a000040fe2064b2718ed453116639fa0c65011a20e89c1940024e1261c039c0e0b310431800010900a785f0412508192c9a03b4a022909331e63467,
  0x9c28ba4147c43a8da170610000201014046093849cd09a80d03a000011250104439165ea172369c2501180499a01840000888680d1da258b05e8fd4380840002d94706a0d40000806a80e7723b48053e3205f44689410494,
  0xec8da1e87a0003fa3507842e06a7487687a8f11b48c034000040202808c03a24e127340220340351f00d000010082354438b87e83b4e14601d22823e0f0001174828f88751b42e0ec0012014f88617e354940841851c874,
  0x6a16c30cee4060691f87d9c53a47f07f000020732348f28b222cc781c7e90707089c3b81b1df3e032d21a507be370138c504c35905a6b48e9f0408952ee1f4000089dc80e350209be3f80d48b0f53a4a02300933400d000,
  0x4a0370370c54169b9092471584348089e5ce16c004d09bf2505ec810cf35269a3906a0000405b06a1fc5eba574220d018840412407f4e29be5003a23049c24d1ccd09a60d01a00047e1f6714e91fc210004ee8b090041800,
  0x9c53847f12c92710c5e8760fe0000402000685d0ca309a03b514cc798c0d47f22e9202f42dcd49a719c6ba3995218c0f21b1dc0d92340e99a90d280ac1b81b862a6e42491c6390d2022788887f00000c248671dc0da66a43,
  0x9dc8b115c0e46f33e684d30ce21c0000806800d0ba190fe8fc2a85f9c253d1a4794588ae070649dc190004c70e00d92802704ca58772431b882c374459c24a89d0c40c90f1043805c4204820e97961900000342e8663507f,
  0x81d33a3ca2e4773b83194c1dc0d8fa1f7486941f406e18a0986b3e948e9f04a83500002001a1990d33dd894792110c7f22f9bf1e51d88c0004ca680350ce3fa6a4d39208e4220bd9dd19d10a1b968224000080be8d0a7c79,
  0x6a8fc2a90624a190000364a009862a471dc90c6e20b04e9ac4097712a9f06b02023e7d1f40350000201a0034321901ac6e10f3b91da258c80d00000846e884990870000203203400685d0c8870408c08f8ed4522301a889,
  0xff37d180fe2643b66e22905e04622cc73f418c1b14006a9410ca070d60489789a0d6000040340af3b90194c46e21c018ed8dc8650b86446848c460633ee0d43200001080c43c6e46f340a60578c934c248213ee119140c2,
  0x8820cd0345c8708984a00043200e32c7a45710419a068b90e11308f0000211a4648f28b26383e81d2d492a1b1852d8470000c80d02b84696d2d022cf142e00e3288401851d0304f11a0001f8031081044480001015e77020,
  0x20a23c000080063982bc650a2032599415f8bec8288e0008640186406815ca3a0609e13c0000806819035a3420c1551f85711a2390c80311e25e5b00c28e8182788d0000210c803468251164450743091412512e0010c803,
  0x4644c118000102341a0640d68d02ba1900613c2884808c0ea32c450192cc9721a1da13c000080062251a05547e15c470518f48ae20833419170f1a264604ba5305100000c730570a203047941a480e2198510000217e2fb,
  0x43c0325904f0000205eba57430f6218c646d1966a22625d0cc278000c808e710fe01c1fc960340af2400d0bd034000040640681ad1a08d09e212324790068790bcc781d3c4381a60223b81b2434a0370138264d6a58e60e9,
  0x8cb1ea4405045b0f621c4846c89a6a43886632d03afb88260c25afe08a000044c798613117c3d8908d8a54d45fc32c358000820311a83d1420e028800034864320239c43f80707f9d24b01a05709e8b916cc799930e3d21a,
  0x7a0002d86799c0d00023646b3501180006815c320239c43f89600e9d21fc0d2190821142780c46a0f6170380340023d48c45a8da1e84f000020320239c43f80707f0341050c8e69bd3a4960340ae2f5d2c6974211427851,
  0x7a0000401a1c53ca778032988dc43a191db1b822a3447648c278fe920ec4319f706a0680046e1da00d0cc7908a8b11482008a0000423447737c278009a000d0cc799a71901a02143933c228009a11de4327806935269a3e
]
private def chunks0LR_8 : List Nat := [
  0x172a6672200b600001a199a00682283d9e08e26a04496d2d11104f0000223704546800d0ccd04760f64a0bd28e861d2ba18b1140a623e9a8124fb83507a000040034331b822a348d43fa484dc17b1de4303d4440f87fca9,
  0x21446c5912d11a0005e94774b141d08640000207693209e86a3704524613c004d003413c44a380c934c278009d73c0438890013400d2389a88f91905b8ce2f4a3ba58a0e8432000006865114b050ce86281479292187f0ff,
  0x51a23c4bcb59528687f40e99d3364a0ac21a105030a709e0000424144089e671231993864a07140c25c000ed26483e2122d99c86a5acb411a23c0024e1262803991611c001140ee06c90d280dc0dc31505a6e42491c548c7,
  0x2653411c2229a934e5aca94728f90d0fe0c90ba4a47c40c02e20c0e11e000040ed2653400d04f1cc2151c4d49a68f877a320a81923e4670169e120a2211c3b81b2434a01f86e06e04e3141320b4dc84935a4718e204bb895,
  0x92886843a069851043380a99e260000080a80d92802618a91c772431b882c13a6b1025dc4aa8d4dc31c372128113426a23947c3be6e06485c3fa3e09b9289050ca060061c420cf15602d48e8ba25e3cd361ae0580b0000ed,
  0x8dc0d41600085c2644c8001dc90c6e20b1360d9280274d7340132963a86b5370c70dc84a758f621313e5aa111f821e78a7216a474798990003b9218dc06c94013a6b9a00994b1d435b3ac769324728fa6e06485c4247f4b5,
  0x9d73c50188708b1b81e923130000769329a023c1624e09207a6a4d396a8e51f21a0c818e3e08f0013ae6802c9a611678a721ea8605bcdc1ec3fa2749440c0b00020310e114228000113ae6802c1302647aa0310e8ecfb94c,
  0x9a72d51f21a0c91f005cce99a8b44780003413c478ed26534113898470239114d49a62351f4b40c886a3e0d799c02c4b8000103b66808f44e2611c2229a934e5823e50c191d0c7c1af14005cce12e48c6649811e000040ed,
  0x9a934d190990013ad01cc288b34024a3d0ce26667a324560cc4b8000103b4994d04352b51a14d45934c4a021128000278ed2653400d09711e0b04c24e0929010c01e8f92d431a1a11e0004b81a09e23c769329a08e1114d4,
  0x4713ac4c24043085d1e8948da00e170fe25833101cdc469114fd20e89c13c004d49a719d1f06412e0010c21744d1d04a0009a0068478994702604a22711e0000d4d011e2651c4eb09e2610b8034068612023f12e2504a000,
  0x1b89b83721206c940130c548e82c13a6b1025dc4aa8d1bea58749d836213e33c6d1fc40e719104608f67480e87a8b5174834331a83b0940000202781a9d68de784f143025233c6d47a40e1708f0000200d4d01da13c47897,
  0x11c3b81b2434a03703702718a09905a6e4249ad23a96102760749772202546fa8d1280000d08f362238770364869406e06e04e3141320b4dc84935a4752c204ec0e92ee255468df12851d0c11011e0000401a11e23877243,
  0x22579f0196398ef92e96a35e6314a3caf745080011c3b9218dc06c94013a6b138a5cec0e922027c000089d73c51b89d0003b81b2432ee9406e06e04c9b9090f11bea344e00001013c0d0bd28e861d2ba18b08de789b1,
  0x1420000408e06c940130ee486371058274d6204bb8c548e2553e0d69288fe70a344891e515a2c90d334058a30000202781a13a238772431b882c1b25004e9ac409b113e40c47a221291f005cc814200e4c21992922d1a0a1,
  0x8ac8ad0fa5c0b802c5180040c1c45180001013c0d09d11c3b9218dc4160d9280274d6204d889f206098bb8c548e2554688f4452c1433a11352bcf80941962851c0a3432818018e625c1065acb41528a07a49c00c5982a2fb,
  0x20227a4a23f9b48c00e92e96b2d05490a4503ec0e80001013c50a37034274470364a0098772431b882c13a6b1025dc62a4712a9f06b1b113e40c47a22960a19d0caf3e0250658031cc77c974b59688a051c944888c91dc7a,
  0xdc31401a6e42491d0c90113c2850d4c819002c4f00011c3b92186e4243713720b90c02e66cce158435738a10000204a08f09e0684e88e4443b81b4af4869406e06e04e31505a6e4249ad238c71026c44f9031428dc51a19,
  0x1cc079271f03be2841b25004c3b9218dc4dc1b90924604e9ac409771e29f00a23743720c51862248bb17e83728655887862000f75b4037146000f294a7ba2840000803423c0ea2712813c472221dc0da57cb5486940970dc,
  0x205b2449288d0310000100744f04f9d68de782170063993901a11e89c4a0cb95f491a701e8674d52324e20626c5a8ee3e077c252434603703726e42431c8e8a188b3090d8629063dc79a062a21a24104a00002065803,
  0x3a0000401a09e32c4789403a89c4f4eb46e9ca782170063982512e96a68c0f01448c9385a8ee06c7c121a501b81b8138264dc84935a9618e474408e9390270bb8d11e240c4da7c1ac189030411e60c87babb01a1504581a,
  0x3410c182301da8a66801d12e8e27589810a80d204459b87e90723489c074000080351ac018430608c26801d44e8a04c22247129e69a3403a0000401a0860c1181320623b514cb544407a7588549c80c164454687e90744e,
  0x200d0430608c076a2903a0b04c21710b3c04483d03a0000401d4320b00d0430608c076a299a02391c4d49a719d1a23e28016c160000580680ec951fc0740000803410c182309a08603209847135269a3e05800004003,
  0x1da8a6680031c49027720398e18c770364869406e06e18a9b90924718e4745a02c0cf03a66cce21a2ac8f02c0000200d0430608c076a29006074712409dc80e22cc72640c635a2696b3526989747886c3240e99c0b62082c,
  0x4721fe770632987dc1a8340000201601d03410c182301da8a4714f29de53022a3b468230319f706a0b40000803a068218304603b51482c43285c714f29df380a60454763f91a49076218cfb8350580000401d03410c18230,
  0x4288c228000100d01682c03a068218304603b514cc799e0a501cee0b053d1d8e08f20f40000805a0b00e81a0860c1180ed4520d263bb1119219d2a3428ee84228830680000402d03a068218304603b514cd006935269a34,
  0x8b3181e9320680c41681d9a08d0250632808640920628f1060706712e35d0dcb503a0000401a0868d02283405a074182302648e43a219024818a38520a61280000803410c182302640d01882d03b34014a039dc8ee69c64,
  0x3f43322282d000196714df0fa0b00001a0101ba772031cc10503c4519938a6fc9547e154832da5684145d130332d682d01d0000200d0430608c2680ed4520d01e84588a076698330cf0380d000010068218304603b51482c,
  0xf604a22821076048000ed265342772039c537e3684e41d1150d0ce04206c0d8009a7340248364a009c132961dc90c6e26b3a9020ef8ed9dc80c1604105a075038fa88a332714df45215a73ab420c074000ed9dc80e2704e,
  0x3a002684d30923b9218dc4160d9280274d62044e02652c3a4ea1ad9dc80c0e8f00242e40d8120001f442043036002684d335a124772431b80d9280274d60994b0e94162044e1d403a3c0769329dc80c0d8fe46d38e74a29,
  0x4dc84935a4752c204ea0e91380485eba57431380ea0788a8681082c05a26d08a0d3c71b11410a1500d171801064048000c716245c600340011721c22605a000768209be8a47f0cc0873a47802305800024cee40606c120b9,
  0x220b00001a0111b2332369c537d1823f9ce074000080353b84ec5c20738a6f85646083671ce720c4d4a18d90be0bc089390e61c849bb706d0205e01100006a772039a04c876cd30926b4770364869406e06e04e3141320b,
  0x8588741e8000100691e4651f40b41a0fe9c4159184e747e4189a83b0000227180e4600d00000804137d180fe46d3a4168000113b9018118830b10ec431bc40e6f8110001067720340e0440880008204a772034508981d42c,
  0x49d202241f03be86c50cc70760027720391606c5ecdf9203f80d80003404a7720303a030bd01b8f60b406000034022772030240742082c0220ee3d83d40e11508a058cb1ac064b60704b8060000110dc9752486411400441,
  0x88212a579fb25c0ec000081963990d81e81c938f294a3e077dee84a0000200d4df1fc048102309d210c8180c036044164ee4062f63483b4781463d83d40e8142283b000068043a574206c65cee40639a16c659408140f03d,
  0x380011722d9760ec000089c537d1823f9ce0b0000080340300d8410253b90182c0220ec1a0fe9c4159184e747e4189a8fa8ca8f23d83d40e830228110000200900c036044164df2060ee3e4671ae9053c4484790b646205,
  0x66114000080340300d8118d93b90181205840c7f0349b938d180438cc8d40e03b08232c734659180245e8468e3202440144361424fabb1842e87903d0000ec20cee40639a63cc38f92ec260bd1f2e940e3a101322035850,
  0x4291903084217b38a480fe0220000423f0408c00610341f38a168294471900880001006a772030240300d8410231b23302c1fc40e7183446137021a350760701e8fa08b2824f8471843c80600001090619c4825d2d61c04a,
  0x1960482f8110408c004c648f25e9118e088640e7123744b2fe5b4b4032128f81df99e2840880001053d2005702417c1023005285271009206024000080860c118012000068044668d80302ba4047e8d41023002310d16c7a,
  0x9a6124d68ee06c90d280dc04e09905a6b52c204ea0e913806c1605f0520811487b88a0841d223018000218300628a410c454460e8160009c5384960231e00a4000119a7340060298c888d128210360000400c0ae53d200e6,
  0xc67e87703628090d2804140e37037441417038339a69a88fa3dad98a02b03b89a0220000401a0188d0102301da48e682404768e663c4598d3503a06740e8526682a8ca88d0fcaa8d88b808800018900a7857023340990ed,
  0x1006865cee4063980e82d8f68b916cc39988742614a8d4bf82081d00006808ce21fd3a4960439a04c8768238cd1ee2822e7427ea63ba58b88685ea268f80840d800010068060541cc8d0102309a03b4918119dc80e63c45,
  0x522f633a418900a92701e95e7ec9701c000020658e63e077c5082a000068040cb1cce96403a10e1120f81df1420a4000080353b90181b196046710fe01d37a7492c0860302a0e68f82f6484690820700a0a25762e80e000,
  0xae8ee7085f9c406c7f8fe0121e2480bd012000088439dc80e710fe2593a40701c98e8ba21cce0e03b81b2434a0370370c54169b90924716631c8d91d16849c0e0000113b90181b0233887f00e9d24b02180c0a80740e22e,
  0x8a006c004f13622384f8ee06c90d280dc04e82d3588102200004a40023170061fa025142680f59a934d1f00c000858088110000202123b8c80440044345c8b6664cf4e5170471fa0551401180c000020060110860712014f,
  0xa3e8f22825a68a0300000c1fc0240881b47f370470ee4863703720b4dc8485a8b323a0700d80001138c0484302406e680ed9b88a51a4459a67e87ac5003600063a3f23649c0e000012044218129a03b51c2299a91151e1fa,
  0x34020048fe9c6032364929d22f5184d026406d1c0499ba1ed130210180000d4d49a635d1f47b0360007f4e30120300da039d605a909b111c3b81b2434a0370370274169b90926b1662044f8b523a070094d01da8e2904d4,
  0x220763646647a8f26a01247e081180218103a9283a106d0cc4992e0e60649580c0008fd2324e16a3b81b2434a0370370c54dc849238c723a46c591270420000400c01289d134b38db2d85e92e74ae862823d4793500e800,
  0x183fd1c0499d60d901a504e53c60422744c0865581d00134008a381eb3ad0181900135269a3e0220000d0090186c4470ee06c90d280dc04f02105a6b10227d2001d8d919810a3d47804a6a00c0000680400c0133ad01a72,
  0x4c315238ee486371058274d6204bb8954f835946ba5742268371df0a839a7a456004004a91403bc10df0171322cf16c80405a00275cf14060b0000ed26489d134b695686810a2d81133d2806306c0a40001a012066334d0,
  0x2ee2553e28d1ac0b4228180647780292f004549f002023e1a421842236014000a515eabd4f0d418201c02806968014000012244bc48845000069284081cc0f4b880f388104512bc1741080033f0da2441e8000100681b250,
  0x1faaf00300006c94062a471643b92186e424371370ec12207003000034020060ff01239a6813203319a3d81d1af352698bd0a88e5d2ba10520b0d888e1dc0d8efa434a03703702718a0984d20b4dc84935a4752c204749d8,
  0x4ca03c00008200454658e63966ddad007000021018050248fc10230018024730ee06c90d2807e1b81b8138c504d02105a6e4249ad23a9604246c408b21d2274bb9b13b02553e28d1ac018891de07a5c407be80d871176841,
  0x9660f1cf80f0000200d020460d81ad92a0eabfc931532846a00bc8902e0000d20f2f8f611e47b45a63cf7bd603a00012a5002a249248d512a84837a7c1009a04987349c2801006d2724e86212a2246ce140eb6fcd8063970,
  0x1aa259058050248fc102304069245908e9bd3c45a20204a9404924300e03c6d81512a84837a7c1009a0801150e6938500cb0183fc731e91d60b893aa418e0755e0410080fe354946d68f23302402e2f513a261b07ac779c7,
  0x48601d270154923544aa120de9f0402682784008a89301280c474f14042d00923f0408c26f073164031078cb1cc03e141c72706cc1135a5fe4c03a92a556eec209498d49fcbfc4126e8f23347b43a01c0000803402403093,
  0xa000040074060491f82046003c974af07004c0780011c8fe5722211b2d0078000100491f8204613ac0b08e25d2b9114b496a23403800010014658e600c095280924864548000736a729ad0060000200d00500c09528092,
  0x2882a977815000020090cb00a0252014f0ae2742f88e0403b81b1f046090d284e11b809c6282647685905a6b48e910408d62ee9f04a8060000680400c0123fc0281247e83c03a0300c9c807c6646b0b511caa4452be5a92e,
  0x42205d2246f0882f4ee25c99c02c0a80003490c370e608281d6d2e30d23e1750170000680401625c238772431b882c4d86e4249b881c6c0408c274cae4442a6584b450c429143a18d51022b02a42281e25ae31703e1772ea,
  0x34020030058d80300481625c055184da44e89a5b0060000680401202a1541a01625c2381b25004c315238ee486371058274d6204bb8954f83584d86e4249b8f81031971b25722215289e584b49b4a18852287431022b02a,
  0x1840c02c6c012019018179c289d134b395c4b8030000100680300911c0d92802618a91c772431b882c13a6b1025dc4aa7c1aca344e06e3e077cd881219601473230040154832347be1056d1350d45c4a1b2e26c2d00b800,
  0x8d889c0cc7b1cd3a4964aa43b104008730e424c770363be78521a507b4372041280d282dd90b5296bfc0e8009d680e614459a026433ccf45710419a112310b40b80003402002c6c0120181622744d2ce5b12e00c0000d008,
  0x4e314133a59241ed05a6e4249ad23ba103a26c5a91d103158bb80112a060390324f8a354fbda2e20bd9f817000068990ed8d889e5b21a0620663dceb02e0800ecdc0f63f9270939541cd0e85988205c0001a04080c99141,
  0x74ae86494080dd34c2a4d43be4c8731410627844c8200f738501c56002008391c42e26459fbd93f20040001a0120180cc7b26534002c6c0183992022744d2d8a083102e6c4472381dc0d8ef9e11ae26521a5017a0806e06e,
  0x4e9ac4097712aa353e09b8f71b06b8bd9243f9d2ba10dc15073099030104012d90e24ec979949c22441a801000238a004495d2d111018000068040364a009862a471dc90c6e20b04e9ac4097712aa353e09b8f71b06b8bd,
  0x4e9ac4097712a9f06b29600a0180cc7b8d93411c0d717b248374d39a877c7300108647cfa2347c0104512da2603e8114220020000401a0180140300903205c161b111d3411c4d49a68e4008364a009862a471dc90c6e20b,
  0x408fc2a90600a1007d13500a0000401a0412685ece31fd2611a03047f1b0bd47990a8b00280003402402c6c00d3400cc7b02e0b11c0d717b2487f0019ce0804c8010000200d00902e0b0470364a009862a471dc90c6e20b,
  0x180000401a00b2685e9062504e02181246934076cd345254024c8590c3b8fa2431b882c562f30ba1d4433bf0120000401a0063e8200059342f49aa3f0860491a4d01db34d1484990b2181b22e4a0ad20400600006801830,
  0x8cc05c0001a06c940130c548e3b9218dc41609d358812ee25546a7c1392164d0bd90c2b0372124dc00c33c0e99b30086a389be8ba36134440334b1c775ce504f08867b4030000031f402403006000018060060001582a843,
  0x46e0e00981e9869390e88d8630c90281300006a4bc9a17b26242c8645c040000080340164d0bd46047c084d02643b514c8590c18cfa00c1ae0463300c00006802c9a17a10c0911f021340990ed453216430633e80306b811,
  0xa4a0590db49a5d4a1a634ba594ac06000034018018fa00b2685e8170192624bc6e25804009c7b46d1f233a4189086a57d2502c86da4d2ea50d31a5d2ca560180001a01001a4d0bd0068b916ccc8f88691b4afa484c80b466,
  0x9342f5180ed45254242c860c63b8fa2431b882c562f30ba1d4433bf0260000401a0063e8200059342f4031350188c076a2990b21831a2e06cad12840800c0000d0059342f421c988dc040960138f68da3e4674831210d4af,
  0x8105dd05a9312c0a1d4809000068040060020263549a17b2500284392f1b80812c0ec8783d47b9051e6338230a8904a9c482a086a5781e49cac0f81e5050ea80600003400401a141f401809c97018018000080340149c128,
  0x46046476a4345242c6e48590cb9d058ac018000008052504e0618091744849835b0120000401a0020149c12800d2685e8099291a8062309a04c876a2990b2191746c0368801f049090504770363e8785e0a434a04c4e48dc,
  0x216701ac94a020464e6b78026000041302422e86590e38ed680980003402098121174018008059342f5ad8eb77e2180604393125e370102588fe3521e0f41da414678f690411c48196438a510b6d0030000080340164d0bd,
  0x6b4454742e8332218060002643b40bc6e0208680b800034014769c0265340099211752685e9cd45321643017204d98a0c768ee8800b800035214981211752685eb596f060c773660924206bc7602e00098121174014098ed,
  0x89086a57a1b03c17127013000068040060020164d0bd1744840611f0872624bc6e0204b11fc6a43c1e83b4828f319e3d85448208e240cb4352bc0a21b03caed270280b8030000082604845d00100a0303e01302e32d181c7,
  0x300000d0060020164d0bd0872624bc6e0204b11fc6a43c1e83b4828ce9062421a95f4940b21b6934ba9434c6974b2958170000680600900c00402c9a17a47c3484393125e37010258bdd1f85d10d1a90f07a0ed20a33a41,
  0x6904d0d280100006804017002015180ed4533424d0bd90c0623386799b214248ee4861b9090dc4dc43463a0b159038030e310c4440e80003402000c9a17a05c02a301da8a6434859a00191013d8d8045170679290391a479,
  0x8f61e811c674831210d4af02c3291b8060000200d0010072685e80500c0240601302e8c2680ed453216430188db19d170670931b2070ee06c7d0bd2434a08d06e02718a09905a6b48e2044e17712a9f1468d603af802e963,
  0x7b24882f3a75f254c098001c82217500c00002118234040024000080351e64d00517b20803230469340990ed9291a914c8545d1b00d83e012018000010c0226792380120000d0010112685e84393125e370102588fd1746a
]
private def chunks0LR_9 : List Nat := [
  0x4a009d358811380994b1d81d26c63c81225c0240980e47e3fa364ae44f3848820347605407000010004428e211c7c0970cb06c940130c548e3b9218dc41609d358812ee2553e0d64dc31e041df1cc080e20eb120db05d00c,
  0x13210c0b800034004030e210b3411c0198cc06c5ec7e0171e66a0ef1da2381b25004c315238ee486371058274d6204bb8954f83584b4083be398101c492034cf13de7664900b8000020680400610a388470ee48637105836,
  0x34018428e211c0d92802618a91c772431b882c13a6b1025dc4aa7c1ac9b86386e42439a3c81702403a57d2469c059115354060e0154c58d91988d8b247e8b5b64c61fa8e85a81c01c0000080800c214714799a08e00ba34,
  0x1605c001220bcbe40c0000100040d00610a388471f002432c070364a009862a471dc90c6e20b04e9ac4097712a9f0ef8e68f215257d2469c0580a222a6a80c1c02a98b1b23318e45af742e4c606e0ac05a3d4e005c00001,
  0xdc77c734790a85c44c991040b64c50047bccf0f10040013226580b0380000400100c398428e211c77cf80cb8f2024070364a009862a471dc90c6e20b04e9ac4097712a9f0091290d405c970187b2358151e07bc63a67ccd,
  0x1d1b80821a02e0000081a9a0010710850328e23347b1328763500e00010c1811f00c000070040860c08f8040000200081a00c3884281c02f3411c4d4032038470364a009862a471dc90c6e20b04e9ac4097712a9f06b28d,
  0x140000400100c47c0e8851c42381b25004c315238ee486371058274d6204bb8954f805cf81df1cc32c349280080aa64346a6602e928c89980611598e7b31a9eea1c1052d00c0000340124bc6e0208fd0f46a03a000990ed,
  0x1c2380b82a9913300580600103a6780b02e000008080340180211f02e32c0e8e61c4214470ee06c7c121a501b81b8138c504c82d35a471025dc4aa7c1ac9102a01881c02e67a2b45e028c704b8d44dd6c21c2f71957a839,
  0x12a9f06b244012028150174571a809a1c95f2cd110060000040400e1962147108e3e00d92802618a91c772431b882c13a6b1025dc4aa7c1ac91004806009321a353301749666013456028000010080180502000a8ac71085,
  0x80000d00400c10c180121da8a6074d09342f64306702206e3300a0000200d00400d2680281d17a8c2680ed45303a4306702206e33006000004040060083884280e11c32c770363e090d280dc04e3141320b4d691c40977,
  0x18a91c772431b882c13a6b1025dc4aa8d4f89b86386e424104734d00328e23347b9a73500d8541de2f56cba51a0199d0c501369b4010b80e33151790d15639c01000002068020060860c0090ed4520287108503205e3da2f,
  0x9384b9144b401400000804010068208e61962147108e1dc90c372d901b198f801206c940130c548e371058274d6204bb8954f82714b0e93bf2240f9991e040c07c9209a4d56d12900c0000401a008004428e211c0d928026,
  0x1dc90c6e20b06c94013a6b102270132961d29b8638c548e1b9090411cd1996c80d0a8018050144454081c10325c3c25b0792142a1140c000c0000201a002020710858cd1ec030bd1ae8e0208e6196238772430dcb642a4af,
  0x100100100610a388470ee486371058364a009d358811380994b1d81d26c45e80a22040c07d0295e4ba5a22801a8e24e0099c280d0b015014000008851c435e3e4ce0160340023d44f19c050000080040d0081962147108e,
  0x1b89b86386e4240511103825d2da5710a450025c100e0000040400610a388470ee486371058364a009d358811380994b1d81d29b8638c548e1b9091b14702291ec63220051111030704ba5b4ae2142a11400918003400001,
  0x2142a1140131fd2481a0b32364b4048000020200100a01a2147110301e03a5792e9688a00980944e02400008004051180099b40e901c450120000080410a38a70a0342c0540a00095d27c04813000004040851c423877243,
  0x408c13706e42446c62a471647c0659df1cd33a2600b3f481e3e4330e22f4972ed8e203083bd95d4178050000020200d0020242147108e1dc90c6e20b06c94013a6b1029b8638c548e1b9091b10140340489f44e0e0974b6,
  0x25e8ea160334380080001a002008030120131b11a8851c4238772431b882c1b25004e9ac409b113e8f40503b45a01e62a0301400000804010068428e211c3b9218dc4160d9280274d6204d889f16a0080323d0240263623f,
  0x2ee2553e06e4249b8ef8411cc32c091f00553200e00b0993305822b45e2e898199040b60e398e79ed6c8d806000068040010082147108e1dc90c6e20b362008090060131b11a80a13640d078078850b501a2d88b319038b5,
  0x4869406e06e04e3141320b4d691c4097712a9f0010069a04c876819470794a54d39a8150918ef144b64219301a0198c889977a2fc101c0372f30010000080040401a0042147108e06c940130c548e3b9218dc41609d35881,
  0x1a000042370180000d00292e02c000020352140500003400a3b009000012338060000185e80400000c020fa0060000180408001c0000200a014000020352680300000400c018000020100d0081cc3884284111c3b81b1df,
  0x2601400002020008000011120040001a00e00c58003000004650170000680113d02a00000cef0280000146e0260000200290c010000040052600900000800a3b80f000015148050000067900e00002002a3001000004103,
  0x14008010000100280901e88002800005340038000040200100000601002000006028028000060080100000e0200581201a03002d33007121170030000200900d95f4900b4330180e00b80c0004c87680500e0010d005,
  0x40100510e004000010280040000101c0080000200e0051c0010000080180400c0440a802
]
private def tree0LR : CTree := CTree.leaf 11 11 2047 63 2508 79 (tags0LR_0 ++ tags0LR_1 ++ tags0LR_2 ++ tags0LR_3 ++ tags0LR_4) (chunks0LR_0 ++ chunks0LR_1 ++ chunks0LR_2 ++ chunks0LR_3 ++ chunks0LR_4 ++ chunks0LR_5 ++ chunks0LR_6 ++ chunks0LR_7 ++ chunks0LR_8 ++ chunks0LR_9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0LR : checkSymTree 746529 183072 autsM0LR autsA0LR autsB0LR specs0LR (cubeToCls [(141, true), (99, false)]) tree0LR = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0LR : Refutes (746529, 183072, [(141, true), (99, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(141, true), (99, false)] hc specs0LR tree0LR autsMOK0LR autsAOK0LR autsBOK0LR check0LR

private theorem close0L : Refutes (746529, 183072, [(99, false)]) :=
  splitEdge (i := 141) (by decide) close0LL close0LR

private def autsM0RL : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0RL : autsM0RL.all (isAutWord 8 m8Word) = true := by decide
private def autsA0RL : List (List Nat) := [[1, 0, 3, 2, 4, 6, 5], [2, 3, 0, 1, 4, 6, 5], [3, 2, 1, 0, 4, 5, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0RL : autsA0RL.all (isAutWord 7 746529) = true := by decide
private def autsB0RL : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0RL : autsB0RL.all (isAutWord 7 183072) = true := by decide
private def specs0RL : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (2, 0)]
private def tags0RL_0 : List Nat := [
  0x49a71000498710005d471000494710,
  0x5e2710004a07100055c7100049c710,
  0x5e67100056671000526710005a4710,
  0x5d481000494810005aa71000568710,
  0x51881000498810005d681000496810,
  0x55c8100051c8100049c8100049a810,
  0x520810004a08100049e810005dc810,
  0x526810005a4810005e281000560810,
  0x5aa81000568810005e681000566810,
  0x498910005d691000516910005d4910,
  0x51c9100049c9100059a9100051a910,
  0x5a4910005e2910005209100059c910,
  0x568910005e69100056691000526910,
  0x526a10005a4a1000496a10005aa910,
  0x4a0c100059ac1000526b10005a4b10,
  0x59ed10005aac1000568c10005a4c10,
  0x5a0e10005aad1000568d10005a4d10,
  0x5a5010005a4f10005aae10005a4e10,
  0x594618005146180056931000569010,
  0x45a618004586180059661800516618,
  0x4dc6180045c618004da6180049a618,
  0x5e2618004a0618004606180049e618,
  0x5e66180056661800526618005a4618,
  0x49681800494818005aa61800568618,
  0x55c8180045c8180049a8180045a818,
  0x5a4818005e2818004608180049e818,
  0x568818005e68180056681800526818,
  0x5969180051691800514918005aa818,
  0x59a918004da9180045a91800458918,
  0x5a0918004609180059c9180045c918,
  0x56691800526918005a4918005e2918,
  0x496a18005aa91800568918005e6918,
  0x5aaa18005e6a18005a4a1800516a18,
  0x5e6b1800526b18005a4b18005a0b18,
  0x5e6c1800566c18005a4c18005aab18,
  0x5a4d180045ed18005aac1800568c18,
  0x460e18005aad1800568d1800566d18,
  0x5e6e1800566e18005a4e18004a0e18,
  0x568f18005a4f18005aae1800568e18,
  0x569018005e7018005a5018005aaf18,
  0x5d45200051452000569318005ab018,
  0x45a520004585200051652000496520,
  0x45e5200055c5200045c5200055a520,
  0x526520005a4520005e252000460520,
  0x5aa52000568520005e652000566520,
  0x45a720004587200049672000494720,
  0x4607200045e7200055c7200045c720,
  0x56672000526720005a4720005e2720,
  0x51692000514920005aa72000568720,
  0x45c9200045a9200045892000596920,
  0x526920005a4920005e292000460920,
  0x5aa92000568920005e692000566920,
  0x51ea20005d6a2000516a2000496a20,
  0x5a0b20005aaa2000526a20005a4a20,
  0x45ac20005aab2000526b20005a4b20,
  0x5aac2000568c20005a4c20005e2c20,
  0x568d2000526d20005a4d20005e2d20,
  0x460e200059ee200045ee20005aad20,
  0x566e2000526e20005a4e20005e2e20,
  0x5a4f20005e2f20005aae2000568e20,
  0x5e3020005aaf2000568f2000566f20,
  0x569320005ab02000569020005a5020,
  0x49862800458628005d662800496628,
  0x45c6280059a6280049a6280045a628,
  0x5e2628004606280045e6280049c628,
  0x5e66280056662800526628005a4628,
  0x49682800494828005aa62800568628,
  0x49a8280045a8280045882800516828,
  0x49e8280055c8280045c8280055a828,
  0x5a4828005e2828004608280055e828,
  0x568828005e68280056682800526828,
  0x526a28005a4a2800496a28005aa828,
  0x45ac2800526b28005a4b28004a0b28,
  0x5a4c28005e2c2800460c280055ac28,
  0x45ed28005aac2800568c2800526c28,
  0x568d2800526d28005a4d28005e2d28,
  0x5e2e2800460e280045ee28005aad28,
  0x5aaf28005a4f28005aae28005a4e28,
  0x569328005ab02800569028005a5028,
  0x4d6730004967300051473000494730
]
private def tags0RL_1 : List Nat := [
  0x45c7300045a7300049873000458730,
  0x526730005a4730005e273000460730,
  0x5aa73000568730005e673000566730,
  0x4a0b3000526a30005a4a3000496a30,
  0x4dac300045ac3000526b30005a4b30,
  0x5a4c30005e2c3000460c300059ac30,
  0x5e2d300045ed30005e6c3000526c30,
  0x460e300045ee3000526d30005a4d30,
  0x526e30005a4e30005e2e3000520e30,
  0x568f30005a4f30005e2f30005e6e30,
  0x496a380056933000569030005e3030,
  0x5a4b38005e6a3800526a38005a4a38,
  0x5a4c38005e2c380045ac38005e6b38,
  0x45ed38005aac3800568c3800566c38,
  0x568d3800566d38005a4d38005e2d38,
  0x5e2e3800460e380045ee38005aad38,
  0x5aae3800568e3800566e38005a4e38,
  0x5aaf3800568f38005a4f38005e2f38,
  0x5ab03800569038005a5038005e3038,
  0x526a40005d6a4000496a4000569338,
  0x526b40004a0b40005e6a4000566a40,
  0x5e2c4000460c400045ac40005e6b40,
  0x45ed4000568c40005e6c4000566c40,
  0x568d40005e6d4000526d40005e2d40,
  0x526e40005e2e4000460e400045ee40,
  0x5e2f4000568e40005e6e4000566e40,
  0x56934000569040005e304000568f40,
  0x5e6a4800526a48005d6a4800516a48,
  0x45ac48005e6b4800526b48005a4b48,
  0x5e2c4800460c480059ac480051ac48,
  0x5e2d480059ed480045ed48005e6c48,
  0x5e2e4800460e480045ee48005a4d48,
  0x569348005e3048005e2f48005e6e48,
  0x5a4f50005e6b5000526b50005a4b50,
  0x5aaf5000568f50005e6f5000526f50,
  0x5e705800527058005a505800569350,
  0x5e2d6000569358005ab05800569058,
  0x5e6d6000566d6000526d60005a4d60,
  0x5a5060005e3060005aad6000568d60,
  0x5e2f6800569360005ab06000569060,
  0x568f68005e6f6800526f68005a4f68,
  0x5a4f70005e2f7000569368005aaf68,
  0x5e3070005aaf7000568f7000566f70,
  0x569370005ab07000569070005a5070,
  0x9906201089062010056938000569378,
  0x89462010b9062010b1062010a906201,
  0xb1462010a9462010a14620109946201,
  0xac462010a44620109c462010b946201,
  0xbd862010bd462010bd062010b446201,
  0xb1882010a9882010a18820109988201,
  0x9c4a2010bd882010bd482010b988201,
  0xbd0a2010b44a2010ac4a2010a44a201,
  0xa44c20109c4c2010bd8a2010bd4a201,
  0xbd4c2010bd0c2010b44c2010ac4c201,
  0xaca22010a4a220109ca22010bd8c201,
  0xbc8830109c883010b5222010b4e2201,
  0xbd883010bd483010bd083010b508301,
  0xa9ca3010a1ca301099ca301091ca301,
  0xb4ca3010bc8a3010b9ca3010b1ca301,
  0xbd8a3010bd4a3010bd0a3010b50a301,
  0xbc8e3010ac8e3010a48e30109c8e301,
  0x9ca23010bd8e3010bd4e3010bd0e301,
  0xb5223010b4e23010aca23010a4a2301,
  0x920c4010bda83010bd643010bd24301,
  0xb20c4010aa0c4010a20c40109a0c401,
  0xbc8c4010a48c40109c8c4010ba0c401,
  0xbd4c4010bd0c4010b50c4010b4cc401,
  0xbc904010ac9040109c904010bd8c401,
  0xbd904010bd504010b5104010b4d0401,
  0x924e5010bda84010bd644010bd24401,
  0xb24e5010aa4e5010a24e50109a4e501,
  0xbd0e5010b4ce50109c8e5010ba4e501,
  0xac5250109c525010bd8e5010bd4e501,
  0xb4d25010ac9250109c925010b452501,
  0x9ca25010bd925010bd525010b512501,
  0xb5225010b4e25010aca25010a4a2501,
  0x92506010bda85010bd645010bd24501,
  0xb2506010aa506010a25060109a50601,
  0x9c906010b4506010ac506010ba50601,
  0xbd106010b5106010b4d06010ac90601
]
private def tags0RL_2 : List Nat := [
  0x9c926010b4526010ac526010bd50601,
  0xb5126010b4d26010bc926010ac92601,
  0x9ca26010bd926010bd526010bd12601,
  0xb5226010b4e26010aca26010a4a2601,
  0x92507010bda86010bd646010bd24601,
  0xb2507010aa507010a25070109a50701,
  0xbc907010ac9070109c907010ba50701,
  0xbd507010bd107010b5107010b4d0701,
  0xac927010a49270109c927010bd90701,
  0xbd127010b5127010b4d27010bc92701,
  0xbd647010bd247010bd927010bd52701,
  0xa49280109c928010b4528010bda8701,
  0xbd928010b5128010b4d28010ac92801,
  0xb4e28010aca28010a4a280109ca2801,
  0xbda88010bd648010bd248010b522801,
  0xb4e29010aca29010a4a290109ca2901,
  0xbda89010bd649010bd249010b522901,
  0x82883110728831106a8831106288311,
  0x7ac8311072c831106ac8311062c8311,
  0x728a31106a8a3110628a31107348311,
  0x72ca31106aca311062ca3110828a311,
  0x8b1631108b943110735431107aca311,
  0x8bd63110ab9631108b9631107356311,
  0x828c4110728c41106a8c4110628c411,
  0x7acc411072cc41106acc411062cc411,
  0x83544110735441109b1441107314411,
  0x735641109b164110731641109b94411,
  0xab9641109b964110a35641109b56411,
  0x8354511073545110ab145110b396411,
  0x9b165110ac1451108b945110ab54511,
  0x9c1a51108b965110ab5651109b56511,
  0xab5461108354611073546110ab14611,
  0x73566110ab1661108b166110ac14611,
  0x73144190ab9661108b966110ab56611,
  0x7316419083544190735441909b14419,
  0xbb984190bb5641909b5641907356419,
  0x9c1a4190bb9a41909b9a4190bbd8419,
  0x628e5190bc1e41909c1e4190bc1a419,
  0x62ce5190828e5190728e51906a8e519,
  0x734e5190730e519072ce51906ace519,
  0xbb9a51909b9a51909b565190834e519,
  0x735671908354719073547190bc1a519,
  0x9b9a71909bd87190bb5671909b56719,
  0x9c1e7190bc1a71909c1a7190bb9a719,
  0x729062106a90621062906210a39ab19,
  0x731062107ad062106ad0621062d0621,
  0x83d0621083506210735062107b10621,
  0xbb98621073566210735462107314621,
  0x73148210bc1e6210bc1a6210bb9a621,
  0xb3548210ab548210835482107354821,
  0x9b56821073568210ab9482109b94821,
  0xb3d68210b3968210b3568210ab56821,
  0xbd60a2109c1e8210b51c82109c1a821,
  0x729272906a92729062927290a39ab21,
  0x72d272906ad2729062d272908292729,
  0x735272907b127290731272907ad2729,
  0xb3147290a3147290731472908352729,
  0xb3547290a3547290835472907354729,
  0x73167290b4147290b3947290a394729,
  0xb3567290a3567290735672907b16729,
  0x73149290a3987290b3967290a396729,
  0xab54929073549290b3149290ab14929,
  0xab1692909b16929073169290b354929,
  0xab969290ab5692909b5692907356929,
  0x62d283106a92831062928310abd6929,
  0x735283107312831072d283106ad2831,
  0xb31483107314831083d283108352831,
  0xb3948310b3548310835483107354831,
  0xb35683107356831073168310b414831,
  0x73169310ac149310835493107314931,
  0xab56931073569310ab1693107b16931,
  0x6a92839062928390abd69310ab96931,
  0x6ad2839062d28390829283907292839,
  0x7b128390731283907ad2839072d2839,
  0x7314839083d28390835283907352839,
  0xa35483908354839073548390b314839,
  0x73568390b4148390b3948390b354839,
  0x73549390a41e8390b3968390b356839,
  0x93d893909b569390735693908354939,
  0x9c1494107354941073149410941e939
]
private def tags0RL_3 : List Nat := [
  0x9b569410735694109b1694107b16941,
  0x3a10209c1a94109b9a9410b3d8941,
  0x621020005a102000521020004a102,
  0x5b902000539020004b9020006a102,
  0x4a1820006e1020006d90200063902,
  0x6a182000621820005a18200052182,
  0x631820005b182000531820004b182,
  0x4ba020006e1820006d9820006b182,
  0x6da0200063a020005ba0200053a02,
  0x4c3820006e3020006db020006e202,
  0x6538200064b820005c38200054382,
  0x5a10a0005210a0004a10a0003a10a,
  0x4a90a0003a90a0006a10a0006210a,
  0x6a90a0006290a0005a90a0005290a,
  0x6d10a0006390a0005b90a0005390a,
  0x5218a0004a18a0006e10a0006d90a,
  0x6d18a0006a18a0006218a0005a18a,
  0x53a0a0004ba0a0006e18a0006d98a,
  0x6da0a0006d20a00063a0a0005ba0a,
  0x63a8a0005ba8a0004ba8a0006e20a,
  0x4c38a0006e28a0006da8a0006d28a,
  0x6538a00064b8a0005c38a0005438a,
  0x6da120006d2120006c2120005c212,
  0x6c292000542920004c2920006e212,
  0x6e2920006da920006529200064a92,
  0x6d4120005c392000543920004c392,
  0x5421a0004c21a0006e5120006dc12,
  0x6c31a0006da1a0006d21a0006c21a,
  0x6e31a0006db1a0006531a00064b1a,
  0x4c3a20006e51a0006dc1a0006d41a,
  0x653a200064ba20005c3a2000543a2,
  0x5c32a0006e5220006dc220006d422,
  0x6db2a0006d32a00064b2a0006c32a,
  0x5c3aa000543aa0004c3aa0006e32a,
  0x6dc2a0006d42a000653aa00064baa,
  0x6dc320006d43200064bb20006e52a,
  0x33063000470630000f0630006e532,
  0x1405a08b0007c6630006306300053063,
  0x1c02d28b1401728b0c00f28b1805a08b,
  0xc000000041400f48b1805a38b,
  0x540000003c0000003400000024,
  0x94000000840000006c00000064,
  0xcc000000c4000000b40000009c,
  0x12400000114000000f4000000e4,
  0x17c000001640000014c0000013c,
  0x1c4000001ac000001a400000194,
  0x23400000204000001f4000001dc,
  0x55400000334000002540000024c,
  0x59c000005940000057400000564,
  0x5ec000005d4000005bc000005a4,
  0x62c0000061c00000604000005fc,
  0x7ac000007940000078400000774,
  0x8a40000089c00000894000007bc,
  0xbcc00000bc400000bb4000008b4,
  0xc1c00000c0400000bec00000bd4,
  0xdd400000cdc00000cd400000c2c,
  0x100400000ff400000efc00000ef4,
  0x10440000102c000010240000101c,
  0x108c000010740000105c00001054,
  0x10d4000010bc000010b4000010a4,
  0x31d0000046e000010e4
]
private def chunks0RL_0 : List Nat := [
  0x38d128004a3820738e2ca57d6fb223447393124004b29471262541038afadf61c9820002594a395315a2b0008a4fe2031e094c000e41e17b9294004a49472ca534528a400251cb2949296520009472ca524a40012ca51ca3,
  0x9472c8e741783074ce31c780704cf3c0a7c3024f69f0870fa80042885277df4800946fa1f4bea39afa0004b28290560b1d382800212c2684e77e1280096504224c1783074e07c4a39111a239f1892002594a383105df5bec,
  0x3ee8242c01e0012cc0401e532020004a00f2328179f705e002593e882928e04be239a7160bc183a6f88004a37d6fb0e69cd001052591ce3db05e0c3f180474df84013b5098004338887920b0009472c9f0c093e105400414,
  0x1258040080008690da1c094868002c05821ed1d0000b21a03d2784720011c2394742891c00057aaf95f9c457a000a39054b8a0800462506a0932a64214990000cb0f40c0fb02f0012ce4048d05e0200f0ae17a97404000,
  0xd61a51fc270012cd46a9128d024002073ea1795f8000108690d0000107ce3f2be00002259c9d4dc000f9c6f010020004147d1040f39ec88a9b4000961d4c353600020a46057a444380013626d4dc4f10d8008bf1fcf99f3,
  0x2388f13487b8de000d611a5789be37c96000ac93411a91a0012da280f81a9594800007cc0423b4591808446142718810a705644f01925b8fe000a600e40f1f80011784f24d1dc6f0009ad39a302789a11607d8be0015c2b9,
  0x28c42109c94000b1135ab438846d592b4000b01609c4926000f9cb30102f521a0749851a4947f4d68c22fc8047724e4a0794cb2563f80001124a4747f9011be3f8008de9bd3813c8de000041f392cae246c918df2415e48f,
  0x8ca45d168003e72cc5ea694e08b63107b1445195922348a1ad168003e72cc5ea3b45918230c948be4f1384628c651a322458ca45d160003e72cc0422c4762f52da28926ad03c9f74608fc2e87e5669a48cab20667d05824b,
  0x8c6916320678ca8b4001f39669e0fe47e5582f63fa2c45a8a2400a24a68f11fc270ce8b0004b33e62f516c6047828911c6156523435a5345a0003d87d589184001f38c1186300003e72ce2f8bd45a4f137c628c651a32245,
  0x966021560bd4f0afe3022d4a690d2614651d1882ca6f4e08c49e14a4b684c108325648b40000843a8782547f0007ce598bd8c09e116a43499200a34624de9c09e2530007ce598bd8c017919a284461660496b212a3138146,
  0x92a000f98ae2369be4a0004708d033c8d00086a3f82403ea6d168003e6afa598084f08b15fc7f8fcab05ea2d4711f23e85981294c2f16b45088d4610928c9cd22a0922eae0358223fc8b0001f39662f52628e28c94c001f3,
  0x83105dea3d93a073e27c519527c21f42684c0021ec3f3db2a4004a339af45e81da94a002599983705cdd44a000045c8da6f93a0015598d5352541149645445c8da6f92a000040670d67fa4b00041525139a2a4224f035a26,
  0x41c874111174232e4002b956c4625c00096e2bc5a25696e0000447f43a820fb257416afc7c4b64a8944114b70004288291823a9f65b0000108790eac15800c65a8007d08681b84108ab9e5a000966614d41c2941280004b2,
  0x4ea525038c2180946388000111c638470000022599f3230aec8ecba8fe7ed0706c0da8f11f9f68c02be3125049c1605e8ae4f2984672954ea300a4a074a00015e2ba2312e80000843c874104b8972af15d1189720000447f,
  0x6294520a5a168029039f50b641d1325a0012ccf991c3582f54a80a4c089c5706c4c67d4590b44a29800021a8fe024072ac97a002598083e6868652bd17a8385722a4229865dac08e20c25ccbc0000cc6707d3e92ec00295,
  0x12ccf9a1a0112e85ea995423295ecbd978969301ac4c60c10ea1e040968004934f09dca62630012ccf98bd97b1c467251482309039f50b652483a264c0002599f34340205eaa197aa64652ac540024d611c43a879300ce,
  0x60b01230009672e92d2454a82bd2aa561f02d13014648c4153c28f520340a516b4b69dc611ac53a9180040951c918b5a46000868041f35432f4611fb41cab1502614b7244049ac2083415c48e42c8564049091e1791da60,
  0x1045c8da0c4c60010d0300feb091f87e4c00015aab73589680000857c7ce598bd8f91f6380ae8e4976398ca8e91da3aa50000868f98089749188c2bb23a6b1280243f68383686c4788fe304620b09153c8ae1948455ecbb,
  0x8f80015025a48c8255aa4d20aa494896b4f808a4b2634488bc2f2be0008692d24615e93d200f820a93949cb904525931a053e88bcb58a24ee8b8680cf0f84652c94854e30804a9b56a0012aa5715ea800005e0baa4d3c800,
  0x7eefc4e41eb891130f04c100090d3b8f80f87d2600004340c03fab197e0010d04512c4d56a4be00114a1b37f3792f0004523e63f4878a86752e80021a25c104482cf900001f421a1040dc8f84512c4d56847d0008f11d8a2,
  0x588a9819cc40009e54924d20b30c004b34711810dc628c719232cc24e49c515cab0b042884a93956000f991715c41122cc20012cd0da388c118a31c648ca9c938a2b0ce1614091d238af2558009552ae55000828fa2291c5,
  0x452150e9f490c3e243a5691087244a860120c14c1fd0007ce59cab47a8f9151fd17a88057a2498651a6205e0baa40fe8003e72cc0421a9562f457cc328ca805128e42a4150e47f488a3c3694a97e90d3ba311f01f8049f4,
  0x4180881020942e879068bd9864152228b060b0c1a8d041c81c84cc30008680429250c4241820e5312f6618004dc020f9cb34352ad232383fa19e4bc9e9712624cc9f4b52702c49a0f24624da5d5712045e86b904a800f483,
  0x15d31663800524a442ecc60012ccf980890320a41a930bb3163fa0841c81c5a4c50007cd0d4c5194af6420305073140028b514982628004dc7ce59a1a0107f655a4647019e4bc9e9712624cc9f4b52724d07923126d5c11b,
  0x9881754828828c1f91a297012ab4c6a2654c420662499880010d4ab4402bd1223e4109100f86d97e7dd5023d14530cfecc44869dd1a0f80fc02524a8854e420a4226988000fecab9868f51f4c620b31d1024d15f30c001f3,
  0x434fa00780f0008680480900086803807000868028050008680200400086801803000869f400100200259a1a3e62f52220803e0251b86d97eaa86548450731c004b34348f91e8a29867f655aa04402bd122444101b40fcbf,
  0x7a0f40021a0780f00021a8280e41c800434fa01b837000869f441406c0d80021a0600c00021a0560ac0021a0500a00021a03e07c0021a03606c0021a0340680021a02c0580021a02a0540021a02604c0021a82804408800,
  0x150000f98a714e0020a0a514a0022908f11e0020a08610c001f4082104001f4414100200004520e41c8004520c2184004140c0180003e80be17c004520a01400021a0901200021a08e11c0021a08a1140021a0821040021a,
  0x18e000f98c618c002599f317a2f4001f39662f05e0003e72cc5d8bb0007ce598b9172000f9cb38a42e05c0003e72cc5b8b70010505b0b6000fa05a8b50007cc570ae0007cc568ad0007cc560ac0007cc550aa0007ce290a8,
  0x1f2000f98f41e8000f98ef1de000f98e91d2000f98e81d0000f98e61cc000f9c521c2384001f31ba374001f38a43706e0008283646c8007d03546a8007d1050688d10007cc650ca0007cc648c90007cc640c80007ce290c7,
  0x967148a19430012cca09410010509f93f000fa09e93d0011489692d0011489612c001148921240010509112200105090921000fa08f91f000fa20a11e23c0022910f21e0020a10c218001f410b216002290fd1fa0020a0f9,
  0x12ccb99730012ce291722e40020a1702e0001f416d2da001f44142d85b0004522b8570004522b656c004522a654c004142a2544004142a0540003e829c538003e8828534a6800966518a3000966514a2800966510a2000,
  0x378002291ba374002291b43680020a1b13620022919d33a0022919c3380022919632c0020a193326001f441431c638004b3312624004b330a614004b3300600004b32fe5fc004b32fc5f8004b38a45e4bc800967148bc178,
  0x2109a1300002107a0f0000210720e00002106a0d0000210620c00002100a0100002100200000020ff9ff000020ff1fe000020fc1f8001148f01e0001148ea1d4001050e71ce000fa0e41c8000fa20a1c538a002291bc,
  0x128de43c80000225930660c000044b2604c0800008964bed7d80001128d7b2f6000022592dc5b8000044b25b4b6800008964b616c00001128d6bad70000210f21e0000210ea1d0000210b2160000210aa150000210a214,
  0x12ca044080012ca03c070012c9fdbfb0012c9fd3fa0012c9fcbf90012c9f9bf30012c9f6bed00128df63ec00128df5beb00128df1be300128df0be100128df03e000128de8bd100128de83d000128de7bcf00128de73ce,
  0x12ce32c650012ce2f45e0007ce2e45c0007ce59c5b8b6000f9c5a8b40010d4598b20010d4588b0002594a38ab154004b29471522a00096528e29c530012ca0c4180012ca0bc170012ca07c0f0012ca0740e0012ca0540a,
  0x91f23c0000891d2380021a91722c0021a911220004b33e721a4300001120e418009667ce4148200002240c8100086a3d47a00086a3cc790012ce3ac750012ce3a4740007ce39c730007ce394720012ce33c670012ce33466,
  0x7d00020a3e8821040003e88292b6508007d10525649e00114a5445200114a524a7938000044a10100000449e93600259a6e9389b8001f39367cc001f39352680000892f25c0000892524800008923244001f3921240001f3,
  0x95691a620bd15c8d240c8290731c57a1f1648311321a43d1fd0b00a41d2105a0ca40eaa02e87e062aa4a4a750440810227f2301b527a1a0002f404aad17e028c6a06290a3e420ca554aa53021a0008681782f001051f4449,
  0x66e000fe87a05e806344608c518e324658cd19c178004707f661c60209188fe80014a3e99b8fa000604c243a87c79e1d0002565dc47318828001f63eb88d11ce4a7f0002f4510b244c028602a85521f91a00047c8f4511fd,
  0x8c017900c2b0011fd0f21d014aac5e80c41282d051461691890b2153f71802f2014160015eaa5194a940043786c799f6c5593914a5549e9432ba15c493b70a6141d97da002184343db124003e28570e4f842b0004b898c36,
  0x45a96c7c27819e16559a3f232289591f4065290004a34b80240722d4b6ad15a0000600d561ca30011823182f8c87f23287a0ce8f51f05d0fea2a2a8008ff1890b21541e838854490011fe3142b8c0802158008ff1890b215,
  0x2d609121a7719eb107c22d012a98191f49801f42d2281668b88b9084188b800409518a38b5c0900093482cb65248a02f4a800095921a2315e9351205e94e000678c154ea9c0026f4e09709e00941d2240725549095910228,
  0x2d68553ba5b04803860a9e35808d4e80b3e8169139ff20d1810646295a00204905520a3cb5a1542c2f5502462948b81aa7704891057a5616896c070c153aa78d64ac000a414796b42a8593c0244f49dd21a2e01ca9d17000,
  0x412088fa06b5261691f8b49729212da2819e1b43e2be536a5804c5e54caf8000bd54091a0490542ca3d4816b42b2b104a4d4982bc7c0b495a0d467a782300915aa4e4f4a581126392c304a41f445e8b43e00954cad4000f8,
  0x40e7d4b587e5268d42c216000634a4aad40f2f65600052a9648dc5e000af5618ca8120015a94617a93457a56168a807c20948c9e08c24e972088fa2be184a9d3b8240d47ed5f00017aa815a94649a2bd2b0f84f046127246,
  0x4020be3048189320a424839640014ca5d964711622c20608750f47f0147d43e22616446d20cb2000974571f8436a662f27531b2508daac4180290f20d012aa818035508839039f520a4253028f5261625900055a0265ea16,
  0x5808a908a100fa4f084a2642885cc685852f1f12806d55d320002071950250ea1e96a02a59c2b05e2b8fe2124549cc3d2bf0668e12c858278a4d2d94b988002409f890518241c499092cc004b2194af6498308fe7d43f9fc,
  0x23b22127c8942e002594091953263fcbd060a616001f0483393babb52eadd02a4131a52c0683342885d280584548088da3a44c808000ca965025039f59880c1602c119c814198319902ba409f890518241a64909324000ca,
  0x43d1fc052073ea8382d90744c808004b28128094ca5d5522b8c6a1b8bc85d0ea1e8fe83c18a0741cb10a590a4ec820100cb4fc4608ea4f1960012e8ae90320a41a1b5320c15500901d1f90728f4f12100fc8553521a4a487,
  0x9072086580020e3295e83092632e5ea9803e0913babb52eadcb580d429211280674542ba40c83904808000cb4ba2b90110797b28d55107000808fc2073ea838b585b20e9bd1310a31aa4149aac55216004a6055441c0021d,
  0x4ba8a8652bd96a0bcfe2124e61e819a3852a9642c0220404f15e2803f69843694b0fe9dc8380020e3295e8cb8ff2ce5a9f59880bc3f9fc196000838ca57a32c18493580b046720240e7d4b585b3e80cc18a1499121057481,
  0x8bc93c0026f4e04f1108009704152d24423085c0007f0fc885010001968750f47f01441d0d9f896683907a468c03285a4494ba820fb45e20b2d885031524b11610580f48f51f2341449451311b20e0010ea1e0151fe158ae,
  0x1640c5060b20008554628d2d693c0048190520cfc46090924d3224a00032c5a24620e85c828674888a88ea4f0609286548450685c00107196aa96200955863460c5e494710a5a77494001152bd54b024654c75848d8e218d,
  0x4367e107482906885230b442e93c5948406032a04a86584974e20cf4041622f23631a2c80021b3f12064148344285c658b448c41d250ca4baaa96200955863460c5e389216434879112252024723052d2927735917528a0d,
  0x8e11c86580019641c594bd19caa94c0ca04924d3ba9701a304a5a0616400018035812338001071962c85725d4543295e830926b01608ce9761f5089f406284059a062128550c2770b047128200476ae4368b200041c65c81,
  0x27893c0007d3fc19c3cca20100200024751491c002724e242884a934940012ea6a28c42945a4700062c03c5000e000b49c3354e250b80003e09158a060002a0878fd6768080003d114b48670004951d88bc754551d033c73,
  0x15e958608b44b71740010550ae2400235446add5b80017a8d4592350008d51b0c156e0003f85e50aa14000580cf2624baa50008fd1186d97ea64002c45841e941800524a44b5a76000959260af2d6935489054c800139271,
  0x8a9064b22d69e13922f57c1b66026897600149a9028c411154b200081543833944000c68c18bc90ce214b510a20002a048d1753ba9749a634a5c5e510331249080b689a4a0000f41fdc4c5d4109108c06d97ee24002a0,
  0x251680e45a001f14388727c190800642d843b877000d36250371043556334d0000e4430d9594d34000f869a715f5bec39a358c834768e0007c41783074c6d19469ad340036175443d5b0004b4ad92d00044690c36cc4,
  0x136b562b00003e8850702445a97018035562ac4004568a727229453000f721a1c53d905e0344e3a11380019d2b8e224280054030511cc40bd25144288000ad4a329357c5ad5f000454aad318b20447de1c80090b21e43438,
  0x88e0009704112111e1c88010d1281b91f59e2000012223d1281b88259f11c0044688e7c623000891130f3c48000104482d38720000fa9a012ab4592a046e8a860a230db2fd44288000969562ab8726354d29a00072225086,
  0x84b068ea4c70000f49408a59d2500044a39af301c92210cf6e529da3a90a4940ce90e0020bc187ef008e99de3defc24300039c4e42409e8940dc8f8825a2b44000803cb0da400001000d81cc4a23e20a400800004142f27d,
  0x7bb0da1a9c73cd09a6680082f060e9bcd852fa4e39da793004f84cc000c86659c58fb02a65800643129f18392452fa65800488afe3fcbd060a626500056a51a648004c608931800346600e03a99900000101004ae8001000,
  0x98f3064a1d600114e67ccd8fb0f61f1f038b05c4111f06f0b601bd810071e1bc26792798eb4ce3b706a154943ac0004111f06e71612bfb92933c004348667be670008a67160b88223e0de1fc0281afc44049484b330ea1db,
  0x15f1752b0b41a08394c4bd51c0012227815f1752b0d051a0014728c51a5ad46000454ae15c91b358089061f92081a53da7a56e1793d00055aaac04c94000674cfab833e000431220724a0670ce0000dc8f88299b1f61f1d6,
  0x4982bc2f2448ba0005a24420a429492b70012505928e51a415492910bc52d1b28e001250591f75408a92301f5109691b4a84c61b457ca749c3e1470009922c8fbaa04549193d26322ea35472511f02fd5fa9d97a9e8000b2,
  0x17a2ca4a0b2000969232a04132a2668f84ac99057a7c49a4153e00041291a53a4e4ec2bc82a4d99a0024b02295000120a0504529c0025a48c2bc5a24e45e98e5100003ea385e9f75401b623ca797ea2c7c2be944af800256,
  0x928624bcbaa9a6000592a048ca96649f88e12523928d8e6415461042b91d23aa108ed348de4d2000ae15c86b3587f8110204204651318d4c242859a4342000229c7642f348002381640c1c4a0006a81a688000100ce68000,
  0x54091a4bc9b570ae4358223f27f8fa11b23327e4c0f81989ba4ca564c91764d21c5087d4f983041a91c1a20d0002c9234d241334e4dab80d6088ff49f0f33480045348c2ca692099a06aa542b24ea0c13b2bd20a6f0e1a8d,
  0x8a7324594943f08e52eaa048ca340fcd14b46764c15c1966f10bcd30008b947a902912600024622e4112d28c23041546a390002c9502469869f104a8341b2a22ea764c88e467ac341a00120a75199174004c35062c904a7c,
  0x114c592a048d3264a4d34f4a200fa3655896836cbf01267623c98196aa8ae1bc42e85c004c99282c95024654a7e11ca5d9a7351084d233b34c004539a64154615c9922ca4a1f84729752301f9a29686599d37885e6a000,
  0x42eaf859209540919471892f328926a9351a9e0578304acaf47c2b71a129d2dac32d6308de1c34eea78d62b8354675d528e0008255024620a9d9494a70bc3e111ca20002c904aa048c07d3e2be4463e2514a749a9d882abe,
  0x50c0013e2a057b27d432c358487067a564380013e11841291a6828e0f32a11da3c4ea1693b29320b27c0045189eb464d800936ae0358223fc1e64fa8e0002c923217412af94720d9a46764dab80d6088ff07993e85c00453,
  0x48c2c95f2a041334a5124d526a353c0af4ac3e15b8d094e96cb58c24eea794e9ac9a40005920957c91906cd051ca56544d20008753e118412a812321c0609e14c1054eca4a5390a2982fd1447c98c19d13cb857109c8c9f9,
  0x2304153c219000b11610309a80026924643d1fd0c02252a0cc18ac45840bd074b717a41d542190008063fa464088650c06721496a5c918570860004c348d3490ea1e8ff34d0ca180bc428fdcd20000894a833062a0e69800,
  0x9a82c904aa09a4a2d602a648e41467a765249223f4a72142bd140b04491f2630673f525c1a49941d268f983400135059209540918e20cc58729c182765164166a80048c864592a04120894a8339a87122e8cc5869da66830,
  0x7aef32439ee796f58ed264000735f3be67caf90f7a60000918ce9bc2f2714eb4c864302a3ea47000a80679c44ac99057a8449a414fd000432874592a09a53501a030438b0d300cf4460d0002464328766ac5e4baad537259,
  0x89421a659ec2440e44043039c9b64044808e4dc4dad57ca000e6beb806f60e3aa687ef5de608086d0d4ed1e6796ffcf82a6000f61f5c0338f128431220727365f43e87b0b4f80807fef721b9ef3ccf6d5300039a85e4dc3f
]
private def chunks0RL_1 : List Nat := [
  0x7caf7168c802440e423937136b56438008a67b220a7f3cf200001c589cc860547d89c002299d63d9138404305a29b4e44808911380045338b05e0c1d63d926ce7bdd3a70de2740280cb44e3c507b27bcf340189c00229aa6,
  0x60b01608cc360704dcbbe9ac64a4a2419ae568dc80048c660d19c037135a4a4d72b4594b115770ee1c0028c51e414b28002b4595c395a0002c9502464133495f0bf51b29c82a769ae000c017374f3580044e54d128434cb,
  0x230ae15719a37cb6de281a0ca4516a9c10000c25182d0ecb0d6d87f5b6000dca5a230ab8e01b83826e4002bd55c0c15700048c9688c2b834c668592a09ad2526ba7a51a569529653f0840821c10002c950246346661c3abd,
  0x5409d1200af0cb3264a2ac994304328004f9288328000341948a2d503400229c4e7d6a99f2bdf89421a659ec7b8b46281d27ae7bdf81de8030dcecc2a7a321df6422393084f34103ce792091c77fe6e6401220729192d1c1,
  0x534a94328008a713a2503910cf95ebbdc54d32cf62d18a07bce93eb7befc0ef40186e766153d190efb2111c984279a081e73c9048e3bff372b6d231c1331200912984f002482a8c0ca069e29be58032e6acc90ca000828b2,
  0x3301966b4944bb35c8b95a3f05962e81e4c607800453383139f5aa67caf7e250869967b1ee2d18a0749eb9ef7e077a00c373b30a9e8c877d9088e4c213cd040f39e482471dff9b90729196d86503eafa64a5d55445c049f8,
  0x60b0cfd0650002c9234c99289751c9f854a9e9442ac46c025c4aaa0ca00229c4e7d6a99f2bdf89421a659ec7b8b46281d27ae7bdf81de8030dcecc2a7a321df6422393084f34103ce792091c77fe6e5418b2540918e09a3,
  0x89504136bea7ae79e284243de748ef3f03f4000bc9bc33b320e080041291882ca24eca38044a84ea6e40015a0ca750dc01e03c0015f0b24129195e8304f0b02514d02ca00212ccf7a31286715a0002c94186557c8365128b,
  0x4c926c014be98f0fa1e8ce3e07b8d3c2a7dd140ef9595fa0501e38c60263cb01507240500045357c2c832a099a535e4a00c3729e1268af4ac34149aa01f0814b5a7756e96c6129e358ae0b281e48c7b0e0c4e90ef75f2beb,
  0x8a69185920957c196694d7928030dca7849a2bd2b0d0526a807c2052d69dd5ba5b184a78d64cd3e816913906418ad55c4688cf19a324638c07fe2ca482ca078fd3cd7e4759f5bec8947355314f38e0e4910862f26f10b99d,
  0x9282c9502465184164c28d71334552a8846c594001a32c5214ac80038ac860547d078000328b2540826692be9af2500616537293549a7815e958680f856e8152d96b1849dd4f1ac570052658868940f00a00048f1381e000,
  0x849140671de3df0640f0008a6078b28142b52722906548c85e4d9593acf35f92647d7128e69c7072488434be98f0fa1e8ce3e07ba153ee8a0f6cef9ce7b8202574a193d2aa0840e3ca72a118800006f0e01592b20000a4c9,
  0x9289e80f86d88e050000b254091832814993250b281e4b44613d28d55c1e4fc2102080500003c2ca05264a4603caf46583003c0026583c10d1281e0008a60784044e90ef95f5c4a54d04136bdf7ae0e4910863d879df54be,
  0x280005903c4120510e27c0604614c2780124154910a298ab12dc9393e0d14300c0680000a0b248d3264a01e54a7e11da390b81ad2ea750fa0f0004940282c95022446e2bc04a565583040f00048c0511c4c354b3250d23e,
  0x5100a1d48c860110340ce9695c1180680000a21843a864062018c1124fb47f48c8fd1501e41d2dc5a1f540f3148503400118c8bc648ca07800246164a800a03c4120d11fa2403c2bd2425620a3e149ca70b47d006219,
  0x288790ecb720eaa018c5e55a0d23fa750782d1044b68e2ac91b2a90fe194002a8556afd0b4ac5520f0000148fe8790ea464027da3044906932552a3f4088a81110496683a5b8b420e328faa075501f818aa952a9d4a4834,
  0x9a6844b280082f060e9bf17ee7acf2c012b40021b4353c85640001443c8752d4b82300815c118000384cecc71d268cb133a19c001ee3d73de32c001b12e04899b8af15e000de97a6b62bc0018426cdc58d0811000012322a,
  0x41c7ecfe91742334c0625d454986682758e32b03406d18511d041b90000523fa1e43a4601a2463632dd071fd22e8466980c014ab4d880017a41d569b1000050b2cb717a41d559650000523fa1e43a4601a24641c7f505917,
  0x8a6674708f43545a59d9fa0000d0411653625b48f9393142798d9d60009180a1b996e2f48c1bd3f019d1521e43a41e598ca5500c62f47f068821438b40780f0000bd85645d2822a0ce6f4001b10291fd0f21d2300d1234b9,
  0x7160bc183a7042079c888c810001d43b0f38ec00089903cf01d6000719d8192322f98c8800068208b29b12da47c0a1b996e2f52311837b2cc651075507e033a358fe874328224061f9549d689f1405018c276c6cc6000,
  0x6317a304491c2674ae1fa3c063222c5139073ceb44b398274f88f241af6df31e53c900a18a0c3227acec3f094d050eb995854d386f88d1a6c24c88001443d85031641a0020bc183a700a189eb2f7005060002fa5ea1b20b,
  0x46b1fd0e86504480c3f2a966e82d8c8901270d8ec0000288750f2462306e65b9bd3f02f433cb3194194101075508d63f8224061fa048340f40f25b2bf168949152342149dc82cc6104810b29b12da7160bc183a647d548a2,
  0x318000e29d88040d0411653625b48f8143732dc5ea462306f6598ca20eaa0fc06746b1fd0e86504480c3f2a91346109b31a418000ec1913190d0c60003220d0411653625b48f8143732dc5ea462306f6598ca20eaa0fc067,
  0x7e2fdcad1c88991221d43e6ca4d50600038b05e0c1d3802f890240686e798c8bdd86871decc2639e79e21c163c921a261c83b0002299d03d8f65ec1c7322002299c582f060e99913b101a1b98c418f8a009ec3ccf62131c7,
  0x19c338002043c07160bc183a675a221c890d1150b00038b05e0c1d33b4fdcad1c83ac840001c582f060e9c017e0f89021653625b48f8143732dc5ea462306f6598ca20eaa0fc06746b1fd0e86504480c3f2a93b0cdd059da,
  0x16894a61a0438b05e0c1d320eaa03f2a906317a30449362595f13f08028307099d2b87e8f021042c338e613831085e063e432a71da74261882945b17b748d74dd0ce00068cb10e967485c004022b87e9fbc4590d140f69dc,
  0x408780e2c1783074c9c44589a620f53f68887790600087f2a4f7c50310001021e038b05e0c1d339075a259eb3d50fc9c0000286e65ba462306f4fc06746b1fd0e8bd96632832822406288c622a43c0d10d2bf46887c104b6,
  0x362594c0a46230050dccb737a7e23044931930c671d62da47c5ecb319441d5406746b1fd0e86504480c3f2a966e82db2a19000810e2c1783074c7099d2b87e8f020c42ec860521888a720f59d63ac000f69ef8a0860004c1,
  0x2063e8004531e83d0004531d03a000453192324004531782f00045315a2b400453128250004530cc198004530ac158004536427e033a3517a8a8d41661de3e97d82b6b01ba0abe038ef747a1aa2d2cf01580038b02990935,
  0x3b670c004533866fc0045337e6dc0045336e6a8004533546880045334465c0045332e624004533125fc004532fe5a4004532d2580004532c0558004532ac5140045328a4cc004532664980045324c4580045322c40c00453,
  0x4480c3f40923e7160bc1843c0e8e99653625b50218c98628915034434afd1a21f19c75a053213024d44d31a433018ca82b552fda261c87ee238bb92b63e8d8004530ee1dc00453954870004534da7b0004533d876c00453,
  0x4548781a21a57e8d10fa042ca6c4b69c582f060e983a23e41d5407e812c860518126a2698d08443301a1b9950568d8f5c4d3c87c5ed9ef99d108e802b0009188c0143732dcde9f88c11245e9079663295406746b1fd0e865,
  0xfd18224c4d8267a8f88f2138da43735836e8662293989f140e7a0d138000b29b12da47c9c98a6b24e4001d02c076e2139787e7bd0c80048c4600a1b996e6f4fc460892632618ce3ac19d1ac7f43a2f6598ca0ca089018a2,
  0x23e2f6598ca20eaa033a358fe874328224061f954b37416d947900048c4600a1b996e6f4fc0673188681a04c8fe8745ecb3194194112031080ac672bf43c0825b0b44a42cd1523546842a619653625b4e2c1882e47c83aa8,
  0x20eaa11a87e5526c44e3f6898721fb88e2ee4ad8f89c00047cb29b12da339231180286e65b9bd3f019e3fa1d17b2cc6506504480c1a1c51e50084d31a3d62704e00048c4600a1b996e6f4fc460892632618ce3ac594d896d,
  0x1e400015a46230050dccb737a7e23044931930c671d64087160b8f280501a1b89c3ce6a0b30ef7b071e131e699c3d0d1160678270000ce48c4600a1b996e6f4fc0678fe8745ecb3194194112030687147940213505e0c1d3,
  0x827048f289c000715f8c0240905e0c1d317a3295406746a655a78c41a62945b3b474ad6c3099c0ea6f863b2665013040b3e6ce55414b3d59a0b1e51b51bef05fd1961be0020c4170cf00e1f995132d3d968c416c184393a4,
  0x230050dccb737a7e23044931930c671d68fe0d033a1a57e8750f0bd9663283282096c2d1290b346a089018a24548d10f9075501f885277408594d896d38b05e0c1d323eaa44e1131564da013374163c8ed9e72c4f746fc05,
  0x43b0610f417074311a7af132e68cd080587f068f51c376f0ccf7005000fc60141783074ced3f63ca311a79a33430fda81ea1df1346f8001882945b35b374e99ae9151880020bc183a700e029db3cf112099e515600015a46,
  0x8bc60815944172810bf034434afc104b6168948598a246887c852772db05e0c1d323e6546fc363ab09402bf6828238bb92b108131ef1c7792fa4cc9df2ae375b1b3867a204318d1618014004027e30d8eac252d22e4bf252,
  0x408632618ce3ac0ac4e1693090099ba0b6cc01601c0515676c4993b8a2cbc50005000594d88143732dc5ea462306f6598ca20eaa0fc06746b1fd0e86504480c3f2a98c1124c64c319c758e289c30900905b377e28a90f031,
  0xfcaa5eba0b66f128b81228c11241a09394ac74cc0dd10d30cb11576700e8001cd895015ed9d23a3144158000286e65b8bd48c460decb319441d541f80ce8d63fa1d0ca0890187e553182249b12ca0d0e291f82f060e996d,
  0x7d90250f0204540d0f3bf80750da02bd67b60ac579d53a42260883c84b145951c996cafccc0dd3e47b8478b4468d11a920d1a80ac000057c6050dccb71d2461231a32ca6c45e9bd96632883aa83f019d1ac7f43a19411203,
  0x4061f9548057ae82d9bbcc8945c0910348060ae0827f3c30d8ed093074c75fe889056001230142306e65b9bd3f02f433cb319419402beb7c700cedbdd3243a4d196536241d542358fe874112030fcaa5eba0b799128b81cd,
  0x66ef32251702447363044906876849ca5796c764e08611314a61bf63cb0410e49e9421321483a330374abc3f3d5134d41661dece41d0003ab2b8260002ca6c40a1b996e2f52311837b2cc651075507e033a358fe87432822,
  0x15e754e383c84a416630ab8530a1f49de3bafba289f03b70fc158003866606e9571387ba1f9a31d25899c0ab001146279ce138000b29b10286e65b8bd48c460decb319441d541f80ce8d63fa1d0ca0890187e552015eba0b,
  0xaf31eb9b12cb128b81222505d0264a193c8720827f30c4ddb68ab0010a6141dd07400002bcc7aef8ce6c4a7d6050dccb717a41d2311837b2cc652a83f019d1ac7f43a194112030fd026304493625941583a86cf59edbde,
  0x1272290d40009e5450ce000570fd0c40000ac02bcc7ae6c4b2c4a2e0488e68143732dc5ea462306f6598ca20eaa0fc06746b1fd0e86504480c3f2a98c11241a42985076847177256f6cef1dd639144434c32b87e857800,
  0x3f019d1ac7f43a194112030fcaa4c21366dc2ac000340286e65ba462306f6598ca3f019d1ac7f43a2f43282240641d5407e19c014e6c4a8c1125f1bd7056384ce95c18885c4e43f1bf294ea0d415e2ac158007acf6cf70df,
  0x15ef8a1f1a31d2588779981ba55d9c0af00076a2509c7d8fade9c2a3b277ceeb6f8a0718e73f43d8728f2c441de000159b12ca016251702446049ab6e15e000159b12ca01625170244050dccb717a9188c1bd96632883aa8,
  0x57e8d10f84e21422455b371fe385ce072616c985a8dd0000d00a1b996e9188c1bd966328fc06746b1fd0e8bd0ca089019075501f8671b12ca01625170244aa50f0208c1124499312fac74430894352d95f8b44a42cc55bf0,
  0x2152d95f84e1688d12921f1663d9b886f1023745c1437381c9858a416a200270000286e65ba462306f4fc06746b1fd0e8bd9663283282240628802c4a0680ace6bd6134488d89075501f9549842ca5c09b31e10c8a90f21a,
  0x781e81e0001407c8512341ecc505780000b1284e02b362594b812239afb00a1b996e2f52311837b2cc651075507e033a358fe874328224061f9548a243c081154608920d057bd67b637c4d18426c7bc5031e7ce21844a1a,
  0x34470c621607bf0dd9d892222c88e31c77f900cec9db797020f80991dac486e800894f70e709c8a032ce90af7e0248ee9de86f0a8ea0af000050dccb717a41d2311837b2cc652a83f019d1ac7f43a194112030fd0241a21a,
  0x286e65b8bd48c460de9f80ce8a90f21d46b2cc6547f0ca08901834078afd1a0b420eaa03f10a4ef2d8d896500b128b81227d62899531d66e2a488bdf86e648e39e6690c38698d30008d0e6bec7d62885c1432fa5ec578f4,
  0x286e65ba462306f6598ca3f019d1ac7f43a2f43282240641d5407e19c01625460892310ea09c09cf70e7450196749f81dd3bd0a87080048c4600a1b996e6f4fc0678fe8745ecb31941941120346a0d0698931250dc69800,
  0x8fe874328224061f9548341a6f584d18426cc78698001c20510ea1e48c460dccb737a7e05e867966328328200792da3f83457e2d1291075508d4112030fc4293b8ce00b128912a94540c62f11b8c1124d88dd1a634c00034,
  0x58000159b12ca016251702447340a1b996e2f52311837b2cc651075507e033a358fe874328224061f954bd67b70d8c21361964b8bd36e1ba000159b12ca016251702447340a1b996e2f52311837b2cc651075507e033a35,
  0x19441d541f80ce8d63fa1d0ca0890187e5526101a09a1c23745122a43c0f15fa3400b1286988643e0825b0b44a42cc852772ca5c0913eb7d80e055b37152445ee3df86e32ce7192125141a432d14830c5a9db5ecd604002c,
  0x4a42cc83aa80fc4293b82b19c6c4b2970244fb1f5aa90631788dc60892268c21360582e0a197d2f65c9ee3df86e2bc429921243d0d1160676444cb32334a7c1d637116a2058582c0000acdc9363620525b8bd48c460decb3,
  0x792d95f8b44a46c4b297024441d542350fcaa5150318bc2e0be97b2e50dc57b6c3b270c95c2a100000708dd0286e65ba462306f4fc06746b1fd0e8bd966328328224062891521e0680f15fa3400b1286988643e0825b0b4,
  0x1120b1f80e11ba8781003c96cafc5a252362594b812220eaa11a87e5528a84036e66e2a492c376d8798ec97715f0a8e188000001625246230050dccb737a7e033c7f43a2f6598ca0ca089018341a6224163f01c23750f020,
  0x9c76e1f18126a200160001c23740a21d43c9188c1b996e6f4fc0bd0cf2cc650650400f25b47f068afc5a25200a08901a3545413a1b9e61c82bc2700000b129231180286e65b9bd3f019e3fa1d17b2cc6506504480c1a0d3,
  0x230050dccb737a7e033c7f43a2f6598ca0ca0890188e638f210f0200792d95f8b44a48d483aa80fc339f5bec071025154608923d0621db1baf6252bdc86e214490e43b2fe4378816b4c2c140a459c0a00002b362594163e2,
  0x20e6f4fc4b30ce3291aaa80ca088102030fcaa402c4a39a0ac1e4b657e2d1290b3059095e8bd02505d01409c070f70ed3d67b637cc21363badcc0280039c77a280380000b2129b12ca015e89748945c09112839af401a246,
  0xf318a31a2a9851923282f0011281cc257a20f63e086114b601600092207d2d1179852415dc8e0db23e3e02b000af402a1b96a0bc1400000a86c5e8b215c974652bd96a0bc0a00048c0501a11843a87a3f9653626e65b8bd,
  0x437308378658f295a3d47b1520012d01f572ae0348a40010944308a5b0200004768ef1e03780000a9c5390141682cd2b86500005002cab4368750f47f8567ecfa8b43ec95c1e0b39849c4270004b41a15cab80400f000460,
  0x52a9141010753e3280042b43c8745e94648aa4c112750620cd622c28aa3280021e43a0300525d4540cc33a7553e08062000519094ac1516042bc0001f048aec5700009c05002a541688a0072980600d5338ab00005002cab,
  0x52a96410022278af0fd86d0bca04a30584543100025d17a519228220cf29d3aa3e47a334670ce0011a2348598d51ad27a590620cd418d3000f46252381002000020f8568790ec608c719232cc24243106525d4540cc33858,
  0x4c32b0611494109f42c8dd0001a036abb1a6000188335063380020f8567f10f21d1888e01e4c24243293a831066a0c620000400895d2bc0d03280020f8567f23fa1e43b1806546357f19232c6698519d39a1218834c67033,
  0x4c20280020f8567f23fa1e43a8e10003c98494139a121943394a80c014989558dd5651c5308e14102f92b2551662f80007a0b2a147080041f0ad0f1fc43a8e01e4c24243286729501898939c7f4003103406d55e1e93413c,
  0x4e6848050580402f52282252a0c419ac4584a262a80a000975150330cea552c82020ca001000028c1611505800083e158be8c118e32465984849398c48fe8790e80c0148a9312ab0ce1614fa7628e8214996b40ea046111c,
  0x1094621c51040dc6abfb1143781eac518800212c4a7a20e4430d91143781eac9188000832051802c103a224f22f80025b52e4705e8004ae9447c03100002935cd4060711618200008750f20f8563105f4608c719232cc2,
  0x59e3f97101266c43c8825a1a4000e2c023cb02a0ba0486a564f344d3cf036131c71e8000480e2082d34790007e1004ed0ef000c84ec43e3823a4000d506e208228961d4b1c6e80083105ce9c0582679467000114379628ca,
  0x7aa3fc0000a16491504a734ae9342ca76522a4a5385e2122c07c22f4507eca5c7e9289712f80c06128cfca840fa3f80000a082240e2c1882e0dc410b248a825398f24ac955240f81ca2cc2cca758c9c9499062a49bc518d2,
  0x20a0007c4a7291250061f438b05cb8c182a4418b58b33a6812681b345f2ec3fcc00612b52d86a0daaf4612b853c3fdfb95a391130c29c2350e79d310221ad748100038b0620b9d3408768779d57ecfea149e5941134f51e4,
  0x4b61fc690004d69a8681020003e2539489289cc8326f2d62cc812680603415ea5b4ee3087fa5a03eae14f1ac1fe0002089038b0620b9d37ec769083f17ee72082b218910fa1ebd83e071dea3c93ae41c000371041144b2d6,
  0x28c90d0382451e84c2c8214529d404c7e4580c9520302200025ea6221a002300588c441c0025c4d030819a5b4507d03e0ff0002c8792564aa9cc5990238a41cad0f84129146924894e165499061fe9652fcd006630917cbb,
  0x4985188814a4b684c059100000292e035048084d611a578a792d91b01a9cc86946426850831130000285924c28c44521a0704888631460470440a525f53a46888000486029038240120391603006aa90888004a60285924c,
  0x9289895098d52e96d10917570ae4d61150000d43f9f5222000050b249881d21824222454109ac2267e55e2b94be1ae4e9104544400000a40e4452e0354860915c29d221251312a131a45d2da2122a000052072229701a8b2
]
private def chunks0RL_2 : List Nat := [
  0x4d84a00009608a4889100038af70659ce963100928001201056c92200073465c377b67988f8001140f46f0ca8940e4430d9592328000371aa208650ca0010da1acae8510a4ec91a0005253f27557e17805a230104600000a,
  0xb29d8958008fe0290400509cafc2ca1b0bc19546292208138000862504890421d43d1fc052bf0b20f00286551886e61128000714e68cb24af6cecc2995f2c09280010c2409121d43c0281e00502886e15cc20ca9586c8e2,
  0x45e4ac0004e16495c7c12b26286cfc0054deac52a03148846c2c8585180c40004e16495c7c12b25ca302ca44492a400f96b4b4855168ae04845d3b86506a9709880020851832a739282cc60a6125c000270b241291526ca7,
  0x2391d55c8a90de0012201f23a9692186f212a423a4750de0001884e2204c52224903e5ad2d29028c98886809558a724a935000afc2c90d51851898800062138592574367e002a6f4e088558910160951222510bc4ad5291b,
  0x9c2c8378fe4980152506f0004ac1884e16495c83c708e51cc379102624d52201f2385194828f2d61bc002731602ca4a26221a8a92e8bf0128292ca9c9a04700004e1640c52b0054e51ed38c7a8f21bc2c90a51890e3a11d,
  0x910ae0a64890cea762da230de000594c203cae2300223fc29035a224463e02700009c2c81892b0de3f8824c24129152624d4b41780fa2357046c358223f20c40006f256139464620b31812201f0569690011715c3f800031,
  0x889140e73dc3d87948e8002f26f096934380601b011c0000c46542495f2c258c808990f8f59100000c46c83910c7160827f08e26c782cc1fc00059245412165242924ec17a5384e90286cfc48200b20d37a219090e08da28,
  0x4aa9589729051e5ad0a82b4f05285722e056001462482084ac00494182ab004a984b80ac5a22805600018c253a90a4ed91d8948101b8d5104782101c87ee7b0ef45013c1207aac823a000edc253a87147f09c39a7801d3db,
  0x8c118a31cc28c9194158001644ad2b2551f00c42c82b41291549ca722e5ad2d01f4f0ae55c0d03589dc158001649552b12e8c4a3d484602105ad0a82b0600d5032774f645c96abc29408d131ff0b40ac004bd5424b4000b2,
  0x25a86c02a6f4428395a2b14e1206414833f02c8971469090e03cc889484c53f06f1c28bc970004360153826f20c9d949859262001460594fca408312e00086c02a2141cac65ea9853a0d48a92d000ae55c11925600015a38,
  0x90520c1803557a96e1c00e5188a42c93151e4c4001f843601537a70014ac4958b248a19d04a2141d290180354b60391493525c4c48dca745e2c12aa2291331a4548c9164d4000050142c91023e47b2266348a91922c9a800,
  0x4b8995414bd8708c4062133e84185824b26c0010d9359107e002a6f4e00295892b16491433a094428395a48190520c98a784b89940480e4590e11425b5181651fa3014498d5903319a7d0988004364d64400544283805481,
  0x14ac495a2141c2ca40c829067e104a450ce4d64413147c8f49b03006aaf52dc3801c8a53ca770d8a780698d428a74830224264c4001f843601537a70014ac4958b248a19c98a3e47a28a6313591082510a0e90320a41a78,
  0x600d55ea5b0f2038fba3e47a128a30585424b53184a0002890d8054428380525b01c4c537ab421a1281980b428a542e9134ee1280013143601510a0e014ac53826f4267d0841061604352114a232a748680043601537a70,
  0x3f003a5ea284b65181ac935189e03c85947e8c03f10856684c8c832564174001314360140526f4428395a0b23f01292e26501203a5e879466518fba3d1448c4a500c426128001314360140526f4428395a2705624ac591f8,
  0x4ee1b411a9e01a0000698d3fe8985100d0004208324f4e60142e8000952442c0004367e00280a4de9c110ab141c4c42505d452a60970352264652da77578a78a591b01a1610a04a00012898a1b00a02937a2141cad158a70,
  0x2946364a10d00012806c628c08e14647f1648992f85c44619486cb20b28f05211715c2ac5580009518a302388fe2c82d23c4440c45a4ad06aa9c8680009518a302385191fe3e05951ea40b585d01b250a52264b21683e1ff,
  0x21a45d278654b288c3d87d9a80340004a8c51811c28c8fe2c8068ab51e84c2c80b4520d11da3c1484348ba4f0ca9651187b0fb350058008fe2b95e29d0d24340004a8c51811c28c8fe434559080ba93d480050b28a455800,
  0x1641945a11715c950558002941711b87c000a3d4814a2912501a00009402e31460470a323f8b201a0c42ca8f5205ac2ea264be9642e05a4440d05a4ad4501f00680044731121a9d0d40d00004a8fe2c9148348f88ed1e0a4,
  0x951fc0590428c41e4a2624551c002c7249e9c639c748ea2a52d01f530a855cab806a1ac5ea2631a02c0004a8fe2c9464628c08e00580d06816514c7c4768f1140a42141f1098ab44690c120215309d65187d0160002547f,
  0x720d41f80038a0dc6a94e82eb74ac4253a8f35f91c77d2b983e00008a3a97505d000a31f5c4a2a22bd709d42b0fa5e6bf25d671c1a8008fe0c01aaa40680002500b97a51a31460470a323fa3b0b2a3d480340ba89806800,
  0x15e0023f83f38a0e46c9517d6735e8bcc796750230ee79afc9719c72c6bbe1e9f00f80020bc1889474e60bf007e0014647f07e2b81e8de0f91286c8350720d400425852750570005181f01a835000a323f8e007e1f2250d9,
  0x7c60e4a88462c6c183e000983091e61e83d71301f0008fe2c859a555180d43e10d894f441c9d415f0a81f0350007141b8d529d305f8c3e08a3a8b1adf21a00002beb894f446c9d479afca151b038e77c952eb5f03188f376,
  0x5386a83738a720f5c4b804564710412bab788680082f060e9c0682704a029e515e0002547f1642cd2a87c8c51811c28c0b20162f8352380d40028c8fef899087c38a0dc6a94e814118771635be1f0003217c4a323fc4a,
  0x5463f8393b6394f28433d8b88e715d8604b4001c582f060e992a21a7607795a21a000e2c1783074d021e73b7121fb444390fdcf61de254001021e738a76c869ec89a56489c8686f0588680029c3541b8e20825756f113,
  0x3ce73a224302747c82493686e798211305f8124000e20825757113600011c781675c84d40044a2a23641c9cd7acf6e1b0cb1c4104aeae2262000edc7f1642cd2a90d8942706c92d7b90dce71e60844c22813a3e41257e12e,
  0x84c43489c023b0118772df5d2b2c2a0540010d61b1e621a0023f8b2166955f593136071c210e50864d976c353cc1080000586e798211305dabe46391e6f21080047f1642cd2a9db21b1281c8d92a22709892e8904d6081ec,
  0x8c3b96fae92c67c21e83500100dec47f06c0e60bc4a38e354a742621a44e011d808c3b96fae92c67c21e85400100dec47f1640143da691669566a4613ee0cd1d054894108a884200100dec47f38a0dc6a94e82f060e3887,
  0x8be4208ba415781a4210000951fc0480e06918a302385188b53c0594788ea3e22897a2c92f25900a8b03dc619a89a5599f74482cc5e8334aa3350985a4281f01a8497b100c2a0421b23460bc4a38e0dca742621a44e011d8,
  0x8517c1aa688de5294ba1306402c0004a8fe02c074bd28d18a302385188b4048344f01663e228478034592234581723090a426ac9218210420002547f01a02e5e9468c51811c28c45a024070344f01651e0a48f88a0588ab,
  0x9402c0690420f1c2394738e91d51c2008f80c4a32780d034d2d0a901497004aac185254108000951890ac604011f02f28f5205ac068000951fc0580901c8b65e94691d249464628c08e0068344f01663e23c450290108ab,
  0x4011f018946042afc3280a4b8024612ac0420002500b01a41083a384011f0189464ba1e83fc090640cd08a0a168029310095583081a80009402c0690406401527a660640002500b01a5188200a4c525004aac54463419000,
  0x920020bbd884c71c210000626b0868f286e7987199e68e0d40000b48a8264b28e064000058b248a825154944baab26818d5440840004a0160348214620e975152384011f01087a06a0c8ff07d0160002500b01a41083a38,
  0x3b64a8654c17ee0fcad42a802720ecc410f50ca189cf0f8000410311aa0dc240f513cb203d000093129020350a900c579e70b800024c4a1040c46a83783105cc8bdd38ef64e7c4f8a21207a89e5901500044a062c86050dd,
  0x6870c8b5019001129021e0062310ea3f882ef34e388798232a63be91baf261f9f010e0020bc183a712818c3e802fc06ea1080421c0044a408780188c43a8fe20b87c84cf34e387c0000c4621d4894810f004982f060e991d,
  0x8543c8eebdc8a07384f0000160c45925618891504c178311286d1d33288106a8490b86f0bc9e03a8fe0b887c33ee901308723a600ed92a194ed260bf17ee0fcad01934d004e41cc3aebc0f344b882f24740e72d01e8e3b54,
  0x83a3c9ee1ce220258228ea5962a4000fe3c00c46c83910c7144f11d1523284f000470c85f189608ab6855800062310ea3cc8480f8f5b2189011c4d8f05982a4000311887506a0fe43927a509c539af89e591d3b632a5709c,
  0x5962c4004037d6f60e3bec06246a0d3e98403c9fa3d73927a2268a9000715f63eb1fc0c46c83910c310f01d47f0279e69c7152fa6103f43931342389b1e0b304f00013c0c4621d41fc7806a21c93d2846c83910c714654ae,
  0x48a2a4e11ca30afd1f499a3705cdcfba87786b80d1142183e5afb841f6068000311883507f21c93d2846c83910c714549c3162739ee4451e50d8239e58982a40003108e26c782cc08e00018c308a03c865bd787c258228ea,
  0x1e4344000311883507f21c93d284e2beb1b20e4432bd7b05bc0d0ca95d2bde60f2960f721b9ce9622c4df97f3863462644b8487acf242f0340015e9c230aef46880001612a019c57d6f60e38fe072218188c44b0a515e8b2,
  0x1c23093ba934ac16c62205508064e28860723647f3eb7d86405589e06a068f39c03b6f74688473d9134e71c9861140791d21970de00bf03c80e20942484271cdc19a7ff358d30190003f8f389e38a0c640448896738acbdc,
  0x2c5925613c738e29cd7d63f92603148a76cd1bdd1390c2281921e45a8508cb6943a0733176861542a80009402c59030012a500f80e8e20c95118d546af406a6e3e726922c97256ae64c9f90d26b11c2003fe8881887f,
  0x1ac16c4f01a3ce3442a81a00002ce2beb164915ec01a324068000b24ac0c4e28860723642d89e1883507f21c93d284238557b87b0790a995c154003e2642f8c4d0451d4b2c2d800016715f58b24ac9144f0557b0068c9055,
  0x37e688bfbab0aa00005849164914e08870f400018bf719512862055806108868f28047621b8dd3cd06a671c30aa002252040920c4f39db2547b2269590f43ca284860aa000058b24989e511256062714430391b23f9f5bec,
  0x1449e4fa24c1800640000b1640254a01f01d1c4192a201aaf4188c24acafcfaa4c5265245f2055087e43501a8941250207a0aa152018af3ce0680000b8941e82a9c84080c45924521a3ca011d886e7acf344c99c708c29a8,
  0x3e9cd5e8b248a824070190413400d2bf3ea931222934f25aca5a2240aa8e2e02000030818a5747c8f47c0a23e8068000090602c95118d5460656191119e3412b81900002c048305446354a01f01d1c4590320320691923e,
  0xa900c579e70a8000250680491b90046d8c11b231c6a8c91a63346719e0013aaaf29007d4f0be00002d258a20da1a91129e0fa5213a8320008a12d87f042000050300120815207f222341198310400000580a06002410a94,
  0x3861e88d44c8963c9ebc373d67921785500002c2a0fe1882c9228553861e854c241941540017f3446fce1185350eac3d0000163106a0541fc8724f4a11b20e4431c5164914589ce7b9114794a02341540044a0921e82aa04,
  0x16154620d40a83f90e49e9427145924594079c8d3e2642f8c792187b82a40000b1883502a0fe43927a508d9072218e28b248a154589ce7b83ca5711a1532802a800016150430391b2154238c41a83f90e49e94271459245,
  0xa8715f5a571b20e4430c448af74c90a91a6660b9bad1b43ca1b43039d114239e589838c001c539af71eb9ce071141e59ef1b40004e0b24ae954620d41fc8724f4a11b20e4431c52343c9ee1ce8831402383a84832869800,
  0x38a2181c8d903efadf60e74fc5b84f0551c676c190000162c81924b4ae9555ea454cc2f835a3e4441645205a51e33d4f05438a2181c8d97d6fb0b70e713c154719db17c000592574aac85f189608a3a9658e700002c59255,
  0xb6ae04f1db0aa2f80000b0631286c83910c2c922a091ce278ed8554b407d4712b4447e45207b00002c102624e6028182bd1640849e0b34be7e52aa5749634084ac3548a5c5ea920642f83ea3e4441645207b0b415158296,
  0x371358698000169d8b585952638c0000b0142c922a094b407c95ab957097cd60c04ef29ca48cf00002d61abd1649150487b1823e0599f494e9d82ca932d61693b8be3f68bd0307953c7fc118be0000c6250d90722183686a,
  0x13c15471a771cea781206d3f62f8000ab0b61e5178790006b07c09c38a734188d90722184f0d108e7b0e74308a03c8d59f21ec32e1bbd63cc680723511ce000058310a83641c88638a310592451ce2782a8a938068c69998,
  0x3c24100004a13873a184501203d850b1517031c5436064a49878000138714e69ac1f0f721b9ce8a06acf90f6196f58f31a01c8d44738000481b4fd82400002d6183157a2c922a090a8714430391b22f8698c11f02ce53879,
  0x1303998684000012873bdd13871443039156fb1f59ac1f00c4590f03d841083c3586c434729a012679587aca89071c2009b698b716610c159158560003583e0f0be889079cf28f38970cce49a93567c87b35320e00218480,
  0x380600d19c17ba5bc738ac106100f61ce860104482ca1702a18cc3923c1000000b0600c4682c30fa2c922a091f129c71a771ceaf4e28860722ace009c7d8facd610420f0d61b10d1ca680499e559512015040136f196e2cc,
  0x86c436180e5340d30c7193766e4499898000714e683910c0c4208905943946fc3d87e4884d800138714e683910c0c4e7430082241650e57ac37cc409800002c251c510c0e455beb062340592454123e2538e34ee0c161abd,
  0x16129f5a937d853c7305f216421b5baa24c458909aa36ede9ba1ae214000250bc2668099db190a4420003b37224cc7300031c64dd9b912662b00000b38a9804e3eb5262c922a091f129df614f3580c473c0338e2604dc35,
  0x128740c81722a9dc3607526b87e92432e808998fa2acad9cd9aa1f2de89080009424d651cd61a451e61da0762b9e5afd1141907dad26964304500013425a1f1140010f61f896226001eb0df87b0fc7709a08ab2c88000,
  0x4ee1654985a3fe08cfd82c7d6fb0a78860722ace69ac0484192fcad4e40c161a6257a1013016f1306f0ce9793a8009f9110242228728a8762da08584000002df59d47e471c5924541329c7188a7aeec48a18f61ad304888a,
  0x1c69dcd60b3048165499064be980b788a1ca37dbfc3d87e2988611e1f248a0040b6aee721b1c7360578cebc41140000584a1502e0e280a16491473b6833a42dd888a00002c2509c38a029398b3062340592454123e2538e3,
  0x70c40091000016128188db0140e4592454123e2538e34ee2cc2ca9395a2e0638a81b8228e0180346706643601ce658551001cace1bfc362a63e420b051140000584a1502e0188db138714e6beb0140e4430b248a8247c4a7,
  0x2c250f923cfac1183057a2c922b191064c03b1126cac90a21130c8c1c0b8640004798c85f0b22c83b0b9288c4dc81140ec000182bd164489d90c80ecc4c3b000380600d19222600021ac363404b80004a2184787cb65,
  0x3b64d40004a1f6439c21220011285e0d86d63600039360868c0b01787a05c0000b094fac2ca937d853c71a770460c1618b248a67487bdd2de4b8208908722987c864286c14d017b809000e3bff3e059077b0473af3016876,
  0x12a314638c84e80000b0940285924522e955398b32048247c4a74904e46125c26e0c15e93900096d140d08f89e02c9390001280580a1649148ba738940e5f5a624522182c8ab5264192f96f26a704ea3cd26e001eebd8,
  0x3e92b4182c38942181cabd11439c3b34270a5581501702e000250ad1b036000135382751e688000002a2503984af441e8800588a5140c2058000058b248a8252a8f894e9212d01f572ae0d60223e909c2c8e34f09dc6813b,
  0x1292e0d04eefad149462885588036a404cec8a12e63418841b2428c0000584a4b83400503057a2c9a08c81722a9ceb6a1dc5180000b4e62cd1480a164915048f894e38d3ba5c0423041229e0467ed310595264192f80c,
  0x4aa8a415a73166970682454123e2538e34ee0846082453c4ee344678cc4ea300595269888325f0187d02d1ff0467ecd624e218478182bd058b0c9b8d88940e4430ab1012b46d8c51f205cd11db28c2e0638a86d0e7072946,
  0x2740853ba5f8c03041200c1560b09ba9e3e8200d605a49c7fc119fb28c50ca98fd6d04c06308a0c824c484360c80002500b4b83400503057a2c8bf9c36cc4988b365172511a00b718cd91cd0e018c0000584a0142c852a56,
  0x53c168119ff0b0000180d0586af4590554aa3e0598210483054f1ac1309384c0000161287c91e45216549c4a10c0281cbec7d6970182bd164915048a518a9592ac682760ac680db1f119d39a6258729e330b31c6418a7cad,
  0x16491504a552760ac7c0584e698a538981c69dc4c00017050d9f8c60002181c8f21fc346181e708e73a228a500026e1689b0001600584a0142c9229174c49ce482934b80c114a0991c03547c8f40c38c832774be030a41f9,
  0x1d426c4d8007b0fae019c787d0f4f811f7fe2c40008607225822acb13600114c4a10c0281c8b2130958589ce7b83ca1689608a3a9658980011284e22910c0281c898162739ee09b12c114752cb1300000584a4b83411480a,
  0x52a33c002734b80c0190be19e2f80004a0162c922a094ac956342482760ac7c4670b219539ca78cca4c598e320c4e8810ff8c034010a77184304122624bea78061ac3f293820040001128620fe1a870d0e49e942468790b1,
  0xd28881abec1ac640e69ac0deaf48140313071e1fbff3483acf834a2040002509e1fc2181c831188344529803ce7009a0471b5090dc1272e6d7881000016128592454c445d2d01f5704548da5f1fe00005a454120cc1100c,
  0x48a826539174b407c27031188350e283910c3f82da1c13d27a509023b626ce1bd72343c82700009402ce2beb4b84447f8b248a45d2d01f57046d2f83110c9307183058633d09a0994e1381c85b13c4d4b7a8e57207a301fe,
  0x2343c84d8000161285924c1c6970181115863fc67a1348a82653abd06245c0f25a8c007cff2b9570a3834a222043642704e00002c250b248a45d2d01f570ae42485c23821c8100009402c5924c1c6970181115863fc67a13,
  0x1c21aa5f85b03e2789aa9e3245bc1a9db1a2294f38471b5136121c92e7085d699a06a000059c57d62c92299241293071ca706afb06b1cd06300ce3bff1362621f9a41d67c1a50350000c4620d41fc8724f4a138a26ce1bd7,
  0x4ea2fd4b07d17a88c8c0a20f60d40029903e1ec0000b0949b8f9c9a16433d22a090f634e4ba5a93207cff28e148888350000162c93125c060445618cf48a825260e394e715f63eb1fc2181ca730623105825f3f22fc35a23,
  0x8ca9689d01f8c0ae14712b5727f92f8693288882e1793a81f04391d3c0fe0cf92a1945c4ad3b50b80013125c0600c4590d017cb0c6787b00002ce2a624e6970182bd16491504a4c22238d61ca719e84c350b006a97cfcc5d
]
private def chunks0RL_3 : List Nat := [
  0x52e3413c0590dea3027000016128188b248a8252e03522e1392d0d003eae15c91b35897d3ba971c6302538350000c43d85c1b20d41a8000162c93125c0601ec88ac319e91504a4c1c729d39abd0623120bc188941242a204,
  0x1800005809164914188c25581393985c0d29ad3c0cf03e8b52d29b01a1b4122002782cc339f94448e83525501a0002a06a38a1a8000301a0a9034800016165492910bc4251405c000128058311649148ba5a03eae15c9ac,
  0x34000058b248a1951800d8c019c9d465034001148098f88000703445117c0680009402c048b248a82406a3844b1823113a03d19539c8d0ce8811f23d1448c4060200347e4fa13c8b496d258cd0fc4193a91956607c36a9b,
  0x682c92281a05645e32a5a27407e302380621386129806a0c06800516899c158000161280d21d43c0280a1fd0ca9141e1170680002500b0347f215a010281963024503c0680000b0942c92281a22f1952d13a03f18213a3b,
  0x586af5311a237e5fdd110b0bed64569161f4808351432e4e59ab1b40d40001a01a0561940625c772da18c8740d40001a01a0561940625c060af5311bc2f2d5c34800068068158650191949d4604700c41a93b09c0000584a,
  0x584e4108c153c6b12727221617c6c3422663e9acb6b6361e037800016129f58341649150481a056194060354aa3e253a480b2a4df614f4e62cd2e0311a038d3b82409d1a233c66275180161390423054f1ac49c16139030,
  0x462286dbeb7d853c9ca0020c97c2c1792865c8738640ec1bdc1b333681d0150a36acb4c9206f00002c2502b0ca0d00d00c4b80c46804e1640d5240590b050d311790d49cd2a8b348a8247c4a71c69dc124688cf1989d460,
  0xb039da1076266559d7b8d32e1ec0000b094068158650680312e03057a9cd310311a0b0c270b206a955240b34e408460a454123e2538e34ee0914f1ac49c0e4e2c688cf1989d46010c2ac3504018a0b0679f40b2a4c2d1ff,
  0x7061ec0000b0340ac32834018970182bd4e6988188d0586138590354aa92059a7204230522a091f129c71a77048a78d624e072716344678cc4ea300861561006282c19e7d02ca930b47fc1188a1b6fadf614f2728008325f,
  0x94e38d3b82409d1a233c662751801613910c0e5240590b09c8182c31b01ec7e8696d0d5c32074054b4c348000161bce286a7d60d059245412068158650180d52a8f894e9202ca937d853d2e0300623416184e57a1ecde19d,
  0x4aa2cd2e0311a0915048f894e38d3b8240584e53103058633cfa2480b2a4c2d1ff0423054f0234006b1271064be161390767401d0152d30f60000584a0de068188340561940603538a1a82027316495459a5c1a0915048f8,
  0x23c28c3e0760f6ccc7e86900002c158650340d1398b20180d52a8b34b80c4682454123e2538e34ee090274688cf1989d46038a0b09c821182a79d88e733a1f00000b0d40681a04e056194060358d119e3313a8c02ad398b2,
  0x941bc0d02b0ca0d00625c060af539a620623416184e1640d52aa481669c8108c148a8247c4a71c69dc1229e3589381c9c58d119e3313a8c02185586a080314160cf3e81654985a3fe08c450db7d6fb0a7a0020c97c2c069,
  0x4c40c1618cf3e8168ff821182a7811a003589388325f0b09c83b07c1fad5d8c8740f80000584a0561941a01a018970188d009c2c81aa480b2160182c357a1ecde1b46844cc7d15628ad65ca9b70f8001d238527e1ec0000b,
  0x7d60b09c8ab1006c03504018a36c4506f0d26388585f0f8da0738fd21e6f03d87c00002c2501a0620ac328340189cc590354aa2cd2e0d048a8247c4a71c69dc1204e8d119e3313a8c00b09c8d80d4fad24059526fb0a78ab,
  0xca0312e074054b3c3f0000943f487b940fa0000584a0682c80d02b0ca0301aa551f0970188d048a826538e34ee9cc598211820914f1ac49c13a344678cc4ea30262060b0c679f44901654985a3fe08c2c27257a7141c886,
  0x53c6b1272480b2a4c8325f4e40c16184e57a988f01c23501e8c29e7806108b89b321ae9809060218d74964398050dcec1e699c2600001a8942081a03709c0ac3280c06b1a233c6627518190c0a12c1156b8870000d00d02b,
  0x4901654985a3fe38d3ba731660846082453c08d001064beaf4578422e26cc48b24154c4c5c0c76b624400073122dfc4880001612843c4a40905c1a0b20340ac3280c06a9547c25c06234122a0994e38d3ba7316608460824,
  0x423041229e0468008a41720c97d5e8913785e44d89100105e0c1d382704a061eb15a000b89b36b626c0000b09426043c1783074c270340340ac3280c06b1a233c66275180592624b80c0188d058633d2a8f83e891504ca7,
  0x4aa3e12e0311a091504ca71c69dd398b30423041229e3589382719d25c1880aacf1360000589815a06827034056194060358d119e3313a8c02c93125c0600c4682c319e9547c1f448a82653a480b2a4c2d1ff1c69dd398b3,
  0x4c49cc592454120d52a8f894e9202ca9320c97cb8c4a105060a90e34ee2cc108c1048a78d624e09c1613909123c4305309b1602e0a1b361220001a44a06e06815865018e91da87e1600000581a1040d01b8b205619406035,
  0x8cf1989d4604c40c1618cf4aa3e0fa24541329d4985a3fe38d3ba731660846082453c08d0011482f060a944a57a1f5c28743780a9899051dd0f83e8002182999b0b400002e0b8340340ac3280c4b80c0188d0586260569b3,
  0x17cee98f0c82244025d073000510bf39b6ba6f85f0000171280d0310561941a04221a7986943717a0020b9b3894810de1ba084d74399782fcca0398000161282710f0561941a01a018970188d01640d5240590b03f454468,
  0xca0301aa480b2a4e0ba454129547c4a7830548e984e8d119e3313a8c09892e030062341618cf3e8168ff8e34ee9cc598211820914f0234006b1271064be161392bd2282b4b89b31222a07e90f2582d03e8600e6e705e979,
  0x1de69d312480b2a4c8325f81a5c4768872a46b12704e8d119e3313a8c00c1618cf3e8168ff8230b0af5ce1bc18e0a9a0b05288045db01100105e0c1d31df1285e9da270fda269ea0fa0000584a13021e252040340d05902b,
  0x4b80c46804e1640d5240590b056c43a9382e91504a551f129e0c152060b0d5e9bc3746d89a84273271caa3c9122000058340340ac3280c4b80c4680b248a8241aa551f129c71a774e62cc108c1048a7a1fc0282f060e9bf1,
  0x682c8158650180d52a8f84b80c46824541329c71a774e62cc108c1048a78d624e490165499064be1382c272060b0d31073804fc61fc0d1de7c0b89b30fa044a18fd122dfc8f10c1362c0398000171290202b0ca0d00d00c,
  0xb2a4c8325f09c16139030586af53107c82f0622515240821c4c073382700d198015e5c4d9ba50c0431ae0aa2004ca5d07d2865e1cdb5d3741cc000340340ac3280c4b8dc1dd31d0e81f40000b0942600d44a10505e0c1d3,
  0x1820914f1ac49c4192f84e0b09c8182c357a988e09e738068cc00af2e2e943010c6b82a880132974e6c3e9ba2f0d743e0000161281a0b20340ac3280c06a9547c25c06234122a0994e38d3ba731660846082453c6b127248,
  0x53c08d001ac49c4192f8584e4af4de0c78061085e97121b004088ee228d05899442001883a0b4728c783007400002c2544a4080681a0b20561940603549016549c1748a8252a8f894f060a90874b80c4680e34ee9cc59821,
  0x526168ff8e34ee9cc598211820914f023400dc98f1140fa0000584a0f80681a0b20561940603549016549c1748a8252a8f894f060a91d310e13a344678cc4ea302624b80c0188d058633cfa05a3fe38d3ba7316608460824,
  0x4ee9cc598211820914f1ac49c4192f84e0b09c8182bd4c45c45e99d2f2e143010c6b64b05f3ba1901f4891009742440000b09c0d00d02b0ca0301ac688cf1989d4601649892e030062341618cf4aa3e0fa24541329d24059,
  0x20c97e0b8982e221c2c07d224401d738d27a1f40044a40900e069e015a2600044a4081f03a091807034f00ad0e80000584a0340d0592454120ac3280c06a9547c4a71c6970188d082f060e9a480b2a4ca939c0f912902087,
  0x94510b48b90561941a01a018988bc8b248a138cea5c060af489126974e21b09b71360000584a0682c80d02b0ca0301aa551f0970188d048a826538e34ee9cc598211820914f1ac49c6393910c0c0988bc84e33a9202ca93,
  0x1606827034056194060358d119e3313a8c02c93125c0600c4682c319e9547c1f448a82653a480b2a4c2d1ff1c69dd398b30423041229e0468008a19d10e6b1270584e41808607d28826d6a02d08ae221f43d34e1f40000b,
  0x160681a0b20561940603549016549c1748a8252a8f894f060a91d38949cc59a5c06234071a770480c16184e33a26d064017e0842013940fa1f40000b0561941a01a018988bc8b248a138cea5c060af4d11bf2feea84d800,
  0x600c4682c31648244c02706a9202ca9382e9152a8f894f060a91d310e38d3ba731660846082453c6b12704e8d119e3313a8c0988679f40b47fc11abd26a1085e9c735c43600b050820560139499c638d11bf3a0f0056800,
  0x380704ed8354aa3e104ca71c69dd398b30423041229e358939240590b09ca643bf7102e085956200d61a113d192e58580000160d00d02b0ca0312e03006234161abd1648244c02715a6f03e87d00002c1a01a0561940625c,
  0x82e91504a551f129e0c1523a71292e0311a038d3ba731660846082453c6b12704e8d119e3313a8c0988182c319e7d02d1ff0464b80ab051a46821b8be0001280582b0ca0d00d00c4c4600270b248a68d2e03057a0c4682c3,
  0x2751813125c0600c4682c319e7d02d1ff1c69dd398b30423041229e046af43a07d3b6704f392a7ba2bcd702717c2c05f82a60a348f295989a1f40044a8050dcec4ce3c87ae268bf00002c0d0341640ac3280c06a9202ca93,
  0x38279ce01a3254600578bf2e22c21b051082b3c8f36e63abe88006004ee18288000160681882b0ca0d0691e52b3134580000171290201a0682c8158650180d52405952705d22a094aa3e253c182a474c4387309d1a233c66,
  0x7b42f80000b0940ac328340340312e0311a0138590354901642c0fd28712841037408a4e0ba454129547c4a7830548e98871c69dd398b30423041229e35893a344678cc4ea30262060b0c679f40b47fc119064be9c95e9db,
  0x561941a01a018970188d009c2c81aa480b21607ec4a1040de0bc183a621d2a8f848a826538e34ee9cc598211820914f1ac49ca4d39262060b0c679f426a1085e9c721a148af40186f0b8209f01da69d6790b69235c518df,
  0x682c80d02b0ca0301aa551f0970188d048a826538e34ee9cc598211820914f1ac49c9202ca9320c97c270584e40c161abd4c505e0c44a3a61f4a18fd0a2260b88be3786744da0c802fc1083b56e04302880001612828898,
  0x14c0005730307a04dc60cd000769c642a3363080000b0940ac3281a0689cc5900c06a95459a5c06234122a091f129c71a7704813a344678cc4ea3002c27208460a9e358939240590b09c9d898e2161edb40fd0fa0000584a,
  0x19e7d02d1ff0469c9e23a40a45789f8a619a42c2fb190a4000668c219a0000581a0620d0158650180d52e0301a0b0d5e9bc1361006d8c5138714e688616498867a551f07d122a0994e9202ca930b49cc59b7f1be29889b31,
  0x9402c1586509c0d00d00c06b1a233c6627518018a73164954599c5058970682480b2160a98fd060af5619bc48a675311791361006287d072218558807d6751f91c71b68247c4a7526fb0a78e34ee0909c821182a78d624e,
  0x60af4188d05866f05924509c6753117906a26c200c50fa36e344678cc4ea302734aa2cc161d47d68247c4a749016549bec29e0e471a770423041229e358938679f40b47fc118584e43f4a9852218639adb7f27e33429000,
  0x526fb0a78e34ee0846082453c6b1270cf3e8168ff8230b06f0ce9791367500109c0803143e8520f66385314571c64cd5c500a4000e68a6184f6c6f9dd836298001cd15cbf41e8137182980000b0947141a01a0561940625c,
  0x49c13a344678cc4ea30262060b0c679f40b47fc11a7221e4b80ac396003e4320e55c41f40000b09c0d0592450340ac3280c4b80c0188d0586af53103938a0d6344678cc4ea300861569cd2a8b3058201f5a091f129d24059,
  0x526fb0a78e34ee0909c8582a6514a087d71c65cc4b8d758510668000f6f108697b008c0002000016128e2beb0682c922a090340ac3280c06a9547c4a749016549bec29e734430394b80c4680e34ee9cc598211820914f1ac,
  0x49016549bec29e734679f40b47fc71a770423041229e046e38d109c356071808d200002c1a0b24121392281a0561940625c0600c4682c357a9881c9c506b1a233c66275180430ab4e69545982c1001a412beb1f129d24059,
  0x53c08d000581a44ccab38d32e449d78b82e4ccda08a3172da9b11141dc4919242f1263480000b0682c90484e48a06815865018970180311a0b0d5ea620727141ac688cf1989d46010c2ad39a551660b04006904afac7c4a7,
  0x39c5fe180408721906900032e625d738b28834c0000b094715f58341649150481a056194060354aa3e253a480b2a4df614f07213a344678cc4ea300861569cc59a5c06234071a770480b09ca62060b0c679f40b47fc108c1,
  0x4a3488792e0c40561c91e0c8bd5650e51a40000584a19a715f58341649150481a056194060354aa3e253a480b2a4df614f07213a344678cc4ea300861569cc59a5c06234071a770480b09c8584e4988691431fa34c733af,
  0x1ac0002510f25c1880aacf1a60000584a09c0d0592450340ac3280c4b80c0188d0586af53103938a0d6344678cc4ea300861569cd2a8b3058200e68f841329c71a770423041229e358938679f44901654985a3fe08d39069,
  0x3e8168ff8234004192fa7218a36c32004368dedbe175116c60020000161381a01a0561940625c062340592454120d52a8f894e38d3ba731660846082453c6b1270d30fc35a1a90d86c391e234c18a3840003403424020acf,
  0x248011a610d1201056508b00002c270340340ac3280c4b80c4680b248a8241aa551f129c71a774e62cc108c1048a78d624e0a434c182c357a9881c9c58d119e3313a8c02185582c100fae019c749016549bec29e4e4e68cf,
  0x1a60000584a09c0d0592450340ac3280c4b80c0188d0586af5310510727141ac688cf1989d46010c2ad39a551660b0403eb0e614a019c71f0826538e34ee0846082453c6b1272480b2161390d231c42c0805f1a6384540fd,
  0x2c25034164824272450340ac3280c4b80c0188d0586af53103938a0d6344678cc4ea300861569cd2a8b3058200108c11f129c71a77048a787386a04a4e4d624e4901642c27221617c69ad02242a8804ba6d02e0a1b3a,
  0x56194060354aa3e253a480b2a4df614f4e62cd2e0311a038d3b82409d1a233c662751801613910c0e439a62060b0c679f40b47fc108c153c08d001ac49c1602908b7ae2c48a0451a6391d8b8f2861cc0012e0c40556c8e4,
  0x1660846082453c08d001ac49c4192f8584e4af4289c5072219f5bec0584e45594f0e676ce09c03466004e0401ce3c0628db0c8228f607620841c5643678624cf282a37703d69b812581440000b0a2715f58341649150481a,
  0x3b6700d1980138100738f018a36c321ec20841c5643586cf0c148933ca6ed69c0f7024b014800016128270340340ac3280c06b1a233c66275180592624b80c0188d058633d2a8f83e891504ca74901654985a3fe38d3ba73,
  0x68405ca801700002c251c57d60d059245412068158650180d52a8f894e9202ca937d853c1c84e8d119e3313a8c021855a73166970188d01c69dc1202c2720c0108c10a2a8d312c319e7d02d1ff53c08d001ac49c161392bd,
  0x561941a00c38a2c81aa551f09706824541329c71a774e62cc108c1048a78d624e4e442c274688cf1989d4600584e46c2480c836c6285f060b0d5ea6207221855880020639f60cf3e81654985a3fe16169ac61fa30c35430,
  0x49c9c8148d221663827030586af53103938b1a233c66275180430ab058201f5c0338e4e5f605154633cfa2480b2a4c2d1ff0468002c10d86d0b4498e56983146c017054f10d786a0df0c18a92112ac4c0b80009402c0d031,
  0x4ee0909cbec04230428aa353c6b1272480b2161390d22160402f8171201046b0a81fab29630d81861a98ab422663e9acb6b0f005c0000b0682c80d02b0ca0301aa551f0970188d048a826538e34ee9cc598211820914f1ac,
  0x584e53103058633cfa05a3fe08460a9e0468002c02902ef5c5891408a34dd8b8f28605c0000b0940a4270341649140d02b0ca0312e03006234161abd4c40e4e28358d119e3313a8c021855a734aa2cc160804123e2538e3,
  0x1860b80002913873a2806f8383bceec2a0de000c41ee0de0004e1c57b8368e742a8a032ceec1c052000059c57d60d059245412068158650180d52a8f894e9202ca937d853d398b34b80c4680e34ee090274688cf1989d460,
  0x4b80c0188d0586af41c9c506b1a233c66275180430ab4e69545982c100824013eb1f129d24059526fb0a78e34ee0909c821182a78d624e19e7d02d1ff0b09c8d58f63e4399a890b0be421d536b36e6a81712622c3e9ba2e0,
  0x6a9547c4a749016549bec29e9cc59a5c06234071a7704813a344678cc4ea3002c272734108c153c6b127262060b0c679f40b47fc118584e442c2f8d86323f5c2950404c040e01c00002c25034164914158650340313104e,
  0x94e9202ca937d853c71a770484e4e6821182145518cf3e8168ffa9e046800d624e0b09c80b9bc2f27044d9d4004270200c51b62281486f05d141ed8ac126070348a618654d9981700002c253eb0682c922a090340ac3280c,
  0x469c95e9c5072218e682c2722ac4001733a43c9706202ab4c8f064080b28350b804ada17a8e502a0000584e0682c92281a0561940625c0600c4682c357a9881c9c506b1a233c66275180430ab4e69545982c100fad048f8,
  0x1c69dc1229e0462f83a1b204c2b4ed92a3ce2fc578b086cc142081700002c25034164068158650180d52a8f84b80c46824541329c71a774e62cc108c1048a78d624e09d1a233c662751813103058633cfa2480b2a4c2d1ff,
  0x4185c600c3e7e0842013b522811409060218c1d6a10002a000058158948100d0341640ac3280c06a9202ca9382e91504a551f129e0c1523a621d2e0304e62cc108c10a2a8c274688cf1989d4604c40c4682c319e7d02d1ff,
  0x16128270340340ac3280c06b1a233c66275180592624b80c0188d058633d2a8f83e891504ca74901654985a3fe38d3ba731660846082453c08d001ac49c4192f8584e4af40ac17831128439d32a405cde19d2f27044d898,
  0x94f060a91d310f1280a84e8d119e3313a8c09892e030062341618cf3e8168ff8e34ee9cc598211820914f0234006b1271064be161392bd378674bc9c1136261060882e30061f3f0421009da91408a048863075a840009000,
  0x120105828270f8244088c73de4156345187a35c6f8170000481309817a098000128948104392a3ce3385802600004a2520410f00a031d899c2f4951e717e05c0000b0940681a0b20561940603549016549c1748a8252a8f8,
  0x2bec79c50b43380440000b0242f80d44a1040d01b8b20561940603549016549c1748a8252a8f894f060a91d309d1a233c662751813125c0600c4682c319e7d02d1ff1c69dd398b30423041229e046af40b82680b0da19c01,
  0x101381ac688cf1989d4604aa3e0fa20994e9202ca930b47fc71a774e62cc108c1048a7811a003589388325f0b09c95ec17831128439d32a4810090be02e688df9db1302b44417117a24408c0118e6e84d0ee682510ab100
]
private def chunks0RL_4 : List Nat := [
  0x4e69545982c1001a8129db19e3e0fa0157d620e53a480b2a4df614f1c69dc1213939a168ff821182a78118584e50da17bdb19624020b002863f58cc3923c0480000b0940d05902b0ca068062624b80c0188d058633d22815,
  0x4e69545982c100facedc0338e8243502519e3e0fa01510729c71a770484e404021182a78d624e4e4478863681c205c0000b0940d05920909c9140d02b0ca0312e03006234161abd4c40441c9c506b1a233c66275180430ab,
  0x1660b04008341329c71a770484e4042930b47fc108c153c08d001ac1270e593ad321a4b84f82a78e05c0000b0940ac328340340312e0311a0138590354901642c0fd286914182c357a9880883938b1a233c66275180430ab,
  0x423054f1ac49c9202c8584e450c7e81786eda0d010b75e05c0000b09405c158650680680625c062340270b206a9202c8581fa50c092622fe0c15eac337e914d10cf4aa3e0fa015022715f58398d119e3313a8c021855a73,
  0x600c4682c319e7d02d1ff1c69dd398b30423041229e046801ebc37162268d004571e34c130000161280902b0ca0d00d00c4c45fc270b248a689398354aa2cd2e0311a08247c4a71c69dc124688cf1989d46002271416139,
  0x41329d24059526168ff8e34ee9cc598211820914f0234006b1ffbc412e7c01543d87eb642282700002c0b8120340d00883938a138158650180d6344678cc4ea3008615676df58b248a8252a8f894e9202ca937d853d3125c,
  0x4ee0846082453c08d000937d676e019c735c05441bec0106b12727231c42c7092404e43420ac659430c022a30080000581a0222181a0391640ac3280c4c4970180311a0b0c67a4502a020270358d119e3313a8c09547c1f4,
  0xfa010668c275f0a57e97207a04dd680400002c2501102e0d05920909c9140d02b0ca0312e03006234161abd4c40e4e28358d119e3313a8c021855a734aa2cc160800d40941307d024394678f83e929d24059526168ff8e3,
  0x1605c09034164824272450340ac3280c4b80c0188d0586af5310110727141ac688cf1989d46010c2ad39a551660b04006a04a70cbf9a27d63e253a480b2a4df614f1c69dc1213939a08460a9e358938679f40b47fc11826,
  0x1649150481a056194060354aa3e253a480b2a4df614f07213a344678cc4ea300861560c5398b30587352e02118234071a77048a78ed9c302405c0243e796099ebc3712c114d00d371e010001c53b4f32151283b30d413000,
  0x166044e282c48a661311734b80c15e8d05866e00204018a08460a091f129c71a77048a78738cf3e8055f583910c2ac40083272020d624e490165499064be161393ad31c42c083a36c8490910e12800480000b022715f5834,
  0x20f087088c248c60130000160ac3284e068068060358d119e3313a8c00c5398b24aa2cc089c5058914cc25c060af4682c33700e4430ab4c4700d1cd602e0000584a056194270340340301ac688cf1989d4600629cc59255,
  0x16128270341649140d02b0ca0312e03006234161abd4c40441c9c506b1a233c66275180430ab4e69545982c100fac0bc0338e660b99b8008100628211828247c4a71c69dc1229e1ce33cfa0151064e4041ac49c9c8c710b,
  0x2f00ce38260d23341281266428c139240fc359bf10d0240018c37b11809c0000b0940481a01a0561940625c060af4188d05861381ac688cf1989d4604e62c92a8b3022714161b84e4920020400c836c628a71c0df009000,
  0x161280d0310561941a00c022715398b206a95459a72490010200644b8314108c11a0915048f894e38d3b82453c39d3103058633cfa0157d61395e8398d119e3313a8c02185582c10020c2ca937d853c9c80820c6e0b9998,
  0x6d615c50c500080000584e0682c92281a0561940625c0600c4682c357a9880883938a0d6344678cc4ea300861569cd2a8b30582007c20994e38d3b8211820914f1ac49c03c1286901e0021b11a9432790e41081e7940b800,
  0x1f07d00a81138afac2724557a0e6344678cc4ea300861569cc5982c10020c6a20994e38d3b824272fb124059526168ff821182a7811a003589382c272008100738c51b61904501202f0e4480411fab18518d86844cc7d31b,
  0x227141c8867d6fb0e682c2722aca788001e010de19d2f27044d9d40a4fc84e040052a8ce392118a36c4506f05d141ed8ac126f100e10a0d265c61b450080000584a01e0d05902b0ca068062624b80c0188d058633c1aa55,
  0x1902e490bba2d803c0000447013986b450c60200000b09c0d00d02b0ca0312e03057a989398b248a824188351a0956342485863e059c670b233e539f44e4086332930b038c6093a0b49de301ff048a78d602349c8000a808,
  0x3e88acfcc5a4ae3641cc608c4440498e561a1d4298636972e9d490c2d2df43b9260220002500b3a80d00d02b0ca0312e03057a0105924509c8e033a3e0feb0d311c17e45e4ce9bc1008f4510cf0647d06023198c8ae30462,
  0x8c4510b482b0ca0d00d00c4c45e45924509c6752e03057a19d1f07f5866f115b4b9744303bb7d24c0480000b0940d00d02b0ca0312e0300082c92284e47019d1f07f586af4de09b138988e097933a714e6a204e68f4510cf,
  0x1808c630462024ea5dd1970c6448b632075e3f45e1336760480000b0561941a01a018988bc8b248a138cea5c060af4022380ce8f83fac33788f4510cf0647d0602314405a40919775eea85a8c968c0480000b0940111c460,
  0x161281a01a0561940625c060af4022380ea6dd311791649142719d0ce8f83fac337918231197224ea9900bc2668080a80001612815865068068062622f22c92284e33a970182bd0088e033a3e0feb0cde23d14433c191f4,
  0x4c45e45924509c6752e03057a0111c06747c1fd619bc8c1188091b702a5a4a23aa20665c3bcba0240000582b0ca0d00d00c4c45e45924509c674022380ce8f91e8a24b80c03fac319e0c8fa0c04628800ab4575c2d40a800,
  0x94714e68341640112284e47019d1002b0ca9cd1f23d144068062624b80c03fac319e7d1159f98b495c6c8392793193cc608c4af4540e21b83965e3db1be3e48603a87b0fdce05d2a604d9a81300002c2502b0ca0d00d00c,
  0x47019d1f07f586af53108038afacea1c17e471cde09b1385e4cea3d4f29dc368cf064288fa0c053a648e6a204e68acfcc5a4ae36518a4b27931a30462026048280930f6e706f90c29a1349fb556fee0c979b07760480000b,
  0x1b20e518a4b0d8a7a30462378674bc9c1136751f909c01e1c0d711074024c7293e16ae0c040fd1902a9bb80800002c02034164914272380ce8f80d00f0220484480f0001280580f0221381a0b248a0681586501897018004,
  0x1808c53ca770d81b54f2ca61e104e39ae86a4361b3582f8ca4b600f00002c250340340ac3280c0082c92284e47019d1f25c0fe8f53ca770da988182c319e0c8511f4180a74e2beb57a200c92737d87e4901cd4408ae2d257,
  0x3e88acfcc5a4ae3641ccc64f3182310501270d820ae2600534090000942e0540c76c00440004a0160d00d02b0ca0312e0704e6715f6004164914272380ce8f91e8a24c40c03fac319e7e5f59204407d115c5a4ae3641c832,
  0x144068062624b80c03fac319e7e5f592039a7d115a208b492d2b93c4f29dc3606d53d182314367ac104772f56d43f49f3000260002500b38a7341a0b2008914272380ce880158654e68f91e8a20340313125c0601fd618cf,
  0x340ac3280c4b80c15e9431fa54d903600a66d1cc01c00002c02034164914272380ce8f91e8a20340ac3280c4b89881807f58633c191f41808c66322b1f24fdae01500002c2502b0ca9cdf60040682c92284e47019d1f23d,
  0x189701800447019d1f07f586af5310804409cd1e8a219e7d1159f98b495c6c83938a9e53b86c0daa78194608c43a0640b91540440900f0260540e2e2054105cdc352ac14cbe342640689010110001280a80447118231034,
  0x2c1a01a0561940625c0600105924509c8e033a3e0feb0d5e9c00eac4c108000161281a01a0561940625c0600105924509c8e033a3e0feb0e3046257a989b001573643c29cc862604c0000b0941381a0b248a06815865,
  0x279182311431fa1417ab201ca1d40781c0460000584a0682c8158654e60112284e47019d1f23d144068062624b80c03fac319e7d115a203f31692ba794ee1b036a9e0651823102a0830d61b17c12639410b6001e04c7e813,
  0x5619539a3e47a2880d00c4c49701807f58633cfa22b3f31692b8d9072085710150480000584a09c0d0592450340ac3280c4b80c0022380ce8f83fac357a988400110269cce2bec47a288679f97d6480e69f44568822d257,
  0xfeb0d5ea621007140982304c0481082401e04c0000b0940ac32a737d80101a0b248a1391c06747c8f45101a0189892e0300feb0c679f97d6480e69f44568822d2572782a072af504c0002500b0682c80224509c8e033a20,
  0x88e2304620682c92284e0cec4da08530460002500b0682c8158654e60112284e47019d1f23d144068062624b80c03fac319e7d115a203f31692b8e21cb0d810800016044270341649140d02b0ca0312e0300088e033a3e,
  0x68068158650180105924509c8e033a3e4b81fd1ea794ee1b53103058633c190a23e83014e9c57d6af4401924409cd159f98b495c6ccc68c1188119db346600099262012e9928940ac1999fb0d2a253442b910460002500b,
  0x48a13833a3e4b81fd1ea794ee1b53103058633c190a23e83014e9c57d6af4401924e6fb0fc92039a88115c5a4ae36518a4b2781b14f1db3466004e01324c40192894140c357b88500edac9f0b566804c0000b09408409011,
  0x2a604d898530c60989e84b6320440000b0080d05924509c8e033a3e47a2880d02b0ca0312e2620601fd618cf0647d060231440cd1c58b5312659d73af2d20980000b0940111c4608c408c7e8210240441a01a056194060b2,
  0x24095c6cc608c43199fcba0a0c6409000016128108340340ac3280c0082c92284e47019d1f25c0fe8f53ca770da988182c319e0c8511f4180a74e2beb57a200c92737d87e4902314568822d24b98d1823101102408ca18fd,
  0x100648e6a204e68acfcc5a4ae3641c8121902e4553b21dcf58218935c403c0e00f00002c250040682c92284e47019d1f23d98c534158654e62880d00c4c49701807f58633cfa22b4407e62d24b38afb0258321808c49ebeb,
  0x4c49701807f58633cfcbeb2407d115a208b492d3ca7709603c319a3224b400c01687c03c0000b0940101a0b248a1391c06747c8f66314d14406815865018971310300feb0c678323e83011893d0429e53b86d53a715f5abd,
  0x240002500b0427341a0b20561953980448a1391c06747c8f45101a0189892e0300feb0c679f4456880fcc5a4aef59e5c3e12676989bcc1d40480000b0940200882b0ca9cce2bec0080d05924509c8e033a3e47a2880d00c,
  0x47118231034164914270670563f4283240260000584a05619539bec0080d05924509c8e033a3e47a2880d00c4c49701807f58633cfcbeb2409e53b86d0647d06029d8c1188319a322500ce3812030695ff90d082bf9798fd,
  0x1808c49e2794ee1b6634608c4af65d33416aec8232e35d8b2c7c841086224384bc02c0002500b0088e2304620682c92284e0ce04c55313682140098000161281a0b248a138022380ce0ac09b8d21e1859201300002c25004,
  0x4567e62d2571b20e4e28321809e53b86c0daa7a63013300058760ee7205449b13186a4344997c6580580000b0940d05900448a1391c0674400ac32a7347c8f45101a0189892e0300feb0c679f44567e62d2571b20e4e2832,
  0x47a2880d00c4c49701807f58633cfa22b3f31692b8d90727153ca770db3180b09a132f31c843f26210c499da25ab29fb08902c0002500b0420d05900448a1391c0674400ac32a7347c8f45101a0189892e0300feb0c679f4,
  0x47019d1027347c8f4512620601fd618cf3e88acfcc5a4ae3641caca0e0224e29cd796f592593c98c9e63046257a2503ab9d09a3e5773803b22a89342a97470d9281c000128058210682c80224509c8e033a2005619539a3e,
  0x53a715f5abd10064939bec3f2480e6a204571692b8d907292e3046201e0480b3d679610c499da5942243801c02676ce0180138e740a84d154499774ba6685f17a0b500ed98038000161281a01a0561940625c1640112284e,
  0x19e7d1159f98b495c6c8398c11895e843126b283800f5c40900a8c8024000251431fac80078000161280d02b0ca0d00625c1649881800448a1391c06747c1fd618cf0648251e8a23e830118a794ee1b036a9e0100462c021,
  0x1640112284e47019d1002b0ca9cd1f23d144068062624b80c03fac319e7d1159f98b495c6c8398c11895e80f594b88380150483200980009402c108341640112284e47019d1002b0ca9cd1f23d144068062624b80c03fac3,
  0x47019d1002b0ca9cd1f23d144068062624b80c03fac319e7d1159f98b495c6c8394f29dc36832180a76634608c4af44019201008408807288558299000250d9ed84102614030ae2038534038005fee380e81c00012805834,
  0x561940625c05435018004164914272380ce8f83fac338626c0b81200002ce29cd7d60d00d02b0ca0312e0300082c92284e47019d1f07f586af5310df13870c3d3f838ef78de09b0100000584a38a735f58341640112284e,
  0x601fd618cf3e88ad101f98b495c1c9c51b201c2d8897c4f8c4d32108a3aa2a3ec7d6480e6a794ee1b4190c053a92e631012c6b40258818107c2038081cabb021812138860f71617cf14180992036e440e0000160d02081a,
  0x4ae3641ca794ee1b4190c053a92e630078a8f8990be30b63a822889038b8ca894d09b020f8407010395760430242710c1ee7cf140c9150722c040d8070001280581a0080d05924509c8e033a3e05619539a3d1440313125c,
  0xfeb0c679f44567e62d2571b20e55e807791095e83d194a0f46f1d57b70d8ef1bc38226e288df87f0f42e807000128059c539afac1a0b2008914272380ce880158654e68f91e8a20340313125c0601fd618cf3e88acfcc5a,
  0x48a1391c0674400ac32a7347c8f45101a0189892e0300feb0c679f44567e62d2571b20e55ebc884af41e883d1bc0e02e9db1626f04d808000128059c539a0d05900448a1391c0674400ac32a7347c8f45101a0189892e030,
  0x47019d1002b0ca9cd1f23d144068062624b80c03fac319e7d1159f98b495c6c8391c07782ebdb07a7661401c00002c1a01a0561940625c0600105924509c8e033a3e0feb0d5e9bc13606c0004a016715ebbdc39a0d059004,
  0x56cea89310f6480740004a016020e19c57ae0d05900448a1391c0674400ac32a7347c8f45101a0189892e0300feb0c679f44567e62d2571b20e40e42907a3782e81c0001280581b86e020e19c57aef70e68341640112284e,
  0x4407e62d25757a76c588ea0390a81189a03a31c3931303a001eb3cb3b208c0000b09476c0dc370561941a01a018988bfa5c060af4020b248a1391c06747c1fd619bf344f5ce6a3d4f29dc3606d53c33c190cb134f6cbe092,
  0x4b80c0020b248a1391c06747c1fd61abd4c470c0dc3703b151f13217da8703d01c93d092154a13d64940e00009402c0dc3701070ce2bd739a0d05902b0ca9cc0224509c8e033a3e47a2880d00c4c49701807f58633cfa22b,
  0x16714e681a0561941a00c4b82c931030008914272380ce8f83fac319e0c91e8a23e83013ca770d81b54f3dc39c0200e09c1b5140f918b14032deb3cb3bb0a8ea4373cc5f04932e010000058081a8715eb8340340ac3280c,
  0x561940625c0600105924509c8e033a3e47a1fd3ca770d801d581c539afb05126258633c191f41808c539a2b4407e62d24b0daa7a3046257af89eb3cb047294499da854044dc17333010dd693e16ab196f06e2a6e080e000,
  0x14406815865018971310300feb0c678323e830118a2038a9e53b86d7a25cd4ebeb7ba648cc3ad16af304d2734567e62d2571dc0201089c39afb06cabd61ac28448817defd46f9ee3c905a07ca003a0002500b0100841a01a,
  0x3f31692b8ee7a20201086c00eac1f612039a8c52593c53d182312bd3705cccc3ad27c2d41230a03a1b9c11531f6ccd6f37521e0a8ecb7803a000250044711823104e0a018599824000128058040682c92284e47019d1f23d,
  0x7a2f306a0ee134074132ec5961044481703a000e2bcc7a20201a04508cc840882600002c250040682c92284e47019d1f01a0561940625c0fe8f53ca770da988182c319e0c8511f4180a74e2beb7ba6480e3cc1349cd15a20,
  0x3e88ae2d2571b20e49e0410770d8ed043022bc990be314e1741380009402c1a01a05619406004164914272380ce8f92e07f47a9e53b86d4c40c1618cf064288fa0c053a715f5bdd324070040214409cd159f98b495c6c839,
  0x3f316925a794ee1b036a9e8c118814be3022060033b227c2d40b0240a6400098060000201a04508cc840882900002c25008056195399c57d80101a0b248a1391c06747c8f45101a0189892e0300feb0c679f97d6480e6a20,
  0x4571692b8d90720c8602314969e53b86c0daa7a3046204e019760ba1dcf8c5536a5e64f85a8fd5bc04c0000b094020109c57d80101a0b248a1391c06747c8f45101a0561940625c4c40c03fac319e0c8fa0c04629cd15a20,
  0x47019d1f25c0fe8f53ca770da988182c319e0c8511f4180a74e2beb7ba6480401c03a04e12ca53ab0d80b00001612804021056195399c57d80101a0b248a1391c06747c8f45101a0189892e0300feb0c679f97d6481101f4,
  0xfeb0c679f97d6480e6a203e88ae2d2571b20e4190c046292d3ca770d81b54f4608c4825f13d602224e2c2ca5dc20426acf5c43f408800010714e68137acf2ced013001095e89d5030000058340340ac3280c0082c92284e,
  0x144068062624b80c03fac319e7d1159f98b495c6c8394f29dc36832180a7410bdd32405a1a84103004de601100c3b97600600002c251c50110d40c034082084158654e6fb0020b248a1391c06747c8f45101a0189892e030,
  0xfeb0cde00838a7351027347a288679f44567e62d2571b20e53ca770d81b54f0328c11887709a5d811416b213830f4c18df75224c892ca01e1c17101501e0002500b010715f58341640112284e47019d1002b0ca9cd1f23d,
  0x47c8f45101a0189892e0300feb0c679f44567e62d2571b20e55e80f7c6f30401c17e50fce39f01befb8499da7d2b2826089942fda4f1e54390400780001612815865068068062622f22c92284e33a970182bd0088e033a3e,
  0x1388f53ca770d802003ab04e6715f60a24c433cfcbeb240734fa22b4411692b93c98d1823100f15038872bdb1bede20006e3a26b567cbc0a03e5ce007000128059d41a8020e29cd7d60d05900448a1391c0674400ac32a73,
  0x82103cf281500002cea0d439a0d00d02b0ca0312e0300082c92284e47019d1f07f586af5313db1be0ea164ae9432790e4548209fce09e887e03c0000b0940d00d02b0ca0312e03057a0105924509c8e033a3e0feb0c031bc,
  0x3c7152071c138efc803800889114f281c0007144e00f3a835004400858056281ce02c782224453ca0540000b0680681586501897018004164914272380ce8f83fac357a98a2a4104fe704f443f02c0001d1d195d2864f21c,
  0xdaa78c19f013237c499e665803c0000b00c75015865068068062622f2270041c539afad2e0b20600112284e47019d1f07f58633c1923d1447d0602794ee1b036a9e57a01c2080f126054c19f01327b9964507cc7380e1e0,
  0x3d11300e8000160d00d02b0ca0312e0300082c92284e47019d1f07f586af53145402c7061e8160010a6141d902a0000580838a7340d02b0ca0d00625c1649881800448a1391c06747c1fd618cf0648f4511f41809e53b86c
]
private def chunks0RL_5 : List Nat := [
  0x382769f942a38e774efc507e8738e501c00e000058063a835015865068068062622f2270041c54b80c0020b248a1391c06747c1fd61abd00e03c0b21c3c127a5081d382c85f183e43013222c203d001c0043f3110f6229eb,
  0x38a7341a01a0561940625c0600105924509c8e033a3e0feb0d5ea6213801803bc87e7294e09e07ac37c0e80600002c0309c010714e6beb0680681586501897018004164914272380ce8f83fac357a988ea0077c4f59e5880,
  0x3e83014e813324f79e91da0240002500b38a0200301b00e0841a0b2008914272380ce880158654e68f91e8a20340313125c0601fd618cf3e88acfcc5a4ae3641cbcc04c3b84d2ec5960484480f0012940c43600e00005808,
  0x1ab0620b9d37c43bdf895a2542602143e21a3aa5a00f000714e680800c06c039c30250a8078230220180000b00c7140401b00e70ce6beb068068158650180105924509c8e033a3e4b81fd1ea794ee1b53103058633c190a2,
  0x456880fcc5a4ae3560c4173a6af5f8bf72b43b8e43f68981ea503dd7fc46a151c796877d90bc92547c21e811000128058210682c8158654e60112284e47019d1f23d144068062624b80c03fac319e7d115a203f31692bc4a,
  0x1340ac32a7347a288062624b80c03fac319e7d115a203f31692b8ee042c4e1ec1a12670e199ee3df1440900009402c078218948106a21c93d2841a0b20561953980448a1391c06747c8f45101a0189892e0300feb0c679f4,
  0xca9cc0224509c8e033a3e47a2880d00c4c49701807f58633cfa22b4407e62d25700c03c7744a4083510e49e942044260211aa1065a2e7642048ed92a3d67b0f78448a0ba07a812000128058040682c92284e47019d1f01a,
  0x387282221ee3bd1440b0008144d60c4173a712a1b0f43b4fd8098000160180880f1a91290241882e74c1a01a0561940625c0600105924509c8e033a3e0feb0d5ea620250d80b9da940fd8f595989a0480004a0160d05902b,
  0x648f4511f41809e53b86c0daa795e9c39410ccef45188a73cee98b1407204ec1f3e261d9801800002e0544a4083510e49e9421320c4173a60d00d02b0ca0312e0300082c92284e47019d1f07f586af5313f62542621fccc,
  0x89e4cc5d8f139ecc00e80001e0440b40a26b129020d443927a5084c83105ce99da80a71c0c3e97927c0f4c3f83c76cf39c8867114ef01800002e2520483105c0d02b0ca0d00625c1649881800448a1391c06747c1fd618cf,
  0x3e88ad101f98b495c0344a1aa076280481eaba00e80009402c1a0b20561953980448a1391c06747c8f45101a0189892e0300feb0c679f4456880fcc5a4ae01a250d54090620b832181182310f7142c557405011e121a1317,
  0x19e0c91e8a23e83013ca770d81b54f2bd04203c0884c02404c208160310a4e1ca003b146229cf390730f289d896f6cf89873162819800f000128058341640ac32a73008914272380ce8f91e8a20340313125c0601fd618cf,
  0x3def6c421cb58ef84229db87a0480000b8948101a01a0561940625c0600105924509c8e033a3e0feb0d5ea623872805f81100002c0344a4083510e49e9430620b81a0561941a00c4b82c931030008914272380ce8f83fac3,
  0xfeb0d5ea623d6fdc088120f50d2671ef02b140ee01100012805806805128ec1eb0080d05924509c8e033a3e034268158654e68f45100c4c49701807f58633cfa22b4407e62d2571dd01a1b8d582e2fe269d03e27a8f2442,
  0x1e0022544c3911121a48602c00005c370680681586501897018004164914272380ce8f83fac357a9883d4a0869338f78153b3142151dc0240000580f86e01a251d88048101a01a0561940625c0600105924509c8e033a3e,
  0xca9cc0224509c8e033a3e47a2880d00c4c49701807f58633cfa22b4407e62d25700d1286aa0483105ce980f8047621bc061dc26808bf6025130e43f789a23870308108058e19d062076d908455ca0f40abdb90d0c6211e2,
  0xce8f91e8a20340313125c0601fd618cf3e88ad101f98b495c0344a1ab0620b9d301efe9fd8e011d0941eac57904d4918321808c525cc6804762030ee13471de71df79e12c40add6183f0a10b66380440004a0160d05902b,
  0x88ac86052180220000580f03601a0c4173a71281a01a0561940625c0600105924509c8e033a3e0feb0d5ea62790fece08ef4180440000683105ce980f84afedfd0113aa76a1b00f000128058341640ac32a7300891427238,
  0x13b0aa259df2ec234f89876560480000f00d0620b9d38940466083f8028400880001601a252040223510e49e94203cea1e00370620b9d30680681586501897018004164914272380ce8f83fac357a988260ef840830e41c1,
  0x89406c08a16804810f00d557a7ac4e8f31d2c44750453a8b961283d02c0000580f00d1280d81142c810f001a0561941a00c4b82c931030008914272380ce8f83fac319e0c91e8a23e83013ca770d81b54f3fb7ee0fcea1c8,
  0x360d00d02b0ca0312e0300082c92284e47019d1f07f586af53101688a77a281ed3b8c86639c102c0002500b0240d05902b0ca9cc0224509c8e033a3e47a2880d00c4c49701807f58633cfa22b4407e62d2571c023807806,
  0x128058341640ac32a73008914272380ce8f91e8a20340313125c0601fd618cf3e88ad101f98b495d5e80682f062251d31aa03c0d8118040480b0ae7e00f46f20c1dcb94e08456420180000b02401808c02894810079e0,
  0x9c8e033a3e0feb0c128378940200100747a289310cf0647d060231002af4dc173330e7c078000160d00303739a0681586501897018004164914272380ce8f83fac357a989049bc33a5e40d8024c0f9df31c17c4f8cf7802,
  0x7d80105924509c8e033a3e47a2880d00c4c49701807f58633cfcbeb2400c8fa0c04620053ca770dad91d690e024000013dd01e0d003037894270041d58520e8ed433022000058060682c922a090200681586501897018004,
  0x81391c0674400ac32a7347c8f45101a0189892e0300feb0c679f44567e62d2571b20d8190c04629e53b86c0daa780b8118540485b9767e10a5fb0033d61760842464279c018000161281a00606f1280400200e0ac32a73,
  0x412009ee8100340ac3280c4b80c00204e47019d1f07f5860951027347a289310cf3e88acfcc5a4ae0de250d90643011880106c4f15e8031121e4e01a3300e840180009402c013dd01e0181a0b248a82408037894020038d4,
  0x82c92284e47019d1f23d144068062624b80c03fac319e7e5f592039a7d115a208b495c9e2bd412f741281001e00e01c5738e72a073f4438fa64f4a10990a8091df2522dde5b751dc26838b100060002500b00c0d059245,
  0xe0105924509c8e033a3e47a2880d02b0ca0312e2620601fd618cf0647d060231002af5049a237e5fce181204a041d10010000081a00606f128041cd7bcf49e99da0240002500b0680181bc4a010008038d405619539bec,
  0x4408f91ea2b0fe2893ccc65869dc6786c0da0c8fc9f453d168602574620181b0377d71286c808004084038d4002f740180f7980461b43521a05c498152f82258783d1bcb24e384f652b849f80100002c1a00606f12804002,
  0x80000080b4469312b05e4f29351e8d913c29401800894271e63d739afae1f8df3b50a5e59d50987c0f74a17e51424f1c739c871ff81c81c434f180200002c2501a0682c92282b0ca9cc0625c4c40c02700447118033c62,
  0x20300580401019c17a230bc9e526a3d0a87146cbe37ae008088120000205289e0220000380f0148c0068670200000600b00a9280780000800405a4c018000020014ac020000040169140380000802d048060002c80a00a,
  0x251952d13a03f1815c23801a0881a8200128b00680001003c0501402604009238062045f943f83a008651c5998048003e28770f0f8014000f5e011c5026000040311e4045f88ca026474088000100c46c8110220000384a,
  0x780080000700c0040200801b1949d4604709680a01303ea3911c7c062045f943f83a008651c59980080004a00202c0200c00e0188b81001e034052bd060b0160cd04461793ca934445ac664a701a000038060100040780a,
  0x251811da3c14845c0801000001c2546227407a328100240000600b008004038114711809d4650ce88d1ea790220000380400c0042500c43b1fc0502219e0ccfa8283fa0bd3ac7c1c60340000d8ca4ea302380048750f201,
  0x18022384728e60340823806238c8b80e0bca3e3a4758ec045150540aa2780980000e01a544d04ea0440000c0940200080400c01c0811701e0d5398e33ea88c0722d9501713f00e0000340801302800808bcd00400025007,
  0x10c344018471b5090048000100411c0316421246e83910c2ac0480000e018058040020300400d02038e538314b407d5c2ae572a38111ac4461793ca934f08881811152e52e4a22721299c0283501206551c5c00a00025007,
  0xce88d1505e4f233d26a9347a888b590906b29c10287198b042a1c50723644307913c2a42a8031a236823c240040002500c00e0100400d0208e2380e30631ca3980522e03808a2a0bca3e3a0098ea04e3b1c10a82a41c8d9,
  0x3005a7903200005a930300000386702e0000605e02c000039a302a0000384a22e0500000600f29c030000103640980000e1ac0480000c01c110030001280080b01801c03004010034080020131823113a03d19407a73,
  0x38000803973370e9c010000100d40400000833c020000101e41100001838c06000010154108000101500f8000102780f000002444008000103100e80000e660038000184240e0000080051181b0000111101a00002d4580b,
  0xd0ae001a1d3fc0240d8160160c000ac30060000146500a4e91c4600040000123802e06d1e8190040000a00f4e60340603101c0200e8060220580c8d44540600d004038081438cc58207ce28390262181101e04276c0a980,
  0x401460002000008034020040000102000c000010240080000200605007a6b0140c000ac3002000014654b44ea30238
]
private def tree0RL : CTree := CTree.leaf 11 11 2047 63 1423 93 (tags0RL_0 ++ tags0RL_1 ++ tags0RL_2 ++ tags0RL_3) (chunks0RL_0 ++ chunks0RL_1 ++ chunks0RL_2 ++ chunks0RL_3 ++ chunks0RL_4 ++ chunks0RL_5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0RL : checkSymTree 746529 183072 autsM0RL autsA0RL autsB0RL specs0RL (cubeToCls [(141, false), (99, true)]) tree0RL = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0RL : Refutes (746529, 183072, [(141, false), (99, true)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(141, false), (99, true)] hc specs0RL tree0RL autsMOK0RL autsAOK0RL autsBOK0RL check0RL

private def autsM0RR : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0RR : autsM0RR.all (isAutWord 8 m8Word) = true := by decide
private def autsA0RR : List (List Nat) := [[1, 0, 3, 2, 4, 6, 5], [2, 3, 0, 1, 4, 6, 5], [3, 2, 1, 0, 4, 5, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0RR : autsA0RR.all (isAutWord 7 746529) = true := by decide
private def autsB0RR : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0RR : autsB0RR.all (isAutWord 7 183072) = true := by decide
private def specs0RR : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (2, 0)]
private def tags0RR_0 : List Nat := [
  0x4d671000496710005d471000494710,
  0x49a710005d8710004d871000498710,
  0x49c710005da7100051a710004da710,
  0x4a07100049e7100059c7100051c710,
  0x56671000526710005a4710005e2710,
  0x5d4810005aa71000568710005e6710,
  0x5d6810005968100051681000496810,
  0x51a8100049a810005d881000498810,
  0x49c810005da8100059a8100055a810,
  0x5dc8100059c8100051c810004dc810,
  0x520810004a0810004de8100049e810,
  0x56681000526810005a4810005e2810,
  0x494910005aa81000568810005e6810,
  0x5969100051691000496910005d4910,
  0x5d8910005989100051891000498910,
  0x59a9100055a9100051a9100049a910,
  0x59c9100055c9100051c9100049c910,
  0x4a09100051e9100049e910005dc910,
  0x56691000526910005a4910005e2910,
  0x496a10005aa91000568910005e6910,
  0x5e6a1000526a10005a4a1000516a10,
  0x5a4b10005e0b10005a0b1000520b10,
  0x5aab1000568b10005e6b1000526b10,
  0x5a4c100059ac100051ac100049ac10,
  0x5aac1000568c10005e6c1000526c10,
  0x5aad1000568d10005a4d100051ed10,
  0x568e10005e6e1000526e10005a4e10,
  0x5aaf1000526f10005a4f10005aae10,
  0x569310005ab01000569010005a5010,
  0x456618005d46180059461800494618,
  0x49a6180045a61800458618004d6618,
  0x51c618004dc6180049c6180045c618,
  0x59e6180051e6180045e6180059c618,
  0x526618005a4618005e261800460618,
  0x5aa61800568618005e661800566618,
  0x456818005d481800494818002d4818,
  0x498818004588180055681800496818,
  0x3dc8180059a8180051a8180045a818,
  0x45e8180051c8180049c8180045c818,
  0x5e2818004a08180055e8180049e818,
  0x5e68180056681800526818005a4818,
  0x4d491800494918005aa81800568818,
  0x45891800456918005d491800514918,
  0x4da9180045a9180059891800498918,
  0x49c9180045c9180059a9180051a918,
  0x45e9180059c9180051c918004dc918,
  0x5e2918004609180051e9180049e918,
  0x5e69180056691800526918005a4918,
  0x596a1800496a18005aa91800568918,
  0x5e6a18005a4a180051ea180049ea18,
  0x5e2b18005a0b18004a0b18005aaa18,
  0x5aab1800568b18005e6b18005a4b18,
  0x55ac180051ac180049ac180045ac18,
  0x5a4c18005e2c18004a0c1800460c18,
  0x5aac1800568c1800566c1800526c18,
  0x526d18005a4d18005e2d180059ed18,
  0x5e2e180059ee18005aad1800568d18,
  0x568e18005e6e1800566e18005a4e18,
  0x5aaf1800568f18005a4f18005aae18,
  0x5ab0180056901800527018005a5018,
  0x5d4520005145200049452000569318,
  0x5d6520005565200049652000456520,
  0x558520005185200049852000458520,
  0x51a5200049a5200045a520005d8520,
  0x51c5200049c5200045c5200055a520,
  0x5de5200045e520005dc5200055c520,
  0x5a4520005e2520004a052000460520,
  0x568520005e65200056652000526520,
  0x4567200051472000494720005aa520,
  0x45a720005987200049872000458720,
  0x55c7200049c7200045c7200055a720,
  0x4607200049e7200045e7200059c720,
  0x56672000526720005a4720005e2720,
  0x51492000494920005aa72000568720,
  0x59a9200045a9200045892000456920,
  0x45e9200051c9200049c9200045c920,
  0x5e2920004609200051e9200049e920,
  0x5e69200056692000526920005a4920,
  0x4d6a2000496a20005aa92000568920,
  0x5e2a20005dea2000596a2000516a20
]
private def tags0RR_1 : List Nat := [
  0x460b20005aaa2000526a20005a4a20,
  0x526b20005a4b20005e2b20004a0b20,
  0x45ac20005aab2000568b2000566b20,
  0x5a4c20005e2c20005a0c2000460c20,
  0x45ed20005aac2000568c2000526c20,
  0x5a4d20005e2d20005ded200059ed20,
  0x49ee20005aad2000568d2000526d20,
  0x5e2e2000460e20005dee200051ee20,
  0x568e2000566e2000526e20005a4e20,
  0x526f20005a4f20005e2f20005aae20,
  0x527020005a5020005e302000568f20,
  0x45462800569320005ab02000569020,
  0x456628005d46280051462800494628,
  0x518628004986280045862800496628,
  0x45c6280045a628005d862800598628,
  0x45e628005dc6280059c6280049c628,
  0x5a4628005e2628004606280059e628,
  0x568628005e66280056662800526628,
  0x456828005d482800494828005aa628,
  0x596828005568280051682800496828,
  0x558828005188280049882800458828,
  0x49a8280045a828005d882800598828,
  0x49c8280045c8280055a8280051a828,
  0x49e828005dc8280059c8280055c828,
  0x5e2828004a0828005de8280055e828,
  0x5e68280056682800526828005a4828,
  0x516a2800496a28005aa82800568828,
  0x5e2a280051ea280049ea28005d6a28,
  0x5aaa28005e6a2800526a28005a4a28,
  0x568b28005a4b28005e2b2800460b28,
  0x51ac280049ac280045ac28005aab28,
  0x460c28005dac280059ac280055ac28,
  0x5e2c28005e0c2800560c28004a0c28,
  0x568c28005e6c2800526c28005a4c28,
  0x5a4d28005e2d280045ed28005aac28,
  0x460e28005dee28005aad2800568d28,
  0x5e6e28005a4e28005e2e28004a0e28,
  0x5a4f28005e2f28005aae2800568e28,
  0x5ab02800569028005a5028005e3028,
  0x554730005147300049473000569328,
  0x558730004987300045873000456730,
  0x45c7300059a7300051a7300045a730,
  0x45e7300059c7300055c7300049c730,
  0x5e2730004607300059e730004de730,
  0x5e67300056673000526730005a4730,
  0x596a3000516a30005aa73000568730,
  0x526a30005a4a30005e2a30005dea30,
  0x5e2b3000460b3000568a30005e6a30,
  0x45ac3000568b3000526b30005a4b30,
  0x5a4c30005e2c3000560c300059ac30,
  0x45ed3000568c30005e6c3000526c30,
  0x5e6d30005a4d30005e2d30005ded30,
  0x460e30005dee30005aad3000568d30,
  0x5e6e30005a4e30005e2e30005a0e30,
  0x5a4f30005e2f30005aae3000568e30,
  0x5e7030005a5030005e3030005e6f30,
  0x516a3800496a380056933000569030,
  0x526a38005a4a38005e2a380049ea38,
  0x460b38005aaa38005e6a3800566a38,
  0x566b3800526b38005a4b38005e2b38,
  0x49ac380045ac38005aab3800568b38,
  0x5a4c38005e2c3800460c380055ac38,
  0x568c38005e6c3800566c3800526c38,
  0x4ded380049ed380045ed38005aac38,
  0x566d38005a4d38005e2d380059ed38,
  0x49ee380045ee38005aad3800568d38,
  0x460e38005dee380055ee38004dee38,
  0x5a4e38005e2e3800560e38004a0e38,
  0x568e38005e6e3800566e3800526e38,
  0x5aaf38005a4f38005e2f38005aae38,
  0x569338005ab038005a5038005e3038,
  0x596a4000556a4000496a4000456a40,
  0x55ea40004dea400049ea40005d6a40,
  0x5e6a4000566a4000526a40005e2a40,
  0x566b4000526b40005e2b4000460b40,
  0x460c400045ac4000568b40005e6b40,
  0x526c40005e2c4000560c40004a0c40,
  0x526d40005e2d400045ed40005e6c40,
  0x49ee400045ee4000568d40005e6d40,
  0x5e2e4000460e40005dee400055ee40
]
private def tags0RR_2 : List Nat := [
  0x568e40005e6e4000566e4000526e40,
  0x5e3040005e6f4000566f40005e2f40,
  0x56934000569040005e704000527040,
  0x49ea4800516a4800496a4800456a48,
  0x5e6a48005a4a48005e2a480051ea48,
  0x568b48005a4b48005e2b4800460b48,
  0x560c4800460c480049ac480045ac48,
  0x568c48005e6c48005e2c48005e0c48,
  0x568d48005e6d48005e2d480045ed48,
  0x4a0e4800460e480049ee480045ee48,
  0x5e6e4800566e48005a4e48005e2e48,
  0x569348005e3048005e2f4800568e48,
  0x566b5000526b50005a4b50005e2b50,
  0x5e2f50005aab5000568b50005e6b50,
  0x568f50005e6f5000526f50005a4f50,
  0x5a5058005e305800569350005aaf50,
  0x5ab05800569058005e705800527058,
  0x526d60005a4d60005e2d6000569358,
  0x5aad6000568d60005e6d6000566d60,
  0x56706000527060005a5060005e3060,
  0x569360005ab06000569060005e7060,
  0x5e6f6800526f68005a4f68005e2f68,
  0x5e2f7000569368005aaf6800568f68,
  0x5e6f7000566f7000526f70005a4f70,
  0x5a5070005e3070005aaf7000568f70,
  0x569070005e70700056707000527070,
  0x5693800056937800569370005ab070,
  0xa9062010a1062010990620108906201,
  0x9946201089462010b9062010b106201,
  0x9c462010b9462010b1462010a946201,
  0xbd062010b4462010ac462010a446201,
  0xa188201099882010bd862010bd46201,
  0xbd082010b9882010b1882010a988201,
  0xa44a20109c4a2010bd882010bd48201,
  0xbd4a2010bd0a2010b44a2010ac4a201,
  0xac4c2010a44c20109c4c2010bd8a201,
  0xbd8c2010bd4c2010bd0c2010b44c201,
  0xb4e22010aca22010a4a220109ca2201,
  0xb4c83010bc8830109c883010b522201,
  0x99ca3010bd883010bd483010bd08301,
  0xb9ca3010b1ca3010a9ca3010a1ca301,
  0xbd4a3010bd0a3010b4ca3010bc8a301,
  0xbd0e3010b4ce30109c8e3010bd8a301,
  0xa4a230109ca23010bd8e3010bd4e301,
  0xbd243010b5223010b4e23010aca2301,
  0x9a0c4010920c4010bda83010bd64301,
  0xba0c4010b20c4010aa0c4010a20c401,
  0xbd0c4010b4cc4010bc8c40109c8c401,
  0xac9040109c904010bd8c4010bd4c401,
  0xbd104010b5104010b4d04010bc90401,
  0xbd644010bd244010bd904010bd50401,
  0xa24e50109a4e5010924e5010bda8401,
  0x9c8e5010ba4e5010b24e5010aa4e501,
  0xbd8e5010bd4e5010bd0e5010b4ce501,
  0x9c925010b4525010ac5250109c52501,
  0xbd125010b5125010b4d25010ac92501,
  0xa4a250109ca25010bd925010bd52501,
  0xbd245010b5225010b4e25010aca2501,
  0x9a50601092506010bda85010bd64501,
  0xb4506010ac506010b2506010aa50601,
  0xb4d06010ac906010a49060109c90601,
  0xbd906010bd506010bd106010b510601,
  0xac9260109c926010b4526010ac52601,
  0xbd526010b5126010b4d26010bc92601,
  0xaca26010a4a260109ca26010bd92601,
  0xbd646010bd246010b5226010b4e2601,
  0xa25070109a50701092507010bda8601,
  0x9c907010ba507010b2507010aa50701,
  0xbd107010b5107010b4d07010ac90701,
  0xa49270109c927010bd907010bd50701,
  0xbd127010b5127010b4d27010ac92701,
  0xbd647010bd247010bd927010bd52701,
  0xb4528010ac5280109c528010bda8701,
  0xb4d28010ac928010a49280109c92801,
  0x9ca28010bd928010bd528010b512801,
  0xb5228010b4e28010aca28010a4a2801,
  0x9ca29010bda88010bd648010bd24801,
  0xb5229010b4e29010aca29010a4a2901,
  0x62883110bda89010bd649010bd24901,
  0x62c8311082883110728831106a88311
]
private def tags0RR_3 : List Nat := [
  0x730831107ac8311072c831106ac8311,
  0x83c8311083483110734831107b08311,
  0x828a3110728a31106a8a3110628a311,
  0x730a31107aca311072ca31106aca311,
  0x83ca3110834a3110734a31107b0a311,
  0x735431109b1431108b1431107314311,
  0x9b9431108b9431108b5431108354311,
  0x73563110bb163110731631108c14311,
  0xbbd831108bd83110bb983110bbd6311,
  0x6a8c4110628c41109c1e31108c1e311,
  0x6acc411062cc4110828c4110728c411,
  0x734c41107b0c4110730c411072cc411,
  0xb3144110ab1441107314411083cc411,
  0x9b9441109b544110835441107354411,
  0xb316411073164110ac1441109c14411,
  0x9b964110bb5641109b5641107356411,
  0xb3d84110abd841109b984110b3d6411,
  0xab1451108b145110731451109b9a411,
  0x9b5451108b545110835451107354511,
  0x9b165110731651109b9451108b94511,
  0xab965110bb5651109b5651107356511,
  0x8b146110bc1a51109c1a5110ac58511,
  0x8b5461108354611073546110ab14611,
  0xab1661108c1461108b946110ab54611,
  0xab986110abd661109b5661107356611,
  0x731441909c1a6110abd861108bd8611,
  0x8354419073544190bb1441909b14419,
  0x73564190bb16419073164190bb54419,
  0xbb9641909b964190bb5641909b56419,
  0x9bd84190bb9841909b9841909bd6419,
  0xbc1a41909c1a4190bb9a41909b9a419,
  0x828e5190728e51906a8e5190628e519,
  0x7ace519072ce51906ace519062ce519,
  0x834e5190734e51907b0e5190730e519,
  0xb3545190735451909b1451907314519,
  0x73565190bb165190731651909b94519,
  0xbb9851909bd651909b965190bb56519,
  0x73147190bc1a5190bb9a51909b9a519,
  0x8354719073547190bb147190a314719,
  0x73567190bb16719073167190a394719,
  0xa39671909b967190bb5671909b56719,
  0xbb987190a3987190bbd67190bb96719,
  0xac1a71909c1a7190bb9a71909b9a719,
  0x6a90621062906210ac60a190bc1e719,
  0x6ad0621062d06210829062107290621,
  0x7b106210731062107ad0621072d0621,
  0x7314621083d06210835062107350621,
  0x8354621073546210bb146210b314621,
  0x9b1662107b16621073166210b414621,
  0x93966210bb5662109b566210b316621,
  0x9b9a6210bb986210b39862109b98621,
  0xab14821073148210bc1a6210bb9a621,
  0x9b9482108354821073548210b314821,
  0xb4148210ac148210b3948210ab94821,
  0xb3168210ab1682107b1682107316821,
  0xbb568210b35682109b5682107356821,
  0xb3d68210abd68210ab9682109b96821,
  0xabd88210bb988210b3988210ab98821,
  0xac1a82109c1a82109b9a8210b3d8821,
  0x62927290bd5cc210b4dcc210bd98b21,
  0x6ad2729062d27290729272906a92729,
  0x7b127290731272907ad2729072d2729,
  0x7314729083d27290835272907352729,
  0xa39472908354729073547290a314729,
  0x73567290bb16729073167290b414729,
  0x9b967290bb567290a35672909b56729,
  0x9b9a72909b9872909bd67290a396729,
  0x9b149290731492909c1a7290a39a729,
  0xab5492908354929073549290ab14929,
  0x7b169290ac149290ab949290b354929,
  0x9b989290b39692909b9692909b56929,
  0x6a92831062928310abd892909bd8929,
  0x72d283106ad2831062d283107292831,
  0x735283107b128310731283107ad2831,
  0xb3148310a3d2831083d283108352831,
  0x7b16831073168310b4148310b394831,
  0x9b9683109b568310ab1683109b16831,
  0xb39a83109b988310b3968310a396831,
  0x73549310b3149310ab1493107314931,
  0x7b16931073169310ab949310ab54931
]
private def tags0RR_4 : List Nat := [
  0x9b9693109b569310935693107356931,
  0x62928390abd89310b3989310ab98931,
  0x62d2839082928390729283906a92839,
  0x731283907ad2839072d283906ad2839,
  0x83d2839083528390735283907b12839,
  0xab94839083548390735483907314839,
  0x7b16839073168390ac148390b394839,
  0xa35683909b56839073568390a316839,
  0x9bd68390ab968390a39683909b96839,
  0xa39a8390b3d88390ab988390a398839,
  0xb314939073149390b51c8390b39a839,
  0x73169390b414939083549390bb14939,
  0x73569390bb169390b31693907b16939,
  0xbbd69390bb96939093969390bb56939,
  0x939a9390bbd89390bb989390b398939,
  0x9c9cb390bc1e9390bc1a9390bb9a939,
  0xab54941083549410b31494107314941,
  0x9b1694107b169410731694109b94941,
  0x9b969410b35694109b5694107356941,
  0x941a9410b3d89410b3969410ab96941,
  0x3a1020bd98a490b4dcb4109c98b41,
  0x621020005a102000521020004a102,
  0x5b902000539020004b9020006a102,
  0x6d102000651020006490200063902,
  0x4a1820003a1820006e1020006d902,
  0x6a182000621820005a18200052182,
  0x631820005b1820004b1820003b182,
  0x639820005b9820004b9820006b182,
  0x6e1820006d9820006d18200064982,
  0x63a020005ba0200053a020004ba02,
  0x6e2020006da020006d20200064a02,
  0x64b0200063b020005bb020004bb02,
  0x4c3820006e3020006db020006d302,
  0x6538200064b820005c38200054382,
  0x5210a0004a10a0004210a0006e502,
  0x4290a0006a10a0006210a0005a10a,
  0x6290a0005a90a0005290a0004a90a,
  0x6c10a0005c10a0004c10a0006a90a,
  0x4218a0006e10a0006d90a0006d10a,
  0x6218a0005a18a0005218a0004a18a,
  0x5c18a0005418a0004c18a0006a18a,
  0x6d98a0006d18a0006498a0006c18a,
  0x5c20a0005420a0004c20a0006e18a,
  0x6d20a0006520a00064a0a0006c20a,
  0x5c28a0004c28a0006e20a0006da0a,
  0x6da8a0006d28a00064a8a0006c28a,
  0x6e50a0006dc0a0006d40a0006e28a,
  0x6c2120005c212000542120004c212,
  0x6da120006d2120006521200064a12,
  0x5ba9200053a920004ba920006e212,
  0x6c2920005c2920004c29200063a92,
  0x6e2920006da920006d29200064a92,
  0x64b920005c392000543920004c392,
  0x6e5120006dc120006d41200065392,
  0x6c21a0005c21a0005421a0004c21a,
  0x6e21a0006da1a0006d21a00064a1a,
  0x64b1a0006c31a0005c31a0004c31a,
  0x4c39a0006e31a0006db1a0006d31a,
  0x6539a00064b9a0005c39a0005439a,
  0x4c3a20006e51a0006dc1a0006d41a,
  0x653a200064ba20005c3a2000543a2,
  0x5bb2a0006e5220006dc220006d422,
  0x6c32a0005c32a0004c32a00063b2a,
  0x6db2a0006d32a0006532a00064b2a,
  0x5c3aa000543aa0004c3aa0006e32a,
  0x6dc2a0006d42a000653aa00064baa,
  0x5c3b2000543b20004c3b20006e52a,
  0x6dc320006d432000653b200064bb2,
  0x71063000650630002d0630006e532,
  0x7c6630007c563000741630006a163,
  0x1c02d28b1c00f28b1401728b1805a08b,
  0x1402748b1801b38b1005a38b1000f38b,
  0x34000000240000000c00000004,
  0x5c00000054000000440000003c,
  0x94000000840000006c00000064,
  0x14c0000013c0000012400000114,
  0x1a4000001940000017c00000164,
  0x1f4000001dc000001c4000001ac,
  0x2540000024c0000023400000204,
  0x574000005640000055400000334
]
private def tags0RR_5 : List Nat := [
  0x5bc000005a40000059c00000594,
  0x604000005fc000005ec000005d4,
  0x7740000062c0000061c0000060c,
  0x7bc000007ac0000079400000784,
  0xbc400000bb40000089c00000894,
  0xdf400000de400000dd400000bcc,
  0xe5c00000e3c00000e2400000e0c,
  0xefc00000ef400000e7c00000e6c,
  0xf4c00000f3400000f1c00000f04,
  0xfac00000f9c00000f7c00000f64,
  0xffc00000fd400000fcc00000fbc,
  0x1054000010440000102c00001014,
  0x11240000111c0000111400001104,
  0x116c000011640000115400001144,
  0x11b4000011ac0000119c00001184,
  0x1214000011f4000011e4000011cc,
  0x12340000122c000012240000121c,
  0x12740000126c000012640000124c,
  0x129c000012940000128c0000127c,
  0x12d4000012c4000012b4000012ac,
  0x132c00001324000012ec000012dc,
  0x135c00001354000013440000133c,
  0x46d00001384000013740000136c,
  0x31d
]
private def chunks0RR_0 : List Nat := [
  0x56580c005fe59eb06c95fe00180b01e045d78080060ac178317660a001a715facd5c763f51000b23a4b508005bba7b50000580b3aca69f000ae56b567d3c002ca562565a6c00670bf37c80069bbe17c4005f0be37c9755f0,
  0x220b5c78110019585e134092bc824800d27612c2000b09616c32beb080034bdd1ba4002e8dd2ba6b52e8800d337a2f4800bd17a6f52dbbd00034e682d0fa1342e0b001a7300abf59b65702000d38afd66d99b32002b65a9,
  0x62cc5c3a315000edddc0be662000438a117adb99800065ecc1988f165e001da3b576cac1da0003e2611a9585001891bd3796b6d68c4b5a0004d45e84a5e21240069dc7d9302481105a42c90b530220017930310c0b40069d,
  0x560ed4002ed268134602f26ca0034eaedc4588f12625c4f8a45e1345e405592183348cf1b20005daed1583ba1784d026af26c600008aedc78c5c002edc5a044088006c6d91b29dd62c00310e3d5dabb40065302204400315,
  0x5cdb9d41a6752ec1d984e18228177b362722319d3830000cdd428c06028dd4aee09c30486aef706001c1383708889c1000022c618c84bba60034ee9c5da4508a9292552cec3000ce3575db000022c558a800768d95dcbba,
  0x552a5951549c7c00008b186321d31e8005a6b4aec5d558d8f00069cb097a339e80ad39cb05e89d1583310d6f5b4b66f662d000af15ed88c420030269fc180034ee9c45a9aa865ea00049892b4d7080018a9dd644d45c1b91,
  0xc279db3be97001576ae2ccaba0034eaa24849de89693001a774e29645a9aa876870018f729b8d02805dc96560018f42784c75194c00315d39a771ea804ee9ab1f38e02e049d024245a93e8f64c000c574e63d094ed027bba,
  0xb0980afcab9d4a002c2143282d30a1800d3961336671d039b74266ed0b9bf435f2ce1a216b602be40018a8116dcdd188b86094889ccb1009fa9000315022e08091f1623a8c002edd3a484f833cd320034e672aa99d171e75,
  0x57daa8002ed023935881f6d522244632066461b27309c9f94354800022bb5882fa644bc31118622388db3624d5200008b96d4c7d98863d02fa980058457aae7046a8000bb172df75b8b9f00e0057ba9c003967407c753000,
  0xcaa000088a005b9572a654000d31a596fd5dabf580a4638c6843b1c000c55a1b4605dac00031b63e21f5780062ad15a502ed5c001662dab27ab40069cc15ab15fae3b65ab0005e8bf978d6aeac00180b02a1cd56002c3d88,
  0x6dee35a89a7222d99ac10b34e0017693a272eeddc1346de0018b8115dc0c58d34b6079531d63b665ab9c108770ae19113100601d1b79a4616440c2b203e8051abb17001a758a9f0307955d0357024445ac6ae00049892ba1,
  0xc7ec8088e4061390418074029909c6aef6444d09d0c17778ec002ed0239471d10b5e62832963a001a7576b152438e9c13536b04d088bb46d2128c237ac74003519267418e8002ed2166a1b336f001a758aaed243955d0012,
  0xc5412024000c540f81f000c540e81d000c540c819000c5409012000c5408010000c540780f000c540600c000c5404008000c5402805000c5401803000c56c200100200008aedd3b8ff20e40c7e0034e8115da42cd436f,
  0xc00018a85d0ba0018a8580b00018ad840a414800315b081402800062a1282500062a1202400062a1182300062a1042080062a0f41e80062a0e41c80062a0d81b00062b6101a034000c541702e000c541582b000c5414829,
  0x1ea002c20f21e40034e0cc198002c20c718e002c20c518a002c20c31860034e0ab156002c20a714e0034e090120002c208e11c0034e0780f0002c20750ea0018a8710e20018a86e0dc0018a8690d20018a8660cc0018a860,
  0x24200176e9d240480002edd3a4788f0005dba748d11a000bb74e91823000176e9d22a454002edd3ba708a11400161089112000bb48590b000bb484909000bb483907000bb481102000bb47f0fe000bb47c8f9000bb74e0f5,
  0x29a0017694c29800176e9c28c518002edd38510a2000b08504a08005da500a0000b084ec9d8005da4d09a0005da4cc998005da4c0980005da4b4968005da4ac958005da4a8950005dba709492900161093927001a7576921,
  0x36c0034e1b536a002c21b1362002c21ae35c002c21ab3560034e18c318002c218a3140034e1742e8002c21712e20017696a2d4001769662cc001769602c00017695f2be001769572ae001769542a80017694f29e0017694d,
  0x161113a27001a751322600161112a2500161111a23001a7100200001a70ff9ff001610fd9fb001a74f81f0001a74f79ef001a74f61ec001a74f41e8001a74f29e5001a74f11e2001a774e1e13c2002c21de3bc0034e1b6,
  0x4d29a4005844c4988005844bc9780069c4ba9740069d4b29640069d4ac9580069d49e93c0069d4989300069d48e91c0069d4849080069d47c8f80069d46e8dc0069d46c8d80069d4668cc0069dd388b516800d3ba711622c,
  0x5f6bec000115f4be8000115f2be4000115f0be0000115e6bcc0069c57eafc00584572ae400584564ac80069c562ac40069c52ca580069c52aa5400584526a4c00584520a400058451ca380069c51aa340069c4d49a80069c,
  0x7caf94000117c6f8c000117baf74000117b6f6c000117b4f68000117acf5800011632c6400011630c6000011622c4400011620c400001161ec3c0001161cc3800011614c2800011612c2400011610c200001160ec1c00011,
  0xc4600176e22c440034ee20c4000176e1cc3800176e1bc3600176e9dc3586800315c338640001184b0940001183f07c0001183d07800011839070000118310600001182b0540001181b0340001181702c0001180f01c00011,
  0x4726e46000c5725644000c5723641001a7576e44c800018ae38c700018ae37c6e0034ee33c660034ee32c6400176e31c6200176e30c6000008e2fc5e00008e2ec5c0034ee2bc560034ee2ac540034ee29c5200176e23,
  0xcd197c00011cce0440069d5db99576800d3abb73165d0000472fe5c000c572ee5b0000472e65a000bb72de59001a772d658000bb72ce57001a772c6510000472be5000004728e4f0000472864e000bb727e4d000bb72764a,
  0xd2da240069cd2ba2000584d29a1400584d1fa1000584d13a0c00584d119f40069cd0b9e80069cd099d80069cd079d000584cfb9cc00584cf59b40069cced9b00069cce99a00069cce799c0069ccdb9940069ccd998800315,
  0x60e69c00134270ed1db84a2700017703162e484d3e3ac76d4c9a3b4094ee1db84b560c018a9116b0048933a034e001abb0c24c0c1d0b6d3eac540031509212400584c0761000584d41a5400584d3da5000584d37a3c0069c,
  0x350c55b7af46418f488814740d440913a098e79db93434e001a5af22de0c57760300069d8c63d062c5d8ab03ca8cbd79b32306e098888734e0031eb0c61a4458b800216dbd8491162a000d396f6964871d1386a642cd463b,
  0x74204dd10006304857b30a216d4d8693409aed1dbba217a28197ba20004859210bc758f5853092238e80012164842f1fb1565d80c9a1387699098d343704cc31d00062ae782513a77580c0001224ce818a80034f80c90b24,
  0x6524474b0005e4c0f2a1f0664e0b52087c760000a9f46078e8003afcaac55d0b8e7244e809b51222441ac30834980c001a72438e9d1315c064d09c3b46861281738e74400090b186338f5d111161242da9b0c6ae1349338b,
  0x2449b1d84dd2ccfb1462266421d9836e7324eb01800c4588f11000c4d8a313e25c500018b63fc8590f20645c839272264b094eec25939610d448862800189313628c4c001c9126640ebcc39f0705a9043ea966594c50351,
  0xd2c000b7b385dc49b2ae3a724cac50b2b0005bd9c2ee5e6cc850baf348c5f14126caae4b1d63b00188cb7b386aed471d13a272e2ddd84dc50000889106d588c003a26965bd8d62c34ece1a1aee05cebf15e2ac078e9c5b92,
  0xe8984e536a24980a392d2c000c398570ee24c263b000445b3b663bae880063d614c2488b2b00069dd134b2debb98d343c078f71de22657a59d78a05e58a0d230a612444d3800c7a2857b11134ac25b4e24c4a69313e29,
  0xc21a8000671d5557313800c4d89713e2500021cc2323d3c0018b2f3c4589995ba2613a5983e9c24da6dc938e6107cd2e04a274615be3a13e0e2443984647a74003516444e85fba8d3800093016724e39c99f32740c9b6e9b,
  0xc7a05c0b800544abe74ce9001a02b4d63d45ad80032e63c2335a8007027c1c3385445ad000343670431116b1d6461359800704e1cf86b2000485a13863e1ac4000661bef1de3800d015c357800b34b0d625bcd52000768f0,
  0x6e8498c31f35e0c8044ebc001af1cfb904b9af000012604cac91344d780018b3a173c97025392604cacd51a5218d135d800724dd0f96ba000d60d23676cc7775c800c7a05c093a0d700010721e9d33a4000c009abe35b800,
  0x5ecc345e81565ec805033466a3c75f800774625b6b803547c1c13103098f58b04ac48ea1dde2265e21d9933317daf8003676cc7775e800774e775debcd760035e1aa676dd0933015e0618f9889641af0003166dbaf0d2b3b,
  0x348309b4af65e24e88634cd860002504f772bd4608c2666cd8506c3000d4cd2309c7bae027b9ed8400188b8670a1291136e6746ab608002d455d0721e8f51e800121604c44889f0698e049aec0001af4d236a6c477425318,
  0xd960008890cd8bb280034b6865bf64800c7bae027b9ed900008891069bb1c006c2243b0dddab06d8e2cfa63a631b1362984b0ad49af362348bcd84b6770605f6300062cda4d26c5001ac9c4222d8800361121d878f584af5,
  0xda200364b43270d0c0004ac7bb417b2fb5e22809a91166c69d7a8f1da00002531817acbc5032466abdc53015725b40003b7770ac3678006b0d48d204a615b380034d6964eb65352d9a0019c36c26fb3000316d8a69363b68,
  0xe09bd189309b17680005e78ff116426b58bc0062ec5f8b800121d66d349b6b3000ed1b6b436038f41984a71cd0c00379c858fcd236d769b41dbbb86a4e3ae98333540b9b0af5618299a1ecada2c918f921686000506b7,
  0x312c476a000630c917b815716135b0ec0d7db4c0004a65ebec5eed2000d0f1a3b4cb8edddc35271d74c1762f349b4319e32c638c3170a0cc2c932e921cc79936934c5db99808e5fcd2c975990cd6600090ecbd93acf656d2,
  0xdad8155caddd2b5e2f4e85d31a2344ed7000b816c59dac8ad15dd61dac001da04ada42836aed3da8691bce3fc85b50006d21401298c2f66142f4d2335668c917bb6a1e20559038b3ba135b0ed50018f5da6d33498fd84e42,
  0xc15a5d5fda1db40036bdd1ce39d313aceab9a0b052bfdb1b66ddd935656e56ae05c0cbaf6b800c4f9c6ae674d05b615bdbc58b6e6db2d5b9181975ed9000ae7546025abb60006b658d75d6760a57fa8ac7d95b357c16ae02,
  0xeb1d782edbc00050660cc0001dbbb8ba7b3dc76b305ceb3598000d2148301502c2505f96dd001aa95bedc001686d4dbc58eb16f75edb6cb6d7059ddb600302e065c15d55dabaac35c95a2d7b3b5c8005d1ce39d167682,
  0x5efb0c0063d630eb1849a4648055c5dd309aeedb0ec3d860018de2c7aa000348520c0360728c77aaebc00629758ebf6f6e2c4b88997afb142eb0003166146977100062d7c0e99b181bb840034d697b7770000740e7d2e6df,
  0x1e3b780031802ae2d9004d76bb00c2189704e20f86c0000c619212102ae2d905d309aed5b06d3d8e2fd8f6d3000c6018e3d62c69312b68648c97151dd24205715ecb716c81eab0109aed424989d69ad00063d758c27619a4,
  0xd8000088b9c182e75b6924354d1b73800c7ac04c4b02218d309a39cd7630773000142299b9ee50018f57833565a444922f1604d18c21891426a9b9ee40018f58c38b64174c26bb5777b785eaf166c44478af0dc60019ab34,
  0x24a6a852b47dc6003601dd6300c58c815027b7f72324742cb1a86a334974f1fb6cc84618c3ee6710444f8b02da60018c031633b4cd263fd81b8c09edf742cb351e42dc9b9888af160462773934d8ed35a816f182d19b68a6,
  0x7382f409ede640ed400318062d81851a4648da80a9dd716c8026bb5d7ed80003180638f75a6c03bbb4dc5dd309aee5ddb506c1ba178ee317acd5b0000218445a630121e6199c6e80018f578b0217a308c4b34d7ce7580b6d,
  0x218444d28a6688d100063d628c4cc4b14000bc97b90bc7fad3211342438f57eafe6b243d9c18630ec4dac800614c59c1311309ad000359772ed5ac800614c5b1eb1963174dc5b59026cb3730c1dcfaecc4b59000c658c3bb,
  0x75a697748006300c5b03ac6c0000a3200907b9c00680ac758c005d7bacb5371800bdd7b56ded30016a6cddbc5acb1ee5dd6598b52d45ca58ab82c5ec000053d39a078f1aec00671aa95500028550f815ba80031222d81375,
  0x76aed4001215e642da9934769b49dbbb8ba7bac002c6c7ac658c12164842d8b2f3c7ec2b5a309c443472107a2682b373b8f6c0d6417ee9127aec4e6ea90645094d009c4a84485358cc8fb750003c21e23146647dba8003b0,
  0xc44d81ac82fdd3aec498ac0f5b9f755631389ee7fc833c21e233247a013990b07d8cb3fc0012d1671de32a16a000008a1299fe1e233247a004b459c778ca85a7f8009cd4dd0b5000004a48a50054b3fd0b1e8a6f3fc003b9,
  0xd074de32a4cdd51b44f600b717fc5d538a7ea5636800bff6dd61dff001a02f42574916e6fb5ad4aaacb45558ae0b1f750000fa2cc4cce6a6e0004807815738a80000243bac6bb24217ad31fe42268e3d8b30a630c671eb09,
  0x648a0ccfdf35ba942dce09c0abac155b837310c4c4667c28fd205a5b3a0d93650c054002f84779cc4b897b1a66f7d13109d4a14563322513a001402162c11de9c0000f42b049d00182e746bda158d7a340569c17adab18d5,
  0x54274bf8988cc27adc23f4a17d2f9aea430cf48dca61b941eab8ba520a9adbd4129497e4c82a000305b6d10a36a98c7d07887308e48db1022dae123f0018092ba2547e922dce05a2b6968da5d4c6acac38980017c3016df,
  0x13a0008a1e190626000602dd64846bb24217ad31fe420f42b18b30a630c671eb09c444d1c7b606b20bf74893a00bf97e9a876b74da7813658d118091160461060b6d354d1dce9247743c5d0edf8db4e2f856358c34631233,
  0x50add7012b947f7a3405705ac274002b924235d9210bc7f9083d0ac1274009a38f58c346d0c62a717c34aaddbdd59d2323f000487758d764842f5a07a1318ff2113471ec59853186338f584e226c0d6417ee9d77b9e7f82a,
  0xc7ec2984e42268e3db035905ea1f74e05126ae69c5f0ac7a556ee7daf1a0743676cf435c006ebc458f58cb1824235d9210b62d8fd856b46139083d6e7268e3db02fe5fad64179a8dd3aeddadd369e04dd0b2c182e744c09d,
  0x7c200375e2247e1e89088664842f1fe42268e3d8b30a630c671eb096c0d6417ee912698d42b75c0435d2fd8fb42b186b80028c801354734c60015cde8d015c16b25f0018935a23f00180b75e22c7ac658c12110cc9085b16,
  0xdd224c3d0d78f086f012635fcbf4d43b5ba6d3c09b2c688305b69aa602445f0ac6b1f4e2f846d573a556ee7daf1a0743676cf4f840058f9538146e59adad1b400602bd1a0305a5fd072a702ad8add7af482c7d09a2b4668e,
  0x9056f20098f25c0de6d2a6000db63111846679553530a0a4a474c9a88663d5300054c4ba88c8c480a9800563be0ae74aaddcfb5e340e86ced9ea36800dd78891f92110cc9085b16614c618ce3d6138ff2113471ed81ac82f,
  0x630c671eb096c0d6417ee912698d7f2fd350ed6e9b4f026cb1a2301222c08c20c16da6a9ce924774e876f8aca0035e3c21bc04f86d0d384277c2b18d18db2a702e061b8b8037a1d5d77cd9e9d34a164d531143c28c11949a,
  0x13a002d4da85b51e0002634bf1b563538b4300400595b728b9f0c018f16e162604bf2f84005f8c00b363c0001047b233401001825758ebc0b198f63e10008c9175bb45c00375e2247e1e89088664842f1fe42268e3d8b30a,
  0x47e1eb1eb1963048443324216c5b1fb0a6139089a0ac71ed817f2fd6b20bcd46e976a24ee9d0069e04f6fba16583c5a20c1602e748892460498d5359513af84421ee8cc451175bc80382303db55d70d562c7858dadb16dfc,
  0x14fdbc389354ec9bb9a5310da0d2800312dddc41aa308ecdb41a9a7e001d8bb334b41c00621578af558d899fe0034025fc1181f10d6f5b4b66f648c001baf1123fc7a4859210bc7ec2984e426284d1b038f54c00375e22,
  0x6ec775a78137280bcd4b6c6eee54f99a5000bd5abb7805eecdbb39414c7d5bbb76000db1c59f3dbedddc462014cde1bc00071f8f58cb1834ada5abd0705f4fd8604d34a0031eb19630db1c59f3026c05c43a124c6118153f,
  0x354d1f748931582743d1661af80986e06c0a4c90ece76ec00131c018db63e9c30d0018230396954c00375e22c7ac61531a51418a5d6625062c2984b1434a00375e2247f8f58cb18242e3c9a642c7e42cd2af661ad61b504d,
  0x222305b69aa68ee75d0edf0f5ba449a631594004ed9554d006dce097c28b8994e70542708f4660540031e92134bbaf1123f10cc9085b09614c5b1fe42268e3db02fe5fac618cb5905e6a1dadd369e04d9634460244460b6d,
  0xb656b9703e100074d284b29810fc5b39400162acb15c00d265fd84104b6ba198811d3415bc0003726deddb770018f4909a5dd78891f88664842d84b0a62d8ff2113471ed817f2fd630c65ac82f350ed6e9b4f026cb1a2301,
  0x268ee898d11220e74920f1742e3d8b6e94c7401bbdbcb283711c593ba463c7bac5a8e0ddbc689356a3b42be18037c2dfd38a6e956328f7000b1460b6d1e25724cc0156d55c74a82867004000c1b1089dca0c90ed3ea00800,
  0x60249088b02308dd99e966c0447ddd131a221e9869084c74007bcb6252de340569ac68d94ad38a6f45232a694fe46a4cc01000345632338c4de00011105e48443013658305b69aa68e59b03169c0bb7f0111f64842f1fe42,
  0x243b7c8a1e145d6506e238b268c2420067d600ec515c90484ed0a0d2acb6243156001baf1123f242694433242178ff210ac62cc298c319c7ac249a38f6c0d6417ee91260a86b89d350bf9dadd369fb7d7e813658305ceb44,
  0x5fad64179a8dd2ed449dd3a0098da7813dbee8596344182c05b6b9d774444921aa604d1cc202a2cc35c84376c04cf49891f61b39e88e06c0a5a4ab0f7803112c78832bd4e109ae06e57c23bc89048019f702a00059b02e02,
  0x35043cc3b3861a001dcbbb09484c0034f7166a0ae000742e7c0915600163ecad9adac3dc0004a184ee86b800dbe049d0b9e4b8309ce89d0004858c319c7bbaf1123f0f46944309d64842d8b63f614c2721134158e3db02fe,
  0x670dd9dd380094619cf309d70e7c003ac71ec5b612b0d7a619c5b883e4611c4b7600084d7e3a065ae74092b065cd3c4eafc000c1d09b8f6485592e15c560ee82539ed70c275eb200962f9842fc5de0c4886bc6026257e000,
  0xc318998862600367e42c7f8b999630c638cb19e34758e8dd203014cbea00800242e3da990b62cbcc430a0758291b79a8641ba583a5c05e0c5ceb08625b2184b13310dbc001212acc9085e3fc844d1c7a135f86a087b0d,
  0x21ec359c37673aee9c01f5094e25cf1f621e0009c3822424d1da04a76fb3dbd62f6b442f1132465e30043b326240009095673edbc9a138cb8ed32104ac7eedddc10b180bb82584d61700443660624c4f5c39605c0cdd9138,
  0xbe714872b1200043f75e2247e484d288664842f1fe422698f584b8f6c0bf586afe76ac618cdd369e04d960c1774c598535905ed1301606c0a1190eaeb5c109ac58612700009095627193d8938f6a684c85af3ca42817e1a8
]
private def chunks0RR_1 : List Nat := [
  0x76b74da7813658305a236d7754468e26c6258089c1d81731118980024243cd2eebc448fc433242178ff2113471ec371eb096c0bf9dadd369ec59852fd630c65ac82f026cb1a2301182e74920f15b85985c5f086b111701cf,
  0x4aed680010fdd78891f92134a2199210bc7f9098b30a630c671eb09268e3db035905fba6802fe626a15ba9a2c043aa2231300043f75e2247e484d288664842f1fe4262cc298c319c7ac249a38f6c0d6417ee9a00bf586afe,
  0x34a2199210bc7f9083d0ac62cc298c319c7ac249a38f6c0d6417ee91274016e5631a2b551f4626de0009090f630c64d2eebc448fc433242178ff2113471ec371eb096c0bf9dadd369e04dd0edf62cc29ac82fdd2a15bae02,
  0xf42b18b30a630c65ac82fdd224e801155fac35dadd369e04d9634460244460b6d354d1ddd39d743b7ecad8fb3566d191b9a664a589b5a6df8092b80fa9e4e3030b958a4cadd3c306c2e40010f05453ec7d95dd78891f921,
  0x43f1e92134bbaf1123f10cc9085b09614c5b1fe42268e3db02fe5fac618cb5905ec35dadd369e04d96344602445813a13da7b0f76053da0008782a29e69775e2247e21b1e92164842d84e3fc844d1c7b605fd75c6c5d8,
  0xc844d1c7b605fac357f3b5630c66e9b4f026cb060b166b20bda236d354ee9312b95215098980021fbaf1123f242694433242178ff21134c7ac25c7b605fac357f3b5630c66e9b4f026cb060b9d7427b67835aba173d2c1ee,
  0x62cc298c319c7ac25b035905fba53520028cbf97eb0d76b74da7813658d1180911604611b90c16da6a9a3dcfa763b189e0754c11e7fbc3aae0dd712e14fb716fa4f542ce7c0010fc7a484d2eebc448fc43324216c258563f,
  0x73e00087eeb2426971123f10cc9085b16614c618ce3d6138ff2113471ed81ac82fdd224d0007a1589aa71146a000a88a94f73ea170125f8da344a65378605808d12da74e7c0012121fbaf1123f34a2199210bc7f9089a38f,
  0x5fced58c319ba6d3c09b2c182c59ac82f688db4d53ba572a42a9d425629a2c3c5200043f75e2247e696e821d4378161300021e0a8a792134bbaf1123f10cc9085b16614c618ce3d6138ff2113471ed81ac82fdd2e7dbadd0,
  0x54454a7afe5fac35dadd369e04d96344602445810c173a49078dd71b02e4a32004d47b9cfd11a393c2130848a58090d930b9f81c23aeb7870d4020b900043f1e92134bbaf1123f10cc9085b096158ff2113471ed817eb0d,
  0xc448fc43324216c2585316c7f9089a38f6c0bf97eb18632d6417b0d76b74da7813658d1180911182db4d53472a4372ec1ee00043f75e2247e484d288664842f1fe420f42b18b30a630c671eb09268e3db035905fba449d00,
  0x21f8f4909a5dd78891f88664842d84b0a62d8ff2113471ed817f2fd630c65ac82f61aed6e9b4f026cb1a2301222c0860b9d2483c7749ec3022110dcb8b2b73e2913028c9ab03d1c08ebade1c350082100010fc7a484d2eeb,
  0x612d817f3b5ba6d3d8b30a5fac618cb5905e04d96344602305ce9246da3c5d0edfa39111361cf86b30970250be673c0012121e69775e2247e2199210b62cc298c319c7ac271fe42268e3db035905fba4a32004d51d8c0800,
  0xc7f9083d0ac62cc298c319c7ac249a38f6c0d6417ee91274008aafd61abf9dadd369e04d960c173ae876f8849ce4c05c181b2b63ecd59b5b86e51758639edbc42000be0484879a5dd78891f88664842f1fe42268e3d86e3d,
  0x47e2199210b62cc298c319c7ac271fe42268e3db035905fba4498ac054454a7afd61abf9dadd369e04d960c1688db4d53ba743b7c426024aeae4ec4b8ac4a42a12654d161c4200021e0a8a79eedd78891f92134a2199210b,
  0x64842d8b14f3dd75c7d63fc841e85630a630c671eb09268e3db035905fba449d0022abf586afe76b74da7813658305dd39d743b7f01606c0a118988ba5d6606c9d8f45cddc9c533b0cb15e1dba06c1180010fdd6484d2e22,
  0x62c7baeb8fac7f9083d0ac614c618ce3d6124d1c7b606b20bf74893a004557eb0d5fced6e9b4f026cb060b446da6a9ceba1dbe212ca54fba109823130170606c7d9a45cddd6e36fb0c73c2300021e0a8909a5dd78891f886,
  0x158454230846b4a15ba9a29718098984600043c1514f3ddbaf1123f242694433242178ff21134c7ac25c7b605fac357f3b5630c66e9b4f026cb060b9d743656e85cf73e9604200021e0a8a7dd824269775e2247e2199210b,
  0x688db5ceae14949f6910b9001aaac3d6156a2100010f054484d2eebc448fc43324216c58a79eebaf8ff2113471ec371eb096c0bf9dadd369ec297eb18632d6417813658d11808c173a490788b96343e888b02308dcb74893,
  0x3688ad5a13048f7c2b1d752365313b28393a2e40012121fbaf1123f34a2199210bc7f9089a38f97946ccf93000043cd2eebc448fc4363d242c9085b09c7f9089a38f6c0bf586afe76ac618cdd369e04d960c162cc29ac82f,
  0x2178ff2113471ec59853186338f584b606b20bf74a85b2a5197eb0d5fced6e9b4f026cb060b446da7bae7a861383c580b9d2481e856093a00444d53472d30d50026a9c575c7d115774e876f83606fa205ce85b8955ec6884,
  0xc448fcd288664842f1fe42268e3d8b30a630c671eb096c0d6417ee905453d42d954d4518f75cf5fac357f3b5ba6d3c09b2c182e75d0edf48e92af8563b889408d94c4ed7ce4ea832700008782a29e48775e2247e69443324,
  0x10cc9085b16614c618ce3d6138ff2113471ed81ac82fdd29ed41d75344000879a5dd78891f886c7a4859210b6138ff2113471ed817eb0d5fced58c319ba6d3c09b2c182c598535905ed11b6d1b2609f6e213000048487eeb,
  0x6b20bf74893a000aa36a5fa6e5806894c8609280012121e69775e2247e2199210bc7f9089a38f61b8f584b605fced6e9b4f62cc297eb18632d6417813658d11808c173a49078aeb08f0d5e18043680009090f34bbaf1123f,
  0x1a38891f92134a2199210bc7f9083d316614c618ce3d6124d1c7b606b20bf748931591b69bd0022a53d254302344b69d24a00181b02aeb62600087eebc448fc909a510cc9085e3fc841e856316614c618ce3d6124d1c7b60,
  0x5453ecaa8543739c5c58f5b8598f759a22ad6aebd0061abf9dadd369ebf409b2c688c0460b9d248db478b6fa3863d361cf6243e98d0b800043f75e2247e484d288664842f1fe42268450a3129a66d680010f05497ca66eb,
  0x5fba449d0061abf9dadd369ebf409b2c688c0460b9d2483c5d0edfb2b63ecd2dcac6344a62d51708b91859bb530c563ed317000087eebc448fc909a510cc9085e3fc842b03d316614c618ce3d6124d1c7b606b20bf74893,
  0xbee68952a169cc73c0012121e69775e2247e2199210b62cc298c319c7ac271fe42268e3db035905fba542a1b9e063c0010f05453c8aeebc448fc909a510cc9085e3fc842b1ad1eebae1e98b30a630c671eb09268e3db0359,
  0x2178ff210ac6b47b83d316614c618ce3d6124d1c7b606b20bf74893a00bf97eb0d76b74da7813658d1180911182db4d534773a49078ba14958085c2004d463ee7e0754c960764ff5d74eeabd6186a6d1712e1562ad68e5f4,
  0x69e04d960c162cc29ac82f688db677a7d506092abd8d848ad162d55a3a1841200024243cd2eebc448fc43324216c59853186338f584e3fc844d1c7b606b20bf74a7b42c5823aa4a00043c1514f22bbaf1123f24269443324,
  0x21f8f4909a5dd78891f88664842d84b0a62d8ff2113471ed817f2fd630c65ac82f61aed6e9b4f026cb1a2301222c09d0edf4a02063025800043cd2eebc448fc4363d242c9085b09c7f9089a38f6c0bf586afe76ac618cdd3,
  0x71ed817f30a5fac618cb5905ec35dadd369e04d9634460244460b6d354d1c3d6e91278085c2004d463d531eeb9f81c758f173a492802eb86b75ce7dd01b0c6b6fa4abe158c6894c4ed1d0f28244b17cd41d1b93a46c12000,
  0x6138ff2113471ed81ac82fdd224f010b84009a8c7e0705453cf75cf22abf586afe76b74da7813658305a236d743b7c125c45c29f6fadf7a369401200021e0a8a7915dd78891f92134a2199210bc7f9085635ac7ac5984934,
  0x658d1180911182db4d53470f5ba449e021708013518f54c7bae7e071d63c5ce924a00bae1add739f7406c31a38a684121b44600129dcddb1b0809c0615c29f69282400043f75e2247e1e8909a510cc9085b16614c618ce3d,
  0x61aed6e9b4f026cb1a2301222305b69aa68f8085c2004d463ee7e0754c3ac124f03d94ee8e1b40480008782a29e45775e2247e484d288664842f1fe42158d6b1eb166124d1c7b605fcc297eb18632d6417b0d76b74da7813,
  0x1274017f2fd61aed6e9b4f026cb1a2301222305b69aa68ec4c5c26a31f3c3049ec1045a4da53b1040008782a29e45775e2247e484d288664842f1fe42158d68f707a62cc298c319c7ac249a38f6c0d6417ee91274017f2fd,
  0x1ee9600010fdd6484d2e2247e2199210b62cc298c319c7ac271fe42268e3db035905fba44987a17063d3518f00043f75e2247e784e782a29e454909a510cc9085e3fc842b1ad07a62cc298c319c7ac249a38f6c0d6417ee9,
  0x64842f1fe42158d68f75d762cc298c319c7ac249a38f6c0d6417ee9126bf97eb0d76b74da7813658d1180911182db4d534773a49078ba1dbe78441593b9e8c918594b6c3618d18f4b09aa5211fa2381899082001652ebedb,
  0xc0a43c1514f22bbaf1123f242694433242178ff210ac6b44d1c7b0dc7ac25b02fe76b74da7b16614bf58c3196b20bc09b2c688c0460b9d2488356c56e90c53106800a112c0c52a500073c8782a29e45775e2247e484d2886,
  0x41adbd8920d00043c1514f22bbaf1123f242694433242178ff210ac6b41e98b30a630c671eb09268e3db035905fba449d0061abf9dadd369ebf409b2c688c0460b9d2483c6b70d12990c5b7800da6b5d63def624000e798f,
  0xa388945650c29e7bae7d9339ed6aeb87a5fa04d9634460244581184182db4d539d248ee8c7cf0c0a7b59e8fa23f29152a8d068a436e557ac2aecfcc19a9e83562d1d0c355524a82a36834001cf31f8170310f05453cf75d7,
  0xc7f9089a63d612e3db02fd61abf9dab1863374da7813658305dd359b7569d472d7a114b6b226851c0001212121e69775e2247e2199210bc7f9089a38f61b8f584b605fced6e9b4fdbec5985318632d6417ee91260a88a882,
  0x61aed6e9b4f026cb1a2301222c08c2372048208e7915158d6aeb87add224e800c16da6a9ce924775b7e8651c44a03d06a00b1e2e3036051eeb81472c506f67589046a9ecf4988ba786dbc0010fdd78891f92134a2199210b,
  0xdd224e800c16da6a9ce92477564ee7b6f4d49b2c78b8a6781b0286f1eeb82cead762569c2354f06ecf4988ba7861180010f05453cf75cfb26c618ce3d24269775e2247e2199210b6138ff2113471ed81ac82f614c597f2fd,
  0x39fba44987a054454410466262e10026a9e1470f604600043d8c319c7a484d2eebc448fc43324216c271fe42268e3db035905ec298b2fe5fac35dadd369e04d96344602445811846e4090411cf05453c8a8ac6b47baeb87a,
  0xb2b742e7e094009a86c31313ca18b4ce26350d5e1836009a205ce85a7621148227a100900010f630c671e92134bbaf1123f10cc9085b09c7f9089a38f6c0d6417b0a62cbf97eb0d76b74da7813658d1180911604611b9024,
  0x73c8782a29e45775e2247e484d288664842f1fe42158d68f75d70f4c59853186338f58493471ed81ac82fdd224e802fe5fac35dadd369e04d9634460244581184182db4d534773a491dd0f1743b7db902408cdd531029,
  0x1d61e98b30a6b20bf74893a00d1180911182db4d53472d2f0c78b9d248bae1a9eea369ed3ed63b1a344a627647cb15e0d200ca0a40012121e69775e2247e2199210bc7f9089a38f61b8f584b605fced6e9b4f6300105c804,
  0x1d63c5ce9240f5ba449d005d70d6ebdd01b0c68e29ec3026849c0047860a51858d840b853ed2508e1866e80400043c1514f22bbaf1123f242694433242178ff210ac6b4c618c93471ec371eb096c0bf9dadd369e04d962fd,
  0x6b20bda236d73ae8570a7d4ab5da77df742c0a40010f05453c8aeebc448fc909a510cc9085e3fc842b1ad63d612c298b13471ed817f2fd630c65ac82f61aed6e9b4f026cb1a2301222305b69aa68e7b90018fb9e73f04969,
  0x5d6c6a1a804a766d023d1c7860db446851086c513cb0260a4493829b8955ec6a4a4c8ad2f856334446ca62769240100010f34bbaf1123f10d8f490b24216c271fe42268e3db02fd61abf9dab1863374da78136583058b30a,
  0xdd6484d2e2247e2199210b62cc298c319c7ac271fe42268e3db035905fba44987a158802711cf05453c8ab5a3dd75e802fe5fac35dadd369e04d9634460244460b6d354d1dce9247743c5d0edf31f742e7e0938a360b48eb,
  0x6b20bf74893a00bf97eb0d76b74da7813658d118091160461060b6d354eeb6fa009c401301606c0ac4c37d93b9edd4414f041b47041b3723ef0e5203606fa228ee85db955eb0abb3f33e81a4190c355524a82a360900010f,
  0x688c04888c16da6a9a3edf049656c7d9a170dd701606c0a208378f75c14328e22551cb141bd9d62553c990ba7860900002439e43c1514f22bbaf1123f242694433242178ff210ac6b47b83d316614c618ce3d6124d1c7b60,
  0x170dd536602c0d8144106f1eeb8299d9d5aec4ad3d4f06e4c85d3c3048000e790f05453c8aeebc448fc909a510cc9085e3fc842b1ad1eebae1e98b30a630c671eb09268e3db035905fba449d005fcbf586bb5ba6d3c09b2c,
  0xd116eb42ac5ae54dcb0433052000e790f05453c8aeebc448fc909a510cc9085e3fc842b1ad1eebae1e98b30a630c671eb09268e3db035905fba449d005fcbf586bb5ba6d3c09b2c688c04888c16da6a9a38244d5656c7d9a,
  0x8000121cf21e0a8a7915dd78891f92134a2199210bc7f9085635a3dc1e98b30a630c671eb09268e3db035905fba449d0061abf9dadd369ebf409b2c688c0460b9d248ee878d95b1f6685c375c05814412581eeb8299a97,
  0x6c0bf586afe76ac618cdd369e04d960c162cd6417b446da6a98091173a491dd0f1dbfba41514f22a1e8560933dcd68e782417ac6814a004d401271602c0ac4ec9dcf6ea20a7851c23f2914be88d0bb72b0abb3f361e7d293,
  0x21fbaf1123f34a2199210bc7f9089a38f62cc298c319c7ac25b035905fba53551c28cbf586afe76b74da7813658305a236d354c0488edf23f26a520fa3731041200021f8f4909a5dd78891f88664842d84b0ac7f9089a38f,
  0xc844d1c7b16614c618ce3d612d81ac82fdd29aa8e30d5fced6e9b4fdbf80912e05c0c8017e813658d118091160461060b6d354d1dce9247743c6860ab048c699eb3717a874c0cf026553cbcc4154a29e2d43d35a09000121,
  0x64842d8b309c7f9089a38f6c0bf9852fd630c65ac82f61aed6e9b4f026cb1a2301222305b69aa68e4416c2d7481b4e631bb0540009090f34bbaf1123f10cc9220bd118b16a1e9ad0520009090fdd78891f9a510cc9085e3f,
  0xba6d3c09b2c688c0488b02308305b69aa68ee74923ba1e3b7f01606c0a894078242540e531c9a2104c88fb1a67a876728ab7800d81be88d0a0a4bcd94373b72abd615760aab224950546c1500021f8f4909a5dd78891f886,
  0x10cc9085b16614c618ce3d6138ff2113471ed81ac82fdd253d03a6308e00087eebc448fc8f1ec302118005d724243f75e2247e694433242178ff2113471ec59853186338f584b606b20bf74a6aa38800a30045fcbf586bb5,
  0x8bf59634460244460b6d354d1c951520497581200024243f75e2247e694433242178ff2113471ec59853186338f584b606b20bf74a6aa3811986afe76b74da7813743b7f0125762611ec982a0540009090f34bbaf1123f,
  0x6b20bf74a6aa39b7c236024ae895a2301222c09b69aaa9e5e620aa514f16a1e9ad0ca0001512121ec618c9a5dd78891f88664842f1fe42268e3d86e3d612d817f3b5ba6d3c09ba162cc29ac82fdd29aa8e6df08d8092b847,
  0xca2084f0397800a41b0372f3476d5ad42bab7a17488b822041b000dc7702deae013c0012451b8bc2684100021fbaf1123f242694433242178ff21134c7ac25c7b605fac357f3b5630c66e9b4f026cb060bba17ae858b30a,
  0x47e694433242178ff2113471ec59853186338f584b606b20bf74a6aa3811986afe76b74da7813743b7f01257c0b81807a254005197eb2c688c0488b02308305b69aa68ee74923ba1e298e4d10826447d8d33d66e876728ab,
  0x5fced6e9b4f026e876fe024aec4f0300f44a11d00146008bf59634460244460b6d354d1c88302308e749202a06c4a87e1520494328e8ab06f106119ed67a47e523c336e20f44372d0aa9547cbdb106c41200024243f75e22,
  0xc7f9089a38f6c0bf9852fd630c65ac82f61aed6e9b4f026cb1a2301222305b69aa68e4409515254b47546a8f97b620d882a00048487eebc448fcd288664842f1fe42268e3d8b30a630c671eb096c0d6417ee94d54702330d,
  0xca0d81d3e4052314d743d0520009090fdd78891f9a510cc9085e3fc844d1c7b16614c618ce3d612d81ac82fdd29a8a32fd61abf9dadd369e04d960c177575a8e83906ef001b00021f8f4909a5dd78891f88664842d8b309,
  0x24243f75e2247e694433242178ff2113471ec59853186338f584b606b20bf74a6aa3811986afe76b74da7813743b7f01257626092e7dd039381807a2528c0117eb2c688c04888c16da6a9a3b9d2483c4152639344c88fb1a,
  0x48487eebc448fcd288664842f1fe42268e3d8b30a630c671eb096c0d6417ee94d54702330d5fced6e9b4f026e876fe024af819001465facb1a2301222c08c20c16da6a9a3b9d2494309549a26447e72b3d3da0a800047,
  0x21fbaf1123f34a2199210bc7f9089a38f62cc298c319c7ac25b035905fba53551c08cc357f3b5ba6d3c09ba1dbf8092bb1304973f0300f28cbf59634460244581184182db4d5347052cddb911f934604a9083a3af0c1b80f,
  0xba6d3c09b2c688c04888c16da6a9a3e0254c5981200024243cd2eebc448fc43324216c59853186338f584e3fc844d1c7b606b20bf7480f22a7893180f00043f75e2247e484d288664842f1fe4205403c5580f0000a823921,
  0xbf2b901500024243f75e2247e694433242178ff2113471ec59853186338f584b606b20bf74a6a400519378af0f74f63a15705200087e3d24269775e2247e2199210b612c298b63fc844d1c7b605fcbf58c3196b20bd86bb5,
  0x5fac357f3b5630c66e9b4f026cb060b16614d6417b446da650c95d70ca002c458757411800602c0d1b41b80024243d8c31934bbaf1123f10cc9085e3fc844d1c7b0dc7ac25b02fe76b74da7813743b7eeb5d84700d80060a,
  0x614c618ce3d612d81ac82fdd29a90014642ca023a8b800048487eebc448fcd288664842f1fe42268e3d8b30a630c671eb096c0d6417ee94d4800a30990fb1d44100021e69775e2247e21b1e92164842d84e3fc844d1c7b60,
  0x613af4d50c5000ed0256cf758e8dd228c05ceb45d000ac7552c7da158c2e40012121e69775e2247e2199210b62cc298c319c7ac271fe42268e3db035905fba53984708e0009090fdd78891f9a510cc9085e3fc844d1c7b16,
  0x33744685aefb70b4800b8a4e2f05c4bbeb30ae8001ca5861b9520017d2f9aea270000348e52c2f1099000598722ec13100175eeb1c82600014b2374e6a7af511f000be8758a623c000430a0678420003336643c475800,
  0x92688250c2631b5418849000da9dbbb8d9ed49b104dba604b35e5edbccab352f45dc0b8eeb6e6a27d80b924602688003356501272f3606a404824800a1b38cf29a100090951277a1a63c000cd2d36ecb48008c10c08c179
]
private def chunks0RR_2 : List Nat := [
  0x76990b28e61c7f95f2ee2534996331e2acb399315e5a5daf572de6602397c2484a35c6b762b282186118fb88118044003426dc43017325cd26b800189682e236598435a001b0b81700624d5000630d8018ec3344001da329,
  0x69780d9f3d56365bcc262b7138ab129b41106e58398564e6a364e9d05c73c0034c063a5b6482e3720017fb380626d0001215e4d358fb42308e236208c63c5bd7fb380626b800500a1878824800c45a6490af23447c32865c,
  0x44a001d7352d9c309d3a1d000c5b1c9a464821997e2ec718c31be31c658cf1a635c6c83400341444231c49f9000ebb653520944e9d39ee000bc8d134b7aac6f6496fc560b8da2eed618ab4ee253da00090af23446b88634c,
  0x5c0920005d7bac82d2000075c89490a303dcce920385444e1918000674e09d7240647a8cfb3914800004608763ccbc50240000e091faf662388843b2f460000f701224ce44f7000219b298b6c5674690c4b68310e19c49f0,
  0xeb936352244e44fb3896fc8893b00034acf086316d8a690d6b68712621360006300c53138b09b74ddda64000c658c015dbe04c913a14c4000879a534a002e85cd490920000691ca585e324a0007b8b7b4b492002e0dc5,
  0x5260031e81202ee6548800d73ae1480006786b5a16ca4d8d0547800b1d5615928e0014425b991325745468001ca58434bc250c001c5b6c3e69f40004f184bc13b00034acf1d71ee6749b13b135714e9c9104f646bc061122,
  0x667b94b800698d2c882930006b547b42698444d6800c7abccd236a3baa414984ad7ed7b68a900018f549ed1426ee958293000a41799a46d47771eb2f6bcd3dae04f02abe0523a56d8a44176c464621dc4eba310e4db6e1f,
  0xae95ceb1561598dbc001265dad5576800652da843eb2710230c43286c8001d63ad518d68005a284407d7b000690ce4931244b8c8dc98a652ec417d02d178d90da31d5e822176800be17cc34aa600162ec8ae054a0031e82e,
  0xb5eb3d72611888002ebdd65970d4005a5b44ad613000d65a7b58b8970daba120007c968959be4000a89214b4846002dd5a356ab6ed13e400159eb62e97480018c6c3062e8c0013a2722fdcd39b3e4e6c0048f9249bdcf800,
  0xc0cb733be78b43772b467957f9b6f1e7bb4509aad56aac97f9672e4b297dd5baeab1b110006d3ce35733a682ce59a33ae6cba3722c9e77cf1b733ce6dcf7672d2da257eb155a5e3ab55aab24445cb845672e4b1d1100058c,
  0x90c00018815640e2cee84d426d8460c8400048487b24c7bbac85e2262cc29849a2362714eb2fe5fa324748dc8931980063d604c044645e00184307aec8a400338d5cc4f9d341672cd19d736554ba37baf6ed3888b655ee09,
  0x11861372a1d000cbd9a6dec45218d1031908eb0d23169100576f89d2ac04826a5c246db1a31f214c0b9c6a1d184305bf88c308dcdb980090c0c5d61a462c5719032a09a434090d7368d4b1dc88000c9242484000bb97a10d,
  0x7a13740005236231de4cc600043c5208a759ac147ca4001224ae38b6480c4522ee912000da4895dc2245fb6d14c28da34890000c426b461ae0b9cf3900252240010d246c824400005c298ab6df4b87c80938d43a30860b7f,
  0x606c198298362ec1800311c7ac62e9bb87761349a51c60cc1579b17306c0ddd800772eec5ebbb0001349a02da38001c131110ec44003b47702f5dc000dbe04dd0a384a11167d0000c13767a8001d275a24cf00001a4729d3,
  0x3dc925a59b4d5c889c4a49000a31b70bd274ed1dd38d24d4759e3894447d57f96f249481902f821c6985e3211166a19451d0002905131da40000f818372cc905e0a45f147400031679a6757315690e594602e764c5c0063d,
  0x684e2711a22110ca1938a330adb45f93969ee30f9522000cf0526de6065bcda1a464948b6234263e21dd800075aec0173ad001b7b11b24650da7620891e228d93b366da21c5f939712e330e9f269f4880010f519474173b2,
  0xabcad6c884657781f04adda8e0007ad86a84000890017d350400112002efa9f80022c015f753d00043da5b4d0a431ca0bbea7600344689a74001af35c17ad7000137274d7a9980030abd05208863b4b40033c148c0cb79b4,
  0x3e04858b3b4c7f90f20645c82bcf23e48c8992f5937d17954cd710cab400181bb45e78fdb336717990cc2e4036991486e4163b91f2408bc88e2325d530004858f335606d35a131f2de21cda6c4a9e001db11fbb15896a2b1,
  0x6ce0497a9856a4c8c27b8910eee99a8bcab40017992105ba64f83167698ff21e40c8b906ad33ec9791324d70b0a610f8b23615a786bb1b1787c40034c6965bcda34271269d95ba21e2048dcb9b60ed44c29256435c000699,
  0xc8191720af32427c34c82d3e356b23e48c8992f6237b6d6df4da51c178c6183b1e0240b887322651868d43923e20018b34c696cf8b7e4b36991324d5a308d09c49a7656e88dc888644c1c92985643568002f3768c2b5eb66,
  0xc447c416b7d698d2ead086344cb4ab1256fa0018b3b4c7f90f20645c8391f24644c96dacf8af3c440b5be886344c799232d0240b8ab1254b8d35c910c350d99be800c44ed1c43876fa2f0d132d2ac7d5be80062ced31fe43,
  0x6fbb7c0932e13a55992316769470188136d8e94c39f205cd998012368c430dcb00000df4f8af376843cd2934630c6443353772ee8258c12b8cb009d5a000bcf1137d21e6971e8865fa689be80062ced31fe43c8191720af3,
  0xa38d8d09b00000bcf1131660e6a1d65706987b6b9000c8f9200964472592c1736bae0000f8af3ab40b7110863445599237d62db7d2e01265cc01839873506d1d612369ad2c866b96a4d44613000007c579d5a05b888431a2,
  0xc02ad37d62cd35a5b4021954ea98000626a183da3000c91a98bcb0c002ad3167698ff21e40c8b9057995c6c6c1eb91a8210eb2b9000769471b1a136c600179d5a05ac59da63fc8790322e41c447c4431a2648c00ae572,
  0x630c671eb0aa38c268382f716e9772013dc4cb1a56e6656c00003b45e67c6c3622ab40b6d1bac140274d109d000bcdda1f1b0d56816da37582818037d62c55ab96df4b80499709daa648cda1f2712e1ec2984185ae5a889d,
  0x2de435a4b6751941da400062cd35a5b48218699b3b480007c44eaf3768e3c5e3006fa4d19e58662d8ff21e40c8b905c5d706c6d31a5b072de61d7fb6300055b6fa5c024cb5cab9665c299be8005e6ed0f889d71e2f09a316,
  0x2455825b0b3bac31ab8304b8e9d5804f73412c0007409604d7d11e734e9c6104b000ed18b2f3c7e7c721e40c8b906c309d71e4d05e33c600df5b1b48a38d3dcb987024dedcb64b05d911a2e4813a0019e31660e61d7fb48,
  0x766430d234c34f48b5737c0006259d90c222d31ca800c442f0e7b8a000c92c30a45f0dac002654d161db180069ad2c863000000c4d41f15e42919932f714dadd301210e12dac33b218d330184b0000bcd330b3e20001738a,
  0x5e6c18003bb632c62f83a67160576f8137428e273d7836231d13c3d9ce001dd8e59cf39c001d3632c61d338b02b3ea73800632c601882fa0ee98004c672ee5c0029e4e739dd2800be15e27ab97000c004eb7c6da6114633b,
  0xe5c878139cee09879843e4e169100005a2188433c7580c673800630c6409b970017c1cbb18632c45ddce760c484d2eeb10cbdcc1e3f13b9085e93471ee78ae6df4713d6bc1d31cb3e85e80036231d13c3d9ea00016b06,
  0x159afb5575995b1672d3c1584171d53000bc58108c8bcc01836c774cd41a313914cdb5a800065e971cb90f60048e912f2648cb58dede6fa431770316e604dd63083494880039721ec0091d225dcbfc451f2712e1cc2522,
  0x58d56acaab157f627085fc5a71b6e7e095795c000563aa8b616ae05c051b6ad000d215c6738009ce218d2b9d000c08c232fc448ff1ec5e1183a5c4086668c90c1e3f613908eb4454aae709a3006a05bda8000738e7460b9c,
  0xcf57a7432c7d075b345ae4d1b82b424e7ae4b1aad570b2b55d58abf5a760ab9000aa9a169d698bd2b1f44563d039db3d686d07a2f46e849cf82ab6574bdeac56dda9b3eb13082cdb2aae3010378dac4b02d7200182ab1d54,
  0xc06002d9db65657fc00608c0ebaf13ac6d316569d6851096cedb5fec157f15fdfe000b030657fbfc002f75ed5b370800558ba0b8adb800598b6ae6dab00181f04addb0a002b96aaaef5c800563aa97c342e81d114eb3b698,
  0x7b2f640002f062ecdd88a1c5a003106997160c7108000cc149ed3da0000571d3033e0e09c2887c40001b0b6218587c0024f46e8b554a9653d4c30e800594b1ab761a000b1d67615c2a0015babcb1b59570e0c0017f700ac2,
  0x307ae192353114301b60a4144e59d882ec9600359387d702299732e0001c4290662825acac3f67ec000170a67659240039605c299d9648000bc98c63d34416831699678c9100183840c5984b0a3124318164400019829071,
  0x613ae32c00062c148331cc36302e058006ccd9cc2e570001c4290663f683d0fc1b836001978c71bef69ed000678c0c789b4ca22918f31f2defd9a5e51000cf1818f15e6eb1b61a4ca0ca5941adca20035b8be427940001f0,
  0xc6023a3f60c18b1ee2273a6899e69940081d9264484060da2b16614c277139568a0011fb06632c6197afb77631c6f8edc5ae2f10b97dbee8521a5a44f1718880047f88997afb6228fc000863e0c90c189d81612b5eb52,
  0x730d89da81502800622c8989322000c4589714e2ac56e75eabf663f8859e34234906d92388a9e233220003e060d92621000c5984ebd39c6c4ed40aafa0015fac2afad140004758ac618cb110b2d142c800c157f15fc20,
  0xcaee1a050006cfaf583e3f62c2772104ac86d4b2001202f915a8b227079045fe4790cd2f2d0000e21483364462d5f43a308815af5b365a13a129a901202ed45c184cc88000330520e2c5a0530fcb395f2d000704e160de59,
  0xcb306c443860b200197bd9664ccf2888865ce260db2e00031c6f8ed7b2f640032f1d638b500c77b35f40062281589312e29c5442315e217aacf1fb1a463ed099241ba9ee204640a001910388520ccc5abec0acb4e0b2cc1b,
  0x664be99764b7059660d88870ccb8005e8b84b1abe800c1181d75d94b7380e102ceaca003046075d6b6affad9565a22dae85c07832ae5575c3596cf615567736e8047c3570a1005968b02997af3afabe9ecb33664cbb25b82,
  0x5c36b16257eb04afd88800c10b6b03aebbff59559059b6ab32d5e038417416a5d508f5f588859000cb98c23f622e7583622344cf34cb8fc421358b30a3986c4ed3a6716e5f6fba148696913cbf6220020532f5e6f65998eb,
  0xc08b4170e97b236c159ad00019c6f9604622003046075b2b682cb1158eb32f4de8b857f82c800c1181d75bb6ab1742ca32e62382afe2cd622002e85cdbfb80568b2e00182303aeb580b93445b5b67a16c46aab0ead559d9e,
  0xbcd84746aec587a12c05a7d20ad1645915780002ce08c0ebad683b6ab1742ca32e814b0344685d555aeb32e95a0003055fc59b02800059c1181d63de9bd170aff2d059cb4ef12d0000baefee0162362355587aff5aeb32bf,
  0x52caa5515018360011fb06631889ce9a2679a65c7a00c428590763fc84a5954aa2a02cb80048cc1181d75e0276d56171566b3faa95e4ffcc5a1740d5fb2b6d732d3aced5f6052c6cdda633d66fd35a1b385f1d06b357268b,
  0x676e15c313a444db706000704cbdd63ad518eb81737010eccd990a2bfe001401a44d49dda9a96552a8aa4dfe000e0997bb4da4de843b33664cc6d80005009a93bd1eb3c00127a2d4846d8e91cb9895940020042c838c1b53,
  0x62ce0987385309af5b3367646c27518176a213027b83ca200194b1f63cca088e44000e15c3088c18001d8b8265ea3306349764cc8170876dccedc2b86274889b6bb3000ecdd882e762001c132f518289a4bb26660b843b6e,
  0x10ed91c408c312ca1b20002c02e05c0002307963a65e0000b71139d10c4206f0cc1c8cf314bac175896d1b6b4848b527c60cba0018b31f7aa431b3323653ae0c3a4245a93d9e59ecb600188309445af5c3189cb200311624,
  0xb466d1b666473c84c09136c8ed2f3300052caa551549cc8000c1e256798a4d26630007d00ab0ecb20002604d6c2390003106139675e98970a3780024f45a9086f0cc1c918066000682db49d661000924c434c6d24332f800,
  0x14429199b64cd40012122dd3293ecf0b83e0c0dd6031630eb58b2f360f974d336735c6108633ecd40005c324cc6c5b1f89dc8590c25640c8b90734da3ccceb333000170cf1c7a0042c8394b2a954540734800170a0135277,
  0x45a7c34ca4f60767b14bac062c605d3ad518eb81766a712d09b704acc227511625aca6d31132f5f028852520666c9cb7988cbec7b0fa96552a8a9a53400090916e9949f6785c1f0606eb018b1875b8a735625acb88997af8,
  0x13acb82567d0014d05c66bcfacbb2ee7d0002e29a66bda4ed20ddfe606eb0188a45f19f4002f2649887319a4c44eb197831630be1d6956144ccf35087710e1c461f565b9ac0028c630e25a16614927d53b38dcd40005c242,
  0x649884d23ac75a0c5462f875c2881733371cdb843eb8710be8463760014d05c62265d98f2eb2465c0033ed34170bcf1fe2265c0b721156cbb61b335a3758a0135277cc8bf1cf21330e049bb381740e00fb2fc0002e33eaf3,
  0xa68bf19e38fcd2ed32163f65d887693b7180be200afc0014d05c67d5f8cbb17630c638cb19dfe75906d79376062c617e000bfd8d2ff0005f8cbb3ed341702917c031802c0e0dc1b00060cd23037580c4522f870000197af2,
  0x70ae19971f4445b498804f522db5c9033bfc0011f956802e15c332e4447c9886b809ee49b6833a68000452f86401d35b98730ac2e0d80065e8fdc16a610e0b875bb25f40ce0080047ee15c336e4440b9883b2066cb8000b8,
  0x678bb0662f2cb2e2dd565bcae61c43b0f6503936f3340e43b077be60e00011fbb1704c3b2884c09a21dd5335668295d5000170cf17e23f7058931132fb60ece9a565bfc21d998eb6659104530e6d8d945f213a680029a23f,
  0xc9e2e29a3165e637b11652c4d8ab158726941c1c2b8665d95d1104a09e431bcbba7aa2f0380005f88fe9a0de0e4e08386a60e0000170337641c8002fc47eec69a316704611b336734daf727af3ca588b1362ac56378380b8,
  0xbf11f82e066eb94026a4ef8f8766b86a4e7b323701d800368379d9edc00024245a93e8f0ec000bf11fb8570c889880cc05c0cdd736d5009a93b84fd9f9936424245a93e8f0cc000bf1c2b86444c43263701980017e23f,
  0xc4faaabfe68ad759b3aae15c59b2fbe78d2f9e708e6d5a59eec65b3b48b15f3000b857a6462ebafba62cad3a9ffa16b5d66afeb85712bfaf17df08afcc9e8fc380cc7543b3265ffca4f98003821bd8931132f5f421c75baa,
  0xceb9e336059000bf03864f47e331d50ecc997ff2907000183b06aecaca003055fc5c74d0006027cd855672b2d58f980028eb1d691623e6000167046075a0af163dc27ccb3af15fc5a7b5d6800091982303aebc04f9b38e72,
  0xa3746c0038241e7ed1fe4fc4594850624c4cbc98b62a3098adb3bd50e0d358f88766adcdf30000cc148a09587d01c000608c0e165686a8accb85715f72715ae462ebc05709f35655c784438595b6b5f73de71ce59b734679,
  0x2e327a3fafb88b290a07cd893132804d49cd7938570cc5b1551b44595f15956648f54f95a3218571a118760f7886f3e600055b5c6ba066db4265e20008fd79db0bfea01351a44e746da9a96552a7aa357d0008b51ba4f,
  0x6dce39b164502461320e4767d3080028c170c0c18a4f46e8b712e2265ebe0520a26677f0e21b63a530a610006c8c9da13896dd9846b9886517f00026a4daeb2f1000630c1818d7d000ddb35b7600188b12e63c52c908451b,
  0xc92049a53a062ad2582b01519add3ee15000e5a008dec45892008000e5ae1cb396000cf1d9dfe8030040023fc9f7ff295ff000379d5624bfd88afe0001707c181e297595f45d3adc3aa31d702e984c5b1f89db4790c25640,
  0x14bb99d932bdc4d29ab00067946cc1e1565ebed8c319c7ac19dde2d5f4e2dcbb56142d29d4262184d31a5a936a39545080065e2848f3b2142001da642c7f46f0ab2f5f7b49ddbb7c7c00200b96762e3d9e51bc42be875e48,
  0xc42d4c600c50002851fc01142001c7b3cc7c2858b2f310d619ab3b172cdf584ebd74d471a430730fba17fb4a21c315a48a1000e2da79a66900bd843a6000cf050af310c0b58b63e71ec631eb0a09ac25d3507716e5f7232c,
  0xd32285cb000758df58c34d348d21cb2ff6d83149b3564263006280072cd09ab10865ebe8448eb71021dcb000c42229cb00061cc41d522270cdf400342649b798fb646ac000d22f890d8885036a6d189310b2439ed20001f0,
  0x426c700032f684c0d8e087c723acc269e52005d9131c000d35cb348a0e7c2a7d4f000be1a4622c53895a400069adf5cb0c5a0e7c2a7af869188b14e2518a001a10a4dbcc7ea7887118e22a780072cc628db765f029283800,
  0x646c880bd4f0017fdc11ad308da65200018ac61a6b9669153dd61a463855b5c51b6ecd4dac0c0716db091a5c948d5d8e00072d53dd61a469ad2062b183e0d588432fc5d8c318e32c678d31ae36c6f8e18e6c45fedb09b0c0,
  0x66db426636640e2cc28316178b4001f43e455b1b0005e4c900a8317178d40032f70553d8f88770ae1b062225f2c403a62d0008fda68a4a9edb19c13618084ea7800a9e229d5342a9e00197dff70422981b4210e3ae52290,
  0x71613509ab06c2ee8d6ebfc7c001a33922478e40005218e6c5e56380003ad979f02aceb1b638b02648d7ceb043a8371b80047f8931162d678d29d9872bf98b400624c44cbeffa3f70469316b3210ee15c334267688988074,
  0x72ceb2bebad518eb817629c4b88981af23e060c52156a0e7c59902f640c136fa5cd5c049c6b8e4ecc10002165018d154e48b2aa59004e4c9200139a0753d39b240005e2c0b1eb2f5f421c4645edca5bda345e000c0dd6015,
  0x10e225c4b6dcc2e6db701224c0b9c8e5d000e5b14bacc4b5f7113ad65ea31d702e6080c683af83e028999e52698cf843b6e4939872d8001be198ac64f5a1642e62c69856a161dbc0b0334a3bc1ca4000290c7282ef727800,
  0x14146c08e25c4399b15213c56f5735e6964acd4860d76c435c00336653910609ad6c39ac00364cc99a40024f500aa743d954e68dd4f510ccc001c084a1aeee98f13acc8001cb1a469669f5716fc4629181bb067c6d19428c,
  0x30a1d185e960008fd09dffcfba255836c7167d344800bfed85dd6bf223b075f689000c6192353da2e2dcba62742d31a5926c518a0001aa09546ddd0eb09ebeb3e800702d88d51add8c6a80004a7744e93b51b000e58d2622,
  0x47ec1abea644c44d5c5dd309aee49a800acb847516ac00159708ae3d4c000393ab09413ddd3ab0003004536cd460019223f2ad7ff4b0a46d8e2c456df4b8049abb5835ba580032f704be19908770ae18f9222716d3d88031,
  0x77200197ede140ec000264698d2f571a7148ec18d8a2cbacd98b800698d2f5733e60669f14bac75b895460a4144c5f113ae636ccc170876dc92730a640017ded92ea56b6b93100075884da99f03559f68d8a0cd66a800318,
  0x4e6ee40029645b43dd18002b01986fa4a494001cb108148be17a8006078f818935000c631ea3f60ce5818bb97584d4d234c6978a3119a702ae8d7abb0716e7475bbb02a0030560fd451780034d47ec1abebac8bd888501a2,
  0xafa000348e53a6f4a87800140bccd2353c5d8c318e32c678d09a3bbd46054d3a0d218d6009315d71b7d82b8bda2c540034c34e69c000a05e6054ab1a46a6c0f68b8bdbe970093576b06b5dd8004aca15573a3b1e8dd4f511
]
private def chunks0RR_3 : List Nat := [
  0xd78001978c70a59c6e88601b0f5b5c800149a8f5a000b3b79172eb2001752eaad4d5c000f8324140bcf17630c638cb19e346a6a2274e3e0007c1920a05e78bb18631c658cf1a35352c801354e3c5000287df6beaba5746ac,
  0xc5d8c318e32c678d09a01532e5ed51628b1eb1ae8e71d79ae713eaad7f5b2bfaccc7d5aeb3583c22ba1765f7bebb0afeadd5c580b042d5d86002c38465776176100059d82b1f2d3c21afc0067176dabaae6d9db16eeca2b2,
  0x52c801354e2d9c000f8324140bcf17630c638cb19e346a7a2aebd974e681d4f2cab2cb16dd2964009aa716c80017a340667ce582f41eafd5561d63d6fd15a316668ebafa1348691595a4acb6c60007c1920a06a7ad1992f3,
  0x140bcf17630c638cb19e346a681dd2ba500180b02ab9dc4000f8324140bcf17630c638cb19e346a6a155721b9cbb64005ceb9eb876a800bd97ad6c2d791982769000b756ed62ed00007c1920a05e78bb18631c658cf1a353,
  0xd1562b642d3c21801725a0beeadd70d9fd90003405ebbd8b6eb7d63ccf9cab4ea259d17b086e6b3f7d95bbafb41ba0002e95d17df730003e0c90502f3c5d8c318e32c678d1a9a8555c86dd2d8f52c8036ca6adc8000f8324,
  0x1232ca609ac7a0333e72ad3a8b00de8b637db6e2c4adf843002e45b3562f63dadd4002f4680ccf9cb05e83ac75a7511f0648281a9eb4664bcf17630c638cb19e3426805597ec67b57aef62dbadfb4b716e491980704ee8,
  0xd019cb646eadc98092fe06c0a11b693dad86002b1e80ccf9cab4ea23e0c9050353d68cc979e2ec618c719633c684d00ac8cc03826e85944e681d4f6cedd5bb375000dd8ba7086005c8b86faeec0017dd472e1b77801626ec,
  0xda20c5c5ef1000739b49b13a6f2f780000cc37dec6ef001816d0de0bdeb5eb55645bd7d4152bfbcf149726ee00180af425fc0d814232bb7b55baf62d7dda000f8324140d4f5a3325e78bb18631c658cf1a13402bb0ef4667,
  0xde8000502f302a558096b8740e1182b01da20c53eb840007c0e620dd96d33798000d239777ef2001bb9920a065f686b42b1c0a118638526a6b5eb55645bd7defa8691ca0a95fc525c9845765e6de0da9ac1cd025ae36fb0c,
  0xbed7d5756f70007c192353140bcf17630c638cb19e34269ad17c3846b159ab5dee749bcf7b000bdf7b56b6f5001b0ed0a003e0d4d920a05e78bb18631c658cf1a2964d5b66b4134d68be1c235866405702abbdddbc779ded,
  0x140bcf17630c638cb19e34269ad17c3846b1b4d6bef3bdfbe4006c3b429a9001f06a6c90502f3c5d8c318e32c678d14b6d9c05be3036f4de800361da1ad0ac55ceaab0ead77aef65b76777baddab1782fbacc5d555f7c000,
  0xde9827619f0648d4c502f3c5d8c318e32c678d09a6b45f0e11ac33202bbbb78ef3bdbbb8005f6bbec905032fb435a158e09c0a118638526276756f5f7bbc1a47282ade3bc15fabab4d79f00556588b2ec6d560007c192353,
  0x1fc5ece56288e8a848a0f596c8f8f64e54f7550dd2999b07b0002474f74793d800de982761da1ad07c192353140bcf17630c638cb19e34269ad17c3846b0cc80ae05627be7772b5aad675756f7bee0a95fe01c00ba6ab000,
  0x5e78bb18631c658cda9c6dc929ec006c3b43bd11f1ecc0555b7c23e001685352003e0d4d920a05e78bb18631c658cf1a296ad0ac733d69ce4aff0c27340ea7a7123e0009a9001f06a6c90502f3c5d8c318e32c678d14b197,
  0x2680553de09627558dd29996678b67273b9f743005f85a77e53d80057f813002d3c0000302e71b9211b5cd56001808f8324140d4f5a3325e78bb18631c658cf1a13402acbd5c8ea0dc9eee8bb60c0361f1a7b0007c1920a0,
  0xc618c719633c6865cbde285448fb5a33226805597e06c0ab837cd9dac8ad55d56db12afc290c7d4b828768717bba174453ad3f7493d8003e0c90502f34d4800cb8fe2f71d07a914c50d4f17630c638cb19e3452c8fb5a332,
  0x9b09ec0023ec9358d3d9ec3d80011f649ac75530146d4f69ec0026a4007c1a9b24140bcf17630c638cb19e3452ca0154a169c992400602572f96b657fbe4f940060ac041b9978ea1da1c5f2be50009ecf835364828179e2e,
  0x219b0c000c209ebea6c000bad760e2cc30000b9d391e066a84001f0648d4c502f3c5d8c318e32c678d09a6b45f0e11ac20dd96d31068006a69ecf0974542a794ccc3a1a8cd3d80096736119aa1a1aa84004e38e8a854c8f5,
  0xde200338eaaabb5740010f142559ab8314b8e2f7800036ef3de78001da1c4ed3d47a8002b63a4c203b4389da7a9bb80005819af3de7800d017a3690467b5b380028055285a736cb00043d8038e72b8e4254d86f8e54001a7,
  0xb2ab73712e0df1bec002ce5a78437d000bcf8456c59dbc9b4160ab2b79be000613ce39d34169757f63f3b800ce39d341672cd19d736613cef84c00671ce9a0ae8bb6c4f5b1672d3c158415fe97b1fbd0003b6ba357563dee,
  0x2160542964ece3744306fcc9a6919e39670591b253b3bfc7ed04418dfc000d210b02ae599e64ec9b91b253b3bf8eaed80a1cef9c73a682bce72f7d9b645aa5a11efd0018a5d63adc4b88b5cb3266628b7e000de99deaa58f,
  0x3245dc75817644ccc5f34a63c445d888861e0c9c693a6bea4c7d46f11c62b38c18ce9a08db22ddff7be222c80bc6f2063ca56a1f262be8231c000010b348e5b2764dc8d92ad8015678ecefe3ab52c285169b639708f7f800,
  0xab9756ea10b02a14b27674d05934d26ff678e5ab6b82c8d929d9dfcbfc1c8fdb4ae0050f80000b376695bf0100042c0a9a472d93b26e46c94ecc50b3cbf8eadc132fbfc21d996a35e596439392024e42e8b8b09ac38c3b54,
  0xe077bef3c7e3fc782b6ac8d40efe29610c1f5a95ad9db4cadec6aea1cdb9a2ea4f8fc0003896b77eefc003030626a237be78fc62d341bc8fc000e5c23e06001641bc0bd030de00010fb11c42ff1185bd8f7020019c77f6ae,
  0xc8ed4809704001bd33be71ce9a0aaa10b02a14b7f5d4d5d756ae70136dc0314bacbfe2e9d6e255189d1cb183c44eb981b2f7000b818b76638be11694362e28a903335f231f81389cc8dbb352969b198590b8da3a3ecbc31e,
  0xa010b2a99c9c14000713b4f31e60002ac43d8fb4d2de6d19692514d2269138d3e5b949cb7f65a000f81aee08000ab32d24acb400087119b977280021ed35a66b02dfac0002f375828087e2262dc11a61ed3726e40010c,
  0x70c88b83800cef79ef7d6d21f1fb1faf362dbd2aa671ba227416e42c8612ad1e4075991450641372c7f58647024d49c71c5987753572c8ab9c053570473ca5996b1e14cceb5ab42401c16e2dc45d3841726f7b3b5915af06,
  0x6a3060262b03f6c39bfe57560002ea5d538dc200010f5e77fc502f2b46379c131669ac7f83f0810e6119ab736cfc1c000de21ed099db8570d96419987444e2d83b6d099c200010f69abc9c1156d718e5a903365a6119d385,
  0x7057fc6f6261418ab15bd556012827b832186119d82e066e9d58000ba2c59c11770a59c5b3367e101820c1fb70ae1b2bb8300043d79dff14188b1362ac56f56e8b167045dc6f052ce3c1c866bd6ccd9da970802405c30383,
  0xc44c5b7a10f74ee59c15ff1bd899c19840e4eaf1532e6958ac2510c768f545e38300043e3f63f5e6c5b7a671ce9a0ae8ab013a0b721643e0c12ad1e40c8b904dceb0c8e049a91c5d5d5736c5d0b92b55d380021ebcf11316,
  0x44ee721fa5574e002aa671ba3bd23f3165e78ff113836318f51fb0a73ac27211b138babaae70171e68816b145fabf8908b861a4d064dc5b88ed4749d6ba6571cbedf742cb113b9c87e955c180072da65c793471e0023f2f3,
  0x6d89f4c3e36112e3626b7f56aab6a644d000c631eba702ac1979b09c44e75b03a70018f6aa671ba2484d2eeb216c344362262d8fd85309345908e2afd5fc4d1db6ae76a6c6ae701ba63245c15cb8b711cbedf1d2759d0b2c,
  0x60fc20c3b086d8ce00b61b6a2dfc5fa197b93d15a81600168dd626a52cc5ae884a024d48e2bb60a46c5c702e1f5550eb3cb0d209efaef789a13583986e10ce1b8b08c365dc06b7f87e864891de9c91f09680d000eb13515c,
  0xc8a283209b969ac7f58647024d49c71c5e08cb5db6ae2ace798f1b10a557380a9614c3253533ad6ad0900705ab3716e20e901ac2436bcb3a667afaef702c1d28e3082b8db13eb73c6cd4777b7f888ab53baa2a9203400309,
  0x14548199f02cc8059db627d5557778efaacd5ace5a42545845742d2b8674927aa997203400671ce9a0b7f6aeab9c04db22d52dc0e220df2b019b27816000e9c87b83ce39d341554ba2c5979e3f13a0b72164309568f203ac,
  0x61e615b604d098ee9a884a02ed4806800bfe691b3b66d7abcc500de62c8fc87b8261c61f2bb4070d219d869e10e05d9b3221e205800383cef9c73a682aa9745d390f01a693319837582e9d6e22606cbdc00316ecc717c264,
  0x49eaa65cba60008fd798de756ac05e3b4095b3f17ab00017fd79e22c4d8ab15a3f21e3783934a756c5850b3c762bc9eae59218e99b304d30ec3958000ba20351fdff21e6918b2f31bcac0503b65e4716d1ebd6ccd9c0b074,
  0xc7ee980038247f7fc87bb167828558624c44cbed83b3bfc21efe3321d6ccc393abd46c79a52f2cb2e2dc904d17c05d873221104458783271a4e9afa9374dbc77f1fbd5d1110787074c00338e74d05550e5a42545bfec79d2,
  0xc1760e43a7bd06ea066ffb2a3dd6aee2818002ec012720d50c505221f7bb69ded0d056e063ca7d034c4b1e78550995925eb368b55ad1f818000fda0f0e0e9c0039671e42f2163f706001c180d74c034003a672ce3c85e42,
  0x29659d6ec83b388063f0007068fc87b3c561857126227677f1d5b82bfccbc43b32d46bcb2c872724049c584d61c61daa0eb02ec89998be694c7888bb1110c3c1938d274d7c98177526e40068f9bfe644291413f71bdf388e,
  0x17cd298f1117621358708861e0c9c693a6be4c2f4e98a75a16c3d88bd0048c3b542eea4c7cdffdff63ecaad58fc1828fae01ee1196c59d39164959c7e00180b02eab2ce1b9f7d1f00180acad58bb158acd9c857766b02eab,
  0xc044c4001470b0ff784800bdd73ee12dac13c180061bb0eaee8fadc3ae95ac79b61088b66561b0017c2bc06942e585f761b000035c1ab0c49889c123f21ecf1d9dfe65e21c75dfc0e5855d5b32d46bcb2cb9202ec8999b8b,
  0x716135871876a83ac0bb226662f9a531e222ec44430f064e349d35f2605dd49b9001a3e6f4de8d306ea9d685d5561e3f36fbddb4e1306826256eabf0657786c305582ca1b784d94b366d84222d8253140ca41a49328eb9a0,
  0xb60474b2961bed55ef81d2553aa9131b05252c88e800ba1652b15d8ab0ec487bf0e1285f445f0d0b61d5de05b9ab706cc3794f7d44d89b001031c1a3f21ecf158615c49889d9dfc756e0aff32f10eccb51af2cb21c9c9012,
  0xbfccbc43b32d46bcb2cb92b601b43480ebed55ef81d2553aa9131b05252c8070007068fc87ab0c49889c133c7677f9978871d77f039615756ccb51af2cb2e480bb22666e2c5f34a63c445d884d61c2218783271a4e9afa93,
  0x694c7888bb109ac384430f064e349d35f260a4cc380d1f37fcc8c0c262b1cac06641f562ec5623904740709b7e0b58f5a17c04b42f82b85b963e53ef736c2111699b9904c40038347e43d58624c44ecd9e5fc0e5855d5b82,
  0x8dab92fd9a0001a896e610c05aac3896b43e59c373f1482003555577495fb57d6cb1e2137fabfb237bf082c85c90177b9a0000e0d58624c44e091f90f678eceff32f10e3aefe072c2aead996a35e5965c9017644ccdc58be,
  0x94e000093900a4504fdab98defa70108e3d685ddf5f00fefe2061b645aad6a04c84bc66e90c7e00163ecaadc818002ec3f1340680001a00a4505fa9a0001a1558e88b37c25f8800ad9aaac3d57748b8abf5cf57668120df0,
  0xd5e6ea651a09aaa50feca7544a641fdef9bf7b82f0203142381ebee898e60f5a171a42c0055f07881fe554cc3360f4006afb0f57ab89b0524b226adef545354006af2304ae53d8744c6c1494b19940014a1fd9aa6287946f,
  0xaaf7c15cea8c04b701f800706ac3126227048fc87b3c7677f9978871d77f039615756ccb51af2cb2e480bb22666e2c5f34a63c445d884d61c2218783271a4e9afdd83904c4091876a84c0bba9326ee42d800d1f37fcc8c7e,
  0x64e349d35fbb07201f83d0da1a4075f6aaf7c15cea8c04b701e8007068fc87ab0c49889c133c7677f9978871d77f039615756ccb51af2cb2e480bb22666e2c5f34a63c445d884d61c2218783271a4e9afa932ca5848edf6,
  0x71a4e9afdb0bb07201edc5ab16395ce0207e4e1279d2553030db22d52d2d41e800aaf6355b83f000e0d58624c44e091f90f678eceff32f10e3aefe072c2aead996a35e5965c9017644ccdc58be694c7888bb109ac384430f,
  0x3415ca36ba45c57ec1e800ad8b3b0545ed45beb083a4d5355d58eaa340000291413f6f9c58000706ac3126227048fc87b3c7677f997887664ccf0adfc757a8d796597162f83934a1d6c79c9017644445d884d61c22187832,
  0x16159cd05f042e1a4b0bee78800098b8347e43d9e2b0c2b893113b3bf8eadc15fe65e21d996a35e596439392024e2c26b0e30ed5075817644ccc5f34a63c445d888861e0c9c693a6be4c0bba9301a3e41e8601615b2b3ace,
  0x7621358708861e0c9c693a6be0347ca93260048c3b542ee4c5e25d83900f6e85947216c2ff991acfabc8e80e37532a6aa943fb29d5daa2533816e6def9beae16418a11d6235561b89955c2f3a4e1226eb5be40f81f000060,
  0x2827ec582b207f1bcc508e137715241385b9b8989abbb266f36b5ef07a000b286d8f8ef90b87fb54fe3682b5136001c1ab0c49889c123f21ecf1d9dfe65e21c75dfc0e5855d5b32d46bcb2cb9202ec8999b8b17cd298f111,
  0x57b64c3e000262e0d1f90f678ac30ae24c44ecefe3ab7057f997887665a8d796590e4e480938b09ac38c3b541d605d9133317cd298f1117622218783271a4e9af9302eea4c9bb9001a3e6ff99107af12ec594ba07203e052,
  0x17cd298f1117622218783271a4e9af9302eea4dc85b001a3e6ff9912827ec5846f0c023aec42a390366b0f0136c8b54b07c1376515cea8c0475d5725696c1f0001fb07eadcb2d938f8af589a17ba0b72f809b001639242b7,
  0x6bea4c981772620f6ac87cad9abeb1589ae8b38306ffc156556ad1f5c03dd6c59d391beab8ab3b320f40003dab2e0d1f90f678ac30ae24c44ecefe3ab7057f997887665a8d796590e4e480938b09ac38c3b541d605d91333,
  0x606cbdc002e062dd98e2f814548199f026dd9a9c4e616426203e00001ae0dc123fbfeac087bb1c498547cb3cc44cbdd9dfe10f7f1990eb6661c9d5ea363cd2979659716e48268be02405d8732230e22088b5461e0c9c693a,
  0x444648da0b0d5561db7a6628426f632a28df0a9bd9ba2e42a26a2ccad8b3b7d2d3c1476557cd71b20006c060d01a169d698bd3a6963df1ace4c8580004cc50a37c2a0ea26c0010f393af4d26297597fdd6e2551860f113ae,
  0x62c715b31a8260e15c36571b200087af37582817963f62c27721643095900dce45c824c00003dac41f2c490f01a6907ce297597fc5d3ad60899312a8c3065d818e2275ce257c32f7000b8515206dcccc254d8a379846c35d,
  0x691d65ff306c71818312620001ed620f843c6c9313498a5d65ff75ac131298306388a83af865ee0051520e04ccc6c80021ec5979b0938ad98d43ac2602800b2f20e8c3cc2b6cca21342651b6a2d480b9310015881e8d9,
  0x136002b110f07a364dc9a42638a5d65ff75ac1312a8c3060c7113aea0ebe197b8005c28a90333643c0b3536e1b20018b36738a6e40056221e0f46cb4d262c59799c56cc6a086bac670280c3e575e4c7da138710ecd5b98d9,
  0xbac0f43e58921e034d20f92626eb14bacbfe2e9d6b04c4aa31331832ec0c7113aea0ebe197b8005c28a90333e04e25b766409536330e6a5454751132163c6d0c98dc28426e37c2a6f65c8544d45995b169d7eb0470157cd3,
  0x5e62a184b16e0e12827bba6a2e1d83b0e02d8ec0b00009a050ae387000bcc878a8b46eb050622612c5898626c558adea90c6cc0583a30f30adb32884d09946da8b5202e6f0002f2ca82a0005621b374a9d685d54dbf63587,
  0x684f1169d83afea2274bc4001b1887af315168dd6277140c271fb16d546f35801613b90b2184ac8191720e47024d49c7704066cb5cf33ad6ad09e22d3b075fd444e97f00013bd7eb04a2274bc40018ec86b3870e000de10f,
  0x21e0f43e0d9ba54eb42eaa6de26d8b2f3613888545a3758281fc3676101d1e210c6987b44d80060ec5887bc4094275c130e30861da13c4000c5887b00d8cbcc545a37589dc5063fd55c1f217042adae1cf639066cb59d6b5,
  0xb6e3b2bfe047f0003016055baf10002ce5d3b5f080ec0015b1d22cedaf8406c80007a036acd62b1226eebd61d54afb40685a75a62f4e9a58f7c6b6567ae95c5726d7ae184307ea919826c000cc5f97fdd50ecc9833000562,
  0x62cd98e2caa00043cd26c55e78fcdc9c51506f00b5a3d6027721643095901a9645025907239bc000ac4666aab0f7c2bc57756bb0ac8ee3788b55fc2d4bb11fab644c5a11b65380059dbeb052bf8fc002bfe04898002e7ae2,
  0xdc43c1e80d3483e498e297597fdd6b044c859f12831c44be1978a2666360753c59aa00179bac140a013b90f1518fd8b64226027721eb063e12b20645c8391c0935271dc11cf32d544aa58f0a6675ad5a120e42d3a265000,
  0xc4d8ab15bd59ae05b5e90c309b1d8ff07676e193b033310db6908001bce098b367610430c2074684e15839879ae002c3eaab11654d06e3baf66152ad35675fade6a2581840de00021ebcc545a37586e6551bc3ba6e400060,
  0x9ab3540009b07a03653d955ab80a9255a8db815702bbac95c00010f07a036909a42626e8e96297597fc5d3ad609894c1831c4541d7c32f700909278a2a40ccf81664544aa65cd2400043d8b2f3c442a2d1bac994281c10de,
  0xe08e7996aa252cc785333ad6ad09072009c77ec0010f07a034d21313746db14bacbfe2e9d6b04c4a60c18e22a0ebe197b8045a28a90333e059914b423b6e0004dd8f563aab7baddb8b59efbcd55d575eb32ccb320001e9b9,
  0x14d879b681600043c1ed70b1f6dd8b2f3c442a2d1bac1417edc1626c558adeacd702daf763a8f2186118f31fe0ecedc30c214d879b6d70000bcdd60a04d49dc878a8c7ec5b2113013b90f5831f09590322e41c8e049a938e,
  0x546a51839b39a62ec243d3090000ae36c4fb5331b38d6feab55680004e679e952200055887b1f69acd29108b717225bf9369ae0017990f15168dd60a0c44c59c1626c558adeacd702daf763a8f2186118f31fe0ecedc30c2,
  0xcc2b253a51d445240da142090002c7ab50cc43c1e80d62cbcf1f8a8b46eb1350a002d9089809dc87ac18f84ac8191720e47024d49c71cce08e7996a9663c3885333ad6ad0a6bd7da1f842fb5c0def7d4e08e9b3b4895684d,
  0xbd1a02b1d69d6dabf63588d5561eec558ade1205dc8cba0120005635b8aef016054be2ec0010f07a036c7ab50906907c931c52eb2ffbad60899312a68306a3018e2275d41d7c32f7000b85152066692b816f7712dbaced8b,
  0xb462a32a00035043d795a30626917a5ff4c9b792564c00182abfae4c76002bedfdc22b3f0f0005c8ba70857d000b1d665d7ae0002cae09ba0ad4232c7b23b8e69800d002eecac8cc12ad6e804658f64771bd300026c06d70,
  0x9d8430b96d71d33594a0356f6f283acd6000f4a2382848c8ce8ab55455b5c0010fd8e6a32a1a42638a6ffbad60989418e225e8ccc516c700043dd61a45e60585013063fb1c0010fca869098e29bff93312b80c45930002f3
]
private def chunks0RR_4 : List Nat := [
  0xa590f919cec001aaac4570bb026de986607bb1c8780d3509a32a64c3484c4dd5f0c537fc5d3ad608990e96253065d946031c44eb97a50765ee00170a2a4093f810df712dbb3266a0959866c2a96434751138d31064d8f35d,
  0x552a026b95605cd36aba0b60e1528e15c6d89f5141fdc6ce35bfaa09ee4a053bca3172568c11aa300027dd2c3c53dc002d47586ccc3b6c670dc54a136284dfd05cec254a663ecd23be75258cf73ca9be7420b0013e4ef875,
  0x1a61cfe889444c1d9037f45004d840fbdaf3867b98b5332c67e1e59f8000940a78fa1e8f14288b046b6b8007586900b13021ebcc50316150274256b0c7f90b21e40c8b907238126a4e3b8232dd8ec785333ad6ad090b39e,
  0x69bac025640c8b907238126a4e38e670405c559cf32d63c3885333ad6ad0a6bd0fbe0a0154a16a303a67e36c670dc426a9426c50983b7f36682eeb8fa2ef3b23e8ac53277c3ac2896246919c584160004ee3fc84bceec03d,
  0x28ef0dd700075cd69ad000d8e3a83710f62d8ff2a64226190f58640c8b907238126a4761e7cd600026d05ab1b2aaed5c602c0ab5905800ae17604dbd30cc0f76390f01b623554d67586918b2f3c7e058540a0c844c04ee43,
  0x9d8001662cbbb1358005ff02c691d7000d8e43dd732fc442a331da362d8fc4ebac26190b2184a210d375864066b915b9e416cf91f8201271c29996b3ad6b35db980075c2766b04a75c003638ea19a1603710f3484c532167,
  0xd8e43cc5a687586918b2f31504200c31e81a388748d03a6f835e8686133b00010f6981a42c3aed8f3b18b2f3c7f953216437584c3201081279158f6411d2340466477bd0bda10052287c22fbde00069098b5a28e5840ebfb,
  0x7aeb88780d1f2c5b2a1301f5ac276000be0162cd55721e0f406b4c9d8f787c8fa62cf780033a21ed302c59ab2b55dd76c77bd2409dcfc26398f1132f19aa19ef0005e7951d62852112a18f1541c4342194fc0017c034bae,
  0xca82749832dc8590dd604ad60f7b20108c8ac7b208a6c8ee38093de000161d76c721e69098e634c851f1132f19aa19a300075c43d8b2f3c7f9504e93015190b21bac094d37586402105bf22b46c8391c09352e08cb596800,
  0x95ac320108c8ac7b208e21d234323be00241a1a930936e74ce74507bc002ca6db9f8002cacec07aebb6390f7bd66e6a9b90c1808d2131cc6b7132622be0cbc6c1327bc0016d59507aebb6390f6e78096e5f068cc5979e3f,
  0x5e78ff2a09d260cb72164375812b586402109ab22b1ec8391c0935271dc105339e674a5846342401c16f83c450aab90dce5a30002ab83d75db1c87d95577669ef6055b97c034cfc0b0d198b2f3c7f9504e93065b90b21bac,
  0x9026c8780d4177a6f46d3bdb09a1ae98a75a16c46aa9ad3b1ef706577460d2131cc660dd63ad608d6b111a84d0a301882e65ee01bb2f41454838136e71212b30cd8cd488924b21368620a135d9206490580075db1c87b16,
  0x68535c6fd0fbe1b6d4b26a401c1505800b2b0315de02c0ab5b6d80075db1c879a426398cc1bac174eb58262235193018b2f700ddaf82f43a493e90702cc8aa5ef595818aef016055adb5c001b645aa5a5abde0000f5d76c7,
  0xc804213564563d907238126a4e3b820a673cce94b08c68480382f070015aeb33a4dae0001ebaed8e1204d90f4177b8336d762cbcf1fe5413a4c1968a8c8590dd604ad619008464563d907238126a4e38e670414ce799d08c,
  0x5e89592cd20e05991572af977c2c002b1d55c1ef8577c775f55ff0a000ebb6390fe0e69098e63306749d60ba75ac13111a8062cbdc03765e893e90702cc8aa5ef707000ebb6390f62cbcf1fe5413a4c196e42c86eb0256b0,
  0x5c8ae3056aaaef5f785b165e78ff2a09d260cb72164375812b58640210a154464563d907238126a4e3b820a673cce9572af118d090da1e9d5c2c0003d75db1c8780d3484c73198338075dd60ba75ac13111a8062cbdc0376,
  0xd0ab136e57ed4584038bd43484c731a642d7888b3b2f1da3a9e420b0001b9d76c721ec5979e3fca82749832d15190b21bac095ac320108c8ac7b20e47024d49c77043b02999d08c9ae3a9ea3d40000f5d76c713643ef83c4,
  0xa75656e96985717a74d602be2b7434bc4c0cb82b23125af66ef785868c19b26316c7e274981bbc8590c256b0c8191720e47024d48e99b782282c0003d75db1c2409b21e03505d6ce15656d4abbe17033016050dcdcf445bb,
  0x6713d09b2196feab40058f400a59353c4c76aff0c28555c86e72f0d001aaab65ef748b22bf59d57fbdebef0c00163d58d87d556215dabad8586304e07bed7715fad67495fb8580007aebb6384813603505d87d01a1558e88,
  0x41763c4dab1b0ead42470bb23b8c1ebaed8e43d8b2f3c7f9504e93065a2a321643758129a6eb0c804213564563d907238126a4e3a61f0414ce799d296118d0a6ba005a971074f0ce1b7737bdf53761986fd2255a13583987,
  0xd8e1204d90f41763d58d88d5561d5af0bb23b8e762ad3484c731983758eb5822646b5888d42685180c41732f700dd97a0a2a41c09b73890959866c66a444925909b463c620a135d3252416a0dabb054a3f5dcad8b1ca9000,
  0xb2aaed705799aa000a955809026c1ea0bb2aab742ab8a7580b02dd29aaab40003d136120a920bacf562c3d78db7032f75edc058161acd555a002b3d5856361ebc2b5e0f646fbee358fb4ef75edb3b359755c44160001ebae,
  0xab0ac755587af01195aabbc1381ee748cd28548666f5bddc19659520017dc4dd8b5d5712b32cc2a400371ad4b8973d6d56b5d1ab22f2ce1360001e89b09054956cd556361ebc04656aaef83e09c0fa52cced3b3a1200058f,
  0xc1381ee748cb3329f7bdf5b1626c4d8005adbd6f770659766400046b0faaaacb6f55bb196a8cc06eab400558ace54aacd22a75a17555786debf36357900174963e98bd348800589ab2ae95f609c0edbe4646d5f8ab400567,
  0x171c2efb5c0deefe2c5ad41360011fe3d630055832f3613889ceb601b2002bc89bad9abeccd5955b5d342afca7574a3f5721b226c006af563b0b555f0dae682e043594f7becc800af348a9d685d5561c232add84ad55ddf0,
  0x3ad10def800d0a503443f40a0fe00056247e367759a510d888d12fec7abf402121632c604dd8fb2ab82cdabb45d61eaae85280b5030e88b34341efc5f0a0455fa3060012a8e4dd755a002bc89bbb158958ec2b0f7c15aabb,
  0x4aa75af80b8beb1a1f11153c410931bf40ca3d094337964448328004d4695001467898ed5fd7dc3d5b16ead0048a150dc767f0002ebd58ac48ff759a510cbfb1eafd008486cdd9a6ee8b86845f22a015efbf8d5555c74a55,
  0x341e8481b242d8b30a9864851feeb34a21b111a25fcc371fe42268ed6e995cdbee5dd0e3d5facb1ce309632c61ac82f688c0595aad60d562b1302308305b68a668fba4025d77beac442588d5561ec8d570a618474bf8,
  0x72fb7dd0b2c7383c5a20c1602db59592414cd1d56d62ab0d8d830655a83f0ca55eb9b64648ab528163ecad9bb11aa85d93f6ee8b959c381c6cdeb35775965810b280a7169d021574ef1e424000220954eb4c95d45921b337,
  0x54a52a2fad40c2454f156107e1949c40c2c085b016e2904ae4fc6068f81bc9fc040de00074a553ad10c3280007a034243186338f51f8d924269775804216c344362262d8fd853093459097eafe6b24d26182f76bba6e995c,
  0x1e24d090b9c7426c4d28e94aa75a1f8c76343e8fc42e1896515cae2c04092e7a854371d8fc0002c930054cb225a4baf81f800163ae283f1704e0718006048ff759a510c01090b1963163ecad9b564ddd175bbda16e95b8d0,
  0xdbe89cd8cc366e3a52a9d687f1a06215e85c5780059fb58b2cde9d34a12f922246bd77bf2f27766e00301024934a144e607c110e17589c0009a8d2a0028c010719f8b8955c1f8b8b291b754602048a150dc763f0002eb910,
  0x34bbac0210b61a21b11316c7ec284eb0934590a61aad5fabf9ac93405eed774dd32b8e5f6fba1658e71138f168830580b6d656490533470de5190026a3f0b507e1944c7270f109c573741baca901e8c8af24801e00159121,
  0xbe1c1eacef7aaaad6c59f80001a4e98e57966500010fca8eb1352f3150a3ac75c5b83a23839d4d0a4e2fa57781a58b6e0289445780008c2ac971c5c8926c7d5bf8fc00043d969112622700004807a0358c319c7a8fc6c921,
  0x14cce8464d73283a4eb5f0797c1c13df586e86496ce44640001e80f21e271a610c262ebb1fe425e7951d6108e0827425643c8191720e47024e79c5d1c60ec78546c7912121c70a66742326b8c7362c02618520f8b50af194,
  0x119c1054489600e2c9b37f444dc4244d718ea3cd885201a801351f8baf3b0dc97790b1cc1f8934657149c7073f0001d710f138d3086131c7f90979e547584238209d09590f20645c8391c0939e52c9a947a00150c7b63b8e,
  0xda01f00058f01e43c1ebae262bcf2a3ac2102742563fc85b1c2400dbaf66a761b92ef2b41f8d02710bd0b2a91594195680007a03c8789c69843098e5475c2742563fc8590f20645c8391c0938e05db1d79bac210c785333a,
  0x13a12b1fe42c8790322e41c8e049c702ed8ebcdd610863c2999d08ce082a244b007164d9bfa226e21226b8c773ca3cd8cc30a47e2c7d950f8652f840cdc4b804f4ec3732b5596d0b541f000595b1e03c1eaad0f8b51472a5,
  0x18e7e0ca595b1e1f09491405d2258038b26cdfd1137173ca3e61d9b51cddecc6d09d85dd52ad407e4e10b2a991446c81cb566e002cad8f01e1201edf0819b897009e37366d596d0b547e00003d01e43c4e34c2184c72a3ae,
  0x432f2c498279de8c8006c718e6c4294043297c2e070787000371a8e4916415cc04000714e4dd77e80000783dd8e120291b121e271a610c262bcc5465475ceb08409d095c118f63fc8590f20645c8391c0938e14cce8464d7,
  0x66e9aa1c4ec2ee8cae2a8eb1dc1f445f02717cf42d773a9b720682801948c3e00021e271a610c263951d626a75ca3d002f31504204e84ae08c7b63e3fc8590f20645c8391c0938e14cce8464d73297c383df6bea3a4eb232,
  0xac2a61702bb9b553081a60929514939c8000fd02403d01fb1c8789c69843098af3151951d73ac2102742570463d8ff21643c8191720e47024e385333a11935c63b001f80b9cf1b10a4035c5c8926d471bfb07444dc43e114,
  0x1e43c4e34c2184c5d72f3ca8eb0847042ac1f363b1e13a12b1fe42c8790322e41c8e049c70a6674c0091b3830cc1c09b08390e785404d118889bfbf41f8e34245c551d6381f938e0f031402a9b2a7e2cd701da16e9bbee2,
  0x1e43c1e89c698120293aed8ec00d890c262bcf1fe5413a2a32164375812b2010851f9158f704c8255b2381271ce785333a11935c6387c246ce0c330709a720ca5f03f0a5b83d59bedbdefa8e93ad135e58270f80026183d,
  0xd8e43c3e6bd3484c731983758eb5ad304c446a14602e062cbdc03765e828a907026dce2730e6a310c843e00007a03dd76c721e2703e3163484c731983758eb5ad304c44d04d402e062cbcc4af46dce245166a310c843e000,
  0xd1f62f68170000123012b9c0db897003d01fb1f76abba49556b23125a9760e40002c21a472bbe30c00087e63c44cbeacab12477c0348e57b648c0018321e2724597c3d0f785b84477c48c001022344b5ef09c0000f407bae,
  0xcc7889c06c7262c1018bad65edd8c19a85e94838128c6b40b9b7661492c79c4a223681283e4d86bb990240c74c8504069761f22e8293be204271e5d8fb2b030c5602dc4ae543ae013cc4f031922d11be541703910a86c0da,
  0x62eb5bb183350bd290702518d681736ecc29258f3894446d02507c9b0d74068f92e03a6fb7073a565606602dc4ae543ae013cc4f031922d12a1192bb391038d81700010a86c0dad1f62f682320017c00790f07aeb32a3ae,
  0x4c850463986be0a3330a4963ce25111b40941f26c35dcc80347c8bab1f656061d249f80b712b950eb804f313c0c648b44a8464721491b044d2c8b800001e0f7638480a443dd6654262eb932141cc7889978c730d7c1c0304,
  0x263b1dd7663c44e00c1b04062cbdbb3ad350bd290702cc8d681736e09031d3214101a5d87c8ba0a461af8170247c1c9180001ed681710f7580f72a3ae262c1018ec7cc7889c032f6ec60dd69a85e94838136e2e011024052,
  0x492c79c4a223681283e4d86bb990240c74c8504069761f22e8b858fb2b031549d249f80b712b950eb804f313c0c648b44a8464721491b044d2c8b800075c43f31e22700dd8c1f071397defb48b4325c00000f21e0f5d6654,
  0xa4031d4658fb2b033016e2572a1d70313c0c5a0d82ba577582151939508c86e404360002aad64dc6b60c93129517616a1b000048c0790f07aeb32a3aecc7889c06c7262c1018bad65edd8c19a85e94838128c6b40b9b7661,
  0x6080c5d6b2f6ec60cd42f4a41c094635a05cdbb30a4963ce25111b41459a99084a0f9361aee6409031d3214101a5d87c8ba0a45c0d8707139566e2df7916864be1e895ef786e4377781f83037bdc62d6c5d5556a5c00031e,
  0x2717c1589b0aee6c0005d794a6491900056231c291b03917614758e5a9b71242b957b6d0d80001b8181de1c800012863852bad010c98dc91f1de143bc4c21f81db7ba8c2d4d800024603c8783d759951d7663c44e0363931,
  0xd8eeb898b0406398f1132f700dd8c19a85e94838102e6dd9852484a0f9361ae9232e04e2fa5f3502e25111b42c48cab1b1e1459a990e6409031d321412ec2e829296b6e574d842aada3715fae780982b068d677e358005f3,
  0x9b19a9112496bac84da31e2465c09c5f3be8a04b12321ad63ecaae0dc45da153bc5715dcd8060dc775acc2a5326aca47dbc4bc5224c8d600166d476dcb766c0000dc1b4a3952ed02ec001ad3ac01eeb54600d07a43f2a0f9,
  0x2ee80d52ad407eab49c11425285954f059146408d90396a48c003666ce4359c1f930e3e40007c09003c2903d75db1c8780d758eb5ad1a8ca8a30170f926398cc1b044c98881894165ee01bb2f418e28a907026dce2425661,
  0x3c1eec7090148878d634995196bae260d357990863c3e43e6c515027425704613ae1c70a6675ad66b8c73627e0ca595b1e3f1c6b87610139bf82e68461db8b9ed618ff21643c8191720e4798766d47404b77b42dd4ec,
  0x56b0aa3993c0c60002403d01fb1c3e0d6d8a43cd22f3151951d71082602742532d69ac787cf04613ae1c70a6675ad66b8c76846c42958fb2a7e0ca12338b74b71dd7b314e952ab2d0b682de2cc58b67ed41389957a32c123,
  0x3297c383d59bedbdefa8e90da865ee3cb56a67a7a04e000ebb1fe4252c43f2a13069abcc5432d0a57154758ee0fa22f8138be7a141f9d4558b520695e0180a08a50e2780003a338986714caee3bae902788631b9389eb92a,
  0x9c418c0004807a03f6387c1adb14879a45e62a32a3ae2104c04e84a65ad358f0f9e08c275c38e14cceb5acd718e3f1c6b4273dac31fe42c8790322e41c8e6c66185201ae1cc3b086d8ce03a04e17edfc91a004d4a583193c,
  0xaaa412e0194bee9463452b1681680010fca8eb8986b05e62a38386bbe1035fd903208003638c73621483d707be06514758e271a201fe855a95dd246dc572af6da07a00043ee2994bed7d47486d86ef2c8207a0001e8498ac,
  0x1f3c1184eb871c2999d6b573c2a02730709a571a136cc6cdfe618746103ec244d718e3f1c6eb0c7f90b21e40c8b9072395636214806a004d4a583187a954656e96e3baf4e8322a0d0aef2a44e224e4482d1e28b54315a914,
  0x271033016e2572b836b606b3b6956b9bbbde1986fbca01a002cad8fc7f90887af321014a55195dc775ecc2a51b8191502b27796f09da2f85e240558490920000783d75c358d209d09443d7990865a1f362ec7ca84c1a6b1e,
  0x1a0f42400f21fb1dd70520f8358d26c55e79504e93065ac2454108094d375831e1f330cd8f042adae1c739e14cceb5a8fc68535dc68c709cc1c3a04d610571b60fbc6cdfc2d58fb2a7e0ca049b37011475bbda0a956a03f,
  0xb1c4e3445bbd0aadebb849000eb90026a52dc1e7155453c120000c70a41280938e14c03d0b280553b2e3be4823574738d5c15a0f41e5d47788e4895268b03a40780051d63addedc07a000639b10a57c0ca58e2700fc07800,
  0xa590fd6e9e923772a9e80f00161d8b18760e7f42a47d81a3c82d0001ca74c34e88a7413ad49b70b0f3827000ba5a62f49bb0cc37e8784e000121d76c7092859402a9d97922ea6aebaaa7c0795c01e000639b10a57c0ca28e,
  0x261b1d96b4d63c3e78209d095ac321e40c8b9072381273ce385333ad6ad08bd04815135c7e02e2ac03ddb55853db2e805f0ac61a4e98e558c13b42d88b0f8ed66d6dd84169b63386e24da8e2946fec1e7d9c736677c3adcd,
  0xc8b9072381213a129c70a6675ad5a117a73ca7a800a89af622c3d780d274c72e3b59b5b76104e60e1342a36c81a7f47918b8de1380031601a71cd9d9181bb4159850b78f38db84e000034cb3aec7f90887e54758c5979908,
  0xa74a7b42ecbbe0138291b118e6509c5f4be6168cf9032ff1dc07800be1034358410180a183ce630ece1b89620fd2961f8dc2250a02d00001b58d635f05e665887e54758ebb1fe4226042196b16d8ed358f0f9e09ac321e40,
  0x9aed087e39e2ac67c819d42fec1f2404d0d62d0ae53f4a3162930dc09c0000699675d8ff2110fca8eb18b2f32104c363b2d69ac787cf0413a12b58643c8191720e47024e79c70a6675ad5a117a0902a26b82e01e716e95d1,
  0xafa5ccc5d6c90337c428a7859bc8715ee0f4002b1ac6be01481a001af14231d81859b5b435800082030145100c80018b10f5e62a32a3ae7584209809d095b1d96b4d63c3e7826b0c7f90b21e40c8b9072381271c2999d6b5,
  0xe09ac31fe42c8790322e41c8e0484e84a71c2999d6b56845e8544d773c6582400f1f574ae8d3a53c45742ecbbe01903587a81a74ebc138be97cc6384909c03c00563298b1af810f684ebb639b11e5aaabc577c76b34a6d6d,
  0x53d4029bb8e05c422711e1a191948a9e82351dc3d0270196ca455add8cac83d00001afba9ee8ada1544e386260e1e8002004d4a5a7106b0015505ca9e4009a94b4e209000006bae21f950982f375842196b16d8ed358f0f9,
  0x21ed08bd09d095ac18b643c8191720e47024e794f500a6ee38171080f44a61a11a8ca786398fad15b42a8e8cc34b2b47690d081e80000db42b1af4680c17a0d79bacc7f90887b422f4274256b062d90f20645c8391c0939e,
  0x10a45094c653d046a4547704e67a9ed3232006de701b000049c710f86846896c653c3214c801b7d60168853904e679e7085000b1af4680c17a0f456d0d1965b4761a595a134807c000036d0ac6bd1a0305e835e6eb31fe42,
  0x5346ec939123432c44a808c7003c00671ce9a0ad0ebc04e0000699675d8ff2110fca8eb18b2f32104c363b2d69ac787cf0413a12b58643c8191720e47024e79c70a6675ad5a117a01e1205429ea6f40035da10f41f0dc8fa,
  0x75db1c8780d32cc5979e3fca82749832d15190b21bac094d37586402119158f6411f391f8201271ce785333ad6ad0a6b97a01e06ee8e71ce86e47d68276d7535705236231ce3b070c409d0026a52c1aefdc7315b1108a3bc,
  0x492c79c6a223899c73a682c27552e8a64174a58db22de0eafc4e703037bf313ef1df55b00d800ba23eb38e74d04cbc87bb6ba9ab8290c7282a7eae4447acf9dbd9bb1a4780b8c3e794460f2866857236f00e90fd7d80d800,
  0x3ee246dd0850000e00d5bc0f40008a1e17d71cc0c81ab74188000f52e8fae398190356e82400001a03c879a475c4c5826c7cc7889c01837580c597b7675a6a17a520e059901e35a05cdb8254d8519985c48a2cd4c84c435d
]
private def chunks0RR_5 : List Nat := [
  0x6ec6a17a520e04a31ad02e6dd98524b899320a1fd838b536f378a03dfd26f570a70000355124237f2e448000ce39d3415d16b4eb45d3acb4209f7e0d8b1161d331428dfc0c948858e67dedd5bc19a161e00850001e9f5bc0,
  0xa41c09b76617122897ce71ce9a09321183cb21cffc8e2be29c3d3fb050246dddba4061e8000914bcf02478ae282ed848800c27551d71835c79c73a6823ca460879a41744a6439ff91c57f63931608eb018badcc788997b80,
  0x71228b35321310d747d222368be738e74d0584eaa0ba32c06c2406210a74927aa95c72d44807a9886ee225eed5dbe9666fcad806c001a41744a6aa6135c643c98bae306eb1d6a8c6b40b982031d8f98f1138065edd8d42f4,
  0x5295aea24d45d88193c8232e5786771c10570580d80001aa74e1a5997412000627ba3bc6b66fadb40f00000d01e43cd23ae262c1363e63c44e00c1bac062cbdbb3ad350bd290702cc80f0e25d14c8d681736e09536146661,
  0x348d681710f758eb898b04063b1f31e22700cbdbb18375a6a17a520e04db8254d8519985c48a2cd4c84c435d445990069c4ce39d341613ba22e80d9782ef756adb7bdf989f555874cc0f15124237e1237d56cb07846aeac7,
  0x4670d57a5997408c0029636c8b61182b00012a6c1886baeb1d6a8c71a88997e71ba22eb7e0d80c189ec46aab0fbe8a1266ad960eae8238de5ca6a29406adedeb075046000251773c8def0e2947314200922a6aa08c0000f,
  0x1f406c1184876dab8290c72835722207510bc1d5fde0bce61b505f677eba70800f0001ead48850005603a875000add595bb0f4000330dfc9e1d4000f52e921c31000df80f02400001a71338e74d0584c5d2a24846fc15ebc,
  0x1881941180010b6a6aba2e564ddc9c5bbb741946781b000034cb10fd8eeb8079a426398cc19c4758eb5ad3044c988ae8e71aa984cd428c05c0c597b806ecbd051520e04dbb323890959866c66a444925909b463c621ae90c,
  0xca246bbd66d0a6f74428e564940e9da997c9182400034a1eaca2b9d518081221b50baec4880034a0feabd94573aa301024436a175d865001550d29380476515cae2c040930421b50baec2400044e758749b14ab0fd17377,
  0x59b5b5b193f9222b80056cac755188c4c168002ac554be0b93052cdadb5f5b1d7792250057000aa97c16e865815821722e2ad95996d0ad0016a6ca2dd0cb8216d2e2acc29c00024c046950da85d7619400554be06c513848,
  0xaae0d064cb187c2bc0600048691af70d2001552f81a5d555e056d57c76b36b6d7dd85811e23752cc86f5d8ad00158eaa5f0091560576aa1695d2b6acdc157c972048000d8ca0491168002ac554be02b4570b46eb2a4b302a,
  0x612d817f2fd614c598cb186b20bc90b0dc7f9089a3b5ba6571cbb2c688305b68a6602cadce3a1dbe034cb17a1fbba53189db434e0241c539374a9d68515a6c40d9be1a40308319f2ff1dc0d80044f58ef84be4a00309c40d,
  0x36238a1f0482092fafb1e82349423bdb2132ddc62450208002f65eb5b64140004848638a5f1e82349552947795c26565455208000ce9053ad2987e00058daf2e89c51ac002aa56358c1200000f47e367759a510d88b1e90b,
  0x4aa3a62380f001560d2d382178ff2109dbed5ed2836388f2469b8b31e84a14d4d22460007e1d3bec3f000680ccf9caf41a50914e053124243b7d319b144e246b790548638a1f1041f97d8e9db245cddc6244220800121a27,
  0x630c671ea3f1b2484d2eeb216c347e97a10d8898b63f614c25b06425fabf9ac93405eed774dd34c6571cbedf742cb1ce0f168830580b6d656299a381b37e1229c0d6bd199f406720f92a882558d5f62355243ade3887e123,
  0x888215d381b00003407b83560713573b647e43f1262265ee099e3b3bfc21c75dfc0e5855d5b32d46bcb2cb9202ec8999b8b17cd298f1117621358708861e0c9c693a6bea4f38e74d0584effabfdffc02223a7036000cb00f,
  0x7579c73a682b615530a9d249eaa4480d600003407b8347e43d58624c44cbdc133c7677f8438ebbf81cb0abab665a8d7965972405d913337162f9a531e222ec426b0e110c3c1938d274d7d499c4ce39d3413b6d5d5700debc,
  0xc44ecefe3ab65ee0aff087665a8d796590e4e480938b09ac38c3b541d605d9133317cd298f1117622218783271a4e9afa931f44ded85541204b421aab8053316504300003407b835607100defe0788fc87b3cc49889d9dfc,
  0xad670969d66ce9a0ad803c5446fd21587762ccdc584d61c2218783271b7440939030ed50c917ac2755021a4c974a7157aa7b06a50fecdf9a46282180001a03dc1ab038806f7f03c37f9c73a68247e43f0aa42ba21819e624,
  0x1d605d9133317cd298f1117622218783271a4e9afa931f4e40c917aaa97feb304320466ceac77bea5f42180001a03dc1ab0c4988997b8247e43d9e3b3bfc21c75dfc0e5855d5b32d46bcb2cb9202ec88e201bdfd89f38eaa,
  0x67988ae8e71ce984ed83b3d057f1d581bdfd89c1e24237ea8821d5dad9be8e1aaf4b32e8078001ac03407b835607133881bdfdaaae8a3f21f8559e624c44ecefe3ab65ee0aff087665a8d796590e4e480938b09ac38c3b54,
  0x75b46d97b800626a1c0af4e054800a800216055d7624678eaf115fc7662400010b02b9385d1a4c9ae0f235b0c9410c002a255f2e80d800216054509a4262eb9d6304a0e0c40780001a03c0680001ee0d1fab021f857121c4,
  0x612e3db00d9628d6417ee94eea223d0d600006d5801603600087e3f5e6c59cb09dc87b1d96e54095901a63ac2619148434dc82c7b238f9025c11cf01b00042ce59d902a03d2125908606c48396cc660cd2131d8f88981bac,
  0x1f800357d6cba384ddb627079be80a8d60000558b2f3c7e059c1e42c8635b201341799146ce54c83b1d96bac260d318f277510d37238f99d2049c5342683ad40a80047eac00b01600005579e2262c06d8c319c7a8fd8539d,
  0x1208dd27a9e5532dcaf000d5e35963574acf5b02393f70628558090c3a10c9f800e143649f800ad8b02b3ae4748b12d613c00159eb660a5c8b0344685d555f9d22c4b5848c005a9b4cad47e800c14b3969dd2a75a175557e,
  0x7584c1a601bc809cc8434d53d9158f6411f391f8201271c2999d6b568481f65970000579c18d9d8e034078433a598cc19a42628dd27e22606eb1d6b2f7006a018af4a41c0b3229e5532dcb800001a8fdd701621e284219d2,
  0x5c84fed0ef756b6749f800acf5b1725f0d5e35963574ae23f56013fda1674af3832e043cd2eeb21653cb03186338f58508640e85b11316612d81ac82f507ba63ba7327e000af3831b3b1cb83165e78fc4ee5465b90b2184a,
  0x866d84823745aa794b4b3316002e96982f400342e81d114eb3b5d2cf5a374368bd065e0005f0bec578bb0002bc5c1c190f34bbac8594f630c671eb0a10c81f11316612d81ac82fdd29ce9c15e0015c7578d658d5d2b3d6c,
  0x3484c51ba2dc44c0dd63ad65ee00d40315e94838166453ca5a5993f00062dc18471b3b1d8b2f3c7e2772a32dc8590c253ac260d300de404e751c8429ec8ac7b20e47024e385333ad6ad090386b3200002380d47eeb80b401,
  0xcc660cd213146e8b711303758eb597b803500c57a520e059914f2969666400000dad959f578d658d7beba2db9cf5c47e92359a4fef1e10d08e916258d596b4eafabe2ec5e2bb95eb4211cc5b831b3b1cc800f0866db31983,
  0x15e2ac685a454e8c80001ca74e283ce1fe00ed298b00011cc5b831b3b1cc83165e78fc4ee5465b90b2184a7584c1a601bc809cc8411f53d9158f641c8e049c70a6675ad5a12070d61ac0018b70611c6cec701a03c219b6,
  0x6aabd0bd2230067ce9053a50cfb4da702d0a30cb7b89d555dd8f2113d438a43c5b23062c001147063640913faba1aed095ebe064034ec72184c579e3f13b95196e42094eb00db8e4e64214f31e1c5b95a1207a0062e1918b,
  0x68d4eade685b11aaac3d77c7699959acdb3b5b529283d848aa8ad914ea64c003831b3b1c9fd5d0d7684af5f032039409069ac6450f098b6a41284e80fcc660cd2131c44c0dd63ad494585c04d83500c5465e9b4b7b5b6b8d,
  0x1ca62cc990c3a64c579e3f13b95196e42094eb00db8e4e64214f70463c38b72b4240f402274626f046259c3225262c003831b3b1c35da12bc642f835209427407e633484c51be22758eb5254d8350a32f4da5da6e35aa97a,
  0xa756f21968523162355577c770363122459a8b01a57dbc74be67aa81ec000e60667a4658003831b3b1d97e2205b98ed189d65aeb09804a210d49c770463c2999d6b59ae654003831b204b6393faba1aed095e32158ef800d,
  0x2b8a0f6122aa2b6453a99300190b21e45c8062c0013faba1aed095ebe0e0c6c9900d3b1eb180d02465472993316430e99315e78fc4ee5465b908253ac036e393990853dc118f1561c5b95a1207a0065af4da52f46dc7b1ab,
  0x326cbc7b000706364d23ad7586a0c1b03062bd29035a05ca3331e2270003d1b931087b1c35da12bc642f824abd3697699932f4d1a9d5bce05a15b7389cd562355587aef8ec254d8cc2889cc266566b35c69b4c39676b6a55,
  0x96ea0d1d4dc33a001c18d9d8e64c7b31601f98cc19a426388981bac75ad6997b803500c54602e5e828a907026dce273504a9b198590b5d3103d8003831b2d31969a4262990c98007064feae8f6c8f904c5e3fcc64c71110c,
  0x3a6d83211ce5fabf9ac9341c40bddaee9ba69ccae397dbee859639c4a03c5a20c148cc05b6c47656490530e91cac09a3b1a102440ce92e16d1de66a835b7590cf685a75488570b457d6247b000d555dccf000972a6673505,
  0x222c3c1938d2744ddafa932c2fc107de9b4bb4cbd70980b4eade2acd0b622c3e3b566b36b6ec23faa52c8cf94143d80013faba1aed095e32158ef800d7063d89090f34bbac85b0d29ec618ce3d61421903e2262d8fc4eb09,
  0xbea1b4b2c053aafc1651eb9966c00006942e585f819d0004feae86bb4257af81901ece091fbae02c43dd886967828421e241218894f32f7677f2ff0720d021d0bb4a6643ad99ea363cbc8ade59716e48268be02ec3991088,
  0xc7a36578af0216cacd80001ec4feaeac6d8d562f40482bc035c123f75c05887bb10cccf050e241208df113b3664ccd7d5fed461c907af263ec7b2c95b716e48268be02ec39911871104458783271a4e89bb5f526676fb6f7,
  0x5e78fd9693021062d8f34dc823887ce4739804a8799537a0037bdadd17a3742690d22b2ac5e92376001c123f75c05887b3cc4988997bb310f7f8dc8003603af111b302d890d8000c44e0f63b1873a6897f1b30006c1c1ec7,
  0xbd1a036360bb0f563419b0372e0cdd9bd630c671e8d92426977590b61a21903e2262d8fc4eb0a61268b211d3398bf5ac9341c40bddaee9ba69ccae397dbee852824388f4dc59a9a9723d8001b970643c3364c326eb0d2316,
  0x37a000dcb831b2487759a510cc3485e3fc844d1dadd32b8e5dd08f6dbe89f1ee22344bf59639c62cc28d8b0939c3892343e1924fcd80e93ac956239b00005daabeae5986c0001d34a12f89f80027f574358f6090b183e15e,
  0x1a6f9224bc4668d6e8a34471112ecebcdee2e0df000be0e0cf411a4aa5dafb5d1ce22e14069737b79c42d57d5dbe8df800be042d8b38397c7a08d2552ed7db38e13501a5d264bf37b79cee1dac206f8001a52ae8393bc79,
  0x87e324e0def58d74738d5c471ab8808001e2b6c70c39382000d2b832bc2e0b0216501747389bd4702175755c2fc002f83833ac5f8bb5f6ba39c45c160501a5cdede710b55f576fa2ec0007b10537f7c090edf44e42d8b1b1,
  0x4009aa3a1be0006c0829b9706367759a510d8f7111a25fa42d84b0a62cc658c35905e48586e3fc844d1dadd32b8e5d96344182db453301656d1d8139c248e847b6df44fba4d880dbe06fcbb4bc37c404bf5f6def7d474964,
  0x614c598cb18612d6417ee9362274069b020a404e9a509786faf78e108e5faaa06bb5221559023d115df4282300089e5e5a1ad011d58dd1aa80151c407d5c0d2ae4449643251a0b38b611c001a558c55d07277ba28e35e146,
  0x3638ff2109d46666b42d77122215661ce01803000688a74a3ae92383340009c2279788ce5f1ce33568042d1645d5dd2ed1e202000dcb831b2487759a510cc3485e3fc844d1dadd32b8e5dd08f6dbe89f1ee22344bf59639c,
  0x688c049232b182db478ba1dbfba47b00d0d653d03a73b434e2f9a83018418bfc77018000d2da140e53d39d382717c0020a644ec58d89010193d61eb1a19246ebbd5794da1566688b40ac80600034b6850394f4e74e09c316,
  0xbc07387124687c326ae6ae59803000671ba36874b90120d5722208558e46c002ccdf579c83000ce3ab81ed5c202000119b970636490eeb34a2198690bc7f9089a3b5ba65731ee22344bf5cbb2c738c2585316632c61ac82f,
  0x743ba47b5e8ccfa00829ccce41aca7a074e61f0822c720800006667d0158f3915e0d7684060000466e5c18d9243bacd288661a42f1fe42268ed6e995c72ee847b6df44f8f7111a25facb1ce3166146c58480cce35508d8b8,
  0x19c5139b1d7846ed02b20f4ddd175bbab83406e441334003389ce1c49196643eab83248d8000186e5c18d92178f7759a510d888d12fd612c298b319630d641792161b8ff2113476b74cae397658d1180b2b182db478b9c,
  0x43dc1e54bf6410001937079048618b2638fc11800372e0c7b00d630c671e8d92426977590b61a21b11316c7ec29849a2c84bf5ac93405eed774dd32b8e5f6fba1658e701180c208b18aba0e4ee6f8cd1464009aa3a00c,
  0x816128983416a5af5a108c3ecc88cd0000a443cdcb8301ab1ae8e71057af35cefe0c0c5b2a32d80eeb0981b1210d358f0f9208000879b9706410e580f08660cd2131cc60ad81bac75b88a8d9a8062cbdc03815e9c0a9002b,
  0x32bb95a10c714c0b9a68f93639080d82d0a481caf27353d7c0249945984e2fa5f309d0342d06422a1380015ebe043f2a3ac4e6cb58b19f20613a5291509c000300d817a2f40010f372e0ef468020af6b11658cc62772a32d,
  0x62d8fcc5e41c8e049c732d5e6eb08431e32bb95a10f669a3e4d899a208148068e20d18e37985a0d613832000ba301e22060d5c168000f6018668825a1372e0c87e542602742519362d8fcc5e41c8e049c732d5e6eb08431e,
  0xaa984f82abfbc179cca6a0becf3174e102e0000dc90f62c64f1f98bc8391c0919518ee0f2a13069acb579bac210c787c9b10a4036d088533e5c2e8c07ab8183571700017c2bb99427067c0000c372e0c87e5426027425193,
  0x5e6eb08431e1f26c4c9e3f3179072381232a6688205201a5c07106461273b1c0660b41ac2704e0006e5c190fca84c04e84a326c5b1f98bc8391c0938e65abcdd610863c65772b4218ed347c9b1c8406c291700d69a94b200,
  0xea168000f6018668821b921e64dc1b165e78fc4ee5465b908c584a7584c00de41210d3723b1e0243e5c7195dcad0827671d0a1ad03a7353da229d5a1d96acae917a0936a6f4ac709c0007b31601843cdcb83ca84c1a6b2d,
  0xa41c09b766171228b35321311363320c73265042185201aa78af5f030c4e2f9d7707a2143d2ccb79635629b05c1b8adb2ae3aeaf66f1c20001eb545b9360000300d82a0ef03200037243cc9e71d0a1af4453a5645ead4de9,
  0x57faba22075bcf7835018677f7db082e90180007b00c334410dcb8321e13898e63c44cbc2d193385bfb5755c8882143a85a0003d80619a209684dcb8321e13898e63c44cbc2d1a475aeb1461836b40b9c000f6060c4d42f4,
  0x1206db7f62252d751d9b32bfda8cfdaf2cb2e2c26a9f61d2cd05007830138000f6372e0c0610f0a464ccd10409c03cc19a426398d81bac75ad68a0e223500c54602e65ee017a0c7a41c09b7661a3ac782d06baa984f7f707,
  0x3340000605ad8ee0d5809021f893113b3678ccb51af2143965c584d61c3d9c15fe3f610c2705201b9c6aa5d404ea7d052a93a493e0c4b700e09c0023f5f66cc2d0000d79c4060f601a43f63852706cf050ab07048b421e24,
  0xbf81c850af2cb2e480bb22666e2c5f31e222ec426b0e110c3c1938d274d7d4999a30e7ec2705204eb1ad095e384e9ef7da95b673433ab2b77b42dd05c37104813800be0e0af4da52f4a3a9d06942fa160f1c20017a082ba7,
  0x3183d4ba9b89413c93780c000acd62d76b1a4e0b2aea0d9014e2000be0c3acec1243016e0f58d0d24e0e1800bdf6a56d9cd0ceacadded0b74170dc4123840007b00c0b5b1dc1b825618931110f678eceff090665a8d8f8eb,
  0x7057ff12090c44ecd990eb6677f2ff6a363c1c8fdaf263f965c5b9209a2f80901761cc88c3888222d518783271a4e89bb5f526504cd027dfcb1ad095e385488343a72b6b329d6d3bdb695fbbe8d0a735592054256f0e21c3,
  0x47e43cdc816c4988875bae678ecefe072142241996a35e5965c9017644ccdc58be63ec7888bb109ac384430f064e349d35f5277f9c100cb437b8af3a741e560335f0320674138001ec0302d10fd8eec42904e706cf050ab0,
  0x1ab1b406afda55bf711b055c75d2b4b809c0011f90f37205b126221d6eb99e3b3bf81c850890665a8d7965972405d913337162f98fb1e222ec426b0e110c3c1938d274d7d49dfe70403013ac6bd1a02b7ba7d5409c0006b,
  0x2ec8999b8b17cc7d8f1117621358708861e0c9c693a6bea4eff3820181ac1384eb436a2d495ebe03dab6567246b91622cdc2009c005f00a47eca0885acc4e0b286942efa47b00004e8fc87bae1428dc0b090086a783580c,
  0xc49889d9b3c372ccb51af2143965c584d61d7f9c10d60a47ef7f5d4d5ca7d0555c83001c276bc10a01c0001612010d1f90f75c284069b645aa5a5984e0008fc879b902d893110eb75ccf1d9dfc0e428448332d46bcb2cb92,
  0x71a4e9afa9304f74738e74c27a080384e48472f7faa202baf37f06041189ec46aab0fbeab356bc2360cedad25d0bb14a1fdb19061598020a32c4d641059533a62a2c00400378dee74e13800027ce39d3410161208fc87bae,
  0x2617defa90869b3758f0f904e0008799365f88b31b16c7e654c5812c8391c03800018035c123fbfeeb80b1b921eec59e0a108789048622766cc875b33bf97fb51b1e0e4bc98fe59716e48268be02ec399118711044587832,
  0x4a57dedc59e012000d28f42e71c0b980070643f6386032601c6c0275e6e0007843306690989cb5e4909d63ad2a06a018af4a41c0b322a209caa4e924f97209c005f7bea4c82700000ee0f6390f01b88b31b16ca8cb6653ac,
  0x742cb1ce2381e2d10778c1602db59592414cc09a39842da5ce038390127f59e83e9309fd39492a4a4700480025044a5803e000c0492277b0f62029da4d555982447083a4a27ecb015e0f911c3bbb4b2804d91b17b096c2df,
  0x12001383018036e8e71ce984ddb627b11aaac3e8202ab1f7d566ad7846c1ad25d0bb2c62b358609d8c319c7a1686c8532426977590b61a55c4320ec44c5b1f89d614c24d16425fad649a02f4d0ed774dd34ee571cbedf,
  0x34a5190026a8e841000002707b1c8209100002424002706032f4667adf9c83587c2bd82c3d2c7d076c813ec700e14863ef2dee6ef0d55507200035802706c618c8d92162458b30a759ba41782700003004ac6d015bf55009,
  0x2426977590b61a55c4320ec44c5b1fb0a61268b211b15fad649a02f76bba6e9a772b8e5f6fba165889cdf344602cac826bc239572b356bdf437308cf55d0d42fba16500580de809001af36c0c987a6c06e2d5b90c4c8e000,
  0x722b85a589adaad966dbcc157c960039000009c18d9216c298b319631bacd2886c7ac27111a26b20bf74a8e0d7684af5f056409c5383900002738e8058c02400009090009c180c01a0e5635d1c2605448b186338f42d0d9
]
private def chunks0RR_6 : List Nat := [
  0x1be395d624a348d358b2f365a4218f0f93a66581c800d0b4ea916880121aed095e0196a001383630c671e85a1b2484d2eeb216c34a7886c44c5b1fb0a61268b212fd6b24d017bb5dd374d3995c72ecb1a20c1602db5958a6,
  0xb78195702c58db6d832800be0e0c87ec700e198c98df14eeb0d23165e6cb49810863cd347c9ccc7143cc80a7001b1c87df0ca993098d780ea29c000090d7684af5f00197b801383d0ba229d52251c0e487ec700f93034993,
  0xc7a1686c92134bbac85b0d00853c4362262d8fd85309345908e62fd6b24d017bb5dd374d3995c72fb7dd0b2c738349a20c1602db5958a60ca74d280b433daa8568e915c8f6228390006c51393f168002bc138be75983d1b0,
  0xd5d572eadd4de2e0c06b186338f42d0d90c2484d2eeb216c360a886c44c5b1f89d614d83211cc362bf49a407192ed41a5d32b8e5f6fba1658e70692279630f85786100003004dee004e0c0686bb436a0af5f007229d8c319,
  0xa46c4ca0650016a2d4839ad779842acd2460e4002c4acb79d668390000241ce67d0158f3915e0d768404800018026f70027060e77886121fb1c0386632637c3ab4d262c5979e5465aeb08431e1f27331c0390019c6e8ac7,
  0x1b209cd2eeb8cc2181380070643f638070a464c638ad0cac589894330c2b800383d8e01c7290f3261a45396169a4c579e5465a3e5d631e2102b400383d8e01c6390f326149df53b2824c579e5465a3e5d631e21029c000c7,
  0xd05552e880c01a74d284bc37c8e0bf5ef08fabaeaddfab834c748c98921ac00009004e0c0606b0721216307c2bd7a3406afda57aeb7eb6c16b283d683b23a4ade5a0da0b1745d9fd1ba1348d55def5f708ac1bfaaf6c98ae,
  0xd05552e880c01a1acbb1bf9786f91c17ebde11f575d5bbf570698e919312423800004e0c6c921dd66944305a61a42f1fe42268ed6e995c72ee84048271adb7d13b2c614c598cb18c7ac27111a26b20bf74afd36227738e74,
  0x34b9c73a682aa97445c6972c0859401010f46f6ae5e7df41ac0000270636485e3ddd669443622344bf584b0a62cc658c35905e16890b0dc7f9089a3b5ba6571cbb2c688c0595b02742024138d6dbe89dce6e936227738e74,
  0x7060318c319c7a1686c92134bbac85b0d10d8898b63f614c24d16425fad649a02f76bba6e995c72ecb1ce0f168830580b6d6564905334708f6815906bbc17dcaba0e4ee4103d5bbda16eab314a1a0ba87416486611c005a0,
  0xe05761b7661a3ac7804abfc140330760d584b3ec58270003b5df80c00179f502e977f84004800018009c180904f9c73a554c2635b41047d8e244b81a4df9abaae08557fc1ef35e7bc177d7480200009f38e74d040246b002,
  0x3179072381271db95a1200c8406d4b34d1f29aaf780201b79f3babf0c783b06cc65841835958bbb0b202380000563f63bae00e31c879930a4eb1d6b5a3519514602e01e60c98e636065071103130ce017a5c0bedbde90064,
  0xe0eafef856d15d5f558d7708e00363bae00e31c2910f00563c15827348c5979e5465a4209831e69a3e4329b1b817db7bdf508eba435e0ac20afc138007983b43580075c69087e54261b1d7990865ac780389d09464d8b63f,
  0xd8eeb80104702a0aecaad5c05b895c8f75b0b8303564b3aaed5d6d0b03a3f1e6fab0427857047001b1dd700718e14887802bde11ecada90f4acb445bbda1a156256b5b7675706e28197c0568691cbb85ede63c4411c003ae,
  0x1cbb85ede63c444fc0002b57f79c8e00008e09f63bae00559706891057c1ef7de7be0b9d610aeb3b5ad6d8d600159752d955aa216c257ed11a144880004e00823e0a5c97c383d9581980b712b95c027b4fed0b5411c00027,
  0xbc0b9f83df31ac00013da0565a2342ec70044737d87a08f79f51138aee35800002b2b63c0aad5dc5be170047001b1c0102708e3588e59527e0556aee2df0b8013800005bef63bae00e31c2910fbcf61351688be1a1456869,
  0xb7667d622e3c2008c005a0d8eeb80102b57e9a94b200bdf783087055884e2cfd8d86a41965dd827e00363bae00e31c2910fc141c476bddc440b731da362ccb5d6130210d358f0f9362f308e00004fb1c010d6c1a24415de7,
  0x758eb5ad10cc440c4d428c05ce017a0a2a41c09b7389095363356616bac84c402300009ed02b2d11a146b11cd8eeb8038c721e64c2900262cbcf1f89dca8cb486023363908253acc8e1ac0d908024c79c76e56844fec787a,
  0x1ac47363bae00e31c879930a4008a080c27e0ad5fdefbc184383ac427167ec6c3520cb2eec02700014863941018acac7d950f5662dded054a191625d82038416a6a2aae4e09f80021eeb8c9807d8e08c079833484c731b03,
  0x1acba50a8275896996dddf20d7c20f0690e600021aa93a493def1060017bc21802b4178162027270aa4e924f7bc3580059fb1b0d4832cbbb009c0010f75db1c1182769a4c579e5465a3e5d631e21008c00027b40acb44685,
  0x72405d913337162f98f1117621358708861e0c9c693a6bea4ca093730ee0aff1fb0a41cc7b5a910a70ab5da85881cc0000202b84307ea9c783d80010f5263d8e10d6000242ff80257fbfeb6e108a57bd5896e0e6fa9fcab5,
  0x766cf1996a363e3aefe072142bcb2cb9202ec8999b8b17cc7888bb109ac384430f064e349d35f526505c15fe3f61488e60a0e61cc000712d687df511c00008dc19b921eac048624c44ecd9e332d46c7c75dfc0e428579659,
  0x56011d5feffbce11c00002046e0d585ff0e7bf4dce24c44cc99990f7662859e090d46bcb2cb8b17cc7c75b1ebf81c9c9017644445d884d61c2218783271a4e9af987bfce0823de71ada8823800046e0cdc90f56024312622,
  0x1d605d91293282ccd9930e110c3c093823f6cbc480430a40084e106ab378158c1f0ae0b06b06d0fefa4471eb42f1cb7bd4028b00016000b8977efb435597b76ec0d60001b5df3e93d685c3fdf59907543f8000e608dc1dff,
  0x766cc875b33bfd7f3519fb0e4bc98fb1ecb2e2dc904d17c0480bb0e720c88c3888222c3c1938d2744ddafa932821cc23e0ec1a2477fde7584880165f00af782f9ae7046000b086942efa42b800bde8b4db60a21e6e712622,
  0xdd66944305a61a42f1fe42268ed6e995c72ee876fa27c7b888d12fd658e7185316362c658c00201b6809c5f4be6ac81f86ad11a16bbc0d19240e1ebe947a5fee282c00000887852046e0d9e0a1560ec5c15ff37389048622,
  0x268ed6e995c72ecb1a20c16da29980b2b68ee876fa27739ba4d889d004034e9a509780d9199153c4f9c0280607574aebd3a47ba1437c0d4c610537ccf9b809435528a255d82f12b15e2a5de8470008fdc18d9aa8012f8121,
  0x5fa16986bb5ba6571cbb2c738c2585316632c61ac82f688c04920f1743b7cd880201a11ed01380580fd8d0c79eaf251e8058080b000554be01691fb831b3bacd2886c7b888d12fd216c2585316632c61ac82f242c371fe42,
  0x656d1d8139c2483c5d0edf44fba4d889d0040341607687af241b23322a788028060750a6e95d7a748f742c040dfb84e9a509e098c20d774df37133825a2c0940002347ee0c6cd5400842f1fe42268487759a510d8f7111a2,
  0x44e6c44e80201b0f5e483600a0eae95d7a748f742c04dc274c20c4999e39493b1a05800011a3f706366aa004be016b759a510d8f7111a25fa42d84b0a62cc658c35905e48586e3fc844d1dadd32b8e5d96344182db453301,
  0xb404e159577d11a1412800be089d8b1b13a69425e4b2083b860368500b4eae90470008fdc18d9aa8012f810bc7f9089a121dd66944363dc446897e85a61aed6e995c72ecb1ce309614c598cb186b20bda23012483c5d0edf,
  0x5640ff44685aee3255bc3db3e0d91ea3a596922f7ed805800011a3f70636485e3fc844d090eeb34a21b1ee22344bf42d30d76b74cae397658e7184b0a62cc658c35905ed11809241e2e876f89d01a094160c7192c6893847,
  0xba6571cbb2c688305b68a6602cada3b9c743b7c06e88a74ac8285d200a8e20786f7f83e0238000468fdc18d9aa801090eeb34a2182d30d2178ff2113476b74cae397743b7d13e3dc446897eb2c738c298b1b1004036d0138,
  0x680b0e9a509792c81b1153c410423e850bc0181d4d00a75d9ca12f16c3261b5775d4018000417a039440b1a7dc4b82f00022a8fdc18d90040d82d6eb34a21b1ee22344bf485b09614c598cb186b20bc90b0dc7f9089a3b5,
  0x166aaa24c2e156312a5c9f25609400023c7a8fdc18d9dd669443622344bf485b09614c598cb186b20bc2d12161b8ff2113476b74cae397658d11808c16da29995b47220c09ce1241e2e876fa273622740100dbe155002025,
  0xc7b888d12fd216c2585316632c61ac82f242c371fe42268ed6e995c72ecb1a20c16da29980b2b68ee71d0edfdd26c44e80dbae8f4378b828c9a931dc04de74d280250520b2f7c6a86a3a6ef825000694aba0e2080b00012d,
  0xc844d1dadd32b8e5d96344182db453301656d1dce3a1dbfba44e80206c8cc8a9e204a0151c06f17098d3782cbde0d074a557c51a8148410857d412800bbf7116583400008d1f9e222a8cdc18d90040d8020060b5bacd2886,
  0xaae0a44c8b30fb3f854cbd5977bd3b9bd058582c78250006949082917058140216b2b030deee2bdeb80ad1c1052002345f64a00a40002347ee0c6c80400c16b759a510d8f7111a25fa42d84b0a62cc658c35905e48586e3f,
  0x5736a6e483fdf40a4000060478f51fb831b3bacd2886c446897e90b612c298b319630d641785a242c371fe42268ed6e995c72ecb1a2301182db45332b68e4418139c248e876fa27dd26c40100d0080967ac3d6a03243b566,
  0x7400012dd100c08d1fb831b2487759a510c1698690bc7f9089a3b5ba6571cbba1dbe89d85316632c631eb09c44689ac82fdd2bf4d880201a2643e8e90522e0415f6b88468e9eae9788e01a000cef746c7efb818583011bd,
  0x630c25ac82fdd26c40100d04a0d02083a170a010b02904a00338dd144e7592acbc87e8e064eaeab8104005d147ee0c6c921dd66944305a61a42f1fe42268ed6e995cc7b888d12fd614c598cb18004036fb5c43a7aba7d0dc,
  0xc44c5985309344d6417ee900c094148b82c0a010b5958186f7016e2bdeae570606bbab5c03000b1f7813b82c0520000302347ee0c6c90bc7f9089a121dd66944363dc446897e85a61aed6e995c72ecb1ce3a1dbec298b319,
  0x6a8c3e0e03203e02dc6cb4274d7d498ff8e11fcc508e8561fae05f6bea174ea86c80c02c00105d015beb1c0c10bb8b690290002e011f077062855809020c0940023f1b2e0c1180000408d8c319c7a8fdc18d934bbac85886,
  0x4a4174056fb3f7db6e0aeb4007c0005221f58c12e80bd000806b83678285583b17046e516843c48240db62252c27197bb36643ad99dfebf9a8c7031e3f61c97931fcb250dc5b9209a2f95181202ec39c832230e22108111,
  0x758eb5ad143c446a018a795180b9c02f41454817cf02cc8db9c489c09536335661444c868e9b4310c78acb5d2180d0568e9b81bdefa8a70c809aec4925909a2aa826001566fbdc55d419371d8baaaad41a00000d58c01029,
  0x379053510869aa5b23b1e0243e5c7704dcad090006398c016fbdc55d418371d8baaaad40280001ac5a631b118e008328e99e1701848050db0f63453f234014006c775c01c6390f32614801025ab203c219833484c731b03,
  0x216c3402086c44c5b1fb0a345908d8afd268325dadd32b8e5f6fba165889c78c3d06cb22c8c4a56a0140000200d58c14825ab3a0333e7220b5bef5dec01a43c05baed8e01cc981f04cc5979e3f13b95196e42316129d6130,
  0xb0fb5d5aadb1fb67491abf00d5f572027c20b1005800be1bdc1280600000803667d0158eb4905ce5a881482500b782efde6bceba40280000401ab182904b56740667ce4416b7debbd803769005c7a8fc2d023706484d2eeb,
  0x7066977590b10d8898b30a612689ac82f4f3ba41603a0015f5722bfc140d80000b00babeb3d6c03eb930502602b84307e3c04c00002d6700575ee255704baaab92b1ac4098005f0bec0940f80000b59eb6002bdf5d158eaa,
  0xd5ee0c50ab049e908218903a472d54aa29721040000b00babeb660a1ec0e8002ce58166c1300000babeb3d6c00402c13036be001812d5956361d5ad9d07402c0003a0560e80002bd8ee0d585ffdfe0ac003186338f51f823,
  0x2c0a9443216c44c5985309da068813359b7a0bd41ee937a11c0023f047bacd2886c7b889c19a25fa42d84b0a62c00802ef400816805d67ad803771ace04d762cde88b76b5342eaaaaeddceb0e91a11382100000402ec7805,
  0x402ec7805d5f59eb603a5c97c02390f082ebb63d2100e03c219833484c7319d239693d21303758eb7111a8062e017a520e0599154aa29720e800005acf5b01d2e4be000805d95b1fabd8c319c7a8fc118427066977590b,
  0x716d2c2696f2b4c39ff0880cec3c2e8000dc1c487baed8e01cc98ed1d4f509896b2cef202e800bdf5b1d22c404e11c0028cae96a6f7d95b1f5b09e2c0bcda22cc6d05b7a15672a5ae3aaac45d84e89a0a12d42a324020800,
  0xae21a80004355c75d2b4bb0ce00023e100bc000878050160ead4923ae97bc01595b1f5b37a40cd4580823de6c20b6d60571b77b415de050bae0d9e0a1560e08dce24121889d9b321d6cceff5fcd46c782e2f263e52f2ca41,
  0x71db95a121e4373a8168000ba43c07867120e0c03983cc7b1cd2131607889d63ada36e00d4031702bd3815200ce0000280b0756a491802acf5b2f82e40bc03d2c9d9087bd2cadefae81a9578670ce002f856706ef116babb,
  0xae97beb3d6cde97c0352e42cc86d4285e2d48794447b0ba0000280b0756a491d74bde00acad67ad9bd08785dbe0b902f06a0cec5979e3f02c274d982dc8462dc180732612ad181bc82cb5d613055eab85e64763ca2142812,
  0xb44685b0eaec058b856b64771aceb8ab90035aa01600002802db7694058000040177a56c01763eca83ab5248c16b186338f51f8237066977590b10d8898b30a612689ac82fdd21775105e58010b682a500a000d2923,
  0xada08c02802016b0016826b3775d662d3bcc02c0056d00a08c90a3f707bacd28860b4c3485e3fc844d1dadd32b8e5dd0edfc7b888d12fd658e70696f10042e04dab1b0ead6c8ee359d761472d4b88ba474a55bcd1a87102d,
  0xadb78e295805777eafead605a000028232428fdc1eeb34a2182d30d2178ff2113476b74cae397743b7f1ee22344bf59639c1a5bc584b0a62c00805c5ebc7840e60f03b896e240e204daa45c6e6bbe02c002d35a576013000,
  0x28163cb02165011c41d0000460111f90bc7f9089a121dd66944363dc44e0cd12fd0b4c35dadd32b8e5d9639c742c25850050040355dedb170ad6c8ee358f762e2ad459f712fe9d61d29556b445c040908a9e2437b9c12000,
  0x613888d135905fba5b183ad5555ec40040b4bf490b0dc7f9089a3b5ba6571cbb2c688305b68a6602cada3b9c2483c5d0edf13a036c7c0c7be58140602c0a8e0ec25788c3a98d35092c3d08912707d2c54c83e000695589fa,
  0xb4c35dadd32b8e5d9639c743b7d85316632c6184b5905fba402802de234ab6b630178441d6aab0eaec125e8da77baf69ce9ad0d6ab83e170ad6ee591b3abaae1df77f002c0000247e08dc190b614c598cb18dd66944363d,
  0xc44689ac82fdd2d8c1d587d558ff21134242bf42d30d76b74cae397658e71d0edf00a2e15ad910497a2b7ec639890c715d8b8ab52ab9d61d29562382c0009dc1602400008d1f90bc7f9089a121dd66944363dc44e0cd12fd,
  0xc44e0cd135905fba40100b059566b116042ca03631bd0160001190b614c598cb1847fbacd2886c7ac2711383344d6417ee9004d8c1d5875760b2c796042ca005d9bd0580000123f046e0c85b0a62cc658c6eb34a21b1eb09,
  0x3638f7111a25facb1ce00500403563d70baf5bd1e8c987a0f8005e8d0199f3960bd06014010255b980b712b95c0b62b759d577b4347e8a58e0e8001a504963cb02165006f41600004642d85316632c611feeb34a21b1eb09,
  0xba6571cbba1dbe89d853163638f7111a25facb1ce319630c25ac82fdd20140102cbd07312183a07d7145a5f63ac9565f03a00008f40667ce4012f412147ee0f759a510c1698690bc7f9089a3b5ba6571cbba1dbe89d85316,
  0xc7f9089a3b5ba6571cbba1dbe89d853163638f7111a25fac258cb186b20bd96344182db453301656d1dce0050057a333e8007c733395d80de2e2e28b4bec7592acbe07c0001192147ee0f759a510c1698690bc7f9089a3b5,
  0x2428fdc1eeb34a2182d30d2178ff2113476b74cae397743b7f1ee22344bf59639c1a40f913b0a62c6c584b19630d6417b44182db453301656d1c309cc0de2e2e28b4bec7592acbe0840001192147ee0f759a510c1698690b,
  0x2c87042e80000a08c90a3f707bacd28860b4c3485e3fc844d1dadd32b8e5dd0edfc7b888d12fd658e7069309614c598cb186b20bda20c16da29980b2b68e00aec042bdd7b4e72cb8881bc5c0e3bb82d02100000576002823,
  0xc7f9089a3b5ba6571cbba1dbf8f7111a25facb1ce0d244ec298b1b1612c658c35905ed1060b6d14cc0595b4724800806deebda3888d9ce5990d61f00447031c64d576a0176fb8255b9696cd6025653f15c85d000569750e8,
  0xd6c0b0026a2c7f9089a1215fa16986bb5ba6571cbb2c738e876f80501a6c513842a448f69d43dd0a326bf5655a60e80000500402c1d0420bab1eb85d7bad79969ad2c2202c0003a0840141192147ee0f759a510c1698690b,
  0x344bf584b0a62cc658c35905e16890b0dc7f9089a3b5ba6571cbb2c688c0595b9c743b7c0283a0c23f2ec56260cb52c8d5edb6ad41d000aff7c8308000048fc11b83216c298b319631bacd2886c7ac27111a26b20bf74e77,
  0x632c63759a510d8f584e22344d6417ee9cefad8166a25fa16890b0dc7f9089a3b5ba6571cbb2c688c0595b9c743b7c0283abaeb1c210617bf58aac0b8563713552e9afc0e800002cefadb510232178f51feeb34a21b11383,
  0xc7f9089a121dd66944363dc44e0cd12fd0b4c35dadd32b8e5d9639c743b7d85316632c6184b5905fba4028020179df516b6c140b06903abd37b82e97a1c473830d3a3b496b42c48d543c2bf00b0000091f82370642d85316,
  0x614c598cb18c7ac27111a26b20bf7480500402eca8b8075860165e891890ee803ed8c02c0000b04642d85316632c611feeb34a21b1eb09c44e0cd135905fba402802cee0eb5b02c0840e800706bdd7b66b04200008d1f90b,
  0x268ed6e995c72ee876fafd658e70695540097c006ab10586c5138b42715dc64ea887b74163a3dbae0b000002b2aac6aa00532161ccf4d35c51b70402c00008c90a3f707bacd28860b4c3485e3fc844d1dadd32b8e5dd0edf,
  0x5fba402802b2a090690423980b2acd6d57f8281d1900c2b9016000c157c0d8a271697cd73e0d4b476a5f83a00008c85b1600ac280123f706c658c6eb34a21b1eb09c44689ac82fdd202eb1d95048108e61210b4c371fe42,
  0x688c0595b9c743b7c016855714e9e25220ba19c00306bb017400005005589b7d22d554eb4283e00002eb1d54be008d1f90bc7f9089a121dd66944363dc44e0cd12fd0b4c35dadd32b8e5d9639c743b7d85316632c6184b59,
  0x6308ff759a510d8f584e22706689ac82fdd2014c803e0cf8ef6116a43ca21e2166436a163d86c00001405d543200b2f80232178f51feeb34a21b11383344bf584b0a62cc658c35905e16890b0dc7f9089a3b5ba6571cbb2c,
  0xd8000028232428fdc1eeb34a2182d30d2178ff2113476b74cae397743b7d21b166147301600bbe0c658c63d613888d135905fba40106c1697ccaeae0075b88b521e5105990da858f60e80002c017552f8023216c298b319
]
private def chunks0RR_7 : List Nat := [
  0xada0141192147ee0f759a510c1698690bc7f9089a3b5ba6571cbba1dbe90d8b30a3980b005d540097c31ee22344bf59639c632c6184b5905fba40100d36289c5a138be6575706e22cc86d42ab83035dc6483d87ab1d1edd7,
  0x34a2182d30d2178ff2113476b74cae397743b7d21b166147301600baa8012b1df0632c631eb09c44689ac82fdd2bf40683aada1b0c80673a6940cf63bd843a5e244588e5990da8522a7891b0af3022629f53552a0e80003a,
  0xb005d63aa97c01192147ee0f759a510c1698690bc7f9089a3b5ba6571cbba1dbec298b3196318f584e22344d6417ee900a008e6243074b541255ac040dec7c6dc0ab82f9d64168aed5d589074000028232428fdc1eeb,
  0x5808c02563be042f1ea3fdd6694436227066897eb09614c598cb186b20bc2d12161b8ff2113476b74cae397658d1180b2b738e876f805004034c819e3a694074c45466175e22d5bdc388e7447008003556c20bb5851e85d,
  0xba6571cbedf742cb1ce00bbe1552b182c074010d8a270bab541255ac05b8ac7c6d1eeb82f9d64b3a74d282bbda12f347a3d008001139b1aa97a4bd53ad0b7c0695ee1c473a1f0b41924e2bb85d00002eaa03abd25ea9d685,
  0x65a6dc6b22274445afa930ae5041180000814887b8300e64c56ec718e1958b1312826181180002c6e7120ebc4402c000050040358c319c7a8fc2d023706484d2eeb216c344362262d8fd853093459097eb592680bddaee9,
  0xb1e74954cb9048000020050d056dfa82c001671595f000a0080fddbb2b032cde02dc4b315cd9a4b0090000040a443c11b8275c058dcc01c4824005b3c763889d9b326677f97d6a33f61c97931f63d965c584d17cc384430f,
  0xc8278160000477c00205221e0140138275c058dcc01c4824005b3c76210f113b3664cceff2fad467ec392f263ec7b2cb8b7241345f01761cc884411161e0c9c693a6bea4dd3941bd0090b286d7d27ac165ee05672d212a2,
  0x7584218f00713a128c9b16c7e62f20e47024e3b72b4269a3e402ef30cc37f1c02f00001012383d8e43cc98070477c002875bd00b015825bb80b00002300843c1219300ae0f638070eb6715914118f7c029002b2b032cdee2,
  0x12010ce59d248493d512a99720b000002b2a016f75edb4b3595959a4b00900000421e00811df0048e0c1613105f7a01d02ba4363c1180005e08ef8005005770216d35b9767712e00740001600421e091c1ec7262cb579e54,
  0x59c168005e8008014015950840ac1d0005c0b7b5460905e002f400421e00812c0cc05b895c824058e0c03ec7a4203c21983cc6690989cb3a490927b03c44eb1d6b803500c57a520e05991512a99720900000421eeb80b401,
  0xd8e3602eb4d262c5979e5465b319d60f9210c78120000081802910f01ae09d701637300712090016cf0219d74ad889572fa766ccaff072d467ed0434a5e450f2cbe772445c954b80ce000638522821902e8005ceb96f1e11,
  0x162eaaab40ce002c7d5956a09000023008014015e804963eacdc5bee0af69dee59971175564b3aad4118000757a2f482300843c0280201a092aa138be97ccbd53ad0b5dc17ee25ab7baf6cd686a0fec70600cee0c03993,
  0xe1965a5b8b7245bc268be02ebfd9108822244187b5f06413dc6823000010028230cc43dc1807327b1c3a8df69a4c58b2f3ca8cb5d610863c3e4e66380de00147688d0b6389c5f4be75dc1f82f56eb52cfdcdb56ae6da06c,
  0x9ac384430f064e349d35f526561c15fe41e198118020b852df6201d11a1437d78ab17dc12ac7b301bc0006d2caff43780000843c028230dee09d701637300712090016cf1d8e225f4ecd99333bfc1cb519fb41ed297931e,
  0xde1ceac06d2ca67784df0beb6ec1286f00008c0280258f5c2915d7bad4eb42eaaadf5ad692d3c1d8440aabfb501cc00005008eb887816c4988805afa0e4d29d9c01678240dcb32d46bcb2cb9202ec8999b8b17cc7888bb1,
  0x5a7ab2f813833a0940002300800aac59b33b7c2fa82504a0000280475c43c0b624c4402d7d072694ece00b3c1206e5996a35e5965c9017644ccdc58be63c445d884d61c2218783271a4e9afa932b0e0aff20f004e9833023,
  0xb5561f682b504a0000280475c43c0b624c4402d7d072694ece00b3c1206e5996a35e5965c9017644ccdc58be63c445d884d61c2218783271a4e9afa932b0e0aff20f004e98330230de09563d70a4575eeb53ad0baaab5ad2,
  0xb0ead43980028e16066bc10de00011d58005588020050cc43dc13ae02c6e600e2412002c12b3c7638897d2ea766cc999dfe0e41b751a0f694bc98f6592cae2dc904d17c05d873221104458783271a4e9afa932b1c24cebf1,
  0xc0ab583f80000801c02b83d8e37c11d580055883310f0e6d3498b165e795196bac210c787c9cca1e1d82c0cd36ef3439800d116ab42ed0b0ead43b00000801c02b83d8e37c87993047560015620cc928ac06fd116ab42ed0,
  0x100286621ee0c03993d8f9306fa4a758d3498b165e6cb48431e1f27328787300008eac00400a1988782570601cc9ec71be1cd7507fc98929d634d262c5979b2d210c787c9cca1e094000050057c2fa806b2b03170602,
  0x4edab155804a1cef8df003fb6ec3e80d0ba6a9d17a04a000020050cc43c39b8275c058dcc01c4824005b3c7638897d3b3664cceff072d4683da52f263d965c5b9209a2f80bb0e64422088b0f064e349d35f526674ac073,
  0x52caba5b09100008c3fd580e600812d9b03f651710055ad8230100421eeb80b40112010cdb1d745a9594b2ae96c208002e85d3ab040800046014012c7ae174ae8dd7bad4eb42eaaacd5ad692d3d597c09c0730fe00011805,
  0xc8462c253ac26006f20a6a50a4214b2aec8ec780938edcad090021b9ca07c00004104e0f638070461feac073004096cd81fb28b8802ad6c118088780f08660f319a42626d8eba2d4acc0f113ac75ae00d40315e948381664,
  0xbd00af7883e074ac6c3abb70682f63ed3bdd7b66b084b3a01887af3c7f95196d18c84eb09801b211c358f3426822300d80000843c118050041feac0250e766eca01f5acb8b01608104e0c03993d8e2458b2f3c7e2772a32d,
  0xa9d5e26d99b00c0000f804bd00af698020460177883e5637baf6cd61096740303ab0eaec87b8300fb1d05bc403603c21983cc6690989b63ae8b52b303c44eb1d6b803500c57a520e059914b2ae96c06c000020460140201f,
  0xd55622c3884aaef92ce806036e0affbae02c6e600e2412002d9e3b10866d916e2252cbe9d9b326677f839068d46d297931ecb256dc5b9209a2f80901761ce41911871104458783271a4e955b5f52673662c123ce0642c19d,
  0x666e2c5f3b109ac384430f064e349d35f52608c0fde9004015d317aa75a16c3dfe70401ac783abd15e2ac40c0598081f5eebdaaee1ae05d56820a80602ce1b9f781b00007ef400421e08c02802057bc41f6d3bdd7b558cd6,
  0x6bea4c0d9610d261e9982303f7a40100574c5ea9d685b0e0181d03eda77baf6da55761a0adcd639af1384d9a8196f0e21b80b70481280000843c05816c498897d3ae7661ca00b3c1206e5996a35e5965c9017644d298f111,
  0x4607ef480200a011d73a62f54eb42d87d5401ac783abd18ec1282c02ab56bbd7db06f115d8150000108780b02d893112fa75cecc39401678240dcb32d46bcb2cb9202ec89a531e222ccdc58be7621358708861e0c9c693a,
  0x75c058dcc01c4824005b3c762e9b112fa2f4ecd99333bfc1ca9d6a3695a157931ecb2e2dc904d17c05d8732230e22088b0f064e349d35f52606c0adf0b380b01f5eebda1a0adcd686a0388ef09b36820a8060c3602c0001b,
  0x460177883ebd25ea9d685b0eaeef7002bdb0d4035a500802dc1ec721e64c0380dc05814753730dd66c6c0607a2039a693162cbcf2a32d3b0eb07c90863c054001672a0f140700000401ac781f0757a2f480421e08c02b82,
  0x8197c00fda500802dc1ec721e64c0385819a51d430160000100100602b032f806901601dc1ec71ca07ef482300bbc4bd53ad0b7baf6c35b4a43c06b4d262c5979e5465aeb08431e1f274c5ed9b0b0334dbbce01a0000f83a,
  0x2d7c29080f48493ce59d2086a8954cb90360000f83abd00356ae0200401ac7823788b75702d8c0d5915dabab1205800004016e0f6390f32601c0301f0057baf6c3502b032f800d02d66c6c0602a04c80680001a00803015,
  0x348748e5a4f484c0f113ac75ae00d40315e948381664544aa65c80700001005b83d8e01c01006b1e07ef410f01a05af852101e60f319a4607889d63ad7006a018af4a41c080d931cc80340000d03f7a005b830080080358f,
  0xc5b965c2b4818a2211103364ece9b691030aca1a78bf0080000100600a012060150040000280b7060080358f03f7a00210fa4201c9880400003411805aa86400280000802dc1ec700e0080358f03f7a087d2101e10cc1e63,
  0x5019271a20d708aa5ac6486df0326aedbc05816f75ed1d41b8ec4351b0180e2bd10160000110f6064d41880600e001ddbac00c0000110f64801002e216384d40200070589043e2265e01400002648bdc87b4d684cef589f0,
  0x69153c0680000443da68040177ff168a069153c0580000401087b1c73b8bb18631c658cc039f02acd4f5a00b758d69d68315180b8f8b20dbe9700938d71d3600580000401cf835342ce7597d58acfbc69153ad0b61f5510f,
  0x55283724a8042d922cac0cc05b895cae0c0c05b5156d5775916b815bde054006025726c463852c157e43581600000b012b9c0db8906ef9da61986fe3802a00087b1f01ac71ce8076643ad99afac9603c0000269b7ff168a0,
  0x21e0358e0073e006dcee2ec618c7196336a7ad005816016000010076a7ad087812709b7dd63ad6400c4f881b000008f81566b0059d635a75a0c54602e3e2e39904d84b8e340b000004cbf24e3402bae480816000008f8353,
  0xbdf5b091ea208e17af32c05c8b2f44076b77a15706dcc0b55c7506e3b1bb811800078ed80f80000483724b2f21e05738eb9d5d572220850cc37f79e3802a000013ac6b4eb418a8c05c7c5c73209b0971c681600000807804,
  0xb2a07e9153ad0baaac3b6f577b6f02deebda3a8371d886a360301c57a20ac000023e0d4d54a1650007f2420dc9358acd82304b61d491fa4cb3841180081980acaabbdb7816d28ea0dc761e782500166eec56281980aca81f,
  0x6c40b8c238e67c04b23815000009a69ae6acdaa430150000088780f0080358e39d00ecbf171f042d8c0ab353c63ad319633036d600581650192506e345520540fe480460aeba56c05802c001bc341a16e953a05800206602,
  0x611af4883bad7db0416000004bcc0adff140379c131621ed3583b0e0466119db86066888c2b3a64e5bf062ee0460000130ebfee09b565790ce19d80870460000163f5e6c588789dc8462c25586c827c09ab4202a2805e35a,
  0xe88783c0000091f83a1b2484d2eeb6482181d0000048fdcb69934bbad920860740008780b72ccf1d8b4a05c1c9d95fc51802c0010f69a02d79815bfe2801631f04602c000025e77fc503241bc2a31a8310e83902684c,
  0xad0ac6c3ab54009a8f835352c07c21eaada77baf6ddcb3a1cf85f0d0fe002f05f79acbaaab8730000eb69da1ad0ac6135a268b592b55e35ca1af0886b0000e8330dfc70134000023e0d4d39a0753d38821800ad75997483e,
  0x1b018263084000008f8353b42a5935200ad0ac40fd87086ad43f882bc1562bcac7b23b8c410000041fed0d6856361d5aa004d47c1a9a9603e10f5570be1bbdefb5f5b3a206bf56b57eb6f0c5efdb380b02ad6104000015a1,
  0x3e0d4ed0a964d48f9005e0bee13435dee51cb335c84312175c358000040f01d01501e0118e0073e006dac39d2acd4f5a01641a245caafa69a0c75be371300001d0026a6c33786b71220001d0d80c0715e48900000eaec4c3,
  0xc5c7c1006302acd4c0de31d68d6319016c668351f26ac68a584106b0cb7737bdf609b7bc4cd9db16b6d6409b57f84c21dc010802c005e7bccba44d800bdf686b42b156ad16b25e75b6ba6f30990000081d20d362cbc63852,
  0x86b2e1a8840460001d03c104d36ff80d5e60b05002363e0340003c074e599e3b16940b8393b2bf8a30410000740f1a680bbfe0357982c14008d8f80b0000f01d00f01a010068000780081d00bb4205407804638e7403b2f,
  0x2d8bb18631c658cf1a00baa89a900296087b642109c0000f00103a10402ef800d02ac700780400e7c00db5873a559a9eb402c835978652706c463852c5d8c318e32c678d2aa5efb40ac81fe88d0a67c42ab74d48014b59f,
  0x63803c020073e006dac39d2acd4f5a01641acbc32df3be98bb18631c658cf1a06b36231c29554bd37baf697aa75a14cf82fdc4270249b0120a155721b86ae94248000780e80108201a05407b1c008e74039f02ac06da9eb4,
  0x6af6a5bbc5098e5a4658cd458e92366d0b756ed6daa49b2a6035800075552f80661be642878490000e80103c01a2080ab1c01e01003b9d3e05580db53d6805906b5865e08c24ef309a08c0003c074008118820177c006815,
  0x638011ceb2f00e7c00db582acd4f5a01641a126ba567ad8241906dfbe143c358080d6002f82b106c678480000780e801023ace20805df0ad8b930500d02ac700780400e7c00db5873a559a9eb402c834e9b2f1cb7bd9025c,
  0x4b8d5f6fb9d0e8be41181b02d8bb18631c658cf1a20d6b0cbc05df00937beba567ad8394349d35c9828485a96ee1ac4b0b10b904de70082d331ebea2c510abe8986b0000e82c05cb76170000020780e84100b0460340a80f,
  0xf01d00201a2080ab1c01e010039f0036d6005df073a559a9eb402c83411d54bd25ea9d685af074c34b2f1cb61ec45eeda75d2b60fd7c8240db85c19af384b0000780e80100d1040558e04c01e010039f02acd4f5a320,
  0x1575b6f19fd49a04240c171e47025e0100000081e03a01a7bc9002310405407b1c008e74039f02ac06da9eb402d8bb18631c658cf1a00baa8d35442af59b50db79283fb204558005c95f574a8855f5428d54324049e4b8a7,
  0xb4a2b6098580a16f1edab315336697a95152000c60f52e86acdae5e97e2b4004e0a12794558000780e80100d1040558e00f00801cf801b6b002ef839d2acd4f5a01641a08eaa5e92f54eb42d783a78eec3d88d548d8901ef,
  0x4cc8a04b068a1e25c538101529a900296138afc21bc4ada1095d8100000f00103a1040340ab1c01e010039f06a7ad19015604602eaa5e92f54eb42d87b108a2f85780d2e75978e5c77b4c0d816c5d8c318e32c678d106d63,
  0x1040558e00f00801cf839d65e5580db53d68059068745f20c4f8b2069ac2e4425c6aed60181106746259fa1d71b360c437f098a4f6f82e0478bb18631c658cf1a00baa97c035de9bdd7b4bd2a4a75a16bc19ed55622c3e3b,
  0x1040558e074062c2c1180f008e74039f02ac06da9eb402c02eaa1f1640971ab8103d810ef7d7439bbd81ceaab2aae0350100000081d03c1040340a80f638011ce8073e05580db53d68059ac1cede77b8218000040f01d00d,
  0x8e74039f02ac06da9eb402d8bb18631c658cf1a20d6b0cbc05df0ae959eb60e50d274c485a90b81af42e8836e335e709600000af82e4c14240f8353aa867b6157d788879442af59b655572854373a8358000740f00100d,
  0x3a61a472e2ec618c719633c6958da6c130b0142de4097b6acc799b21861dc555b6640b756d0dddbe971146088a600dc68ab55ca150d9af98ea9095ceb3ccfa0538000040f106ef3092124000020780e81188201a05407b1c,
  0x3566de04dbc0a0acdffdb62a8b756d60850a86e3b0a70000f01d00212c2080580d02a03d8e00400ee75979f0036d60ab353d6805811849aa8642f85e92f54eb42ec278827369d87b117b9f23630d083687874062c2c185ed,
  0x2acd4f5a0160937a4bd53ad0b8ef5536fadab34548000040e81e00d1040558e03104602eaa00f00801dceb2f3e006dac1566a7ad00b0960937a4bd53ad0b61ec45ee0d1b4ef820d32074c34d63d84f91e209c14e6307a974,
  0x8e0a6489cd19eeb30080000040f01d01012c2a44100b01a05407b1c00801dceb2f3e006dac1566a7ad00b0230937b834554320836f850f14e25c538000040f01d02310402ef85543200340a80f63801003b9d65e7c00db58,
  0x8e74039f02ac06da9eb402c25854b6369a1d018b0b9100c005d5465ed6024de92f54eb42d87b11aaaf762ec618c719633c68836b182e02029cdd0fe2f665c21b5724a9719d3203ea12cd937209421dcd33f098a50fece0,
  0xbd25ea9d68533c6410d0a96c60c6f86c278827369d87b10f9317630c638cb19e340d78ec340691cb58cdd0fe32e728180777b6141ff9292765113dc984d20c00003c8e10689d8507fe0c0000020780e81188201a05407b1c,
  0x3a61a43a0316160419db8e72a12a6c3576f89710d2126406c8184090a104e109740200001d03c004d340688202ac700780400e7c0ab01b6b0e75a9eb402c834083956ae495a633b12c02d978230937b9c74d8094df109554,
  0xee74f8156036d4f5a01641ad620898c2e86de10dbc56767679a180600001e03a0042584100b01a05407b1c00801dceb2f3e006dac1566a7ad00b023093550c85f0bd25ea9d685153b09e209cda761ec45ee7c86783420d,
  0x12e0c0f282e09614001c0998e6ac26000dbee40258000040f01d6b01040340a80f638011ce8073e05580db53d6805b17630c638cb19e3441b58c18050812f6c7908f0ee2aa384e02560c00003c0740080688202ac7007804,
  0x812151ff94c2a920c180000740f00100d10402eb1df002ac700780473acbeaa02312c6407286900e7c00db582acd4f5a01641a74c24ed3c5d8c318e32c678d03fdee0d17a4bd53ad0b622c38a97c9b09e209c020d371cd0f,
  0x740f00688202ac700780400e7c0ab34d0360431c896016e7597b586a7ad00b023093550c85f0bd25ea9d685153b09e209cda761ec45ee7c81a317630c638cb19e340fe834e98691cb58e878970608110604c8223d4ba1ab,
  0x6010daba5c71639185c886707f6c4320364642f86c278958ce51972f63f8dd63905c12f5809cda77b9f263b0d0834e98691cb8bb18631c658cf1a3ff2523d49d9444f6f3a383e890023400a1e3de60a205e319412c00002,
  0xa75a16c4587153b09f23c41380401817b086d5d2e38b1c8c2e443383fa12c2c050b7906959a18b3a0400003a0780084100d02ac700780400e25854823017551ceb2f3e006dac1566a7ad00b049bd25ea9d685b0e041a6874,
  0x3e024411956036d4f5a01641ad619780baa97c0c80490877ba878e20600001e00207408c4100d02a03d8e00473a01cf8156036d4f5a016c5d8c318e32c678d1ac32f01758eaa5f069a1d04b1900d2126f4ed3bdc1fcbd068,
  0x4606da9eb402cd619780baa97c02c05000610cc80491520c072869bd3b4ef75ed0145e87153ad0b622c3ec27b6f106189c8c36f15980a00008c4100bae959eb65a912010c000020780e80688202ac700780473a0417d007,
  0xb0e04c248a9da77b9f20130000081e03a04620805d7801a05407b1c008e74039f02ac06da9eb402d8bb18631c658cf1a574ad81ac098000040f01d00d1040558e00f00801cf8156020261ce89169ac148830b026495d02fa,
  0x6a7ad00b20d6b0cbc05d54be0640248a91ca1a4e9de9da77baf697a1c456a9d685b1161f61053788f6c4e0c379c3d4dbc31b78acc080000040f01d0231040340a80f638011ce8073e05580db53d68059ac32f017a2342d88,
  0x140280003a0040f005df001a05407804638e7403b2f3e0559a981bd68d600b20d04604c05010ace10c728693a66dc66bce0140001e00207404c0508201a0404c01501e0118e39d00e7c048b4d60a4418596f5f408cab01b
]
private def chunks0RR_8 : List Nat := [
  0xd36e4d7d0100b1a23685bab77a140d6dc297b5d6d95a4f5278080000740f2f80e5218d30e9869021a22dde85296340cf3c22ca040001b719af38080000780e8011f02acc91a9886d68be1991a7036d600b10c41a02c00082,
  0xd4ae011800be0b9305090aa867b6157d788a212caaf59b655572854ad45009800078008059add8bb0dd8010c44281921cf0200001e03a016c0d8010c6985bcda6c367c21dc488844559d79af962fb241736ed3998493125,
  0x40e81e00b020c9003b155ea0400003c07400805b03acf5b0481350606a909af5cd60428db620200001d01376990b1a04ac7f8cddbe32da38c408e30c5c0c000574acf5b048563aa97bf42d3a2f57a4bc6849ceb6c1cd95,
  0x368be4a1043da16eaddd9d406a0c24aac5284d9cc0126aa8a92950a0200036859db74d3d15252092bda495162301240003a0781582e0380a2fea8194425721c248000741606694750c10c00002078bd0d336a6d1b0c18000,
  0x81e03abde08f556d75b6679d2587b115d2b3d6c1216a6d0df05c982ab180a016c0c08629758d685d3ad0629a01728c6d60c0520a2a41b799b327e059a4d33896dcc1c2566162f8973565fa3a844c42222c38893b351,
  0x5e6ec3618a86d4d9818c8634cc399cd2d0920001e002074e15c3222620124188745e4c0d858a4c6c615900490000081d03c70ce1511310bfe125bd36e6d60b819813460ce9b6a136964e4248000740082551b76804db5849,
  0xa80001e0026a7a24298000780099b6441e2144000020797fd9962214189194b16d8612c0003c0921319904b1500c42480007800852336c883c4260000040f2ffaf8c442831232962db0c258000040f2ffb8209201443b16,
  0xbfec9035622c48c5b61ebd65187c09bb46b61283b8000040f02a049bfee09d808770ae1b060560d58885062463ac9c1618560e1ac00049bff6c0298130d40000103c648018450560000f024dff096144505b00a7a8c09806,
  0x68023019030cb2ce9b6b8b26e1500003c0746157a320c747c8ab0490000081e36a6d1b0c118000780081d00aae959eb6023020e0aff8490a81ac3b8a065ebe02986a10e01f4b38570d8da0da226200400003c0040e835854,
  0x52005d910540000eaff805760e09c2887098147288536d8300258000780e8015ff70412c11854092c39c280575421d7982c0e82a0502ef66b210028000040f01184bbfee09c330f00aea843af30e82a0502ee90cc919ab39,
  0xe301beb8b0a821dc360c4447c97cb41642614352906bc12827aa16a3a6c298000780e80284b1157fdd83820a821dc3222682283062f900edf4521add95b241769cd361a80003a07800803b7d6077fc503331d783252323,
  0x60f88f126c565188ad82f90a81949c5a007eacb44685aee2155b91fb3f0d5658840a80001e002444d07118546a24e85fb5e0a80001e03a444d049335273612b30aa1147a6c2a0000780e825dff00aec1c10a014822829b03,
  0x70d8319398569ec751106ac46a4f60b1e674431a70a6146049c906a0000081e051d8aca0860bf698db5a88a6146499c906a0000f00103a01412eff805760e082985110ee1b0632730a8898831d648042aa5f0bdf9909ab41,
  0x7404893351274db8170a67221d00003c07400805382bfe015d804b0a614443b86c188898eb276206142a63669e1a9aa81202e1af11b286a22fc2a0000781458f33a14c28f5206b0000081e03a0977fc02bb070414c28887,
  0xb52ebd58d94adaae55fe02ce020800010aa97bc9c5f3b417801fab2d11a16bb88556e47ecfc3504eb2d5fae7bb18363f07f0000e8080c70a5552f85ef014504c3138b400fd59688d0b5dc42ab723f67e1aacb0bb7603b800,
  0x6484d442051650208fc8820000f01184990cd00420000040f01d32801415005b24d884d408052ac7552f86de0a23c444e6910e31d8eb890e8e6db68a6146db9d66d40ee7b71107f0d2395ede62d0b9974453acdcacae966f,
  0x24da78468000740081e08201415005807108291d61301418bb18631c658cf1a3b00ac6a9819adc46a41a5afa0ee3ac430000740f00100a0a802d92135d882136f05110e209c4888444c75a0e231040001d0020780282a00b,
  0x740400505401620803884148eb1d80a00ac6a89862ec618c719633c681fc47ec410c234430000757c034852ac7550638e57b798b42e65d114eb372b2ba59bed4baf563652b6ab957f80b3808f000009b4b331d622191389,
  0x7401c502f4758eb4d3090000144520a07582180003a664ccc288a4ca0db0410000040f01d00a0a802c08052be020803884148eb0d51300acec0506c4c5d8c318e32c678d03f88f666221c49fb10cd30a08570ac0000103c,
  0xe81e0020141500585610421b1134c6066d19231edbc4d478e6963ac9c86b07c4b8a4088771200001d002078d0411890648c789a88c90ce258e88b10c0001d002078d058188210c08c4832463ccd89a88b90cd0041000,
  0x7797601d8970000081d03c01424197b240a802c2b082cd2bcf17630c638cb19b4c0ef8d04b0000780e801054120bcf17630c638cb19b2f01402c2b082698291d61aa62a1df1a0910000282a00b0ac20843090140291d6090,
  0xcd4e344bb7b69e94c4c5d846ea7a9804577c1f9f4cf83c07f8b8999041165e50d408a0001d2cb0c83721aa3753d4c022bbe0fcfa4f01fe8b22600003a146e34252965068b70e2ac7315340926d6ab64529a3a1b54c09529e,
  0x202419780a0a802c2b08211f6809c03f565a2342d7756f67d65de0be77d01788518ebcda6141682c0cda052aa97c048b2463d9a5b213545a3c5c4b1d64ebe4c421121a589b490c12ceb1ad0ba75a28d4182e52cdb8254d8,
  0xeaec26a0142dc748d6122b2d6a566b3e19d5ba83b29a1d5cea849780942aae7462580026a07f55eca2b9d5180942a5655ce8c488000780eb2d3091200001d3ac75a698478000040e81e00726ac90038000040e81e5ef,
  0x12db821aee3bad75c4b8db47854c64c287782dc7483b1ad67e985ea0ce7a4c8a839c92ccba03b0000eaaa11fbe00283f9610d2040a0852bdf7604b3be19225d65d57ac20d958de757f5fab28960015981f56b1375955f897,
  0x248e4d9503b10b6a559688da16eadde8519e8c6bb8395b638522c610720001d5a9565b4042da1bde0281c83ead7656cc2a5dbb7616459dbc8b981c8000780eaf800a0fe5842a00b68022dc401028214aaa5ef45a9a94b11f,
  0x10c775a031d6d2ca04590c71187c478110fe0ec3a6cd072db5ba0a60200001d1410a47ec2b83b0000081e00a0a802c03af40466997c1dd34eda486090c3e23c3b87f90cd0045886606158da010aa97c2f7ecd6a4db5a88a6,
  0xa802c0385602020828b2934e08d7a6ca11e0400003c0040e99200a0a802d8185636804022ede2df9a5a5b4063a3c59411121cdaa999886da6a5d6877768cc4250100000081e324014150058070ac042f81a7046be17a486,
  0xd4cb0c1f000014498085efacf682f02b2500aa527e8710bb42dd5bb2969b81dd6b588b0f5303b000b6d3d52993c4641d8000780e80100a0a802c2b0070200e4502f5cfabe1b60c00200001d3ac75a290180390000081e00a,
  0xac000085ef015686d4a8055293c1f2db20a9e822ed0b756ed3714b93c46095d120a8000085a149eaa5405a95656100f923581a882f2374e6a7a880450016a6d0da807cacac201f246b13515e607c003445bad0bb701f56b,
  0x13259474a84a98ef8220960017bec3eaa1fbb5d6d87f0000403bd6856215c2b2b20ae001402a949fa1c3b800075a234280a0ac1486394130dbdefb099b5415c005680217bc0fd6c24761f5511fd44ad76b85e5b6b92ceef7,
  0xbbf5a96d8980000081e03a01414c03af51419f46036c62bb11d8087712221c59f2642615113415f2bcf17630c638cb19e34021b29af04a9b1985509a9065a717d124076151352960ef5a1588570fe1486394130dbdefb5f5,
  0xac1fc4b000074264b7def0141486389b5b65693d5a6b3b27b7b8f527c1a472bbe23440896cb51360001e03a0a426405097bbe50cb28e977c1a4226f7beb5314209b0015a158def56ad16f3898def7d84c899000b901b452,
  0x520c8846800078009998886802371188d0000081d03c01414c502f3c5d8c318e32c678d003af562b9f46036cd88e2dd801010ee24442223e4be5a0b2112cd2d49ec92de0b9b769cd379841dafa0a88b5352960ef5a15889b,
  0x7186144e623222a4dae2906bc26d7d04acc229976b937320484b000004e31b489b6dad44933930662700003a23c0cc198000784e89cb5e60026c000020740f0298075eac545067d180db3623037603ad7d08d698d053627d,
  0x94ed0085ef52c1deb45e0132ac42b87fb4c148639415b661aefef7bea1b4b29d5a762dc404daa085d0368000040f01d007606ec005053140bd579e2ecfac57180c0c62db1c5e32d898cf1a08d10e259c48884447c9a0b21,
  0x1e2220c41dd5f4db176b4f7321b6d0da90b81154024fd11697685bab77a14dc6dc1015fab5ae35b6736b6de7c210480602101161db1a2aa2c0200003a0a431ca080c018001622c3d4c2000003c0040e8051116d477711b4b,
  0x42f7d74aced8c2e2db07db5d58eaa07c002b3d740215c5152941fa15ed0a8055293e8505c00000828b280e828dc9eba0420001d002078ec04b3240a2d9019b6e094ed26c2f371202b348070217bf11911696c75b560c,
  0x1dc26ed0e665b80200003a0da042f385cd4b5970980a28231c2926a0ee47eb45e0772ac4c30578dd7035405db2826c0003a014504638520200330505cc1f84036877bc1b98c35f60da002d48455896ec368005c6afed085c,
  0xa431ca080c5b661ab2ea5ad7701dcea80bb6502b800078e25a0b1e44428dba03e0000e81e002760259920516c80cdb704a769361c480acd204010e23222021a5b1d6d43c4441dd5f4dd148b5507c1b6f385cc27a9706e0e,
  0x23e29ebf0a9d5426ddc89b0000e9f2df86262a40060aacaba5725f614e0001e03a18e14805143d517430489b0d2395d7bbe86a596ef89b001bdecedaa5aeacadb09b0000eb0991fc140403bd68562265355ef01415c3fda6,
  0x660001d03c004ec04b3240a2d91c480acd2042f78336dc12a6c3b407c02146374110c74b7e236a20ec2a07713226c2e5e7152ba4b75f6bbeb916d95a4f514b07cab51602000610bccb916def7b3a2a4005685629ab09d69,
  0xb756ec40688d0bb72bf05cc2179c76871ada0283696b03f61f332dc57780b028ea0dc59de40540000f0085efb437804c8330b815c4db4c076002d0d685637804cdefbce2a574df6bbe2616d8fd5881581f827596b4c8fdd5,
  0xc48c9d839850da0000103a648ed008b7a0940ec0003a078009d8096648145b23890159a581af3c5d8c3188080ac0eed8634c658cc040000761501d80007800828b4c6965bf119b46501d11139b6da1580003a0201ded4845,
  0x9614d7bb240a39644386a70d831b522263a6158835502405c35e236501d0040000740081e3b00200280389664814734b647120231103b0da26312e2ac56f542a5a1bc00cc2b85c01000003b16715af44809800000825e0c,
  0x5e87757c0a0650da761b29c3f219a031d116d059201134e042f7da1ad17804c8334d4ac42e60ac2629c8fd7ed5450c648521ac59474bbe0d3bdefadc0b3b62d645d859c543529c8773b54198000780e80100a76002005b82,
  0xbde0280402300a02c03af85e9218501dd680c759236965022c08ec3682ca44861f066a0154a4f0ef6a422e88b756ef428cfdb8200a5d6b20a386191182563fa5cc512045f0c61748ea020000020780e80500804601405807,
  0x7582e8055ff01601db5a4f072eb418051dbd9a554b036c8e254635a05cdbb30a223682899388f60f4742b520bdf5aebf2db0b979f0800c2d6b000fd67b1161c20ed05c8998a123753d676c54975069c6880330000f001010,
  0x28f6116001facf622c3923749b5d432c48bc998a105caaeb6c13aec5968dd4f054b3aacec90465b37eadc2dcc0a3a83716778609c00283a21254b1102b7d2dcc90540016eadd88008a003550850820001e03a0056a408008,
  0xce3a0342e88a74ac82c0cd28e5eab3a86bd3a6af88270000f00103ab52040043ac17402aff80b00edad2783975a0c028edecd2aa4513276c8e254635a05cdbb309886d2c0d111b411ec1e8e856a417bc2083308aac82c0cd,
  0xc14032b2ea5c1b5f96e2c25cfaa2c5e8fdc61902b800bd3a682080007402b38e80d0aac74453aae85e8290c7282acaf4e9ab417c4c30330000081e03a014021d6bacbfe02c038306060e4288ba6d7b79b228c71215ad4827,
  0xb4c3f6f1564a1ca0c428000040e81e00a0117fc05b0375aeb0038300721445d36bdbcd91c4a8c6b40b9b76614446d05132711ec1e8e856a40042f7adb2b29e2f305cc1403306e0e5145b25606b0000e80514118e14ab685c,
  0x144c9dad02e6dd984c43694446d047b07a417bc2b8852b29e04b09b507438c6a5e96b2488105700162eaaab51360001d2c8dc77602e8960000081d03c014022ff80b00e0e5d60ba6d6eb418051dbd9a413a9645a04127aa9,
  0x1601c183030721445d36bdbcd91463890ac504290c730c15eca58a0c815c005ef5738096e6a8c1181c4bad910a0000103c074028043ad7597fc05807060c0c1c851174daf6f364518e242b14104e0cf34a9645a04127aa9,
  0xe0c01c851dbcc0c5d36b6c8a31c485604e2145514118e149ad02e144c9c47b076dd9868eb1eb2974261613d5c1701f80910a000052dcdc5819702d7ac8aeeb685cc15a94060aa0000081e03a02009c4280a010eb5d65ff,
  0xc12a0eee86b5aeb4f018850000081e03a014021d6bacbfe02c038306060e4288ba6d7b79b228c712158a08c70a409f148a264e23d83e25c459a40818610bae43261db1415d590570000081e03abde0400500875aeb2ff80b,
  0x68aad457000155740568000040f01d057b40ac80500875aeb2ff80b00e0c1818390a22e9b5ede6c8a31c485628231c2966904ea591681049eaa7148a264e23d83e25c457bf5c864c3b0d6c56e3baf642f7596d2b7885550e,
  0x6b40b9b70a264e23d83e61a3a9d9c6b1ecd597ef78c70af6815908515d85c5680c98582b575d4baa1701fd5c5915b708452c1eba2eed6a1ccafa2ea2b454d542b8000677bc052b9c04b7354420c1181c062d95d779eb9db3,
  0x55293c13a2d52c0cc2b81fae959eb6588b0faa83f923c3a998a10970b90d42385e59cb00b5ae4bb125e9b2cb4e32408b12aa6009c000020780e80500875aeb2ff80b00e0c01c851dbcc0c5d36b6c8a31c485604e0cc0824f,
  0x1ca58761043596b4e4adb3789644ce2814f8b753a8dab194323398e03891e0a527522070000020740f005008bfe02d81bad75801c180390a22e9b5ede6c8e254635a05cdbb30a223682899388f60f47425056cd3480085ef,
  0x1601c180390a3b79818ba6d6d91463890ac09ed0833cd2a5916de01335a0513276b40b9b7661310da5111b411ec1e8ea7663d9a8255200217bc0fd6cb1161f5507f246998a10970b8b6c54d9d748b1023ef7aae8dd4f069,
  0xc1cb0972d9d0120000103c074028080087597fdad0ba75a02c1728c60601c1cb6b0601476f0a26c8c9dc4b6e11e15b30b07a3ac7813da1bc02640e05218e504c36f7bed6740486b0b829c040000040f01d00a010eb5d65ff,
  0x8e00029b9d1400e419800004c92c3660cb809c0003a014506b45a10a41d463ed3bdd770c35f701378c06611020b9706d6a56b0995928e5981922201cb6d8115d809000ae56d5cb038002ced6456a0400000a0b98280660d,
  0xb8a1916ddde5bd6a8349617ea19000568b4204230ade48b778320004d495942aae746178005a14d402369deeb44ac823d94572b6b016084aca15573a30ae0001e03ab435a369810bb97b6f70085991108fc35b89b81755f7,
  0x11e218eeb8804e04592ec3c3e15dd3874d9adb4530a5726bb9a89242b0198a0da1ad0ac4290e277a3243205e0d647f0c5c50b829ebf064001abaae06b0000e8290080cc028ac14177b68516e02dc4b5aca606b92ac86211f,
  0xa0cc1382311e0454b26a0162191691fb8b760b28e97ea1a4226f7bea26d2a1c6d0f18ccd8788a818c318000741aeb591fb8a59440bf5bea1a43f8000040e81e0080120299783366acd36f0050162a011c8490cd0045af4,
  0x71009c08b25d8787c2bba70e9b35a8924654db4530a5726d48ac066b42a584826a45a506b42b10a4192ef87f192ef459063ba39d309dd5e11a082e07b12b798381a1a1a5c4ef1ff46923a1e96e1a7846ef2e80c60001d002,
  0xdbcc9761b350462a19a4845e87770f80504e23c0880b10cbba435a10ae18d63dd123f5c371dd6baf77ec59531b6ba8b1c37bee3a42b8000040e81e00801202997833dbc2a19a823669211770050162197a1dd11f219a008b,
  0xa447ee28631c456c3c5f61ac192f68660c60001e00a2ca3a61d0780000e8349617ea1900003a0157baefde60cc560b28817eb7d4348630016840404758f7448fd70bad75ef32d35a5ab0238000740081e00a01002597833,
  0x888324333a72b0ef43a0e20f62bc4aecdbcc1c0d0b512e27fc9248e6545b8901093bd846200ef0120000103c07402004b2f04e02819ede150cd411b349092197a08f00a04592ec33bb87ed0857ad0ac55ab4508e02c43141,
  0xad611efbae88bdab1ec8570000eb79081bea11c000020740f2d0d685621480400a282025978a804e8b419ede64acd59a02300bb0e42486016bb97a34010c23cee88b4d40444861f710a582bab568a11c31e74c27ab835e82,
  0xae18ef3047ba9754385f75d4ba0085e559015c0003ade4ba6fae115d01c00003a18f5a2d08520b9829ecea5c1b83831ef2dee26d68acfbb018c005c5d4eb444d8630000e86385208f7dd7445ed58f642380007431c2906b,
  0x785bc5233811014c05b030666ab5bb8b3e4c854b3ac4d4019798c7562148333bd2861ac8fdc5bb1bcb7bdf6bea26cb28e9508825e3044d0f530f40ce9170c07dd420880001e32f6360cc3180007577ef75a1ad0ac4290c7,
  0x7586ab64b386060199f26ad6e0b99822d10ee2dd469c768e24f913a24c7cd4b088726db57ce195f4388225e8da77b6ee0104f41c048eae9ac47c03000074221c59f25d4399295f70d2f60201a1a948083cc640e00000103a,
  0xc6111da3b80944e5bce2f6a2c5c933430880001d5f618f68429008088246f6eaede447ee28440000e8012136c24e438000123aba6b11f0880000103c07402804b4c01018c2b95b18ed2f1196f34f5a2d08520a60cc5200b,
  0x562148040572b60197bb246506d0710890621103c5f7b8aba8086d30ccef4a186b23eed1dc04a272de717b51cba499a18060000081e03a34ed2da66236503c593af77597fc478314c8c1c188000040f01d34c69602b11870,
  0xda7771d7810beeba82b8000040f01d00a698020adb4bc461c03196f34f5a2d0af76506d0710890f17dd75010da6b1eb85d123eed1dc04a272de717b51cba499a18440000081e03a012d31a580ac461c0318c72de69ed0d68,
  0xfe0001d00a01056da8b2227438b67bbd23e19a220790000f00134b69988f2ab570ae0001e1a77580c4520310000081d03c01002831857698d2f1187034f68422033149ad35cec967c47d983b40880001d2ccad1686b85d7,
  0x5841348fee3b8162f796a700c0000103ac46da5da3b80944e717b511fc49826b5209a0000103c0740282b831698d2f118700c631ed0852010b3022557b8850c3c9260fe47dda3b80944e5a96b3c5edc32e844001746222c7,
  0x12000010096d243194b2306649875b220120001e002698d2cd3831c4613028870d46234048000040f01d5a10a402005009698d2f1186318e1c0030310ae112f75df0ccb1c6fdd108f79ab585cd6c50f053bd7b3a9706e0e
]
private def chunks0RR_9 : List Nat := [
  0x19e8c631be11d21300007a0cf3f371a7546ea7a88047001b31a8b6d24c490533920880000103a078024222f70a2cdb2202300b210058841040240005306602d9900711a0e42200000402488b6a65277429b2601613046bac,
  0xba39c56386b0f46c2ca2dc573808260000780080500900c08c0280b00ebd0479dd34ebe0436cac3e1ded40845dd219a008b0880c0936cd6da299c9924552a0127e665b980b712b95c181823d6bae75995dd645af69d62880,
  0x8e003682b2b7965162accb2615c0000a01202071671c26172b684d0d75716604d0000e80500900c148041b0192b71deee20ccb815ded3ac81340003c00402804806046014058075e823cee9a75f021b6561f0ee022f704c,
  0xa02c03809108bb811af43babe04332890cc75a008b0880c047b24022018d3ecac3eaa43ba8028293c04126249b35b68a6726130ad8e209b9996e602dc4ae5703130aea96ceadb59369ec98cf46211e19463aae52c74be1,
  0x98c917b8096dc12861351732e37118121460f9c900bcb20f80000264802443b6470402c260000780081d00a01269c1180501601c422ee5e8be2431dd10cd018eb28116110180476a24e860ba905c298f70470000081e00a,
  0x98c917b8060119a5c48560ea7b8915ed3f26d09b3b80ef6955904db739995cdd10b219c002dc1558095c84d0000081d6de098c917b80907c0b85335a722e34090c217ed49cd37e44a7d02b38907c0001e0020743c58eede,
  0xbda134210700f3876d2ab2b72ae56d6080f20001d6fc889ab83c800074129da009a361df331b0ba39c42e86b0e00000103a01411f6f04c648bdc0482e14c19c05a3070c158338000040e81e02e6b4028048a608e3c58eede,
  0x59369eabd932949ba194a11a0595f0882001b4ef759d0ae1fc0000207411c05009dbc13033b6e1841e444b6d146eb1920060101d4385ed09a1c0000020780e805047dbc131b704a7680268db2400c021c2b7413ac5c3adee,
  0x18e023330805b838b016e2572c4c410820016f2dd2b210a002d42dcdc4b83012b92deeb154a4f58a529372a594240842ee39f82015bd6b1000011ba9e51a2140003a0780217007f0cc5bc2900a01256c2bbbd54b674a1adb,
  0x6da28dd60770e0d31498747258e8f6e221059c75c86b0f46c2ca2dc573808338000780081d00a01201823ede09819db704a768c928d8c20f2225b68a37581dc42870698f5715e2ad3a3c58e83e24ac9d49874726da764a80,
  0xf46c2ca2dc573808268000040f01d00a01201804047dbc13033b1e65188dd134b63a1d7065ed016135c48880f20b94bb5a5f435ee8c440bbab8238000040f01d00a08fb782632401201878b270cedb82551b184ed03c889,
  0x716db154877d8821443b89110888f92f9682c84c284dcccb73016e2572b818987f0cc1d46fb4b527b24b7b691380b9b769ccc3a6c402fa2b615ddeaa5b3a50d64d57b26529374a1a98596a90d0070f04030000759c75c86b,
  0x2717cd70047b296d962da8b1ab302b8005641eb44577d0a11c0003a01402463806be0148046e2626b803fdf3de40e0000020780e82900a012020030470a60cc05b2f5e78b8038c7c600e57c6315eaa03191aa62b8cc60634,
  0xaa815c23ab9b1d48a9d685aeeaf4382c7d817291da7353d444380000780e80514301231c035540a402369dee5980702e85a0c036149ec9ad4ef017115d39161148700000e997d54be1bc872869bd2f6cbd685a7419c00085,
  0x18f8c17ae31354c5719633c6819ef9ae0dc41c02f0700000081d03c01414c19af3c5d8c318e32c678d0058075ea6a803008012149978c70cf7cd706e255ca158aa565f039c6038b4a77d09c36cd8821dc48883e4c8511341,
  0x4c917b8090f2cbdd833464acd411805909b0c08af40bc7770f8790000f01d002648bdc0484c07617a8de696c402c356590f20031a03b5e78bad8630c678c71903b0000f01d00200c1480500901014c1980b65ebcf17007,
  0x8dd39a9ea222000003a0a431f7907f0000e8331580c81900003c07401aaa5f00a402005602dc40de36ae05d60e02b87f636198ac1410c80e00007000d552f800a0f380b7146d5c17cc152bfadaac55dd750f40001d03c,
  0x74148051410c97baf6da586aacb6ed9b0760000132407613197bb0022014088000740f001009a36d8846b1b64a430468000780081d009a36d89925f00a431f348650ce02d8b622c48234002854acab84008000166a6b082,
  0x8d68a8318000740081e56a0c002808806ac75502900901031c2e8d8698d2dde15b2df88c8a92a29aca2888e24de9c216cab9269a0318000040e80501164801aaa5f00120204688007618c3fdeebdb6961aab275f66c1d800,
  0xbc218d6760d0700001e03a004c917b809a36d8846e690179643506a0000f00131b64a430468000040e81e56a0c0028a181164801ab1d540a40240406365ec6dd83352a0014648e277802c6a8ac12621a8895b4668da16c5c,
  0x10acad542717d2f983ba455c163d3aacd67f71dd7d0baa017d91c06ad169b45bcc0ec0006cbb00ec0000200d5500400a0e0c903d0384aca140883b2717d2f985708f63a9153ad0b5dd5e86a100abb606d3bdd7b61a85a,
  0x5980e00000207001aaa008014c900886a0ae47cd806327011eb3557b1cb302b80000d552f800a012022c285ab4b70959608b731b4318000740f02907f6365043205a0000e81e006be0148050090101081d87f63650432057,
  0x40ed920110d447c1d8000780e80105306602d79e2e00f8c17ae3162a6ab1911fc678d01d8000780e801006aa8148050090100e02b85306602d97af3c5c01c63e305ea19f18b153544e01de32c678d08f9b008f59aabd8e,
  0x8f88af805ac4c017156dec5615dea85a0000081e006aa80281c0b907602004df02ba16af75ed9ad7103501164811f1100b1318971562b7aa15dd833510c388ad8780b40001d1410a431cc30570000e82932f0ce31c23800,
  0x1c4621b4ded422a07698c728358c2d1182563fa5a0f52e818e2b17d8ea9b4c6da20b40003f5018ea2d536d030c60001e42b91a1f82d00000d550050090100e05c83b2ba11c2d0330700001e00801402403038aa82e41d95d,
  0xa929842d0002304ac7f4b42e9408c69ab9c6f28100630000f01d0020702e8055ff01601c1c86a00c2e54b3ac6d68b5d6830a40026f8031dbc15ef9df4606131c4a8c6b40b9b76614446d0b10080eb7b85132711ec1e8eb1e,
  0x1601c180a2c520e59388f60f897112f9a4001804df0063b782bdf3be8c0c26389518d681736ecc2888da1620101d6f751d63c388c4369bda8454084a18e1a85d36b28358c290b9ad08b54b05a6f618ddec2b0401005ac92,
  0x1402404006be15501c3acbfeeb41880b00e0e4186de0ae1d49c5f4be77a769dee2f54eb42d770b40bc31de10197f55cada039639476dcb680180003a5981740e01c000b9e292e5019844318000780081d038758eb4055ff,
  0x7137b54636ecc2846bf85cadb61f69c26bd1845110075d4a0ed7ac540606a110680401002fd129d100c8c21429b2380d000074b0c2801a0aa16e7b3fa42853613bf30be0680003a19a160a3bc305e003016085b80700003a,
  0xbfaaec2a800b437dc082ea0700001d5ee01001aac6ad5b407cc8522a75a16bf85cadb61f69c2601402554a4f0383a83716705e06ace81058b6f00d0000740f00301f010642f72da0381baac6ada454eb42eaa59955c0500b,
  0xb9846b6eaab0ed681700a062eb45d5ff7580242a81a0cc37cac2c75ad643456020dfa0f05838038b716d652ad606800262bbf55d660380000180f808ab148a9d6853215fc2e56d0abaab69dee034b301c557034002c3c4c,
  0x56b876b405f000028048081c437ef705b0000f00143c8ae4002d000518a24b62ec92e0e00003a00c07c04558a454eb42d88b0e509d63ad4cdaa8c828cafe1730881a5125b1764970340001d00603e020c8558a454eb42d7f,
  0xe80301f0115629153ad0baa805009c155f87e0711dab3aabdd70c6b01625970c80001d00603e8dd4f008ab148a9d685b0f620c800a01217ed72eabeeaa527e1d5074413ad9154a11adce071d41b8b3bc80c600159dbc,
  0x29d82a2f05c2be427505e3c2115c3315858eb4ccc557baf242496e64ea0a141dbd78c2680d0000040f01d00603e022ac522a75a175558732016c0506a6480243205cadba821e158da77baf1c265981c5672c0aaf75c31863,
  0x1652de2d65860723c0630000e8ac066b1585adf86f5acb4eca0280000f00103a75a02aff80b00ed68170097581314636ecc34758f05b5eee25111b40d4c90188ba00c07c0455832148a9d685b1161f552662840683196b,
  0xbe092af4ed3bc65eaf0abfa75686d2e855ce10ec4587b3b6f1598260000081d03cc1416c0506a6480180f8090111782e56dd4178f0824a2b0ba61e5f62880a163863c3aac4136aaaae0980003c014024044320c633422863,
  0x648a300301f012020132e40e23b4b5df00a97a6f75edbb85ea9d685b1161f551424cc0a174d7e92e170d185a04c0001d15878e15000557be093d5480603e02369dedbb335965a9e46e150140000740180f80a01202305026,
  0x3f7a4bd53ad0b6217b80a098e241736ecc2888da587285aaaf75ed422c782d84a0a83284fc9744323a3912c2303f8b953c973180091d045888e608540000f02e00a878168961181fc7425c8540000081e03a63c16c0506a,
  0xbd0186f731e0b61a992009be1772ce0280b8aa5278e9adb8441c0555b40707506e2ce150851452be00c650c38af0ac7f0030000eace5e8094f0e1817925846001d3c0060000103c074020035e80c37c02e61164977127d9c,
  0x2885340eacdada0a2130ca8604b08c0fe9740a00003a86b35a4801d1284c80e800005b4ef456d8af0987f43085630c140000780e80100603f7a4bd53ad0b622c3a665ee028263895180b9b76614446d0a16aa010621b4826,
  0xf0650c38781687f1a33047463944b2e40780003a012394b086950d0c0280192aafc80f48f9349f80c8002284a6988540000e81e00a012394b080603f7a4bd53ad0baaac3dedbddb4ef431e0b60b82636e0104cc85120,
  0x310da4040065ee888da026bd01840fde92f54eb42d88b0e5093365f0060a072961d557b6f76d363c16c35324adb847614260717f5e22dd5b58215725603c0661a81d1f4532a1430032000048e52c2a791b854860064a6019,
  0xc34eb42d88b0faa8a12660065847281eada067615a1874ad4a60feb220762b27533923c0180000c07ef497aa75a17555edbdc0280480857eb36d2c3503a10ca859b03c0000103c074a300500b00e0b80484c6dd9868eb89,
  0x3e0280485fda01bc0f000b22a955d609c0eb580e800be00180fda1ad1bdefadf602026c40a75ad7241648190000e81e00201402c0382e0121314636ecc3475c49886d2bdd111b404cc782de5f00c07c045e9bd17baf697a,
  0x58f5aeec2c94e92400c800c040756e6e35a007400680d0a1069d17a03c0001d00603e8dc5d29e0140c4048084957c0ac066758eb5465ff57c06554a4f9840780ea7592144141d9db54b2437d6bb516f3532c30320001d006,
  0xb1161f5557f4cc5082e56dc220e02aad6c04064a6c3c13f25c0e81c5b8b6a4665b006002f85f5bec2040e8000740281880901092af800603f7c40f57f0b95b5d63adb1161d336aa5180676dab503bbdefadf6b800404d881,
  0xb78acc01800c140180f808be37c00f05cadb14af1e1005a1540ed345ac064000020740f1d635a174eb405031bfe02c0388f60e0b80484c518dbb30d1d712621b4af74446d01331e0b61a99200603e02001a4a2b17c6f801e,
  0x86acede0190000f00103a00c07c050090118a5d65ff6b42e9d683114802c1728c1454817b84c00ec9dc4b6e11f98583d1d31088b12b693698897c81a04c00f050194957a769de32f57855fd3ab4369742ae7087622c3d9d,
  0x32b900d56dd85099e2043039617025c25bb8200c8000040e8350116480243c880b370d46c0602a04c80e0000740180fde92f54eb42e3bbdb7b80500957eb36d2c3508766c6c0602a04c80d000da602af1de157eb9ed2d9d,
  0x4c0000100603f7a4bd53ad0baaac3dedbdc0283501164802404019ab06433328055293d6e6020350d40e36fc0aaec0c8000741806c0ea0dc0380e0004e6a791bd100340000301fbd25ea9d685b0f622f6deeda602804e3b,
  0x980243a3692b7621920691caf10b2bc60f21a04131061397612625d9215b1102e5f208410028b78acca526e93c0b40003c014334a5c320500000301fbd25ea9d685d5561ef6deeda6020055a1ad00ec080420e61e55dbc4,
  0x5b560c807750093c4102b050d4ade0c2566529b6dae86428c532ea1254aa4f27a05a0000103c0740180fde92f54eb42d87da7aa9b7c26bdd7b4044d6aae1095d80a0060980cb4b69988d9405b1e2bdcb79b4112f5715e2a,
  0x59b5b6beec27882001f60404c0016eadac100f80028055293e880380000081d03c0060980cb4b69802b11b2807c4942daf72de6d04484c0121d1b4dee01056c0301fbd25ea9d685d5561ec45edda61a808b249acdbeabc26,
  0xc235aed42c3b796e8668587c01680000200c07c043240140443503bb429cd4f237070642b182dadab37055f25c81040026544ca4a8402d0000080506a0060459200603e022f4dee2f54eb4282605a9cd4f237070640cf63b,
  0x1a16e9f00580260000100a0d40459200603f5b6bede605b845766c20aaf116eae2c10ab92b285a2217c000020780e80400a01237c3306a022c900301f4e60ed4f237b420e0c80691ca929a6041d5467b1d96559af1abe95b,
  0x740280480800c07cc824a696d3311b281ca1a42d0df0cd5b409e85563a229d522b363342c3e00260000103aada0180f8083201a43300a0d404592009d5467809ec22cb845e23c62b75ad760555bab8b04079b436a3602c3,
  0x22c903507700daa9b7e3bd84171e26180f2184000020741680400a01237c3306a022c900301f3201a4728130abaab1db6f57ea212caafd85655e22ae4aca168a0130000eb42e88a7548ab12b1b363342c3e00aa0001e002,
  0x11a0342d3a2f548af4d580cc37c348e50aa9cd4f23705b5b566e0abe4b901680007400c0301f014024040260cc37c2d0130c3a169d522ab01a47285504c0000301f01161f5536fdb6ad430d582a4b1ec8ee30c20000100a,
  0x74028048080cfbbe060420bc1840001806b4202d0000040f01d006b0e028298a42600cf17630c638cb19e34354301c580b606c540f8090109cc1da9e46f6841c190c76b36b6a2a19019c0c035a101540003a00c07c05009,
  0x388524090000741a0110205f4db9c98c2094048933990240001e03a2ca394348661be929e36c952656c8c02ed395ae9745b49c19c00006d54dbf613c4b0e0215a85eb2210a69ee35ba0f95e2c70c8002060770bd86031800,
  0x444d04031300678bb18631c658cf1a02d33c596b18550c8c0f5536fb0e320348e5d84f10308350318edc5a2ab107f0441f26426157c80703e0214da9915665c33ed3bdd7b6d295b1053582801278cff4710f5296bea095bc,
  0xb11b1043b893f807eb18120409bd381911564ac114b820e600281203df1ec090000781528bd0b3caa5643d313c21400023346d45c1100006a0602d4df3c4080000020740f0050260a602c521aa180db00480362bb1043b89,
  0x2600cf17630c638cb19e3405baa82ab6fd84f1032012818048000020740f00180a04c14c523153544c019e2ec618c719633c680b4036aa0aadbf613c40c965542a5655c02d81d871901a4048e50c20d40c63b180e2d1536c,
  0xbdd7b5664350c007364a9305cda74e126d37464c5018811064bb8120018080301f010641b78772a58156b6f5da77b8398100440000301f010642ac40c56a178a9591085b8d638200000081d03c00c00c050260a62918a9aa,
  0xa326280c4088325dc0c0000780e80100300c07c050090100982983314802c9862e62a6a981e301818c5c5b6cc65b1319887c68e24442223e4be5a0b2105b622c3eaa3f8155b7a2a025560c8020c0408ad0cd5db6a0127e05,
  0x6978b311e2b6d38a81581870412c29e2610ebdd9462270d83044af90acc4053032042060000020780e9b562cc578a9a634bc46da4b7d580c002405b0367c6d043b8911088b2b9fc30b8972ee22d92be41769c24da6daaa2a,
  0xd414c521aa04c0001d003014061da011094301db81800004af800300c07c050184e60ed4f237b420e00c0000780e801006ab007c095f103daaac3d88be000c0500901008301022b433576da8049f816f75ed5990d40e34c,
  0x70dbc045dc03bc2ebf05c0c780b02ad60840000301f0140ec0d5a1070000013240a62918a8350000280182d00c07c095f103daaaf80260315a1b781a0300001d026768044250c076e0b40024f500aa40d01a0000f01d002,
  0xd92143308324f4be82d8e60a83206188e0510ca495bc27a1400003a0dc3a80e167b360bc2a8000780280415b5e6d2d4989c0649e97d05b8b70acf28f38f30fcbe0540000e81e3a86bc0bb656c90a00000301fbe207b555f0,
  0x602413012be00b41a8380301083bc0cc040180fdf103daa9b7d87cccaef02808db7672f75ed86a1571662bc54d3f10307c4b889a634bc465bd7f9f467c21dc49f21382217ca2a9ad55cb295b105b4eec8bb49ea02c465d,
  0x6028048260257c016835070060210778198080301fbe207b5536fb0f9995de05011b6ece5eebdb0d42ae2cc578a9a634bc465bda7e205fec1cfa625606cfb11087712220f92f913814029b100ac0c8280000040e81e00a,
  0x140240402b04b66c128000780280482600604af802d06a0e00c0420ef0330100603f7c40f6aa6df61f332bbc0a0236dd9cbdd7b61a855698d2cb785009602d81b3e36821cc2b890a000004b8209621cc2b860960000103c,
  0x4c00c095f005a0d41c0180841de0660200c07ef881ed54dbec3e66577814046dbb397baf6c350aad31a5e236d2095b502b2de141a7b5ec404e97fb513e612c0003c698d2cb780909602d81b3e36821cc2b890560001d006,
  0xbe37c00f587d540b41a818070dbc212800ef99a066db57780b02deebdb6721acd610555c2ab4c69656cb296fc46da412b6a056d98258c06ca131942ff0b61d05f889051091b6dbc14c0853d14a4dd274018000040f005009,
  0x14cd44933930d409c4781113069c0301f0111b56b6f54bea0127aa9bd37b870a452f456e9d685b1161f5536f4d0a52851123bf384be07d88e5eccbc700240000500365fb78198030000f00103a0140980301f01202001812,
  0x10db28933520672198eb403baca045b880d409c088986d256c713c60cc102f6a4503065e589dfa825f4f4c4703000284c922240600003c00400c0500501601d7a023012210eeaee5f021819b2890cc75a008b0886989bb6d,
  0xd423db1ab8b1161ccf1b2528b8874821da77baf695b1c406041282b3a52559c32b78340090000780eacada101400cd38080cc563607090420000103c074028019a7be00180f80832058434d63046014058075e823c04af8,
  0x9ab7a6cd8692c2198ac70904a0000301f010dbeb16aaa45a169d0180000081d03c01400cd3da102580a065f000c07c041902c21a6ca80501601d7a023012210eeaee5f021819b2890cc75a008b0886989bb6d14cd4493393,
  0xd423c0882734e0180f80901004812d88b0eaef02c0c0417c0cf0692c23a41402b0716f2db2b30240001d05828e341e10380016a2cd2cc0560001d5d8b377356a05828f669e10d00500001d595d0a0795c53abe3814bd522,
  0x5e877419b280d423c08c8663a69c0301f0116540c012d11663685bab7769742aa519eb1ec4587d55562ec59b5286cb6dad438c52ef819e9a25847492a1590b8090000780081d018b2a0280182300a02c03af43babe019b28
]
private def chunks0RR_10 : List Nat := [
  0xd5410010022040000325f00841dc2000001400c0280b00ebe01986a046bd04781104e0180f808b4204939a37034a7af819008267b1dacdadb5f42fec27882022603e0240001e002b420280180501602403af810cbb89b823,
  0xd9b985a88a6249465c9b2a22477d22b9f9da58c3ec690240001d1500c08228f82200008005003046014058075e877404af810cbb89b8126a2ca8920120000280180501601d7c0330d408d7a08f02209c0301f07606158d87,
  0x800000103c0140240180501601c420235e8775772f810c0cd9448663ad004584411e0180c363024082d09a671009cd381f011560c84d5a44a0127c0ca7580b02e85dea97d6b588d55b4ef715b1c4b321ad572a00883a37e,
  0xf0016020140240180501601c420235e8775772f810c0cd9448663ad004584411e0180c3630401a81381113069c0f808c0af116b6f54bf7c6ce5ee104078ad8e29adaaaab9650810c87a93b8a3248cb84200034067dbc,
  0x40028019a700c07c046020857c01bc6d7881181282500009742e8804a0001e0020140240180501601c420235e8775772f810c0cd9448663ad004584411e0180c363041656d086a02209d4024f5521095dd8744ca4a85042,
  0x3babe019b2834e024040280560e2de5b65660a00003a07800810595b420280180501601d7c0330d409c11af411e0444c1dd6512198e9a700c07c04598da16eaddda554a33c3315858ef1aec07b1a27183144f0840001e018,
  0x5f00cc35027046bd0478111307759448663a024431a700c022ca818024096062ae4acae2f8563b1161f6119e0d258474842050b8810deebda56c710820810c88a1291eb1465b1ca0240001e0020400280182300a02c03af4,
  0xb420280182300a02c03af411ebe0199a7be004c0c813000082d080a006014058075f00cc350235e823c0882700c07c0427346e0694f5f0320104cf63b59b5b6be85fd84f104044c07c07c0003a0780081000a00601405807,
  0x762a30d4b926a205c09000004da9b410c0100001e03a7622859e39665ce15c304a3e88898807209edb548a8c7240180003c0140200480600669c1001f03004809c0cc04096ac4d5c0bbd56b01cbdd0d40180007807c09020,
  0x26ebb845051dbc21c098000780e805008006ec5cb3b334d88b123166cc430098000740f1cb006754e09d8b3c5180c80930f61c124456de0a221c090000780e9d89a972c019d5072ca6049a88140240001e03a72c019d5072,
  0xc46da4c236a028eccd36226cd890018000740f00100372ce080300a026d31a5e236d2611b50122deea8390a16799599c4863e9a71c91260280001d03c006e58033aa0e4e0850b3c01402009349027959871f4724e2c0bb8d,
  0x1740440e80007800c243960773080c800ab0ed80eef7b041d80c000078e58058075ea0e40a000078cf003884149b78263896dc88b308130000f1cb00b01600045051dbc21c050000040f01d00a006e59d8b8200c04da634b,
  0xb1161c17ab3b780840016f5198170331350e5a02308558a52135ca30420001d602038174a8605c0c2c02302000000d54a4f0eea0349de8ccfa033966603582d6e683c0497f02ed25b0b82b759d177b434568f58e07c0003a,
  0xd1c9b74250ed22a0eaa8280000081e00307402d81b966481a80e81f758eb54635a05c04cda0070614836f0310120957e5e8d01b1b0585dd07a281280001365606020ba5b8e9d685042a9412800075808048215721b8b38ea,
  0xd8c174128000740081e3966481a80e81f75802c03bad061b781880904a0a206598040094000020780e801825d11a15cb3240d40740fbac01601dd6830dbc0c554a4f012bf116a96bd1b1b058750bba0ef5ed2dc7a3350d91,
  0xba217713eaac260200e86a64807d71e2911fbe983d6cc23896aeac7c4559ab5ad25d163161dbbcf79b414678cf20a00003aba380ae381caac0a00000207800c1d3966481a80e81f75802c03bad061b781880904ab180c87c,
  0xc1d5d10c0360a804ece39d341672cd19d73605dd5584d6ae78cf39b415d67ad84c967553b5b9ef3e673cfd9ff046075c20ac00003ce3aaae8d5d58f59b3daeada168ac5aca0560000103ace39d341672cd19d736009,
  0x60becadd8b3763d596d054ab507bee25ab032b182f0000e80184858d7a34060b0eba0c82debda55bd656e207a6c02badcdee6eeaa82f00000c1d009056b183e6c60ba0ac0003a0137473885d0500af0101cc0b8182302b,
  0x7a003016054be0e00003a05f562cadd8b3763eb10328198081c6057881b8b38551d57c6ce5bb08a0796b6dcafd5b3516100e25ac76bc803c00001d8fb2a3dd702bb5a95541c0000077c2b18435aba201bbc4d0a11819000,
  0xe801ac6d0011b6900905fb3817800006b1af40487cc09c0c82f00000c1d02fab0078242c6bd1a0305eafb1161f41a4a3760f56e60207097d5d60603c0001d5e8d5e37cac066d6da02465b98981bc22e100e25ac76bc7,
  0xc820fdc1807a000018485b9809635e8d0182c1c25fd06b816c606ac96774868405e1f36868dd160bc0003c07400d636d2d001181ede8090f981781501e0118e6ce73a0bc0003a07814af4066d00e58033823f683e0e03d,
  0x7c1002081501e0118e04d73a0f40003a07c102e8809016134038270661a80e81f758eb4188300bbb7820800bfe0340283504c0b40f8400000e81e5d10c014b38b9600ce08fda088300f80003a00774430052ce2bf066382,
  0x740f5db671c243302004101202c0384204e0cc3501d03eeb1d68310600a36f0280000eb0106eba2181978d81d4f8c210000740f30106eba21800a80f008c71ceb2f1b03a9f18410019c7096025737241e83d0000f01d03d,
  0xba37fc068050a6025d80420381331134b70d8903682c07a0001d03cc05814375d10c0e5803382d568221282f00000c1d03c090b730102fba39c70969707b89ddb6fab0e182c1abbc0a1b81439600ce0b55a0884a0a000003,
  0x10540b381cdbccd19ab255e9218430dc3ba23cd900e18c004460227100040003c00ebb804b89116e203a083d9afbda8977248f25950013c70f4008000780e81981d0d409f1100b00ed30189ed130c5c218000780bf02e02,
  0x2b6301613ba2ae420e27b0e02405abb08401ebe02706610d6ea420d40740401cdeea8b6f5d95e8b1c47d6c4efbe92caaf51144c0700007400ae8860c059c7715c6c0b89ec45875a81bae382f07a1040480b08401c19843,
  0xa4c4ee42d8c277440480bd7201c138330869083501d0105042e950545b799aaf439023c64a770440beb26f75bdb76fb82f00000f38e74d04b5589dc8c0caed5d55bb056056902f00096557a88a2608800003ce39d3412d5,
  0xc1d671ce9a096a80101c0340482cc45ae421046c0c0380003c01a14c02dff7601330631d70d8903682c0580000183c0759c73a6825aa0040760608c0bc0a80f008c735cb9d01c0000183ace39d3412d500203b03046,
  0x693959871f4014e49c5aee02e4ddc68060000f01d39600cea9d5b82678cbdd98876641475180e00000f38e74d04b570100176d7255c80100000c1e03ace39d3412d5c057443000101ce580303e704820236060dc87212801,
  0x1601c073ac1740c41cb6b53cabb6f2374ac1d6f5ed25957280f22d52d4c40900000c0a00083505a2000700000c0a000dff01a0141a82605a200050000740081e396678285d8806704ea83900ec458918b1846d4d98091a6,
  0x6623c0e88007a000010066a67c003af802e1a81982f0000e80303c02ac700b8000040e80303cc040280935304c7c00a8076380480003a07801b0100a02405407804639ad0038120000080303a00780805028002b1af4009,
  0x7582e8188396d6a79576de46e95925018d1407916a96a620480003a00c0080081502e03c02007149b91d603e0000081d0060140a00083d02a05c0780400ee74f86e42ac06c0b03d0000180502f0500040582300ebe17a027,
  0x7abd01c60611eb601dd6eda0aed5d59daf4b78208000077af692cab9a0f800006074027405e8ab1abf5524a0cc5606f8180de060000030040181d028002b1af4680c17a0f5b6020140f409558d5faa81f00901609807007,
  0xee74f83da6a610b5a03d01400001806050005630124bf6535b0410840281e80b04c038038310720636f00a001a001c60608c1080003a00601804828002b180925f07d653405e8564f6b110270660b0f804300e0203aede,
  0x58fb48070000060181400158c028095e800a0f41180b07001f692f458e23c3e03b07a000018020740180681502e03c0200773a7c3641566a606f5a0160240000183a0040181400158da02f40124be0f80500d02a05c07804,
  0x58c0280903d04c039d60ba0837fc0a365c6a0040000200c0e801828002b180501207a098070ba53c0c5d6009d8d7a0240396d7b7815a370ea8b54b6d2dc4ab92b531082000030030500056300a0240f4135e80760383e038,
  0x58f5bc8280a00000c0303abd1a0333e72c17a0eb4801919810246a2d8c0241300a0760d5d802d0f806963ee80140000303a012eb2ff831029b781285d0ea0334558a8bd8402bad3dcd6801f80a0000180103c07400c14001,
  0xc4faaaaead0df559ab5e01c22ba2fadf75ba0a0005d101d89eb66fa01c0000322d4d4a5a8681a0000eb38dd13615737d6015736d7042b2b41b75715f601c000030030037a333e80d8d9c80500504602c03af411e0ec3e1b0,
  0x5a9080faa204407713828df55b01180007401ae8809d72177110430580740003c006018052c6c279c6e8801090014179a704602c03af85e809c1988f4840753b81f5440880d00e58e0a0d855cdf58055c85901c00338dd1,
  0x2121636bcce384ddb6ae0d63315fed8c13806ca03fdb964d70df5bee0d80700000c00c00848014b1ae8e1301c08dd65ff06205005ede00e07415e275f8aff7d028ad80280000300c0381300a58d84ee88010909dc1abb0,
  0x1d232ca680ccf9c824569d440edd65ff75a0c40a00b64801c0c830031b780c0000060e80300a01c0064603eb29a02b4e67ce5810246a2bd0025593dac440cc1600b08601c040757edb7b082f458823edd83b03a00003003,
  0xc0981781d0000180882d066be00880000602807680ccf9c80c07c03b61eac5e8c17a0c00c8cb29826b4e04091a88ddeec5c96c7082c40320001d006012eb2ffbad0620500581e00fb781801400000c1d00200c07405001,
  0xc0280681501e05c0239d00e7c00d9566a7ad00b62ec618c719633c68121402165520600c00000601b24671ce9a09072775453a00c0000060080304801403b33e80ce40603e014032100058070220740fb2462adac05000,
  0x7400c030020020280681502e03c0200773a7c0ab353037ad00b01801cb18096ea0020001d0060060080c00a01a05407817008e74039f0036559a9eb402c006e8e71ce984f4100e4efae71f627051afeb600e00000c0103a,
  0xc68d4f38e74aa9a09402165528393baa29d003800001b1f5655880acce013390040000e80180600402c0a9f004f8bb18631c658cf1a35341c9dd51628014000008060040eac7d5956202c0a80f3e009c096eadc9bb402000,
  0x6b009d9781501e834055955ab808095f0ab40de36e055c17ceb2065576aeac480a0000e80100300c7c1a980b02a09f17630c638cb19e345449dd0700450085a742a90240000103a00c00c0200b02a7c013e2ec618c719633,
  0xdf148966047a7567c19843d0a15cb0d76668cd4740c977c0380000200c01003817022c918ab6b014000030020020e80180b3e00541380f00802ab1e498198081c25fd9d8180200000c00800803074038021f064802c0b81b,
  0x4bec4c095d0b9f80009000006b615dd6e024000018010740f00300a00801c0b81d0120440fdf0aa958d3baa248406acaad5ab58081bc6dc0a3dd705f354d592ce82a576aeb68022b13582c0e8f0a4215692c5b05840a1ae4,
  0xc137400c01ebaf710762e1bee078000030020e80358fab2ac6b4e67ce52300c5d0d8d82702563d457a004c7e5a7703082e4beeb840cbda7ec10c0f00020b682b7d9fdb806400001ba173f0001800000558e67ce55a701038,
  0xdbc09804de8ccfa02b1d69ce407f5158fab20482f48cc09826e8018d8cf6b745d7b80b4f082e4bee0657080a0000180180100801c0b81103a0280758fab2a593522d31e0480f05e00800000803b1f56558e67ce55a646604,
  0xc520140000300c0040200d00a0b00482606a0b71100a4eea892101ab2b63d6a840c057c2aa55a8da0df028f75c17ceb259d054aed5d022b13582c088508eb4960de4c20b900200000c00c1d0010080b31100d00a0b41a853,
  0xc04070105560340000200d01c0481e0010220180530300e05c099b40614801cede06363ecadd2dc76629d2a5043a140c000022029460120000381d02e01c0000203a75a044000046b403800004bfe0340000475802800004,
  0xc010059f002a05cab32404e06c078a402c008000010060340880a00c01002d955ab8080381707202418830011b7847b07c4b8880c01403806b030140000180680100800ecaad503001c0b814d78050000060080e818809,
  0x5c0aede0260000b00f0100200000f01c028090020260380000f00c01c0501106005c0000f00c0101881600003c030090120000380400c03c1c81500001c0681701e0000100600e01c00002078c0c0580001a0080503a,
  0x1605c04012028ae40e55876d762b12dd56329f7bd88b0faa84da66284b513a15192001400004c440100000400b8940200000801d8380400002c0b96f0100000400411e0100000e00c02cda00b00005c088060140f290017,
  0xa75a1771e05ba09204f0460ae038000020740100080300c03c0b0090278080a005c0d816ab01ab297416c007198b82f85f30ae0c80380000203c0980902d566e2ab102011b7b85700e0000101302c03c048010060180880a,
  0xd0b75ee88140318158980e08c068665f0c2815f005f35c00380000101e04c04816ba54eb42846dc7566e009b0aeb7afb81a0000080180d00201ee953ad0bb8ee8e02028ae636846b0ebf2c88240300000080f0260240b5d2,
  0x300000100301a01800dd2a75a1403ad5b99b8ee88145731b6c3afc049702c8addaf2038000020060340300102980803dd2ba3b8e9d68501d8181bab95f961ee00245bb646bc8070000080080300c03c0980902c01ee953a,
  0x5f80a00700000400c008075aa052e8dd7dc603b04dd003003302601c1ab0ac8d8b034b9c0600001e024098165a60330561057e0300000200600403ad501d74304dd2a75a1771dd7ba20502344cb0faa87e5915a6afd5ad82,
  0xb083042d0de959eb62e259cb92b15f694e0180000200200c0303a01204c0b00f01801d6a814c137403005d1b0540070b0d551323f561b9f55e53ae109c038000020260580480f0740040180d01817403ad50295533bef4,
  0xa0000103a0060340080f0260240b01400eb540600e00b8200305d030bf2e28575c57d8010000060081d00f0260240b00c00c1740701400eb5402e07c113fef805751c4e344577d0a0600000200200c030075aa0500600e,
  0xb0e07c00007b1007800007d5407400001ac407000002bd606c00002d5e06800002bd806000001b8a05000001ab2048000120112400400001e058a080e00001803e7200c000015630180000168000e0000166700c000015e8,
  0x74928140000740140100401201ded00400004c048c704e0001d05204c00000dd802e0000b80b28402c000029180900000c5b808c000070055bc1100002e02ca88110000440526601400000dc0042000050114e808000007,
  0x2c0240980f0ae0240000102c04c0480f12c00400003005b480180000400f6302d0000040980907403c0b034058000008020520a400005002009e980500003000805db60ac0001302c0240783a0ba0a80001600a0240980f,
  0x207c0300000207802000002068018000020b40100004c09c070040520040302a042024160020020000200301806c0c001053734120230240504d809dee0040000200e064010000040e00600002a03c0680c00c09403000,
  0x1360040000100402c0800300003000ef70020000100100601802801000030018280180000382201a000030020060ac05800008018058040000100300a01400001001038008000020035600600000405c0480000207403800,
  0x400c0080400e02804001000004048110020000080904000c00003002035648020000040100b
]
private def tree0RR : CTree := CTree.leaf 11 11 2047 63 2763 98 (tags0RR_0 ++ tags0RR_1 ++ tags0RR_2 ++ tags0RR_3 ++ tags0RR_4 ++ tags0RR_5) (chunks0RR_0 ++ chunks0RR_1 ++ chunks0RR_2 ++ chunks0RR_3 ++ chunks0RR_4 ++ chunks0RR_5 ++ chunks0RR_6 ++ chunks0RR_7 ++ chunks0RR_8 ++ chunks0RR_9 ++ chunks0RR_10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0RR : checkSymTree 746529 183072 autsM0RR autsA0RR autsB0RR specs0RR (cubeToCls [(141, true), (99, true)]) tree0RR = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0RR : Refutes (746529, 183072, [(141, true), (99, true)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(141, true), (99, true)] hc specs0RR tree0RR autsMOK0RR autsAOK0RR autsBOK0RR check0RR

private theorem close0R : Refutes (746529, 183072, [(99, true)]) :=
  splitEdge (i := 141) (by decide) close0RL close0RR

private theorem close0 : Refutes (746529, 183072, []) :=
  splitEdge (i := 99) (by decide) close0L close0R

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro pr hp
  change pr ∈ ([(746529, 183072)] : List (Nat × Nat)) at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ofRefutes (a := 746529) (b := 183072) close0

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1.closes
