import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy and contributors, H3 graph checker and soundness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/35a2b9cb62597dc85b7c29e289cff78d3b115ee3/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e9d1f0c6f99790afbfc6ab9d94d7b253d721b44/proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.lean
-- 24頂点のグラフに対する既存の検証器を使用し、下記の分割の辺順と判定条件に合わせた。
-- https://github.com/lefttosolve2/open-math-agents/blob/9289651bcc2e394291182ca34dda2ad0edd8a45b/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R1.lean
-- 条件を固定したグラフごとに導出を生成し、Leanカーネルで各節を確認する。

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1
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
private def autsA0L : List (List Nat) := [[0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0L : autsA0L.all (isAutWord 7 946323) = true := by decide
private def autsB0L : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0L : autsB0L.all (isAutWord 7 453408) = true := by decide
private def specs0L : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0)]
private def tags0L_0 : List Nat := [
  0x49c7100049a7100049671000494710,
  0x520710004a07100051e7100049e710,
  0x5e67100056671000526710005a4710,
  0x596810005aa710005e8710005a8710,
  0x5da8100059a81000598810005d6810,
  0x5a0810005de8100059e8100059c810,
  0x5e68100056681000526810005a4810,
  0x494910005aa810005e8810005a8810,
  0x5da9100049a9100049891000496910,
  0x560910004a09100055e9100049e910,
  0x5e69100056691000526910005a4910,
  0x496a10005aa910005e8910005a8910,
  0x49cb10005e8a1000566a10005a4a10,
  0x59ec10005e6b1000566b10005a4b10,
  0x5aac10005a4c10005a0c1000560c10,
  0x5e0d10004a0d10005ded100049ed10,
  0x5aad10005e6d1000566d10005a4d10,
  0x5e8e10005e6e10005a4e100059ee10,
  0x5e8f1000566f10005a4f10005aae10,
  0x5a9010005e7010005a5010005aaf10,
  0x5e931000569310005ab010005e9010,
  0x4966180045661800454618005ab410,
  0x55a6180045a6180045861800556618,
  0x55e6180049e6180045e6180045c618,
  0x526618005a4618005e261800460618,
  0x5aa618005a86180056861800566618,
  0x596818004568180059481800454818,
  0x45c8180059a8180045a81800458818,
  0x5e2818004608180059e8180045e818,
  0x454918005aa818005e681800566818,
  0x556918004969180045691800554918,
  0x55a9180049a9180045a91800458918,
  0x55e9180049e9180045e9180045c918,
  0x526918005a4918005e291800460918,
  0x456a18005aa9180056891800566918,
  0x458a1800596a1800556a1800496a18,
  0x59cb18005aaa18005a4a1800598a18,
  0x59ec180045ec18005aab18005a4b18,
  0x5aad18005a4d18005aac1800460c18,
  0x5aae18005a4e1800460e180059ee18,
  0x5ab018005a5018005aaf18005a4f18,
  0x49652000494520005ab41800569318,
  0x49e5200049c5200049a52000498520,
  0x520520004e0520004a05200051e520,
  0x5a85200056652000526520005a4520,
  0x45672000494720005aa520005e8520,
  0x49a7200045a7200045872000496720,
  0x4607200049e7200045e7200045c720,
  0x454920005aa72000566720005e2720,
  0x45a920004589200049692000494920,
  0x49e9200045e9200045c9200049a920,
  0x526920005a4920005e292000460920,
  0x5aa920005a89200056892000566920,
  0x498a2000458a2000496a2000456a20,
  0x45ec200049cb200045cb200049ab20,
  0x49ed200045ed2000460c200049ec20,
  0x45ee2000520d20004e0d2000460d20,
  0x5e93200056932000460e200049ee20,
  0x4986280049662800494628005ab420,
  0x55e6280049e6280049c6280049a628,
  0x526628005a462800560628004a0628,
  0x5e8628005a8628005e662800566628,
  0x598828005d6828005d4828005aa628,
  0x59e828005dc8280059c828005da828,
  0x566828005a4828005a0828005de828,
  0x5aa828005e8828005a8828005e6828,
  0x49ab28005e6a28005a4a2800496a28,
  0x5e6b2800566b28005a4b28005dcb28,
  0x5e6c28005a4c2800560c280059ec28,
  0x5a4d28005ded280049ed28005aac28,
  0x59ee28005aad28005e6d2800566d28,
  0x5aae28005e8e28005a8e28005a4e28,
  0x5a5028005aaf28005e6f28005a4f28,
  0x5ab028005e9028005e702800567028,
  0x454730005ab428005e932800569328,
  0x458730004967300045673000494730,
  0x45e7300045c7300049a7300045a730,
  0x5a4730005e2730004607300049e730,
  0x568730005e67300056673000526730,
  0x496a3000456a30005aa730005a8730
]
private def tags0L_1 : List Nat := [
  0x566a30005e2a3000498a3000458a30,
  0x55ab300049ab30005e8a3000568a30,
  0x566b30005e2b300049cb300045cb30,
  0x45ec30005e8b3000568b30005e6b30,
  0x566c30005e2c3000460c300049ec30,
  0x55ed300049ed300045ed3000568c30,
  0x5e6d30005e2d30004a0d3000460d30,
  0x5e2e3000460e30005dee300045ee30,
  0x5e6f3000566f30005e2f3000568e30,
  0x5e933000569330005e3030005e8f30,
  0x498a3800458a3800496a38005ab430,
  0x49ec380045ec380049cb3800518a38,
  0x49ed380045ed3800460c380051ec38,
  0x460e380045ee38004a0d3800460d38,
  0x596a4000456a40005ab438005e9338,
  0x59ab40005e2a4000458a40005d6a40,
  0x59ec400045ec40005e2b400059cb40,
  0x59ed400045ed40005e2c4000460c40,
  0x45ee40005e2d4000460d40005ded40,
  0x5e3040005e2f40005e2e4000460e40,
  0x498a4800458a48005d6a4800496a48,
  0x5e8a4800568a48005e6a48005e2a48,
  0x5dcb480049cb480045cb480049ab48,
  0x5e8b48005e6b4800566b48005e2b48,
  0x5e2c4800460c480049ec480045ec48,
  0x460d480055ed480049ed480045ed48,
  0x45ee48005e6d48005e2d48004a0d48,
  0x5e2e4800560e4800460e48005dee48,
  0x5e6f4800566f48005e2f4800568e48,
  0x567048005e3048005e8f4800568f48,
  0x5e2b50005ab448005e934800569348,
  0x5e6b5000566b5000526b50005a4b50,
  0x5e2c50005e8b50005a8b5000568b50,
  0x5e6c5000566c5000526c50005a4c50,
  0x5aac50005e8c50005a8c5000568c50,
  0x5e2d58005ab450005e935000569350,
  0x5a8d58005e6d5800566d58005a4d58,
  0x5a4e58005e2e58005aad58005e8d58,
  0x5aae58005e8e58005e6e5800566e58,
  0x5e2f60005ab458005e935800569358,
  0x5a8f60005e6f6000566f60005a4f60,
  0x5a5060005e3060005aaf60005e8f60,
  0x5a9060005690600056706000527060,
  0x5e936000569360005ab060005e9060,
  0x526f68005a4f68005e2f68005ab460,
  0x5e8f68005a8f68005e6f6800566f68,
  0x527068005a5068005e3068005aaf68,
  0x5e9068005a9068005e706800567068,
  0x5ab468005e936800569368005ab068,
  0x5a8f70005e6f70005a4f70005e2f70,
  0x5a5070005e3070005aaf70005e8f70,
  0x5e9070005a90700056707000527070,
  0x5ab470005e937000569370005ab070,
  0x569380005ab478005e937800569378,
  0xa10620109906201005ab480005e9380,
  0x89462010b9062010b1062010a906201,
  0x99882010bd862010bd462010b946201,
  0xb9882010b1882010a9882010a188201,
  0xa44a20109c4a2010bd882010bd48201,
  0xa44c20109c4c2010b44a2010ac4a201,
  0xbd8c2010bd4c2010b44c2010ac4c201,
  0xb4e22010aca22010a4a220109ca2201,
  0xb4c83010bc883010a48830109c88301,
  0xa1ca301099ca3010bd883010bd48301,
  0xbd4a3010b9ca3010b1ca3010a9ca301,
  0xbc8e3010ac8e3010a48e3010bd8a301,
  0xbd643010bd8e3010bd4e3010b4ce301,
  0xaa0c4010a20c40109a0c4010920c401,
  0xa48c40109c8c4010ba0c4010b20c401,
  0xbd4c4010b4cc4010bc8c4010ac8c401,
  0xac904010a49040109c904010bd8c401,
  0xbd644010bd904010bd504010b4d0401,
  0xb24e5010aa4e5010a24e50109a4e501,
  0xbd925010b4525010bd8e5010ba4e501,
  0xb4e25010aca25010a4a250109ca2501,
  0xb2506010aa506010a25060109250601,
  0xac906010a49060109c906010ba50601,
  0xb4526010bd906010bd506010b4d0601,
  0xbc926010ac926010a49260109c92601,
  0x9ca26010bd926010bd526010b4d2601
]
private def tags0L_2 : List Nat := [
  0xbd646010b4e26010aca26010a4a2601,
  0xaa507010a25070109a5070109250701,
  0xac907010a4907010ba507010b250701,
  0xbc927010bd907010bd507010b4d0701,
  0xbd647010bd927010bd527010b4d2701,
  0xb4d28010ac928010a49280109c92801,
  0xb4e28010aca280109ca28010bd92801,
  0xaca29010a4a290109ca29010bd64801,
  0x7a883110728831106a883110bd64901,
  0x82c831107ac8311062c831108288311,
  0x728a31106a8a311083c831106b08311,
  0x7aca311062ca3110828a31107a8a311,
  0xa354311083ca3110730a311082ca311,
  0xa3d63110a3d4311083d43110a394311,
  0xa39a3110a3583110a41631109c16311,
  0x7a8c4110728c41106a8c4110a41e311,
  0x82cc41107acc411062cc4110828c411,
  0x83d441107354411083cc41106b0c411,
  0x8b5451107354511083d64110abd4411,
  0x83d651108b1651108bd4511083d4511,
  0x9b946110735461108b9a51108bd6511,
  0x9c146110a3d461109bd4611083d4611,
  0x9bd6611083d66110a3166110a414611,
  0xa3586110a41661109c166110a3d6611,
  0xa41e61109c1e6110a39a61109b98611,
  0xbc144190bbd4419083d44190bb94419,
  0xbb584190bc16419083d64190bb16419,
  0x728e5190bc1e4190bb9a4190bb98419,
  0x7ace519062ce5190828e51907a8e519,
  0xa354519083ce5190730e519082ce519,
  0xa3d4519083d45190a39451909b94519,
  0xa39a5190a3585190a4165190a316519,
  0xbbd4719083d47190bb947190a41e519,
  0xbc16719083d67190bb167190bc14719,
  0xbb9a7190bb987190bb5871907358719,
  0x729062106a906210a498b190bc1e719,
  0x7ad0621062d06210829062107a90621,
  0x73506210731062106b10621082d0621,
  0xb3946210b35462107354621083d0621,
  0x83d66210b3166210b4146210b3d4621,
  0xb3986210b3586210b4166210b3d6621,
  0xabd4821083d48210ab5482107354821,
  0xbd60f210bd9ac210ac1e821083d6821,
  0x829272907a927290729272906a92729,
  0x83d2729082d272907ad2729062d2729,
  0xac16729083d67290abd472907354729,
  0xa35492909b54929073549290ab58729,
  0xabd492909bd4929083d492909b94929,
  0xa3d6929083d69290a31692909c14929,
  0x9c1e9290a39a9290a3589290a416929,
  0x7a928310729283106a928310a41e929,
  0x82d283107ad2831062d283108292831,
  0x83d2831073528310731283106b12831,
  0xa3d483109bd4831083d483107354831,
  0x9bd6831083d68310a3168310a414831,
  0xa358831073588310a4168310a3d6831,
  0xb354931073549310a41e83109c1e831,
  0xb4149310b3d4931083d49310b394931,
  0xb4169310b3d6931083d69310b316931,
  0xb39a9310b3989310b35893107358931,
  0x7ad2839062d28390829283907a92839,
  0x83d28390731283906b12839082d2839,
  0xac16839083d68390ac14839083d4839,
  0xb3d4939083d49390b3949390b354939,
  0xb3d6939083d69390b3169390b414939,
  0xb3989390b358939073589390b416939,
  0xbd60f390bd9eb390ac1eb390b41e939,
  0xa3169410abd494109bd4941083d4941,
  0xa4169410a3d694109bd6941083d6941,
  0x9c1e94109b989410a35894107358941,
  0x3a1820a4a0f410ac1e9410a41e941,
  0x621820005a182000521820004a182,
  0x639820005b982000539820006a182,
  0x3b2820006e2020006da020006e182,
  0x632820005b282000532820004b282,
  0x5ba8200053a820004ba820006b282,
  0x64b020006e2820006da8200063a82,
  0x543820004c3820006e3020006db02,
  0x5390a0004b90a00064b820005c382,
  0x6490a0006c10a0006390a0005b90a
]
private def tags0L_3 : List Nat := [
  0x4328a0003b28a0006e10a0006d90a,
  0x6328a0005b28a0005328a0004b28a,
  0x63a8a0005ba8a00053a8a0006b28a,
  0x6da8a00064a8a0005428a0004c28a,
  0x6e30a0006db0a00064b0a0006e28a,
  0x64b8a0005c38a0005438a0004c38a,
  0x5a19200052192000421920006dc0a,
  0x63992000539920006a19200062192,
  0x6c1920005c192000541920004c192,
  0x4c2120006e1920006d99200064992,
  0x6e2120006da120006c21200054212,
  0x64b920005c392000543920004c392,
  0x5ba1a00053a1a0004ba1a0006dc12,
  0x6c21a0005421a0004c21a00063a1a,
  0x5439a0004c39a0006e21a0006da1a,
  0x4c3a20006dc1a00064b9a0005c39a,
  0x6dc2200064ba20005c3a2000543a2,
  0x6db2a0006c32a0005432a0004c32a,
  0x5c3aa000543aa0004c3aa0006e32a,
  0x6dc320005c3b20006dc2a00064baa,
  0x330630002b063000270630000f063,
  0x1c01b28b1c00f28b000780630003a063,
  0x240000000c000000041c06528b,
  0x6c000000640000005c00000044,
  0xcc000000b40000009c00000084,
  0x56400000554000000f4000000e4,
  0x5a40000059c0000059400000574,
  0x5fc000005ec000005d4000005bc,
  0x6740000062c0000061c00000604,
  0x101400000ffc00000ff40000067c,
  0x1044000010340000102c00001024,
  0x106c00001064000010540000104c,
  0x110c00001104000010840000107c,
  0x11340000112c0000112400001114,
  0x115c00001154000011440000113c,
  0x134c000013340000132400001164,
  0x13a40000138c000013740000135c,
  0x13f4000013e4000013d4000013bc,
  0x1464000014540000143c000013fc,
  0x156c00001564000015540000154c,
  0x15940000158c000015840000157c,
  0x15f4000015dc000015c4000015ac,
  0x1684000016740000165c00001604,
  0x17840000177c0000176c00001764,
  0x23e000017ac0000179c00001794
]
private def chunks0L_0 : List Nat := [
  0x76e001dbbb8772735db800880ea5e29bf8500020e47484f0aa0e0008350d2144298380020d2208370720d8004410d21ac340008820d41b8360011041a83400213c748690d0004278e90a21400084f1d1102200011d213c27,
  0x10e87867800404811ff2020011cdfdbfc000fedfe3fd404fec001df3baf61f780081702a062157ae00237bd57ac001eabd67ae775ea8008e2fb5f70007dafb9f79ef7da000f0a063e6f75dc80076eeb1e41bd77000236bb7,
  0x32a1467a644d28b094a2d01e07d460cf0008d40c80d03aa2d3480046cedd1ac7484e3cc8511816289c188415988dc0023627018c79a422700023a2694d49ac94a3600109d1aa3646e14d1a80053ca7d501b953c000148cf,
  0x1e64e0298544849b1170cf45a4f8069295289886082d43e99c3a08653233c001672d2a0d4280076ef5a372807ab138f39e0812a08003b081a7d54080086cea1400003c07da06a6b000a0140a822ce9a80023584f1d11726c,
  0x106e1a23646b09e3a41d83d07e1042184508e1242550a8c0679381e62c51925103a1540ca6e45b0994582d1ea9a51582a014a446780084f1d13622e1ea1551693800106d1b4278350d23a22050a8c20ec1e83ea0d17863,
  0x847092128cf462a1541a2f0c63cc29a424d88b91600f2524a931a4505e99d3408619e0011b47484e8c5428f34d88b82aa2c4603d14280084f1d11b2354628c82aa2c4603d13622b1629440c81f20d09945a6f2720ad30a85,
  0x622484fbdd2301044daab1360011b23523a1184faac13e0020e42b30452cceb4f4fe0020d2594fe3392c80084f1d08401f45aa640026f4a03454580084f1d11aa2e4c8025428008370d11b4278e88820ec1e83f08210c22,
  0x84f1d08301d458ff4002358e909d1b3b755a0f402acc5e23b4550b725aaf9d400076e8d91a8920624289084a142ab55000076e8d91a8920624289204e146ab85180013ee810320c758a7c001f33f6eb04f80076e8d91a90a,
  0xaa1510fa2283222d50c0a0008d613c744400a5351691ee9ed4222c05e22c3116844c8893c8d10a88913a0008388d51043483509e3a26a856a240ca994e8a754d8747fa9ccb39694e49649ba9348633882a1f45607139000,
  0x1628f93e00086888213c7426e18921a4b1f08b00682d4c50300023546c88014a6d2069a93a25116302c3140a8140020e41a4d50ad3e25619d02c0041c46b0d213c7483494414a6a8564dcb428f4869e53aa531f04151622b,
  0x4f40b4dda2c44aa853d92b168218671ba4c69451f2790d04e9222612544e80023546d0d1100294da40d3527c4e90292880916302c9b8622d090d4a2904f23e0bd1ba4c49d00041c46a8820d2360529aa15c0c4f902c430ce,
  0x4f20020d4278e88e1170ce43e97c2a02c0388b14312b45a98c05a740010711b41a84f1d11c22e4d50ad36a7a2066ed508ce37487c2a22c44a4ac5a22d4c697c0581c50c9b40041c46a8da13c744410693542b0529b481a74,
  0x49822d3a0b14a88ec748e84aa94d1c8651d00020e43484f1d1260a64709aa15a270d0a11379370ee90d3a28a5249e5162400a6028bd22d51a4103aa3f4e800213c748348e11712b20e4a916a4f4dc06c058b54ba9851dc17,
  0x1071104278e88d91c22e4723cd3542b0c4219422712d23e43a22d0a68b112a534500714e29a2068a00041a8683045aa654a60023a4278388811b23845c8ca1586210c9c51a074038a714d1034720023a42746c8b936887,
  0x38981430d401698c3200046d1d213a2e470151162391622d08322844a3dd192534389c40e2752ce3d03227e47e6ec06139486a1c838640008d8819064b64180043426e3e121a530011d213a364508b913a1e1e63dc74239,
  0x1828b8dda324a30ac5b0ce44ca489e1bb0005a49ea6f51a4103aa3f37600213c744508850fa3845c4ac5aa2d0a68947b8f846859c0047446d09e0e41a4508e1170544584ad16a391622d1128f746494c830648569dc6702c,
  0x44659d1605345a888458870ee40d378f944e2c45b25c0c80021a47484f0711b41a470190b3a2c45088c29a2214c9000508b43e305171bb1d03cd192518562c4672a152421cbd23a51a34c0d26e10e0021a47484f0720d22d,
  0x51a34c588b64c0874608ce4caa3d509054c28fc448e80008d63a2200c80a54f26c48434c432a11a822d0e8d300106a1a21f44230482a8f1a60023a12b2529b04380046a190168290320754b01d00109e3a23645c8e114064,
  0x2f29b93328f1ec0791981e0011d21386445a21d1602d4c40340e8d301c999479051a60023a42746d0d20d25145a2c45b26044c304670f54caa3d3a9052520011ac7484e8da1a41a45a21c3202953c0b42a01d4a29880680a,
  0x4b006c612240cc0011a86405e0a40c81f52e4a40047484e8b0592511d234c05a8d0360712f0e80011d213c344588910d8f40ca8c12c1371a60011ac278e819014a9e45a21d1602d03a3a131251456034948d34eaa349c139,
  0x2743cc3300046a8820d4278e819014a9e03c15417a2c54221c430ce4c687c3322b0160b13081e001069102358e909c0f1290c80bc2aa2c10e98c0782953ca84430ce43e4a921a441d08950e0f414c19852a7550703137a49,
  0x864a78430ce49887d1d86801c8c52442c8630b617c2e05e0011ac278e88820d0664d80783202953c8b04392a45a0bc94aa14c62186700f4869112286814c9bd0e0b203686c698751d29740d80001606d4681b0008d80f064,
  0x4489b80d01d0008d63a427440199360640361551681d05a21d3100d4840a417aa1116874598d44ba4100f0634988c4312334ec1503b21b0ea0023a22084f0721a41a46c8d40f0660c806c1685545a21d3100d48418c14c33,
  0x1900d81b0008823a42746a0a40f0664d806c2a82d45a21d3100d4840753527a2d28993da8416622c311684448902a01b0008d63a4270cc1900d82d0aa8b443a6201a9080ea6c03c0a417aa11168746a0b34ba1d49c169,
  0x5240a46880a03a0280047484e8b0bd0c24c40741502a00006d4529310e0794917a186900530a5478078004278e821d1602901a0791722716c07800262480228148000144f40e82a1129b91f81a1ec9380f00050c9848281d,
  0x4360793228501a9a53124005c22138a9820a9a00500046c06c798b64b20780043444109e3a2264628b49b862486029158b31ec890050008e90721a22084f0680da310c44dd21c2b44c8b443a2c0a887d110ce526a280f02a,
  0x8e909c0d80a45a21d1600d1f22d938227034034002354d20240d00084f1d00d80a45a21d1626c45ca149c0b301a9a5272244c49c00d10427c5a527a881a40340041c8e909c0da2d10e8b118a2685602919a840a88ad1c0b3,
  0x1820340522d10e8b07ca7003c40c840ce4b8a4c5881a44e0a40047484e8d91043483406c0522d10e8b006a645123e48190853aa6c3a01e0521510f8c119ca4c0680084f1d00522d4562cc7aa240520020e01b8569e00f000,
  0x4521511c2600148ac7aa2f8570b216c2e85f0c004a851f22c52c937526a24841035364089440f820598dbb4d0d2ec61bc380540020d43484f1d00d80a45a21d160c10528b932285034a513813e0520023a4278690680da36,
  0x3a97d4707703a0000da3620e07139a982060740047484f0d13522d26e0314225203a4f815a630180021a26a4869109b868508188002355e8ac00102f0010de1c02d00106a1a41c46d1d213a35036881d622d10e8b006829,
  0x2ce14c7b86244a2d40e937018949449072069cc060008e909d1b08745089d0f0622548b51c05345c3dd1296703a02d3082c51441d39a6e2063412e81c03a0023a42710e8b51c05345c89c7ba25450878310b52ce98d2082b,
  0x4604dd2192a16a8ad0f81c0c40011b01b46a93481a7051202415a9401e4f80506200106a1a26a1824dd2b02b00106a1a41c46c06d1aa6a8570b216c2e85e2c6182720120740047484f0d00da3610e8b53522e4708a113a1e,
  0x5a0cdc038760008d559af700e1d4003b746c3a85390a1e62c4920ae1e2c78340007f6e90f98660008d9db8a716e315978640011d213c340368811b0621e69c00f103532ff54da9d4b896c3a00d1ce3a42aa574b496516168,
  0x5e3cc0f0b14b29c081a27532ff4048772141e8c88215a21da1b02d2d50e4340755a0214270077021d40022003706a13c7453aa6c3a01e52ea58dca914faa549da435263d86722b43e0703b8008e909d1aad186c0b61c868,
  0x7f6198f9c6e7fd1c1f71e11145718d8bc192d90ca36e70e4c04580074af9ce208a00106a1a4278e83049ba1f19ea0d2616814c8c02a80e45a9004380e00106a1a23e4963044400086c0b43b00046d1d213bb74408d40d909,
  0x26acd8cb94473c8508f404558be42384700006e1a0bc192db9c393014a0020d22046a8da3a42776e06e1a04a2420747981e162964b4289206a654ea9b0e82200729319c87dfea6e05c8c03b90a14e3a884ad189d16a2dc5c,
  0x6dc2a46e99934ccc4b50b925ecbd619350ca0023a4274408d5dba368690691585445821d208654c63cc0f0b18dcf5a3844e7dd1c9fe1f3740ee4f09213281e062020322ab44e8a214ac6c9694227ec8c548ba1bacc45cac3,
  0x46a8d9dba2003d1b9eb47089cfba393fc152194d107d18e089919412a23b18daaf1ac1902b8bf5861940041a8682e8983231520011b01b76f1b9eb0652825447631b6c82dc6b19934ccbd988bf25eb0c328000368d9dbb23,
  0x84e3800f42c85b0ba17c301782a99680116e4b5603640cb1b9402ce5987c8fd1d0792194003b77ad1c06c9bd7dcf08a894b63e19400236036edc798b18dcf5a3844e7dd1c9fe1f33c248423865178325b237d25a11c0041a,
  0x1e69c081a27532a754d87403d0b216c2e85f0c00488806a438238470010711ac34834edd1b01b26e2c479a2703d0b216c2e85f0c004a934e040d4cbfd0ef138648a534831c3290a1d4d903280083906a1a23646a06ddbc74,
  0x74880cd5c6e1aaa453ebd68e05a07b3ee49e9b9158222a23b0172a96ce8b03f92110e93197a2d17e5d005a638302012804778452d3f9d35861c9e00022a8ce48603055abcc460220010720d43444006ddba3546d1b9eb0b1,
  0x65e8b45f80b4c706128047784e08a58025860880041c86806e13c748348d91abb74403cd3810316289d4cbfd03d0b216c2e85f0c0048776c808cd331b16e29e270a953aa6c3a1375263390f8884866903e8c7656c8cd53fe,
  0x8e90680da351e6d913810316289d4ca9d5361d00f1378590b61742f860025498ce43eff43ba4389cf9cd53fb7fce90d30c94066ae370a963608948a7d7ad1c0538b71ae354b40f6332fb991a4f4dc8aca882e6ce8b090887,
  0x7ba4850302411419a218c8888c6d91c461b1121ed0240010711ac344408d80dc1a89c088a98f36c89c0818b144ea654ea9b0e80789bc2c85b0ba17c30012a4c6721f354091fdba40cac6d918d70480020e434440edd1b427,
  0x46b0d00d9371623cd1381e8590b61742f86002549c4e6c80881202d114710d53b37fc9ac1100083406ddba367583cdb201e162a01d8ba405a694d40c8872d9d8d9241de29d9f02d00006d1b41a76f138111531e6d900f0b1,
  0x456150328008390d20d23646a06e161372cc52e16c2e85f0c004a9336e675a80650010e61d43c08e001e49e7416f0a021dc414f40168007ba81a2745a8b6f9c452800cc79e21c5c888782233c989075dfc0240010720d236,
  0x76e0040080001e4f80507f0008da13c7445c8e07980c45814c2a0294540300023684f1d0588651e60751c00c45814c2a0294541940001b46d09e3a0b14e007913903532a754d990304195419684601551680a01a0a47aa29,
  0x46a0d01a00046aedc18831000edd1a8300600011a82704e0011a82504a0011a8230460011a8210420011abb704008000235032064002350120240023500e01c0023500a014002350080100023500600c0023500400800235,
  0x4401a434800440184308004401782f0004401742e80044016c2d8004401682d00044015c2b8004401582b00046a1382700046a1282500046a1182300046a1042080046a0fc1f80046a0f41e80046a0ec1d80046a0d41a800,
  0x44023045000440218430004402144280044020841000440204408004401f83f0004401f43e8004401e83d0004401e03c0004401d03a0004401cc398004401c4388004401c0380004401b8370004401b4368004401ac35800,
  0x1660020d4341702c8003b716e2c4002361622b80023615c2b0002361582ac002361562a8002361542a00023615029c0023676e29c4f0004402784c8004402644b80044025c4900076e248480004402404680076e23446000,
  0x83435c6280076e35862000834338618008343346100083432c60800834328600008343205f00083431c5e80076e3145d800869068608ba00106a1a0c01700020d43417c2dc0041a8682f45b0008350d05d8b500106a1a0ba,
  0x206368002361e6364002361e2360002361de35c002361dc358002361da354002361d63500023676e3a86980083439868000834390670008343846680083437c6580083437865000834370648008343686400076e36063800,
  0x10d0988f10010d0980ef0010d0970ee000edc968ed0010d0960ec0008d8920eb0008d8908ea0008d88e8e80008d88c0e70008d88b0e60008d8898e40008d8870e10008d8860df0008d9db90a1bc0011b3b721237000236,
  0xedcc891e0010d0bc11d0010d0bb9180010d0ba9160010d0b99130010d0b910e0010d0b790c000edcb610a0010d0b5909000edcb5108000edca1107000edca01040010d09b9030010d09b0f90010d09a0f40010d0998f3,
  0x369c09c8008e89b09c0000369a09b8008e806d3393600006d3213400109d1c13300109d1813100109d179300011d213a2e25c0023a42745a4b40047484e8b0960008e909d1592b000edce2929000edcde924000edcca121,
  0x6d85d00001b6d65cc0001b6d25c80001b6d05bc0001b6ce5b00001b6ca5ac0001b6c85a8004278e8b48b480084f1d16896700109e3a2cf2a800213c7459c508004278e8b30a0000036a4c9f000036a449d8000369f49d000,
  0x85a8880041c8588840041a8308800001b7128780001b71086c0001b70e7140001b70a6f40001b7086ec0001b7046e40001b7026500001b7006440001b6fc5e80001b6fa5e40001b6e05e00001b6de5dc0001b6dc5d40001b,
  0x26e918430a648a33c0005525a028068f54524c02a13000088617222442000310d903a3640012e2668a07b92c0a615014a1f1ee000570d91ee2d12a0f700006d2c81b00006d42a26000ede372240008d51b42f4460020d434,
  0x19e4e09a22626c1fd4a0ba056980068552584a89b88647c8ec3180c0003dc6c9382688989b07f5282e867a6001a3a42aa254384b03392a48a4dc43067000365131340fea505d1362710c111a214d433d239302584c49513d,
  0x75ef28df07f000f2dd81bf0ce0021b3c30c60001581901e0300f06215c06d4ca9b53a62cad9aa69407c0000f0563680c8000564b89a2260320689608725a03c0fa8c01e0000601e03c000061390560003380c018000060d9,
  0x3099a2844e2d0960530a80a50f8530000ac078ae1684185a0000560640780c03c1885701b532a6d4e98e30c40d109532c088e1800927c690d83521b2001f6bbe3c233c003c27827985d0007a6f510d086000ee833a17,
  0x14c4b443bcb42e289e51de7a8219e9928148c048300015c0300f01b0360007b8e90e81d00006201e2b8570001680654d8f70002d00ca9d1d20002980f0c40740e8000a603c3106200014c1580f7fa3680005301e0ad4c8b4,
  0x43a2992026e278a207b13a33c43de53c93cad088a2167a8f542516706085c981534344a0522fe68a164dc172752784339bf388e99d0a113b27e1d3be87b63781a16159ab841d1140000ac3a0ae0a603dec05501a8740d088,
  0x20c43cb38303baf290b81a1100389f02e4dc90c7b3c97a8858b2914820eac7584e37eb356b0d32280006d0b403c0ac5701b03a1883a00c01e14c0d08801c90c2a82901a8a42a12b7b018cf38ea20c7749f02e34802896887,
  0x4800a51482e4dc4f144294486150958f6274418ee90f33cf28b3a170600088a0116e6e40b890e3cae319bbad24a4a0e21c07685086f1140002b83a00c0c40ac6d01b01e14c0ebd50943a82a82901a8a42a12b7b04b4319e7,
  0x25a21c06a1d034220532400528a40713e05c9b89e288486150958f62746e092a1868a4cc0043e7524b8000b41ee078570740360300e86205614c748da01e1287501a1100389f1a40c679cc33d87aa1540512d10e0350e8a6,
  0x342200713e31c6c0b034b2720007b81e0d21e02b34b270000078537ae128330de0625089b8001ee0789a0610e62142b86b0f4d409b00089d1762fc6a8d70da3646282d18c9a0000360300e8621b40ac3a0ae0a62d02a80a,
  0x21e679d59151347b9a12fd7a868c2c9662e818c00206415010b88000562b80e8530c41d00d80c034220072430aa0a406a290a84ac7b13a27c468d5b2d27a000570740180743102b0a63dc7481e0361541480d45215095930,
  0x3a1886d02b0e82b85a05301e0780d80c1d41540512d10e0350e81a110299200294520389f02e4dc4f1442430a84ac7b13a260f75fd3a03c207c6f3ee7da4ddff224406468d5bd68e0cf0920637b0451e59cf39474df89dd,
  0x2480c4250ea034220072430aa0a406a290a84ac7b13a27c0b93713025a21c3bbde78480c8d1ab296194ce9d3378e79edb4775af00e79ae3ec719d5bc55ac4950c1652a2d24b91a224a001ec0cf228f79f51d33c2f08dc000,
  0x3c074063fe7f6891eb01a11003921855052035148542563d89d13027c0b8968872486e2274707dc78492953348711d0a032346ada397533451cb91250002d00c8da0562b83a0530c403c0f01b03a031123d68e0fb8f0934,
  0x260414e33c2296608329d3378eb5db3c03ec845e2bc7757040f49c11d6139ca3c60e659559b5c0e4718000ae0e8188158530360780601d0aa0a406a290a84ac9801a1100389f1533485d4b914738c000158ae0a61883a01b,
  0x5c9b82a12b26090c828f6320194b31fe05af05a83b43ec7ac35bc55606f8393c66c2594ec80015c1d00601d1d2188078531b43dc0d82b42880dedb9e0342200713e4861541480d452150958f62746ac9a44e448f581726e,
  0x3c03c0d86203a891eb4707dc7841213489c818250550520351481a1100389f02e4dc150959304863d8a3195066738de02205a55cfb2d606600057074018074298da1d2188078f705606c9a44e0aa0a406a290342200713e,
  0x6a771e3a11066ed8aa9e70480005a0191b42b83a02b01e1880d85303a0309a055052035148542564c0b30650342200713e4863d89d1ab448f5a383ee05c9b83b80a3b2f049f9472aa5bcba9212aa000570740180ac6d053,
  0x5ca31062b1f01c001034042e2f2cdc1dc066000158ae03a1883a01b01807807853448f5903214802154969200943a80d08801c90c1480d452150958f62744f81708789c4d2383ee3c20910191a356e79edb473346b8e30e1,
  0x7ad1c00d0001b40ac2980f03a06c3a0620182b9034044290042a80d43a068440a025a480b88ea01c028438a64800a51493e05c9b89e2940a84ac983fb26eff9123d606713a380247dc378921253c23b4838562864fd780b6,
  0x6142d5760ca18eb049f8001b42d00c81b0a6078060ae0c41d00493e1861de219772422f57632416a2a85b30a65c428550001ee0782d06d0fad48980007aaee1061d8872f303b12500113a2d45b8b84d0f91d03f4f2419800,
  0x3640c81800052079108f50000300d8535065a09885525a028068291ea8a495854052000748f70362b80785303c0743a062062378fdbff09d10cc72212065806ca237c90c0f40091104f8518c33609304e1301543bc83952
]
private def chunks0L_1 : List Nat := [
  0x38c000748f70360a49f01e31656cd53533700006187443e5540013e03c30c6180001240c9f13e0000243a0ae110220000091b42d00c81b0181dc3b8001ea14c048090003d4314301ea000818744864c4000f54463d400029,
  0x39c7a40000f500f5cec9e73d316a2dc5c73882def1eb26e3a8ec8000c403c0ebfb7628ddff20374473d40ba33d6001401d93cf04e0a1fa416f78f480089d048ec8000360a48187486c3e4308f40bc589869d00004a4f33f1,
  0x6ac574378000ee0787b8290a61880781d1d24c49f00c036369fd995500080c81663d287c7384146e501dd0d31f4658e713a7445a1003593d2001d23fe3fc80dd11cf39ce8dd49f53ed0390f8007f611cf9bfe3fc80c973a2,
  0xa6655ce3fb5000807384146e501dd0d31f442ccb1ce2564ec9d3a20a85a1021f725893dd1baa10e4b405a4a4c61e4379d05aed600b06f0001dc3108805614c7b80c15c0a4ff8bb040c78680e3544b1c37b2531a054c631c,
  0x30a634ae95062e1bc0000f052074158888203783095f0f2360352ae0f2000fb1f581c38c0000c2aa4f87493103a3dce813a0584ac82c10756568fab556ae6303c8000ee0783100f03a3a49893e012030aa81b2061d06d02b,
  0x27c06c748f7052655ce3fb5002ec103d70dee91ff0de406e88e79ce330e8d371684a65189d2572580b02a92b25a4148c94002838dd49fd820eac1f9230f2b04610d015eb340b03e792648e9bcd248f622714b304329a835c,
  0x1760803784a3e6198752a07fc3789ba4c4061d9d104787273ce719825ce8d371fd2d094ca33ab27495c960a23ea0b145855750b589592d0d4560e81192800501fb0f5823881f8000ee1886d0740182b89880f03c0ac29955,
  0x400ea8fc1f781ceb10a9fb788745e8bcf3801980006201e075fd847872199ff23713e198001fe4064b9d11ce0cc0000f13e32a0fcec9e90ec0fc0007703c03c6d0290e806c060ae27c2d02981d0c43d4158881d2555fd995,
  0x1b406c0613e2aa4c474b5d2d04e9ae02c20a4ac7100003c0a4748f70364f8b11b231e9fc578003806fdea3d93a227c004108768621ec3e80a1e4003fb3f07de049eb3f61da1cc070de0003100f03afec3321f46eee8e73a2,
  0xc23e58a2ef164309ba8b20000a40f0f50c40305734e2a43bcba3731842e5911760000a40d93e03c3dc74953348619a7158000744ea3ce2160001480c03c1dc818741ea3d02f1d02e8214d19ae352c348711d2ece1871800,
  0x7f68dddd39c500eb1db1f339cf5dd10764087dc3cba313e42dea3d889c75ca598233a2bc719587bc755e70b22ec684d1a7f2e8630c415f2b4549af89f0003a47b81b27c0a46187403c2bcce982297138c19854fed6c410c1,
  0x13e1bdd63b639ce89d51f70de0000e80f0c427dfda3777442dce1fb820805d19cd744ea8fb86f7621da1cc0740a781ef06f000ed9ea1c02b400227411216001fd89f3f686a0809f00003c3101e1d206c9f00c1ee0ac0e829,
  0x1bdd210b42e4dcc418800003deb9371d44dc0000f0a61d04401e0523a47b81b27c720188de3c0f260740840c700250ea540f152620e126fa1569e11041c42f3c04fe491ea988000f99f39cc13e0003100f03afed1bbba,
  0x7fce91ce1cf39ce8dd6bb53fa648cb2057bc7d9e29d23a6f65ea124324001d1937502658000290a642dce0d93c0e84c91920007ac9b9920000a42986f7fce9085b9c40480dd19cf7547d04f8d97f2fe9d098877103541188,
  0xee030570622e4084632c363e374c90003101bdff3a426e659d740939e859d79370000a42986f7fce9085b9c324e8901203310e8cfe09f1b2e85fcbfa352ebc9b9f481a620000763c0f26049c0414f160743e08e6a40006f,
  0x1bcff885b9c39ee890120313e364a99a43c0fe5fd3c98128510540e810128752a040c11d2612e126861072ad7542083885e3e89fdea9247b06a4ea1e13246a4003e97d07c0ea0000360740613e2aa5348213a5ac0b0d4800,
  0x40c814eb82d05a0003a08849829894891394c38f48000a60a40d8e91ee4f80f3d43a87186c9717f474dec14b304674ac1d40000a429bdd2e2364ebbe77b074cea00001e14c3a08803c0a4748f70364f89b8763101bdd2031,
  0x386779d6bd815e7a4003d579c709ea1c315eeb4ea00042eeae071fd42cea44780001e14c3a01d0c43d4441a9746809d11370ec62037ba4062379ff10b738fed400ea54011d2612e3faeac513a83a8490e108f7aa7a5ee971,
  0x586e8cf92b4dce407190528c5f5abad602c7f80001b03a0309f15529a410a513a5a80b0fe00003a024310771ea2b8060293e85c897947372294549f40001dc0601d332478cd975674354fa0003c02bd02bd87bc74cf5800,
  0x7ce0e00002903c3dc0781b2623689f0e92aa1dc29ba975af50f4bc67bcfe8a99a430c72d053db808834230e83e87f0ff1681ec9b9ad02e37466008b3d5b466c1c0e35ba0e00000c2aa4f86d1310363a41585375af50f493a,
  0x1e0780601d352e8d013a226e1d8c406f748379ff10b738fed4002d11e750923d43d2f183c9eb75b038fa8387b052cc119d3ae56071bde1643881f976200684d197467c3601680001e0a4299247a87ac188de3a60e06c9c6,
  0x124040000620ee4f86d01b17666137146622c40670b200014c158da0360309f1552623a4e10e20205f01f9984dc5a0a313a6ae0b08292b07e0000e81b1b43d49f1556983b4a33714dc014172dd07e0001481b1d23dc9f02b,
  0x744ff84926e7265a0a319a27495cd5a8b6c65205900001e14caa93e262e90188de7fcfec171ba25821c9512d256cfc210e6280248000530560740d8da1ea4f8aa9030e8708081812f82c9a60ed28cdc5370052180b9832b8,
  0xe806c0613e2aa5a1299462744b01604c5ac0fc000530523680d80c15c4f8aa8b47fc749d22027447081890b738fec1f8ee292040591984dc5a0a313a4ae0b145ad62900f5698100000a46d01b03c0305713e168e70a4a02,
  0x3a474cf73c105a0000d82903c3a47b80f0a61d0440da27c1bdd20317fce71fd98826e6a5d1a027440b5dc3c8812f554116236463d028af77ef79ec9293ec749eebcd3b9011d3046136930530960200fd3719812404000029,
  0x7fc42dce1e02c46c902bde4067d9d11cf7460b4e703f4dc5a0a313a0584ad6b11a07c5001680001e14caa93127cff901ba239ce90e7ba33ec0c46f02e3744b04392a25a4ac2114022e6619f83f000f79daba63fa845e2bdd,
  0x342491e7bd838c52cce9c52e43bc1e80001e14caa93e15c0305a13a4aea2c160311bcb59668f0098000158531d23dc9f01e1b40f5e692479ef6047816304675c983f00003c2982903c3680d80c27c4c4aa8100dee90188de,
  0x36a684131a759a399e692479ef60e3100296608ba8e22a00fc0000f0e8554299311ea06c9f01e01203014bfe3a6e8d013a239cea4febab386e90188de216fecb425328c4e89602c3746ac2a92b25a468a00030980f41fbcd,
  0x39cea4febab386e90188de216fec1ea6e05c6e8cc12c27421c9515c25a4ac2101c2800fc4933f79a491e7bd8200608ceb9207a000298092aa4f8988b403c0ac0781b1d23dc0602905c4b09512b3744ec4392d016a20188de,
  0x2a6690c31cb07e9b8b413a0586ac95b96234050a003d00003c2995527c0300d8da1d24c5013a4062379ff02e3744b09d0872543e0ae12d256d80210fd2800fc000531b40309881b2aa0ac078e91ee4f80f3fe3a6e8d013a2,
  0x394f6d0984c4dc0b8dd1982584a88fb3d07a000148740360309f155426738b425328c4e89602c090b502600005214c6c9cb7f4f6d062148080fc0000f0a60a40f0f70360309f0da2623a4aaba3404e89d20311bcff88583d,
  0x2000029a14258ad44384925a0f40002d75a1d837bfe746809d11ce07a7d5d5c0e3fa11c9702d00014c078290360786d15527c4c416bad746809d11ce79204037ba4062379ff10b738ea4fec1009c3ac1e83f7bcf9cb01b0,
  0x3a0240f0c30e83b4b6ac138a3283eaed07a0007a8620ee2c45d93d05a00037bfe020658168100000a43a0880a603c0806f7480c46f3fe216e70e7ba240480c4f8d97f4fe508a1482028d260a61262801e85525a21c902fa,
  0x746809d13a47b6729ee8311bcff94039c02082c859e77bc7643b06674c598c81b77f61542a02e25a0280692b4dca1c439192404f10e9401401001180368e6b06002d5ca1a81eb3523a461bd37842263d0f3b241400c000f5,
  0x7380410590b3cef78ec8760cce99fdbdb394f740192c10e4a87c12d2561082482c2804ec540fd1aa02c54ae2494a207985d14cc2d5e05a0da1f4403510060000d8290a64f86d00f2aa1dc7a81e1861d0158881683a47b809,
  0x746809d11ca062379ff3fb2803548d12b0a80b09613b10e3e096a6e07802d7024a5103bc2d0a6362aec401781e61758582d00003c0d85327c554048621d24c40e8ae0182d0441030e80a47b81e7480c46f3fe746809d1280,
  0x7e20b4218232564a87b11a2584e92b85505ca2c9680d4dc4550e96168c2984d0bd5fe170bc081180bb40180001e0749f15501206c988da0a62d04400c05240c3a01050042cf3ba473882def1d90ec199d3003428f7494bf1,
  0x2584a89582c27602d250a61382815e00300003c4421425a0344392043a2984e0a06000b4000770364c45705327c5545a0da01e2200601e1861d1d1a02744a01ce01041642cf3bde3b21d8333a67f6e91ff003428f74949ca,
  0x406e88018000c403c0e803020a00859e773882def1d90ec199fda37774735d12007547e0fbbb305a0003100f03a14c9893e2aa024818741100414010b3cee7105bde3b21d8333fb746e99010031ce1051bba74280b42a849,
  0x6a20fc000290364f80f0f71d2f54920cf40cf74949cc7e254cd21866a20f40005301ef54920311bcf5de604a1d4508168000060cdec2803f474de49f23ecebde63ae42e19c08000500e70858103ce82def00305ae91ff1cf,
  0x3e4eb5e49c073a0f50983d0001001fbad7aa491ec3c9380e75094047d60f4e63b87ba83092c0707a001cea120800fdf5c0439e0f607217754835d49c63c4f941e8007aa491f6bbe252100000290364f80f0f71d254cd2186,
  0x8081187404c558174380816a40f40007411024c4824c098001f3929398fc4248000840fdef043001138200400003dc748290364f80f18e2c06c1a98420004f80f0e91ee06c149cf006a00fd03335462cadbd5248f600802d,
  0x3dc5683300027c078748f70360a5dd1cd74000e21a803f40ccd518b2b6f54214047d6760e38107b0569f29ee419040080008af1a54f85c00006c9f0e90a603c148f703c00e218de06273dcf03d0801246c953348619fd214,
  0x3dc1bc000290a672001c4350082c6c867824eed029c0792198003a0428ee801c438891194001074af79f3a0b42619c334487ed12a26c4c020001ea8667b07603300088713a2d1d78b6f262e2050ce000df9c0782f65e99d8,
  0x320598f3c4e7e0eedea9bf380761de8802c46c8c7b540de001e8bd03cc200000290363a47b93e03c00c37c4e8b516e2e1e079252cc119d2b01bc0021477419a021c839af54ec3d82b46fce020f7a6f25d5208762781f83bd,
  0x40a23c00003886a00fd20b3cef7837800006a020904074a7e8f93ad07a0009f01e1d23dc0d829006a001ebba740735cf0100dee94fd03335462cadbad07e7ca0901000006c1493e03c3a47ba14774a00e40668081bcec9b7,
  0x36e640b3354136001d887f0fe0009f01e1d23dc0d82900710cd518b2b67c8213d705aec1d03b12e224c0013e03c3a47b81b05200e2183d0deeb5da88f35462cad9f20840b5d33a076c8444900007a1bdd6803886e95d082d,
  0x13e24c0009f0800b4f009f00006c1493e03c3a47bbd500710d403ba39ce790a4043b0f603f8763c0588d918f7db13e2845e8c114630c528c914e32c548cd15633c568d01704d95a4191661cc5813e0009f01e1d23dc1481b,
  0x248365ec3e738076894b9d7c9136244498962800009350000e21a0b792040493d5889119dd3a039c701cf3d84267622444a7ed132268a00000404909f00710c49a0512600016bb0762ee90b9ce75e27c00010126249ef3fa,
  0x3bc040491c01bc2804fa803a7135ef3fa2a6690741f415081a074073cc85d0520c7b8f18faba9070835cf038000f55dc12541901c540001ee3a40d93e03c0a429893020249ea8038871122328031c580d820b370f2450040,
  0x3c1dc0601d2480c401a806da664d40232e8b4c820b200006c7493e1ee0a48187403c00e219a430c54da90700dea00308f92b2c35b690c2264603f3091520001481b27c078078038871122344989624c2006f792f54923d8,
  0x1a036d910a90000a481874886174798f10b6c304880001e14c0d81e27c3a47b82b1100a4818741ea074203de30c690a98311bc00e21a806a41c0c698c5581a848091498288548b21e25582db0c6ac4748c0ed6f224000053,
  0x40d03a03a0c122240d70811806b0cd8431644748c16e70616c000291ee07a2185b0dc1f8218430000a47b81e24810001c431e6174488a91641b83f043122000818c30e8c31770b51640001481d0c40305714a50000e2195f,
  0x3a00cad9aa2480c46f443500474021180dc6e0bc18d1fc6315606a6f22c476abf0080007a81e0ee024b728000710c8e9ae3366f43700005206c9f05301e0783b8f50801bdea9241bc00e21a807bcfe8a99a408c3a0541f4,
  0x35462cad86d07f10d401ae102300d619b1204748c16e706354000291ee0782d06d0fad443680018640c3a2ed6162cc4800073a81a071c642e829f2bc67d67bcf13db7528343f0000a60789f029036030078f7056220310f5,
  0x27c078748f70360301481d0c4040490930801bde4bd5248f60e00a013e00e21a8007016cd518b2b60fc368d50fc5e07985d2be574a50901a03386db20070001e4bd5248f60ef0a80fc1f8000290363dc7493e03c1dc7a803,
  0x2ac5658635623a46076b790700000f0c30e81883b803886a00d40be34abb8680ce64ee345d8e200007801c43102300370b20dc0009f01e1d23dc0d82935462cadb510fc001e4bd5248f61ef1d30fcf7494bf17c47c42d800,
  0x890fdded214252f741c0000364f80f0e90a603c7b82b1100a4818741ea0740809212610037bc97aa491ec1c00623785009f00710d400380b654cd21860fcfe8218461d02a103407418244373520e0634c62ac0d4389b68f1,
  0x5206c748f727c07801c4e8b40cc37c5b0cf171ef1e079252cc119d2b00cc00010006a01ea8921262801c3ba740739cf214808761ec1c0792f44fd06f19e821ef3be81cea8f31ed77aef1f781000028001c438891181c404,
  0x1e14c7b82b1100cdea803887112230383b0f60740467922a0e03ba40c37818c07418244373520e0ab03505b05a19c000f705240c3a0f503aa0001c4331a1c0c60e26da3c4ab159618d588e9181dade42d800890fe01c000,
  0x3a1880189235456cc586d07e0cdeac436a25d5b68121f83cc2e8d6294ac97b0900682cc6dac20240001982d0fe1fc000290364f80f0f71d21bc19bd500710e2244611e10def3fa2a6690c30383b0f60339e005a1fc49000,
  0x500634c6378126000748290360789f00c1ee40c3a06f12400c3f9f275af24e03ba066f546a9aa2b662c3683f8860d0bc1b81501c10330b80e2d906004008000149030e83cc2eb0b0680007b8e90360789f00c0a60ac07829,
  0x242dfc090001ee60cc2b1902400019bd5008f60921d8740010000f71d206c9f01e052074310031246a8ad98b0da0fc19bd5886a003f8d50083bc8710c024684d18933703cc2e95f2ba528480d019c36d900040003dc01c43,
  0x5003005b0d019c6e03818d31860585b2921c4305cb7b0680007b8e90360789f0290066a8ad98b0da0fe218f30ba0d04801202400019bd7762f2cb889f0003d41481e0eea0001c431a0428870ef2be574860ce0241f8d09a3,
  0x17a3286491d230358d71ac126c605ab76306615bc0340000789f01b1ee0a40195b35510d401b86da634c61502a4c646b0001ee07a218701026e0500001d20a40d93e03c3dc159030e83d43100335456cc586d07e0cdeac43,
  0x7d41bc198347b01fcf93ad792701dd12902428036c435006b8601ac5da240598bd23a460e289316ac604f8001d20a40d93e1861d00f0f7006248d515b3160fc023ea8081b419bd5886a00923a03b827c09034140bb4480b3,
  0x1246a8c595b07e1b4023ea068f603f9f2024eb5e48a0380ee86f031252f744f9b831a0547f18c5581a871aed16cc2c8710a218de40200003ca005e8ca192358718001ee3a41481b27c30c3a01e01200c491aa2b662c1f804,
  0x2c46c8c789b2b47a22cc398b0010003c97a233e072173ccea9de9ed7deef01a000080ee819c12006a00fd1f2792754e03bc7b0eecf79c877afacee0150004f80f0e90360a42980f1ee0ac440c32061d07a83300710d4006f,
  0x80815dd3c90cc701f3bd81c80ec708352a80400001b0524f80f0e91ee0cc083d500710e22446500011f6c1289f1422f4600800f43b4518c2ee9d04528c873a29c658a919a2ac678ad1a00abde070720ec05c776fc0e0034,
  0x22c44c428736f00f4000531d24f80d82920630c3a01e1ee00e218042c06c0c71b802010c980d950082c668b5196c297790e21821439b7807a000748f703c4f80d82901e14c19803886010b01b031c6e047a80416f55f6c12,
  0x1861d07b8f50c40f460803886010b01b031c6e0080432603654020b066f54598ca614bbc8b1130e6ded948b90cc000298e927c06c149031861d00f0f700710c02160360638dc0100864c06ca804160f5760b3194325852ef,
  0x19a2f85a8cb5dee5585085242438851940cc000298e927c06c1481e18640c3a0f71ea18801c43008580d818e370040219301b2a01058337aa0f4608665d83345aaef6141cc8710c652dec5c83d00014c7493e0360a40f103,
  0x1662f5853771e22d98c03d00003c0d82927c3a4298880563dc619030e80783b8f501204019bd506a00e2180431c6c0b0130370365f392474076222446890f681d8e11c8abc3640e12a9314020b80e7a1d60a207a60cc3843,
  0x1b2f9c3b03d872784f43ac07a0001580f0364f8748531103dc6181e2061d0148337aa0d401c43008638d81600204c0dc0d97ce491d01d888911a243da076384722af12a9303604350082e074073d0eb05103d30e60c332ec,
  0x89312c020000a63a47b81e27c06c14803886010b01b031c6e0080d97ce0cdeac4488c491d01d8890f683320507a0f4003d7762784330000a63a47b81e27c06c148337aa491d01d800710e22446890f6802160360638dc010,
  0x20768fdc093e7038e31533486183f043122aac373520d416c3300080f0e41e80073b134080001ee3a40d93e03c0a42983300710e22446500010c716036082cdc08f020365f383d7b01fd02bc9380769dd39d253135f2448,
  0x22b102d80001e14d0203112446c96855088ad02200001e14d020311bcaad7c04410e4b4490003f2799f188f00003c298290364f80f0f71d20ac440760801bc1ebad066f61e49c0062378023d500710e2244689239c20c4b,
  0x881a84905b35c204601ac3362c88e9182dce0c220000061f82db520b60000e8290c4030570337aa00e218f30ba528ae8b21b6339908920003dc0e8290c43a4aa8337aa00e21a800e0634c605b1e657ca515d164d6c680db,
  0x363a49f0f718640c3a01e00710cd518b2b61081fa80140d4c7198d318bb45b0d019cc2c6b10e218684d1b780b6000298290364f87b8e90562200f0771ea29820004066f5401c43500fc5f18d92a6690c32041381f9f11ca,
  0x81982208f81d0202392e430f18fb9e47c41100000f0a61d04413e03c3a47b81b03a0a4310400080cdea803886a01dc04e146930221f1134f89023ff35462cad83f0843542d8f30ba57ca515d1203406d8ce64011000029
]
private def chunks0L_2 : List Nat := [
  0x42effc47bc635462cadbe20da0fc211ff1aa16c7985d15224047800792779d69c081d0202392e430f18fbbe211e7f5cebe13b4838f81ea7d6270003ff7c674cf7be111e002243da0cc0003b0400de0f419bd8792779d69c0,
  0x7a01019bd550023ddc0a808410df213f12454cd217735c204601ac3362c88e9182dce0c4780027c078748f70360a6219aa31656c1f8427d81080013e03c3a47b81b05200e21c4488c19819bd80def24ef076008f544e1f9,
  0x62378020038871122306608823e248e70827ee258103b41b9f60461d0b2c2200005206c9f01e1ee3a4060400deeb419bd500654cd21860fc10c4886e0ce5dc3700005206c9f00c03c1dc7a803887112230660881d82006f,
  0x1662f48e918126c605ab76306615bc0120004f80f0e91ee06c148442521d82006f07aeb419bd8792700023d500710e22446891124fdc4b020768373de35462cad8d50241b42d81000014c078760801bc1ebad066f61e49c0,
  0x884a42006f75a01019bd500710e22446500048a99a430c1f81c0437fe1b833a018107e44917735c204601ac3362c88e9182dce0c0800027c3a40d8291861d00f0f700710d403de35462cad8120da2802d9ae1806b176890,
  0x196c644780003c00e21918500474d41a56f01b80001d2060a4618740c410c779076142d478aec63431c3380003a40c148c30e818821930886d4877907614ddc5a8f116cbb18d0c70cc0001481b27c3dc7480c03c1dc7a810,
  0x866a05f1a55d82cd85116226de0350001ee0a40f0c30e81882982b1101009805b00619847a8030a60c2183100819db68be5d8c60650c918e04d93aa20d404c000f705240c61874500614c18030863c4ab1596142cd760cd,
  0x3c1dc619030e83d401c435001002201031c580d80d926016c2181317a684d19215d82d58510e214431bf8100003dc1484026016c01c43500198c198511e04c680ce0d4db4a815263204c000f703c30c81874500614c1803,
  0x26fc0e41ce7bcfb00a9d873d0110a01500000e21a803f482dd0bde3900d00000f0a6fb5ea8351c23901d95402600019803886a01ec01077404cfd20b0dee85ef3be39c7001a010000eb5e49c00260007b8e90364f829829,
  0xcc484b58d320e2a8220000180a404c432ee3bc33a1b16c1980044a7ed132268440003dc748290364f80f0337aa491dd0043a200e218137e00d1d6bc939c054c71603606e1ffa043ace79de9db3deef01a000066f54923ba,
  0x35866c5911d2305b9c184200007414862066f5401c435003cc2e95f294574590d019c36d900660003dc7481b27c078298290ee0300e9031ea01019bd53a249001c43889118c7160360364981b87c810dffa0473c84c221d8,
  0x6400fc0013e03c3a47b81b05200ded3f80246a8c595b07e0480013e03c3a47b81b05201019bd53a200c220427b4fe0091aa31656c1f8420000a40d93e0180783b8f5066f5401c43500760213ec08654cd20662ee6b8408c0,
  0x248010c018a30ee443711e3365acbd0ed0b60000f0770563dc020337aa00e21a806dad44d71ac336600c51877221100013e03c3a47b81b03a0a4310337aa00e21a8035462cad8d50da0fc2d8f30ba57ca515d120340670db,
  0x2b255a2198d318c642d8000360a49f01e1ee30c3a0e90c401019bd53a20481fbde30c690a980308619a21a800882f82db5f62c1c0c698c194324712ee2fa36d94844000078158f70ee030048f503a00cd2a803500cdea9d8,
  0x81c040000290364f8748f703c01019bd53a200e2181207e10def0662a6690c30440b61c040b52024000149031ea30c3a01e0ee00c78866066f5621a806182d88e9182dcbb82db5235c6b0cdb830b6000148f700632d400cd,
  0x821152332018ab19dffc568d01700180001e14c19bd57ae0b5d887f0943a9ec0e106a59c090001ee3a40d93e03c0a429804066f5401c430ec040921d17740d037bad7920f4e7042024638b01b01b26e1f23ff3d0eb0f09f9,
  0x3c3a47b8030360a4ca97f286d3009000008f5808000006890020000360a49f01e1d23dd40003887112230337aa010090103e4814b11b231ee841c3de136781f6c4f8a117a3004002b14630bba7b0569df4528c87a229c65,
  0x80cfd104a027e60d0000f71d20789f0290370d8b11b231e26c093b60ecf78f93fb74e0b5ff1d37840541980002afc5f51ee4190400a8007bc7ee080794228060339f7d67e10439e7b6724168003d1040f72117d60540013e,
  0x1d20789f0290370d8b11b231e26c093b6068e84f90767b00ccf03ed77c7a03cc063ca7e1ef8330003dc7481e27c0a40dc362c46c8c789b0ec81621bfb068fd6019fb4261e5f9c063ee0d0004437f711623c484190403ca11,
  0x74e7c80abfb3f60540044388afee23a9f8900fc0044e19e0e0000f71d20789f029036588d918f024e84f93fe86c26c0abe07847ac0a8001ee3a40f13e05206e1b16236463c4d81276c0d1d383389c2bcf03c202a0cc000f7,
  0x3a024060ae3645880a833176478b992f2086ed8e8b702a0001481b03c4f87a81d0120403b8620182b80a9b22c45b0769043225cc5b8c66420cc000f71d20789f0290370d8b11b231e26c093b60ec0ce1c8383c00fd02ba1,
  0x1680240181e2620a42981d02a100f04362c46c8c789b024ee019bc215ef60b992f1a8410a69bb27495c8602c5166e4959a33264a9b312c1f21559992d1b03ca080420004a5f89cc3dced41980005206c0f13e0c41dc7a810,
  0x1ee3a4310100ee06c6d13e2aa0305700305207829815080780b11b231e04a1b09b7700cde10af7b0108108c633e4789d16829a9b99082e1924b18f8872a450496b66184b1027052820108000f71d23d40801b0182b89f155,
  0x76a1320811e18c100f03c215ef60cf93a29a10c223546cc1cc7694160ac7c5c0c55d010c00029206030570f50c430c3a0611f254982b1f1623297404400003c298620200783b81d18c084188de10a30813aae58836021800,
  0x33e4e8b414d4dc0b89608725a0f16d152282c89b30c20b60007b8e903c4f81481b02a100f016236463c09436136ed421929398fc4218000c41dc080e903c4f80d8f71ea074149030182b8018c30e80561b16236463c4d812,
  0x4dc4ac1712c10e4b405a880b81102eb546cc1cc7694160ac7c5c0c55d010c0001e1840a16205d0003dc018290d2159a605c0001883b81000806c6d13e2aa14c018290182b80f11e18c08420129066fb9f8bd40347c5ec1de,
  0x1de6e45cb2258813a084390f30182921625b01443933258110000e903c188080770124c40d8da27c5545a0f71ea074149030182b8018c30e8054201e02c46c8c781286c26c108c623c10c2dbc215ef60cf93b2745a07b14d,
  0x250d84d87669e3ec220f92a45c85e9a363e2e4deb331b10e41a3a17d87c8e9bfb7fc0b4168002623dc0d93e2aa3a40f0290120407a8620182b829815080781e11b2086588c7b4f0223ec57bd83bd0d84d8766d468c61172,
  0x640c3a10e212c142e000052078048032061d0308f908868cdc90960a1100000303c1e02e05b0000240e80f37accc6c128820110000f727c06c74931052078060ae0203d43100903a054201e07842bdec043084588d918f,
  0x3c4382e1bd10a110000f71d20a47a81003a06c0613e2aa4c42980903c588d918f0b610c0a8403c004a1b09b7842bdec02d25e3508214d2740b09592a258154968440ba6e48710c0b8e0c4282d00000c0f1a3326d982e800,
  0x2aa03c2981b2620a40f0c30e8040311de3e216c09436136199a78fb022cc4889156644b45b8550784b07c2da2a4da8428c25d0c80620660000400e81b01803c9f1550a64c46a14d6624e88a82c25a4ac2a92a25819800009,
  0x3c010c2d82d066108840b925e111b5322184054000292061d0308f960a110000f71d24f80d80403c0241481003a054169297dc069ec4362c46c8c789b024100f00337a8fc42d843084110331a337a3e5b505d208108000e9,
  0xec0f61b40905a1847c9d01b0bc86f09e32809c19812622304168001ee03c158530e24000b2b30660003101d1ea040060ae03c4bc5c974644308168000360a49f0e91ee188080f503a0305701e86c588d918f1360480a840,
  0x1ea0402980f0521880f0150ec0f4168eb09c421d69432ff0d8308f93a0bc84f042066049888c10860003101d1ea040060ae03c4bc5c9736423042100027c3dc7481b0063d40802903a03c310090ee0788401575a50cbf995,
  0x1d200c080f503a14c0781e0c43dc1481575a5fcca87607b0d8840021724bc1684e1d610d620b8184cc1b909e0e6199b537f1e80b4000f71d206c0181e2061d01481575a50cbf882182c347a0426220cc330001ee3a40d803,
  0xd40009f0e903600c1480903c3dc1681575a50cbf99586c3d02f1d03761984287369a19c0001e27c3dc748032061d07a82b0c407407bad2fe6543b03d86cc345c007086dc48003365e1a0330001ea188008b154a10c0013e,
  0x5a0007b8c30e8078310090a60400e80c05b0d80abad0d41d81e8670241c4330b75de2e0610ac37accc270d40665cc330001ee0240abad0ce0483882d86c1a8dd8660cc0009f0e903600c0f0f705250cbf99510a1cc30b4d,
  0x182b82987702aeb5e49bc7b067c9d1684dc0b89608725a5346302186c1a8410c15de2e1868f4586c842682581c198000c30e8078310090a60407ac3602aeb43507607a0b433082182bbc5c0c21586f59984e1b8bc957001,
  0xda1a833b0d16e19c000291ea3e45c0075881b4000620ee0409f01b00630c818740520305702b0a61980abc975a6f1ec19f2745346302186c1a9778b861a3d0092c3642058338000c40400181b1b45549f01e18640c3a029,
  0x32a1d81eb0d16ebbc610ac0dc400b98421a8ccc37800020d0d9f0dc0dc0000f0f70522083885e0b619c000f7052055d68660ce1c42f0120cc0009f00c03600c310100ee40c3a43602a1d81e82118cf25d69bc7b067c9d14d,
  0x3600c148c30e814c1586203a03c7a86605a19e1b01575a1a8a19950ec0f40906f1f22e003aef16e1c00b033200b543400165e1bc000093761083800027c00c818c30e80783102b01e0300801d02aeb40906605a19e1b06a,
  0x1ee3a40d80305240c3a0090c40407a81d0cc0b433c3602aeb4351432fe6543b03d0de3d0e830d17001c3fb710f26ec010b925eb10378001ea188008b15821fc0002b03a03c310771ea0cc800680c8cbd608010f20000f13e,
  0x1021981686702b0d9d686a0de305778b861a3d03b03d1583080b03309c6f4010b925eb0c4080003c30c3a103052074080620182b83302d0ce0561b3ad0d41bc60aef170c347a07607a2b06104266635053b211020000f13e,
  0x26200c7b8c30e8cc1b909e1f41a5738660004f8748f700606c6181e2061d0148f50c40543b43675a0f4ca97f2861a83302d0ce1bc60aef1703085630d1e82058889e162cc01680003c30c3a1030520ac298090c40407a81d,
  0x17019c378666e42b0bf8698730ed73c0e87a31040a1924ce6c95a1542e0b1e7bd16424e8a68190010fa028810001883b93e006078618741766543c2e70de000310f503a3a4018f71861d0588ed6225fc34ae70ce000310e9,
  0x9e4b1720f81200009f00c2aa4c40dc3987703a1e88143249a0312b42a85c2a02c09ef3de892c2747781b8f829ab7c47800052078748031ee30c3a0100c44c46d01927c5545700c0370d8169663206dc0a87613620860b19,
  0x33ed104800026206c0615527c368298b42581540502e50e9b89e2880a84ac7b13a25a774cf10f688248000ba3cf139df3bd3cc2440001b052041dc2172ccf19d50907a46f9da1de3ba1005d1e7120000aa81b26249895854,
  0x29a27c0043e8830fc4e0002aa06c98a1924f0f8960540a24ad718f6126000310530520400782b2aa06c0f00c2624f80c87602a0b61b16611e3addc10002c2b10b89043249de912c0a80b82892b58c3d86093a124244881de,
  0x7700584840e08e0e0f389313ef41e11e17dc069ec3ef78d1084e1262561501604f2584ec9d0871f04b527a6e06c02d6da88298349280900000a43100f2624f8aa80c036598498657b0779e34421384989582c09e0dc9d2db,
  0x126195ec03729ab6c498000184f80495526206c6d0b4008150960f849e9b81613b10e4b405a881a49409d3d0784785f701a7b00d8a62db1260001480f0200ac2980427c5540480c0364c46d0b40330d81696602a1d8478eb,
  0x3ce24c9592a1ec4b09d2570aa0b94592d4dca1c9e28813ef41e11e17dc069ec3ef21e679a2893000078061550c406c0793127c4a89602e1ec4e8db8657b07788819f68a27c0002927c0303100f2aa06c1c1e72cc0b02793a,
  0x784785f73f1034201f78800005540d9310a813c962e41f028c0002902014c3100f27c55406131036599dc3d109c1944fbd82567781b8540584b09d0f829ab7c5000003c0ac0d9310182b82993e2aa3685a00436e0581c217,
  0xee0400640e2cc6dc950f613e4b09d2577a22442a02e516058802174dca1da4c0678c4f1f79dd29ca222747036679df72dc784084f41741260000d82905614c020900330d81696602a1da1c8a002c0e0499e778c28c9589f,
  0x42a282028a30000a49f00c2625540d8900330d81696602a202070932561501604f2584e87c0a342e855e8bcf3bc0dca6adf1000000d82905614c4992b2cd018518a002c28c0001e05206c988ae27c5542982b01e3685a004,
  0x6d4478500008770f44e0003bc775e8891126000aa8900320b40a87686c2004e047126280958541000009743e138f16213c67546f84e0000524c40d82b0a64b07c16681c28e033c61400597204e7a4778ee89114000207217,
  0x7a20dca6add04c12db53a918c478e03216cc2dc768566080980001e0184c49f0091680102995503600c148100ee0b09d85425821c9680b5103e09d16636e7b0f43ee7da068f3bd87e224cf303c7a20dca6ada5ba50413366,
  0x5b0d8130160962441b14c5ba0980013e0184c4aa81b0a84b07c02c2740dca6add0960000f0f72624f8048b42aa06c310100ee030570f503a00c149030e80b09d85425821c9680b5103e09d02d1008640c87186c598db815,
  0x36af45e7b4829a2b5b532118c0980002d1008640ac3604cf61e904b1400980002d02b0d84982604c0003101b01f138329e778412c0000c27c024aa9310363685a02b0a6150960f849e9b81613b10e4b405a881a49409d019,
  0x2a85d0abb87a2ea57191033e700030427661c199840342438f39b96627a08abf100c0000f02927c554049311b42d00d80c15c0403b86205a2010c89086c598db8150a80b09613b27421c950f825a93d3700b5100990ba15,
  0x1405cc3810416ed98378420004f80801e01203ddc19f05a0561b1b3752701d98403ce438d09b96627a08abf11400001481b01814caa8da0204c49f01e01203c1312b2544b0172870aa4b44002d0a23d89d2191210d8b31b7,
  0x2580b943a6e278a2040051432064b311033e1080b1005c6d10d9842000078148f70a65546d0ae1684c40d93e0180400e8262563d89d19f22095d4592a2580b943a6e278a202a92d05a2010c8900321c61b16636e05421333,
  0xa60ac078262563d89d2575164a89602e50e9b89e2880aa4b44002d0a28640cc362cc05449806084f444881620043ccf2e36886cc030000525546d0ae0360305a13127c14c1580f00d0d80a82d126098958f627495d4592a,
  0xc000078531bc0c4262ad1200009f01e1d23dc0181b052654bf94369a1c0003ab78f0a02100005a2010c8150ed0380343b1030f413000008040168804330d8033d87a51c025bee3d0018000292aa4f86d0ae26206c060b4,
  0x1020650c8260001880d80f42ef19d5093382f60488650320000d8291d20789f0f702014c1580f86c0b4db9902cc1c00a8760321c44021904c11e1cc3e00d0fde2842434ee00b1007650a1e809007e82dd09fa3a6fedff1f3,
  0xcaee0db9902cc1c1d0ba73f474d053fb7fd010738413f2118741697b8799df1e708411c4f0d363c108000771ea030018295960800096f5e2158238000c430c3a0b8158328682f712e265768420000b40a87686d0e44e40e,
  0x20ee0db9902cc1c04804281c0e01f9e7416e85d39fa40cfedf51f33c2ff825bc27b074c1f800020ee00ca197a4ed0df89108482d081da88711600bf289afee23c4b892108000291ee3a40f13e02006c2980f0c4074060ae,
  0x2aa024818741102d00f00c7700980305e1e90d8169663206dc0a83f1ae4020721703248d0c92d0aa4b0950f825693d3702c0384ec9d00b494a20530d24a058dd4b9839a0c8a20c156e1bc2616f0320000d8291ee3a40f13e,
  0x3c0182f0f486c0b4db9902cc1c00ab041623b43fae71703059a0320000a40805311003c0305e1e80b40ac367700980c84a81c85c2692d01a21c91a1d0842986f04c39ebf00c8001ee0a40801d05603c2981b2623689f0e9,
  0x2b0d8169b73205983803f00c1787a304162b9c609081da3ac270320fe2e1c1b7818c401e8bb30ca101ec1e72a0328cf93a29ac7cf41cc7e2064000f703c00c148690f0159a683f00006c7b8e927c0a4818621ea07461874,
  0x1806c0ac3605a6dcc81660e00fc0305e1e8c1058ae7182420768010ec0661c88f13809840bd17666ed0c86539e27dec12b33e1502793a5b25a00c80003a40c7a8741863dc7481e0a60403b82b0c403c1493e03603057019,
  0x2b0d8169b73205983803f00c1787a304162b9c609081da0c83f8b8706de0108c6200f45d9865080f60f395019267c9d16829a9b98fac205c4a4963f110e0f096826000074081031ea1d0618291ee3a40f0090c403c9f155,
  0x7b024de32190a24b04392a25a4ac2682c038ab46b9006f0e6003c3e1380f0000100a65541302d02a1da1b3b87a213a1c89c1028642789f2560c80001d2063d43a0c31ee3a40f0100ee0ac3100f05206c6d00c15c4f8aa853,
  0xec098192170781082700737a5bc8f0190010e44e406102864210002061883a0c30360a47b81e26214c9f0e92aa0741580f1ea0561b02d36e640b3070032ec81921704c0fc0305e1e8c1058ae71820043b0de08079ce304b,
  0xa61da1b01505a6dcc81660e00187a05e07ec10008b11dab9c6081911e2b0340eb582ee003b78200059568060000743a1030360a47b8e903c4f8298f50120300807702b0d8169b7320598380197640182f0f407ec10840ed,
  0x86c598db91e04c588d936a04c0000d8291ee3a40f13e2061d00cc3636e640b303f0e0c10378b704c0000f0f70530d8410710bc26c0c80015c0303107763c5bc5d8150004f8748f70360a4818c30e80783101d0203d40782b,
  0x360a47b8e903c4f8078f503a0243b8100c440c618740330d8db9902cc0fc3800606a490560eb02a3b4820263281b4630c405ac11738b705a0000d82927c07a1b16636e588d936a05a0007a81d0201dc0d82927c078820ed,
  0x1863d48187404c0b40cc3636e640b303f0e0018708c61882e573b3316e2e003b040fe0c8000530360a47b8e903c4f87a81d20630c3a0100c40b40cc3636e640b303f0e00181a8ed1a6410133046602dc36ae718809800053,
  0x4c0c81e0b800e1fd820b71e8b298c8160320000d8291ee3a40f13e1861d07a8620330d8db9902cc0fc3803c0deb9c330b10780009f0f71d20781580f86c640db8c116ede19a1000780000781b0523dc7481e27c1dc08062,
  0x409f01e1d23dc1481b00c4921b1b732059838026032ecc0c80004c1d80cc390850390b81900006c1493e03c3a47bc362c46c8c789b04c0000801b1ee3a40f13e1ea40c3a02905614c1681986c6dcc816607e1c003035,
  0x86ceb43514332a018920b8184cc04f31d1e8179868320004f80d80302003c148c30e80305701e1ea1880c87607aee075c3675a1a8a199500c4907c9d02d820860aef63a3084f0b16600b40001003c024031241822dcc8826
]
private def chunks0L_3 : List Nat := [
  0x1700b40001003600c619030e83d4310290182b80cbad0790d83514300c491778b8064c34588f463a0c80001027c06c0181e052030a199500c4904105e2d80f00013e03600c0800f03c188060ae05240c3a0190ec0f5dc0eb,
  0x1ee3a40d80303c40c3a0291ea0b61b01975a1a8a197f32a1d81e8c116e0c9868f917001c3f8796e20f0000f70521c42f0120640000f13e05206c018100a640c3a436032eb43514332a1d81ebb809c0b41e03216e0998687f,
  0x86c065d686a2865fcca87607abbc5c0c2158c347a01662219c4f33002c0000813e03600c0f0c30e840c1482b0a60247a8620330d9d686a078bbc5c30d1e81d81e8ac1840b4a199500c4901981609c650008b15800580013e,
  0x74e76108c040640007b8e903c4f81481b0c43d40e80c15c14c0801900c4900b16236463c093b60022c476b1d5801281a3a73b1011052113b8f1c1680003c065d68161040c80b00027c3dc7481b00630c0f1030e80a43103c,
  0x240661b02d0880c8428736a80c8000f71d20789f02903640c6180f0561dc3101d0e8030440530210d80c8162c46c8c78120b60b422006248ed81a8e160a2e18cae82040605d8c4562b1962095208930b6096144129e3834,
  0x1ee3a40f13e05206c310f50ee03c080b7032018920162c46c8c781276c2c45d86404c3a81a3a73b1011052113b8f1c130000364f87481e1ee0a40b18f36458a1b0850e6185aa0330003a49f0290360787b8162c46c8c785b,
  0x2d2b94680260003dc7493e05206c6181e2060747a8770180ac078741100401981900c4900b16236463c093b60b63861b03216e099740b8184c1476908706479bc16c204cd17a8ea12a0d1263a712c288ec3c780884419000,
  0xc0007b8e927c0a40d81e2060747a82b0201dc3100c2625544400f0a630c3a0320660640312402c588d918f024ed82dc3616e099740b8184c15bc0011da42081018706c1d9a2b623c2acb6034742e9cf911707c2508e045,
  0x27c078748f71860ac3b862020074061312aa220078532061d21b0062483841a81902c588d918f02416ddb0330640981684460a2e18cae82040604f0bb188ac5552fb640410b60ea068e85d39f222e0f84a11c08a5a58111d,
  0x5547481702e000aa8e9028050001551d2044088001ea01c0380002c3d4028050000407a8020040007a8010020003100f0a60587a81003a0a4030c413c3a8252f155a4d4182c354e3502b967032000033d702c0000d829,
  0x660002983a064000aa8370620000805306a0c0000530620b8000100600b40015527c0b8160002aa4f8160270001dc138260000583b82504a0003b8230460000807704208400077040080001551d20700e0000a60ac0c018,
  0x940000e8160be120000290b411c0001d0201602300005215c2280005200c2b04200014c2a8410005542a03e00014c2903d0005542883c00014c2803b00014c2703a00014c0b04a06e000aa84806a000298410680002983b,
  0x62342f0000202302d0000062282c00003c2142b80002c1dc418560000783e8550001dc0807b0a80000f07a0a40000f0030f0144000f70e61400002b1101c8278001100ac3604e0003dc3584d0003dc0186909600014861,
  0x1721e4000621ea2c43c0000c42b03b0000c405855873000188080a70e40003109e0e2000440a60de000440a40d8000440a20d60000b0881421a40008813a1a00008813419c000881301980008812c184000880202542f800,
  0x1880b0e511e000310161c02340006202c37446000006314450000c404062085000078610830001883b8161982080001e17a204000620ee040630800001dc310bb0fa000310f502c2fc3d8000c43d45e07a0001887a810,
  0x1bc280000101b827c000e92624144f00001e0ac8109d0004c474901138000988e91fe2680000f0563f04c8002623a47d8980004c40d8f812c0009881b1ec2540001d1b02500001d02c35c4980003a0406a09100007469890,
  0x5200c760b20004c4950b100003c940af0004c4938ad0004c4930ac00003c758ab0004c4910aa00003c0b0ea152000078e71500000791514e000078e414c00098910148000078101c228c0013121a288000101be2840000f,
  0x3653c61000036534608000360a4a58c00000740814717e0001481b00650c5f00005200ca08bd00007408104178000148f91760000e8f502c4d45c80003a3d4990b70000a4778b60000747a81025e2d40001d1ea3b459800,
  0x2e035800003212354000f50204206a0000365a0698000360a4b30d000006cb28cf00006cb20ce0000a4af8cd00006caf0cc00006cae0cb0000a4ac8c90000740b15718e0000d8292a6318000292a43140001d02c54462000,
  0x1dc0811e1c80007b8e932038c000e91ee638710001ee634708001ee628700001d26246f8001d23dcc30de0003dcc28dd0000acc202b0003dc749821b80007b8e90065fc6d8001ee00cbf0d80003dc0197b1ae0007a816,
  0x27c6d07980003c4f8d80f20004f8d68f10001dc0b1a61e00000f13e3483bc0001e3463b80007702c6887680027c6807600027c67c7580003c4f8ce8ea0004f8ce0e80000403b9991ce0000f13e0066547300003c00cc98e5,
  0x369279050001d1261040001d081a4a2040003a0c347a4040001640c400000163e63fc000163c23f8000103b03f4000103a23f0000033883ec000102483e8000033783e40013e3743e00001e27c6dc7b00027c6d87a000,
  0x60c46400074206c148c0000e830d779170001d061aeb22c0003a0c35d245400074186ba08980000c59c888000124ec88000168a20868001b4a1c860000184e8858001689bc850001b49b88480015c0312b9080002d128107,
  0x30d960c30002d1951240002d1941230002d1931220002b80632315c0005700c644484000ae018c849000015c0318f91f0002b80631e23c0005700c63a474000ae018c6c8e0000e840d8691b0001d081b082340003a103,
  0x24dd93f000024dc93d000024ca13b000024c893a000024bc9370002d1be1350002d1bd132000030ba931000030ba130000030b912f000030b792e000030b612a000030b5128000369b1127000369af126000369ad125,
  0x29a0000b4392980000f0770c48800f00000d054a580000d034a500000cf30a480000cf2ca400000cf28a380000cf0ca3000168e68a20001b4e646d0001b4e50a1800168e3ca100001240dc5903000024e2941000024de940,
  0x203d40b00f03a1883a8750001dc7a8620c8190000101ea0bc178000361d014a530e80004405301e059500880000594f8f70004f80d8f71d20a53f8e90002d1458b4000059dc950000041dc14f0000400247029c0000345c,
  0x60a49c0290000a49b0530000180b1140440000310603e000298291b20740013e05214c0f81b00003c0d8620ca03c0002903a1880b01b01e088060001ea0a43b80c0c402452809000040030160a63d40480f0c422c45800,
  0x1d21145c116034000a514f00a06956ab615401c95c1007c0f49612d10e068000b900a0b81692a5862f00d00002c0e00b0000207d00800002c040c900e0000100d0040000180b00e00c0000181604800c0001600c18c31000,
  0x6322d4488bc030ed8200fa21c1746ebd4180444108116e6068000850fa0e05cb201784a87d1491801148b0380002143e93a0c83e84989c2924807484522c0e000146268090000710fa2140c81a2741907d09313852490134,
  0x1421c2c92c03e028000240b613c1b8a90842ec5c2c6640ba8038b5122160234102224101802102c4382eb3127a265b98117a80f49680a10e1649601f0ba000123ad2301105c1130e21f44281a0702a41b84f65e2e5902c6,
  0x29c161f72ea1fc20c8fb6618a18c000510962d423058180468230000482445a8371524441802108c20db93332802742300006e2a448911060f61752aa014104960b12560c41b3d47a60f42300008c4101b8a91224441812d,
  0xba000120850e21082884b1520dd978b90b613c2e8465860081802102c228318651063b9902aa18a09897c101fc0ad898117a80f4f712d7e221c9602227310ca5846000dc99814013a1940002406eb0c180160b613c21051,
  0x58013c168991221c9618a50004455805813200028b2f13e0bc8885805e000210510ba16c9501705cb003b80017224c9d32f1401740002410a1183185d1762e01c0380002e4498640c6000210512543e8a49200b03005a91a,
  0x600840b3321aa244390775eee0c418ee5544f41302b820dcc08bd415e0f4968d90000905d8b8624485550180ee000123075d42e01c00075a068258510701dc5483714a2e5b8b2f09e27c3a82f6640080d00006e2a42105b,
  0xa22a5db3d40987785214725685c1f1482581f043b402280002d104146161ec09f0a22a47abb67a8130ef0a476a51c95a1707c5209608725ad001407c280418000ab8202bc1e92d1ea0001204f0f02cc008375802e4548d4,
  0x28e7789180042e33c9194220a4240f0d90000902884b0341e05980106eb005c8a91a813c6c89912227c5187254e1dc2c05a5ee4103790655420c3b3838204510d0af25a1055ea172902383e3400ee0002d104146161ec09f,
  0xdc548a30604449a0007de2a5ec01f37c4b05892b04e07085b8e19c07c0005106eeb62714e7dd1c87f3fc1fe31ca83dd018131daa1174d008660e21e40a4060000a212c5cbad76c3e8263d41b248c6e0ea6e8370003d8,
  0x680b7c1c87c54c0300001a0f02cc00837580351d684b0a21dc6e00c26807c6c947246ea9f78860180009a3d842c85c678d9290424df82c1f04b1c70b10384ac6c80026807ca3a1619e364849cd0583e09638e1620709581f,
  0x900d0d41661e000bad1520dd600b9018a908984f0d22e0419046f0cd1c186b13a1d8108801c8eda080a00803e8650dd7a83a891948222f610b0cf3ba2444c0a41d641484b1367e0b0628c608e310df92c7e221c5812d,
  0x2164207c0b42124309e1020701dc9f8800a43a88b11a1700e00044e8b516ca694e7dd1c9fe0fa1f8ff9d29f60ee0001209317253c6a0b329251c519df664520400600701380f8bb1701fd94818070000498b95eedec4e81f,
  0x18001d681a0021e0598d401852802817138b005c8381460c03b91100a0001214927e200290ea22c4685c0380000900601a1a82cc3c00107016c8eac02263e8028b82924fc748522340140002475a030a52160343505c8ce,
  0x164068000050f60686a0380180300002400a1ec398640ba1448c11317006800024294eb46710b2102d07c10c2124f08107742c51df79480c028c028730604440b94f0f6191992f41c81382e81f1662ec5c1130fe12c0c312,
  0x680603700a1ec3986403e12c28b7165e13c4f8756642180000c06e0143d8730c83500101f05e12c2884f6e2068000050f61cc3200c0343500f851274cbc5000c0000908c11317007c000730f60e07d0a36643909d12a,
  0x1462442a11460e2ec5c1210a8000108050f61cc060370342643a84b10c2cc320b260ebdc2c1060a82ac824100de8685792d082af50b9480f8239a0054000090390911762e1623120302c8003321320844c80013e1d599075,
  0x820d384c3d43dc86857bf125a1049621c57a2590b909290239a00d20fcfec7f88d1be150004430fc075d087e00052dff01d3a4e84910df1be00012072146244598bb1701fd891210303700002400a1ec3980c06e0684c872,
  0x11ac3d5f014046e846631a6c623c7944888b11c0a00009710c0dba1198388790290520001204b10c2cc0d00c06e0143d8730c8eb427875132244518161aa1506e3075eee0c2c1060b420c773d82081fc9e86f18a2507f02b,
  0x20827435bb61401007d0ca1baf50751237b0444a42161d6290ef09113042c95b3f62634c1f1bf18a31823905258d98438b01884b5a02df7e20e43e2a601800156875046000430b30020143d8730c8eb4258540b60a5fd8c7,
  0x53dea11a2681480a00006e084730f9268f60889233803ac5221667e0300002400a1ec39864034030720512262e041b8300a000120861660040d00c06e0143d8730c8eb40a11317020dc1b340422003b41004613c34b78,
  0xa80001b84f0460a4000246681da08383100084028e66fe0040937813a53c1b8230d2410358141f24d1ec111290fbc0b0eb1482444c0fb1943748810b256c4c6983e18a11c62105258fc4438b025ab7c0583921aa983e01a,
  0x19238466b5f0340007f8c71ce4c42d80000a399bf801668e0c5f0768200681494f2940e10d0af1ea3e8968412582c49582722002c8110d0a84a80d0002582588490503c41c378b125609c8582119cf247c8ec5741f0b1948,
  0x13a061680150000905c0bb0c82f86d8e602a2807d32f7a83707c91102a0001206400a399bfb8366800410880034a947a94f0280dc148f9024de09a3d8222058918eb3bc2444c0dd216484698c5626494409e40b6fee218e0,
  0x23c4447d0f97a81d8000240ae3d8028be1b63984194f0703e89d0780fec480c073000090028be1b63980d0bb170d35b307329e1740c07f034000320db1cc0dc0a82d0420a5993711b81cc000241cc36c5f0bb69a1900a8b2,
  0xa805c3090a236520300540000902b8f600a36c733710ec0e09d0fa0ec0005483709ecbc3a8760000902b8f600a36c730bb0e62a41b87665edc43a84f0e6000120830ae3d8028db1762f8398a90c8c481b8dc0fecc80c021,
  0x140b0fb06e2a4730ab1eb0410d0af25a104962bd1628589582767e701e10fe3dcfc4470000481d8398571ec0145f0e610653ca50381f428c1812a126cdd9909d1563d44014c82010d5421a0541602f84e0824448237b,
  0x901585406e2a43b0010e615c7b0052361d583af70461602d0997b04103788e7a80304c3740ec0001205406e2a43b0010e615c7b00505213c8d875132c1d7b8a30b01680b3d82083b86a86f11cf500609827adcc1582b,
  0x30cdc5d8b80fe01c0002400e28c7d14a29e1402506a6f0d51d68b812685867332216390138f82744ac6d0b30fe2c41d92c11e0001214a29e5249f8381d43902804a792de1aa21619c2e02e90b1661fc7c0071b50410d007,
  0x11e000318931721fc2e8201c8b045e0cc6644fc518d20000083cac41980005987f0fe000123b31f45248180f1640001209b1c68586710b04e3e0958da1620f09608f000090a78071f428c478051cc36c5f012274e344989d,
  0x278408364100742ac6933417023c0002429e23c6d00700a140253541a42e45c37800e000478e60241745c8d400e01c000180750401e80d2021b0028e61b6e346d000048528718d01361c05cb7817034847bb31f4525e880f,
  0x94529d6a1600e2700b88f0fe1fc0003a8200f43600d202388000240c83699a0b80fe37c100e4582da85e07f000cbdb30901be00055c104342bc96841258b903a0da0000900284a00eeb44e14a29e338859081f02d08490c,
  0x1d8424150000480607a8706682ec738001a91387c8581f63542f1191b4000200fa1f6524a70f97dcf089488f0000900394a29eeb402817138858250e20fe2e46d08f67cd984807f000080722cd68627c4780004853c028e2,
  0x5720e00002400e528a787f1cc2f83508f2542e44985d1a80e00d0a3060cc8400da22205de48e705417c82061290854a39c31d8ea884a1a1850405586d6680a80009317253d7a0482081bd588ab2990401521a0824b15d096,
  0x20824c6821619c42c840271684ac300b1158f1d6f0920be000120b91260a8680d2170cd07187007e01ca514f164e0c0ba1619c0847210b210174138f8168004959092184f0118b1158408868602582242092d15ee283e092,
  0x5e20042f800048528150e31a01c0368ce21609c958b12581049694f17224c690b86682bc7c1092184205a13c21a408038170be1805a891714e0c1c1110f82022700f3ce25c65115070000123b31f4525e880f0da00012048,
  0xbe3505a85d5e23904fb5056044426838000eade39c10fe000010300424fc298000482e4150d01a42e01c002042e0c1c0000480a8680d217024c5c8071c61c03681707e0e02f8d4606bc44fab022214c1c0001262e43a823,
  0x1a01c0368176cc0803eac00a60001200705438c680700da2701c0d416a37db50e40760001214a05438c680700da8580381707e53c5c89319c42c840271f02d0959092184f05890225810496838076ea9e334915e14c3f860,
  0x122cc80b80004801c150e31a01c03683813805c3d83b0a6d987236a6642440380004805c3d80705438c680700da2701c0b317837db50e40a60001203800e0a8718d00e01b40b853178da81088058605c0002407001c150e3,
  0x21e010001090584b0438b125a4ac1b2c45b40c81180000e2a4118171662f06fb6a1c805c0002400e0dc5484a1763419a0051cc049bf84f0023508d87560e08dc180c0b01680a134208f603788e046000038a96cc391b50b5,
  0x25e7901182300001c54b346f0274190001a61d08592c04e1049592d21e0a80002400e108548b3120bc4349040d6cbc720bc706cc85c0a30e4058908e517a4389e8fe7dc010a43d87de51cf20231a61d08592c04e1049592d,
  0x1ae3fc6380964e2b8460040000900207900401c210a9166241788692081ad978e409e2f00b8640642e06601872208e2714e1ae2f5f747264e3f8463fc1fe31c468ae008000720bc06e2a49a111290f600b3ef0543945e947,
  0x13048c759de23642c278d36f0375899251027902dbfb886380648e119ad7c048000482cc5f04200834022004000090038a9166241978e4084bc4278bc17c05c320042603e89a3b689c538718e517afba393787223f9fe0b8,
  0x2a0007300706e2a59a06e02a0841180004801c5484a1763419a00512839a0837f1a8e0c0d0da2680587d809028f087f1ee7e20240002400e12868005176399bf8a91a80686d13402c315c182106e4444f8917b02000b80c,
  0x7a84106a0f92461bc0d3d842e1302f1de290eac0a940042200061112362444c0a405413c9092b20a5086503e0f8a998992c18821c583f125aae81c80c00001c548e60080243802313a4b85032f1a836c3203702a37010b32,
  0x1461c8980e2582b101681a0000902807916a3318a8e21ae4c09a01a0000241f81700e0dc54b7809e17c6a00216adfd788e413ed415811109a054000240120100b80706e2a4730db0d41c01189d25c280200fa110cbc7d8dd,
  0x340001200900805c038a90c80dc060050a00545c312034084400231224462714e0a43a8870977dc3f8624727f82d48c85b1de030000240a0b118a8e21ae4849a0230000900480c00a140020071521900a8b862406999091,
  0x420685a891223138a700f0a479c873ee2323f8624720aaff02d80f00009072080042024060e300801c5486402a2e18903f06ec546b9342220589089f13079c8732f7840046a0fe052ab5f88690cc798f7104232520a207c,
  0x1c60105486402a2e18900f034d406b93402c79c983d807e05c1b85f66413c34898208f08358fe290fc4151ee20a424a23ab03c730920237f6f90fd0290003fc6388d23808c000b5122cc80d0000480307181502e01c1b8a9,
  0x136049aa0050940240002400e0dc5486402e0100480c1c60fc0a8b862403c0d3501ae4d1ec01626079c148d40044444f8985e2f08278691fc411f886b3dc520a23ab0547308290903c49011bfb7c87e80200004803003809,
  0x6e2a41002e002068250bb1a00149d8db024dc84e81856613c0d00005a080020b90f601c1bb66178da9618800340000087858005c00078032054000247f6fb4f39fa7c803c003fb7da3986d8be1f606df200c000090020b9,
  0x1238c6809b07e13c0a8040000901487d0f01c40d0041721ec0383715202427aad084119b304a012000120290f00105c812012218280090000900d0041721ec0383714ab01520b317c13c4d80903e140148000480105c807
]
private def chunks0L_4 : List Nat := [
  0x17c3984792a012000120041ec15c0281217c36c730831520dc0387b0c80ac6a00216acbc178a06062ed890cc23c060038000480dc020f60ae0145f08302e01c52ae600e000120041ec15c0c84600e000120070081ec5c829,
  0xe2e47305d0a8350090000480107b05700a01c498b906e0242f8990ec28c048000480dc020f60ae014038631262e45f0e61063500132f05e2804fae6046445fe00c89c53a390090000480484f00e01c000240083d82b805,
  0x2081aca41347b00a8849051f04401612c1624ac4392d0164340f0360e4fbca384f06e0107b05700a01c318db1cc20d650d91860a00d0000481c8488120083d82b80500e18c5f0230183f86208c23e064000240083d82b805,
  0x2220840c8000480107b05700a398038b91b60480484f6e23689a0161aa3ec770692081aca43d81a820c3902a2120b07c12c22021c5892d25602c1b10d034064263ab050aa03e37427a2607f3d47e27b80c80004804804869,
  0x83d82b805024050518161f65387cbee7843f80d0000480102b8831ec0147300717236c0900909edc40c8431a81cc1b893664cdc108f52220507c814000090020f60ae0147300717236c0900909edc46a0371263680cb32,
  0x410fa4060000482f86d8e61ec38c6834d0120000202500e0000208200a000120040ae20c7b0051cc36c038b9024024278696e24103581908609a08014146069ec148054424160f8258440438b125a4ac0582821a01000024,
  0x21651c698ce7de4248ebd30581c442a1a25821c9683d024b284180c0000140382417c05c6d8e60242edb933013a048000072120b0380185c804800009268059ea0fb7843f8063f11fe798f89ee291041d5bef39851dd00f7,
  0x750410d01242a858a4014024000120db1cc2e041b726602740c800048014038043be868180a30121a88baca0ac3d41e90425a1bc308875fc0500000c28eea8e1812000010028070480245f3c901853ca508f2923cd0b030,
  0x172274523370460000380522e13d93818594b201681e00009002807152024350710f02140c91709eca40c09d594b341681a00001c090a901826008911028000028070122f8a794a11e5245183022224c8e8170e22140caca,
  0x1520300486a17c36c0d0010e44441682359045c0c04f64e0040002400a01c090140344d1ec0a9018024350be1b60785c0232222444fac30322e4008d423613dbd81813ab340080004801c0288317000816821062b01ba92b,
  0x272f780c8000083fc780bf262060000046e615476af37e244806800258104069010de0b0862f55fc0200400000801c0900c26848d0b9487b0700548be42c3d0848d319e0a88591104e0b56b014000090038050280489a3d8,
  0x73a06c0000700a0103912d2560d81390b182b0c5c910016434458a91fe3c0638a16764a0e91d37bc124ed0a266ce7d9e8781a8370741af280078000120184d091a1702c3ec5f0db1cc065fd94b1fe4e4030620340022181b,
  0x800404bad290fbca38f42121d0960197f652c7f93900c188060000483d8718d069a024000071cc36c5f0090180485493402cf60918fb38085ca40148100040d12c10e2c49692b06c4440d801000079fd81b7bcffced1d2,
  0x4800404bad01853ca514942c3cc7d0a306051c8810b7de34c4a8ce2904249591d058214962c310e2d49680b204434420128200e855aca6702e00480000e1bc9608725a1b10d03d57a0480013401885ca39237de2e806000,
  0x7d20640000700a090008090401f472051580a905c8930904100614902c13c358e5290fbca381475aec871b27170de46a8d427a3f8f23f101e7307fba0200821f4809000010678f4212050000071460c08880c00001002807,
  0x37e4448582d0623e095943162864962d807806c0000500e090680e31ec24c0614902c0041007d1c8395520482081aca43ef28e051d9019784045a80b56e6dd48701a00001c4c011222044000fe3c8fc4079cc1fee8080208,
  0x764444df89113e0a85212662a41484a19058d04960b001e0000200909624c0614902c3600d0011fcfc4079e61fe3c063948250fbce61477640500780004801c680e31ec24c063d8292004919de02285c0a350290ec8488c1,
  0x292798a43ef28e2a5ec017002eb4223d41e87b884c100540e888ad505a06800001126030a480f75a050a39237de5205d00f00009003809126030a48161b0f60258011ec38c6801a01ef08919de02206d0b81404220075948,
  0x2584447582d286b541e01b000010038242922a5ec01601e024258017843f9f89e6290fbca381a1ec3400cbb27563d0f710921834c3a02a21642096111168104010212784b49814020429c870590cebcc0d00000a09002007,
  0x2164b0888271d61040102d2564b5602d55ac2784281537e13ddab14266029b08500b802006808000090028070223d8718d00360b07c12c21621c588c125a4ada8036100b0c0d80004801c680e31ec044ef1091a61d01510b,
  0x58651c8803e16afbc9614810e4b40590221a2115381209c026080e36524d45c008000014038240742ad653381700240000400e0141200f02e02425801292059ec0a91b0068919de02285ca401b75a1110b0f421234c3a02a,
  0x1e6b0c9594722042c4283e7de34c9614810e4b40590221a21152012040028224105b60e80500000a090480b31ec38c6831924e2e056b300140000200700a0900080f0103e851830268031d991d29e5284e0aa10a8587992b,
  0x1202cc00bad0880507a10905444416aad09e03c08b146b62142801f01e000038a9784f507f3f13dd0401d0ab59a03c00008014524a39237de5205d00d0000100282400e1085e0b30023e818134018ecca794a12627055216,
  0x178028a48167b02a45e80d42e520078f61a005008bc21fc065f8bb27563d0f71092600a81091101000002807048340718f642e059a8021100b0d8a814194ec88f8190280000200700a0900400a2920350b948152f60210bc,
  0x2902d44392d01640886884024026081e77e004c0080004801004001292059ec1e718c3bc6f3ad0fcfeca58ff03aff9d08223a64b1ea0871622589692b21209c7a11028e02df790221a521e98121080340002400801c00808,
  0x180107680d000028008088b60280000901003239009000025f700c0000040445a0140000094e01200000c4e010000028070080900080801a3e851830268030053b329e528498aa42c3ccf191d25651c8808507cfbd6192c,
  0x12044630fe1fe0609880e18e048000010120340280801803c038241f679dd68c61f428c180771f8ed8a50a91fc060988b718e5056190e1aa3583cb3726e3d428adb088044000090083c00780001453405000012ff004800,
  0x29e040fdc104344b04392d07ab905d91012a4ac059020d82d4228c023404c00024014010060080120347d9e775a048a50f32162549581c3c60446f0c67fc9add0ba51e2075038a0252e5e0009a0200400000801e03006807,
  0x18034028240103ecf38c675a0440914f2943cc8810b1a6254671092560b09608725a02c810103f7040360132400383908010a1e4948a66624742e04201c0000480401001c120010245287d9e775a3cc858ce42c34c8482c,
  0x1aa2405f0427668587991021634c4a9092560b09608725a02c868101ec38c683336ea2b46bbaa5c81941e99726402c000040183f8a51297663cc8810b12a4ac699090584b04392d016408a79e88204603601000001004807,
  0x1801c0280801e0247f129066528088100162f05f81723a1c43e88a2502a01a32d58a1e808000018004948fe766f447c811000010798ce2160400000c01a01404004048004038fe29453c531292401c8400850f2cc48e90e,
  0x40053fe022000010091f804000002060038000021f402c000080180040701016c11c620020162d4228c0232008000080180380080d00a01c080c416cf08750c027a0083cac30040000680101c041e10ea1804bc08000,
  0x12050598bd26e4c45b814000008060fe02e0000b0114060540001500400800015016041d28160003985f01402a00002807016040078092502dc6393702e0500000b004004a53b30ee008000120043f40980002002dd0012,
  0x2782c48692c1a210403003593008a28c873ca8c1a8010000100101a0d6010000042080100001a0240083401b000068020560080000c01400e06402aa40340000a0510280000a07d0320000a0200300000400b01a05c0800f,
  0x40040781002e03498801000004060c40020000080918e0080000801c0340b80f02c0280800202402c0481100a010038130020540d818032051600bc17ab0c988cb216420138f81684ac8490c
]
private def tree0L : CTree := CTree.leaf 11 11 2047 63 1416 100 (tags0L_0 ++ tags0L_1 ++ tags0L_2 ++ tags0L_3) (chunks0L_0 ++ chunks0L_1 ++ chunks0L_2 ++ chunks0L_3 ++ chunks0L_4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0L : checkSymTree 946323 453408 autsM0L autsA0L autsB0L specs0L (cubeToCls [(71, false)]) tree0L = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0L : Refutes (946323, 453408, [(71, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(71, false)] hc specs0L tree0L autsMOK0L autsAOK0L autsBOK0L check0L

private def autsM0RL : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0RL : autsM0RL.all (isAutWord 8 m8Word) = true := by decide
private def autsA0RL : List (List Nat) := [[0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0RL : autsA0RL.all (isAutWord 7 946323) = true := by decide
private def autsB0RL : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0RL : autsB0RL.all (isAutWord 7 453408) = true := by decide
private def specs0RL : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0)]
private def tags0RL_0 : List Nat := [
  0x55871000556710005d471000554710,
  0x55e7100055c7100055a71000598710,
  0x526710005a4710005de7100059e710,
  0x5e8710005a8710005e671000566710,
  0x5d4810004d481000494810005aa710,
  0x5d881000498810005d681000496810,
  0x5da8100055a810004da8100049a810,
  0x49e810005dc8100055c8100049c810,
  0x4e0810004a0810005de8100055e810,
  0x526810005a4810005e081000560810,
  0x5e8810005a8810005e681000566810,
  0x496910005d491000494910005aa810,
  0x49e9100055c910005da910005d6910,
  0x560910004a0910005de9100055e910,
  0x56691000526910005a4910005e0910,
  0x5aa910005e8910005a8910005e6910,
  0x558a1000498a10005d6a1000496a10,
  0x5e6a1000566a10005a4a10005d8a10,
  0x5dcb100049cb10005dab100049ab10,
  0x5aab10005e6b1000566b10005a4b10,
  0x566c10005a4c10004a0c100049ec10,
  0x5ded100049ed10005aac10005e6c10,
  0x566d10005a4d10005e0d1000560d10,
  0x5dee100055ee10005aad10005e6d10,
  0x5a4e10005e0e1000560e10004a0e10,
  0x5a4f10005aae10005e6e1000566e10,
  0x5a5010005aaf10005e6f1000566f10,
  0x569310005ab010005e701000567010,
  0x49661800494618005ab410005e9310,
  0x49c6180051a6180049a61800498618,
  0x4a06180051e6180049e6180051c618,
  0x56661800526618005a461800520618,
  0x5aa618005e8618005a8618005e6618,
  0x498818004d68180049681800494818,
  0x49c818004da8180049a818004d8818,
  0x4e0818004a08180049e818004dc818,
  0x5e68180056681800526818005a4818,
  0x494918005aa818005e8818005a8818,
  0x4d8918004d691800496918004d4918,
  0x4dc9180059a918004da91800598918,
  0x59e918004de9180049e9180059c918,
  0x526918005a4918004e0918004a0918,
  0x5e8918005a8918005e691800566918,
  0x4d8a1800498a1800496a18005aa918,
  0x59ab180049ab1800526a18005a4a18,
  0x526b18005a4b18004dcb180049cb18,
  0x5a0c18004e0c18004a0c180049ec18,
  0x49ed18005a8c1800526c18005a4c18,
  0x5a8d1800526d18005a4d18004a0d18,
  0x5a0e18004a0e180059ee180049ee18,
  0x5a4f18005a8e1800526e18005a4e18,
  0x5a901800527018005a5018005a8f18,
  0x454520005ab418005e931800569318,
  0x598520004585200045652000554520,
  0x4605200045e5200045c5200045a520,
  0x56652000526520005a4520005e2520,
  0x59472000454720005aa520005a8520,
  0x598720004587200059672000456720,
  0x45c7200059a7200055a7200045a720,
  0x5e2720004607200059e7200045e720,
  0x5a87200056872000566720005a4720,
  0x5949200055492000454920005aa720,
  0x458920005969200055692000456920,
  0x55a920004da9200045a92000598920,
  0x55e9200045e9200045c9200059a920,
  0x526920005e2920004609200059e920,
  0x5aa920005a89200056892000566920,
  0x566a2000598a2000458a2000456a20,
  0x566b20004dcb200045cb20005aaa20,
  0x460c20004dec200045ec20005aab20,
  0x59ed20004ded20005aac2000566c20,
  0x566d20005a0d20004e0d2000460d20,
  0x5aae2000566e2000460e20005aad20,
  0x5ab02000567020005aaf2000566f20,
  0x49462800454628005ab42000569320,
  0x498628004586280049662800456628,
  0x49c6280045c6280049a6280045a628,
  0x4a0628004606280049e6280045e628,
  0x5e662800566628005a4628005e2628,
  0x494828005aa628005e8628005a8628
]
private def tags0RL_1 : List Nat := [
  0x498828004588280049682800456828,
  0x49c8280045c828005da8280049a828,
  0x4a0828004608280049e8280045e828,
  0x568828005e682800566828005e2828,
  0x458a2800496a28005aa828005e8828,
  0x5e6a28005a4a28005e2a2800498a28,
  0x5e2b280049cb280045cb280049ab28,
  0x5e8b28005e6b2800566b28005a4b28,
  0x560c2800460c280049ec280045ec28,
  0x45ed2800566c28005a4c28005e2c28,
  0x4a0d2800460d280059ed280049ed28,
  0x5e6d2800566d28005a4d28005e2d28,
  0x4a0e2800460e280045ee28005e8d28,
  0x566e28005a4e28005e2e28005a0e28,
  0x566f28005a4f28005e2f28005e6e28,
  0x5a5028005e3028005a8f28005e6f28,
  0x5ab428005e93280056932800567028,
  0x458730004567300051473000454730,
  0x45c730005da7300051a7300045a730,
  0x51e7300045e730005dc7300059c730,
  0x5a073000460730005de7300059e730,
  0x56673000526730005a4730005e2730,
  0x5aa730005e8730005a873000568730,
  0x498a3000458a3000496a3000456a30,
  0x5dab300049ab30005e8a30005a4a30,
  0x45ec30005a4b300049cb300045cb30,
  0x45ed30005a4c30005a0c3000460c30,
  0x4a0d3000460d30005ded300049ed30,
  0x5e8d30005a8d30005a4d30005e0d30,
  0x5a0e3000460e300059ee300045ee30,
  0x5e8e30005a8e30005a4e30005e2e30,
  0x5e9030005a5030005e8f30005a4f30,
  0x456a38005ab430005e933000569330,
  0x5d8a3800558a3800458a38005d6a38,
  0x55ab38005e8a3800568a38005e2a38,
  0x460c380045ec3800568b38005e2b38,
  0x45ed38005e8c3800568c38005e2c38,
  0x568d38005e2d3800460d38005ded38,
  0x460e380059ee380045ee38005e8d38,
  0x5e2f3800568e38005e2e38005a0e38,
  0x569038005e3038005e8f3800568f38,
  0x496a40005ab438005e933800569338,
  0x566a40005d8a4000498a40005d6a40,
  0x5dcb400055cb400049ab40005e6a40,
  0x460c400055ec40005e6b4000566b40,
  0x49ed40005e6c4000566c40004a0c40,
  0x5e0d4000460d400059ed400055ed40,
  0x55ee400045ee40005e6d4000566d40,
  0x560e40004e0e40004a0e4000460e40,
  0x5e6f4000566f40005e6e4000566e40,
  0x5ab440005e9340005e704000567040,
  0x5d6a48004d6a4800496a4800456a48,
  0x5e2a4800598a4800498a4800458a48,
  0x49ab48005e8a4800568a48005e6a48,
  0x5e2b480059cb480045cb480059ab48,
  0x49ec480045ec4800568b48005e6b48,
  0x5e6c48005e2c48005a0c4800460c48,
  0x55ed480049ed480045ed4800568c48,
  0x4a0d4800460d48005ded480059ed48,
  0x5e2d48005a0d4800560d48004e0d48,
  0x4dee480045ee48005e8d48005e6d48,
  0x5a0e4800460e480059ee480055ee48,
  0x5e6f48005e2f4800568e48005e2e48,
  0x5e7048005e3048005e8f4800568f48,
  0x5e2b50005e93480056934800569048,
  0x5e6b5000566b5000526b50005a4b50,
  0x5aab50005e8b50005a8b5000568b50,
  0x566c5000526c50005a4c50005e2c50,
  0x5e8c50005a8c5000568c50005e6c50,
  0x5ab450005e935000569350005aac50,
  0x566d5800526d58005a4d58005e2d58,
  0x5aad58005e8d58005a8d58005e6d58,
  0x566e5800526e58005a4e58005e2e58,
  0x5e8e58005a8e5800568e58005e6e58,
  0x5ab458005e935800569358005aae58,
  0x566f6000526f60005a4f60005e2f60,
  0x5aaf60005e8f60005a8f60005e6f60,
  0x56706000527060005a5060005e3060,
  0x5e9060005a906000569060005e7060,
  0x5ab460005e936000569360005ab060
]
private def tags0RL_2 : List Nat := [
  0x566f6800526f68005a4f68005e2f68,
  0x5aaf68005e8f68005a8f68005e6f68,
  0x56706800527068005a5068005e3068,
  0x5e9068005a906800569068005e7068,
  0x5ab468005e936800569368005ab068,
  0x566f7000526f70005a4f70005e2f70,
  0x5e8f70005a8f7000568f70005e6f70,
  0x527070005a5070005e3070005aaf70,
  0x5a907000569070005e707000567070,
  0x5ab470005e937000569370005ab070,
  0x569380005ab478005e937800569378,
  0xb90620108906201005ab480005e9380,
  0xac462010a44620109c4620108946201,
  0xa9882010a188201099882010b446201,
  0xbd4a2010bd882010bd482010b988201,
  0xac4c2010a44c20109c4c2010bd8a201,
  0xaca22010a4a220109ca22010b44c201,
  0x99ca3010bd883010bd483010b4e2201,
  0xb9ca3010b1ca3010a9ca3010a1ca301,
  0xac4e3010a44e3010bd8a3010bd4a301,
  0x9ca23010bd8e3010bd4e3010b44e301,
  0x9a0c4010b4e23010aca23010a4a2301,
  0xba0c4010b20c4010aa0c4010a20c401,
  0xbd4c4010b4cc4010bc8c4010a48c401,
  0xbd504010b4d04010a4904010bd8c401,
  0xa24e50109a4e5010bd644010bd90401,
  0xa48e5010ba4e5010b24e5010aa4e501,
  0xbd8e5010bd4e5010b4ce5010bc8e501,
  0xb4d25010ac925010a49250109c92501,
  0x9a506010bd645010bd925010bd52501,
  0xba506010b2506010aa506010a250601,
  0xa4906010b4506010ac506010a450601,
  0xac526010a4526010b4d06010ac90601,
  0xbc926010ac9260109c926010b452601,
  0x9ca26010bd926010bd526010b4d2601,
  0xbd646010b4e26010aca26010a4a2601,
  0xaa507010a25070109a5070109250701,
  0xbc907010a4907010ba507010b250701,
  0x9c927010bd907010bd507010b4d0701,
  0xb4e27010b4d27010ac927010a492701,
  0xb4d28010a4928010b4528010bd64701,
  0xb4e28010a4a280109ca28010bd92801,
  0xaca29010a4a290109ca29010bd64801,
  0x7a88311072883110bd649010b4e2901,
  0x6b0831107ac8311062c831108288311,
  0x7a8a3110728a31106a8a31107308311,
  0x82ca31107aca311062ca3110828a311,
  0x83ca3110734a3110730a31106b0a311,
  0x8bd431108b9431108b5431107354311,
  0x8b5831108bd6311083d631108b16311,
  0x7a8c4110728c41106a8c41108b9a311,
  0x82cc41107acc411062cc4110828c411,
  0xa3944110a3544110730c41106b0c411,
  0xa3164110a4144110a3d4411083d4411,
  0xa3984110a3584110a4164110a3d6411,
  0x9b54511073545110a41e4110a39a411,
  0x83d45110a39451109b945110a354511,
  0xa41451109c145110a3d451109bd4511,
  0x9bd6511083d65110a31651109b16511,
  0x73585110a41651109c165110a3d6511,
  0x9b9a51109b985110a35851109b58511,
  0x73546110a41e51109c1e5110a39a511,
  0x8bd4611083d461109b5461108b54611,
  0x83d661109b1661109c1461109bd4611,
  0x735861109c1661109bd661108bd6611,
  0x9b9a61108b9a61109b9861109b58611,
  0xbb944190bb544190a45ea1109c1e611,
  0xbb984190bb584190bc144190bbd4419,
  0x7a8e5190728e5190bc1e4190bb9a419,
  0x82ce51907ace519062ce5190828e519,
  0xab54519073545190734e51906b0e519,
  0xabd4519083d45190b3945190ab94519,
  0xab165190b4145190ac145190b3d4519,
  0xac165190b3d65190abd65190b316519,
  0xab9a5190ab985190ab585190b416519,
  0xabd47190b3947190ab947190ac1e519,
  0xb3987190b4167190bc147190ac14719,
  0x6a906210ac5aa190bc1e7190bb98719,
  0x83d06210735062107310621082d0621,
  0xbb166210bc146210bb946210bb54621
]
private def tags0RL_3 : List Nat := [
  0xbb9a6210bb986210bb586210bc16621,
  0xa3948210a354821073548210bc1e621,
  0xbbd48210a3d4821083d48210bb94821,
  0x83d68210bb168210a3168210bc14821,
  0x73588210bc168210a4168210a3d6821,
  0xbc1e8210a39a8210bb988210a358821,
  0x7a927290729272906a927290bc9ac21,
  0x7ad2729062d272909a9272908292729,
  0x731272906b1272909ad2729082d2729,
  0x735472909bd2729083d272907352729,
  0xa3d472909bd472909b9472909b54729,
  0x9bd67290a31672909b1672909c14729,
  0x73587290a41672909c167290a3d6729,
  0x9b9a7290a39872909b987290a358729,
  0xa49e7290a41e72909c1e7290a39a729,
  0xab949290b3549290ab5492907354929,
  0xb3d49290abd4929083d49290b394929,
  0xb3169290ab169290b4149290ac14929,
  0xa4169290b3d69290abd6929083d6929,
  0xab58929073589290b4169290ac16929,
  0xab9a9290b3989290ab989290b358929,
  0x729283106a928310ac1e9290a41e929,
  0x7ad2831062d28310829283107a92831,
  0xb3548310ab5483107352831082d2831,
  0xb4148310ac148310b3d4831083d4831,
  0xb3588310b4168310ac168310b3d6831,
  0xab5493109b54931073549310b39a831,
  0x9bd4931083d49310ab9493109b94931,
  0xab169310ac1493109c149310abd4931,
  0x9c169310abd693109bd6931083d6931,
  0xab9a93109b9893109b5893107358931,
  0xbd60f310bda0b310bd60a3109c1e931,
  0x62d283907a928390729283906a92839,
  0xb3d2839083d28390735283907312839,
  0xb3948390b3548390ab548390a412839,
  0xac148390b3d48390a3d4839083d4839,
  0xac168390b3d68390b3168390b414839,
  0xab988390b358839073588390b416839,
  0x83d493909b949390b39a8390a39a839,
  0x9b9a93909b5893909c1693909bd6939,
  0xa354941073549410b4e0b3909c1e939,
  0xa3d4941083d49410a3949410b354941,
  0xa3169410b4149410a4149410b3d4941,
  0xb3d69410a3d6941083d69410b316941,
  0xa3989410a358941073589410a416941,
  0xb4e0a490bd9aa410a41e9410a39a941,
  0x521820004a1820003a1820a49cd49,
  0x4b9820006a182000621820005a182,
  0x64982000639820005b98200053982,
  0x6da0200064a020006e1820006d982,
  0x532820004b2820003b2820006e202,
  0x4ba820006b282000632820005b282,
  0x64a8200063a820005ba8200053a82,
  0x6db0200064b020006e2820006da82,
  0x5c382000543820004c3820006e302,
  0x5b90a0005390a0004b90a00064b82,
  0x5c10a0005410a0004c10a0006390a,
  0x6e10a0006d90a0006490a0006c10a,
  0x5328a0004b28a0004328a0003b28a,
  0x4ba8a0006b28a0006328a0005b28a,
  0x4c28a00063a8a0005ba8a00053a8a,
  0x64a8a0006c28a0005c28a0005428a,
  0x5430a0004c30a0006e28a0006da8a,
  0x6db0a00064b0a0006c30a0005c30a,
  0x5c38a0005438a0004c38a0006e30a,
  0x421920003a1920006dc0a00064b8a,
  0x621920005a192000521920004a192,
  0x5b992000539920004b9920006a192,
  0x5c192000541920004c19200063992,
  0x6e1920006d992000649920006c192,
  0x64a120006c212000542120004c212,
  0x543920004c3920006e2120006da12,
  0x43a1a0006dc1200064b920005c392,
  0x63a1a0005ba1a00053a1a0004ba1a,
  0x64a1a0006c21a0005421a0004c21a,
  0x5439a0004c39a0006e21a0006da1a,
  0x543a20006dc1a00064b9a0005c39a,
  0x4c32a0006dc2200064ba20005c3a2,
  0x64b2a0006c32a0005c32a0005432a,
  0x543aa0004c3aa0006e32a0006db2a
]
private def tags0RL_4 : List Nat := [
  0x4c3b20006dc2a00064baa0005c3aa,
  0xf0630006dc320005c3b2000543b2,
  0x3a0630004e0630002e0630002b063,
  0x6c163000721630005616300078063,
  0x13c000001240000011400074163,
  0x17c00000174000001640000014c,
  0xcec00000cd4000001a400000194,
  0xd4400000d2c00000d1400000cfc,
  0xff400000d8400000d7c00000d64,
  0x101c000010140000100400000ffc,
  0x1044000010340000102c00001024,
  0x10740000105c000010540000104c,
  0x11140000110c0000110400001084,
  0x113c000011340000112c00001124,
  0x11640000115c0000115400001144,
  0x118c00001184000011740000116c,
  0x12240000121c0000121400001194,
  0x12540000124c0000123c00001234,
  0x127c000012740000126c00001264,
  0x12a40000129c0000129400001284,
  0x1324000012d4000012c4000012ac,
  0x134c00001344000013340000132c,
  0x136c000013640000135c00001354,
  0x13a4000013940000138c00001374,
  0x13ec000013d4000013bc000013b4,
  0x14440000143c000013fc000013f4,
  0x146c000014640000145c00001454,
  0x14cc000014b40000149c00001484,
  0x150c00001504000014f4000014e4,
  0x168c00001684000016740000165c,
  0x176c000017640000169c00001694,
  0x179c00001794000017840000177c,
  0x15e000017ac
]
private def chunks0RL_0 : List Nat := [
  0x4eca7d454cca28001372965053324e00093523a57245936002bdc9a9340024d49b93895a4d000562abe89d16a2600157ab1a2745689800a2560a89d14a2600289582a2744c00512b04ac558800a2560957aaf00160a89512,
  0x552a62564c949f32951aa89313793ad00000a494a4f29e2002c0cef9e000277cf09e2a4a77800a292724dcff0009b1354c59c2002804ffa02aa662000afb30a6180098530e6226a984002bfcdf9c00026fce09c29fa6f800,
  0x61ac38e0ad500003c15b175a80016149a58760a8905b08c2c461342588002c12d45aab5868ac3001449612c35881c161000654cad9624214e0028958207429d5a83a000ab556498a020024d25791130aaa4c3af924a45502,
  0xa3f48290d22a4609c48800b05449612c312209d5a827000b0d6151214e0e996b0d57cc101e30400144e8c51961c0016100b04eb516a000934ac4aa9636c8554001c1386c3d868009254094230c00149136a759fcb580030c,
  0x14e0e84889100144ac12c365a2456ab050fcb5d5ab045661c95a2c061a20181abe076244002c258744ac10915aa29c1d3050fcb5d968d1150ad18187f608c10002c3a26abd58d12b04b085383aa2ec3a8d51b6454728ed1e,
  0x5b2bf57c83e214c55658272744fd94af729a29c0051258560957ab301603cce2cf642c507810a57442800582a24b096187e56aacc5483b5f20ac53b155960e89d13f5e629c00582a24acc0799c592ba58a15014e001612c3,
  0x592c517495012e002c12c3a24ac56aab30e0ad053ad70fcb0559071580c341f03b5f609c15ad412eca57eaea63e534062bc59261039000a241c8382c50e000161d12b04ac559ad5580c34402be61e1c43f2b514ebe014093,
  0x55e1c84bab40e0afd6b87f57c3495ab0d074101972fa20e0a5582f807a29c005821a63456b89700160a892c3584b5559870568b0053b0d5aeac83f2c161e1c97c82b050bec1d0ad12ec640580f63a1c800582a24acc06198,
  0x160957ad15a6c7c7800e56034c00582a2429c390975681c15fad70fec3d5f0d261a3457d03c5f02498999a5a6c7cf30d100160a890a70e425d5a07057eb5c3fb0f56a0b58a811334b2989ae82a034400582a24b0961891,
  0x91f17df1a4d4a25b64030e00155167d0aab2c14005299f6c10004af4ae9517ec9d49a9124fb0300123e57a4b5fa0012c1116aeba800532512a793accd5d2002aa556ab0b3c00525a4e6600005852b3342c00095725d2390a,
  0x56eb662fd0a000ac5578911e041d758dd1e00015cadc05917c00258222d599680058726842940672cb00049a9bf3452732b0014cab656fadb5b9950005853be7905b6440016105d5033be7905b63a00048ab14da744b2a23,
  0x8bf4541fb1301e04169894154be189197a380018131932f46c00507a573e696aaca5d3e28d0009df3cd40d1900144ac12cc5d6348562b26260a81eaf862465e8c000a256096e5155662b04b2f9a2c0015cc5f07ebe68a800,
  0x55f45c7799378a3bc002b1122558e4a147b4f680020b43a9acf946fa4000289ab1a2e6549cacca3e00048d24a648dcda9ac3508861c9ac00147643a5149127a8f00093537d27245943474002af12360a892b55ae41d6e2b9,
  0x5a200289ac3a2560a8bad15aa1c83f097582c3d5a2d00221c1902bf01a1fd592d000144e89582a2e1c84bad0568ad5688115a2001578915b8bf083907000abd588dd29ab706e80064cca013b26000ac4b09cf7e948400513,
  0x1e00007114e5dc538002c2a256084baca63c38805950a360a8a72b25dc348f32d22a000189ae82a054000512b04b4483870566c3d5fb0d0febe95902d0540f57fb121ba034071975df461741505b8001612c36160e82032e,
  0x62403406800b05449682b11e0b9483870566ac041abf56e6549c92a636b9878b215da0446f2bd6500016187c270ce590000586b085583a04e25591aff001492452fc000b40eb524aeec1654aef3ac002bb5755de001680f0,
  0x5822ac862dc5b8002892c3b04b555f30f0541f97c2d71a22a18b000a24b0ec107056641c06d1f5aaafce12be61e0a43f2f85ae3445400d00160a892d01e0ca1729070e0acc69083564afd5b82932a4a98db165cc3c41eb21,
  0x5ce1fc1eb02616bfe91000a5346a8d8005863c03f310386212852c625345c002d056263c9abdca2600161ac25f64301d3142a0540000f058c53c702cd91400078582587448382b312eb19582d557ec583f9c25ae1f96dafb,
  0x58405c0b8005840540a80058526809012000b080580b0003c2895825601c559ab712e2095a52320f488153261bab316680e1c0c496c03c07a705852d800147ce130fa4600078582a24ac038ab310441c153261bab30072c8,
  0x584144288005841342680058412c258005841242480058526823046000b0a4d0430860024d2c2082104002c206e0dc002c20680d0002c20600c0002c29340b81700058408c11800584080100005840740e8005840640c800,
  0xfc1f8002c30f81f0002c30f41e8002c30f01e0002c30ec1d8002c30ea1d4002c30e81d0002c39341cc398005841b0360005841a034000584190320005841843080058416c2d80058415c2b80058414c2980058414829000,
  0x16600161c9a1622c4002c39342bc57800587268570ae000b0c528a5000b0c510a2000b0c4d09a000b0e4d0981300016188f11e0016188e11c0016188c1180016188a114001618881100016188610c00161c9a10a214002c3,
  0x55eac46b0d6000abd588d41a8001618ce19c001618cc198001618c9192001618c718e001618c518a001618c2184001618c1182001618c0180001618bd17a001618ba174001618b9172001618b716e001618b516a001618b3,
  0x1223e47c80055e2447b0f6000abd680ed1da00157ad01d83b0002af5a03a47480055eb40738e7000abd680e51ca00157ad01c638c002af5623706e00055eac46d8db000abd588da1b400157ab11b2364002af56235c6b800,
  0x25a0024d12c2580015892b256001579222440015791d23a001579182300015791622c001579122240015790e21c0015790d21a0015789120c418002af12240c8180055e24481102000abc488fe1fc001578911f83f0002af,
  0x2ac001589542a80024d1532a60015894d29a0015894b296001589492920015894728e00158943286001589412820024d140280001589392720015893726e0015893526a00158933266001589312620015892f25e0015892d,
  0x30e0016818530a0015897f2fe0015897a2f4001589762ec001589732e6001589722e40015896d2da0015896b2d6001589682d0001589652ca001589632c6001589612c20015895c2b80015895a2b40024d1572ae00158956,
  0x3a2001681d03a0001681cf39e001681cd39a001681c9392001681c638c001681c43880024d1a13420024d1a03400024d19e33c0016819532a001681933260016818f31e0016818c318001681893120016818831000168187,
  0x43800048a1a43400048a144280024d21242400048a114220024d20e41c00048a0d41a0024d1ea3d40024d1e83d0001681e33c6001681e03c0001681de3bc001681dc3b8001681da3b4001681d73ae001681d43a8001681d1,
  0x160a892b255e000782b049c0024d24e48a0024d24547e00048a3f12200048a3b47600048a3947200048a3746e00048a3346600048a3046000048a2b45600048a2644c00048a2344600048a2144200048a1f43e00048a1c,
  0x58e000782de58c002c12d758a000782c7582000782c6580002892c557e002892c157c002892c0576002892bf574002892be572000782bb56a000782ba568000782b9566002c151256aac800582a24ad158800b0544959ab0,
  0x702d24005126f8d20005126f2d1c00512b04d25a2800a25609a434400144ac13476860028958268ad0800512b04d1173000a25609a1ae500144ac13425c8000782e65c2000782e55c0000782e45bc000782e15ae000782e0,
  0x782ef8000f0780ef4000f077eedc000f077ce48000f077ae440058276ee40000f0724e3c000f0722e38000f0720e34000f071ee30000f071ce2c000f071ae28000f0718e1c000f0716e0400512714df00051270ede400512,
  0x5860016830e58400161ac20740e80049aaf8f58000f07b2f4c000f07b0f3c000f07acf34000f07a6f30000f079ef24000f079af14000f0798f10000f0792f0c000f078af08000f0788f04000f0786f00000f0784efc000f0,
  0x626041660dd29ec9a2f80007c0fd85c9a000abc4bac05a01fe91ab620e382452cd64c3762f8005621c1602ba56f47c952d75a0001685211e0000780ef1de001683da7b4000785167b2000785157b00007850a61c0007845f,
  0x5601fd8712a5821fa8a9295c74580002712ac028a800a14b3127097100ac1880100fcb2567184a2400166af7100c403f13a59d4280045f0fcb568f907a2ec415b084276b346e94f64c4ec002bf49d17d58072a3e41d61c9a,
  0xa42c4d6483e1c2b386e98364cbd049908152c397d1c32100007093d61c384002b249c04007ad3a4200160ab249cb568fb10386c38952c012eac038ac356cbe58003e21009d8a8f459237c70af41be001930dda24ac560070,
  0x298ce6910005f04204bac01beb052702a56d229738f259438965af432c0e88631e3860004bab10e0b056012a56eac96293d596b38cb01127c60c839516262a17a03a218c78a8800582ac962a4e5601c838071a3eac55b2c3,
  0x5b43c693a0c06a0015c12a61d494789965ba0d40003506940c1b034001494382b01e949d5d0833849398b52700147c9c99512cbad898aca4e000cd0f456e3d00000d04e8318ba0c000ac44b87232ac847a99c5714940008f,
  0x58accca8815d6be0550360000b18983e07ebd81600006a668382b157625d6493d06cc4292939016afd5e87106a0001a99a0e0ac44bac927a1f8cb2c556549561d1c626c281f0a95ecbd0c18360000d4380f456e4a970ac7,
  0x9312655706f250d78cb0009df20d4114d000508a0cc21e200277c835140d8002c55960d878ab20e00d407ab1a4a25c401072102501632629a0d40024e56634a92ab00e03c4002cb564b15608d25601c96a00f5c02519314d,
  0x5b600159d25272af15a1951ea38978527000ace92995642c6013ae0650c6c7aab463000159a4e0e425c41ab15741c2928009bf389372dd0014ca922b891ea054ac7f5b40029928953d1fd5c0005f84aa62305924aaca6ae9,
  0x416c4c1f03b5e80ec002b3a4a4e4caaeb49cb9d640aa59000159d2532ac8693ab5272bb58c2b112eac15e2b449cbc0c22c91e6b6c1382b2a4c456c83a3846658fb015f44249d2df1e60016db156324e89f83a128c1d628ad,
  0x12eac0c22c901803d8931f0500e81f2f264609d702db05000159d25272655782bd0163cc002b112eace929395786559083b5e03ccc21e55920ec002b3a4a65590d2756ac61588975604e55e2b43ceb5164982308b20792e3,
  0x32a4e57580c0e0ac069083158b157c89512cca0060005674949c9955d693958ab457825d5803b1e6610712c956a03c062c81c00a05524358a6081382b2a4be4e12df27e1f98080c000b80c11820006118aadb074bc8c1000,
  0xa460340000c59803838ab012eb3558907054c481e83c614cb81d2fb5ec4fc140000181c5580d258a0344188220eb5d7d82a12cc0989d1838279963b122180f58500d000ac04bab156ebe44b2e001a4a96f00d00093959d25,
  0x624c4e8c1e60500003f0826000a00000c0e2ac0068281a42b162aeb1560397db255ec1f8152d5624655213105ea4fc068000181c558097562b0166828a3eb556e2ba5c148c7107e59c0a00000c0e20341451f5aaae86887e,
  0x1ab05670e201a0000607101a0a015ab012eb016c08225548d6b80d000ac04bac05a0adc952c1a2a1f81580001a03038ab01a4b144a828106ae97c995158bac140000181c55800d04e34962895050bfc8382a6160f4563d9,
  0x91e3cc00544a8c3800006808cac04bab1078f584b03c00065a4912612c000172d5986106bf3490e8679a188e1450641e0005f92a5eb4c3afc0ec005244da9d64782b000034061071ba0a99302800003038ab012e0a1602cd,
  0x3bd2624cbdb8844a06a20178a608002b012eac64429d55019c9248d9e8dd55297328f265e19e3122351ee95200025e922da9dea0a7947e90ca5949d4ba9351c700f3910a75544958f88ecf00b2886ec04710c0014914f295,
  0x27cb542384837a4301e152218000a93052a40027000c0e2ac04bab10d025ac04f05052729b9522a4000a9532a674d4a900090d1f80680c0e33c8b805d52665abd1529535e577952000548c11520014d29b196000a791c976,
  0x910a75545039ccc74da3793ce002620f39112254e924a068ecf017a886f70ff8d47865480000c0e2ac01451f57548c412b214eb14688a81a602c4bac05823d56900e6380b9739c262cac57c02965209d92b0d5fc04c2300d,
  0x58234c7aad201a79d5a29d9cf3c5444e69e4a9e9e1e70013116d4ef32d4de9250391a8ecf017a3ff2655729f54b3e673a9b9e33995a0002fe78c48be63fe000060715600a28fabaa46209594c45b53bccb5370c8b54dd47f,
  0x56402d761c262cac57c029652c356a996a6e79e44ce89ec16cd92a72f2199bcce631c1e278b4511507c3992c726638004c45b53bccb537a714e8060715600a28faba384c5a9188214e25d58ac51a22a17c02965209d92ac0,
  0x6380b8e1316562be014b2904ec9586afe0264a82300d08e120864c45b53bcc70f32a522244c82906aa0339249e24842db5d218002622da9de03038ab005147d5d523104b14688a812eb01608a71a63d56900e5ce0349f19a,
  0xde4a0a93d61a930de28412a652db586a31d1f552c898fc3cd454f69f0a84c7000988b6948c7e9e4a95464889f03cd4fcf531c002414835225480000c0e2ac01451f57548c412b214eb14688a81a602c4bac05823d56900e,
  0x3fead40049691d4a4cc50256b49a942b500121542c828faad152924a0f234bf9e3122a62283dd9ca350c1201786ad400489304a667b2b4001490cc19800011a4b48e01a03038ab012eac6625245b48ecf017a9df010ffc98,
  0x9df25a4702764b4911d9e02f466234c043ff4a4fc12c9306fd450368ef196790d44584014628587aee0d69000013be4b48e01a03038ab012eac642c7d56aa2a3f4f254aaa033a9f2e017549a859313d1bad022e54911d9e0,
  0x64a0b8c704692d238072e701b3bd5acf1200c16814937ad30d5e05b364a2948a5a24341e46cb35095fa700433f1418bf9e3122f74fc00004eac0961541a8ee0fc08a28b1a59eb7244e8803a8be8747e0004869e4a155e000,
  0x1625d602c11eab480731c05c7098b2b15f00a59482764a0349f19a5d8c357f2fa0261196a847090432474963f14c96d305a0524eb5ab5952ba55a1829312215290c00159eb4ab500003038ab012eb28712b15f00a594827,
  0x3812325637748c1ba2f21e4311520b9ee57a0003992c804e84512b4000ac04bab10de4a1573772965fde29f8000c15580975635ad5aca95d32603792855cf15bb94b304000060715600a28fabaa46209590a758a344540d3,
  0x1229d55a2bd3e8860e021e44e3e60b9ee1f20004882801a7fe1799243c000511044411107c89a6663e40000c0e32325637748c1ba2f0f94388790c4a795105c8d1ee7928600000c0e2ac04bab10507097c0295f40349f423,
  0x554f58719c6986104c14ef5786c94525aa532cce20f9a4d4a07c800926f5a6180c0e20341413e56523962ab015003973c96a045f4352aa3053bd5e25a9675fa7028a60b3104baca1c4ac4e12f8052be9949f8a0f234bf9e3,
  0xc1654d4a5df522bbd791c15e87000060b3108600c0e2ac01451f57548c412b214eb14688a81a602c4bac05823d56900e6380b9739c262cac57c02965209d9280d27c6697630d5fc04c232d508e12247496a0524cbe86a,
  0x3f14ca99d353f00024347e0d0ca413b2501a03038cf232c5c02ea933dc8624429e47277a4c12878a7d100c5888a89665372536588fc1f8000a954ec8d43000192c99122a7a35c88402491e19ee0012653aa8d9512fd2e982,
  0x21803038ab005147d5d523104ac853ac51a22a06980b12eb01608f55a40398e02e5ce0349f19a5d8c35589c25f00a57f2fa62cca4098465aa11c244c460a3e4341bd12c0f0719c69c010ec04f05052729bd4b1c07e01e000,
  0x1c40349f19a5d8c357f2fa08cb547cc8e92c6391d9e02f4400ffc7d930a947c8005b53bc060715600a28faba384c584bab1a46209628d1150be014b2904ec357f0a7582b007c9963cf4dd4b0f9001490799ee9108607c800,
  0x5f00a594ab261ab5406c898fc3cc2d9b232d3da9baa72f219a733799e21e1a288a83e1cc9639e2000016d5240181c558028a3eaea9188256429d628d115034c05897580b047aad201cc70171c262cac57c02965209d92aca,
  0x8e1216051f57548ce113e104b15592c11a229c2312a150be0698131ea02ccd2d2594bb0070e25ce4301e2da2003e471c828f520e7885e2423ce442a80ce491ae813000b6a7780c0e2ac0142ba384c584bab1104b14688a8,
  0x560041758aa5f0c48cb8f9000abc838941a4ac16183c0e0ac55fbd85f2bac1f49a020bd9649845eebd49d0a9600c90138470003483913920e3744a32607800006071560034140131064e55d0130000a00680c0e2ac04bab1,
  0x12838960ad71042a8002ce5e82ac4a0000200fd89881000abc1e2b308e11c0003c1a4ac0382b10e4204caaeb154be04a0935bcca58d0275c0c6c7a83c000abc1e0d2560afc83ac312811c7cac9058c4c9ec9a08e0001e0d2,
  0x5620b04b8a9592bd4c208100041d058475989395faaf1541c0082b162726a891c356d45c5500020e82c23aaf56025d602cd154ad83fad056ebe4952c12761f84a31027e2a8002b012eb3560107416b32451295ceadcf3313,
  0x57eabd89af93cc1fc69082624bb95b3021ea42416b1405a00023acc20e9395faaf4162a840ab012e2a158ac059ac4d7c9e60fead884c8a1a4389672ee1043d58a15005a2a8002c15ae2086900008eb31272bf55e1c008081,
  0x5982a816ab05860404082c626b257c49a3094280800015411d57897580b344a2ce05a2547cad06041fc1680008eabe8bd1656c3e4000e2582b5c9f87e6202500004755eb389d82d1502501680008eb389d897580ac4552cc,
  0x55e0b15b51758270c840df1c22a09d3135f2bc8cd03a62a0b0000101ba41d9320b64e09c23abf55e0b04b87f562b016caf91284a9652c10222ad8a82c00011d57ab00e0ac4403100fcb06908e15920b00010708e9395faaf,
  0xc16548aa56b5ac5500060b2a6bcaef15400262070926258340960012624caa512a0024c499522204002da9de16e7892105b220799969cd3d553d389cb4f29d0800001c154067248d741680002037483b26416c9c13847,
  0x14eae5760a81a602c6880058a0f29199b334b4c860001842f59e900000be98a1991f200083a0b050afd57ab312e24d583d8a380fd8980f62a2b57d3143320fc001395aa1c8688970fcac587870384ae8708002da8c1fe8df,
  0x5e24212124365c0f00003c0500b0080dd20ec9905b2704ebec1d047564c4d79521308ac179897080ac48400020e0a0080dd64c82d872f9216344002c50783468f87257425c382b1078001592c507948ce110ca3e4f4840d1,
  0x32a001653aa732730c7000aa83f0738d7438735ef98400131259a822f2000952942420b49f8000c85ddb813d000d119e8d72520006d0ec204f908580054c81491bc82100001e1070500406e82c08ec9a2fa0b64e09d7d83a,
  0x1e4c557703a1c45dd798f50015524fa1e00011d588703dd47c838101bac990594f560b0157b0e5a0be49502c150b057a0ab3f0001582af574ae43f9ee0009553a27d91a79c0052452aa7a579cc0013b29e1970008fd2d47e
]
private def chunks0RL_1 : List Nat := [
  0x1ba41d9320b64e09ca7abf55ec55772cb3ccac03803e562c4d7c89315a3e4f300020e0a0080dd64c82c23897156b49899e63cc0001401020e3759314f57e2a17a03a156c796580b484000140101ba41d9320b64e09ca78f5,
  0x2037483b26416c9c1384757eaccf300f56025cfc2c01a42a58995033403c0000f56025d5882802041c6eb2629eafd578a8484bd0200a9000798838280203759320b29eafd5787001eac58989307cc517a0a901e00014010,
  0x266fd0548000500406e90764c82d938275f6b5c6884757eabd59870934ac589893a423e4568930000a0080dd20ec9905b2704e11d5faaf56603c162fb15225c49ab062926856b13a4203c0000f05011d652c01282a400028,
  0x40c542101327fa85079d7a154a784a9ca4acfa8a80003720a0080dd20ec9905b2729e4cc0908566ed883c2574ad52c798951c0a78a80009b538d4027e9b136549a058ea344001070500406eb26416abd028a08ea2b40018c,
  0xe0ae8f71bc0506f0004a695097521000050afc4982c0fcb2c1a80b06a0026547c4a47980047e37241c140101bac990594f08ec9c1383f58003cfc2af5621c15807f56c3c973a43626afc08aee27463099a3955019e3e475,
  0x5009f8e94e29b0fd8b29c10005b5181d77ca6e40007006aac68f8970e40d4002d537241c140101ba03d88326416c9c139c15601c049ab1058210ce2cb1080015faaf12eac4fc0113826658ab130742a1831c10001c84bab1,
  0xf14de74ab9000850ab1c97b6ad00020b4ae7b50ac6656600023897580abcfc07f56c3c97390957eac408aee54e1e4e09d39b138d228532cd1f95441275627264b73a781929bd3ba727040027f3a6fd8b2cdf9c4598e9800,
  0x382ae5599d340cae40004706aac0f751f02003c838dd64c53c4b9f81a4b015fab1022abc3fab61e4bb87120b5ce2a18990964e09d8a83a5e6704162d149d361404d79c65992285390cad24ea575671f00fa06524dcc5f33e,
  0x67c36498875138efdf211a1cf5525021e9c2b1c00537a714e961800a78a4a79d37a714e95e80008e0d4f751f56025cfc0d258003d5fab1022040838dd64c53d5787f56c3c9770e25ce42505b2704ec541d2f3150c4c162d1,
  0x5920006c93177eb200004706a7ba8fab012e7e0692c001eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e9798a86260b168a4e994acea081f40caf664d404a34fa6c2c39e7356749d82cc14c3c3f8,
  0x5e659829b3e0ea272092502331f56413d7f00196600099211c1a9eea3eac04b9f81a4b0007abf562044081071bac98a7aaf0fead8792ee1c4b9c84a0b64e09d8a83a5e73ce6ace92cc14c3233e0ea272091195904f5fc006,
  0x1c442505b2704ec541d2f39929466c2c9a6e191664e34a11f60012c59c4c4a2c20592001ba3f800cb38002bf0c9324238353dd47d580973f03496000f562044081071bac98a7aaf0fead8792ee1c4b9c84a0b64e09d8a83a,
  0x8fd2195a48393b4cd2b9ed42b4d55cac754e1e5542c9a78af561cf32407f5e3c6422027a0012c8404c4c4b9a572000238353dd47c081071bac98a7ab012eb0007aaf3f01fd5b0f25cf2195fab1022bb8162d142a7b63f0d2,
  0x49d001ce8f80e62144cbc76c4fa80f9cb78c3cebd0aa36ea78913b758e0002388406a7ba8fab012e7e0692c001eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e9798a86263e4162d14724a8c6133,
  0x9a6d283b01e000a48952b012eac52c11178ed4c42806736f944f2c900011c420353dd47c07abf56025d5881102041c6eb2629eb01579f80fead8792ee1a438973909416c9c13b15074bccab846058b451c8a86264a8c6133,
  0x562044081071bac98a7ac055e7e03fab61e4bb8690e25ce42505b2704ec541d2f32ae11854313332630998b26c4fa8e58f30766dd4f43e0c4a31bf2cc00133122a9262aac04bab166ee4dcd81e13d169fe8061f0d4d29986,
  0x64c53d602af0fead8792ee1a438973909416c9c13b15074bcd5c95708c2a1898f9058b451c92a3184cd491203fab2563aa89989167001e10ab31e38f87b638e40d33a6ab0ce0cd33820004207308e0d4f751f01eafd58097,
  0x88c279c09eb391158e40009951f0e9a539b074c004f3586b25662ce657361119653a2f916700048b37d2acd7446594e8be459c00242c82568b3000533a6ab24000471080d5580973f01e69e1eea3e03d5fab1022040838dd,
  0x6aac04b9f83dc4ccc651f02041c6eb2629eb0007aaf0fead8792bf5620457720b5ce2a1898d21c44259382762a0e979ab9058b451cd3c59ca48e98791f27f49015708c4a9274cc9b0aa163a58222f1da988500ccddc981f,
  0x1eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e9798a86263e4162d14724a8c6133a78b39491203fa74ce09c848b37cf5ce39aaa008d1327aaefcfb18825efd8e0800446594e8be43d600023884,
  0x11c1a9eea3e03d5fab012eac40881020e3759314f580abcfc07f56c3c9770d21c4b9c84a0b64e09d8a83a5e655c234d848b38e6a8562349569b8640f0cdc5809966b000920b0000ae42388406a7ba8fab012e7e0692c0,
  0x50136a700849846991fcc54ca7301dcb336ea78f3c3f390002aa4c2a3a704002b957e11c4203556025d589eea3e03c0881020e3759314f580abcfc07f56c3c97702c5a28e4c61333833ca64cec8f6b24581eb4a2c14798b0,
  0x47f30e633d6498982411d3001296b09d3000afc2388406aac04bab13dd47c0781102041c6eb2629eb01579f80fead8792ee058b451c98c266ae4582a73827ae6c2459c6a012acca39155530d5739956678acc16000153a45,
  0xfead8792ee1a438973909416c9c13b15074bccab84651140e56d2a0d05ed4652c6cb4b96380098a995359799672c679aab50d2c92e4c98f691d2449553932a3e24f572000e0d554c355ce6559ab7572aed5fac074d22ca8,
  0x20e3759314f580abcfc07f56c3c9770d21c4b9c84a0b64e09d8a83a5e655c230a86263e4951215241792e1fd6a63e163c9b0d860148b6780a8bc53463658b50000473dd47c07abf56025d5881102041c6eb2629eb01579f8,
  0x2dc16d619c759314a4081711051061b3d02e000952b012eac490a920bcd4d6a00057eac04bab108e7ba8f80f022040838dd64c53d602af3f01fd5b0f25dc0b168ad49e6b3161ac9598000239eea3e03d5fab012eac408810,
  0x26693922ca83e49955c9981e6a555a2488f6d89f553c03e72ce2817a48b314f5299f605c0024557e118239eea3eac04b9f81a4b0007ab1022040838dd64c53d5787f56c3c9770e25ce42505b2704ec541d2f3222b5279cd7,
  0x4cac123dbea5154f0e5c9b598a0888d035561ac9335602e000581d39848fe628471080d4f751f01eafd58097562044081071bac98a7ac055e7e03fab61e4bb8690e25ce42505b2704ec541d2f32ae118162d14722a18998c,
  0x2c02388406a7ba8fab012e7e0692c001eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e97982c5a28e45431325463099a4e08c55ce9cc247f3140bcd52dc16cbcb5fa4866079a9539807d4f248,
  0x2543cebd0aa53d26647ad8a0f261452563d8442799215247f5e3ad900131148aae9e721541256a05231552d80008e643c9d7acad2618f3af42a94f49938f41d52a919973cd3ea5a9505e530ad4000a294fcefa76b269c9c7,
  0x52ac116e000504a1a6251a330b6c002d9452a2a4728298873130a489853152d229000bf0dbad94ae3881d2f325421277cf3242a48febc78c844115adb91ca2114c9252a6d681c2f2f64b201a2900060148c058664b16d800,
  0x1095e8551b753d41d6cc8e926ad247ad85b200182cc45053be79ce9ad6a2148ab59852c8d326087eae56c8004724250592a3184ce9e2d45b2ad12b9ed42abf14f2295b931249c91504aad434f3924484fe91078eb5000198,
  0x56025cfc0d258003d5fab1022040838dd64c53d5787f56c3c9770e25ce42505b2704ec541d2f3150c4c7c82c49d23836180522e0dc04ad0420221144f0e64b001339a4433c5346a5bc0016cd245b8a796c8008f68e4c6133,
  0x1eafd58097562044838dd64c53d602af3f01fd5b0f25dc0b1688b05b31ed73d243303cd4a9cc36a6dd4f2573da85530a4898531426a5a9e73a5301a65bca2281cfda541a296382a5d4bd565309194c56f00008e0d4f751f,
  0x64e09d8a8d23184cd6a4c98f6b656f305af42a94f2df91d24e8128a7acad2784f39ab30e47881b00a52bf2aa4ac94259cb18f8981344a710200182cc45053be79cd5ad6a21372b59649815cca85be0002388406a7ba8f810,
  0x5a28e5738a83184cc0b88140ca9d6a0f3568ace4e8170008e6bd2df15524e8129e568a6647ad400005c580471080d5580973f0b015787f56c7ba8f81020e3759314f01e3c9739094162a1898f9332afd588115dc0b168a39,
  0x6aac04bab13dd47c0781102041c6eb2629eb01579f80fead8792ee058b451c98c26605cf5d5460a704799cc56927528a4893c05c000b057e11c4203556025d589eea3e03c0881020e3759314f580abcfc07f56c3c97702c,
  0x562044081071bac98a7aaf0fead8792ee1c4b9c84a0b64e09d8a83a5e62a1898f93320b168a393184ce4ea513da855244c593c134aea232caf91b480482420664a298fd20d542c98f8af45800040ca9d59881000afc23884,
  0x8f91d0268b74bc07d034846c4af421ac96853445e8b000137e612bf9c5278299664d69964fd1e992dcd4006794132d2e2d90009452449e5a80029229e52a3cd819cc4c3308cc30408e2101a9eea3eac04b9f81a4b0007abf,
  0x448000e62619854914f2951e611c420353dd47c07abf56025d5881102eb4cfc0d2580040838dd64c53d5787f56c3c9770e25ce42505b2704ec541d2f3058b451c8a8266939818b049a55a6fad45b29fcfba2443c9ad344c5,
  0x4ee9ca562d900137e610473dd47d580973f03496000f57eac40881020e3759314f55e1fd5b0f25dc38973909416c9c13b15074bcc2695d16e891a10430a4deda68511b940d9e06b19d2396c8009be2f45f4d843c979344ca,
  0x416920f926b43a99643ae09c69f8fb46c5c00023dbe47b6afc088f25dc3897390904ec541d2f325411d271448d91153f01f9aed89490018005989002d9b017970000a488850fc2f5bc0026fad99433153b2484d723a4bc9f,
  0x7b661471cc2a48348712e721282d9382762a0e9798a86263e4952d938cb79f212f1aeb82629f02cd3612d4ef590ff515a2685e7c00004d416ac04bab19c73553f1f632a96a22a629b07c26d0564d0d62360fb3e0000792e7,
  0x5e62a1898f9332938b31449b11140fa069933729e1c791cb66532486c525c0900184900104a9d8808180025a4c53be9dac9a72b64001ee57eac04bab108f47c0781102041c6eb2629eb01579f80fead8792ee058b450a156,
  0xa06e0035ad900011c420353dc6315fab012eac68f80f022040838dd64c53d602af3f01fd5b0f25dc0b168a392663cd0a1567b6718dad2436e6156f3e402eb4d4a9cc53c661822611607c2610d21c4b9c84a0b64e09d8a83a,
  0x8f727d404d7940970f800098538e6aad998a968cacd84c4a026ccda54eb640004706a7ba8f80f57eac04bab1022040838dd64c53d602af3f01fd5b0f25dc0b105b2704e920f926590f3654f9a64c4192474276c4a5811841,
  0x4520024ed3c4531fa41a62592b0e9cd3b40c000581cc4c34914f19852ac102388406a7b8db9b51e747c07abf56025d5881102eb4c081071bac98a7ac055e7e03fab61e4bb8162d1472630999563e0b65034e293c92135a65,
  0x44817c002b012eac42905f7004b028d030d6086110510004bc6bbbf590625fc2c8000ac04bab1086149a9b80220146005030be1ac10b378441cc2f800560ce84e0be7c8d6c738be00014cb30bd674b64004e9a6e96964c83,
  0x21282d9382762a0e9798a86263e4cc82c5a28e49518c267490cc0f352a730da9b753cc1130cc21607c24ea573da8552408198a134ae8b740d3251487834c98a3f1959df3ce6a9210bca502885f590891a1051000ac05f33a,
  0x9c7355405379b4b2553a67907365eb57e160159ac4b222a17c002744e14085800016e9696fcf391c98148d077503382f80008e2101a9eea3e03d5fab012eac4088175a67e0692c002041c6eb2629eabc3fab61e4bb8712e7,
  0x4b53cd48d070d8338c033c0be0005b95d09b1fa4326249a2c0580000d05ec6633b17c002434d85b338e6a856a6ece96489d906f90ab21438cf6c580002ba136bd0aa53cc147112a56025d589651ae58c2fc7e9b0988b34e0,
  0x12eac55592696338535cc0982ab89406f6bc890003059892764994dad6ad6629f055724658a4640c0025949248e7c0000aa60b31261cc27acbbe49d7829a2c00057a154a7982cc4472ac04bab109a5745b85f17d23a498b0,
  0x7a4d6904841006b215ca65099218ab2486c4b800004706a7ba8fab012e7e0692c001eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e9798a86272bddf2aa0e84b9c4b97320b20004c59881a0952b0,
  0x1bac98a7aaf0fead8792ee1c4b9c84a0b64e09d8a83a5e65ec342e0a0e338c03ad5c000270cb198a11c1aab012e7e1602af0fead8f751f02041c6eb2629e03c792e721282c543131f27c48a2061a44a958a4e57eab89406f,
  0xafd5e2704ef4dca0a6c48649ab800020660b310238353dd47d580973f0349602bf98a892594e1962b824ccc149a9215ca659b121d3727252ca6e6d2e0000afc2383556025d601eea3e7e0692249653106600f56204408107,
  0xa052cd77a6134b5fabc4af9c13bd552995c6a2a8392877c434804a844659526be45b0edce312c7d41440005b2dc598299002000023f48649a5590a4d84ed41d572a54fb2b24640094e9257180040cf58580aa60b311702ef,
  0x2ca4bc6bbbf5c6000b705b184cd97000008e2101a9eea3e03d5fab012eac4088175a67e0692c002041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e97982c5a28e4c61330a2c16bd0aa36ea785805f40cf597048e,
  0x2d23012c394670e80042f00008e46c9315d6f6d0a0f39895ad5acb30d05ec663385da000078975620446e90764c82d9382762ab8277cf32421794a2e3262badc98790f13a9718001c6615a52eb000cd84fbfd7ca844c4c0f,
  0x6a92cc911124c2695df11200011c420353dd47d580973f03496000f57eac40881020e3759314f55e1fd5b0f25dc38973909416c9c13b15074bcc990175a61445895708c0b168a3925463099aeb7b63e10a3811e630e62353,
  0x20e3759314f1e4bb8690e25ce42505b2704ec541d2f32ae118162d14724a8c61337b6e4c7c2140f21e079c8f90b52e622581c05a4893381994095511b65a46c000471080d4f71b798947d580973f03496012a49cafc30068,
  0x23638cc29c65e505e161ec23c9366c4d74aabb4000f391f312bd1691546dddb8dc20c47a0148b478478001c1422851f24852cb3626ba555e40002388406aac1578973f01fd5b2c02407ba8f80f57eac4088175a614458810,
  0x2cb32a6c2531520015f88408e0d5581eea3e4ccc60973f0b00080d201eac4089071bac98a7aaf0fead8792ee058b451c8e25ce42505b2704ec541d2f302eb4c288462ae70458ae3150c4c7c9995db3be79145264bc07f920,
  0xa6f3ce751d82880026c3bf48a1da6aaf00007050880f5e4f90ec16525e35e753bf0ecbac000dd20ec9905b2730a71975bb77c91143b1182ca511e99440007057398c266ac1febdb13c38ce34f21fcbacc48777f02a5a9aa7,
  0x5dad7d9b01f1523e10a0f3af42a8db9443b0614e33b75e4474904f2152000543937d01e4750e99e73c8450c313d1d4ec00036e850e0a1166c41c6eb264162a18980f3184cca23937d01e43c2eb1ce6217816581e27a792c9,
  0x5e43fc000fe9e43fc7f0002403aa793e51fc3a8002bf10811c1aab03dd47c9998c12e7e1600101a403d5881120e3759314f55e1fd5b0f25dc0b168a391c4b9c84a0b64e09d8a83a5e605d6985108c55ce08b15c63789524e,
  0xa3e040838dd64c53d6000f1e4b9d5f933318349588115dc0b168a391c442505b2704ec541d2f302eb4c288462ae70458ae31fc2a1898f93323fc6ccef9e451499120236bc87198585905cf611e49b3626ba551fe000753fd,
  0xa27047f9c657e210238355607ba8f93331825cfc2c002034807ab102241c6eb2629eabc3fab61e4bb8162d147238973909416c9c13b15074bcc0bad308c55c58ae31b33be7911b1b20002388406aac1578973f01fd5b1ee,
  0x31825cfc2c002034807ab102241c6eb2629eabc3fab61e4bb8162d147238973909416c9c13b15074bcc0bad30a2118ab9c1162b8c543131f23f87f9c67b6e4d088790f0364754147cb03e798e92ca066794d81a291468800,
  0x2ae0b1688d91c66147f3817223a84f4ef7ca6246c8003829350a4d87fa9144f4e3736a003c8789b43f8003817221d87500012e7e15884755ef6dc9be81f08503c80670321461a588f8364000a957e210238355607ba8f933,
  0xa2118ab9c1162b8c6ccf21d5490799b536e851febdb456898c2c2f1b20026256b56b2cc3417b198ce07500008e0d4f751f01eafd58097562044081071bac98a7ac055e7e03fab61e4bb8690e25ce42505b2704ec541d2f3,
  0x38d38271cd5afc469401c828a4c9dfbb825e7b5f23f68f6274fb38c7aa30c4e80057e210238355607ba8f93331825cfc2c002034807ab102241c6eb2629eabc3fab61e4bb8162d147238973909416c9c13b15074bcc0bad3,
  0x1f038ded89d000afc4204706aac0f751f2666304b9f85800406900f562044838dd64c53d5787f56c3c97702c5a28e4712e721282d9382762a0e9798175a6144231573822c571bd69862a1898f92549350a4d87b691471985,
  0x5561ac9335e1520002388406a7ba8f80f57eac04bab102205d69851162704081071bac98a7ac055e7e03fab61e4bb8690e25ce42505b2704ec541d2f32ae118162d1472630998a91a23644e8f39883aa779690aece060381,
  0x5620440bad30a22c4e081020e3759314f580abcfc07f56c3c9770d21c4b9c84a0b64e09d8a83a5e655c230f391f310754efa12b1130cf29822a52c111922aa94e502224331730a90004a9580975632164c492618ab89406f,
  0x490fa87f49b19c600363391fc000952b012eac46cd035561ac9334c6ac6187f0000d05ec663381b200277ac49e42c4234c4a12986578c30d0331730d1001409554914b1209860c30002757e0471080d4f751f01eafd58097,
  0x1a4b0088aaf0fead8081071bac98a780f1e4b9c84a0b150c4c7cb2704e4a95fab102293a77c82588482789fd99916a40a454a643c033d56b60602b4e3224000589c12ae118750d11fe000c613352a730daadc4c330a62a65,
  0x25463099a4e13a2a47f99852a7316e0fe4c23e088cc58009952447b6c54f00f867224b2561cf32407f52e11d9fcb1c6cccca0691435a84990d943c16803c078000ce3001b19c91d00091529cd3236000239eea3eac04b9f8,
  0x56025d5881102eb4c0f23f987309eb5554c355ce65591a205c000471080d4f751f01eafd580975620440bad30a22c4081071bac98a7ac055e7e03fab61e4bb8690e25ce42505b2704ec541d2f32ae118543131f20b168a39,
  0x1540018281eaaa986abca8ab6916aeca5ac357eb00a900055c233059880794f0b11b340828a3f1d52ce77a615c12be7928513a002bd30503ca7a61cc27acbbc68d780a2002920aaaf40780005138211c420353dd47c07abf,
  0x20e3759314f55e1fd5b0f25dc38973909416c9c13b15074bcc162d14724a8c613313ab4cdc9eb1548fe61cc27ac984e9caf98d3c93605049845461c920d0aac9335913a0027781e53c2a662cb32f33c92ecc1950914f3ce3
]
private def chunks0RL_2 : List Nat := [
  0x562044081071bac98a7ac055e7e03fab61e4bb8690e25ce42505b2704ec541d2f32f61a24c2ae2501bddf38021a1e9dbb3b0e64b05c3a0958aac5500060b3100f29e02e11c420353dd47d580973f03496000f57eac408810,
  0x580abcfc07f56c3c9770d21c4b9c84a0b64e09d8a83a5e65ec3402c5a27ad5a4991543aa8392877c45486ca776e7983992c30a1e5c98790006003636b1d4000952b012eac5571280ded786880008e0d4f751f01eafd58097,
  0x12eac40881020e3759314f580abcfc07f56c3c9770d21c4b9c84a0b64e09d8a83a5e657426b059886dc162d147263099a6134b2bd42d020d05edb60795a62dc5f07900011c1a9eea3e03d5fab012eac40881020e3759314f,
  0x9643fc0004706aac04b9f8580abc3fab63dd47c081071bac98a780f1e4b9c84a0b150c4c7cb2711c1e9c4b8041267a10b7b0243f80015d09a2dc5f0be0000794f017af4274584ef4b53c949c8308e2101a9eea3e03d5fab0,
  0x2f62f969ab49323aa839280de3fe47abc4bb2c07f80008e0d4f751f01eafd58097562044081071bac98a7ac055e7e03fab61e4bba620d21c4b9c84a0b64e09d8a83a5e65ec3415d09b2bd42cb01fccec3a0b877d2c48aaab,
  0x2ac85169bdb7fa38cc293282e54009085800474e550755c4a037b570f200277a5a9e520c238353dd47c07abf56025d5881102041c6eb2629eb01579f80fead8792ee1a438973909416c9c13b15074bccae84d9880b168868,
  0x224002bd09d1600794f01708e2101a9ee36f47d580973f03496000f57eac40881020e3759314f55e1fd5b0f25dc38973909416c9c13b15074bcc162d14722a18992a3184ce77a5a9073c9499fe4621e47fc8ea04a164b2b4,
  0x56025cfc0d258003d5fab1022040838dd64c53d5787f56c3c9770e25ce42505b2704ec541d2f3058b451c98c2661e4dcd6b5a6ad45f493a0444a47a85554a6664c7b9629c670cb24e129d2fa689951f1278790005590a0df,
  0x5dc38973909416c9c13b15074bcc543133184ce47502966bbd30d7eaf12be704ef50aaa94ccf29931ed4516e4e341dfc4a855ca448027d9192b265ad394e93ceca669944780057a13a2c182cc403ca780b8471080d4f751f,
  0x64e09c0f29e4c35fa60ce04dd2a0f5a232ca93569be481e718c41d02650a0f54200e64b1d93931905100009d0f2819eb57a160c140f29e02e11c420353dd47d580973f03496000f57eac40881020e3759314f55e1fd5b0f2,
  0x6a7ba8fab012e7e0692c001eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d9382762a0e97982c5a263099cef5053c9499fe46251262a244bb2ca70cb153932939273950510002828fcf591cd1f1ba41d9320b,
  0x28923e579124c33be62a824bb3c83c80023c1e58281e53c05c2388406a7ba8fab012e7e0692c057e512b5ab598a892594e1962a7143cca8f89c939ca84ba99664c7b49e5100011e13a1e50357a160c166201e53c05c23884,
  0x62a0e979a4e8f67b50a8df4524b0d3417038e01ba06128800277cf24b44780025d4ca9223d89d0000794f01757e11c4203556025d589eea3e03c0881020e3759314f580abcfc07f56c3c97702c5a28e499cc413a1e50311e,
  0x62a0e97982c5a28e45418c266478dc9125a62fa8186b28927440944000478238353dc63099abf56025d58d1f01e044081071bac98a7ac055e7e03fab61e4bb8162d14605b5f29892241351f81e36e348712e721282d93827,
  0x9de2f87198526540e0b86b24c049a614400082d2b9ed42b190a80000f273130cc203ca780b8f313b3151fadc08e2101a9ee36aa568fab012e7e0692c001eafd5881102041c6eb2629eabc3fab61e4bb8712e721282d93827,
  0x3989866101e53c05c7989d98a8fc2388406a7b8daa95a3eac04b9f81a4b0007abf562044081071bac98a7aaf0fead8792ee1c4b9c84a0b64e09d8a83a5e60b168a39150630999445267f91895093aad0ab214224b4dedbfd,
  0x1080d5581ee12f47c9998c5627e160107020374078111a41fd932b629e82c793275dcb9c1382c1c44258aad10748e5798170f23cce62dc4c33084ecc547e134ae94491c600361695a66e55a03602e0005b8ce6785a400079,
  0x3da8552b909a78af561c7c9e6480fea8c78e5427e91044ce889641885c8014d46836a0015807206b47d631a50000794f2dc1e65d8ef2390f2ad01b14400011c082cda3e25c390840008e4ef1763721e40001e53c11d5faaf,
  0x11e33c5346a262001648475621c0f751f20e2106eb26472b295b0f25ce3ccbb1de569274409ed42aa54fc1096263e4ccac1254afc2681703ca792733c15c6d5148b54c51f8cabaf9e60082f3392590600fb747104c498800,
  0x3dd47c6eb26124b895f82c5a28e62fac62ec778ae84d03ca78799cc5b8600361445692741b131490db89880010811c4bab10e07ba8f8dd64c3cc839763bc8e55a49d3dab29579f80fead8792e742a95c0f29e5b82a049131,
  0x57eb046f2e11c4210bb1a512eac4381eea3e0b168a3926324e812b491e6d43ca8523c2100048f532aa982c864b53be79d6b528a45302b595b30258a844d13263dcca8f893cda80008eb046f2e1254abcd28e210825d58870,
  0x5824d58097562b456b8de5c2574080dd20ec9905b2704ec564704d2ec0794f1de1084c42fadc3001b0b485f0001e498cef4b44c4000475aa7b81a94400120d1c9de91c0794f176288ad28148f5784c4001de91c0794f047,
  0x5934dce400060a8e4bb01e53c96a77d6b224ad647aaa532a1658c8c9931ee70a5e4e293e594ca4e09a2539b9000c144250716e574269b549a4c66c25a5233ccd28005b29f671931000574269800d85a44200057e11ca251f,
  0x2ba0b049ad75603784bae158cac4fc2d10fe8e55b0401e417e2fae75a62a18999910941d6e2ae0df24e811a53731f9312a5390448ab2149de47918a857fb2bc9909d8790a94619e6dce0c9b85f0000794f48f532a155e4e9,
  0x562c201f83f00011ca251f01eafc08ab112eac01a8936206702f80008e5128f81020e3759314f416c9c1380f57ec542faee5967958983e156ac01f00008e5128f8101ba41d9320b64e09d8ac8e57e134bb01703ca7807aaf,
  0x2253bc8f2317fa4ca1e42a508679c136c26a24c0004728947c1fab012e7e06905f02037483b26416c9c13b1557eac4202c007453c07aaf5e22a1899e51f2bcca707000017c23944a3e0406e90764c82d9382762a0e838035,
  0x58003cfc07f56c3c9738a88fc9894e89393b20c40ac94534de9e539a7624c0005f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c9770702baafc26a0b5ce2a1899991a43796332704ec541d2b1080cb8ab214,
  0x1bcb187102c126969444ef2245b51849d82895d0a9ed1be4b20c42a4006be3442414808c47b46046002621cc1e62743805f07c0fd58097562afd4ad030d611ca251f02037483b26416c9c13b15074101972392ec05d5794f,
  0x9df3cd64a888fc98a9cce9a774f0498000e017c1f03f56025d58abf08e5128f81020e3759314f58003d579f80fead8792ee17d3114ad030d6aac0f29e5b8210798b709a82d9382762a0e82032e4725d80bae7150c4c7c8d2,
  0x3f01fd5b0f25dc1c15fcd85b29d2718df00008d5f85f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97707007c2fa62295a063cd05b2704ec541d2b1080cb91cae7151274408934b465641a625934dc55800,
  0x9e624d442a71031fa422625253a81180016e17c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c0aeabf09a968caa62a6eb246fa4d9bf3456c8df00017c23944a3e040838dd64c53c1fab012eb0007aaf,
  0x3d69826acd84dc5380029560b246b5aaa56b2c0f80df00131281a951560003805f07c11ca251f02037483b26416c9c13b15074afc1fab012eac42032e472abca7ac001e7e03fab61e4b9c542ee17d31079a95a0608c558df,
  0x4725d811ad33bcad24e8814ae1c01f2ee2ba1340f29e9de1e4498ab0d05ec6fcaf9fa9852436c29c6616e52aa594ba97aaca61232988810013cc2f84728947c080dd20ec9905b2704ec541d2bf07eac04bab1080cb982cb2,
  0x8e08d699de28947c080dd20ec9905b2704ec541d2bf07eac04bab1080cb91c9765682052d19590698964d3710200023944a3e41c080dd64cabc1fab029e25d6000f3f01fd5b0f25ce2a02fa0b64e09d8a83a57eac42032e,
  0x58003d579f80fead8792ee2f657558a9e9323aa8386f6d64dc6912855c5d811ad33bc82d9382762a0e82032e472c14f5c8f1bcb192d19590c9883c9c81fe47a41b6c1fc98549b3b0e82e1df0aa9584554e4a73cc2a80005f,
  0x510a325683e00017c23944a3e0406e90764c82d9382762a0e95f83f56025d5884065c8e4bb07007c08d699de1023cd829eb1553bc3cc865be08c0014403cafc3805f07c20479cc40d013423d1f02041c6eb2629e0fd58097,
  0x57e0fd58097562101972392ec20455d5252d546a6d4f15400023944a3e41c080dd64c82d5783f56053c4bac001e7e03fab61e4b9c543131a417d770e2254c9c13b1557eac4202ab0d64994ec00394005ab08100071e47497,
  0xa875156485f08e5128f8101ba41d9320b64e09d8a83a57e0fd58097562101972392ec0794f1cc5b951d30d4998a9952449d8f721cab214a7954ded8e31552394fd39a762a80005f08e5128f8101ba41d9320b64e09d8a83a,
  0x9c32c54e0df50d1f2754ca52c9c939ca84cb21e6e24f1be0023f48652ca1e750df0013bc2f84728947c080dd20ec9905b2704ec541d2bf07eac04bab1080cb91c97615531182a06ad6934892b59ab2cd372df9b02a8004ef,
  0x7c0029cd3b1fe0006fcef0be11ca251f02037483b26416c9c13b15074afc1fab012eac42032e4725da6230540c934892df9ab361370fe0013bc0f29e08e5128f83f56025cfc0d2580afc79c8f988c16b5ab598b2cd124b2,
  0x4ec541d2bf07eac04bab1080cb91c97602ea78fc2af29eb000787f56c3c9738a86263e4692ee1c43f94a9cc5b898662a654902764ec7b90f3ccab2143fa4829e25c07c3fd4b29f0c940db129d02500000c4b8a2625013bb,
  0x95f4094c94e00098532cc51be002778df07d2387f1cc4c3314a726507c00277ac91553a47fd3c29c00182d6b966ad47f00003ca78e62dc4c2a7e62c874902a80001e1be2a8ee0ec9deb242f84728947c080dd20ec9905b27,
  0x7f093ceccca34a002544a64e26700004728947c1fab012e7e0692c00be040838dd64c53c07aaf0fead8792ee1c482d9382762a0e95fab1080cb9269564292a13b50755c9f6464ac94e95d24c87800a94c480003ca786f9cc,
  0x53d2bd5528aa0eaba5648c522afc2d8700be11ca251f02041c6eb2629e0fd5809758003d579f80fead8792ee2dc73182a0b64e09d8a83a562101972392ecb9c543130a65988027d6e0b4e659de0ce7ae43cd794ea15334c9,
  0x12eac42032e4725d80f29e3f03496014f01eabc3fab61e4bb8712e70e073257b0540d2ce810fe554f5abf4e0312af14516ea0eab948cac34b2a0ce27144659664cdc81ea152daa513d21665bac3cc32d699de3d66240001e,
  0x49b3613b4e34fa9d27e98900008c1f01e53d238a71894c3316598f352ab705524813aa2a4ec9434a9366c2769c73653ea709fa2a8004df9429d8d280004653a4703e0be11ca251f02037483b26416c9c13b15074afc1fab0,
  0x416c9c13b1557eac4202af29eb000787f56c3c9738a86263e4690705dc379630e330a2067eaac4131c516bfd8544c8408000be11ca251f02037483b26416c9c13b15074afc1fab012eac42032e4725d8ef2b4372001451a5,
  0x95833ddb0a4a271708322d7844dcd83958541cc4080003ca782f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb8380ab9fa5ee952ac7d74b256531a5f4c0e500007eac04b9f80be11ca251f02037483b26,
  0x20e08d30cc53e453c1fab012eb0007aaf3f01fd5b0f25ce17d05b2704ec541d2bf5621019721d4d637c5503e4725d80b81e53c348382ee1bcb18cc0f352ab712409d93b1ee439564286264b9b95a6205ed9dc3b472955926,
  0x81e4ca0f43903e620cf90b8550807b01269608c004c452d2a1374e09c75f93a28096536a70a9b962624000aa0460f930cc54d62066230540c5e658c7e536a5a9bac99e49764324d9b09b9394da10200023944a3e0406eb26,
  0x16008c0005f08e5128f8101ba41d9320b64e09d8a83a57e0fd58097562101972392ec05cfc0d20e053d6000f55e1fd5b0f25dc3796302c5ce9381183e154204e64c460a819413d68fca5a9bac99e462526a232cb218ff231,
  0xa00000f29e95f5e8119c10be11ca251f02037483b26416c9c13b15074afc1fab012eac42032e4725d8fc0d25804aa61cc20a3319eb2ef5a75e0ef1eb15274d3605049845679492186aac359266b20f800023984984e657a,
  0x80cb91c9761a4388955555df55ebc55b9de2a6aed5fac1585228505a62c57011d99941d571280dea957540073a3e0643310a2000119c10be11ca251f02037483b26416c9c13b15074afc1fab012eac42032e4725d8ef1eb,
  0x4481a0bdcb29c2450f8cb1554d9523c8d55c4a037bd26b4d910480326ee256407a07c0000f29e0460f91fcc1af417c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c0ababf08c70505b2704ec541d2b1,
  0x6c492247aaa7121e99c07310a26617418408144004c40be11ca251f02041c6eb2629e0fd5809758003d579f80fead8792ee0e008cababf08c0794f20b64e09d8aab1080b9c543131f23486f2c62552bc1f23f98214662cb3,
  0x3f03481183e4c33091f81e53d2cd1248d55e1fd5b4c596445135cb10be040838dd64c53c078f25dd3103817b0d07c86f95708c82d9382762a0e95884065c8e4bb0175ce2a1898f93323796312a49cf49048256b4d9026137,
  0x28947cfc0d20460f930cc247e0794f4b34492342f81020e3759314f01eabc3fab61e4bba620702f61a2629f25ce82d9382762a0e95884065c8753595708c2a1898f90a2370833648e20942880057e0fc23ab012eb00a251f,
  0x57e1a0aba0b64e09d8aab1080b9c543131f23486f2c61c42383d38904aee5e819e20aede018f804a0002f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb83815757e118588d91020015f83f08eac04bac0,
  0xd07c8ab846416c9c13b15074ac42032e4725d9738a86263796349291a145561e437323d551e26cafe86e13704ace03989976ef6c718250012342f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb83817b,
  0x7c9866123f1bf31659a24964205699de04a91e3da5ca78975672b904a0002f8470473101f2619848fe598815a67781fab055e25cfc07f56cb0262abf28947c6901e53c892591144d72c4081071bac98a780f1e4bb83817b,
  0x2aeafc23176416b9c543130d05ec40b655a74ba979de3734c1f51cb07cab145cfd902a1164cf3586144004aca620f8000230be11ca251f02037483b26416c9c13b15074afc1fab012eac42032e4725d80f29e3f0349604c4,
  0x6263e4690de58c0b01045331e3b4044259fa1d09720924ecf1de07c0400000f29e04ab70cc52aa5873011a619848fc6f8f398a9223dd3c13a9ad4a85f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c977070,
  0x6c4130f92953823486f2c605882d938273bcfa8e28206c84d4a516184b14c3a12e39ee599e3f6176080002bf95c1b02f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb838180416c9c13b15562101738a8,
  0x58003d579f80fead8792ee0e055d5f8460a32b8102d31624741000004a73079a610473091fcc5490afc2305f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c9770702ae0794f2dc0a32b8c006c6ce938bb0df,
  0x1a449958abf0d617c080dd20ec9905b2704ec54202af29e03c3fab61e4b9c543131f2bb87103a65cab067ba21b84ddc7bc21484d69036540e1440002304a73130cc247e0794f2dc0be11ca251f02041c6eb2629e0fd58097,
  0x12eb0007aaf3f01fd5b0f25dc1c0ababf08cd880f20b64e09d8aab1080b9c543131f20e9970d22542c48ecfe5561ac9332d0a322d422079e71f6902c300e29164bea661208718070009ad55cac08e0fd580975805128f9f8,
  0x1e4bb83815757e118690de58c3889520b64e09d8acac65ad58688cf1f0e89960738302a8002bf08c11ca251f07eac04b9f81a4b00952b15561ac9332d59936122a749c61440047ba7811ca251f02041c6eb2629e17c1fab0,
  0x1114c0b80057e1182f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb8381573001b1b38d21bcb19b20db26a2a954b7d0e6679903801540002f84728947c081071bac98a783f56025d6000f55e7e03fab6,
  0x416c9c13b1557eac4202af29eb000787f56c3c9738a86263e577070074cb92701e53c05cbb239046118ab8253303cd4a9cc5b89866123f1bf315359f24902763db62a7807c2602015601d699de0a0fa8e59c50a32b855021,
  0x32d3be9b944a3e3489501020e3759314f49c99662cb8afc5714ca989c140e7fd2904123e4a99854496088d0d6a85fc260636dc084002444cb31410000a6465a77ac39cb4f00f80007eac04b9f80be11ca251f02037483b26,
  0x29e0fd5809758003d579f80fead8792ee0e0afc1b1800d8338ab8b16721400050fa521300053232d3929b8250014ca3d3d698665a77d3732a9881180007eac1578973f01fd5b04758005c0fd3254f39a78ce72471e9eb4c3,
  0x4a07a7bcae967556abd5babb57eb056148b33152d074eb33549c814b0c32410510000969bac903d3dd5fcae987309eb5540a14382619840cb1122cf299830d52cbaa0e9d666a5d51b2ec260000be11ca251f02041c6eb26,
  0x56c3c9770e20e12b8e0957162475704f20c6662598517ad5fa70245998a949206755141cbf8914eb33549c7c4b0e8a028c81f0cbc288003820940f4f795d4a695d11a5a916662a5a0e9d666ca84baa365c52e0c6002791c1,
  0xa3e0fd580973f03483805f02041c6eb2629eb0007aaf0fead8792ee1bcb181620b64e09c3988584418c0004c04b4dd6481e9ee17c23944a3e0406e90764c82d9382762a0e81fab012eac55f84065c7e0692c029e03d5787f,
  0x1229d6668aa9752a1429009e42a80004728947c1fab012e7e0690700be040838dd64c53d6000f55e1fd5b0f25dc3796320b64e09d8a83a562afc2032e058b9d2221c2b92590423c5790249b0635c04b0a042215400023944,
  0x7eac04bac001eabcfc07f56c3c97707057f2ba62305967409033d6afd3805550754b1fa4490049a9125404c00017c23944a3e0406e90764c82d9382762a0e81fab012eac55f84065c53d6000f55e7e03fab61e4bb83817f,
  0x1ba41d9320b64e09d8a83a07eac04bab157e101972af29eb00079f80fead8792e71509ad0e9f28e22ec00529a574b69752fa602a956cf9a622a800304a36aa8550000a213012d3759207a7b85f08e5128f81020e3759314f,
  0x974854ab17a477008260003302aa4a5299f12e01281e9ef2b86cd0754aa8644cde9b8944828000be11ca251f02037483b26416c9c13b150740fd58097562afc2032e122ab5050bb9509e6714ba4da3640005f08e5128f810,
  0xaa8694828000a20969bac903d3dc2f84728947c080dd20ec9905b2704ec541d03f56025d58abf080cb8a7ac001eabcfc07f56c3c973aee0e12b826198a53444554b89f1250829008fd20e792a5a0e5fc48aad414a345dc7f,
  0x9b69da5425d489314260009e51fe4b498526af23e4944ac6e4004ae20aafc3605f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c9770703000940f27599b36d46a934ed1f26524249f251b3a852ad258a5000
]
private def chunks0RL_3 : List Nat := [
  0x974c112ccc54ba922748512ae55a4e84c000afc3605f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c977070300475b38b15432527ea980a200012cf795d4dd648510980d94547e9e4a95541052946e526ccd,
  0x3cba47f2da93b1f828ccd9e69b528a919753f5244b894ca113b4d22940007f2da5032e92ca4898a1440005f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97707095d3dc1281e0993be758fe502a24cc2da,
  0x23b1f8a528a394002571059df4c87f01e5b4ba4a524d99b379408514ed2ea4a4e34b29f662cfd4ba9c26914a00017c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c15f9571624748e80095c41677d32,
  0x64c53c1fab012eb0007aaf3f01fd5b0f25dc1c15fcdfaa8402509ea0012263f05f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97707057e3f8cc0aa9712512405197533536a519bf388801d80001325729f,
  0x2037483b26416c9c13b150740fd58097562afc2032e55e53d6000f3f01fd5b0f25ce2a17707095cf58ab214986b8042a4d9bc402704e3afc9f659d07a0c66048d291553e24a2ad41495e351ee00017c23944a3e040838dd,
  0x93b20c28a0200017c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c15f96e0b63099f9ee00072a5747e912760f51ee40d274cc2571552065c28f4912325d26d50f334ec0008fc7aa449ca0be11ca251f,
  0x20ec9905b2704ec541d03f56025d58abf080cb9270324048124a484154a14cc4ba966911010000be11ca251f02037483b26416c9c13b150740fd58097562afc2032e55e53d6000f3f01fd5b0f25ce2a0289509e4a4d02000,
  0x8003c7a8c93dc728a78f25dc1c1014cd45a94424a063302aa5c2489749b66fce217a14cb333e09200023944a3e0415fbd62ac93661b379bf552710ae0922bc29b420920024ec9449a2a98299845a0002f84728947c080dd,
  0x5029a0004960be11ca251f02041c6eb2629e0fd5809758003d579f80fead8792ee0e0afd5e50205737e688bd0a65999f20200011ca251f02037483b26416c9c0cabf0987603203f56025d601f81a4abc3fab656217c13b15,
  0x2810815c80008e5128f83f56025cfc0d20e017c081071bac98a7ac001eabc3fab61e4bb86f2c605882d9382767ed7c450762585021029a0012ba3fc964d13c95e202a052e0cc25da532a27c28da0ea954627d996808000fe,
  0x29eb0007aaf0fead8792ee1bcb18162b157e82d9382762a100ec0641ea324f7202092a68a2932572cdc398858401240004728947c1fab012e7e0690700be040838dd64c53d6000f55e1fd5b0f25dc3796302c416c9c1392c,
  0x20e3759314f49d41e8317f51216a7936751a8080004728947c1fab012e7e0690700be040838dd64c53d6000f55e1fd5b0f25dc3796302c416c9c139452650a4ec00039413023944a3e0fd580973f03483805f02041c6eb26,
  0x2037483b26416c9c13b150740fd58097562afc2032e49cd041924529eb0007aaf3f01fd5b0f25dc1c0abb373823487112a95c811012ae2501bd3eaea9c6e7126a232ca01972be31b439cc43527740614d00008e5128f810,
  0x5dc1c024957162b80263372ee3486f2c626882d939483b133122cee3827281602749d2ba14876682a695ed07a0c5fd5c2750b4ce6744e31783688d38d1b4002572ae4fb41671a7505723e810fe50b3c95e8000be11ca251f,
  0x1c4c9c13ab157b41e832b84eb3ca71a934aaa026548873877c0345a1140000c88a66c0640004916211ca251f02037483b26416c9c6d019114d046d00057e17c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f2,
  0x330a43b3360642290220255c4a037a7da0abaa71b9c49a9d54d4f21fc9a0cc30458e0014630c9166605529a00133122cee0be11ca251f02041c6eb2629e0fd5809758003d579f80fead8792ee0e055ce0a0b5ce2a1898d2,
  0x9c6e7126a755353c87f268330c104500057e17c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c024957162b80e09ca0983486f2c6416c9c13b15074ac42032e1c40b09524e95c1e06488c9993b8ec245,
  0x2552b90220255c4a037a7d5d538dc824d0640002f84728947c080dd20ec9905b2704ec541d03f56025d58abf080cba7724e0653312294f58003d579f80fead8792ee0e055ce08d21c44aa5708a408809571280de9f682aea,
  0x56293a5708a2da7627418c268079c9c5a00c0c95ed072fe9d42d3399c62f12abb5720718190000be11ca251f02037483b26416c9c13b150740fd58097562afc2032e49c0c92294f58003d579f80fead8792ee0e055ce08d2,
  0x2db3c9723d69875fa62cb34ba6625d5291549b67c4e351a9f68383200017c23ad3092afca251f02041c6eb2629e0fd5809758003d579f80fead8792ee0e055c58ae0098b1c6d0649989167720b64e074e09ca1a437963027,
  0x2ae704690e2254ac55fd072fe9d671a55234a002b3a26b62f0903b5904718450000be11d6984957e5128f81020e3759314f07eac04bac001eabcfc07f56c3c9770702ae2c57004c58e368324cc48b382771c13952b819336,
  0x162b80190768524d2662459dc704e5315074ac42032e5ce4aa574f29d0a4d1881e318e4c452ae2501bd3eabd5d538d0224d904a684500048a17c23ad31625128f81020e3759314f07eac04bac001eabcfc07f56c3c977070,
  0x3f03496012a562afe572ae2501bd3eabd5d538e4124d404002990fe4d0078cc2896087600005f08eb4c26144a3e0fd580973f03483801020e3759314f58003d5787f56c3c9770de58c0b15fac71b419105b2704e07424957,
  0x56c3c9770705a6124ab8b15c0131638da0c872a771d89d007a66245416c9c0e9c11a43796302c04eac5274ae0641da14934114631c9c5a00c80a8397f4ea1699cce3178955dac8238c074001d848a70423944a3e0fd58097,
  0xab4b3d74a6d6080740005f08eb4ce504c28947c081071bac98a783f56025d6000f55e7e03fab61e4bb8382bf09255c58ae058e368324ee3b13c80e9fe03a0015f85f08e5128f81020e3759314f07eac04bac001eabcfc07f,
  0x45a5590a1c94912e8f017a476f702600099b4c87f01e3314a6550329bf552b456a6555c2b8d72ae73aeba0490006629901e5d29b58203200017c23ad309872ab301d9df4c87f1d803c66266d29955442b2d63ac5582af55d,
  0x3a11ca251f07eac04b9f81a4b00952b157f2ba3fccd09213126afc4eb41d571280de229032ea904c3148cf2178000cc26d6082280005f08e5128f8101ba41d9320b64e09d8a83a07eac04bab157e1019755460a706844c5,
  0xfead8792ee1bcb181620b64e09d5fcaea0f23d5728555482138cf26452325616e6e214e532466c04b0a01576f5088d69c600011ca251f07eac04b9f81a4b00952b157f2b97e2064eb41d571280debaa4130c5233c86d000,
  0xaa8c14e084ca166624b1e02f48ecffd1b50e9ce6784c00036a9208a4ea3680004728947c081653b131259d021b4f5926cc3afd380e327503d4346d0003b13bc23944a3e0fd580973f03483805f02041c6eb2629eb0007aaf,
  0xbec9c13b15074ac55f84065d2baaa30598b28685998a522aa7c0daa0e5fcf1891414ab45dcf9974788bd23b7cc7180027d9a0a3148cf21b4000ec05f08e5128f8101ba41d9320b64e09d8a83a07eac04bab157e101970da,
  0x56053c4bac001e7e03fab61e4b9c543130bec9c13b15074ac55f84065d31659d243305fcf1891a522aa7c20a55a2ee7ccba3c45e91dbe640800023944a3e41c080dd64c82d5783f56053c4bac001e7e03fab61e4b9c54313,
  0x8eca680004728947c838101bac9905aaf07eac0a789758003cfc07f56c3c9738a862617d9382762a0e958abf080cba625243305fcf18911552e27c20a55a2ee7ccba3c45e91dbe645a00023944a3e41c080dd64c82d5783f,
  0x740fd58097562afc2032e29eb0007aaf3f01fd5b0f25ce901052ada0a5fcf1a9a9747350e15c7c29000005f08e5128f8101ba41d9320b64e09d8a83a07eac04bab157e101972af29eb00079f80fead8792e7150aa90423c,
  0x77a4686c1189c729d228533e200d03371976db8871173d0099e50d800017c23944a3e0406e90764c82d9382762a0e81fab012eac55f84065c7350e15c7c2af40022da52662812040be11ca251f02037483b26416c9c13b15,
  0x55c50a5ecbb3e245c0004728947c081071bac98a783f56025d6000f55e7e03fab61e4b9e94998a0417d05b2704ec541d2b157e101974ba478822545041225fc543131f2348382ee1bcb181624e812f849b1871cb0961a9a9,
  0xe0bb86f2c649d2b86c12d22e098a11538384d8ffb6401445c004a8987295eb24540c6a40004728947c081071bac98a783f56025d6000f55e7e03fab61e4b9c2fa0b64e09d8a83a562afc2032e478820543131f21c14d46e,
  0x1bcb18162e749c4b4a115384ad803d1363ff008050996704b40022da526610204728947c08240a085fcf185f1ba41d9320b64e09d8a83a07eac04bab157e1019709157a6a4a7ac001eabcfc07f56c3c973d029748f1040d2,
  0x82e7f00004728947c081071bac98a783f56025d6000f55e7e03fab61e4b9db04026702656380008e5128f8102fe78c2f8dd20ec9905b2704ec541d03f56025d58abf080cb848abd9747e06907029eb0007aaf0fead8792ee,
  0x2dc4b4690de58c0b1271ff0147f21298733c68df937a41f0660114058e0003805f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97716e1a43796320b64e09d8a87a35ab1c961402ae819068d48ced28fe101,
  0x1c40b1274ae58e4da1298733c68df94536f483c054192807b218c0524a34563800a0411ca251f0205fcf185f1ba41d9320b64e09d8a83a07eac04bab157e1019709157b2e942a0829eb0007aaf3f01fd5b0f25ce8f0382ee,
  0x1e7e03fab61e4b9c543138331a1ee9865980028104728947c0817f3c617c6e90764c82d9382762a0e81fab012eac55f84065c2455ecba50a820a7ac001eabcfc07f56c3c973a3c0e0bb8b712d5542a1898f93323486f2c6,
  0x20e3759314f58003d5787f56c3c9770de58c0b105b2704e4b0abc2259e00023944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25ced816609941acd9730c059a00023944a3e41c080dd64c82d5783f56053c4bac0,
  0x2a83c9b1fc3fe0280500008e5128f81020e3759314f07eac04bac001eabcfc07f56c3c973d020be82d9382762a0e958abf080cb91e20855493967b60598b350780a6dd11c1320f00011ca251f07eac04b9f81a41c02f810,
  0x22e000ec1c60993bc23944a3e0fd580973f03483805f02041c6eb2629eb0007aaf0fead8792ee1bcb1905b2704ec541d2b157e101972e749c81116d29331409205042fe78c48abd974a150423c9e4c88b71a922e4b5639e8,
  0x80abca7ac001e1fd5b0f25ce2a1898f9074cb97707096740942aaa410a6a79322918824b729122f2a26f1cd2b8af6902a56dc742534bb996054fb45202a00023944a3e040838dd64c53d3ece39ba91552a069125592bb60,
  0x1ba41d9320b64e09d8a84055e53c0787f56c3c9738a86263e4955291552e27c2091772a13eca74d47c48a3d225a0025701d17802a83aaea0a0fd58097562afc379d838c132779f80be11ca251f02037483b26416c9c13b15,
  0x5d520948b0c9e47a00001d1781300550725a6628105f08e5128f8101ba41d9320b64e09d8a83a07eac04bab157e1019714f58003d579f80fead8792e702a8f00a80008e5128f83f56025cfc0d25812b8942ae562afc2f810,
  0x20ec9905b2704ec54202af29eb000787f56c3c9738a86263e4690705dc3796348f02aa155529a26f3c99148c4125b88bcde54a5d67bc880c8959afb7e2580540003f56025d58abf95c1bc23944a3e7e0692c0250ab895206,
  0x28947c081071bac98a783f56025d6000f55e7e03fab61e4bb8382bf25a66259d023d0055224ba950a15554f2645230b711702a0000e8bc09802a8392d33140a572aea0a0fd58097562afc379d89de7e02f84728947c080dd,
  0x45e45e6f2a54713de0a0f522e002814ae03a2f00550755c130ec4ef0be11ca251f02041c6eb2629e0fd5809758003d579f80fead8792ee0e0afe5d4a850aaaa793229185b88b9750012b80e8bc01541d5704c3b13bc2f847,
  0x64e09d8a84054a8e27bc141ea5d40001595c0745e00aa0eab8261d89de11ca251f07eac04b9f81a4b002f81020e3759314f01eabc3fab61e4bb8712b157e82d9382762a100384b3a047a0baa4491ea15554f2645230b7291,
  0xa3e0fd580973f03496005f02041c6eb2629e03d5787f56c3c9770e2562afd05b2704ec54200702dca45179759bc9f671c102cc7a00004728947c1fab012e7e0692c00be040838dd64c53c07aaf0fead8792ee1c4ac55fa0b,
  0x57e101972af29eb00079f80fead8792e7150a4cff231518541b38bc000a7d52cf70980013b27d9c60540001d95c2f0ec4ef0987180550755d4140aa2122e662948aa9713e0f44f24baa325427d4053763f2a501400023944,
  0x2a88cb29d122f3ca7401e4ea7c5268bc9042f00002b91f409429f100017c23944a3e0406e90764c82d9382762a0e81fab012eac55f84065c75d183e32da45c0005f08e5128f8101ba41d9320b64e09d8a83a07eac04bab1,
  0x2501305e28a5233bca54f30a29a0abaea6cf2ea3eaa14b31ee62a5d1780002604728947c1fab012e7e0692c0250ab95f86c0be040838dd64c53c07aaf0fead8792ee0e060105b2704ec541d2b1080cb89547e9993b8abaea,
  0x2aeafc3618056282d9382762a101738a86263e4690e22551f5ff205246a987c47c790a3c42b2ca442985d9fc0012b80510557e1b02f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb83818003a348952ae,
  0x3872cfe1111200700009051ea823e09000007823944a3e0406e90764c82d9383f56025cfc0d25804a8382af6ae4189111f17624101b2c78c2400005f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c977070,
  0x26852039c181200025728a9de3f96d05f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c9770702af4c95f86c30082d738a8626c9c13b15074ac42032e1a4938eba300a29a0b6b6797496662a5d6c11edf485e,
  0x194060441f56b6ed05d91822c631179ac784f04d78180000782f84728947c081071bac98a783f56025d6000f55e7e03fab61e4bb8381571a4379630e2562afd05b2704ec54202e72551f1a9aa61f044602a3714d001d132c,
  0x11ca251f020375931073e49aca783f56025d6000f55e7e03fab61e4b9c2fa0b64e09d8a83a562afc2032e43b335119655153be9910b9e6178691215289b67581e5d2b68362ee0e06005412a49c2412a11b9a732a362a0,
  0x9deb68a780f55e1fd5b0f25dc1c0ab86c300b9c543131f23889521d4d67c9240188f67f4443531f044602a2f14d19196018000abc1fab008e5128f81020e3759314f12eb00079f80fead8792e715082d2a11b8d9370fb888,
  0x97422262a48030d9c0c0000be11ca251f02037483b26416c9c13b150740fd58097562afc2032e39a870ae3df1100001fab012eac55fa8a9e617823944a3e7e0692c0242a502f8101ba41d9320b64e09d8a83a080cba66a23,
  0x740fd58097562afc2032e446594e8be30380005e00a3952b882abf0d817c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c0c001d416c9c13b15074ac42032e5153bca50fe2aeb680e4cd446594e8a6d,
  0x9fa07271a804aa24109a2280a070000fe07eac04b9f8562afc2f84728947c080dd20ec9905b2704ec54202af29eb000787f56c3c9738a86263e6361f38a673c041176c8584480000be11ca251f02037483b26416c9c13b15,
  0x13812ac8d5089c2414a27ad5f8480000be11ca251f02041c6eb2629e0fd5809758003d579f80fead8792ee0e055d05b2704ec541d2b157e101970d21c4b9e5721d4d67c92ecf2a643f8eba300a29a0b681e5b4fa5749c5,
  0x9993b8aba760392e9344f29d0a4cff23150a07a814b84da780bd23b9c67fd2ac989805412e3eb9047240c0000be11ca251f02037483b26416c9c13b150740fd58097562afc2032e0393165c2599e424271a232ca7444401c,
  0x8f932a62cb84de93ce695c50a071b3bf225864dbf088000a353bafd958070000bc95c02882abf0d817c23944a3e040838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c0c001d416c9c13b15074ac42032e5ce2a00c47e,
  0x4ec220480fe3ae8c028a682daba56d47b7b53f502c9d53055e45be9396d507c11180a8e053466658220004ef9e4a284800095011ca251f07eac04b9f81a41c02f81020e3759314f58003d5787f56c3c9770de58ca4d2ea42,
  0x9042f00002559245e9bceb176000054ae030a7c1281e07eac04bab157f3dc33aa808eb00a251f3f0348920bc20a1b02f81020e3759314f01eabc3fab61e4bb83818003a82d9382762a101738a86263e41d32e1c44aa66cdb,
  0x64c82d9382762a0e81fab012eac55f84065c7e0692c095c07405105030a7e7b825248aa03381e11088cb29d14ea2ec480bc8fe7c40500049a0d85e2544b132a414f117800023944a3e0fd580973f03496012a902d5278911,
  0x8e5128f8102cb3bd5f80a08c17c838dd64c53c1fab012eb0007aaf3f01fd5b0f25dc1c23f82b92d2ce812064e2a155e3d66445ba61b71afc10e7001d0013be5710506ca292682b92caf28101800017c23944a3e0406e907,
  0x416c9c13b150740fd58097562101972af29eb00079f80fead8792e71512b80c01d9bf551829c608730a62ca1a1666169841a522a85ecf8684368430b813741c48a0a55b1c40e80057e0282301803a9357e2064ea2280e800,
  0x93b2e944a4498a9763dc845145294f84c9ef3f54c088000afc0504608e5128f81020e3759314f49d2b80e8fe5b4114249052ca9b526cba93a10928a4898ada4ae01d00076024849000afc050460be11ca251f02037483b26,
  0x3d41c4897f8124d8b106359f089b819e33e61499c356a464c8718472ae1d698c8178000444ef03b3355f80a08d2b8480365151f94fcdb4ed2a12ecc597091142c961760000eccd57e028234aea643f8248514d00796d494,
  0x65c870ae0bca9c4f6a61621c058e048914427a2838bc00011ca251f0205702f8dd20ec9905b2704ec541d03f56025d58abf080cb90e4897ad30ebf4e0aa87e06907029eb0007aaf0fead8792ee1bcb18164f704aa9492067,
  0x2dc2f2541662004f569cf704aa943381ea0edc04897f48078cad36e1b009906c671780003805f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97716e912f5a61d7e9c1312a8554416c9c13b15074ac55f840,
  0x7d27545e000014afc230bb9702a8cc2067ad30ebf4e0086106625541113bc0eccd08e5128f8101ba41d9320b64e0482f82762a0e81fab012eac42032e29eb0007aaf3f01fd5b0f25cebb92707095d2264b23c50a8215e322,
  0x3b3355f80a08c11ca251f02037483b26416c9c0905f04ec541d03f56025d5884065cabca7ac001e7e03fab61e4b9c542ee49c1c25c0aa330819eb4c3afd3805e02f2ac9125d4a8478a15552089e51a0b71004aeb4c0144f,
  0x93817cef08c53d73aee416f58ab2449872ea5457e9c0322814942f48ed2b8025a6402792933fc8c6320c8000008f03dc0040012702f9de11973aee4168f142aaa4113ca3416e20095d6980289efa4ea8c80002ec444ef,
  0x9942540005f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97707057e662948aa9f08b46cad32003640012a40d276418d84ac2024108000120543a8f9183600004695c3224ec834ae92240cba50ea3e460c8
]
private def chunks0RL_4 : List Nat := [
  0x56025d588475805128f9f81a40282301d99a2202f87020e0406eb26416c9c1380f55e1fd5b0f229eb9c543150741019701217832244c96100f5a61d7e9c02ee77a5648d22152aa812b41a468d9a04a15552989593254824f,
  0x2041c6eb2629e0fd5809758003d579f80fead8792ee2dc02a572b11a41180eccd416c9c13ae7150c541d04065c0485e0c8913258403d69875fa700439288f142aaa4111ee904a82cc4f67baa5530992568da0012b95f83f,
  0x11017c381070203759320b64e09c07aaf0fead87914f5ce2a18a83a080cb8090bc1912264b0807ad30ebf4e0aa82ee778da12a38282c8c555408cc0d9a0e4b5109e810000147aa48f8380002bf1113bc2d8700be11ca251f,
  0x1ba41d9320b64e0482f82762a0e81fab012eac42032e55e53d6000f3f01fd5b0f25ce2a0384ae17832244c961013c95e25da052a0cc5299f0a3683aa54fb3744000095cafc1fab012eac423ac028947cfc0d20141180eccd,
  0x1bac98a783f56025d6000f55e7e03fab61e4bb8444ef95cafc0504603a2ec404c5966660555299f0254b720b64e09d8aa9125a8bcba8bc0013363f4f24baa365450754a9f66e8950002ec4401d99aafc0504608e5128f810,
  0x95c0282301d17620262cb33302aa94cf812a16c3805f08e5128f81020e3759314f07eac04bac001eabcfc07f56c3c97716ea48ac505b2704ec54200d217941d020d95a7444610c90c83d59f8bc0001c02f84728947c08107,
  0x56041c078101ba25d932b13f0b00a7a0b0fec9d5b0271e4c557703a080cb80504603b334444ef17620262cb3a48662948aa9f12504a8bc91337817a574912e8bd23b1b0558012d320138d3ed071225fe0100a000afc444ef,
  0x58a2a15909756220c538d302202d9080e5ce4f8af84f4d6dbc1780001a0a07080c0e2ac09cad55747098787e58a2a15909756220c538d302202d9080e5ce4fa44c9409095cac36803a002572af57e11ca205f07e1c12751f,
  0xa0d41cbf80c0e2ac0141395747098b2d561e1f853ac51c22a17c092218ac8418d3016c5c13b2512eac408829628c8662cb33314a4554f89f41b956cf947a0be5d17a3c07fc2400001a0a07080c0e2ac09cad55747098787e,
  0x5aaae8e130f0fcb14542b212eac4418a71a604405b2101cb9c9f080a041a95517d6ee1b80000c0e2ac006828272ae8e13165aac3c3f0a758a384542f8124431590831a602d8b82764a25d588116425e91d9e03fe2000000d,
  0x958fecc909520923656a4912a001a7841660b999c0d412a00006071560034141395747098b2d561e1f853ac51c22a17c092218ac8418d3016c5c13b2512eac408b21438570e6be11100015680c0dc034bf8281c21c558139,
  0x6384f97613a61a0a57f2c1580f86058e5144e9c430ae0e8254e041d8707d05c3c96da468274a70dc0026200d050384060715604e56aaba384c3c3f2c5150ac8418a71a602c4bab1022c840731c144be014b14218b009f48c,
  0x6384f97613a0dc8384d3a711c2883d4022585020c86e000034140e10181c5581395aaae8e130f0fcb14542b212eac4418a71a604405b2101cb9d8b2f81244318b82764a244bf9e31112e8405022faaa8355544ea6a66206e,
  0x670e84230950000b84c33805c00013c0205c261073388e02384700001a0a07080c0e2ac09cad55747098787e58a2a15909756220c538d302202d9080e5cec597c092218c5c13b251225fcf18889742028117daa89d4d4cc4,
  0x1c22a17c092218ac8418d3016c5c13b2512eac408b2101cc717393e5d84e9868295fc12683d069de244bf9e3364122aa27599b378444ba101312811a90d4a155517d0dc504a988e14489c170950e70ac098b26cc2ec002b2,
  0x65a322119406c858cb597381e3200053203c7ecfa2018e43200000d050384060715604e56aaba384c3c3f2c5150ac84bab110629c69811016c84072e72b857e628bc00002806071560034141395747098b2d561e1f853ac5,
  0x6d033e458514913365d26d1b20029901e5d2034141395aa03038aba384c3cd087e5641195831614eb14708a85f0248860831a602d8b82764a25d588116420398e029628c357f13e5d8b016092a4760d081a3344c87e7ea3d,
  0x2e6d34723dc39e768ea3f42080007f2684db3346d000014034141395aa03038aba384c3c3f2c5560384542f81244315908314e34c05b1727cbb0a00fe5b52b88286c62c09d928975620459080e638d919606914b2e201217,
  0x560034141395747098b2d561e1f853ac51c22a17c092218ac8418d3016c5c13b2527cbb09d0bc8168402306c37e500820d91b20029901e01a0a09cad50181c55d1c261e6843f2b208cac0418e158a2a0538d3582370b196b,
  0x52b056030d19102d0e210984268180d9208cf06e14c69b08c88830000034140e10181c5581395aaae8e130f0fcb14542b210629c6980b12eac408b2101cc717c092218c5c5288f834410004ae20a36a5d0fe5b402806071,
  0x14e34c05aec5f02498bb161b8531e78d90012b882d3203cba46d4fd0152e85e0fe5b4034141395aa03038aba384c3cd087e564118361bf560c5853ac51c22a17c09221820c6980b62e09d928975620459080e6384f97613a,
  0x230f508200051e034141395aa03038aba384c3cd087e56411962ab01c22a17c09212eac414883580b049531661b08de7a5822247e3e35378ea800d47b034000068280181c49caba27cb54e130f0fc431592b0106385628a8,
  0x69a444721021d848474c4a0340005e00c0e2ac006828272ae8e13165aac3c3f0a758a384542f8124431590831a602d8b82764a25d588116420398e2c11f861087c6d984268810007aaf513d8ec205378f58ec0000789111f,
  0x124431590831a602d8b82764a25d5881164203973b0d052bf96513e5d8b016092a95c2ecdf86c20aa2a7794aa643f8231a103cb69748da9742f27e83029236cb917c97013d2448b1b20bd478cf658cf04381a3f67d100904,
  0x272ae8e13165aac3c3f0a758a384542f8124431590831a602d8b82764a25d5881164203882a8a9df3ce990fe1b48c0eb81e974ba52ccc54bab0a6f0151760000500c0e2ac006828272ae8e13165aac3c3f0a758a384542f8,
  0x1a0a09cad55747098787e5641bc41ac15804a070ac515029c69811016c84072e75949ac17cac2fe60474aaaa053e0cc5291d200135cac25523d8224833122e59aa948881a490465d43a4004ae034a440500c0e2ac006828,
  0x5747098b2d561e1f853ac51c22a17c092218ac8418d3016c5c13b2598a8705e4ae55d4144bab10de0459080e638b9c9f2ec274b295506a2fadde5648c81658cc0a4b977226b0a454410207600095caba8280c0e2ac04bab1,
  0x62e09d928116422f074cc59715550e1cd15555ccc55babb57eb00ec204912478912fe78df08ec00003038ab00500349caba10625d602d5384c3c3f2c1254ac90348208cba8810000143a65c0aa3313100607156003414139,
  0x5ce4f97613a61a0a57f4b3a055f95506a2fb381bb95548a5fcb994b95088e09a1a81035878bcc208002572aea0a1240500c0e2ac04bab101a0a09cad55747098787e5641bc41ac15804a18b0a758a384542f81244306980b,
  0x12eac406828272b555d1c261e1f9594ae0de20d60ac0250ab8231a168ef588226d9bc9153ece32080026180d0504e56a80c0e2ae8e130f0fcac8234ba560c5853ac51c22a17c09221820c6980b62e09d928975620459080e,
  0x5d84e8764ba20922487198989408812aa2fa5590a24d91901266a5734489d42c2b1d8000068281c203038ab0272b555d1c261e1f9628a856425d5888314e34c0880b64203973acaa522a80ecf8302438004ba01403038ab0,
  0x5fc2498bb169892ce810c05541a8beba76ee3587897f296f306b0000933be572aea0a0280607156025d5880d0504e56aaba384c3c3f2b20de20d60ac0250c5853ac51c22a17c09221834c05b1704ec9408b2101cc717393e,
  0x7ac19550cc36f21e1a28b3208662624b3a043586015c530911d3c892fa11975495166002948aa9f0410004ba01a0a07080c0e2ac09cad55747098787e58a2a15909756220c538d302202d9080e5ce4f8862ec274c357c029,
  0x12eac65701a55c1bd488bb0933bcd905b1663b1829c13304380d0000933be572aea0a0280607156025d5880d0504e56aaba384c3c3f2b20de20d60ac0250385628a814e34c0880b6420397393e218bb09d12a8f407c12ce7,
  0xfcb0559097580ac6572ae2501bd52a91a0b3de65ce7acc2ce6230596640ab25557ad55e61d7eab7382aed63abf58ab00bb0012b93e9981544125c2781d338a5d4a84da2cc0000a01a0a09cad50181c55d1c261e1f9592b0,
  0x6420398e2e727cbb09d30d052bf824cef3642ee83d06090244bf9e3aa82213acba99b2a04006e989408d48f12a6aa83517d50a239138a205c25439c2b0262c9b306e0001267781a01403038ab00500349caba106b54e130f,
  0xdc1b082a8a53e13277cf704b3ac7f0da550079180512da75d44ada9753a9ed25951f2766283005e5246d8d90340000500c0e2ac006828272ae8e13165aac3c3f0a758a384542f8124431590831a602d8b82764a25d58811,
  0x1244318b82761a0a57f2ca29236cb917c2c25a06cc8b05e33d9e0871351c119a2643f03c2880001403038ab001a0a09caba384c596ab0f0fc29d628e1150be04910c56420c6980b62e09d92b0d12eac414afe022c865701a,
  0x53e1b8004ae20a36a922e99fb2e96d01a0153152405106052a4229f4bb3ac370000192ea6284f5b4922610bc95c416922e9a64034141395aa1c55d1c261e1f95906c1c2ac1628a810629c6980b12eac408b2101cc7173af8,
  0x56204590ac05824aa3fccd9dc7451196549a0614fc7a08d3dc85aa80ce1ba78c824b0445aa018001206652540dc002924ae20a0680553259236974cba9fa1ba9ba9f8fd3b8182590a20c0004ae20a36a5d01a0dc96675cee,
  0x6420397393e5d84e814b14594b016092a4bb2e9368802f48ee544c04ec9a82715e9c702c8d2800ac3e9ac06e0012b88281a01403038ab001a0a09caba384c596ab0f0fc29d628e1150be04910c56420c6980b62e09d92897,
  0x124431590831a602d8b82764a25d58811642244bf9e37c2238000902553f647aa95089101b48208ccb443800a492b88280c0e2ac006828272ae8e13165aac3c3f0a758a384542f8124431590831a602d8b82764a25d58811,
  0x58a384542f8124431590831a602d8b82764a25d588116420397393e5d84e9652c15812ba92030120060374c5970a165d0bc438734474fd2f81a6058872060c00000c0e2ac006828272ae8e13165aac3c3f0a758a384542f8,
  0x61e1f853ac51c22a17c092218ac8418d3016c5c13b2512eac408b2195c0c259d021fc2400c2859742f10e1cd0dc2380f50d030000484fd91eaa5422449220da412580dc0000500c0e2ac006828272ae8e13165aac3c3f0a7,
  0x50384060715604e56aaba384c3c3f2c5150ac84bab110629c69811016c84072e72184f84805d2e0a4da3c81316951fa83b0012b882cb3a043f81d8904eaa1647cba488c324103000002806071560034141395747098b2d5,
  0x1403038ab001a0a09caba384c596ab0f0fc29d628e1150be04910c56420c6980b62e09d9289756204590ac05824aa5706c20a061571280991fa774cc08c6853b0155d5380e8a232ca0c015a4d0768c0b69d77c60600000d,
  0x181c558097562034141395aaae8e130f0fcaca5706f106b056012855d3c8950465d40edeb4c3afd38122ccc54b22126a449501b8004826180ec004f295c660598aa2092e1460e99973425d2a54db1fa664e348a0c00001a,
  0x56429c860a81a6be005811124c858b82764a0680c0499e40c283d06090244bf9e3aa82213acba99a20142d020140000c049034028183059674083720610f2ea4b24406000279285579335268870000280d0180920c259b05,
  0x68c4e8970b974a1240030598802a3e2938fe93648aaa4e72426d25148e9ba530480000967429f0600000f50d034000054a84dd36e71a964e91fa46a550300000500c01a0a0389391c2ac16aaba12e70841ab162cc3c3f2c5,
  0x4167f86907f64ead8138f262abb97383a0803787117b65cb1911a318204c8acab91d4d9420849000c166200c01a0a038965272385582d557425ce108327cac58784e0fc6fcdeac556429c860a819e1a0360d370002c3a2ec,
  0x11c00139a7b9581b80000a9893bd41030af53c982a969eeaa10c0484b09592494d10e2c1eb24d9171fd49cca3cc9cd3fcb19595f93dce094c97024aaf57e11ca205f07e1c03451f56041c078101ba25cb2b265627e16014f,
  0x9889ba77a8260a0693ad070609a8374a3ac3582afd5dab623a84cb149b2612389501803414071272ac16aaba10748cdf07e3426fd5906808c1b1bd8a2000afc239440be1c04086808d47d6582c2f655e2fb6512a002aad57,
  0x9dea0a7947e9dd332742934dd576afd60ac330deb4814b094e654a349699a440a2000068054c49dea0a793050309d683cc09832bc180498fd3ba6629350a9b8514c511d56eaed5fac158661ca27ad206482584a326024800,
  0x6dc10401b677e44acc9b7e1660000600d0501c4bf9391c2ac16aaba12e70841d23562c583f2c556429c860a81a6be005811124c858b9e304e221928911100024681a01531277a829e4c163e29399a9d4244fd0900000d4c4,
  0x28817c1f87049d47d5810701e0406e8972fe571932b13f0b00a7a0b1a41fd93ab604e3c98aaee5ce0e82017b1c42cd9703982c28dd68d05a678d5e83900011c1fab012eb00a251f01eabcfc07f56c3c8081071bac98a7ab1,
  0x522498bb1404e85992a3e4390c21b19e07200157abf08e5102f83f0e01a03651f56041c078101ba25cae3265627e16014f4161fd5b0f25dcb9cbd9801d42a020803626d91f812b320df45c80051b2ad37cac110abd5f847,
  0x1531277a829e42894b4f704aaa14ed7aabb236afd600909612b24929a2c1225618fe9b94998294d3281cd079faa1655a779582e40600d0501c49c8e1560b555d09738420e919be562c583f2c556429c860a81a6be005811,
  0x9d4a1c2480060b310054ef5053c80d0490729763fccd9dc9352427509081a484fd91aaa92c4910720000d00a9893bd4130598a23aad83995a122664e84dc9d2aeca4abf586b0039000a594ecf709000182cc511d56c2481a,
  0x144030068280e330427965272ac12e8bc5aaae84bc7b1064fa91ac0540da83f0430a4b05b792a1b8ba8290004dc9ca698b9000aa84a80c01a0a038939560b555d083a466f83f1a137eac8340460d8dec5100052ca6e9bceb,
  0x5921255501e5d2a1c29282a6f1fa664ff12a2892aa720180341407198338c2796d2ca4e470ab0178b555d0971064fa91ab16d41f962ab214e430540d301604402b217ea75c0280050eaaa4580a17337939a4d9a732a44895,
  0x98b38535cad9800e53aca894e9d0290009432813a03900002982839a655ac0f2b55d331402aab96338535cc000a00182839a6407974d07ad6ad662cc298923656cfd48f38658aaa9200140280000b1fe66a4d00a00005532,
  0x7584f43b12f70a2ec0029d9e4a223ea569cf3bc0600d0501c45e01309e4e5582d557425c4193ea46ac56007e3766c962ab2582329910640d64a8933786dad58399721a8cdc5d8004e938e6eca748a9d94ec8992e92051000,
  0x2880fc2351f56025d589f85801ac6912a24ccb46b00053b3c94447d3cd3bd2b2509033245daaf57e11ca205f07e1c19151f56041c078101ba25c653265627e16014f0d63483f92a24cad8791105dcd586f16e2ee388222c6,
  0x14e2a02d86b25449869af86c2d99ab0110525a8b90f66290051d0da001334cc10401537a5429d4bb3de6e8909e4a223e8bb91725c6b00c01a0a038939560b555d09710748d58ac00fc1a5592c108c4a89332d1760015f847,
  0x28817c1f870a3eac08380f0203744b97f2acc99589f858053d0587f64ead8138f262abb81d040200cb96989142878ce4bdd1760012bc7c53b1f80600d0501c409956272385582d557425ce108327d48d58ac00fcb15592c1,
  0xb611a8fab020e0406e89764c7e16020b3e48206907f2544455b353228471e88da0013340525d50b40c0c2821b4002565244eb335482e99de661569040142ed3a0a29c737522a7653a99244c978fd3d92bc811b4abd5f847,
  0xa4814a564c5330ab4820da3832864f9055009f24bcdd94133523a8991b3414ea888fc3680000533002a92052958ab4824c55d29d677ccd5202ee46cad48f22c6d0909e51ee4ba824c896281cdd10095557abf08e5101fca8,
  0x34a9b48100098b26015a47072408000daa0e02802d240a531474a4893123d238a29bca767b8ea53e35a4c8ec000030068280e22f02797a272ac16aaba12e20c9f523562db43f06b5643a8004c19509d93a4e31d200005005,
  0x1c4cb9b0214476009698c221d3794ecf71925ddd60ea0009d0804e321c00283d240a53156d49891e240754991ac408000daa0e02802d240a52b26290299a3a47625d4914056d48f1203aa4c8d61d800283cc520492260caf,
  0x57ea767bcdd8fa190bb9e6088005b83e925e35cc53856b89f88780099a974052811d53be7948055eafc239440be0fc382880b693a8fab020e03c080dd12e5e8ab3265627e16014f4163483fb2756c09c793155dc0e82016e,
  0x98b30a778909e5201912882dc559b004608325dacaa022844c1c90f9bc9d0874e35a610cb31c96e2fa53b9d999443c0004728947c081071bac98a7b60416abc1fab012eb00079f80fead8792e7150c4c2faee1a44a958870,
  0x4c8a9891c9d908a22080fd22cb4c870bd71aea85b0a0188e90894792b6280002302da75ded11600011ca251f20e0406eb26416abc1fab029e25d6000f3f01fd5b0f25ce2a18985f5dc02869126254afd5886b0e11ee66cac,
  0x64e09d8a84055e53d6000f0fead8792e7150c4c7c83a65c349770e28f72b0ab116224b4c50a368de81e45aa016d2106b0b173a284000975111f5d61e61882d8004cd07425d5884065c8c0b68a858038a3da749c737522966,
  0x56c09c793155dcb9c1d040150cb989a1d1f243cb68a09bca767bcdd0c85dc50c9d1ac118abc7d6c0a202501b00d359aca702327d93f11391715d500046b80180029d08e5128f8102da0fd580973f0ac55f85f1ba41d9320b,
  0x510a763e81b00138e6ea4553b378250000181c558097562034141395744f93a4d60a89f9b501b00131666a5d8f72b26100a55eafc239440be0fc3824ea3eac08380f0203744bb265627e16014f4167c8358d20fec9c95126,
  0x1501ac930d35f0db40581105224990b175d8b297f00e04e4e8a4ae764a364be48b19e06e4e95622c241d4ba315c06c0000d050030389395744f958097562b5441d230fcac835b6d580b049312a382119969610949d00dcde,
  0xfc431590e158a2a0538d3016bb09d30393b2123e15651eea5d18ae140000760daa0e02802d240a52b262cc299a3a52e9021d40180600d0501c45e04f272385582d557425ce130d1064fa91ab1580c583f2c5564b045390c,
  0x54033c501c108ccb5269613a288e405322d05c85089a15cf7ce2bb13ac771fa0a000003038ab00500349caba10748d6a93e0fc431590e158a2a0538d3016bb09d33c7521b05080091e03038ab00500349caba10748d6a93e,
  0x2202d9080e5ceb28af95e9802d80000c0e2ac006828272ae8e13165aa20e9187e14eb14708a85f0248862b21a602d8b82764a25d588116420398e2e761a0a57f2ca580b049513e8f741e565246da5e8a497c95f23c6cc8b,
  0x3832841cc844e8991444cb1fa00260caf34a9b462000a4814a62cc201803414071272ac16aaba12e20e91ab15801f9592c10d64985b0a009e13a600a0000034140e10181c5581395aaae841d230fcb14542b212eac4538d3
]
private def chunks0RL_5 : List Nat := [
  0x6702c5699d122f3b8bbc124e843e6b03a0014c8b417281e44c0004728947c1fab012e7e0690700be040838dd64c53d6000f55e1fd5b0f25dc379630e2a4922db28cf26adf439ba21b84dde11120009fcfb46c21e0023dcc5,
  0x8f628157abf08e5102f83f0e147d5810701e0406e89764cac4fc2c029e82c358d20fec9c932b604e3c98aaee5ce0e8200e2150cb9898f92048747ea6d49a59511c8093a358ab9f208c4494c2079ef1f69028844c8d051913,
  0x20e03c6e89764c7e16014f0feb9d5b0f21460007090705003c6eabf0be0fc3832608cac0a7a0b12ec4d589e50d6bb9b29571400023f840916a2d5047c99495020000508a62768400000146d5070363107600aa4814a564c5,
  0x6bed58058291243918baec5fc500a4c4e3b6750780e4000034500100180a0388b609e4e5582d557425c4193ea46ac5b687e0d6ac88100001aabc1f8a35602a00800001a0400680002011ca251f020001578472880fe8fab0,
  0xe0000f97293b4f12ec81592b0c7fcf35113b8722bf08e5102f87000e1183251f5960b0abc5f6c43900000d2d036c060280e24e470ab05aaae84b9c261a20c9f523562b003f05c58aac9608a72182a0230640d64a869af8,
  0x27d48d58b166d41f82aac556429c860a819e34d7c00b0220a44932162ebb17f31401c7441393a292c71f7b251b2715118a11342ba043b148a7726c9eb16a8e9d700700007e83abf0be0fc3800708cb2d5815712e4495886b,
  0x560b555d09710748d58ac00fc1a5592c108c4989532d00e0000681b2ca3b2628051b541c6203a4bb1fd26c9d4da02a920529581000fcc2916a2c810db2e43912c25499401c060280e22d8279391c2ac16aaba12e70986883,
  0x4b8a2e76c7c4c8aa28f01b00036a8380a00b490294ac98b3087601b1880e92ec7f08001e8f03953a972768070000341d00a00b490294ac1d806e628daa0e3112e840a7807e3fa4d93a01d424f3586b26410d60180a038939,
  0x54122e4b84057e11ca203f08c16e8fab012e7e1600d22424a888b531420000680c0501c45b04f0d44e5b6aba27c100004a193ea001d00098a311369c193e4164ba779329500dc7b909339322a05033b63e2940360026125d,
  0xfcb15590a72182a06980b02202590bec3923900000d2ac5e957abf08e5102f83f0e028c0805b0c893a8fab020e03c6e89764c7e16014f4163483fb1356c794cc9091eabb98516e476851b00025a6324f70b50012b14a1e6,
  0x1e3759314f416c4cf2aee2ae5b9b00a1000034bd4ac0180a0388b609e1009cab0916b555d2a01064fa91c7c6da1f8d99ba3421615906408cde02c00001a5e8ab0b50180a0388b609e4e470ab05aaae84b88327d48d58b6d,
  0x1c9264ab0b56c137820844234d602200001a17c23944a3e41c6eb2629e03c0820b6267957707057e118abb601c800006cdd9ef33540c809e541c4847b9de5e9402529bc286738e49321615f84728817c380100b611a8f907,
  0x642c5d8a00e04ec719283416b2652c2550b13780480001a5590a1c97b82d40000d48f1ed324dd9ef33540c809e53bd57abf08e5102f83f0e00402dd1f56041c078dd12ec99589f858053d058d20fec4c952b63ca4517716e,
  0x1b401e7e80aa4814a5650795b23662a470373354097a9851ec484f290099260cf79ba2842200c0501c45b04f0804e470ab0916b555d0975407084193ea46ac6653166da1fa78ac556429c864e715034d7c00b02202414892,
  0x95a9728cc8da0f3054500901200139a6d43c06c004c501469536ccd4baa4e542724ed32a71a9b4ab1f8048000140169205298b2b06d50700f23656cfd48e06e66a819de0252ecc1950a293b4db9c6a7d2ac7e00e00006805,
  0x4ea06e6fca1a069b86d00001401d55c8d98b2b52380533149004d039fb4a69552c0b0a3666a754f2b74048009174b82c00001401d55c8d98b2b523805a481495548b03733404a8d01200262805015490290070373352eaab,
  0x48f1ed3200a55730a920da99b37544cef9e5201432823cd40d4d8809bcabd5f84728817c1f8700209c92a85ba3eac24490701e3744b95664cac4fc2c029e82c2b0d20fec4c9511a56c7948a2ee6b05b820b601b400155d24,
  0x3722e66cdd502a1c1d0903cd3054daa09bc9c82200c0501c45b04f272385582d557425ce108327d48d58ac00fcb15592c114e4305405625446869af86d4d600581105258d90aec6280bc0713a1f4c720703700e00006cc5,
  0xa461f9628a715034c2900001a03c9cad50e5494a20970e2b295d083a46b003f2c15963881d0009029612b49d06e001eb4c3afd38122a769333052200900003402d2401530a6285200eaae46cad48e0263da641b541e7eaaa,
  0x7e02d80000d0e4aa82f80b0180a0389391c2ac15d2d512e70841d23562c583f19a022831628a7642ca45400e39a78013b254388fa2e8b6000035592bf0180a038939560ae95f0820e40000680c0501c49c8e1560ae96a883,
  0x91a01540807aa89b4bd507014aa94383701337a5429b2b89123e2584ad266458904ba2d81d05255e11ca203f0e028c0851f56041c6e89764c7e16014f4163483fb1356c794cc9095dcc2871180477058533ad19ab4ce69e2,
  0x5942a09900e5cedc8b38a80012ad5001fa4814869aaf08e5101fad3a3eac0658b112e33cfc2c01a4445c3b8b2443b0004ca8f89dd24cac1b40000683a0a404023944a3e41c6eb26416c4cf294f2b85e8e69e07e034c0000d,
  0x9929406d00001a1c85b4ad91a01540cef00f55136d07526a141b8099bd2a1212444bb2ac6d2a89ef3754f8644fd2652c0469183b02f80b0180a03885d272385582ba5aa25c4193ea46ac43f1bb3426680885458ade176321,
  0x152fd23c8b8f6101320441421000000d95930403d5400a9b4bd00a5513746d2a097e91c50c8b0881007800001b41c484c100f55002a6d2f40281bbd648930e4ca589191f1544dd1b4a825fa6a48e286458440803b00047b,
  0x746d8cb98a100137a60cf79ba11123a5094c1100007201a191914f29df2012249908c110060280e24e5582ba5aa20e919b4374685bc0440000342385f0e00407203a2dc5c565ae82767957704400003660807aa80153697a,
  0x8e5102f83f0e028c0851f074ac0838dd12ec98fc2c029e82c6907f6264a95b1e52123d4882ee1f25b8f63742102840007201a190060280e204c29139560ae805ad51064fa919b40fc6e8cd3796f0b15761a10e64b06793a,
  0x7e1c051810a3e0e9581071ba25d932b13f0b00a7a0b0ce3483fb276264a8922b604e794cc909220c557730a1f2d507116e4387b021bc86b87bc7e0e71ae612364107beb4c4489f31c2240007201a959914f29de19050aaf,
  0x3cabb8b7089900391224990800012f8055033c403d544db37a794efa4891c50ca69b69dc448890000343915c2f4030140710a44e5582ba01625c4193ea46ac4cd011642734f03f113e000068724a0958ae55455e11ca205f,
  0x9ba95528056932dc50a9638d10581120846e34db62b35a612ca408c3dc1100007201a01540d071502426080a9df3c94132216d2b646807aa89b66f0ec4bf2b25a8f00801104f84728817c38010a3e0e8838dd64c53d05b13,
  0x20138c6d2a02101102000001a570bd1cd3c0f802580001a1c823944a3e3759348d07eac04b9f802041d05b1358028d5787f56c4247c9ec0be0e8ccb0a4761c0a79e55dc5b8690e264eac52725695a91cae5544da5ea924f7,
  0x5033bc03d544db41c0548d95a2d8544f2120c89414c10800264047a06e91d2b25f97f2325a89f55e11ca205f07e1c051810a3e0e9581071ba25d931f858053d058d20fec4c952b63ca664849105dcc287ca1c4767b025ad3,
  0x5622240000d01541c03d5400a9b4200e95025e81d0525a65100813ba3e41c6eb26416c4cf2aee089261224825113c679483902a152b8a011200039070014aae778d69329124ec8349043a534de4a0a766e84400003439005,
  0x57402d6a89738548ccdab162c1f9060a7652c9413883000031270470000342380c0501c49cab057420c0600001a02a83807aa8015368401d28711d84b11211c060280e2385580ac1180003924e11217c05871642ac008897,
  0x1992d0208506c835168831148d5604906080000238720e21495800b12ec855881111800041a1c47612c25800018230448831120003900c1065102f83fa3eac04bab13f0b441608259620c0000d0e4030238280e21489cab0,
  0xe42302fad306c140230890000340607208f41c03d5400b4900517a4daa04200e92b82244806c50a9742588c28817c1f87002147c1d2d356041c6e93b19c25d932b13f0b010586b1a420993b136d8498139e562abb8c0340,
  0x1ac1101bb0393b20cb2a515264402d96e6e2d582289f0000340607211817d6993b074040a251f20e3759320b6267957703f56025d604fd3f0348932b10d61c155c8f904a2278cf2907205420462aebf52b91295827c0000c,
  0xaa80282304293b20d24288904110b2a5108ada4220000180343904700e10257a599df23d2200a9faaae83d5400a231579440be0fc38010a3e0e969ab020e3749d89764cac4fc2c04161ac6907f626498952b63cabb84489f,
  0x882806b15758920a794f15087f918c812a0bf4894ac0880003900c07eac1578973f01fd5b2c028947c6912a24cac435aab93b20d2ba886ad208880a00000303900d08e17ca251f20e3759314f07404105b133cabb8ae244,
  0x9fa7e0691265621ac382ab91e2806b157904a2278cf2902a117ea57958448508000180343905f28947c838dd64c53c1d010416c4cf2aee0140fd580975801027e9f81a44995886b1461c04f88300f2bd2ccef91e91155805,
  0x29e82c358d20fec9d89926254ad8cc9096203e45081208c10a4ec8329a9212ba889192064125f2212d5e5a076d84d477b820e80da5f8cf766110220000e40300685f28947c838dd64c53c1d010416c4cf2aee07eac04bac0,
  0x9df2be47d2406d27641a484ae5602d9b297f231b334719e524398d97462b00007202611a4e8a80000340607208e01c204af13e734ae25991e910054fd55741c02d2455e5102f83f1460428f83a56041c6e89764cac4fc2c0,
  0x54ac5600825d8830358115824e994afe628498950a815868596c825113c6794814baa102e9705fb2ada3876360b9042c23048decc8c5d7e287d19a282c25ca078240000302380d0e42a038ab00504e55d523104b149f2d5,
  0x880003929d9ee1907a8c966e1100000d2b9550b29cd1067450e2237be1000007201811c06d0700f5500280a0813f647caf5569112c95c8f53bc4f9cd106870220280e21481e80e272ac15d00b5cec496a89761a4fa9199b,
  0x6204ecf2aee64e09d8a8d20e002a7eaab8fe9368388e1434caad55dabd5802249d6069210a9ed4a32325309f4dc9d829c626d233c0b3b68aa290a61f58d0e620da070e92d00b000ac32884f8000e455c588449dca21704f3,
  0xa600db48160001c8238460841164ea484a2da42100001a1c82380c00a01eaa02499a59536caf0802301fab012eac4a251f0beb4cfc0825a28711195c7be73e921d0310040838dd64c82d89ac0146abc3fab62123e41d199,
  0xaa823802d240140923fccd4da934b2cfd95e5702008c55e5102f83f0e028c0851f074b4d581071ba4ec4bb265627e16020b1a41fc4131356cb44f290943888d770e208428422016a6556a4ed5d490946af4a6ac09d04fc07,
  0x620c9c13aaf0fe1c1b012b280dea121b0166000068727ad30cbfa8d4bb2fc820b30d82840007290127546a5d08d2fc820500a00003924404895e4049d51a118820504bb2fc22800902a4d484f2918a181200001a03039007,
  0x14835c000971ca739a74ac8184a5558cd2fc2e9d68d3000f86289c416c0000600d0e547c6e90764c82d938272a84ad9e93d8481d67b8253606dc33b840ea0000680c1c85128f83f56025cfc05f074040838dd64c82d89999,
  0x97eab5050b30241045b1933a10903999f33b074430750860480000d0e4032778c22dcf5a61d7e9c025d600e256347d689071bac9905b13aa94903a8d31aece894b326685848691c8128ec5238a0ea0005d09c7be58604b9f,
  0x2c01c44070aa8ba6779984eb334283d69875fa7005f2760e808144a3e41c6eb26416c4cf2aee2b80fd580975627e0412d1122b0051aaf0fead88497f4383487140d1433c8804a66445b8724de014114ccb1064e09d8a890,
  0x104b4448ac0146abc3fab62125fcae21c1a417c9d83a02041c6eb26416c4cf2aee1c5034385544eb33574cef330028280a19e4c88b72821c81d44801292e9a8f92ad4151c4090002093e956aab9f21d40000d0181c802d24,
  0x4be23e4624991b2214ea669bd226652530a000155c8d4ad1f14da669bd2266ea5511e000060975804265640c556334bf48d82ceb52b1103d88ec8188f8d4e284c8500000340607200b4900b0071100fd580975625128f9f8,
  0x1bac9883a0b64e25cfc07f56cac4412d11228702f93b074c4cf2aee5804247c8d21c466174845024141482ad81b3bd359ce97ef84361e36dc225eb4c3afc1067011da292267baa44311f12b08f0000304bac021303666850,
  0x1c50347cb270a0ab4478b391b22155a9d1772265f84623a0480001600f55002d244eb335482ad5d2959238378f92fdeb2a49875fa6f4e04ec2cc0000c01a1c80b007aa80169227599a028bf95c110abc5181007eac0a251f,
  0x14660282ab4e938e53a7697e9a85d8750014a43a850000034060720240280299800e05aaa5245d29d66688808a0fd580975625128f9f8104b4448ac0146abc3fab62125fcae21c1a417c9d83a02041c6eb26416c4cf2aee,
  0xa3e0e9581071ba25d932b13f0b01058d20fe20989ab65a279484891476bba0b0e216c00003d5400b4900b275950028cc05099aba556a900eb23656d0306e2cdeb48b9875f942ce01209164b88f00001eaa005a480593aca8,
  0xa480593a80a330140094a899aba6778751a6a36790d900011c0680c0501c49cab057548c410d70000303900d28817c3801027747c1d10e20e375773263ca82d898d300003406072a485fe8197a100abca205f07e28c0813b,
  0x4ba2865f8b34ac9da4647c9bca6c0c00000f55002d2402cba646a7599b3c9498377ad30ebf4e051b2b4051980a12a00c2454ed40c850870300000500533005828007aa949174cef4ea0486c8b6504060090001ae01eaa005,
  0x1222cc0004850537a3f2740942840000502c04828007aa949174cef01406281a820300000600da485e84005f5a6780419ff4761400000d95b2340500533005828007aa94913accd5d33c949a8d06ef5a61d7e9c0060ae088,
  0x904d5a030f700e0000600a00b49003d5402cba53acef99a0480c2ab1422ce5408f0ea9d2464ac51b374254a74933c94ec895112085b08c5a617c0280001a558bf9e310672448a147ba2d80000d0185fc4405f5a678c41abd,
  0x240027788c01401ce0a7599b37922ce34e895681c95a534a9410b6a593c81228d4ae1600380008e030068729de1c5580975804a95888c1060a070a4301cb9c4897f00a02a3f4895042da81c9d150aac3592651095cac0d1,
  0x8c6853accd0240592c018a06a094b4f29eea4d5447c0240000607208cac04bac0254ac55586b24ccb40c00011820c488b6024090090009112554e816000034238282721c55d1c211820c70a4342e95e4028d0bb0c9a39b1,
  0x2721c55d30d11820c70a4301cc49580975620a57f5235aa4e8e131627c8592b4068f12746a1400daab5e237729223c004ef00a02a94a8252c132794f7526a35544978f89583a80008e034060729de0a09c87157548d6a9c1,
  0x5aa4e84608312278ccc17f01401c0907516d2764194d4af40c1229d5113b40380008e0303907156025d6012a5626600280a8fe0583ad035561ac930d111e092462ac92e36409b560ea000718d41ecf746c80001811c06828,
  0x240000604701a1c8282c158a0282f80b0501c4461391c2ac15d08301c29d2189727c66d892b15d82480882962ec5003ada5d2a245b4dfaa870650ccd93a9b92bd035560e6464e14f927c0380008e034060282721c55d523,
  0x9182ed564e14d6412540a21c6000054dfaa870650c894dd40d3a29d9ba368002759bf55250a6ea06aac1cc8c9c29f24f88f00009266a75aa94203a800014b6974a8916d37eaa1c19433364ea6e4af40d558399193853e49f,
  0x92a3b0002749ba1294ec8916c95e4e8e3000030280075a6048050757ac2da6188f1b42cebf4a89c091537489a06a753a4dd1b40006d47f9de660054c51c740e4ad29a54a0a964f251a9742c4b948e368004c5330014052ab,
  0x4eb37eaa1c1a11316508b64dd2240b5034ac0e53a0fd9a09700380001a0306d05000eb4c0905228947c6eb2620e20c080a333002a668ec55638e540b398b2845da6b1c600277d03a534a94152c9e4a4d46a313fc160a8256,
  0x96499942cb19160482f8280e20381e9391c2ae96aa3ea466fa309a11dcd30090000181c823a8252d1f823068582b14292cb07e1c06f17b2aeac170b6412e2c87105a562e80310c018ad0409000018028280075a60486d0e3,
  0xa466fa309a11dcd30600000182316985f0c400059a5d98a1680007208e0340608312278c03b054eb3357480a9893bd414f251aa4c508685825fc02a6e9c136e71a964faa023f4bf9941192aa5d9246a5eb0b61b35fa44495,
  0x1433c949a8d0b52a1374db9c6a59400628fd328f18830249544887516c36644495546a16460c0074149659440e0040bdd1f20e374163268be82d899e53c4fe8038000e411c0680c08c20c2f8280e20381e9391c2ae96aa3e,
  0x2041c6eb26416c4cf2aee1c46658809164e09c5187055e5fcc99e4918aac0d8cd5553845c3a69404b8a11534fb09e0120a42b22c0d8001ae2063f2965513dc090000e40340617f00a02960807988c14342e94eb3be66a82,
  0x7323270a7c93e06c0000d42855a0105a00003423d54984c151d97a212854f6c0225854e18c198124401109b698d0820841000034060724eb55250cc598435c1fab012eac4a251f3f020968b0511e8ecbd2c01a417c9d83a,
  0x8a21d40029050f23020800018034390071ae5128f83f56025cfc05f074040838dd64c82d89999620ac4412d1122abc3fab658028c3817f00a02a3fccd4ea23e6fd5460a704bd23b98b2845e853036f98c78ed0b527420aab,
  0x1bac9905b1358028d5787f56c4247c8d20be0e89d805912a6c65aa89193de442ae558790320f52207b0f72bc0eaf98768750000300684728947c6e90764c82d9382707eac04b9f81a4b00952b10be0e9e58226ecd5813001,
  0x74040838dd64c82d899e55dc38838005014704230b12ae9d5704f251aa1655a5d95091671a554e9221d02a319b2304d8000180343901b0831f0bf8071ae0fd580975625128f9f8104b444897a014a241223b0b53bc08107,
  0x293a0bb9509ac208000181c80680a036a24120071ae0fd580975625128f9f8104b444897f00a5e91d85a0831f04dc890eaa6e462ae55925c1200001a0303901b0831f144cef00e35c1fab012eb00a251f3f03482f93b,
  0x9bc32d544f77583d41200000e0280da899de1d63e0129880904784103600149a909e523143075000030394ef1ae5128f83f56025cfc0d2580ac40280a02540d5586b24d23068aac520a8e5fcdd4f410667841000a0809012,
  0x24c01555ab10d6346778120493c946cbf08297551ca89ba9d012000014aae7ccac4d69aa540a20820000680c0e435c1fab012eb00a251f3f03482f93b074040838dd64c82d899e55dc38851aaf0fead8848701845b94410e,
  0x28947cfc0825a2244bf8059c29a924a669101152b85a9512000aa8d97e114004ef1ae9d6aa1ea99f34662a734f8a02564a04d410400007014aac12275aa933c1ca7c9c32b0120000181c86b83f56025d60144a3e7e06900a
]
private def chunks0RL_6 : List Nat := [
  0x50b2fe45a460ea0000680c0e53bc6b85f2760e808144a3e41c6eb26416c4cf2aee07eac04b9f81a4b00952b10e13c9911009c138ebf2800ac469eb35b06f208908750000340607201401e778129886600d8d707eac04bab1,
  0xe401c054ef024092818411ae0fd580975625128f9f8104b466223b2f406c488102fe0167ccac82a1165b07598a91931c7b51aa16458450000303900d1ae0fd580975625128f9f8104b443aca82c0872048750000543aa8d,
  0x5c023c0000d0181c86b83f56025d58944a3e7e0412d19de04a625034765e9600d20be4ec1d01020e3759320b626795770e20e0abc66aaa5361d645a8d9e4c8a4016e0b43924487500025d2ba56165225d01570ea0000680c,
  0x4eb33c1200001a0303900a00f3bc0901b1ae0fd580975625128f9f8104b444897f00a0928187508aab9562a311e95d2b4880480000680c0e53bc6b85f2760e808144a3e41c6eb26416c4cf2aee0e122e4ba8508c2c4abcf2,
  0xa3e41c6eb26416c4cf2aee0e0014050120493c422a935213c8f52864eb3e6560904bf2a0804e09c72943aa6354d3163ed7e4b0959eb49d0480023dcc948c9e25f87500001c6bccd9da9d5541ea9dc1140001b0491fe66a54,
  0x4761d422aa197e23d230450001c80680c1ae0fd580975805128f9f81a417c9d83a02041c6eb26416c4cf2aee1c428d5787f56c425588825a31f52c25693a16a448c91eaeb02280001a030394ef03601c6b85f2760e808144,
  0x501379210c91ea192791ee0ea0000607201b3bc0d8071ae17c9d83a0205128f9071bac9905b133cabb81fab012eac4fc0825a22443817f00a02a78a935213c8612822dc7a9434c44eb3e6560904bf2a069900a0736e7197a,
  0xbe4ec1d01020e3759320b626795770e2562209688a30e00282d8c25045b8804c49bd2a25324253a0589fa1d9925e91db9c812990a9cb60b60000680c0e53bc6b83f56025d600a355e7e03fab62125128f8d20be0ea6dce3,
  0x7eac04bab13f02096889155e1fc692c00e05fc0280a4ae9585924f0ea16e7928d4849c929a802cc14e41c7e54a19c924bf48c976564a73c89912e0d96e734099b8672467c2d8000181c8068d707eac04bac028947cfc0d2,
  0x9f2a084d80001a030394ef1ae17c9d83a0205128f9071bac9905b133cabb8384f2644a08b74c41c86624b90412023c0028d5431ec3a80001a0303902408b39a654ef03601c6b85f2760e808144a3e41c6eb26416c4cf2aee,
  0xe409022cca9de01c6b83f56025d600a355e7e03fab62125128f8d20be0e82dcf79baa013f4de4843247a8649e47b82d800048116654ef03601c0280a0b61d44789b97f25d2ea5395016c00005014ab952cde4e494c0ac7e,
  0xaa8c14e0a5799b31650c9d4a89b90f26a07340cbd23b0b401c0001b00e35e778248ff3353aa54aa87a90f4cf98b3c92d8240000900d8070141166505b4ea1053e27f4a9550e0add9c522681a7202c0e6562490480000680c,
  0xe0140525703c8792681b93a11840844a0606c00257496bf66081baa928670a7d940078000d749a9b64ecc410206c0052403c06aa101a0000303900d0145fc038d72880fe8fab012eac4fc0825a22440d8245d2ae144cdf,
  0xe435c2f93b074040a251f20e3759320b6267957703f56025d600a355e7e03fab6212348380461021128181e0000680680c0e435c2f93b074040a251f20e3759320b6267957703f56025d600a355e7e03fab62123483847f,
  0x680280707206c1201b0015510f4c594338535ca09829f41c8001af1fc0524d0489b6622061020900001a8fe9369900700a02a5781e93a81928a480653165308eab5576af56013e9d9374bfa06ab155c8c0480000680c,
  0x9dca09434f38f89714bc7b1700029bceb1440000280a0eb3b952a969ee26c002825233cc3a8004db246482aa0b600262cc195eab936c8c556aa8f849008a0015a840ad72bd3684400131670a6b9832bd5726d9192c955841,
  0x560ae97389727cac40886b594db4be0cb0013ce76ac35311ee9e0c000011c3947f49020c0280a52d4aa7752c50416279aac518a524647b8f8a5c4a8710a40381eab05ce25d588110dab281798117600262491920aae59296,
  0x918ab2458c0510a3a7747c55032ca205f07e1c0518101ad47d65ab02ee41c6e8de2ae25d932e15627e10592a24c3883587f626c9dab2b604e4258a8f91f081e005204661040004701a1c9558830501c42900e07a2f027939,
  0x20e3746f02c2ae25c6533764cb862f9f84164983fb1364ead8f29cb3c821484bed1f23709b94c40ef0a2698f0580000d00c01a1ca992c914401c3104498a20d60ac58fe9340280a0821152449d08c16c5c1980642ee81aab,
  0x560b9c4bab10221b56502f30206c0007201a0300d47f00a01c1ca4d0361052bc9d08d4c9648a20c411262ac158a02a6226d0652bd7ed035572b15648b18032d4428451c5102f83f0e028c084ee8f732a8f83a596ac0bb864,
  0x9132c424844000034b6965106744eba23460f8c1600003411c3900500e0e6992c90151fd2681b0c420c224c51441052bc9d4b00b04da969833b925a829e6a214a4929946601952aa581615628c9591ed4b8950e21480703d,
  0x466ce08981b0000680607200a01c1c81b058230a251f07eac04b9f81a4b003100a10211657a8140d5ad26ab508889270cb208a0000d00500e0e40d82c118028310814b33153584449a9224e84500006a992c900e0296d48f,
  0xa0281c9650360b04606255e5102f83f0e028c0813ba3e0e9581071ba25d932b13f0b010587f104c4d93ab65a2794139094468c1773151f2116622da4da93657d034b2aac35cc54d69225649d5581185895791681e900a4,
  0x55cab25fa4893a11a45a7a0645953f96d05897446062992abca205f07e1c00813b1c83594c51f074ac27bc7d20e3744ba8851cc99589f858135a3e20b0b23485f8ca626795770e22aeeadb39740640000d00d0181ca99007,
  0x9ee0900024d40d27536caf4b29226284100006e3fa54048090000240820900001a03601c0280a988b6936a5449b2be81aab918ab9564bf4912741901e0820c80001a0e4034064c45b493403a6d95e0140da5401540d55c8c,
  0x12e4fa9199b5626f4d0aec0dadec179380640000280a5569d25604a55925c1200003401c0280a0369fc1255460a7064f4e2330b693951b4a831082c8c490ab24b81b000068038050140c81202c1181884084191326552a96,
  0xcab0460cb916090000050154a94b52c9ee1615084500006803b0499a97535805014054125034dd4aa71d2c0b0ab13c03e9a4a0a4204112a230190240014be9804100011c3900d018119560680501c429139560ae805ad5,
  0x99a0140525998a92135a5d8f6092624b15572c9324f79baa5a6f26e4fa1664bc844f0a0a690240013112ac9208a230310810b20000688322c1140001a0373352ccc54909763da6b00e01405198502c10124de08b40d55cac,
  0x98a23aad80a9df311410059b738d4b2789d027eaed60abe0900001a00e0140553259206e668594b209262ada91e9ae6204496212543cde1729b9392c32f338e651974aaa9a4401b00130657ca85029f6624e34dc1640001b,
  0x9bd29a7b82554aaa24ccca8f893c4a8280e2148460d70ba0389c8e1560ae80588339ab056a8a748625ce130d27d48ccda1c308f89892b1580c59761700220a433924274b297f37530251e073cd44250e040240000680db05,
  0x91f3340dcef00a029415299e41112ecc5096230310818fd26426049001306540150880000d00700a02a620249832a13ea6e9c60900000c08e0343901a99a01e4781b0153be622829e4a1549b0500a97662cab2b80913749c,
  0x5965dcb71576be16c0001a04866003c8f99a01405104a369e143a9b99479939488484a86648590000681219800f23e668050140568da87098a954dcdd910798260009bd2253ea459c6130000150993780a800034090cc007,
  0x554aa23e0462f40a03885211835c071391c2ac0058833c0b1560ad5574c3521a3e12e2c89f523336aedf3b12580684d92ec0ca4fc088920524a8923786bab298b98d1d65e1ba94583f164a008d66e214000720c81182f870,
  0x4f4a013f4a648535935b229932b150aaa916215579440be0fc380a302147c1d2b020e3744b8b264cac5601f829e82c6907f626c9c9f92a248ad8f282705a425773151f25b871157202065ff0ad1f0e1c0c80008e03406072,
  0x7e1c051810a3e0e9581071ba25d932b15807e0a7a0b0ce3483fb1356c794cc9e4212bb98830a2dc388aba3b43ad7e9040a2ee8209702586e5ccc7bfa10a0000d00d0e4031540070992642302491f3340dcef00b32a3e1e6,
  0x53a118bd26410a0a03885211835c070bc09e4e470ab001620cf02c55aa29d5d30d4868ec3f9b427d48ccdabb624c71b6bfc3424e8328110521a9bc31436c9061e87d270ea60709a0ca00006872018069560462f4abca205f,
  0x14604042d1f56041c6e89764cb00fc20b3e43483fb13254ad8849142323e5e71f60320002380d0e40a0388521180385e04f27238558083574c352189727caed738110a8b29b51670a80000680c0e411d43a5f958ab25fcb5,
  0x9e4c882c8620b620c1400e07a4e573ad514e4f1849a13646e9bc0590001c832046162324613410b20000d07201a0302c8070992642482491f3340dcef00a0294e819526a1d2fcf26452d6562ac4f52fc32cc90a8abca203f,
  0x1460405893ba3e0e9581071ba25d932b15807e1058d20fe20989b27248ad9689e504e4251daee62a388abc037403e0633870b60000d00709926647ccd0360140ccf79109542ca854ba90a55a780320003904701a190234ef,
  0xa3e41c6eb2629e0e80820b6267957715708c2c57007d0000300687208c230311440be1c0080b127747c1d1071bac9905b133cabb8abae00ca0000d00d0e40315400791e5e8052934bb1f262a58096230312af28817c1f870,
  0x212bb9880e22ae5b87235f2662143b3360e6265c94032220fc0007201a030a251f07eac04b9f80be0e8081071bac9905b13332c41600a355e1fd5b1099bb38c231c1710de13219e3410d1e00fc10a0000600d0e41c02f944,
  0x3300e0b198181041108ade2702140004701a0a09c871574c355d8d714e3845e40e070904178380000343900c0ca20e6e84655e5102f83f0e028c0851f074ac10e9071ba25d932b15807e0a7a0b0ce3483fb13248ad8f2999,
  0x418684d92ec0ce0458a3476f04e9651b610a2690708d7521f0822ac0da0bc0c80014a1f21787c000068060dc2c65ccc0ba52082e85796c716d7c6a08d000034390470341c5580970a40a09caba61aaec08aca1ae29d6a8bc,
  0x2a82960102a000068068470e401c2649908c706478242f46626681b9de014050199c7374252450b73c99105904a1944184b47730a6283f0501c4290d701c2f01e93956002d73b12638b5453aba61a25cc193c054c24cdabb,
  0x181c806ab15a148c142d11468710ecc5062000390470180341aab012eac4231c12f46627787e342b04312cb10612c2f80b0223d11d83198a0a18e80e1780f5651514d69749cb1c6d41527909a41c592649b2752a85a3904,
  0x12eb42918280be37483b26416c9c13b155ae3e00831358028d5787f56c4247cc5f0e0510e0ccd9de9ad2e9f29e4c8a3616e3ec391b8cc91324bc91b877801e01f8000fc4e81e03c0000301aab012e0c43f02a0784e815000,
  0xbe1f5658590001c80600d48b38c1aab012eac42b2c04ab221404db078b42919070503756b89455e17c380a364c4683f957416ad99390904f00d8aa1307e0fc004c597f5f93c2a17ad3264128c0a8000068720180f01aab0,
  0x96d28d2fa669940a80000c03411c3900d00e1324c8199bc9167183556025d588564ab22005274501382478242f53340dcef00a0a82a26b4bb3c8328834760fc2c85201c2f01e84f022b9d892ca3060a5b53142c80e012000,
  0x180d4150000180356ad1f20e0a0078dd6200419320b5f2c4ccc8240000680384c0333040c8000340300384c9321266681b9de014050199bc916704e35009d12ac880541501225d5ab3ca8f82858c1c03e8591bcb040c800,
  0x428f702a0000700d40604955e17cfc07f074b2d5b13b1e4bb8278000480e00607207e0341a8492ac5e81e2d0a460a04a2d155e28d0a23b0ff00d5b1090980001c00c580124000385620fc0003512e0e00002a5600d400024,
  0x373bc0380501530657ca8088ab93ece39ba9b922aa59893e63f1982f4aad4390454321d2bc812ac1bc2a2af2881c0fc04f0ff47c9d1001a41315b2d10c44a8941104288ec01357088000069562f40a0460e1106724f023e,
  0x64c82d898a355e1fd5b1091f203cccc5f0e05106912a1280c677bd64885590a4c398a92135a5d3e53c99116e6c00083108f55849d04cac7a4aac8a04c8140049751386e0080001a01a0e01200c06a1c81f84908e0a80cccd,
  0x2a0c41bc8190500d2ba4b1d52025fa8c01e00149a5f9012b1242ac97e0c4000350700900600d0920f16852305028d5787f56c4244a2ab50f00c1b80f0000d41c00c01a1c82384907e0901e2d0a46b451d97a050040838dd,
  0xe0b442201999a06c0280a004150ab80f42b20149a8506f22e4128c0040024ec834af2046c2870621500001a06a124068380180901f8720140140dccd0321100103c5a148d68a3b2f4660140a355e1fd5b10912801c07d1b,
  0x6e0180001a0700900603c5a148c140440333340dcef00e01405198004c100a80f4893152426b4bb3c9415035560180100001ea4c18cf250c03c000379032092bc804baa325f80f0000fc390380480300683c5a148c140a3,
  0x1972b245aac004000068832f48ecf00b50a80000d03801a0fc3900600413c46083050385218d727229d7a052022b28cc04400e015570150dec108204b3033141782f0001100cccd0373bc054c4504286792934bb31522492,
  0xc44a8419d144642c07ced9040612c111a06a0a772a80ced500c80051922c2c284a074aa9600f0015501cca198a9fd404ce9a12812e00600006e778050153340c84400c0082788c05e03d224c54909ad2ecf250415281aab,
  0x556a1248c904ae0640001a0e40a80d80a9de066622829e40080280700c935030460d00dd2c2936f826d41cc19209201780001a068060490e40fc1501b0040140380649b1e8b2cef0146613688a95e9224049d4ba1180f2c1,
  0x982100460621020e40001a01a0300ccc50040140381b00c934b280a95e100ae08c0c40789d94d08540c5003900093678a8c06f20655a57509248cc26d11403c178000340080280703601926cef014066622829e40be49482,
  0x92556d46048abb2ae6655f4ba9713756098d584178000340140381b00401a7780a49a0641c82f9e5201412579892053688a50d2bc480310320012682f5272081b82f0000680ccc50040140381b00c934050394db3110309b,
  0x680c80200a01c0d8060573100529654b3dc220000340280dcef0320080280700c0ae622824dd272664f754a0e4004b25572c6462460620000d0198fe01e4781b0153bc0100500c0ae622829e4a1549c7aa120dc47482,
  0xdd2c5320460501480704e0ba0f49cd233364f8df00b022d25891a15d868cd312e052dedbc36a6286a81985587616c000720920a80d03f0481a0a205f0e013d5b03a2f6451b235a26e00dc4ac80f400c0028c4b922c18859,
  0x7ad30c1cce0afc16665c890dea4c341659160c670a649621ba6501258ab043112a25020d5ba230fe00c1405209c16c9c99b27c6f805b499b2bb0970556d400c0007208c1c0278032ae00c0000c01a1c81202a07e11c41ce1,
  0x6267dcefbf60060001f80d0e40902382a9c21ba588280a41382d9393364f8df00b6933657612e0aada8270000340302483507e0343902408e0a80381b0153bc0c80200a01815cc45053ca3fa5d9821126627d91ea155702f,
  0x9821126627d91ea155702f7ad30c1cce0afc166658035432242350c0dea4c341659c21ba6501258ab043112a1067455ba230fe138a205f0e028c0804f56d47c1d23107855c7117b1e4424838dd8bf041b232628c5cd05c73,
  0x683902a09203017bd69860663f80791e06c054ef0040140302b988a0a792854bb305570399c15f8224890072c818a2412ab046b8030000fc3902a06a0902480c01a0680381b0153bc0c80200a01815cc45053ca3fa5d,
  0x48a152b956050148460d701c4e47081110672562ac114eae921a17594f783fd23344388b81bd7ff0c1150030000680500500e06e7780200c06415c7f988a0a7929305ef5a6180398b5fa7026e939332534f75509fe65002,
  0x49a0140001a00408ebd3055df5e2779954c53de620484d32b552aa847e535412938f801546cab92e21d2ba5602c0140007204803026a3f0d1265224af50a00c3804f2ba0f0bdc5f6d8014000470e40fc1503806a0302480d,
  0x4c41227bcb24d201c0001a00408ebd305988bbebc4ef00b30c583d600c01e6304099a28549c9206e0140026c49920a494f1556a1240cac95724280a5700e000460621020180001a00408ebd3055df5e26223f29a0163fccd,
  0x64c8c0ff15090f25d5002f0001141649d5a806c004de4dd38e69a8003200006802988c1402cc247e01ccac898fd3bc050830253cd4982c22d37a4e8b94af24402800510982590120001c8460620e013c5f00a00130a62002,
  0xba2a01eae7306561b084400003006a9328828c0851f20e375931fe2a00e40007209a2303107009e2dcaead90620000d03806a0300687207ea2657a939848fd81c7c91806c460622881c0518103f013c4151f10841c6ead1,
  0x2f717db60390000681c0350181c81f8029848fccc2895b4a0582044118188051443f020a81d1f556b451803993a1382a82f9bc0bc000024c4a767b8550009d018cdf9c69342700008e0341516d52620c22a3093a95c1c80e,
  0x7d23c0b28d4ad25c0b00008e1c81f80c0540e00684904802841a5a47e5592ba4b42925d5603e0820e4140521ae0381e93901604560ae763829d5d2ca2785c1849a21c46f5ffc3044e0f8000720480303404d0e013cae83c,
  0x700d402cef0048fd2d48302c5e8caa629ee15534cad54aa4d5447c10f2ad46aac932150460622881c0278b7a3e574260943cce9866cac4db29d2583e000008caa629ee15534cad54aa4d5447c47e014cc4b9a074a69552c,
  0xb73ce75a968fc98256a8c9574b81780047e08ccaa5a4c54dd6494d49b37e68a6e0b600136c9e4fe9c50f4ab4d92b65027805e000014c247e01417cef32a969310559073dd34cad02c0f942c9e9412ad3c0160000342480c,
  0xaa801666a6d4eb2bc2006203c0bc010231191fd2695c2ca4ec210a0592a2279ced504b0e5a53c5301b8000020aa6563f4f35100bc000029848fc0b02f0aa6563f4f35100580001699b1fc014c247e014cc02fa074a69552c,
  0x7aca4e5a2855092dd2cc8206e128000020911fa6626e4e9288254a44fe9b2518480000680680c02d550028020471fe66a4d4ea59536caf0805704606203c4ec210a05922881786e8fca594ecb49daa10370000180340d016,
  0x14527279a8c9574b8370000341200b55400a0081f4cd4ea9b681caf0141001f00003405aaa00507ca252ca8195e0f80001a02d5500286e0900f944a595032bc240000341b80b005094121442829df46544a5995e120004c3,
  0x2c1201f4c37ac1b949871502a141bcab905235460050000694980f5129665787100140e948379032564148d4ae03c078000340fa61bd609005aaa00533000811c7f99a9d53688a9fb40e57d2a0814b00349d29a94564ca2,
  0x9de059eb4c332aaa0f347c9949a51fa8595aa953d03e916a364c8540982302783e0000340d0350920301c23f2f495d23499958140400cd16e5103804fa3e5744a3a607c00277a5d5260de4125c98c8fd2d48302c00002998
]
private def chunks0RL_7 : List Nat := [
  0x1c81c0350480340604908e20c342854ae558019c9428abca205f0e028cfc04fa3e0e91887f0785ec838dd56d17d930f26ca7f9f58143ab1040180000a974012814db3bc0b3d6986655314f74d329c1f05509000149a81,
  0x1c2b05738a75748f8c193c2e0c24cd9be8c2dd4d38ee2b4d3df98e60280003901a0700d41200d01811c2480a106244f197f09a1a1579440be1c0081f809f47c1d15d0fe0f0bd9071badad5b45f64c098793fa417124f1014,
  0x4baa4c0155456a1226256b9de059413d69868fcca80a4c41567ba6955019e56cca8f8a9401c9951b22d230144ea9ea538030001c80d0470180341502401420c489e351a5fc2686850aa4c11cac0280a0290d701c1741e939,
  0x4b898a56cb98fca312407592e0500001a00a0092e80395ea26778167ad30ccaa620ab3de5ca69006000028020073080a2810913bccaa620ab3dc1f26994000c000029848fe62007014656448449de0500007207e06942805,
  0x15515aa6d49b312b594d07c0000a00399a00811cc2aa8ad536cc4af55ac584ef00ca08204ee98ca5934cf704c0000d00399b1fc02814987309eb5544eb2bd2404093a1880f01400000e66c7f00a0091f82fa0616e79ceb,
  0x9815018ce24fe9c528a1e9169b256ca04f000c0003f0e40302482a9be0091fccd8fe08e8449d592944514e24c414ccac7e9e6a513005e940a00262c12544848d35b098000394df0a61345b8bd6841300026d49b274f8048,
  0xaa8ad536d6b00a0000100323c8fc02a6d98801c051958fc0b27981200a0000102300647964a3f9bec1540ada05e288262620a86563f0319e6982714ad9409c528a789160140000200a00e3fccd0280991f82f07c1226fb05,
  0x96caad444b590497c1b8480013bd414c37ac9b1304b5904a181b83e0013be61bd698419425cc649898241026001312b5cef9e4a080a0000060091f91e00b33540cc460b5ad5a80732b1f80ca5e50d2c40280000400c8f005,
  0x93a9466488c146abcfc07f56c4243f144a3eb450e22349013c4a15c2ca00a81cb4556a625aced4d8a2203cd64e81200014d14140c0a00000600802cc2aa8ad40a0484db334028009855515a814986f5940cef9e4a081f4c6,
  0x5a23495b251490c9911a1c25442664ca2416c4c0a2c91441224e0cc2f69ba79cd65289809085e5111f203ba61942d1c710b1ce7480235b0080000602407e1c81c03501a1240d00399b1fe61bd600b30aaa27595e1003101e,
  0x50531a5b2ab5112d64125f06e0100001aaa8ba52ccaf0280000d02401a1243903806a0301f82a98555261bd600a00c010238ff3353a96595e100ae08c0c4b49579440e028c081f809e0789d87ea3e1fe4eb0308441c6e894,
  0xb60000687207e0a81c04956e0a0290a827c045ab3665943542400007e1c81c00c06a124152570d6aac1608c0c4abca21f827747c3f8421a4ad895126220d581f00032b4dd3101e00001401802987309eb0040293be7903e,
  0x8666bc3d00008e1c80603801a0fc2482a106b6a4ea570501486b80e1500f49c8e101604560ae7624c7053aca306560148e26ccc50b097247444e00a120f00000d00500400c0211e5132bc0a2d49413793a06e0001c02795d,
  0xfc3903806a03406049048069558020060108f2da47f2752bc8c8fca203596d0471f5532a39929466f2749c60c441a300f0abca205f0e028c081f809f47c1d2150fe598838dd128ad993109416ffa08313258884ccc2c,
  0x580f84605b0020003903801a0301a8490540fd6d23f93a95e3e47e5101ad558235920793a4d49960c441a300f0abca205f146040fc51f0741fc838dd1a4ad99312a24c4248820b3da541ab3cb626004fd0f93bf13100001,
  0x146040fc04f0b747c3f83c2cc41c6e8941a4ada2fb26254498849106d282cf6c10796c4c4e0f967481c3a36c7044d43e00001a8fe4e9650580f84605b07c0000d00d00400c0211e5b48fe4ea5700aa2657c7c0f40066f165,
  0x8fca2035aab2da08d6481e07d3793a4d49960c441a300f80a0290d701c2a01e87827204560ae762429d6512a24c60cac0291c4121ab3142e43ddb1c010660f80003f0e40e006835018124120534e895c35aab09aabca2070,
  0x11c3900c0700342482a07e20d6d49d4ae0a0290d701c2a01e93901604560ae7624c7053aca306560148e26ccc50b09726c60cc89c014240cc0001a08e1c80603801a1241503f00400c0211e5b401544caf47f27524257,
  0x20001f87201a030248240700d51fc7e5111f64e86b5565b56d02359207826a749a80c4298834600cd579440be1c0518103f013c2dd1f0748543f83c2cc41c6e89456d17d931096d282dff4106264b04e199858ea83b831,
  0x92e9f95021e99497c0080007e1c82480c06a0e00d0020088fe3f2880d6aac0280323ca2657ada09b2752ba489181b80083e8fa1e818cde05894446062992abca204f0b64ec5ba98a3f2adb609455833c6d9357503709bbc2,
  0x54ba83b8000e41b036000092388370000924a8268000184ec240000e41341f00001a5d8198000180e169031000068392ab00a6600100300847944b0495e0516d23f0021142708c0c53783804f49ac0e8f0845a92827148c,
  0xfc392d11240001f8720220440003859423c000470d41a80000d2ac2380000d568234000240fc1f80000d2722140000ca3e20800024364204000725881f40000d0f21e40000d2da1f00001a5701e80000d1ba1e000049,
  0x694f0ad0000a9ba8a50000a9ae0a40000a9b30a1000124928a00001241507244827c0004924c2700003f0e41ac3580007e1a4348000924804d8000e40fc2f05e00012490899000034ae0970000322f89500003291894,
  0x484b0600000923c85f80006a1fc3f80007e0a414800054da05f000054adc5e80001a3845d80008e0d58b0ba00011c1e83d000124848b90000fc3686d0000e1d40b8000034f58b5000069748b4000069448b20000693a8af,
  0x68aa8d6000031c70d5000035670d4000124920d30000fc390670ce0000d22b1a4000390640c80002483f0e40b416800054d8c66800054d84660000486b4658000481d83b00001a5c0630000345ac6200001a56061000,
  0xcc1980004701c0380003f4183900002a6d438c0002a6b03880004922a384000492503780001a1b83700000d7b43740002435636c0002a6b2368000490541c8688d1000068778d90001c8340680000d43d87b000090de8d8,
  0x2f43c00004907e1c84b0960000691b8ef0000349f0ee0000689b8ed000068b18ec0001c81f86f0de000062c11d40003900b0160000d1731ce0000d0911220000d00d2fe3980007208c1180003f0b8170000470ba17400047,
  0x44088000470c0180000240e61cc000387440e0000240e81d00001a44233c0003519e0d4000351a03400000d2fa3e8000492463dc000351943280000c3860300002437e3d80002434e3d4000243423d0000726443c80000d,
  0x685b01a000068598a30000345180d0000348b0fc00006844088000068400800001c8988720001c842084000090980560000fc3905607e0002491a092000390530a60000696508e0001f8080100002383f0680d000047,
  0x540f00fd3254f39a78ce753131c1182049b2a13a4a74c92ad50aa2a0e3a42700002e0cc7988c11c20ce49de4288e5ed83c000f5a618020061551f91e9120bc2280109c9b26f24d9c48793f82a0000901e0240000a80c018,
  0x1192a01602c0000a81e53203e08e63cef54f39a78ce753aa627404e0562da5426598b2ad50aa2a0f23d4504b932194150000540f2994c709c0ac0faa79cd3c673a980469d059a654c929c5b00098b2ad50aa2a0e02459800,
  0x9a2f45b00009c134268001d435c3f1445ae21427000054c141601f02e0cc5688c1ae20cef0ea47227c5aa619500b00002a60b311eb4c30593314b02502e0cc6f88c31220cef23916a0b000305988a21414f39df4c80b8df,
  0x9880b0010030aa8fc0511e05f2242282a0002d82702a988f5a6189c0d6aac1602347e0f8050170662b4419de0508e44289411a3d46c499692d3c68a611c33001600009c0a982cc47ad30c1626e4e938271d7e15e27c16000,
  0x2da7782810ac342900b11866ce108317690c6b8940183917f00e5ce090564834b42b0005328f427c000b609caac154919881ac140a810a2506c3481e868a4e8964ac2580002a0040102aa3f9132752b82c000f58154c3,
  0x2e230418180f2b244b1cc4c33091c8f33bc0cce0a3f16a37e62a488f74f161cd59e6915444d81580002702a13e05c4b1cc4c330846083472a54799de15ab701989c0d6aae840b51588fc0c4c5904275444d84e891671818,
  0x5400255d2e0300002684e5561ac4e02a030008020550588fc1f49105e005360e11b4004000b605427c0b833050230070a812c2ec770831e673121a615cf3080c2c90f22b24ea571849226281e126a9c330cd0300001509f,
  0xf80068180a3ae20d180dd93a95c0a4af03608d6481e92201e3f01950c01c000b600a0080200323c2ca47caf47e1f000d0301475c41a301bb275242579fa0615648ca621041c8280a40385403d0da3b808ae711e308c08be,
  0x9e68fc512628fd3340526097210009198a534aa964ad5291fc41c9d4ae92128c7c0313255648c52e0e41405201c2a01e86d1dc0457388f1846045f01200000402d0305401ccc529a554b00380000a0080200323c2ca47a3f,
  0x2e0cc460833bc8e45a80500000e6fd5460a9b81e4a10460100000100400c028040468fc8f5035920280f0078ff334514f34c51f9304b995a1003a81249ab52502dd92e9e00180016c00402d030040101180323cb240f007,
  0x44a19a30c3b45c15a088070012325624605e00265c7d3cc9594e48c058000360f67000a80028c55ca9665c7d3cca7133cac032002618033129852ecc50240000181711820d412df9de1e405000a6409677a965051f803800,
  0x1c2145d89438466c7700b02220cef0a7486090060d85d88e5738e411ac524cc8f01521a3f0795793c94985d18c0481f0f5692986bf4e04dc0aa83aae0dea940cb8095722cca1b80589725382f5388fa3e3f9994294eaa4f,
  0x10600d410759df4c83c82c0013327927d48b4ca718050540002684e55c1bc038461bc1ddeb4c347e01001a9654a0963e83c00aa44c4a611be166794e95934dc0c80016c011eb4c30d000c038170662b41e005050148460d7,
  0x540002684e00e018162ae0de1186f077106f5a61a3f00800c0082a52c0941983c00a7791c98911a9864acc55540640c80009a1395706f08c3783b8039980a93927d48b38c1ca4d0540000180192aa726529250f2141c800,
  0x5040e4003d698601d1f804006ad6b5cef1533a14102b000015268af0574ca60d0c0800a80000700c011eb4c3002ab8160199580aa6627d48b38271d7e49a0ae594e1032001eb4c300e8fc0200352c0941e00531298535cc5,
  0x540ad4b02515a0f0054c14c237e594c50253ca74ac9a6e010000031068e4ef0339868fc0953c4b835009000006011eb4c300e8fc0302a1060041c83315a0f0ef239015304158df965316761974b89746a02b0014ca77ce8,
  0x1ae2b41986800201c398f4180e7a3f0c5058b9a7ea9500e0005b017050250428a815ad216e06c1ecdec0380004a0e54b0060002d80201900e1183400302e2b4145071281b07b0d81e8dec0200000e019eb4c347e01001801,
  0x52c00c030170a402c4600e1060a05da43638b9d1c89404835c428a71dc010540ad0661a0a6c9d8fd2643c8c250495e00cf31301794a39e1983157302e2d001c000b652c00c030170a402c140ee11866d760941b0090020a8,
  0x502ed21ae70a4044478ee1502b40099852a73079adca553f5240c24af4b00c1815581b45f0180002d80180602e0a04a0d810a0105408c15a1a0008f46906614a9cc1e6b72954fd4c34b26123f98a920190580240005b007,
  0x60105589fa07310460541014c80faa79cd3be4c806514b6c0300000200c020aba6407d53ce690d3c94980600000c030170082304181229a01d64879a6f3213701860a014054d80080005b00600804a4e80302e23007083,
  0x9f54500500000200c020aba6407d53ce69e339e6250398e9b54c89f0472a059a6498129d3e80a00001262001a0600c55d3298e9b41188c10001803ca8982914f3ce300c000008030082ac1181fa0731025a6598a01c00001,
  0x7e124520610c0dd80080000200c020aba6407d53ce69e339e6250398e9b677a9913e08c054c14ca080038b3932196794d852601c0000100601055d3203ea9e734f19ce27deb4c39df40d4c82504602932cc59575f950ce0,
  0x95c08c56c8e3822be66c9b986f585a4c2499209304f251a0ee7e19850aa10388030002d82704d00200c024c415740e9901f0460947829998ea9d36ce69e339c032af09e1fc122b612a3dc038e65453e255a654c92a253a80,
  0x3302a81b0b40f42caaa2d499a0180002315a00ce084647e2bc5a4c299b3bc518880fa4767925d51b2ec0200000323a4dcae38330e6102315e2d1eb0ad99b3bc01cc61461f67929351a0de7e482076a154219801e00c00001,
  0x9de478caa5a4c53dd34aa854b2b55480a15e21e66c9652606a3e08c0c492c2785b16f2b0370b81a0018004df60b344cc276154028003d69860f8018e61681e98281a330230310aa0b61b0b4807000004118ad00601249c9d,
  0x15a0600249d00d1fe668afaa8b500200000206002006a04660018b201e0d88f4aaa520180000100c08c56bd69868fe4a01216403c8f0180011fe66a4449ab50090004baa365580f0000042702315a00c730067ad30d1f807,
  0x1228ec2d47f5b4a348f018000004020030052e856d3203f3bd51299a046608203051403c0000100800c2323f0052e85681f544a66811981001408211d00c000008040042b40f89f4ca08262cb8110a664b04604201000023,
  0x56c2485c89142901403800002f5a6180601e00e814943300624b01a4ae230311440e00340804f0fc208421070f02488232612285556a0a4167b635018000661eb4c301e08c568031cc3c0400502881c02787e10421049104,
  0x3302a80c00000201c0782315a00c034933302a81b0b4165550260060000045b04e01e08c56804006399eb4c300c06003cef23c6552d26201421e7b8af92c9a5542a599a2380d4a7526230311e655e5100684f0fc1fc4106e,
  0x462b4021c147e2bc5a4c699b2952624590537a78a604d3206794884aea364580400001c0782315a0100180698531aaa0af16933652cef03093122c829bc98134cf29eea340b5149760180000100d30aaa0b400e00e49836,
  0x2881c00681009e3284102410841c3c0920c4c990aa233a282cf690b1aa27845c6400c002aa04c0080000782300600c000ad00e00c5a0b2aa93082600300000402006a046600380f0073bc1b483a5296a550030000180380f,
  0x1dc20c62243198b9c610070001380180116c0091fc9d926b684fac903d3cc512629dc9824da9198092255804a0e1b12ba948f82642f2a000c0a04601d01c2a05d8ee106311218cc5ce3080300000333423a578f800a4daaf,
  0x9dca468386c5289802f23f93b24d6d2514ae01a6e2769a6a013d80755e5102f80d02013c2d87f104090372b620e1e0490b964c85511a0b3db01d89b271f209cfeb158c8864030000022da4ec935b495c1408c03a038540bb,
  0xd3255048c00eabca205f0e00340804f0b61fc4103a0481b84218056c41c3c09212a1885f8b964c854e8a0b3dafb989b2738a3e4f082789ec54fcc641a48660680400000c0084e16d3340204793627d6480203d3cc51262,
  0x501484600e1501a45d8ee02220d2188f5ce5f0610a100800000c9b0d80f83804f0b6090c00956dc0180000309c2d800ccd00811e4d89f5920080f4f314498a77291a0e1b11fc9d926b69304c049095d4a47c95a17928cab,
  0x51f34c038000020091fc9b00f1f147c7e4c53dc3397819a01c002a4540a9a6f4ab9ba9d9384d200e0000080316c0091fc9d926b692b89f59207a4dccd1453cd28a629dc9814a29195b1f26050749001154a8491932550006,
  0x128708cd8ee01604441844036c352180c1ea3d97608f02ab9c724fd184ca57f00717c3707394c6a0386130f101f379314f755019c668070009da6fce31d8a001fcd31c697c078000020091fc9b13e01d14a629bd1f93b27b,
  0x5000fc249f69a697c710e11f7034530cf1711b0430040002d9898f900498a7bce94d2aa102c661de86e0680c0000045b00309d26c0123f926660022816081b24eada95e9200a25713eb240f03e050148460d701c2a0428bb,
  0x4018b609a13a4d89f5920091f83e03d24e4e9985b495c0228195ec100a24800eabca205f0e00340804f0b60183f8820481b84218056c41c3c0920c42e59321508806d059ed02ac4d938f904ec54064de4ed37e71cd2,
  0xe0005b0010060104f81711820c3ccf30a402c0702817690d8e2e74720444789404835c428a71dc2a019c9b927274e62dc4ae308360079aa9da6c05e5291f0662a71885bc5f4e91c10044c39e67231c038004c20156a007,
  0x13e0100b852016230070830502ed21b1c0f28e44a0241ae214539c29373cc039c147e3d00294e1fd3554a9cc5b8915308bc0d83da6c4c5522a512426b9fb1ec28a84a78322459c78173710809a85b0c1d39bc0f732a56277,
  0x23a98148a94172c990e49d6072b5059ed81a855898d21f3190d61f959e18d9c804000a0536ccd018001309cc00e0000089f00801c798fe9268fc020000020104fac900e0796194e1fd4f0e647b4c29226280700000c008b6,
  0x9c6a000780000200eaa0045ac100450890180002700316c0044fac900930aaa2b5ad66616d0070040327f4af6080503609799a2882004753e230314ee55e5103800d02013c3f04819ca283f8820dc600214f356c41c3c092,
  0x10455c122b620e1e04a8b9136c9816a0b3fc15d89bd76ca3e5029726c403c000b6008241498379052044488306c118364ef0501480705c07a2144a1c234402c08b47624c707b1a41960a61b37b6280d00a00053f4526f4a3,
  0x7e11203b0c130c61c72b4a0703e06e0ed29905ddc9e90100000184e09a2d8064cd330008024ef13e0d84489008c8fc4184b52605838a1c91e0de4084a9049292ba8401f3de6da459bcaa0338d3028abca207001a0402787f,
  0x193344b8020093bc07c8e9fd26c230261e012e7908c0c40c54981650aabca205f0e00340804f0fc120588379033f25a07f10455c37482518ad8838781252364c0bf136c991da314ae82cff365626c9c2b82201009d723eb,
  0xe00404ab260fe55d05ab66262fce5beb020000320461181883804f162324ab97766e03c000010092381b00d00001277a3f4b520c06000006004cc00200803266808a0f46e94b0450f2a81bc9b47e548040000060045b04e,
  0x507244078000062d80100c9855500200897d2be630f04db3365280d08c099262459e520a6f2855269a640cf791095c078833c08ec0804f0501701e885176708d134742f0c0d70080001385b2570481b84a08f20e0a03c2af,
  0x95e30c0600000200c020020180228100f9e404154aaa9253f67f03755c2412f4bc0100000180100803e4000201827c0457a161245252584af2b2414989113c551ccaa0094c080000020080609f0115e8585020080ec1ba58,
  0xe0005b00300227c024ef01005c198281182145d89438420cef24347203003a953983cd6e4c2a113f806a3f00a241450f429d3169e09d4903526c4f190285d29c2d9946f0020000060040400413ec1649d0900a74d30cf2,
  0x638390be0c6629011ff8a546a8b073c5b7ba77408000006020020010193bc011954c53dd34aa59809691faa83733340924d928028078000093bc1e01f32ca9d61ce6a834f69f80d00002000c9b01800003cc3010000023d6
]
private def chunks0RL_8 : List Nat := [
  0xe013c2d8060fe208370843000701aab60c42e0501c915c1d1cab391b210cd437f00c000018b6008004062a85271f12bc9453023952d070ce0a02908c1ae0382e885176250e119b1dc02c0888339229d21a170482e847af4,
  0x1400004003008030cc00623d3c848002a0e4101e29103f39d508060000045b04e018010040039de0340102347e6541f25a4c53dd5426954a6e66050795a2383600f5269763e4ca49695d2a4949b6aa40528595804157944,
  0x9931ec17cac91805c198054c293d2b19c4ae0a02908c1ae0380986a0a69f56c085176250cd8ee01620cef0a794e90c120811b6bb11caf41f435806c7d4cc01c0004e487329193f78c03a075b5101a000008030092ea47a44,
  0xa000e44860120000080300803003806a04c165980a532a140f8170660153088c1532a0419de0128e68388d4fb21a6ba9100a0000080300e020060b600d40982cef23d3c8790900052ce83d7e55c1bd48ce0014a655501f,
  0x1181883804f1080240000500cb240380000b4c803000002020018049de01a8100700a00807995526a153148f95f3dd222a84d32ca3e2a94972c40280000202002006a053bc0282347e6552d017066988460833bc8e446809,
  0x1181880500a00001c040040060300123f0131f80f4cd9e6935302919bf5525050795a9c13b4e2016000040030080300105b09e1c00483e16e212838aa330c1526cde0e4028000070080140180c010009314f7144a9422d07,
  0x91323d6d26260b40ab5cf7554ad552aa84d32c6754c04be00800007010004028040060080f23f0131f80550292802c068621063f02a01295e0240000c01035c3804f1080340000301866283b045234640580000a01005845,
  0x38030024720400000900c008ef00f0000244180e0000040423f01a0000488c0120000380100a3f80080000e0068100b000008030330140000100602e024000020080181e00700001c0400100a0300180247e07804c7f,
  0x500802c0080c010034038030046d4008000200100780e01202846804000038030050120083c805
]
private def tree0RL : CTree := CTree.leaf 11 11 2047 63 1885 98 (tags0RL_0 ++ tags0RL_1 ++ tags0RL_2 ++ tags0RL_3 ++ tags0RL_4) (chunks0RL_0 ++ chunks0RL_1 ++ chunks0RL_2 ++ chunks0RL_3 ++ chunks0RL_4 ++ chunks0RL_5 ++ chunks0RL_6 ++ chunks0RL_7 ++ chunks0RL_8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0RL : checkSymTree 946323 453408 autsM0RL autsA0RL autsB0RL specs0RL (cubeToCls [(43, false), (71, true)]) tree0RL = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0RL : Refutes (946323, 453408, [(43, false), (71, true)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(43, false), (71, true)] hc specs0RL tree0RL autsMOK0RL autsAOK0RL autsBOK0RL check0RL

private def autsM0RR : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0RR : autsM0RR.all (isAutWord 8 m8Word) = true := by decide
private def autsA0RR : List (List Nat) := [[0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0RR : autsA0RR.all (isAutWord 7 946323) = true := by decide
private def autsB0RR : List (List Nat) := [[1, 0, 4, 3, 2, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0RR : autsB0RR.all (isAutWord 7 453408) = true := by decide
private def specs0RR : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0)]
private def tags0RR_0 : List Nat := [
  0x4d671000496710005d471000494710,
  0x5d8710004d871000498710005d6710,
  0x5da7100059a7100055a7100049a710,
  0x49e710005dc710004dc7100049c710,
  0x5de7100059e7100055e710004de710,
  0x5e071000560710004e0710004a0710,
  0x5e671000566710005a4710005e2710,
  0x55481000494810005aa710005e8710,
  0x498810005d68100055681000496810,
  0x59a8100055a8100049a81000558810,
  0x55c8100049c810003dc810005da810,
  0x55e810004de8100049e810005dc810,
  0x560810004e0810004a08100059e810,
  0x5e681000566810005a4810005e2810,
  0x494910005aa810005e8810005a8810,
  0x498910005d691000496910005d4910,
  0x5da9100041a910003da910005d8910,
  0x5de9100049e910005dc9100049c910,
  0x5a4910005e2910005e0910004a0910,
  0x5e8910005a8910005e691000566910,
  0x498a10005d6a1000496a10005aa910,
  0x5e6a10005a4a10005d8a1000558a10,
  0x5dcb100049cb10005dab100049ab10,
  0x49ec10005aab10005e6b10005a4b10,
  0x5aac10005e6c10005a4c100059ec10,
  0x5ded100059ed100055ed100049ed10,
  0x5a4d10005e0d10005a0d10004a0d10,
  0x55ee100049ee10005aad10005e6d10,
  0x560e10004e0e10004a0e10005dee10,
  0x5a4f10005aae10005e6e10005a4e10,
  0x567010005a5010005aaf10005e6f10,
  0x5e931000569310005ab010005e7010,
  0x4566180049461800454618005ab410,
  0x458618005566180051661800496618,
  0x4606180045e6180045c6180045a618,
  0x56661800526618005a4618005e2618,
  0x2d4818005aa618005a861800568618,
  0x45681800356818004d481800454818,
  0x45c8180059a8180045a81800458818,
  0x5e2818004608180059e8180045e818,
  0x5688180056681800526818005a4818,
  0x59491800454918005aa818005a8818,
  0x5d6918005969180049691800456918,
  0x59a9180045a9180059891800458918,
  0x45e9180059c9180045c918005da918,
  0x5e2918005a0918004609180059e918,
  0x568918005e691800566918005a4918,
  0x456a18005aa918005e8918005a8918,
  0x5d6a1800556a18004d6a1800496a18,
  0x5a4a18005e2a1800598a1800458a18,
  0x5e8a18005a8a18005e6a1800566a18,
  0x5e2b18004dcb18004dab18005aaa18,
  0x5aab18005e6b1800566b18005a4b18,
  0x5a0c1800460c180059ec180045ec18,
  0x5aac1800566c18005a4c18005e2c18,
  0x460d18005ded180059ed180045ed18,
  0x566d18005a4d18005e2d18005a0d18,
  0x45ee18005aad18005e8d18005e6d18,
  0x566e18005a4e18005e2e1800460e18,
  0x566f18005a4f18005e2f18005aae18,
  0x5aaf18005e8f18005a8f18005e6f18,
  0x56701800527018005a5018005e3018,
  0x5e931800569318005ab018005a9018,
  0x3965200049452000454520005ab418,
  0x458520005165200049652000456520,
  0x55a5200051a5200049a5200045a520,
  0x49e5200045e5200049c5200045c520,
  0x526520005a4520005e252000460520,
  0x5aa520005a85200056852000566520,
  0x456720004d47200049472000454720,
  0x45a720004987200045872000496720,
  0x49c7200045c7200059a7200049a720,
  0x59e720004de7200049e7200045e720,
  0x5e2720005a0720004a072000460720,
  0x5a8720005e672000566720005a4720,
  0x49492000454920005aa720005e8720,
  0x4969200045692000594920004d4920,
  0x59892000458920005d6920004d6920,
  0x45c920005da920004da9200045a920,
  0x59e920004de9200045e9200059c920
]
private def tags0RR_1 : List Nat := [
  0x5a4920005e2920005a092000460920,
  0x568920005e69200056692000526920,
  0x496a20005aa920005e8920005a8920,
  0x5a4a20005e2a2000458a20005d6a20,
  0x5e8a20005e6a2000566a2000526a20,
  0x5dab20004dab200045ab20005aaa20,
  0x526b20005a4b20005e2b200049cb20,
  0x45ec20005aab20005e6b2000566b20,
  0x5a4c20005e2c2000460c200049ec20,
  0x59ed200045ed20005aac2000526c20,
  0x5a4d20005e2d2000460d20005ded20,
  0x5e8d20005a8d20005e6d2000566d20,
  0x5a0e2000460e200045ee20005aad20,
  0x566e2000526e20005a4e20005e2e20,
  0x5a4f20005e2f20005aae20005a8e20,
  0x5a8f20005e6f2000566f2000526f20,
  0x5a5020005e3020005aaf20005e8f20,
  0x5ab020005a90200056702000527020,
  0x2d4628005ab420005e932000569320,
  0x396628003566280049462800454628,
  0x556628004d66280049662800456628,
  0x49a6280045a628003da62800458628,
  0x49c6280045c6280055a628004da628,
  0x4606280049e6280045e628004dc628,
  0x56862800566628005a4628005e2628,
  0x49482800454828005aa628005a8628,
  0x458828004968280045682800514828,
  0x55a8280051a8280049a8280045a828,
  0x45e828004dc8280049c8280045c828,
  0x4608280055e8280051e8280049e828,
  0x56682800526828005a4828005e2828,
  0x456a28005aa828005a882800568828,
  0x458a2800556a2800516a2800496a28,
  0x45cb28004dab280049ab2800498a28,
  0x45ec2800566b28004dcb280049cb28,
  0x45ed2800568c2800460c280049ec28,
  0x560d28004a0d2800460d280049ed28,
  0x55ee28004dee280049ee280045ee28,
  0x566f28004e0e28004a0e2800460e28,
  0x454730005ab4280056932800569028,
  0x49673000456730005d473000494730,
  0x458730005d673000556730004d6730,
  0x49a7300045a730003da73000498730,
  0x4dc7300049c7300045c730004da730,
  0x460730005de7300049e7300045e730,
  0x526730005a4730005e2730004a0730,
  0x5a873000568730005e673000566730,
  0x496a3000456a30005aa730005e8730,
  0x458a30005d6a3000556a3000516a30,
  0x49ab30005a4a30005e2a3000498a30,
  0x49cb300045cb30005dab300059ab30,
  0x49ec300045ec30005a4b30005e2b30,
  0x5a4c30005e2c30004a0c3000460c30,
  0x4a0d3000460d300049ed300045ed30,
  0x566d30005a4d30005e2d3000560d30,
  0x460e300051ee300045ee30005aad30,
  0x526e30005a4e30005e2e30004a0e30,
  0x5e3030005a4f30005e2f30005a8e30,
  0x5690300056703000527030005a5030,
  0x5ab430005e933000569330005a9030,
  0x458a38005d6a3800496a3800456a38,
  0x5e2a38005d8a3800558a3800498a38,
  0x5e6a3800566a3800526a38005a4a38,
  0x5dab380049ab380045ab38005a8a38,
  0x59cb38004dcb380049cb380045cb38,
  0x566b3800526b38005a4b38005e2b38,
  0x45ec38005aab38005e8b38005e6b38,
  0x4a0c3800460c380055ec380049ec38,
  0x526c38005a4c38005e2c3800560c38,
  0x45ed38005aac38005e6c3800566c38,
  0x59ed380055ed38004ded380049ed38,
  0x4e0d38004a0d3800460d38005ded38,
  0x526d38005a4d38005e2d38005a0d38,
  0x5aad38005a8d38005e6d3800566d38,
  0x59ee380055ee380049ee380045ee38,
  0x560e38004e0e38004a0e3800460e38,
  0x5e6e3800566e38005a4e38005e2e38,
  0x5a4f38005e2f38005aae38005a8e38,
  0x5aaf38005a8f38005e6f3800566f38,
  0x56703800527038005a5038005e3038
]
private def tags0RR_2 : List Nat := [
  0x569338005ab038005a9038005e7038,
  0x496a4000456a40005ab438005e9338,
  0x5e2a4000498a4000458a40005d6a40,
  0x5e6a4000566a4000526a40005a4a40,
  0x45ab40005e8a40005a8a4000568a40,
  0x49cb400045cb40005dab400049ab40,
  0x526b40005a4b40005e2b400059cb40,
  0x5aab4000568b40005e6b4000566b40,
  0x4a0c4000460c400049ec400045ec40,
  0x568c4000566c40005a4c40005e2c40,
  0x49ed400045ed40005aac40005a8c40,
  0x4a0d4000460d40005ded400059ed40,
  0x5a4d40005e2d40005a0d40004e0d40,
  0x5a8d4000568d40005e6d4000566d40,
  0x460e400045ee40005aad40005e8d40,
  0x5a4e40005e2e40004e0e40004a0e40,
  0x568e40005e6e4000566e4000526e40,
  0x5a4f40005e2f40005aae40005a8e40,
  0x5a8f4000568f40005e6f4000566f40,
  0x5a5040005e3040005aaf40005e8f40,
  0x5a9040005690400056704000527040,
  0x5ab440005e934000569340005ab040,
  0x458a48005d6a48004d6a4800496a48,
  0x5a4a48005e2a4800598a4800498a48,
  0x49cb480059ab480049ab48005e6a48,
  0x5e6b48005a4b48005e2b480059cb48,
  0x460c48005dec480059ec480045ec48,
  0x45ed48005a4c48005e2c48004a0c48,
  0x460d48005ded480059ed48004ded48,
  0x5e0d48005a0d48004e0d48004a0d48,
  0x45ee48005e6d48005a4d48005e2d48,
  0x4a0e4800460e48005dee480059ee48,
  0x5e6e48005a4e48005e2e48005a0e48,
  0x5e6f48005a4f48005e2f48005aae48,
  0x569348005a5048005e3048005aaf48,
  0x5a4b50005e2b50005ab448005e9348,
  0x568b50005e6b5000566b5000526b50,
  0x5e2c50005aab50005e8b50005a8b50,
  0x5e6c5000566c5000526c50005a4c50,
  0x5aac50005e8c50005a8c5000568c50,
  0x5e2d58005ab450005e935000569350,
  0x5e6d5800566d5800526d58005a4d58,
  0x5e2e58005aad58005e8d58005a8d58,
  0x5e6e5800566e5800526e58005a4e58,
  0x5aae58005e8e58005a8e5800568e58,
  0x5e2f60005ab458005e935800569358,
  0x5e6f6000566f6000526f60005a4f60,
  0x5aaf60005e8f60005a8f6000568f60,
  0x56706000527060005a5060005e3060,
  0x5e9060005a906000569060005e7060,
  0x5ab460005e936000569360005ab060,
  0x566f6800526f68005a4f68005e2f68,
  0x5e8f68005a8f6800568f68005e6f68,
  0x527068005a5068005e3068005aaf68,
  0x5a906800569068005e706800567068,
  0x5e936800569368005ab068005e9068,
  0x526f70005a4f70005e2f70005ab468,
  0x5e8f70005a8f70005e6f7000566f70,
  0x527070005a5070005e3070005aaf70,
  0x5a907000569070005e707000567070,
  0x5ab470005e937000569370005ab070,
  0x569380005ab478005e937800569378,
  0xa10620109906201005ab480005e9380,
  0x99462010b9062010b1062010a906201,
  0xb9462010b1462010a9462010a146201,
  0xb1882010a9882010a18820109988201,
  0xbd4c2010bd8a2010bd4a2010b988201,
  0xaca22010a4a220109ca22010bd8c201,
  0xac883010a48830109c883010b4e2201,
  0xbd883010bd483010b4c83010bc88301,
  0xb9ca3010a1ca301099ca301091ca301,
  0xbd4a3010bc8a3010a48a30109c8a301,
  0xb4ce3010a48e30109c8e3010bd8a301,
  0xa20c40109a0c4010920c4010bd64301,
  0x9c8c4010ba0c4010b20c4010aa0c401,
  0xb4cc4010bc8c4010ac8c4010a48c401,
  0xa49040109c904010bd8c4010bd4c401,
  0xbd504010b4d04010bc904010ac90401,
  0x9a4e5010924e5010bd644010bd90401,
  0xba4e5010b24e5010aa4e5010a24e501
]
private def tags0RR_3 : List Nat := [
  0xb4ce5010bc8e5010a48e50109c8e501,
  0xa49250109c925010bd8e5010bd4e501,
  0xbd925010bd525010b4d25010bc92501,
  0xa25060109a50601092506010bd64501,
  0x9c906010ba506010b2506010aa50601,
  0xb4d06010bc906010ac906010a490601,
  0xa49260109c926010bd906010bd50601,
  0xbd926010bd526010b4d26010ac92601,
  0x9a507010925070108a507010bd64601,
  0xba507010b2507010aa507010a250701,
  0xbc907010ac907010a49070109c90701,
  0x9c527010bd907010bd507010b4d0701,
  0x9ca27010ac927010a4927010b452701,
  0xbd647010b4e27010aca27010a4a2701,
  0xbc928010ac928010a49280109c92801,
  0x9ca29010bd648010bd928010bd52801,
  0xbd649010b4e29010aca29010a4a2901,
  0x828831107a883110728831106a88311,
  0x6b08311082c831107ac8311062c8311,
  0x6a8a311083c83110734831107308311,
  0x62ca3110828a31107a8a3110728a311,
  0x83ca31106b0a311082ca31107aca311,
  0xa3943110ab543110a35431107354311,
  0x83d63110a3163110a4143110a3d4311,
  0xa358311073583110a4163110a3d6311,
  0x6a8c4110a41e3110a39a3110a398311,
  0x62cc4110828c41107a8c4110728c411,
  0x730c41106b0c411082cc41107acc411,
  0xa35441107354411083cc4110734c411,
  0xa3164110a414411083d44110a394411,
  0xa4164110a3d6411083d64110ab16411,
  0xb35451109b54511073545110a358411,
  0xb3d451109bd4511083d45110b394511,
  0x9bd6511083d65110b3165110b414511,
  0xb35851109b585110b41651109c16511,
  0x73546110b41e5110b39a51109b9a511,
  0xb39461109b946110b35461109b54611,
  0xb3d46110abd461109bd4611083d4611,
  0x83d661109b166110b41461109c14611,
  0xb41661109c166110b3d661109bd6611,
  0xb3586110ab5861109b5861107358611,
  0x9c1e6110b39a61109b9a61109b98611,
  0x9c5ac1109c5eb110a45aa110b41e611,
  0x83d44190bb94419073544190ac5cd11,
  0xbb16419093164190bc144190bbd4419,
  0x73584190bc16419093d6419083d6419,
  0xbb98419093984190bb5841909358419,
  0xbc1e4190941e4190bb9a4190939a419,
  0x7a8e5190728e51906a8e51909c9e419,
  0x82ce51907ace519062ce5190828e519,
  0x83ce5190734e5190730e51906b0e519,
  0x83d45190bb9451909b9451907354519,
  0x83d65190bc1451909c1451909bd4519,
  0xbb9851909b98519073585190bc16519,
  0x73547190bc1e51909c1e5190941e519,
  0xab947190a3947190ab547190a354719,
  0xa41471909c147190a3d4719083d4719,
  0xa3d6719083d67190a3167190ac14719,
  0xab587190a358719073587190a416719,
  0xa41e71909c1e7190a39a7190a398719,
  0x6a906210ac9cc190a39ac190ac1e719,
  0x62d06210829062107a9062107290621,
  0x731062106b10621082d062107ad0621,
  0xab5462107354621083d062107350621,
  0x9bd4621083d46210ab9462109b94621,
  0xab166210ac1462109c146210abd4621,
  0xac1662109c166210abd6621083d6621,
  0xab986210ab586210735862109c96621,
  0xac1e6210941e62109c9c6210ab9a621,
  0xa39482109b94821073548210bc1e621,
  0xa4148210a3d4821083d48210ab94821,
  0xa3d6821083d68210a3168210b414821,
  0xa358821073588210ac168210a416821,
  0xbb988210b3988210ab988210a398821,
  0xbc1e8210a41e82109c1e8210a39a821,
  0x7a927290729272906a927290a41ea21,
  0x6b12729082d272907ad272908292729,
  0xbb947290bb5472907354729083d2729,
  0xb4147290bbd47290b3d4729083d4729,
  0x83d67290bb167290b3167290bc14729
]
private def tags0RR_4 : List Nat := [
  0xbc167290b4167290bbd67290b3d6729,
  0xbb9a7290bb987290bb5872907358729,
  0xb3949290ab54929073549290bc1e729,
  0xb3d49290abd492909bd4929083d4929,
  0xb3169290ab169290b4149290ac14929,
  0xabd69290a3d692909bd6929083d6929,
  0xab58929073589290b4169290ac16929,
  0xbd9ea290ab9aa290ab9a9290ab98929,
  0x829283107a928310729283106a92831,
  0x6b12831082d283107ad2831062d2831,
  0x7354831083d28310735283107312831,
  0x83d48310bb9483109b9483109b54831,
  0xbc1483109c148310bbd483109bd4831,
  0x9bd6831083d68310bb1683109b16831,
  0x73588310bc1683109c168310bbd6831,
  0xbb9883109b988310bb5883109b58831,
  0xbc1e83109c1e8310bb9a83109b9a831,
  0x9b949310ab549310a35493107354931,
  0x83d49310b3949310ab949310a394931,
  0xab169310ac149310abd493109bd4931,
  0xac169310abd6931083d69310b316931,
  0xab989310ab58931073589310b416931,
  0xbd9ea310ac1e93109c1e9310ab9a931,
  0x7a928390729283906a928390ac1eb31,
  0x82d283907ad2839062d283908292839,
  0x83d2839073528390731283906b12839,
  0xb3948390bb548390b35483907354839,
  0xbbd48390b3d4839083d48390bb94839,
  0xbb168390b3168390bc148390b414839,
  0xb4168390bbd68390b3d6839083d6839,
  0xbb988390bb58839073588390bc16839,
  0x9b54939073549390bc1e8390bb9a839,
  0xa3d493909bd49390a3949390a354939,
  0x83d69390a3169390ac149390a414939,
  0xac169390a4169390abd69390a3d6939,
  0xa39a9390a3989390a35893907358939,
  0xab54941073549410ac1e9390a41e939,
  0x83d69410ac149410a3d4941083d4941,
  0xac169410a4169410abd69410a3d6941,
  0x9c1e9410a39a9410a3989410ab58941,
  0xbb9ac410bc1ea410ac1e9410a41e941,
  0x521820004a1820003a1820b41eb49,
  0x4b9820006a182000621820005a182,
  0x64982000639820005b98200053982,
  0x6da0200064a020006e1820006d982,
  0x532820004b2820003b2820006e202,
  0x4ba820006b282000632820005b282,
  0x64a8200063a820005ba8200053a82,
  0x6db0200064b020006e2820006da82,
  0x5c382000543820004c3820006e302,
  0x5b90a0005390a0004b90a00064b82,
  0x6c10a0005410a0004c10a0006390a,
  0x3b28a0006e10a0006d90a0006490a,
  0x5b28a0005328a0004b28a0004328a,
  0x53a8a0004ba8a0006b28a0006328a,
  0x5428a0004c28a00063a8a0005ba8a,
  0x6da8a00064a8a0006c28a0005c28a,
  0x5c30a0005430a0004c30a0006e28a,
  0x6e30a0006db0a00064b0a0006c30a,
  0x64b8a0005c38a0005438a0004c38a,
  0x4a192000421920003a1920006dc0a,
  0x6a192000621920005a19200052192,
  0x639920005b992000539920004b992,
  0x649920006c192000541920004c192,
  0x542120004c2120006e1920006d992,
  0x6e2120006da1200064a120006c212,
  0x64b920005c392000543920004c392,
  0x5ba1a00053a1a0004ba1a0006dc12,
  0x5c21a0005421a0004c21a00063a1a,
  0x6e21a0006da1a00064a1a0006c21a,
  0x64b9a0005c39a0005439a0004c39a,
  0x6dc22000543a20004c3a20006dc1a,
  0x5c32a0005432a0004c32a00063b2a,
  0x6e32a0006db2a00064b2a0006c32a,
  0x64baa0005c3aa000543aa0004c3aa,
  0x6dc320005c3b20004c3b20006dc2a,
  0x2e0630001e0630002b0630000f063,
  0x6c16300036163000780630003a063,
  0x1001b38b1c01b28b1c00f18b00078163,
  0x34000000240000000c00000004
]
private def tags0RR_5 : List Nat := [
  0x6c00000064000000540000003c,
  0xa40000009c0000009400000084,
  0xcc000000c4000000bc000000b4,
  0xf4000000ec000000e4000000d4,
  0x9cc000009b4000009a400000994,
  0xa2c00000a1c000009fc000009e4,
  0xa7400000a6c00000a5c00000a44,
  0xac400000abc00000ab400000a84,
  0xcdc00000cd400000aec00000adc,
  0xdd400000d0c00000cfc00000ce4,
  0xe0c00000df400000dec00000de4,
  0xe6400000e5c00000e3c00000e24,
  0xf0400000ef400000e7c00000e6c,
  0xf6400000f4c00000f3400000f1c,
  0xfbc00000fac00000f9c00000f7c,
  0x10240000101400000ffc00000ff4,
  0x104c00001044000010340000102c,
  0x1074000010640000105c00001054,
  0x110c00001104000010840000107c,
  0x11340000112c0000112400001114,
  0x115c00001154000011440000113c,
  0x1194000011840000116c00001164,
  0x1344000013340000132c00001324,
  0x13640000135c000013540000134c,
  0x13940000138c000013740000136c,
  0x13d4000013bc000013b4000013a4,
  0x13fc000013f4000013ec000013e4,
  0x165400001574000015640000154c,
  0x17840000177c0000176c00001764,
  0x15d000017ac0000179c00001794,
  0x23d
]
private def chunks0RR_0 : List Nat := [
  0xc1382800609c1582da5609000d09b5b57bef908005babb2c4320800672d8da75f7c80001886b1b9171d91b100018ff5ce3ec858f8006b9c7f8fb20e3e001ae71f640c7e0031eeb8c7d8ff1f000d718f71f63e001ae31ee3d,
  0xb697658adeec537b74ce2cc436f9b2b75be975d8d5f56dedd2e2608683884006b1d658a40035f6c38730d800d6f8670d000c3386b0db5fc320019bb35be182c0062ac538adbadef001acef6dee0017b6f75ef66b7b4006b5,
  0xd70234503ab6fe0035ce3dd719f4871282b45ecc1b9c1a03b87ac750960035ce3d0960641a90e250f000c800d718fdbfb8911a0d40063e09790c0c8357d0064006b8c7b9a05c143096dfc258006f2de2e262a000c8add323,
  0xc5600345da6b4c0033edb67200001b0a1706e3c001f7252069c438e000e39c7b900fe1fc001a221eea9f40003ee4a5d93890018fb1fe7dc8612dbf9b97389153ba7d3ecead4d2c759f5d425800c7fae4d09b97566e40063f,
  0xc8d91f2481a7124a5c8be1c9b93dc40800708c049e5070ce5dc798976ee24000190fe1fc00651032064006b9c7a438dc9b9000fd1fabf6508fd00063ec8791322e44001ae31f65fcc99a32f663c8991732000bdb6feef310,
  0x50b915e39de790e6c5ebf6000065c88b97560d586bbd7ca7781d1bd701915d964d752f44a5e450001fcd2386316e5c480ba7b0fec1b64d000239f0bdc461914003c47c877986bc87ec0001c01c09cf91fa8000321fdd5835,
  0x79b9101ab7f738e84fb3ab78ee25dd8b9798fd5e128503af05c08fd72e445c2b7b34623df0b8611c4b1d93c2000eadd0b9c06af35df8b9792fd96be453bcf11e3a8561af95e38007901405eb81c8a0001abab7eaefc5cbf6,
  0x748f4052a840001fc0cbd37b40d9c8b8871a138a2403c9a001f0bb1228ec9cc08ec8a0031f63fd7190cdc9f611ae70fb0000ff8f75ceb8c7e06733e6a7e994b33669cb594f2ce65ca998f2ae58cad95dfb000c7d8ff219b9,
  0xc3b950005a6720d05b5356bf194c006b9c7a0671feb8ccf9ab33669ccb98cdcb9f11a2805c3d3ca40003fbc6034e39c1b921fa445ca6510001fc0cbd3346a11e301a50ce45c5bee09c6f1e7e4f000699ed1bf7dca18fda84,
  0x7fa6ff2d000d179630c35664976b2c8006d4cb2ed658000cb1985db21c0031f819d71ae71e88d21c2e1e03d32502832f662cc19845c000b92c8990db5b68da72b800c7fae4cb9ad97b9580063fd72654d64bccaa001a7355,
  0x1ae35ce3f342235ce38450a070fd3e577ae14953e677c6f4d08006c7a0320b6bd3400304dcd6339a0005edb5572592b13be19880007f374e3f2d8007ed94b2de52001a6b4e66100182eee660001ae71fbfe7a6685e63cb,
  0x3728c0d33cd34443dd6bba3178f8003e23726e40063e033ae75c63fc7b90f31be2ccf997333e20018fb219f66feec5cb893d6e0033edb6ba8c3edb0000fe1ed14984857ad40007fd38ee1fdad706cf63598005b0b59ec69c,
  0x752e1cd110f14cee721b91100071fa838702f90ef84d79798c0007f034f9c260bf7bb90c0063ec86ee9d890f3ed94b1f0007c46e43fb7f738450c5bcd74068887baf75a7d8fea2f34afd1deb9b7580685e3f777c4ab21800,
  0x296df1c33d2125ae8003e2372dfdce035038ee41c3e476e51b3380006a203318fd6f8e04c4912316697329487a06f9dcbb7071998003e2372dfdce035796f45fa8a6773994003e20326e5bfb9c06aee9cbeb71fa24dfa652,
  0x379af4000197c46e75d37f74ae81c88a1d79aede6404173af0000197c46e5bfba5740e475d0a1d77af1e614b172e21e708ed740005091437ee21eb08ed78001f11b96fee701a81c7ea139ffbbc7c86f35d80006a2033398b,
  0x7c46e5bfb9c06ae440e080d743f5be381316449c4665ccc2fca43cc7ea139d5bbc7c86ede83e53fb998000197c46e5bfb9c06ae440e080740e975d3d1d79af427404172f31e965a3be4501c38176e248c4b86d74001de3e4,
  0x11ce1889381d7cf31faebb772e3f330001722f5ee6be000065f11b96fe0d5c8880ccdae9d2ba022862dbe3863488bb5e3cc2962e6026bc000f88dc8926fee701abf509ceadef1fd17aef75e0001fa24dbe388317ae800019,
  0xcdf9af3766ccdb9ac001b97c4dfc7eba5741999ce38631262c896ba34cea9d83b214a7e8d1bd0778c35d80000feefc0d3f4c887d9e1646c8eecb2488ec97ae8003e20326e43fb7f7380d5c8880ccdae9d03a5d78e21181a6,
  0x1fee30c82a015cc266eb8e00358dc6b8c002e45c7b8cc86e3000d738f48694130944a890005beb86e4ebc000f8946290b92a4000680c4b9bc0007f0f63da0466e00166670134cda002dc5d762d9b0000197c58f75c669,
  0xa20001f16b9c7b76adddb6cfd9ff37b7fa252009f10ba20608be62da20000dcdc6c7f8f5f16b9bb56eedb67ecff9bc86d129363fccf10b3692db588007c58ff5c5dab776d9bfc809aa233370000ff8f40d3f424204e03dc8,
  0xb8c07c0f8000fe0680d0000fe0540a8000fe040080000fe034068000fe024048000fe018030000fe00c018000ff71800801000608be62da24002e363d3738fdf16b9bb56eedb37f521af28818e1ffac64010b936680dc4b7,
  0x1fee30520a40003f84c0980003f8490920003f84708e0003f84508a0003f8400800003f83e07c0003fdc60780f00007f06c0d80007f0640c80007f05c0b80007f0560ac0007f04c0980007f0480900007f0420840007f,
  0x1042080007f0f61ec0007f0f01e00007f0ea1d40007f0e41c80007f0de1bc0007f0d81b00007f0d21a40007f0ca1940007f0c41880007f0c01800007f0ba1740007f0b616c0007f0b21640007fb8c15c2b8000ff7182a054,
  0x138270006b87c42684d000d70f884c899001ae1f10981300035c3e212a254006b8c7e23446800d718fc4608c001ae31f88b1160035c63f114228006b8c7e22444800d718fc44088001ae31f884108002e30831060035c63f,
  0x190320006b818e31c006b818a314005c6182304006b8180300006b816c2d8006b81682d0006b81642c8006b815e2bc006b815a2b4006b81522a4006b814e29c006b87c428050000d70f884f89f001ae1f109d13a0035c3e2,
  0x18f75c901202002e30ff1fe0031eeb91fc3f8006b81ea3d4006b81dc3b8006b81d43a8006b81d23a4006b81d03a0006b81c4388006b81c0380006b81ba374006b81b2364006b81ae35c006b81aa354006b81a0340005c6,
  0xc7a4bc97800c7a4a094000c7a49492800c7a48490800c7a47c8f800c7a4708e000c7a4688d000c7a4608c000b8c4588b000c7a4548a800c7bae48690d0018f75c90b2160031eeb92124240063dd7241482800c7bae482104,
  0xc7a588b1000c7a580b0000c7a568ad000c7a558ab000b8c540a8000c7a53ca7800c7a538a7000b8c530a6000c7a50ca1800c7a504a0800c7a4f89f000c7a4f09e000c7a4e49c800c7a4dc9b800c7a4cc99800b8c4c098000,
  0xc7e66ccd800d738fccb997001ae71f99532a0035ce3f322644005c631c638006b9c7e634c6800c7a60cc1800c7a5ecbd800c7a5d4ba800c7a5ccb9800c7a5c8b9000c7a5acb5800c7a5a8b5000c7a59cb3800c7a58cb1800,
  0x38a0035c9c4388002e31c13820035c9c03800035cbe23706e0006b97c46d0da000d72f88d89b1001ae5f11ad35a0035cbe23586b0006b97c46a8d5000b8c6a0d4000d72f88d39a7001ae71f9a03400035ce3f33c678006b9,
  0x3fe0031f9f43e80031f9f13e20031f9ee3dc0031f9eb3d60031f9e83d00031f9e33c6002e31e13c20031f9e03c00035c9d93b20035c9d53aa0035c9d23a40035c9d03a00035c9ce39c0035c9cc3980035c9c8390002e31c5,
  0x4440031fa204400031fa1e43c0031fa1a4340031fa1742e0031fa1542a0031fa134260031fa114220031fa0f41e0031fa0d41a0031fa0b416002e320740e0031fa0640c002e320540a0031fa04408002e32004000031f9ff,
  0x546001f12a1542001f129a534001f129752e001f1294528002e328d51a001f128c518002e328b516001f128a514002e3288510001f128750e002e3239472002e323546a002e32324640031fa284500031fa2644c0031fa22,
  0x716000dcb8a714000dcb84708002e3319632002e32e05c0002e32dd5ba002e32d95b2001f12cf59e001f12c758e001f12bf57e001f12bc578001f12bb576001f12b3566001f12af55e001f12ab556001f12a554a001f12a3,
  0x8d80000cc6b8d60000cc6a8d4000dcbcd79a000dcbcc798000dcbcb796000dcbc9792000dcbc678c000dcbc578a000dcbc3786000dcbc0780000dcba1742000dcba0740000dcb9f73e000dcb9c7380000cb91722000dcb8b,
  0xa10000dcd07a0e000dcd06a0c000dcd04a08000dcd02a04000dccff9fe000dccfd9fa000dccfb9f6000dccf89f0000dccf79ee000dcc9b936000dcc98930000dcc9592a000dcc93926000dcc8f91e0000cc6d8da0000cc6c,
  0xd739db3b000c7b9d73a800d70f8b3a67400006739e730001ff38e710001ff38670001ae33566a00006734e69001ae32fe5f0000672f65e001ae71fe3cc780031ee3bc760035c63ac74000dcd20a40000dcd09a12000dcd08,
  0x171b345c6000f8b2b3e2000f8b2ae4f0006e7289b90006e727bc70006e5e3b8f0001fdc787f0001fdc738e000f89bfb7f00171b596790001ff3de780000673d019001ae1f1679cee0031ee78c7a0035ce3fcef8fc0063f,
  0x5ac8bdd9b863159ec003b425a525f2e7a00077c89ba0768df052668000e71c204c72207040128cd59a4a1b7e172e947e8bf702df1e59de314e69db8a3cac000468a0170f69ebe5f3ef979f7928caa00026144ccce235be51,
  0x799969ff1bf5b0e80536b17ee069c8b7e1004a7343b47024b45e3e5cd0001ce3840384acfd385d62001ce128cd59a4a1bfc7fee1026391100071fbe7b6fd9585cba514d9ec00128cd59a4a1bfc7a6ffdfa14474c7df3d69c,
  0x708073340387c84a1fb880cd59a4a1bf47999ef59129766ed48a1467979ec0001a6fce20fbbd6126699d06b20019edc71297a88bdeab865b0629dbe7b000e99d99f7314f49da2d8cf6001ce128cd59a4a1bf4708ffde9e7b,
  0x7be52c26b7d148001ce128708071fbe68070201fa67b76bac894ba6cf4eccfbe9c3148bdc367b000e70943f476a069bf3883eef3b2b0b914ce9759000034ed5bf3883eef59e7093172e95da800252ed4a592e7cced40039c,
  0xcb8e94520007c0f30d13e134c241d03b5000e709466acd250dfa384038fdc0d67b148f81e61f77c2e98d3129740df8498a40019edce3840399a01c3e4250fdc4066acd250dfa3b5d644a5d367a7667df4e18a70cdf1170a4,
  0x1482e32fe5ecd79c339e74ceb9db1fe3dcee0673c67c140ffc943eccaab6046bd73eee39c43b472862f3400078ae080dbb5000e709466a7e8fdb296692879a052391034fdc95eb170adedda84c808c39fd2d7766fe72e8ba,
  0x17197f2f66bce19cf3a675ced8ff1ee770339e33e0a0250fb32ae50cc8235ebbff098e08533836fc6fca23cdc9193b2564c704001c88a41402e32fe5e250fb32a88d7aef4dffe6878c6fde6b8276a6881bb8d7c8139c1000,
  0x641ab7f738e440e3cd344e2087bba76cfd41c3cb7c8ecca303b000290468a0170ffde9bd7cbf9cf2f6742519af3abecce19db2ae3fc7b9dc0ce78cf8e0a018bb28ededc904e71cf18dfbcd7146888783b710064000a4,
  0x76643ddd3a62280ec1d800032f375d914792ee8a23b3000065c5391148e9887bcd705aec520006fee61c4666cc6e280037fca4e7cfb3e0c8a699c1000722065bf83bd762932939f3ecf83229a6148000d138821e451dd0a4,
  0x9a8bde5bd537a0ec000196fe0edd0e6672eee9c8ba617e51052404d762900037f7380d5e63bf7ea4a5d5bf43ece980001906ae444037f076e87333971fadf1dd39c0382fca4944796fe9fd84e5acf9052000722065c50a4,
  0x7eefe9e81f6ca2249f03b30000675d8356fee700e080076f302640479cff1f1b0e070e39fd3ed788294ef3811480000cb7f7380d5c88800380edd0e66774e5c7eb81148e235b8937e8fddd8ba970ee3853037772f91ea3f5,
  0x34cec8fb3f750a7e5cdb851fa4a9cbbb3000065bfb98076e701a880039aec521df7023f5d2bb38081332d0387d2069fb9f67c1914d30a4000065bfb9806a200521df7023f5cbebb7380701de6737e295ff8387d2f900d30c,
  0x3bedfdce3827cf8f4fb3f77e2a14fd39b77a3f452b0c72ef78d1092750f6f1dbdb000f80d11a67c38f4000197e8f8cfb6517c0e08d11a67c2fb00003b033010263b3034fd0fb3e07be699eb8003bedfdcc39c7ce6fdf33d1,
  0x7b6001cd9bd3bcf95c030d146fe5ed8006fee632e08e7ecec8fb3d7000065bfb98076f5de604c808f25e765d17ee972e08e7ecec8fb3c90002900cb7f7300ec1a9df7aefb00d3db098c39e4bce7f8fe9f403a14ae05eb800,
  0x1fae8d42a867d2e89f58a379c0000c83b77e069fa1f6764dfdcc6ba11cf84ff1a47d6f54debd5000f24520196fee601d84c79cf8f2eb8e7b6e94473d7765948fb3ce0000ec260196fee701a8fd17efededa8503af11c09de,
  0x76e701a8a4792f38efbd71fae5dd2bdb3ed9a9fa3f6ca59a40d65c7ef975429fa098ef5d9b0c0a18edef3861242900037f73077deb8fd74aecb229a67b6001bfb9c06ae05cd81d7ae0000cb7f7300edce3ce77e069eaba5,
  0x34efc260bf7f6fa0000196fee61d00fd7aef341db9c79c7d9fa01a7eea14fd3c9754298df3e57acf78260bf7f6f240030d618f2deb00007668849bc9c86299e48006fee61d91a2126f85e700034424deb3c9000065bfb98,
  0x73024dc43aa06c291f43c97d00034cdc6b8c000be2270f10aaea000cfb751fe0006f6edc51bfa000065bfb9c076069d1a8550ce89f4beb146fe4000d21a97c1f88005ccba2f6df0620fb0000196fee601dbb27547d8533f4,
  0xca2001c09f6cd4fd1fbe690358e9de9fd70c4b49638ac74001d0bcc1738fc005efcfb9fb3fe82c47a11bce22d0b8f4001f6ca4fd046b9c708ee9cbbe825243dfbba177ea140e1fa1fa24ca20bf723acdf294909edf31d800,
  0x6fb8e80038409c201d2baa7a4e720263f09877c8a65172f8eb2d39a70d99d17bd8c740001c1bc7fb99c0012d292ef72d00034c7ddd76550000edd01df74ae71c23d37be0e0d33e0710451cb928ca596dec22e70c4b4a4bbd,
  0x738e100e84f7cafc81d01a7b4f10d0e3a000e71c21de222f5dbdb8517a23ddeb8603afc0003aa7a4e104063a778f935e9de070f68fb3f77e07f733be62864b9cb9fd000e70a5b0e72eef72d1fd70c7f4003aa7a58e8a584d,
  0x61c2fdd09df77ae047dba4258e1848b877521375e9fd000e71c20a20387f451000754f49c88a2296145be8a2000f49c884c754e7201404286e5cc5914742fc1c063a6f8e185e88f7b0289f2a85788068973f3144001e904c,
  0x7a47f5f9b7c70cf7c48b873fa001c239c038200a4bf070277cef39a778f102712c808f971f94437ae55e8bfd3142401c3a77e60007e8fb742e90ef92c77afc0000806f8e1848bd1d7a0dc273d87be8bdef800708e700e080,
  0x74e85e23da17fac4d09fad66f7c001fd722289d53d2738e107e8fb742e00ef9147bee180e84f77af7c003d2098245c3ba90a26f2014047b050d17bb17be000513aa708200fe98b228df1d08fd3fa001c239c038200513aa,
  0xe71e93aa1447f5c8bdf2930072d3bd7aea15f80a200062ca484c73877cef3a117f0054292c7890040040180850cef1df7e4f940d1bdd66f11d4be63f3004003d23fae44260a2738e11efb7c03a13df939b7ca068ef9de,
  0x1243f5d288ed7cefc0d3f43ec4a1d5c020747f4000a2738e114281d3faf7cfb4022507f4003a5144e5dd5c011248c1d0e45804001c33d03166256bbb7802001fa3f7034f7c0039c1fa3edd0ba434c069fa3a23ec4a3229fd,
  0x72f999d0b7e228ec0000a27387f60163a1fa2f5d83e73ec069fa1fd000e85cc63ec740009466a7e99a40d1437ce13187404804001d2b8472f009d089217a239e63e10a0ec1d800034d91601000144e71c21fd77af94efba1,
  0x3f98e8000a27387f71d0fd742df9d71a62287d8943b13fa001c239c3fae440e080144e95d8128cd4fd1fbe693ee50dd7092d7ce19e63fe3140e1db9142539571d0007e8e11ce391038fdcfbe52742df8d310f228eb9d7000,
  0x9e141e66450018e8febd73bee84ef0a2738e135bb977be24d4281c70eea5d8b801026f451bfa3f4df1f2bcf28b914001fd7ae77dd09de144e71c23917619984001c127addc3ba9774df1e23bc7e86f41b92976e515e83e5,
  0x6fa000fe8a2738f5cefba1c75914d0eb772efd1ef893034a15c3ba97ce204deb7c7ca5271d000738e10c5b7c03b945f283a7567d9fa3df034685f394b342000278507999440063a3faf5cefb9c708ee7229126f80741d3e5,
  0xcacff4510007398e8943f4144e11beb91038fdcfb9fd100e04efb7c2244b5d766acd250df29bd75269049bdc74b8fc51000c74e709466acd250dfa1fd804f7c0d285d624adf3b9b7caf4c261df5af011d0bb72962fc28b7d,
  0x28ac34283bc7940705eb916f80d8a5112292291dd112000e85ce3847982f587404c7e131d2b9114c2000e3fd7a2df1cd3bc070240a2ba728a001ce3843fb8e89466acd250dbeb91100df1c098a3bef305114961cede02038,
  0x7426fde884f6fa0edbf1ba293949c3128122ec02780006c131fdb7d00020027b9109e001ce384702e6c0e9fd000e84890a2708c342838117a3f5e540374a50c3fb97d76f54c591170cdedc288f28a0005139c70877cef3a1,
  0x9e0005114537e13dc10367fe064891fd738e10fb3f47be0680e1fa7342f18639779e450a42d7148ed186000766f448a63b734000279457985140003b722289ce384375948fb128756e09fab82000448fe8a2738e105eb0e,
  0x4fab3eb230c0019f5a0b38bb4514000d266b0848a0001440d80c84f738e10ef9bf77a7f54281d7be7d9ed914752e5c48bf070c448000a2738e10891fd09e514dfb8206c065ffb0c7b64531f3a972ef807db0d7eae01ef1a3,
  0x348c0ff3d07d6b61f800076423b25be179a698510a40fef800037f1702e00008c3e9231ee0003406e293bdb0002d8a084981ef54005eed68ecc005d375cec000340673835d7000ac5494f439b000bb952a52ac4e680030a,
  0x74c00087bcd224e09f8000b9aff5e50007c0eadce38e14413c890a177ef280d3f03bcec5de92e50afaf5eb8e000f35d010fc96efc4738e7a4f78508a67d6a18973ea752b5cfcbe471c001f83de346fc000145ba6ff40003b,
  0x7384a0fb644776e3dc4b8900192f2608ec9c7ec50be3ca0284003ab738e10513a01fa2fcd0bbe7638e8fdbf27ca0696beb37da7e4fd80050aa18fdbed7a0b5cfd800ca2525be63a000fc1dfba6252e45f1bbb06d92de908e,
  0x6f8f48516b73f8efa00948290001e639171613a018b8286e71d5bf5712000fb644c8d91f24b9c250f81d5ba671e2848791279a2840039c2507d9d5e44c8d91f24be074ce3dc48a1142001ce384723999fab978082fdc7800,
  0x744fe02701b3fce30a40003ecefde6389034522018ba6fe2ec0c92828ededd10367f01380dbd23fce305d000034e71d28fd746fe542a8606ce88510ba77c2e8003bf3ece240d3cc17050dc239c74aeac7eba37f207543036,
  0xcd700c5d947ce0dedc904ec9aeedf83e776ee30d31fe78a2e80038c7b20ddc6000374f34d31bf7b2fc00010f79ae64d31297b2fbcdfbbb0007d9ce39f74a4a1e73957e0e98001f66fe2800c9287a60d9f78bb28ef480d37b,
  0x32fc1e31f77f0a19d1be517c51c00391140f4dbfbda7de2edecbe13eefe1433a317c3f07e8927a0ef5d11bd76a248003ef7228c0ff3c57dc699c588070c528c53d037ab59debb72582ec001f6174e99bf8a0170064943d3
]
private def chunks0RR_1 : List Nat := [
  0x74d9e6f73b3537829feb3976a00329e19b5ed39d300017197f2f66bce0dfc0ca3947ae88005edbe0b9dc600037a8f72bdc9642c8ae09bd000b8146d6047a0011d23db926f4003ca68174ae614534c000503d95b0f85e9b7f,
  0x374e29e6e5273e13dc11dfc89919e41443be001bfb9c06a0d9c8ba10ff999d2b9514cee1d4bf57d0f30a238f5080005c65fcbd9af3866411a281e99ba7e0f37269df37f919cf3d917c3f1423bd37e002f6df0536eec00699,
  0x48cb9eb194a0000d9c8a843be2e32fe5e2506fdc58800fef18468a07a651cff2307dce196c14a7a051c001df06ce45c239c1004a00e66aca4fdf34e5b37450dd2ba17983f4530bf6f8f2df33d17e67f9c42840000d9bfa84,
  0xcbd9af3808d06c77c941bf712c1de3278744e9b3cdee7678299c94ad3da8118341ba6a6cff14a0018db50a3000091973d633fc0034ca845902e32fe5ecd79c0468363be4a0dfb8960ef193c3a274d9e5d9e0a6737b9febb5,
  0x3d9596448b1790001c8b8b100e18fc39e0027848ac528688591d54d76a002b01a803f3c2201d173c002b19e323000e932109710b012382000a10468363be2e32fe5e2506fdc4bc6cd79c14d9fe4600034ce61508b205c65f,
  0x78ae4888b9dc96b61e98be7cae45c584ed7b865a75afc399e6f73b3c14ce5185d31b258d8c5b26c01b4b735176a0f16cadd704260d502152af227951623091e04d170c03ca0ab82000234503d33a27362041431c09003452,
  0x78c0d8a3b8814023735e70c9a1fdc18a67284b9fc699cc252aed382d17a79a6b6228b7e0a50003bea105c65fcbc4a0dfbc606c51dc40a011b9af3864d0fee0c5339425cfe0a55dad32b21c4b074f0e8b32648c9462dc98fc,
  0x4f0c1f0ebb5790ce704df328ad8ed53556c3776ff66067cf20005f07f9735e5341bd8f21aab5ec60c2d3f592790002d9318b92c898e5bdc00ddd93ddd790002e9dff672ed40034ed216a9b1b8200077d420b8cbf978941bf,
  0x1c45aeed5ec69afcf3035400974d9cb3ebfc0100066066ae4c7e39217197f2f66bce0fc19f804b9658c02000316b62eedeb6ee609bd2d53113adf9800bdacd54e95dcc0cfe6f0248700f802563008003048d92c71e5f8000,
  0x28ad06ed5ec7e7981b3b3fbeaf20001df5082e32fe5e2506fde303628ee205008dcd79c32687f706299ca12e7f0b21c4b074f17b5185f07f8e89c8bd3716139e2ebd10062dc32d87262f9f29f879e52f45e8cd1ce09e4356,
  0xce02341b1df2506fdc4b0778c51dc40a0c9a1fdc18a67284b9fc27874452af6bfc4600130cb4eb5f6ab0e363802f22e9b39c1b815a66046cedcf0f36abb57b1b13f3cc0528005aa790c61b05b279000304dcd673004003fc,
  0x37ee2c2f07f14023735e7028f935c438314ce50c5b931f8e48af336cc9923253c625cf1488b9dc96f4c276bd7f0b60405f8c04cc19ce1ec07834751756945995547b8713784400752b5ee9f1ec790001422c817197f2f66b,
  0xff1985f8c40d59b4b2fbbb761a6b716db6eee1b137e6001422c817197f2f66bce02341b1df2506fdc4b0778c51dc40a0c9a1fdc18a67284b9fc278744d39c13c865187345e8cd1cf200034e06ce45421df17197f2f128,
  0xb517d58d6030016a9a7619d16ff1945f8c3b9519836a64f6ceeeb136c56ee9f000bdaa11640b8cbf97b35e7011a0d8ef92837ee2583bc628ee205064d0fee0c5339425cfe13c3a26c6f230ce8bd19a3b496947e784b4ac34,
  0x7f09e1d118b7263f1c93917a6e2c273c5d7ab60405edbe10059b15e0bd0d2d534ec33a2e9f6036617e3040e22d6ce706df3bfa599a62aa8f30e26f08800ea62a057c3dc01c005aa66cff2fa5b36276d5b55bb6c5771a9b68,
  0x7ca13b5eb2cc405e963374beb3a52a1ae52b87abe2413dd58ea02d9110655cf486002706202540006b01244cc3c00345b246597e21a000508b205c65fcbd9af3808d06c77c941bf712c1de31477102832687f706299ca12e,
  0xcf37b9d9bc8c14ce6e8a54d1ba3c0380050877c5c65fcbc4a0df87f14023735e7028f9341b388706299ca18b7263f1c9434c38f19c492e7f0e8ad7b0fb645b9c5b910dad833cbb3c157bad56191a1a65e291173ab61e98be,
  0x2506fdc4b0778c51dc40a0c9a1fdc18a67284b9fc27874401d185eebdb8a61a5afc32d3803800508b205c65fcbd9af3808d06c77c941bf712c1de31477102832687f706299ca12e7f09e1d1007d330d30cb4e7056aad7b63,
  0xcd79c0468362506fdc4b0778c51dc412e7f09e1d107f141934c5b931f8e49c8b8b100d39c1254cf2c3ef73b3b648c305324673871943600da5bae88636970f5cf000b4d6bf4668e4a8001422c817197f2f66bce02341b1df,
  0x78baf44018b70cb61c98be7ca7e1e78fc725a6756e61d5ce7b0ce8bd5ec934f32c6839f99c5abc2b9ff37b0f6c7a06e49bdb55a0d899530b195313bc86f061969437afc054de800bada15e40003bfa64b1a845902e32fe5e,
  0x2bc58da0b9eb777159c5dc6eecfeeea9d9bca8e1ee306169fac914a00062dbd1889c30f400318627725cf00000ea11640b8cbf97b35e7011a0d8ef92837ee2583bc628ee205064d0fee0c5339425cfe13c3a2722f4dc584e,
  0x4f72c6b40f909166e050ac37a0001b391508234503d33be2e32fe5e2506fdc584e78c51dc466bce19343fb8314ce50973c5d7a200c5b865b0e4c5f3e53f0f3c7e3927f0e24a5ac860e9e1d114a00e6f6f6bfc4617c200b36,
  0xcfae19e2e3c79efe2c91f14f70ec17e3f5b35368718eb240028bd64328705193db9fb8fc003f8c609faf7dbb1dccd85c65fcbd9af3808d140f4cdea9dbb0ddef043b510122b9595464b66c61bd000234503d317cf9670377,
  0x706299ca18b7263f1c915e66d9932464a78c4b9e291173b92c40386c7852af7bd309daf56c0be7ca7e1e7bf871252edddc5c61710bd8ee6169f9681bd59d7614eb12b939e6f75920910ee0527b1592c6cd8f91f2002ec1b4,
  0x11a281e98b8cbf97b35e7028f934ef92837e1fc1b388706299ca18b7262f9f2b91716139e312e78baf44009d59d8b6dcdd89625ed8927bb6f0ec089bd0000d9c8a843be2e32fe5e2506fdc585e0fe28046e6bce051f26b88,
  0x97d182059f133c790565709e41231f8005097bf3e8f53be60c1b147710280468b8cbf97b35e70c9a4a0df87f706299ca5925b0f4cc5b9317cf95e34e16f337d671bdb7376141312b866f4005ef3045ef16d920017bd6c284,
  0x1eaf19c412e7f0235c494b7162e32fe5ecd79c0503d3b865488be3fadc7c65f1a089412ac32d9b19931b55b5b68da71f800511a2f46e19d1e8fd4ae90484a62b4e4c0009a5b11d59f19140067d17197f2f08d140f4cfa015,
  0xcc9923253c625cf1488b9dc96f4c276bd100e196c0be7ca7e1e7bf871252cdea9dbb0ddd675d7bc10ef1eb79536a20d5cdac7ea0985917b936dc8a811adc45c005d82a445ec32d9b19931b55b5b68da48b80051136aec67d,
  0x7263f1e312e78ae4888b9d722f4dc584ed7a201c32d817cf94fc3cf53b761bbde0c7aa6cd5ad0065128de8003bf7bf3e98306ce45420b8cbf978941bf7161783f8a011b9af38147c9ae21c18a672862dc98fc7245799b592,
  0x29564af7e7d7a613b5ead817cf94fc3cf1f260c7a9173706f541377b73892ec2d0064c4a1e5c36f23e4004e0baf0ec4e9b46f20be4d2820017bf3e9b850877c5c65fcbc4a0df87f14023735e7028f9341b388706299ca18b,
  0x370b49413771e49ef16c7f8ea12dbb0321597b64d43a33c6d0244b9ac67902580006ce45421df17197f2f12837ee2c2f07f14023735e7028f935c438314ce50c5b931f8e48af336cc9923253c625cf1488b9dc96201c363c,
  0xc7852ac95efcfaf4c276bd5b02f9f29f879efe0c18f50973866fa2c13a6d1674ba8ff1d7168d01597b4f219222f0e8245179e49ec25800094056b21170017bf3e8f51719932464a7263f1cee4b11a281e98be7ca2032fe5e,
  0xfe28046e6bce051f26836710e0c53394316e4c7e3922bccd96c04bb8ab561e84b0000d9c8a843be2e32fe5e2506fdc585e0fe28046e6bce051f26b88706299ca18b7263f1c915e66d9932464a78c4b9e291173b92c40386,
  0x25028046b6ab6b6d16356da5e7b87c800508280ef8b8cbf978941bf78c0d9c18a511af4c5f3e550cfb8a3b882599af3864d0fe3f5ca5a6ca76b9b5619b5f86edadb452a5c4bd2c66e93a43f8001f2a10ef8b8cbf978941bf,
  0xd01845a7357c82a080068bc33a3747e90bdf8b1a7363c228b00068bcfb8d8ed000738281bfbc07b42485db837c2688490001719af3884c06d00df39480359c8a4000c33a3747e900d21c8e99da87c6f4001df5082e32fe5e,
  0x6fc134a5b87712df1c309153a0032d1137120024098a726e1848ad2000898bd8191402e1e9e5f09013b2f4038004a3359483e39c54ebda7de2edf09f7ce4e644929d000a351ecda22aa740068bc33a3747e90b4d9e6f769a,
  0x9a0000ca84144e709466acd250de5ba07083f4488fb1787f02694b6fce59ef92b09a001c3ba90a2e440e04d06ef90268007a4f9cfe1a577a7f000226032131c888053ae714212803828b353a0cd250de9bcb0702fdf23a1,
  0x738a15c201c224e81e681909bac495a8470adee0109077af84899a27542440039c2519ab34943708135c33a81000e9c8bd37bfac426800032a105139c2519ab34943796e10269fd6f86940e8807a4e45873df7cbac41d3d3,
  0x256001ce11279ae81873dfc887d8943ce21ee572330e000449e6b9c708070489a270cea01c83a772eac87e3e3f4ee9e9385d3852c953e661c001c239c038e81e692b730f39e49fa508e15d5189cc66880010f316ee895800,
  0x740f37221f679c43dcae461220001c39c250245ef84d000e71c23910762000e284144e809592809a4b4c566acd250de58bc226df9db8bf070ff81c0003faef45e0bc000f35c510f256ee9c337cccc3edd212e77c52c5e1fc,
  0xa0e61e48fd508f5dd51a509a0001c11209a245ef9a2738a15c201c740f358710f7742f1e5bbe254e15bd8fb6f8141f2a2f074eac2800009a0e0893cd21eeeb1f0917be689ce2857402f0a5bd206c6f9da0bc0001341c112,
  0xace43c00038742e71c2397c763f5d5b7c03b9441d3e51f60001c39c708df00ee517ca0e41d1a17722f000038742e5dc38fd102df048800d1786746e8fd21a4749e0ed2a140002281191c8268000701341c000224c39d004d,
  0x774ed8c4a841782887eba017a0001c3a10340ef33284774ee4949120007d9fa038738e105ebcc77efd40d39117a000fb6527ed9701c3a1738e105cb8fcbaf7ddd01c50a7e9c29891783f45eba07ca288528bd000c095fa71,
  0x3bc691e0bd05aeb61ea3eb3f24a400660bba44c000ef0f05f2050b90002f5d58387422e450b8f7ed94b2e65d774ebc473b22967ecc5b7d508b61da0a10000e1d0b9c7087d85ebf47ed94b2e1127eeefc0e1fa172e45c2e5d,
  0x14c2887eb95178684c4be8ccafe8df000cfadfd830b427d37d6789f900694002e85cd7c0d1000340f70a200058eb2b1612d000e70941f6070e849618b77eeeb5b9443f6f8d4212b000fd322646c8f924fb3ab7c392de6bc2,
  0xcbd9af38671098efc5d01ace4df40008c13f4dd87000032dfc1c3a1142e941d84c17efec5339537c24f1dbe83f6b28006996ff1dc8696292b1d0c88881332e1178006148a167d2b3f80000cb7f070e8450ba50761305fbfb,
  0x6d3880bb0751d7039d20006d4cc0283990017beef34e7300002b8c82a1015cb00063218ad542f0d8e3c005edbbccb588325b54e2c0068dd1ee28000881322b692b89000dfd89dac19c55d9447e6fc0000cb7f070e841de5f,
  0x90e4f98308413149d850b6900f24001013226aa5d3ba0000e092bf4034499dfb95142498005e3bbec41db00013a2d295bb4000678da10b97cebc0030a59e9f6b0ba80017b592dd3be0ff0b606c1c6e5adddc269d8b5cce08,
  0x7f0248dd147706f19c464d50c4b9d1b941fa2480065fcbcf4f35e70ce27d9c239c070e84943ab7eae44263bf17406b393d30007d9e03d3250281e73d30000e1e63a1142e945fc047961305103b3bef38001431719f5dd4f2,
  0x6fe064468a0176f68dfbc617197f2f66bce0521c8bc071a13a018924c6be95a55e3740033f67f28e001ce37f0322e32fe5ecd79c0a4092140235e0147176fbdf09f71760032fe5e7a6dfc9437dcd79c0a40a0ce27db393c3,
  0xd01a0b426857876b591dae6a0d66dcbc3000d61a7e23786001ce37f032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c4962cb7f8ad7028d473a6730e9ec326eb0e1f76476f6d6b4f6fa002df5ae6a07dc0039c,
  0xcd79c0a4391780e3427403124b8146a39621719ee6197ae6eb0e3d7000e40a3da6ca79bdb133869b7e1ee00072051f405d562171ad33c3c44f531866f6f4d65b1338c476bafc3236a96b5eb800b4ce41a0b6a6b57e1ea000,
  0xc5b796e137562778deb8007382e3320a011adfc0ce5fcbd9af380bbc9b9187717b8fefbc003dc72051f405a6c619bdaf37a6c4ce2d7623bf0c85aa5ad7cc001c837d28fa02eae41738dfc0c88d1402eded1bf78c2e32fe5e,
  0xb4d8671c3dcd51a674dea7d3ba974fea3d44fe0006a9d578e7563f6001699c837d28fa02eabd7c13a674de31d3ba7f516a3d4ba9f546a9d578e7563d7000f5ee4b906fa51f405d5c82e71bfbdcc336bd92be61eb8f4c1bef,
  0x176f68dfbc617197f2f66bce0521c8bc071a13a018925c0a351cb106326eaf83cac38ca2010007b9726d7b227cd7160000028fa01ce37f1eb8f4c1b777df8b5ff000b4ce434ce9bc63a7751e9fd44fec0039028fa01fb5d5,
  0xcbd9af38148722f01c684e80624b546a7d4afedee338bf10117028d472c418c9ba7fb871943607916b5acb23b5d014003dcc60fe1c8147d01a0b425d5b936be003257cd6b6f65c56a79b189b787910100039c6fe064468a0,
  0x17197f2f66bce0521c8bc071a13a0189228fa01fc3fec619bdb1405c12f72023385c0a351cdf8375871e1b60c456b5acb23b5cf0c005a672051debbfecded8b183f8d00fdb41684baae71bf81911a2805dbda37ef185c65f,
  0x11a2805dbda37ef185c0927aef0ef7a78cbf97b35e70290e45e038d09d00d83ac8745726f6a30be10f23a0008796f5bbdddb7cc4a1e000642c46df5dc6ef0f000619b5ed3a028007af699c839c6fe064468a0176f68dfbc6,
  0x722f01c684e80624af7b7d60e9e1643a2b930174f3d7bdb0f1185f06fa0034ce617ae001ce37f032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c493d77877bd83a78590e8a02e9e8e9a6730bc3000e71bf819,
  0x7b375c972867283f45fb93314525c93e5b0824069b23758e9e10ca805e792dbb785a365d858498c0e9c0069bd3b268005a6ca71d2ed5bb62720400362670d36fc474000e71bf81911a2805dbda37ef185c65fcbd9af38148,
  0xa4662dbe0fc72457888c3b73a0472598ea1c754e8508a2e002e4b107382e04937f032234500bb7b46fde323951b97f2f66bce0521c8bc071a13a01ae00bccd9bebc372199326e46706201c456013a6d164144c5ab39bbbee,
  0x4fea62afd69600abeb0e0e001a430ad8c000e70468a0176f69bf819b92a345c65fcbd9af38148722f01c684e806b802f3366fb69b3264dc8d923251bf78ce0c40388124e9d3c1243e29a52c62d4f8ddde2beed7a29967394,
  0x3758770a80066cddeebb9c170249bf81911a2805dbda37ef1ae4a3951b97f2f66bce0521c8bc071a13a01ae00bcdf5e1da672199326e46706201c42694b09f1e2beed7a2996c2ce72862dbe0be1f8f95c915e87738008db7,
  0x71a13a01d17c2ac1f16d17000e705c0926fe064468a0176f68dfbc6472a372fe5ecd79c0a4391780e34274035c0c0d3955f5818d80039c170249bf81911a2805dbda37ef191ca8dcbf97b35e70290e45e038d09d00d70355,
  0xcd79c0a4391780e3427403124c1d3c3a7c72001ce0b8124dfc0c88d1402eded1bf78c8e546e5fcbd9af38148722f01c684e806b8185a7eac2b431c000b9369b4668eb198db0c39c170dfc0ce5fcbd9af38148722f00468bb,
  0x546af1578329c64148e16aad357a0780d4da10a4644e3ab838003c3b938e320b9c6fe064468a0176f68dfbc617197f2f66bce0521c4124c1c49000690d25a531e0007877271c641738dfc0c88d1402eded1bf78c2e32fe5e,
  0x6fe0672fe5ecd79c05de4dc8cf68dfbc6290e45c68807115f8da2cea12fb9ec9d939c74897496728391694960018d9ce0b8124dfc0c88d1402eded1bf78c8e546e5fcbd9af38148722f01c684e806b81bebc3b4ce40dc09f,
  0x840031b39c170249bf81911a2805dbda37ef191ca8dcbf97b35e70290e45e038d09d00d7037d787699c81253e89b527a5e02b2a87008913503eb4d5e0840ad5dc6797c87821000b4cdf63a62d6a194dc839c1719905008d,
  0x7877271c6417382e04937f032234500bb7b46fde323951b97f2f66bce0521c8bc071a13a01ae0d19a39c1b88a2e3a8bab30b4fa570ae3cc6d7dd8cb40c1a364b192474e5005ab095d58382157eac325950aab59d876ceaf5,
  0x7e12a84509cabf5a4229ad04d13a44909c9e1140037d787699c839c170dfc0ce5fcbd9af38148722f00468bb71a13a018a07b46fc4957eac26d15daab601426c9d5f3b27497904401b13a33800b4cdf63a653bb52071ce2d,
  0x9d00d705a66fb1d329b908ce7d136a4f4bc056300455e557abf9ad6013ba9218c894764e750508a0031b39c170249bf81911a2805dbda37ef191ca8dcbf97b35e70290e45e038d09d00d70664c9b91afbb196818346c963,
  0x976114005a67202edce37f0322e32fe5ecd79c0a45071b258e454bb1148469646031919c0039055f6995e2a34da93d2f57a7e00031b39c6fe5ac713c3c702e04901911a2805dbda37ef191ca8dcbf97b35e70290e45e038d,
  0x322e32fe5ecd79c0a408d1402eded1bf706e45e038d09d00ed3474ca7769d38b5084ca2d3b302d78e716b10124f191ca8d5c017addb9008a6e04faa3578abc1944a7e1426509d539831253a42abf5a5801eb9e319c8d1e8,
  0x722f01c684e806b805f664c9b919c1b887266289618b724f95ca2d85703b2ca4786463348fc9f188001ce0b8cc828046b7f03397f2f66bce02ef26e46290e45e038d09d00dc40be292e4c5f000786df640dc9c71905ce37f,
  0x806b834668e7202fb3264dc8ce0dc43a761211748620be6dc9b4b6563384edbdf7c10bc86c9631883f452b947ca4b933beeabd601672afadc9fc228006c2dc9ce0b8124dfc0c88d1402eded1bf78c8e546e5fcbd9af38148,
  0x7caf40fc608316f3c6c9636f8b0a550fcad2229c91ad2f12272784200194ed337d8e976a4084265169d9839c6fe5ac713367877271c641c738b5bbdd71702480c88d1402eded1bf78c8e546e5fcbd9af38148722f01c684e,
  0xb4cdf63a5dad19a39e18be7382e3320a011adfc0ce5fcbd9af380bbc9b919ed1bf78c521c1b91780e342708071024a40dc951a8e71c641c738b4210e265169d980454989a52c27c248f15f7690c417cc532d8d7ada58cb94,
  0x9ec5240039c6fe064468a0176f68dfbc617197f2f66bce0521c8bc071a13a018926169fab2124000e71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e806e2049045c5ac1d3c1fe188001bb9829b611400653,
  0x5a049092000786e41ce37f032234500bb7b46fc5c65fcbd9af38148ac86e0194f388a704bc0007382e3320a011adfc0ce5fcbd9af380bbc9b91b2464ac96f0ed33907b46fde31481247d136a5e02a9fa2d1e131d114ec9d2,
  0xb7797f2f66bce0521c8b8d6217242c3226fae433264dc8ce0dc40fc1fa295c939431454c973c57dc445ce9492f0125610c4351114d01b8a895d4f88c4000e70468a0176f69bf819590b3b16ac2000e70468a0176f69bf819
]
private def chunks0RR_2 : List Nat := [
  0x8068c2ba8b560ec27169e16ef28a4b00013ea8d5e2af065020b99622d538e33800cbf978491253e805615b09000e71bf81911a2805dbda37ef185c0924f09f316978000f0dce37f032234500bb7b46fde30b812491892641,
  0xb936ec6539171a161913908cf2584e9b4598512511e161316ab20498ce001ce0a011a2eded0be6fe0645c65fcbd9af381487106fde3664c9b919c992c7cab61f717831462dca3927b2241d609248cf0dc8383722f01c684e,
  0x7202004909d368b30a266c83b288179e1bad169688150935927b000b4cdf63a3c3738dfc0c88d1402eded1bf78c2e0492462499045f65fcbd9af3814871199326e46ca6311c992c7cab61f717831462dca3927b2241d6310,
  0xc5adde511e1a0aa8d5e2af0651691021142f4f021000aeb37c92d05000e71bf8b8cc828046819cbf97b35e7017793723393314521c418b728e49ed0be37ef18963e55b0f64483ac722f01c684e79f724653c32481619137d,
  0x17ce705c664140235bf819cbf97b35e70177937233da37ef18a4383722f01c684e806e20496538e976add842be0eedc631048d72591058249904623933144b0c5b927cae50652d87dcf64483ac2f119ca6cf64605005ab07,
  0x780e34274031242d4773a2a2f45c0065fcbc24936a4f4bf5eaca000c3185db4d80001699c83416d56929600066d699c85c980b6bd89e2d6ab6edbbdae682daaebb21b48d76d6d1700186588325b5f19c005ed6faf0ed3390,
  0xc820c84f9b88cedf73265fcbd9af3864dc8d923251bf78c521c1b9171a201c405e89545e464a721667869b92314579be4b91fae50973c5222e7725992a2e001beb9c6fe064468a0176f68dfbc617197f2f66bce0521c1b91,
  0x578a8c4fded8cf7c1be9bf78c2e32fe5ecd79c0a4391780e342740312545de5145bd95deba36a3063b8bd9e84a703ea06050907b9d1563b5eb8972263acf45c0039c170e42d33c3c32a8d5e37f032ac2ca08d1402eded2d0,
  0xb3aca2965a46716ef16978626ddde2beecd82996c6bd728f952d2643176ded6b7c6f0c8c664a5198001beda67382830157c632d8b06e2d6816900039c140516ba59d00010b0cb9c6fe065e1ab011a2805dbda5a00c9c85a6,
  0x7dc2996c394316df2700fc2bce4932000bda10a33df0c32df5e1da67202f9ce0b8cc828046b7f03397f2f66bce02ef26e467b46fde3148706e45e038d09c201c409213ea8d5e2d0561906ca5174f093134d7a4b96bf0e239,
  0xcbd9af38148722f01c684e8062497028d4726eb0e328c057e18cb62c1b8b5a0517000e705c65fcbcdf490b36786e43320a011adfc0ce6bce02ef26e467b46fde3148706e45c6880710d059c5bb626e7b1ce38c5b905bba7c,
  0xcbf979349213e3865e1b906fe064468a0176f68dfbc6cd79c0a4391780e34274031259053c517b936bd89a635f4ad2e2d7aacada8c1db59bf2f9601363e9816b22edb480030cb7db4ce71bf81911a2805dbda37ef185c65f,
  0x9d00c491f124293134a644f16928b9acb936bd89a635f4ad2e2b6a3076aedad079bf2f8ec99b2126c49b1583e959c8bd6497ac017ec4a4318829364b7c2da582bcd096652cd305001865e1b57c716bf070006fb699ce0b8,
  0xb93016d7b135f4ad2e28f56d56d6d25632802d57ec0face1216062dc40da70a800738dfde00ac26d02ed2000738dfc0c8b8cbf97b35e70290e44468bb71a17b076418cf865bebc3b4ce43320a0c9b91b2464a7b46fde33c0,
  0x176f68dfbc617197f2f66bce0521c8bc071a13a01b88124c16ba9254da0552fe1551a8e51e94060f4166d51729ad059c5a360a001ce37f0322e32fe5ecd79c0a439111a2edc685ec1d866d3390140f68dfb8378013a01b88,
  0x307699b50f56fa5170cbc3032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c49575aee9b5278154be3b8bdd9d81e6b153048a0f815d15633636bd712e456959ed1800c1d9070cb7d787699c839c6fe064468a0,
  0xc0a6c5a02aa698725f73d979a4b94339477a3f45f9de726ef1ce98a2067e6533ac7e28630ad9ab0eba866000c32e70468a0176f685c65fcbd9af380926fe0656cae25c94aaa2ab43c36beafa8dc2a001ce37f72183a33dec,
  0xb5f59d5a3050017b42160ec8319ef86196faf0ed339017ce705c664140235bf819cbf97b35e70177937233da37ef18a4383722f01c684e806e2066305794516f636a30768cf89214989a66fcbeb3a8804c9ac54d41e7fe0d,
  0x78c201c40485e6c15752aa6993d1f712e50ce51f2bbdb1c3f70db606a86bdc9daeb595a4c532103ee4a0e8c99e8001ce37f032234500bb7b46fde30b81249e1beda6cbf97934e19cd79c0a4391780e34274037fb8228bafd,
  0x60a001ce37f032234500bb7b46fde30b81249e1bee5fcbd9af38148722f01c684e806ff582d175e56bd82800738281be8b8cbf979265a64d35f0d65f86fe06735e702902345dbda37ee0dc8bc071a13a018b517d99326e46,
  0x11a2edc684e806baad31b1bf18645f0a07b46fde33406998b579d8dacabf4132b4b5f8718cb206c1816d758e056a1a273ee3606c00039c6fe064468a0176f68dfbc61702493c37db4d97f2f2694995f182aa6c1b3d1a062d,
  0xb5f8157d58dafeb74d8000bf1866f6b9c1702491fe0ec82df7320a011adfc0ce5fcbd9af380bbc9b91b2464a290e45e038d09d00ded2eaa4a79325bcd361836015af5f4ad2b29b0000e705c37f03397f2f66bce0521c8bc0,
  0x805596d7ab4360001beda6720da9b15dab7745d89dc989c001ce37f032234500bb7b46fde30b81257b42160ec829e1beda6cbf97934a4cc328fd19467be19af38148722f01c684e806c14d8d0732a6b0d83fdc1145d7eac0,
  0x6fe065e05a426c0ca6fb05000df4a2a644c8001ce37f032234500bb7b46fde30b81257b42160ec829e1beda6cbf97934a4cc328fd19467be19af38148722f01c684e80713afc3053606c56cae2a0f5fcd62fd5c982302aea,
  0x7dc4b8f3394b342fe7a000738dfc0c88d1402eded1bf78c2e04960ec829e32fe5e6fa484f8803786e433266bce193723148706e45e038d09d00dc4517b92c4ee28f5306c16931e47c212df712e4f8799ca59a17e12c0039c,
  0xa4c79325be179b68df74f44f968c000be738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e34272d8d7af9523a7bb3368c0039c1719905008d6fe0672fe5ecd79c05de4dc8cf68dfbc6290e0dc8bc071a13a01b88,
  0x6fb699bf81911a2805dbda37ef1b2fe5ecd79c0a4391780e34274033e293134a784c9138d85f8096f2ad1ad95c55fd72605804a9977dafacaad0258007382e3320a011adfc0ce5fcbd9af380bbc9b91b2464a7b46fde3092,
  0x7fb82189b69b8b8b47a9832f6c1582800cbf97b35e705b2249192425c95fd32000738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e342740312494d532efaca6c000042c337b5ce0b81243311fa32c1d90633df0,
  0xcd79c0a43917802345db8d09d00c503da710b657126460aa351ed5e280c1d5856e24b37c9b3ca28ac66276054c8001beb9060ad059c14573d6ed82800c32e70468a0176f69bf819b5ead202dc9c1cdf5e1b9089d883029b0,
  0x81e0c80a87d9bf5ba5095e7243f04b0d39d5085bb09600183af6c67c32df6d3390738234500bb7b4dfc0cbcabd8daafc6058046c2d7ab460a00025842c337b5ce0b81243311f80346583b20c67be0df5e1b906fe0672fe5e,
  0x1719905008d6fe0672fe5ecd79c05de4dc8cf68dfbc6290e0dc8bc071a13a018807103f1c0b9325862df2b945b02fdf73d9b34241243cf7786ee7500066ce705c664140235bf819cbf97b35e7017793723148722e3440092,
  0x7382e3320a011adfc0ce5fcbd9af380bbc9b918a43da37ee0dc8b8d100e21e05c980b6bd89c4e569716d5db5c403d4c1b696e98b47717b12c12275392314579be4df1fa2955e394b325e9aa5ad9d2c84b8dae12c0005f39c,
  0x290e45e008d176e3427403140f6a8bdc9b5ec4d5a5b5606b02b3da3001866f6b9c1702491f80346583b20c67be0dfc0ce5fcbd9af38148722f00468bb71a13a018a07b4c144b23da2ec1c4b00066d83b0cb7d787699c80be,
  0xc5a0542440fc7e002fc619738234500bb7b4dfc0cdc9b5ead0d860d6818b70adb56456b5aa35db718f80039c170dfc0ce5fcbd9af38148722f00468bb71a13a018a07b4c0d60567c2a002276197382e1bf819cbf97b35e70,
  0x745016275a37957b31f0960017b5ce0b812490b0ca3f46583b20c67be0df5e1b906fe0672fe5ecd79c0a408d1402eded1bf706e45e038d09d00dc414016ac1e275f8b46f2af60f53078f97028d8055feaf60d600ac1a0561,
  0x6fe0672fe5ecd79c0a43917802345db8d09d00c503da12cbead7a3d60f13a8bdf8794bce0162dc1ad004b000c337b5ce0b81248ff076418cf7c1beb7f032234500bb7b46fde365fcbd9af38148722f01c684e8062592163f,
  0x56112aca5694851ed8cd5ebeebd57ecf131812c005a67202edce37f0322e32fe5ecd79c0a455f3dd2f291211319180c600017197f2f37fadc4966fcda29b8fc00618c6cda7102f30017b5ce0b81248cb076418cf7c30cb7d,
  0xc8319ef86196faf0ed33907382e3320a011adfc0ce5fcbd9af380bbc9b918a4391780e34274037b46fdc40921988c801a3f0969904b0d9682ce0a2963b76c4dcf5ac74f8e57028d650503169ba5e63a8bae3f370a8d5e032,
  0xcbf97b35e70c9b918dfbc6290e0dc8bc071a13a01880710249a0b3828b6ed6162d66c17989b9e7dcf65bbae051a8e4972862f19b1ca3e52883f5c998a72434c484a8842f3dd602f3c96de302d102a126b08960017b42160e,
  0xbf0df550da6577864dfbc617197f2f66bce0521c8bc071a13a018925c0a351cd178046e9e55ecc1b8170e3d4680d8316dad6a36dd9156d3dc90aa059d3d03300039c11a2805dbda6fe06720ac86fa6d04ebc37202f85c664,
  0x3d07baa0264000e70468a0176f69bf8195682e32fe5ecd79c0a4391780e34274035f4248dfbc64c7725beda63755a4f75403d15956ee054e490adad9d626630005ed08519ef860e09625b20b9c11a2805dbda6fe0656444e,
  0x17197f2f66bce0248f72694e5502466053d06e2b2d645dae9c00042c32e705c37f03397f2f66bce0521c8bc011a2edc684e806332d7afa124281ed1bf78c98ef6c67be183b2084b59025a2737d5436995dbcabd8c16cee3e,
  0x51f6bada61b2e2dd0bd4e9c9c0005f39c1719905008d6fe0672fe5ecd79c05de4dc8cf68dfbc6290e45e038d09ce207e39325862df2b945b0b31ecdd7120d75e7dad51d9380037d787699c839c6fe064468a0176f68dfbc6,
  0x37ef185c092b469cad1800bd971589e50001865ce08d1402eded37f0336bd5a5c96fb6995d8be1719932fe5ecd79c326e4637ef18a4383722f01c684e100e219b313b6b939c918a6f8e187e8a5728f94973c57ddaf4fc3cf,
  0xc1d727280f5171699e1e196faaed5088d1402eded37f0336bd5a594cbf97b35e70290e45e038d09d00d7d09237ef1931896c82b22275f836827589e4eb6a631195a3c0a8d6bd26974f29c5618c000e71bf81911a2805dbda,
  0xc7c6c13960db6ad019162db5ad51aedb8198002f6842c1d90633df0c32df5ce37f032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c4904b59025a270ccb936bd31afaca0631e53054c98f92104b000e71c8467,
  0x290e0dc8b8d100e208fa767dc2996c2c672862dbe0fc0fee49909529b063000042bdb19ef860ec83016275f8c32e705c37f03397f2f66bce0521c8bc011a2edc684e8076bd7d092140f68dfbc64c77272804b52adf5e5305,
  0x9d00dc4092b93016d7e5089c98d7d5f8198c4edada3c40da5ba62d31899190dae0ff86dc992c317641ca0b31cf2b83f800b5ad51aedb84c8001ba5c9738dfc0ca88b4ce405c6641402372fe5ecd79c05de4dc8cf68dfbc6,
  0x650d8306e057957b2d6b40530c807abd4b5cc9ef20ee6a36dd9156d4da9a5214a194e32c613937246283f8000977b42160ec8319ef86197202f9ce0b8cc828046b7f03397f2f66bce02ef26e467b46fde3148706e45e038d,
  0x17b42160ec8319ef837db4ce403fb6a6c513af65bbc72c4c3f800084e71bf819bda12d440b8cbf97b35e70290e45e008d176e34274030feb830c892140f68dfbc64726eb0e60ec8319ef837db4ce433264dc8ce0efc402,
  0xddd9b39c1719905008d6fe0672fe5ecd79c05de4dc8cf68dfbc6290e0dc40fd14c3d1c9bee3144b0bc39295034ca58007382e3320a011adfc0ce5fcbd9af380bbc9b918a43da37ee0dc8bc071a13a01b8817e52dca0cc,
  0x7382e04937f032234500bb7b46fde339e47397f2f66bce0521c8bc071a13a01ae066c58c6c821787698660becc993723383100e20c592e6f8f15f70fc14baf5c93e52bc444b6a7f870e76725860c66acd604989525cec863,
  0x374c4ed6328c738b579b30b4c3a9bbe6c52b19de18cc17d99326e46706e218fb23b5d86da85b76f018dca0fd14c52dc9bd947e6289655e724f957a890b2ef3d68863000e41a0b7d6716eca2e416278e716b77cd8d42dbb78,
  0x6fe064468a0176f68dfbc64739932fe5ecd79c326e46290e0dc40fd14c3d066b937dc4b0bc4a2318001be945c1d905c83416716edcf39c6fe065440b8cbf97b35e70290e45e008d176e34274035c1864490a07b46fde3239,
  0x626d22e28450017b5beb907382e3320a011adfc0ce5fcbd9af380bbc9b918a43da37ee0dc8b8d100e2021467be183b2084b5101fda0b3828a25addb1373d8e716863b5b86ed718c72862caab7c08a294210006eee705c092,
  0xe572e6e2475106a08bd755c86d15dd9e918d9cecc410080030618b69172f05dcc34d760b335bb50cbafa16d56b3904b0006217183f8000977b2e2b100c6002d33906d4d5ad584b0017b720e0966d72da5e0c632cfae4dd7,
  0x290e45e038d09d00d77e64c9b91840388316df07e1bf78c4b9e2b92222e742c14964454f20bee00964ad33906fafef52ea7d51aa45f38314af95c36bd3f0f3f4668e78624b280f56d460dab58cc3a25a76c374f63c99f032,
  0xbda1083fdc9c63825ce37f032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c490450c6c73062ef4a6a980229b5ce91ab1004000e71bf819085824468a0176f6af6e3108a18c3fdc9639831530b8cbf97b35e70,
  0x78c2e32fe5ecd79c0a4391780e3427403124d0ae6a9b5ce918921490017b42107fb938c5beda600818ee2b1312d768020006c4d36fc096001699c836a6ad7e031800738dfc0c88d1402eded1bf78c2e04925354d5d022800,
  0x722f01c684e8062494dae748d588a9800097714258007382e32fe5ecd79c1bf819290e45e008d176e3427403786108a4804718281ed3bbbe0201c418b6f98c6f6b7db4c18c4b0c418800304ded738dfc0c88d1402eded1bf,
  0x79e2f9c43c6258f95f7092c1383129dca580b070c5f46c239d34327b98d306e4ab318000a98bb738dfc0c8b8cbf97b35e7029024ab10033c94950946006412693955000e71bf81911a2805dbda37ef185c65fcbd9af38148,
  0x1fae45c68801380acc641c318001ce37f032234500bb7b46fde30b8cbf97b35e7029024ab31ee4e403694c5440a6a00039c6fe0645c65fcbd9af38148722f00468bb71a138503da37ee0c533d9c9b993230fd726629c9090,
  0xc8cf68dfbc6706f00274037102498e60cb94bbd29b3954c01354b941fa299c9bd93144b1c93e5194241e7bac2a7941b5356b19874c61a85c85554e5cb690cfadc004000e71bf81917197f2f66bce0520468a0176f68dfb83,
  0x6aa6300039c170dfc0ce5fcbd9af38148722f00468bb71a13a018a07b4bbd531532aa002f68420ff725ce37f0322e32fe5ecd79c0a439111a2edc6e317865242585864590704da6720df5fdea5d4faa34668e17d9905064d,
  0x7283f5c998a14cf65c90907597b5e1842293905c8bc071a13a01e310c7699be896bb41fc25dc9626eedc63ee2f0f1af82469ec8c05ab22194e2096307c5adde511e10b1825c82bc55ea901945a44085d0953c3500030ee02,
  0x71a13a01b881257b4216310ff724a4e41096c882c0040c6258625da728c4c7e8a6be0eedc63937dc918c51789ece49180ca2806a24b50529a0100039c170249bfe641402340ce5fcbd9af380bbc9b918a43da37ee0c020c4,
  0x3e24865cd44322680461f491010800004739a6729da66fb1d2ed0d06fe569c80b8cbf9785008dafd414929f4216eeaa24871161080037d787699c839c1719905008d6fe0672fe5ecd79c05de4dc8cf68dfbc6290e0dc8bc0,
  0x7382804eac294efb8bc063000011ce699ca7699bec74bb4341c837f032234500bb7b46fde30b8cbf9782109d368b216162d7dc9f24394477443492d090960000239cd3394ed337d8e97686837f2b4e405c65fcbc28046842,
  0x33642727c8949e932bf0c4000011ce0b8cbf9791f5a6483a6729b7d8e976992390cb02815e2afafa18c00004d32e71bfe53b4cdf63a5da86858c6815a7202e32fe5e0966e04faa37e1220c8cb841e18e5c90b24342425800,
  0x4d2962be863000e71bf804d3394ed337d8e9768ad39017197f2f0a009678c318c457632abf1f12432e42580024a7d25d0ca00018c0239c17197f2f23eb4c9074cb7fca6df63a5da86858c6cb247219605057d1346b555d08,
  0xd32df6d339073828329c74bb434025a97354a506206329a6a2bf1b813f2202580013a6d2439a80000134ce53b4cdf63a5da648e432c39c17197f2f0a04da97abe94d0000134ce53b4cdf63a5da648e432c39c17197f2f0a0,
  0x336bd5a405d32df5e1b901719932fe5ecd79c326e4637027d51832b2905a44021230904318ee2f71d8a6800097865ce08d1402eded37f0336bd5a0b81246fde326380a012d3390cb18b6f157d6ef95ef05ad65418c00004,
  0x1ea232e2baf644436d6d046a8ca8ad5e0042a6e0544a090126b4212000e71bfb7d2f63b8025a652e2605c6641402340ce5fcbd9af380bbc9b918491184831d919288ad2814000043556994b898097865ce08d1402eded37f,
  0x5682e0491bf78c98e02b7d72197f2f0ee40b21d091253e8ebd09000008261beb9c1dc6aadd04b80a2e0496196fe064468a0176f68dfbc6b5e98d5a20590e6a2d3362d32ce2fc17b29b725e1b90cbf97b35e70290e35e04a7,
  0x722f01c684e100e20d42471e8e50c592e304df1c33c57dc3f052ebd724f94fc15279f36d47982000df4d43907382e32fe5e14121d1f57e94e3d52380024a7d1d7a3e0016e8a680435426025e19738234500bb7b4dfc0cdaf,
  0xb74534021aab4ca5c4c04bc32e70468a0176f69bf819b5ead05c09237ef1931c05b92e432fe5e42596316e576ab6b8c12410c68c94456929a001bbb7d17ce705c664140235bf819cbf97b35e70177937233da37ef18a4383,
  0x706e208597bb258b6bf3943063d25d144304000f89214992e55daa1af4534005ba097865ce08d1402eded37f0336bd5a0b81246fde326380a0134cb7db4d97f2f09852e6a8a6a4c4d35e84c9ac90c81431a325115a431800,
  0xb5e98d5a0633c64612094d80af0dc8664cd79c326e46290e35e02bb578608654b99be22ccf18321b1d8a250948c00e05460090126b4182000e705c65fcbce42d32bc194df55de64140235bf819cd79c05de4dc8c521ed1bf,
  0x1402eded1bf78d6bd31ab40c678c8c24129b015e1b90cc99af3864dc8c521c6bc097222ccf47628891801c0a8c00c80a8499bf5a0c190d091425028007382e32fe5eb4cdf4026991256e825e196fe064468a0176f68dfbc6,
  0xb4cdf4026991256e825e196fe064468a0176f68dfbc6b5e98d5a0633c64612094d80ae4335e70290e210297b2e4580b4658c5b38ebeb77caea8edc5ad194d76bf168000e705c65fcbd699be804d3224add04bc32dfc0c88d
]
private def chunks0RR_3 : List Nat := [
  0x9734e4bda1200084507d3740a000a28b8cbf9785008d576a86bd5363d0608005a6008e705c65fcbc9048c1e30c76e825e1911a2805dbda6fe066d7ab41246fde3263d32df4c11685435e88d1e89705a0001827382e32fe5e,
  0x17197f2f0a011b5d29b1e830400031dba097865ce08d1402eded37f0336bd5a0b81246fde3263009a65beda672197f2f1e3230904a69681a0514c1212116678a229c41ea8e9b168000281bf88d9754ecc1a9c000281bf88d,
  0xa1338e5c5ad2f6ce0b79e8c36d4e3b5f86f96e233b2a1fa294735ea9bce51a192eba32b1a62c10009a4a694d0000134cb7d720e705c65fcbc514c11ac546a855a9019fe93d2657556a0005c65fcbc329095753e2ad40039c,
  0xa125340039c17197f2f5a66fa0134c892b7412f0cb7f032234500bb7b46fde35af4c6ad03196856a568a68d0659016e4b90cc99af3864dc8c521c1b9171a201c40caaea274da2bb54329ca20f51af2eae290d2e658991313,
  0x546af244594582000b4063b7412f0cb9c11a2805dbda6fe066d7ab4170248dfbc64c60134cb7d787699c865fcbd9af38148706e45e038d09d00d5a95a1a0535609b813ea8d5e032b2929c5a88b13a3bab1cb907f69085983,
  0x34023244305000e705c390b4cf0c0269909786560b7dcbf978929f447cb45724be1167c643ad1000aed50d945c8001ce0b8cc828046b7f03397f2f66bce02ef26e46290f68dfb83710484bdd9290f8b5ca0f45a2000dc09f,
  0x787a65608631246fde3263b92df45f664cbf97b35e70c9b918a4388aea7c490a4c4d32f8c190d2c5716bcd44910c899615a1dcce0748d7b5b1dafc486954654d60e67266289618b2e0e49f2b94976b61043d975824031800,
  0x2f0b09f714d0000134cb7db4ce71bf81911a2805dbda37ef185c65fcbc24add04bc336bd31ab42d0534421910c6aed509a84989a6bd063000e40b400429a210c8dba0970170cb9c11a2805dbda6fe066d7ab45a2c145c5a6,
  0x7e27c6bb9bac8ee9769628e60fc0009db4ce405c0f5ca729f0cae42e0000026996faa86d32bb720e705c65fcbc281262692d1960a6d7cc50d04b40006fb699ce0b8cbf97934804d3293150abb140d899c57c2d0001ce0a0,
  0x21a58824af5a132e2c997b6707a180476c0b19d76c60ac40f81f800738f0dbe804d325a0b809d36921cd519156a4045c65fcbce40a22a1b4d9905008d6fe06735e701779372314871af0320e282f71d23b61905cb92054a7,
  0x7380fc420d0130ad41f8007382e32fe5e720df44e9b42d0510026995436995d8926fe064468a0176f68dfbc60c68e546e6bce0521c8bc071a13a01ae078799326e4690e404c89aa56acb0b803f096b230cae494e27ddd561,
  0x78c18d1ca8dad297cb82c11319af38148722f01c684e806b82b084947f99326e469183d68497b8ecb201744f5a2000026996fb699c839c17197f2f0a06ff2e94e18321a58996509970ce0f457c582000dc09f9185c000004,
  0xe705c664140235bf819cbf97b35e70177937233da8ed1d5640f5c50e18000a06fe234bdb3899287907d4065c0000237d3696995de995425a1ce0b8cbf979c809d2880fcf19184823130cbc3124dfc0c88d1402eded1bf,
  0x71a13a01ae02e158424ad121b0bb4c9ce542b044c55f600bd531e1c47e025966200bccb9c31722c138dd3e286834b1ea605af85b98caed3d001a65d288987b4ccbbc332001ce08d1402eded37f032b231be2d632da6fbba7,
  0x472a35e183f3c6461208c4ad38652fa3f2e0b04cc945ba17c58cbfd54092df703f000011ce0b8cbf9781f918720df44e9b42d0510f1bc3cd79c2d32bb1898644937f032234500bb7b46fde3063472a3520d694be521c8bc0,
  0xc40e9eece28682f53016266c0dd6d6de062a7b4000046fae41ce0b8cc828046b7f03397f2f66bce02ef26e465397884c17b8ec6640039c17197f2f3906fa274da1682880134caa1b4caec4937f032234500bb7b46fde3063,
  0xce193723148706665960d08ec5ecb91603dac66398881ae3186ccbc9427b927d7c18c001ce37f0320fdbeaabc32ab31688d1402eded06351a2e0491bf78c8e72fe5ecd79c0a4391780e34274035c06eb0e004d32e42fbe36,
  0x19460c86b2cac2b0684849482ce2305f8a2e0f9b05ea7376b576b23c0b836d76366b3822dcb4007e001ce37f0320fdbeaabc32ab1e1ab017197f2f39013a6d0b4144009a6550da6576248468a0176f68dfbc60c68e73266b,
  0x202460ad2b590e2601f800108644f19a818c001be83f556e70468a0176f69bf8190c6a345c09237ef191ce5fcbd9af38148722f01c684e806b830c9bac38ab1e1ab0720274da1682880134caa1b4caec636418cea565d29c,
  0x130a5cccd7c4d292c006586c47b400004d32df5ce37f2b45145c65fcbc4608083f124064468a0176f68dfbc60c68e546b902d07327fa4fadc6e04fc88332001ce50290e3b8b4000008df5ce0b8cbf979bf89d3685a06303f,
  0xba17c58cdf7ba78d99a62058200125c8856a000c89aa970a80000047382106809856a92c00004d32df5ce0b8cbf979bf9182b492d261991082615a9990000134cb7d738dfcad14517197f2f118202e42d31ed1413fcd6574,
  0x3db5b6afdf86c16b591b16b5c4f706dceb9ed289e8007382e04900911a2805dbda6fe065469bf78c8e72fe5ecd79c0a4391780e34274035c06eb26b8863201afbc6427a7b271be12dc8726693d000e42d337d0087b74c945,
  0x632bf6fb93d000e41ce08d1402eded37f03218d4683f6fa0134c8b8cbf9792609237ef191ca4fadc6e1e1832332468f42a354027d5a9e39702620b66bce0521c8b8d78013a01ae0b4caf0626193740856085e482ac2b4e1c,
  0x7ee705c0926fe064468a0176f68dfbc60c68e546e5fcbd9af38148722f01c684e806b80026996faf0ed3390cc99372311a3d093d2656e47a6e04faa35780c9502b53c6904624b8abf8644c1ba82c0849e8d9682ce239e28,
  0x17197f2f0926fe066b763f4da97d4ba95ad2bf4000b8cbf97b35e70124dfc0c82107c00f1fd62546b44006366d38815a8007382e04937f032234500bb7b46fde3239cbf97b35e70290e45e038d09d00d3c30747a87000199,
  0x51a2e0491bf78c8e72fe5ecd79c0a4391780e34274035c00134cb90682df59c628097864dd5a63da0fd0e62d56b7ddbbdbb28b87179b60b5ac5af04672c64f4ccbc37108f4a02ea5a2bf4dc2a3065128c8aa08c084568800,
  0x5c0e42d337d0087b74c8becc993723383100e21a0b3828b6ef1404bc326eb0e21cc5addd79e6c650d82d6b23b5cd42eb3595a27c4bc3c57dc2996c6bd728f94c5a7f6f832e5288c13f51168800738234500bb7b4dfc0c863,
  0x5c1864dd61c6c16b591dae56b6e5ac83f4398b5a8dd6650b0633dec3076dd911992429a6b6a9757937d7500056b8218cb40c1aad40003f7382e04937f032234500bb7b46fde3063472a372fe5ecd79c0a4391780e3427403,
  0x439864dd61c6c16b591dae56b8b6dc8ee6a2d66eb32858319ef60f5306ba8bdc7547a260244df81e0c825800738dfdc85a66fa010f6ad1bf012c468a0176f680c86351a2e0491bf78c8e72fe5ecd79c0a4391780e3427403,
  0x49722108a0f94e644d54691dc84823e28c5b0d0c1e198166e82f61cbbed81a85adb5cc8d09000721699be8043dab46fc19907ee705c0926fe064468a0176f68dfbc60c68e546e5fcbd9af38148722f01c684e806b81e184b,
  0x8d26e82f047c3977f16b606a16b6d732348e001ce0b86fe0672fe5ecd79c0a43917802345db8d09d00c490a07b46fde30634720fd1e84bc82e42d337d0087b568df827a66546ae0d32f0cdc09f546af01957c3dc9b520d40,
  0xb5b77d91b50b5c84800004424e41ce0b8cbf978468a0176f69bf8190c6a341f89237ef191cd6e3e8495dd3c302b9af38148722f01c684e8068f425e41b4cdf4f6ad1bf0665704df9745ec421e3aef8a1238421ea22f0cc0b,
  0xb4cdf4021ed5a37e09e83f7382e04937f032234500bb7b46fde3063472a372fe5ecd79c0a4391780e34274035c1a65e1a3d4255b8929f44da0551f3ba48e2614bd7c1326b2435071887670cc4f37412023e1c5838b5b0328,
  0x3daa5eb6898d324f568d7c1326a8d64861897e335e70290e45e038d09d00d70619375871b05ad64541cea9d93c6484f884b3320fde1b831013266d08c3e85524a5616f83b8248fc1978a227bd4c4d28c088cb00012f20b90,
  0x7b46fde3063472a3735e70290e45e038d09d00d703900087b74cbc3cc99372309852f5f0d65073b27546598324b8a2b08ee0931da27810196001beda67382e32fe5e4249a44937f032234500bb7b46fde3063472a35c8004,
  0x6fe064468a0176f68dfbc60c68e546e6bce0521c8bc071a13a01ae0008f0dc8664c9b91865cdf97260c9288432278f1456160a3b824c698ec0401f8006fb699ce0b8cbf9790926924212f20ad127a6644937f032234500bb,
  0x7382e32fe5e4b169934804d3394e3a5da648dfc0cbc311a2805dbda5a0e40f68c4afaaad4a042096001c85a66fa010f6e997382e32fe5e1404f568a124d20fd51abcaf80fc0039c17197f2f37d424484f884bc826641f892,
  0xcbc249c85a6786df40269907eb413f60eca71d2ed0d00855f84e9b4576512848c421a6a1dd004000e71bf804d320ff07653b4cdf63a5da2b4065e188d1402eded2d017197f2f1f124212d5da97972108f1842000df41fe0e,
  0x6fe064468a0176f68dfbc6cd79c0a4383722f01c684e806248809aa380ee886962194a70c1cf9a132315030f4727808a8012f683ee2c2a0913d45b842001a65ce0d0130514c103f000e71bf81911a2805dbda37ef185c65f,
  0x17197f2f0926fe0644e9b418c5102103f2308c51f84b50ea57265694820fc000047382e32fe5e140dfe5d0ca53860c86b0f9f35c8d384b000e705c65fcbc31b4caa107e6a01f8007382e32fe5ecfa6d04e94418da6550804,
  0x9f618c0003f0099e5d9e0ad339f5ce0b8cbf979bf8193c64611884b40a32ab728b970588b04df09600002679bdcecf4ce0ad6d869ce0b81248ff2fe5e462dfc0ca8752b932b4a4109600002679767a67056b6c359f6f739c,
  0x47cee86215a1a0c3c31d0590e8e4f01150025ec45d5c6136edff063000e70501459ff5d0d60c40019f5ce0b8cbf97b4cd7549e8f831804140dfcad30fa0b5c0bd8630000133cbb3c15a65ce37f032255459a7b3b211878ee,
  0x9618c4c1aa1947d18283f00018c4c1aa18c01143e7d7382e32fe5e6ff4c0c69e0adc4951f4be2d05ed87cfb1940004599e90e318001253e92dc62000d339f40239c6fe064468a0176f68dfbc617197f2f092aea494fa24f,
  0x78d9af38148722f01c684e806e2049575776a214dd6e4727808a801096510458ee96d5fa9918318f020254f52819062c5e508ee6589e2db80dd71e9496837e1ab328c33871ab8cb00042ccf4b60960033eb9c17197f2f03f,
  0xcf37b8f264b79af84a43da37ee0e7a4ea14ce49ceb942224f40067d0099e6f739c17197f2f092340230fa1181968cab709534f21465800cfa274da1442300033eb9c17197f2f1f411868002679bdcdfc0c88d1402eded1bf,
  0x722f01c684e806201c44859f23d48599e75f5fa7ed371dc53cf24070901e6b4142c8311728049b87a0318378c46ddc9ead9b06795d618a30cdf1ca0fd27a001ce0b8cc828046b7f03397f2f66bce02ef26e46c9192849004,
  0x1163ba5f4fbafc53c7ac080955a0a064188979423b996278b6e0375c7a525a0df86acca30ce1c6ae4f400004cf37b9ce0b81248cab71a711a2805dbda6fe0654689551007cdfbc648d9f4a3e64cbf97b35e70c9b918a4383,
  0x17197f2f66bce05205db8d78053d89c08b800f40fdc66837e1ab328c33870dd1540000133cdee738dfc0c88d1402eded1bf78c2e049246be08c865e7dcbf97b35e70290e45e038d09d00dc456e03e255469a727a435d7c84,
  0x29f0201e81fac06a00067d7382e32fe5e24a51c02679bdcdfc0c88d1402eded1bf78d9af3814871ae4449641bca9fb4063dc5add71107d2d031caa199000e70468a0176f69bf819ae170946968000e65ce0f5008235bf819,
  0x31a3f8d38c4462001ce0b8cbf97b3ea3e24a011bf819cd79c0a43917802345db8d09d00dc40921412f8bdd441ea665ff14002a814639a84240000239c1415c27d9a740a0000239c11adfc0c8b8cbf97b35e702902edc6bc0,
  0xcf37b9ce37f032234500bb7b46fde30b812491af82321979f72fe5ecd79c0a4391780e342740327a4951f2121168c6420c712a20a9a4fb1ea5ed238154fd03d4e8488b53c01e13d0019f4a3e807de91c000047382e32fe5e,
  0xcbd9af38148722f00468bb71a13a01c0f0913c17003c8b4a1c0067d008e71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e80624892a3190831c4a882a693ec7a97b48e0553f40f0913c17003c8b492c00004,
  0x6cc1414a000008255ce0c7cf37b85c092464234500bb7b4a51b568b0a1865b9a4347f83eb4aadc396c9b02430000104109573831f3cdee1702491965fcbc28046d6da5e90cf70505280000239c90831e7d882170dfc0ce5f,
  0x18f4d14e36ad173ed4a0f59f2435bf819cbf97b35e70290e45e00bb71a13a01880c82a1c2507da48b801e2437786f657bcd1f8779c0a430000133cdee7382e049232cbf9785008db575b697b564847bb0ce90714a700036a,
  0x6617e12100007e32c02679bdce705c0924644f44e9b4496dfc0c88d1402eded1bf78c91af867d9f3210868c712a20a9a4fb1ea5ed23a9c6d5a2dc5619d2090dabb6bc716a92180073828002679bdc2e0492329082084a88d,
  0xbe0cd9945f8631736e5b4cb997ed93a9c000011ce0c7a139e6f737f032234500bb7b46fde30b81249191965fcbd9af38148722f01c684e806e2345850be4e2b0cb18d208fd2156956987308b03abe0f2038489ea50af6328,
  0x3cab44005f0bd8c4d9b362008e70638b86fe0672fe5ecd79c0a43917802345db8d09d00d7003cb8701a2d0490e78c2d3b7853988e3a09667f72d60800738235bf81917197f2f66bce05205db8d7813d6920480790a94e800,
  0x17793723148722e34402ea7243f069c215d40019b39c1719905008d6fe0672fe5ecd79c05de4dc8c521c8b8d100dd83caea7243f069c215e60019b39c6fe0645c65fcbd9af381487222345db8d100628af43b5d4002a6d83,
  0x37ef192323217d9932fe5ecd79c326e46290e45e038d09c201c4460894790e0be179ab44242ea598f95e812c50c8b9be3ee79e3f0de39d45c002f83136c56ced3dc65391d17e80066ce705c664140235bf819cbf97b35e70,
  0x46491af813d13a6d125a4331a3f8d3cb73064369a5099185ed211731d32d50f29d285906f62c8626b0579db745c12718378c46b31f292c6f83f07eb92728619170000099e6f739c17024801af3c82635bf81911a2805dbda,
  0xce02ef26e467b46fde3148706e45c68807104b14337c78a3f07eb9272861888dd8b73244e19860000fc65e7d0099e6f70be7382e3320a011adfc0ce5fcbd9af380bbc9b919ed1bf78c521c1b91780e3427403100e2049003,
  0x5d412121be5b12294564a8386001ce37f032234500bb7b46fde328630cfb9672430002f9ce08d1402eded377598619f2a420008b81f8cb0099e6f739c6fe066baa8896b4c10f1c30016ddce0b8cc828046b7f03397f2f66b,
  0xcc828326e467b46fde3080710f00e1cb703ea20d3c128575d4170489ea12718378c46b31f292c6f93847e15e724a740039c1dcdfcbd81917197f2f66bce0521c888d176e342f2f366c8bb3e8be140f68dfb837805cce1a42,
  0xcfa281ed29d21a7665bc7098607d4428d34e3a50f42b8235d6e2873b4ea71942ab42b5094e800008e705008d18e2569a2c10008ba8039c1dcdfcbd81917197f2f66bce0521c888d176e342f2f3b6ecd81f8cb0099e6f70be,
  0x722f01c684e1244365bcc351483ebe5404e47be20e4b3b6ef1ce9f01f8eb1c998a3b60000239c17197f2f1151fd211688006c57b1ce0ee6fe5ec0c8b8cbf97b35e70290e44468bb71a17979db707e32d60804cf37bb20a2e,
  0x710e35c88927812111c80146904a2d0480d01ccedc8ca013d46b849c601f1bc36d8db88f0de0f6cf107041c9394cf9ce8fc1a6e4e5312c3b60033e8047382e3320a011adfc0ce5fcbd9af380bbc9b91b2464a7b46fde3148,
  0xc601f1bc36d8db88f0db55c1e619b3be577b820529de67ce76530d31a600028330d177c99c5f87158674867d28ea09ce0ee07e32d60ad166c0133cdeec82dfcbda2e1719905008d03397f2f66bce02ef26e467b46fde3148,
  0x38234eb71ba48490d6caeab12120f800079b403458506617e19461cbe4b45ce37f0322e32fe5ecd79c0a439111a2edc685e5e76dd9b004cf37bb208becc828326e467b46fde3383124f011c80146901e2d0480d01ce7a849,
  0xa8186d391efc1f1050f99d75aeb0c519d000e707703f196b0568dec6fe5ec0c8b8cbf97b35e70290e44468bb71a17979db766c0133cdeec828bb3e94717cf014ee8b0a17c941619660ce2fc328c3876cd3cb721b232800d7,
  0xcbd9af38148722f01c684e80624b0ca9cb4f87039b6d568be931c54c418554e800738dfc0c8b8cbf97b35e70290e45e008d176e34270167799f4020a07b46fde364d125a2c285f2715865980736dace127a8a41fa430857c,
  0x322e32fe5ecd79c0a439111a2edc685e5e76dc1f8cb582cdb3e947140f68dfbc6124b44f812546292c624c3472006e2b098b5a0318378c4667536b6243ca763a096b96cfcce800008e71bf81911a2805dbda37ef185c65f,
  0x99e6f739c17197f2f37f032208c69e09086d11f575adca214e800bd80fc65b9c11a2805dbda6fe064f819d6279429a28d33a0011703f1979f402679bdce705c65fcbcdfc0c99e3688fabad305107c0005ec7383b9bf97b,
  0x17197f2f66bce0521c8bc071a13a01a2e1dca74ce8925366fde31a73e00fc65ac103f048241fe590b9e7907962116ae2ad117d99326e46100e22bcd6466cc4c24db7c6076dbc1c3c46b31f292c6f93847e15e72470c0067d,
  0x7802345db8d09d00d170ee53a675738a07b4a6d8864107e32d609f05a39f4660be37ef184901f34f04a2d0480f27fa792c8386c27186226f005b11bbc6eeb31f2a8678b628e59c3000e70468a0176f69bf8190099e6f7641,
  0x1dc0fc65a2e53ab04f82d16fe5ef3e8be1700672fe5ecd79c0a43917802345db8d09d00c503da33ac414dae7b8a70e5b8c421b5e6bad0066c17989af348490d7558909067400004cf37b9ce0b86fe0672fe5ecd79c0a4391,
  0x5a25ef3e8b8cbf97b35e70290e35c8892780dd83cc070021601e81f4975bae1d6196f5e4b9e6c96ade0f7630abec03101cbb54ab592cd6ad38648e1db000da59a5d839600345b8ac33a4192b2dc2270c00004cf37bb20b9c,
  0x1402eded1bf78c2e049609bf855529b7d000d8b4634dd1d63197000386d89882adb54cb4e5e2055a00192e1969b875aab2bbb0ab400004cf37b81f99dbe070db1310b8ae71bf81911a2805dbda777904770cb45ca75609f0,
  0x6face302df86c16a19138648407cd3a8b8255f024276b14a2c002c15a2e705c65fcbc2825b8c421b5e6bad00cd890921000582b440239c17197f2f0a049e8d2bcd759099b0d3cb721a90a803860000133cdee738dfc0c88d,
  0xbdc0fccedf0386cb597619516c95458000099e6f703f33b7c0e1b2d65cd8b103346e9905b49dbbacab5bc310b8ae705c65fcbd9af3837f032521c8bc011a2edc684e806e30503da7768b87729d3e032d60e7d1986fde361c,
  0x11a2edc684e806281ed310536b9ce19246c5a03183f63b786592daa65adc71028b0019f63a609935aa34fea7d45a97519db0000fc02679bdd904cedf062070ceddd655aa2ed5325c331d1a6dcac3ad1195dcc33a00002679
]
private def chunks0RR_4 : List Nat := [
  0x4c6eb5b8e204e5855d380075ad26e6e08670eb4005fb671823069b075a0030c804cf37bb0e35970cdc6d5618bef71a01349671835d3800be185efb328692f29c3000cfa51c02679bdce705c37f03397f2f66bce0521c8bc0,
  0x660dcd9c3cac1f86f0832fbd7749a4ba7001866f83a7c70525abdaa671871b5df8651815e534274e0030ce7d28ee71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e80624b406306f588dbb62274ed795a2fa,
  0x75ac244ed7e75a001ce37f0096eca78b8cbf97a5b8c421b425e1800d16011ce5bb18edfca781917007cd3b0994f424748e03b274a46bad0008b81fe7d28e0133cdee33aa2dd3e8b8e876ca4e807ec674005f074ed88285f2,
  0x93591c60ac26ceb643cbac321a5f8357c82b08a5bee7284b8ce800738dfc0c88d1402eded1bf17197f2f66bce05222045231efc0000a011a22c4ed447de001ce37f008676dd94fcfa51f37a2e07e32c0c8b81407c1e181f,
  0x34d649ca0fd7e2e4dc918a3e00011703f1979f4a3804cf37b9ce0b8cc828046b7f03397f2f66bce02ef26e467b46fde3148722f01c684e806e20ceddab779bca78c77dea74f83c303ea34d3c126135fa84a8805c43716c2b,
  0x176e34493c009445e922d922e0001f8cb738dff3e99d306ebc7aa2e0099e6f70b8cc828046819cbf97b35e70177937231487b46fdc1b91780e34274037102480fa8812a69e092d18e0c260417baeb29c8b82e1562b316de5,
  0xcbf97b35e70290e45e008d176e342740381ea1c2430b9e16216ca870000125b8fe7382e32fe5e22adfca7cfbcf37b846819cd79c0a40bb71af008bc0f50e120924f05b245c00004cf37b9ce08d6fe0645c65fcbd9af38148,
  0x6fe5ef3e8f517197f2f0a011a525a08c3794e65755f8adb4bedab566a87b9b3e0f186001ce0b8cc828046b7f03397f2f66bce02ef26e467b46fde3148710d0b06b49681762dc8c37292c4970c30000133cdee7382e1bf819,
  0x95491702d9b101206103c042001ce37f0322e32fe5ecd79c0a439111a2edc687dcfa3d6460041fc454a7cfb5a39905064dc8cf68dfbc6706201c444418770c61392314df07eb9425c549e2bee2223e5cee8b37a3080039c,
  0x96e3e4000047382e32fe5e12445400c2b1860000239c9093ec638c20000fc65b9c6ff9f4ce98375e3d517004cf37b85c019cbf97b35e70290e45e008d176e3427403140f68f84b729e4547f4fb4965ee539177760854da87,
  0x6ff9f4c19470082340c8b8cbf97b35e702902edc6b9122a30d8487dd018f71162d6ea4440000407e32dce37fcfa674c18f975e3d4a388d0322e32fe5ecd79c0a40bb71ae4410e80c7a91f16b751858886187d0420007f1a7,
  0xcf37b9ce37f0335d6b728837a0034063dc458b5ba9170000fc65b9c6ff9f4ce98375e8b8a3804cf37b84681917197f2f66bce05205db8d7223e41088b13a3ba9801f5115d488cfb29ec2615e80c7a1f716b75c440840039c,
  0xcd79c0a4383722f01c684e8062481f8cb45c6747a98375e084411e053a22c4e8ee40a53cde9f03510205a858c829fb4063dc5add6e031076c84810800738235bf81917197f2f66bce05205db8d7222483e81522e7c000004,
  0x81031c1f8007383bb3e947d018b737e3d6eadfcc18f57fc27445804cf37b84681917197f2f66bce05205db8d7225a0a78c78101600fdc0adcc41db1f44240fc0067d28e0133cdee738dfc0c88d1402eded1bf78c2e32fe5e,
  0x45c0007767d1ea231f7a120000133cdee7382e32fe5e124dfc0c8a011a8c8f0115002c26bf5751ea60d44408a6431cce8007383b845e7d28e011bf81911a2805dbda37ef185c65fcbc24b37bfe1ea60c1fa393c045400d5c,
  0xafc6740009d07f9f445b9c1dc67543a2e424011bfc0829e3f902c1375e6801f8000099e6f739c6fe064468a0176f68dfbc617197f2f66bce0521c1b91780e34274031240f00fd60adc2d53f64150e0000239c14031c4ad70,
  0xaea7814429ba6179465b0f50e001ce37f0322e32fe5ecd79c0a408d1402eded1bf706e45e038d09d00c4ee7d1dc6741fd7e0955a05a9470fa45c02679bdd9071c5c278c2492313dbcac3d438007382e32fe5e140dfcc1925,
  0x2239bd43800cfa51dce0b8cbf9785008d1162747719d07ea1cfa1f0a880fc0067d13ae707719d07e22ca3804cf37b9bf81917197f2f66bce0520468a0176f68dfb83722f01c684e8075f82507dad045c5ae41c71709439bd,
  0xac82b0ce80050e0ff3e804cf37b9ce0b8124280ced7e1eab091929daeb29c65898196001174a158400002679bdce705c65fcbc249bf8194647808ad7596ea214e80007f9f4a38047382e32fe5e1247d11f24b3c045400b09,
  0xbdce2b0ce905302e049232cbf9791a59d11a2805dbda5800acf0001cd79c0a41bf78c8e62a118368a1c1fe7d28ef00618f988267737849ac82b09b487974640ce800738235bf81917197f2f66bce05205db8d7803d4254a7,
  0x71a13a018f990831c4aac13755ac7aae08ff6d5abb6e6e7906f55c3c1ed75a9db8baec44ce80007f9f40239c17197f2f2871966d08c39933a308c68f9196001ce37f30643684b9900032c10abbd177c950b9c6fe06402679,
  0xcfa51c0208d1402eded0b8cbf9780c94450e3e642095adcaef45a82715864cee905806740008231b211438007382e04968bc32dfc0c88d1402eded1bf78d84531ab40099e6f71c30a197f2f144cc99af3864dc8c521c8bc0,
  0x6f0db59b31366188f03e08598d4da63e57a183c9621f44937a6215e27a0001fe7d0099e6f739c17197f2f37f032678da56e37aa204a93d94278d8713d0019f40219d368ebeb71a0118254d3c8533a001ce37f1965ec1f821,
  0x32234500bb7b46fde30b8cbf97b35e70290e45e038d09d00dc419d3064349e94450f3e5608fe34f5ba9a2bbd16142f928271470f0cb3854258b482c05300af089ba5c00f22a4070901e67a942c8316af604961f8c3115f0,
  0x33a69e209b205c510c190d74e34c170007382e32fe5e2880133cdee6fe06735e70290e45e008d176e34274037102825b98321b4d27ab0f2857c320c5a626126e1a42c60de0ce800738dfc6597b07e0873e9470099e6f70be,
  0x577a2f0cb9c11a2805dbda6fe065c56905818455a5f25424f4020b8cbf9791a66bce0521c8bc071a13a01afa1246fde3263acae0c65b38cf37b919298b3a140e1df066182057239b6ac4c0097b07e4560382acfa78024079,
  0x2f62489e80107e0108ac070f2f002467d2887833cdee464281ed1bf78c8e410abb055a2ef938a3878659c2a1469a4160298c23152ceab44c75ec3419d34f104570423200ba5d1002b10cc17000780e7243cf21582b800021,
  0xce193723148706e45e038d09d00dc44070901e41729daea32918568306435dd942a0123320c5aca170cd584979ba0318378c46ddcc33e577a294ef39373a62c7c39405c00065b9c6fe0645c65fcbd9af381487222345db8d,
  0x124dfc0c93d4647808a82e36812ebaa8805c001ce0b8cbf9780213d22a7801fe7d6fe510170955832dcc182e000e705c65fcbd9f41f9441244f40080422a7833cdee464dfc0c88d1402eded1bf78c8e46597b28e2fb3266b,
  0x11adfc0c8b8cbf97b35e702902edc6bc02f624b3e82e3e88f81fa4b0020108a9e01882560384824ac25238f528fa01fb679bdca21190a07b46fde339109d00c319feac737c9b5ec74fa2ced8420000133cdee7382e32fe5e,
  0x19f4a3804738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e34270920420fc6597b05c494fa23e46292d1c9e022a004620c3612257404070f38880b3bc7c81095d82ad161430cb8a367a4220ac002c00065b9c,
  0x6ad5f41f800cfae705c65fcbc4944f8a048e085b126d5760ab0cb4d55e97abe82e0000855de7d17197f2f26d124dfc0cab04beb9304a505495e815000cfa2e32fe5e124dfc0ce8bbe5865c52a149eac12fe904dcaf6bd021,
  0x71a13a018a0afad6b0e2fa0c6b44210630000104a882ad230c31800008e705c65fcbd9af38092921020d380107957821000cfae705c65fcbc9b49289f370011bfaaf4bc0fedd94f18f1c2481722ce69e6b03f000e705036a,
  0x13a6d0b802e7382e32fe5e24a4604f9b828edfc0c88d1402eded1bf78c24936abb07f8641566f22e7c1ff36a15cad1318630540000261c6b57e2d5b41d32df6f2a9c15c0030cb9c170dfc0ce5fcbd9af38148722f00468bb,
  0x124274da1182e04941702ad16142f9282043865c52a149f9bc8bc99d207c1ff3416dd92c572b45f498c1fabe364f9137d07388308f0001222084000047382e0490a011b5f0f7d4040830c610fe34e10a978c707e0000b67d,
  0xc82b4017047c7ac4316b75b800fc0002a042012f299961f7c017000cfae705c65fcbc7d0020923c00048882a0019f40b09f37051c0239c1719905008d6fe0672fe5ecd79c05de4dc8d923253da37ef18a4391780e3427403,
  0x722f01c684e806814d403f29e2d60464105c16168310d018f6e062d6ea0fc0067d7382e32fe5e24a0840b09f0548b8a39f040a6a0dc004cf37b9bf819cd79c0a43917802345db8d09d00c503da711060610fe8e10202c140,
  0xcbf978fa12502c27ca3804cf37bb320a011adfc0ce6bce02ef26e467b5904b402e5a053ce1e808ff30c7426d3aa6364182e0000841522ecfa51cf839c17197f2f12502c27c02679bdcdfc0ce6bce0520468a0176f68dfb83,
  0x2811c017000cfae705c65fcbc4941081613e6e0a38046fe06735e70290234500bb7b46fdc1b91780e34274033e00a91703f2160b82157029e6a2380b505c0000239c6fe0640f9a78261080003f33c42c1082a45d9f5ce0b8,
  0x17197f2f37f0336ef37d0929e31c1910b33c10a5b18d3c12141f8000439f40b09f28e0133cdee738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4383722f01c684e806e204912505d6ef3794f18e0553f408c82004d40b5,
  0x420101767d02c27cdc22e90a69d6108b11a636990fe6fe0fcc1947cf37b80c8b8cbf97b35e702902eded1bf706e45e038d09d00e041a80b02d720ad0d018f716b75b80c41db5e52a80b80002e0439f40b09f37051c0239c,
  0x82e32fe5e3c045461c702882542583f0000873e81613e51c0239c17197f2f092140dfc4683f30611c171e022a00461c0818e25425d3228822c17000738235bf81917197f2f66bce05205db8d7220c83e91708e001ce0a0,
  0x7904c1f80007ee71bf81911a2805dbda37ef185c092cbf97b35e70290e45e038d09d00c1082ecfa0584f8ee2f691c1940f090e89681b80082544156007916a229441fc12c3180002ce71bf819cfa27c172470645ec77021,
  0xa98e1de7a2b02c0033e8167380b8770b8cbf9781f9252e0dfcc182113e6e0024a118e254414fd0963f831800738dfc1717b1dc0873e81613e6e00208d0322e32fe5ecd79c0a40bb71af012383281e1201f8630851c2b00fe,
  0x28e0133cdee738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e34274037102480b1b813e084170ee2f60fcc19252e067831a323c045400ca70970a9440950901e4ff563084b6456032bd9a03186222846203e033,
  0xc837153e30f6277c1c659ac163525482e000e71bf81917197f2f66bce0521c8bc011a2edc684e1400cb186226f00cf11be479e085f73d93f208400004cf37b85f39c6fe064468a0176f68dfbc65b0b55f2e414f60840067d,
  0x9d00c403887dc4b9433941fab484854d05c50a95d645ce2b09b3059532e59b191be00b80039c6fe0645c65fcbd9af3814811a2805dbda37ee0f26e64c8cf19c43ee25ce507ea860099e6f70924648e466391780e3427403,
  0x6fe0672fe5ecd79c05de4dc8cf68dfbc6290e0dc40a65b0e51f29884f79041f800738dfc0c804cf37b85c65fcbc4540b1f13c04865b2881248c85067d24b5e400c2a02199046e6bce02ef26e467b46fde3148706e45e038d,
  0x1248c85067d24b5e59b08d176f68dfbc64720b9bd378ca16dc1700002ce705008dbae0fdec82e05c001ce0b812405b2fe5e3e2010f011524200615010140237186226f188c1fbd905c18c00004cf37b85f39c1719905008d,
  0x435e431849a57591738ac26cc165c9917180b83e641ca1534c9bbc184b61f2bd03f018c000cc738dfc0c88d1402eded1bf78cfbad127c184000a4ba7d171d03e000738dfc0c804cf37b85c65fcbc4540b1f13c04865b288,
  0x3c04865b288ac8b9c503da37ef191c8be05d702dbd4d184ddd6c5a17a08a817000cfae705c65fcbc495bf8190099e6f711502c7c4f012196ca20490018540411908d1402eded1bf78c8e45f66bce0521c8bc071a13a01879,
  0xcd79c05de4dc8d92325148722f01c684e80618eed5bbcdf8b587832093512b20ac26ce3182cb96260b808bbc3b8f372599205c00002679bdce705c37f03397f2f66bce0521c8bc011a2edc684e8062491967d24a4540b1f1,
  0xc8c521c1b91780e34274037115e6cc142093906e2e6fc60c3c3ce226f188c1fa7b6eefb9ecbe5b344b852e0b7292a4438630019f5ce0b8cbf97892b7f0320133cdee22a058f89e02432d9440920030a80823228f9905008d,
  0x184001ce0b81240580867d28e235bf819cbf97b35e702902edc6b910640873787910e001ce37f0320133cdee17197f2f11502c7c4f012196ca229367d24a24800c2a0208c8468a0176f68dfbc647251c660becc99af3864d,
  0x296fb9ca2d831738017000738dfc0c804cf37b85c65fcbc4540b1f13c04865b2881248c85000185421ebc810cfa51f3208dcd79c05de4dc8d92325148722f01c684e0f204737e2da88ef0249dcac8f3456136c96c165c992,
  0xcde0b80067d7382e32fe5e24a309bf8190099e6f711502c7c4f012196ca204923214000615087af2040468bb7b46fde3239cc99af3864dc8c521c8bc071a13a01b885b22b09b02e9112e424191b778b5c6336627700bc377,
  0x7102304fcc3a881203cd2b28516824e30c44de31183f7dcf64973945a43e031800008e705c65fcbc4540b1f13c04865b1a76fe0673cdee51024800c2a4659f4a388dcd79c0a40bb71af02380429204944382e0c759024049,
  0x1856dee054d2f0dddf766c5b08a9e8063000e705c65fcbc0108a8162439f431c7005c434170007382e049016cbf978f88043c045490801854041bf81911a2805dbda37ef191ce7dcc99af3864dc8c521c8bc071a13a01880,
  0x16b906e0375cd861dbe4e014a18c005dab76e705c65fcbd9af3837f032521c8bc011a2edc684e80601187e79bdc2491967d002454f0147cdec240b1f12430a843cb6510126b238c626b640862d34e281ed1bf78c8e45f50d,
  0xac84d8318007382e33e89200397f2f00422a780a382e1dd9bd84ddab76c3c0b1f12430a80862d6fe0673cdee96ca211908d1402eded1bf78c8e735e70290e0dc8bc071a13a0188071043421087092fbeb2136718cd989863,
  0xe71bf81917197f2f66bce0521c8bc011a2edc684e0220bdf202f0019f5ce02e0c627d0902e000e705c67d1240072fe5e008454f014705c3bb37b09bb4dfc0ce79bdc058f892196ca2215232cd79c1e006381021c24cdf,
  0x5b0779c9bee7b2ef0c51f998821c00004cf37b9ce08d1402eded37f03370031d64510a6e9a5e362618c005c00099e6f739c170dfc0ce5fcbd9af38148722f00468bb71a13a018a07b46fd6cae7a49532f19a7090c4e90063,
  0x17197f2f0043c0058909153e22326192521a27c490018540b8179b413b9e6f72326fe064468a0176f68dfbc64722fb3266bce193723148706e45e038d09c18ca6848a98b66b24f3510a6cd51aba697c1e6b13486f95de8a5,
  0xc61889bc0870002f9ce37f032234500bb7b46fde327b598f9461800cfae705c65fcbc010f0016242454f888c9864948689f12400615010cf37b91908d1402eded37f03376abcd045366aaf63a70f9a2dfb1db1840033eb9c,
  0x7118c3114996f070711c88a0830c566419e65086500002ce705c65fcbc7c4021e022a484490018540b8178106fe064468a0176f68dfbc64739f73cdeecd79c0a4391780e3427403710232618c210e50b20dc518716b36049,
  0x140f6968004cf37b8659c01a759173b8c0f8c4edd8d30000133cdee738234500bb7b4dfc0ca9b7761f189dbb1a6001e039c9113cc560cb0000133cdee7382e3320a011adfc0ce5fcbd9af380bbc9b918a4391780e3427403,
  0x6fe064468a0176f68dfbc64739af38148722f01c684e806c2c800cb1a6702e014d5161f088800738dfc0c88d1402eded2d00099e6f75daaf34114d9aa0f84000039c170dfc0ce5fcbd9af38148722f00468bb71a13a01b0b,
  0x3682745f664140235bf819cd79c05de4dc8c521ed1bf706e45e038d09c90df2bbd14ab60ef3937dcf65de18a3f33108c00002c0133cdee7382e049232cbf978f89e022a48400c2a0200b84e9b405e21e3867d21a496480ca,
  0x21b240929f13c024800c2a05e8c9bf81911a2805dbda37f9af3814871ae4587e6c27a17989db76f0ab48c0cb8941248c0000099e6f71c1230f348c000be175956b7827a0000b39c17197f2f1f10087808a9211240061502f,
  0x22a48400c2a0219e6f72326fe064468a0176f68dfbc64739f735e702900b84e9b405e21e3810d24b240d38ca2237148c5ec53670ebcabb2e60ca5ac5a4400b8000160099e6f7641186534da09dcfae705c65fcbc45490c70,
  0x18f6ec3cbc00903b8503da37ef191cdc50219e6f7232cfb99326e46c919282740371043492942a084024c8cac966ae869925b354843e8bbe4a851a59d1940033e8a011ad895da20a5e21c0039c1702480b65fcbc7c4021e0,
  0x170249bf81911a2805dbda37ef191c80405c31ee2dbb00397f2f1153c19e6f723202c484f8e7d18432923cc3612680800c2000309ce0b8cbf9780211502c7c4f012105c2565b1b41240061537f0339af381487222345db8d,
  0x24a5084fad01975324cad9c97548c902e000309ce00405c31edd8ee17197f2f11502c7c4f012112b2d84937f032234500bb7b46fde3239b8b9e6f7232cfa680461f410fa2ef91c3542845d38c02b52223aaa02c43000039c,
  0xc8c700e0a8b0f9a024c8c0000e705c65fcbc058909f1cfa0133cdeecc828046b7f0339af380bbc9b91b2464a7b46fde3148722f01c684e806e20492394647808a801854040170c712b6eee2cb61dc120da0c218130e9a10d,
  0x7eda2ced8c0000e707767d28e0133cdee1719905008d6fe0672fe5ecd79c05de4dc8c700e087cd012646500005c308658c01800000239c90b3f4638c2000e707767d28e0133cdee1719905008d6fe0672fe5ecd79c05de4d,
  0x582ebeb901f5110482454c5b2492a92463c61f0658007383b8170b8cbf9780b1213e39f4a3804cf37b9bf81911a2805dbda37ef1b35e70290e45e038d09d00dc409221a494a10c21fc69e5b1b4180918654941a01f1d3e80,
  0xcbf9780b1213e20133cdee6fe064468a0176f68dfbc6cd79c32689248c78cf207c9a64000039c1dc0b85c65fcbc058909f10099e6f737f032234500bb7b46fde366bce0521c8bc071a13a0189218091e61ad04fcc2ca78fe,
  0x806281ed1bf7062dc770162427c402679bdc2fb3264dc8cf184038812530e5f0f975e53e9a01f511048080480f35316cd52201590926309a6a0c7d37a78afb9ca6235b062c61d9b6f8cd87e1b9bc745945bba222001ce0b8,
  0x6fe0672fe5ecd79c0a43917802345db8d09d00c503da536b9eb214b000e705c664140235bf819cbf97b35e70177937231487b46fdc1b881f4621ca1180019f46589f582e705c37f03397f2f66bce0521c8bc011a2edc684e,
  0x3e22340ce6bce05205db8d72207c2c4b6b8630dbc66c2220001767d0099e6f739c6fe064468a0176f68dfbc617197f2f09219627c8890d24a4631815461e1f12328b1960000239c1402369a4fd34e55000004cf37b9ce0b8
]
private def chunks0RR_5 : List Nat := [
  0x1402eded1bf78c2480b679bdd9053c1213e233335e70290e45e038d09d00d8829b5ce70d5694b6c44461545a0901e424e227ecde0ede23c3230c1fb7764b66ad532d669880ac000738dfc0214fcf37bb208b8cbf9780b121,
  0x6fe06735e70290e35e04b603ea361545a09012695968000e705c65fcbc05890e64140235bf819cd79c05de4dc8cf68dfbc6290e45c6880710de33603f7dcf64973941f0b481f800008c3dce37f29f9f45c65fcbc4940c88d,
  0xcfae705c65fcbc494868162427c402679bdc2fb320a011adfc0ce6bce02ef26e46290f68dfb83722f01c684ea98b66b24f34866adf2bbd79a2956c1de726fb9ecbbc3147e662186000e705c65fcbc058909f111a2805dbda,
  0x32234500bb7b46fde309202d9e6f70cbc829e0771213e22fb3266bce193723148706e45e038d09c562f805e5e6c4edb83fc605a0da0c35d4120c304989518121be514ab61c9bee7b2620c54c42b0000c9bbc3f2620001b4,
  0x328fbaec27c2b000002679bdce71bf81911a2805dbda37ef185c09248c00f208becc997f2f66bce193723648c9452225460486791f2e4b7c2b61e6bee3289f2ec1900000101767d7382e32fe5e24a4344f95461edfca7ac1,
  0x21adfc0c88d1402eded1bf78c2480b004cf37b865e414f03b8171213e22fb3266bce193723648c94521c6bc013eb04aa14f61e56001a46be0bcd89db707f8c0b41b4186ba8241900935316cd52a2a79121e4b7c2f95e6ad8,
  0x1843f8f892134f2d8619b46fe064468a0176f68dfbc61249e0770becd79c0a438d722f0010ac12a8c3f3613d0bcc4d755b7090de318049a986196cd52a2a791219c17c2f95e6ad8328fbaec27c0420033eb9c17197f2f125,
  0x11ce0d0381250b40007383b85c65fcbc058909f10099e6f708d6fe06735e702902edc6b910f30a8292f32237c0ad0d081455000004cf37bb20b1055b7148891100005802679bdc32f2082ecfae705c65fcbc49486958,
  0x32000002679bdd9045f39c6fe0645c65fcbd9af38148722f00468bb71a138503dab8b9422d0c74860f1f2d4d5b0fb9ec98831000065804cf37b85db9c6fe0645c65fcbd9af381486204462d1110019049edf0cd8c42e2986,
  0x1fc69e5b1b418655010c180905a0c305e22312a301880fe9319c2a1326d8934abbaf80840039c170dfc0ce5fcbd9af38148722f00468bb71a13a01ae0d17865c51bad218471b19300005b3eb9c17197f2f0a06c4af134d7c,
  0x7382e32fe5e02c484f8e7d0099e6f708d1402eded37f03232c10cc329f7154687f3274d126338546640108000099e6f70cbc82e707702e17197f2f0162427c73eb7f032234500bb7b46ff35e70290e35c8bc021a494ac0c2,
  0xc8371691d4c638cf13c0c355abb6dbe236f032c00699cfa51c02679bdd7b1d39493b7a01fb1580000133cdee738dfc0c88d1402eded1bf78c2e04929b48d5e48880002ce705c65fcbc9a5b11f1140642be53057632c0002e,
  0x55a53c63cc396c434929b41874108889f1847064c8328311683c858b6e90dbc3bdbaf6e0e1153000085ce0b8cbf9780b1f10099e6f737f032234500bb7b46fde366bce0249e00cb6718274c87f2b0918a9955516bad6ee0c,
  0xbd89e188246b8a53e61cb621a494da2a1a084470489f54830a4c9c131000010b9c1dc0b85c65fcbc058909f1cfa0133cdee17d9905008d6fe06735e70177937233da37ef18a438d72224926609d321fcac24d48ca2f20dc5,
  0x42e705c65fcbc058f8804cf37b9bf81911a2805dbda37ef1849153196620c86992b0a2d230cb0019f551aa1a60640000217383b8170b8cbf9780b1213e39f402679bdd9905008d6fe06735e70177937233da37ef1849641,
  0xcbc9a40209534e621b10a012c6412628aaf8664006192a60133cdee2b0df592990000270d8c833100033e9470099e6f768b0a17c9411c3c32e29fe945bd9a41d3bb3c1590b1837a69388dbb6226db84303e1b6d183ca9800,
  0x7b46fde366bce0521c8bc071a13a0189203ea34d3c2a90a27ea21b429a0bf20dc0616c4c31de348c32c0002e02c011ce0b8cbf978500212a6d89348cb12a69cc4199670641a6a58afa268d6c820420001715302ce705c65f,
  0x78d9af38148722f01c684e80624810ddab779bca7b0f98649465cb636853720ad06178e29203c8540bc31dc048cc4ef80210019f5ce0b8cbf9780b1213e2dfc02021b7653e6192521a31ca3e6fbb40bb3cdee032234500bb,
  0x1fc058f892134f2d8a3e79bdcdfc0c88d1402eded1bf78d9af38148722f01c684e80624aed5bbcde53720ad06178e2b083c8540bee00d362691af182f000e705c65fcbc058909f1cfa51c02679bdcdfc0c88d1402eded1bf,
  0x80bb3eb9c17197f2f0213e8680460c21fc058f892134f2d8da09dcf37b9bf819cd79c0a43917802345db8d09d00c503da5a0c2eb956118e0f16cc7085430024111a2a328318000080bb3eb9c17197f2f0213e8680460c2,
  0xce0521c6b910f25520c5ec06444465000d058c311e846f188b428c00000bc0202ecfae705c65fcbc084fa1a01183087f0163e2484d3cb613a51f320a011adfc0ce6bce02ef26e460c7a023f8c02a6880b9abb96a18c0002f,
  0x6d3820108007382e32fe5e02c7c490cb613b9f44600444021d5d8c796b1c0b98870019f4a3b9c6fe064468a0176f68dfbc61702480b004cf37b831e414f00bb2fe5e0427d0d008c1843f8f892134f2d8618c005e6d04ee6b,
  0x11a2805dbda37ef1b35e70290e45e038d09d00c109a01187d0610fe34f2d84e9b405e18f208c319421f45850be470cc9953c329319c2a1b8a5a336186626cc2dba9c6f0db30e60f4b8ad17d1bac37597082dd65f836ec340,
  0x71a13a01e8b0a17c9411c3c32e9d263385437c32085e66cc4d980c35e775edba9c07edb30e60f4b8ad17d1bac37597082dd65f836ec3406d3820318008e043492c8505e0001739c17197f2f0162427c73e804cf37b9bf819,
  0xc6001b100461e6344139c170dfc0ce5fcbd9af38148722f00468bb71a13a018a07b46fd7003c88b0183907365d69d4e07300001187b9c1dc0b85c65fcbc05890e7d28f9e6f737f032234500bb7b46fde366bce0521c8bc0,
  0x2ce705c65fcbd9f49082e31a3b817cfd0c69a474c832e6aedb11b461e27ca3e79bdcdfc0c88d1402eded1bf78d9af38148722f01c684e1259053c0c31806182f3135d56dc2403f55a1ceb0d5fa1c1258044a65c7294e5a7,
  0xc60000b004cf37bb208c3cd86d187b9c1dc634410b8cbf9789088d6fe06735e702902edc6b910f3048290585e77c1882adb86de0650000099e6f739c6fe064468a0176f68dfbc61702488c6300f89194587300001010882,
  0x2c0133cdeecbf97b3e92105c0844118d1dc0be7eb0f0e79053c09f1187c4a38cc17d99335e70c9b91b2464a290e35e01b41863006506330c07d4428d62701e22dc30901241fcf15b3456a9243400f9725be15b0f34ca59c,
  0x11adfc0ce5fcbd9af380bbc9b91b2464a7b46fde3148706e45e038d09c201c444a8c080325be179a652ec27c7dc2996c6bd728f95e818b3f0df1e78fc378e7469800bad6dd898cb000e71bf81911a2805dbda37ef185c092,
  0x6ecbcf365f06f0c42e196800032c1f83f0000133cdeec82059568d32a80033eb9c17197f2f0162420b8020211046347702f13e230f888d6fe06735e702902edc6bc0a573c42403c80e46000004cf37bb208be7382e3320a0,
  0x2c0133cdeec829e187e7d1183b8c6882cbf97890e6bce0521c6b912d101e228796200fef80d30bc34c0039c6fe064468a0176f68dfbc61702480b004cf37bb20a7861f9f4460eecbf97890e6bce0521c6b910a4160aa03f,
  0x9d00c3c8ca80e2dc1e4f10c60000202e0426367eb0f7382e32fe5ecfa058908821dc0bca3e79bdcdfc0c88d1402eded1bf78d9af380920e79053c06323034c24e301800fdbb03f000e71bf81911a2805dbda37ef185c092,
  0xce0520468a0176f68dfb83722f01c684e807934490b79e20f16cc07020122a920020134d4587c0e6001ce0b8cbf9780b1f1cfa48417004042208c68ee05e2304f83f97d3f5bf819cd79c0a408d1402eded1bf706e45e038d,
  0x9fac3c1fcbe0c632c39e414f030f36186180de02f2ea09034caa5d8b7212678d5b5b280aa903f000e71bf81911a2805dbda37ef196727c7dc34c0067d7382e32fe5e02c48417004042208c68ee05e230f8e79bdcdfc0ce6b,
  0xcf37b9ce08d400809f08730016e6ec39c17197f2f0162427c46637f78156d014c9aa44d831800cfae705c65fcbc0589082e0080844118d1dc0bc4f88c3e251f3cdee198dfc0c88d1402eded1bf78d9af3814871ae44493c0,
  0x1259053c0c31a63002f0631959b065b780c6001ce08d1402eded37f033716b928d0c600002679bdd905ce0ee17197f2f0162427c446b7f0339af38148176e35c8bc055b762dc87399256af805e5d5180240490c617800004,
  0xc61ccad1ff9920fc0067d28e0133cdee0e61f1d3e807eda2ced8730000133cdee738dfc0c88d1402eded1bf78c2e0492465161cc0039c17197f2f0163e39f44609f2432f81082e28e0133cdee6fe064468a0176f68dfbc6,
  0x24b2f831873c829e0618d31801780ac320f26199b5d76f032ee2a8d0fe64d26338542d8934abbaf80fc0039c17197f2f0162427c40237f2b47fe648630019f5ce0b8cbf9780b12105c0101088231a3b81788c3e2dfc1f90d,
  0x125906f6278186c414d8c0b8b4ec0aa0086511725be10901e41e05879b438ef38177a3f1e385e0019f5ce0b8cbf9780b12105c0101088231a3b81789f1187c4a3e79bdcdfc0c88d1402eded1bf78d9af3814871ae444903f,
  0x14023492cbe0bc1cf4ca0428aa86a005e000e705c65fcbc058f8e7d2420b8020211046347702f11827c92cbe07e54d348e9906754ec947cf37b85f664140235bf819cd79c05de4dc8d923253da37ef18a4391780e3427080,
  0x6fe06735e70290234500bb7b46fdc1b91780e342740305e27c1f9536c49a474988906764cd85e2237b0ac0b74085148c5405420fc0003f2a60101088202ce705c65fcbc9a4c682ecfa4847702f1d320ccd9886c427c461f1,
  0x7b42e32fe5e6fe06546993ada9a439800738dfc0203f29f9e6f76990fe1cee2863000e71bf80407e53c1098d1040b80b0b8cbf978501536c49a6d598869b5b4c819928a1780039c1dc0101098d1040b85c65fcbc05890e7d,
  0xcbf97ad5b4d194331349880c60030cb9c11a2805dbda6fe065c56905816d5469931980030c8167382e32fe5e498dfc0c88d1402eded1bf78c24839db50f89a53938ad2032800004738282b6d7c5141f000016738234500bb,
  0xc5b835a0063000140e1b30be01780002e0099e6f739c11a2805dbda6fe0641f94f0bc18db168b0a070dc5619660d99b9e90bad7c307bb3c3782b0836dc6190ae2a8d3260fc00063670e71bf80407e53c1098d1040b80b0b8,
  0x37ef1b35e70290e45e038d09c24b20dc329a5e13c3c57dd8b56c6bd6eef973627f1842304fd4419800002679bdce71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e8062497028d0ff8e0dd318c838093c319,
  0xc9b919ed1bf78c521c1b91780e342740371024831db3198525abad06169f9b5a0463180a788c26843601e08c8f701aa213808ca86948630000fedddda008084c682e7382e32fe5e02c7c73ee79bdc2f9bf81911a2805dbda,
  0x776e31882462483302c44506405424d6406400090e7d4b12706e8e005e3080003fbb56ed89b30b4eca002679bdcc3c2f021104059ce0b8cbf9793498d05c3aa4199bcfa764c437f2ea53ca3e6f3e39905008d0339af380bb,
  0x80624af83bb718c41233252496ab20b2d4f188316b690c60001fdda0096ed87b9c6fe53f3e947cde084c688205c05b3cdee032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c4905e4d23aa419d918586431df0,
  0xc81fdbb7382e32fe5e02c7c73e804cf37b9bf81911a2805dbda37ef184964129a9e3168d3198680dc54419800002679bdc1fd8c2b51a600002679bdce71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e,
  0x558274cc0846a1f42504795445ca5949b9b9046b02e000e705c65fcbc05890e7d008dfc170211046341fdbb29e0cb0ce8b4d2308740e905e0840003207f768025bb61f9f4a3e6f02c18d898cc292d5f1c318b617e194032,
  0x729af4c58116f975ad00fc378e49ce95dc96698c908460a0a80039ccfa0847a80418e2e32fe5e02c485bf98329f1c077147cf37b80ce6bce0520468a0176f68dfb8371ae44493c0d16d592c0dd6d49a4745f8938d0519001,
  0x18e2e32fe5e02c485bf98329f1c07709d3e251f3cdeecc828046819cd79c05de4dc8d923251487b46fdc1b91780e3427403100e20492323c0004154c396d0aa042880201f425047ac98b4a5cdf26d7969c97816a3d1e2bee,
  0x2c485bf98329f1c0770470859af384080786eb3cdee11a2805dbda033905681170640fc000ae6d4db8280320000a9ce67d0423d4020c717197f2f016242dfcc194f8e0274f8cbe9b4680fa1a790a0bc0039ccfa0847a804,
  0x9d00c4914f18f1c04e8ee05d8641502f37011c2140896c0f02c18d90a7d219010c5a0fcbc3fe16addde2bee56097d6c6bdabcf42cb0115eab8adbd526f2806eb82a0000bb0c82a008e7063e7d0423d4179b828e2e32fe5e,
  0x3165356c3c61249e316b776f33adff6195606e1c8b8d0fa0a87a9f10094c84118d90b04d2f83cad66e9ad61c05c001ce37fcfa084c18f517197f2f0162427c4a3804cf37b85f019cd79c0a408d1402eded1bf706e45e038d,
  0xc5addd6c14dcfa0841503f3063d4909f1008e35c887d6f33acdc02fa640b8f002e001a2dab36ab560fc0000412a10817800738dff3e8213062e32fe5e02c4840ce6bce05205db8814023726e64c8cf68dfb832f0fb853394,
  0x1249e316e7d042ff8a682a07f864c18f52427c4022393c045400cc3a646810c09534e0be494700d2a3e290de6ab06c1b800738dfc0c8b8cbf97b35e702902edc40a011b937326467b46fdc18162f0fb853394316f1849278,
  0x97c11c0000434e255ce67d0423d4a382f90a7c02100005ce705c664140235bf819cbf97b35e7017793723648c94521c8b8d100e21ed1bf706058bc3ee14ce50c5b7c1f8f15e004ed7a2f96c3d07ca7e1e79bc73b92c1bbc6,
  0xce02ef26e46c91929ed1bf78c521c1b91780e3427080710248a69787fcf15f70a65b1af5ca3e57a062cfc37c79e3f0de39273b92c1703708e10a9908231a802429f43e09fa194c9826044295d68c05794dd39022000d01b8,
  0x420a81fe1928e0133cdee738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e342740312404720dc25c0a351ce3837445c190110000a9ce37fcfa084c18f517197f2f0162427c4a3804cf37b85f6641402340ce6b,
  0xb54daf4838a4d2d880c88d1402eded1bf78c2493f00405c254d3c859f07641700002ce705c65fcbd9f41082a07f8647ab7f30604523b57c716a9b5e907149a5b101911a2805dbda5a04840256d5766c66d4f81fc0b80067d,
  0x5d9070e5b2b54d816026cc1f5f1b9832000e733e8211eadfcc181148e3b81503fc322e32fe5e02c484f88046af8e2d536bd20e28171e022b1c26189510e0b8000167382e32fe5ecfa0841503fc323d5bf98302291dabe38,
  0x2c484f89159860447a8ee8e025443b8ad219e6f702ec829b30a8370019f41082a07f865ce0b8cbf978021e06fe60c0b1213e2456618111ea3ba3809510ee2b485f26828d25b2a10a02480c88d1402eded1bf78c8e73cdee,
  0x30aa384c30f225443cb60a17c9508c3468d04192b44c75ec1bdb56dcdcee1dd6c1ed76dc5d76220c80039c17024b3e8210540ff0cb7f032234500bb7b46fde30324c797f2f66bce0521c8bc071a13a01afa568010f0183,
  0x326128000167382e32fe5e4980873eb410640a8020a0ad75ed450420016e2ebb1106e00002679bdc0bb20b9c0223bb3e8210540ff0cb7f3063d45c65fcbc058909f1032234500bb7b46fde366bce0521c6b911248e4f0115,
  0x6ff9f41098317197f2f016242010468a0176f680cb624d36d439a8d578aecd8cda9f03f8318000640133cdee05d90408e7d0420a81f850be58442104ab6adb94a373b8775b07b536ba0dc21000738234500bb7b4dfc0ca8d,
  0xcbd9af38148722f01c684e806248285f2714129a0e90580329b9e0f0e6ad17d263c2a1280061cb64d8039800ad35e9450630019f41082a07f865ce37f032234500bb7b46fde30b812418f08ab44c6108210000640441539c,
  0x420000884a6c40133cdee05d9040b39c6fe064468a0176f68dfbc60849b0190ee0559f4108f517197f2f09534f9167c4903b221c00004cf37b81764102ce71bf81911a2805dbda37ef182126c0659f41082a07f8645c65f,
  0x133cdee738dfc0c88d1402eded1bf78c0581501105d904190424d8129b10870435b40880010e044253620099e6f702ec82059ce37f032234500bb7b46fde30424d80c81567d04260c5c65fcbc4855e2bb36336a7c0fe,
  0x71076410a7e02d8c1bd2836e36e1f7620b6829990b94b4e758c59d76f8e747e02a000010d38957393f6428f5042002d5b9c11a2805dbda6fe066b6a8db84047163510099e6f70b8cbf9781fe19c38c96ef69968293c3e016,
  0x99e5ce0b8125a65d99c468382a83a4d064001fe6a17afa7b5002e0016adce08d1402eded37f0335b5469bf78c2e049011bde9e2e162c6a2ddb2fe5ecd79c0a400434e07c08444cf37bb20cf8b6b99326e46706e45c6880,
  0xd32ecce01c468382a83a5300d74e230d000722021000c32c4192dc2c38d4419000b56044175ef0099e6f739c6fe064468a0176f68dfbc61702493c02ac58af0d8cf834e8c6b903fc320caef31064b70b0e35105400008def,
  0x7aeecd27e9ed418283e619d44d07525c5d4a9fb53e30d50dc755620d581280002ab56044175ef0099e6f739c6fe064468a0176f68dfbc617197f2f66bce0520492bc3633e0c69a74635bab92c81ea60c1fe2c1f2680195de,
  0x2c001ce08d1402eded37f0335b546db50099e6f71bf78c2e04964102c9f9b8e3002c00008def0099e6f732d6c7778438007382802156d0220b8021a79f07641088d176f69bf81951b6d6f7e79bdc6fde30b8cbf97849699,
  0x438c1ee2b71c60b4185a7ead00a80001105d7bc02679bdce705c37f03397f2f66bce0521c8bc011a2edc684e806281ed092b560a82156d51a69edacf83b208425087c40dd00b2c860eda51811380293c3e341b76d519fdf5,
  0x34e086419d9094001ce0161d40441736a0099e6f737f032234500bb7b46fde30b81240ab20b71c60b413f572042254d39d990610800011bdee71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e8062493c2c8,
  0x11a0672fe5ecd79c05de4dc8cf68dfbc6290e0dc8bc071a139c404aae46e04fad05793f7180fe6f4b56dc3ee25ca19ca4d97caef47eb23642e4ed398a6a2e4a6bdb21e26ed594b07795ad2d07c000e700b0ea0220b802095,
  0x378e49ce97fc973acdaac9227a65ebbb3d3d82b0caa25582b80fa8d8881f00039c02c3a80882e6d40105c0921402369a08240862241d693367b29e0ae000044170166d56ef163766cc0133cdeec82e71bf97517c2e3320a0,
  0x220b80b36ab777bc02679bdc2f9ce0b8cc828046b7f03397f2f66bce02ef26e46c91929ed1bf78c521c1b91780e342708071024b166410f2dd83e1253e89fb1837a506f15f70a65b1af56ab947caf411898b3f0df1e78fc,
  0x176f68dfbc617197f2f2614bd872d92606a36dc610000220b9ce08d1402eded36a6fe064dfbc61702493f630506fb96aa31008254c4679bdca200fe5fcbc7d335e70291a65ebb2c49fa7a9d863c327fd0426101314857000
]
private def chunks0RR_6 : List Nat := [
  0x4c6ba200630000441739c11a2805dbda6d4dfc0c9bf78c2e04927ec60a0df72d54620104a98817cb61e83c5bde528d23e15909e33cdeecbf97b35e70290e45e038d09d00d83a304382ba00a4f0c618c0039c6fe064468a0,
  0x3397f2f66bce02ef26e467b46fde301105c059b55ef0f8b210e5c51249fb1828378afb8a51de290e45c6880710e0c53394316df07e39d78013b5e8be5b0f41f29f879eb5518dbb1d40100f895940a3c6149c0c62684de19,
  0x506f15f70a65b1af56a94a7288c4ef18b6f83f1c939d0c74d2b0082079280c40ca1855a64e0c30c6001909529b83280039c6fe0645c65fcbd9af3814811a2805dbda37ee0c4d09bc32098d7440186001ce0b8cc828046b7f,
  0x7063f5c998a7255a557ab2c396c872ab16a3272db8c91840000882e02cdaaf7b9c11a2805dbda6fe0643e2c84397145c65fcbd9af38148722f01c684e806c1cdfbc61249e2dd8ea00999326e46706201c41253e89fb1837a,
  0x1fcb55f73d925ce526c8fd726629c909079eeb0610ca9ac4708f6190127b229009000e70468a0176f69bf81917197f2f66bce0520492af565864049ec8a43280039c140235bf81917197f2f66bce02ef26e64c8c521ed1bf,
  0xcd79c0a4388b8b6a9595699ac478318000220b80b36ab76e71bf9751d57bc020b8cc828046819cbf97b35e70177937233da37ef18a4383722f01c684e806e204907c4f0b210e307b8a18c25572ac06e1682bc0793f71818d,
  0x6fe0672fe5ecd79c0a43917802345db8d09d00d70011bde281ed1bf78ce204907c9ac4708f619bee9658ca3dc14b21d9dde0f800008def7382e04937f032abf0caac4b35803e000738dfc0c88d1402eded1bf78c2e32fe5e,
  0xc1418c00009084044170166d56edce37f2eb7bc02679bdc2e00ce5fcbd9af38148722f00468bb71a13a018a07b412ab91b85793f47f0635c0c42afafe0f95a557e19558ad10e5f7bbcc65d9e0a09400002679bdcc41ce0b8,
  0x51a044170b8cbf978251f40121080b0ea6d57bf35e702906fdc18634634d0411889395a44d09bc337dd5631943982aef3b30c600002679bdcc41ce08d1402eded37f032a340882ebdeaf2b4aafc32ab15a21cbef7798cbb3,
  0x856a9309f40099e6f7325568e6057534ad2208c407c000128048420220baf7804cf37b9ce37f032234500bb7b46fde30b8cbf978493100c697b0ca63beec67053b3bbcb210e0630000133cdee620e70468a0176f69bf819,
  0x1c5270412c1012001ce0b8cc828046b7f03397f2f66bce02ef26e46c91928a439171a201c43da37ee0de301105c059b5063b8a1284927ec60a0df70a672862dbe0fc78af00276bd17cb61e83e53f0f3cde39dc96b5518809,
  0x3dc0441726d0082801f816ae46e15e4fd31a3fa5a816000011ce09534e084e94f79043880b0000220b80239c6fe064468a0176f68dfbc617197f2f09202cda875009084128fa063b8b6a93f261c60a0daf3ee5aa1f30ce1d,
  0xd7a2f96c3d07ca7e1e79bc73b92e01c8235c6626b13b21157a9549e0782cd90c0691c038318007382e32fe5e01247cf701105c9b4020a011a6e04fabc04210a7ec856d420a9784a0006347f4b5084001ce0b8cbf9780491f,
  0x6fe064468a0176f68df8b8cbf97b35e70290e35c89ae3a335aaf16e079871a762cb851103c87c0000102139c1719905008d6fe0672fe5ecd79c05de4dc8d92325148722e34403887b46fdc1bee14ce50c5b7c1f8f15e004e,
  0xcc828046b7f03397f2f66bce02ef26e46290e45c6880710f68dfb837dc299ca18b6f83f1e2bc009daf45f2d87a0f94fc3cf378e75c96199b018c730b1bea1f27703c1870226b06b2dd0f8075a7be8c6831800c32046f7b9c,
  0x17197f2f66bce0dfc0cbc01621f01e4eeabc6b857000738dfc0c8b8cbf97b35e70290e44468bb71a201be0e6b517d5e00b1141937326461f8e485f3da37ee0c2740318767e748b32dd044075a7be8c683e000008109ce0b8,
  0xb6a025e30924e58813b3ee14ce50c5b7c1f8f15e004ed7a2f96c3d07ca7e1e79bc73b92dc92c66e96acc18f502d8648f9ee4da01201842a5e20a429d90c62ba411ae3312f49d908abd4aa4f03c16654a08c8e01c18c0039c,
  0x14cb635eac6728f95e818b3f0df1e78fc378e772586303e254d38213b21f2411ae3312f49d908a5527859a8f82323807063000e705c664140235bf819cbf97b35e7017793723648c94521c8b8d100e21ed1bf7060441736a,
  0x78c2e0495abb6a9cb1002a6e38b3183516af8703e00002d865ce0b8cbf9780491f3dc0441726d0082fb320a011adfc0ce6bce02ef26e46c91929ed1bf78c521c1b91780e3427403100e204936ab576d5396204ecdd1e2bee,
  0xc6192df08df79a752fb349ba658c6cc782dd348f29a3778058000110099e6f732573030c0001105ce705c65fcbc9b4502416595e461000b778640882a6e38b3183516af87057000b8b6ef0c811738dfc0c88d1402eded1bf,
  0x140235bf819cd79c05de4dc8d923253da37ef18a4383722f01c684e8062480b6190c76eee2d7203ea204a9a7042680ec87c1d50443b00d1858d061e1cb556c9a886d15d8b2edc404f0b2183b28ad06f51853b16ec2cf24a1,
  0x91b7cc59d1ba14b743180002c1280882e7382e32fe5e0129b6f7804cf37b9bf81911a2805dbda37ef184923f4c6964dedb2b54b213962cb85a41a8e1cd19a380b000094e705c65fcbc0248f9ee0220b936def0099e6f7664,
  0x6fe064468a0176f68dfbc617197f2f66bce0521c1b91780e342740312438a0848d0883aadaa721677ce8dd0a5ba11000619738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4383722f01c684e80624ad95aa88038939044,
  0x64748a528820420002501105ce705c65fcbc025368046fe06735e70290234500bb7b46fdc1b91780e342740312405b0ce9e07ef5e4d57203e254d38213b2748e70630896ac7541191a118068b0a3742af9add02c0030cb9c,
  0x6823d5b503fb57864dd61c6b40871b26ac115b98cac8c14e2dd9809000d8002679bdcc41ce08d1402eded37f032a345c65fcbd9af38148722f01c684e806b80dfbc670788302b19ba7821942766e97a9f75a86e2c04532c6,
  0x220133cdee0fec418c016bbcecd87e0aba6c640b0000237bdce08d1402eded37f032b210e016000044175ef0099e6f739c170dfc0ce5fcbd9af38148722f00468bb71a13a018a07b424804a6d3dc1280b2e051a1feb0d72,
  0x5ce281ed29b4820441726d18e6fde3383c59904926ac6a3962ed6201eadc53b374668fbafada8ba42998eca508800002679767829ce0b8cbf97920e9923e7b9bf81911a2805dbda37ef18490454a6a5cd54ff20993c10800,
  0x17197f2f66bce0521c8bc071a13a01892d32f5dd9b0f631a83056a2d49a9753ea8d54086e9b25b55873010444f0b2183a30042001b0004cf37b9ce0b86fe0672fe5ecd79c0a43917802345db8d09d00c04b0fd32c6010dd3,
  0xc40dc53b374668fbafada8ba42998eca509400008def0099e6f739c6fe064468a0176f68dfbc617197f2f66bce0521c8bc071a13a018924f0b2183a300880030c80902c044175ef0099e6f739c6fe064468a0176f68dfbc6,
  0x1402eded29b1719932fe5ecd79c326e462906fdc1b8814cb616ab9487a57c5b8006e8cd2d45dd62cdd6ee0630000133cdee089905ce0b8124dfc0c88d1402eded1bf78c9c80882ecbf9793680918f9af381487077687ab6a,
  0x37ef185c09248ca6f2fe5ecd79c0a4391780e34274035ce113209240238b13902e4da0273264dc8ce0dc43606a212831e206d58c1bd66c6eb7759b8b77dc4b9433941fa352548fa0940019b804cf37b822641738dfc0c88d,
  0x650330003396938346500001205ad501105c0133cdee738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e3427403124a6d73a460899049204abf1809b5630693834aaa5309400002679bdce71bf81911a2805dbda,
  0x1a60030c8160237bc0263418777af8318b55871b18cc672ebb06913698d9f0204a001864048160237bc0239c6fe064468a0176f68dfbc617024810e34186c62d561c4e412aef5f0198ce5d760d226d3302367042002e9e02,
  0x6d43a8bae306938046980347e78ebdc5e52a09a9b08832a8110848aa0d92df099b362f34cd4b58a407c0f800738dfcba8ea032234500bb7b46fde30b81240133cbb3c1494c04e99630c3c6384552e6aa7f90438993e4199b,
  0xc1574d77aa64a607d31afa5695940f80000802425699630c3ee9e7976782af7011bdece720b42bcae71bf81917197f2f66bce0521c888d176e3716079140f68dfbc612494d53021c32058a782ecc993723648c95871a8df8,
  0xc04d472c5da1ea60c1324d49e7a2bbaa23047fc4219141722182d403706207c879000e70505743593fe839c804c0030c8090099e5ce37f032234500bb7b46fde30b8cbf97b35e70290e45e038d09d00c4904ad32ecd87b18,
  0x7382e3320a011adfc0ce5fcbd9af380bbc9b919ed1bf78c521c41b73b8fb9ce92e1e0e506980002207c2262c0080273cdeec32c95beb18c38e71bf81911a2805dbda37ef185c09248ca6c108c705d7bf2fe5e766c3f05045,
  0xe705c65fcbc7a127804cf37b9968110898b192b7f032234500bb7b46fde309248ca6ef7e64cd79c326e46c91928a438d7237e3106050dad459a25349a01aed5ddaef1907aa0894392c69d0231f130e71c49f234c003cd,
  0x48ca6c6382ebdf97f2f24f1acdaafc6051a6d4526982aeea88698000099e6f739c6fe064468a0176f68dfbc61702492329bcbf97b35e70290e45e038d09d00d73844c8249008e2cbb4447183766a2b57306027dd7492b8d6,
  0xbf188302d070dacd0aaaa204866c849b13b37770f5770852d4e30104b3215023cd3e9190ec18f88949c1e2f86035fc080000f207c02679bdc0240b61964b6a9968110898b1beb18c38e71bf81911a2805dbda37ef185c092,
  0xbb980ae933208ad33020100000133cdee738dfc0c88d1402eded1bf78c2e04901f48c0270cb256fac6069a9bae86b27f81105ca8d4507902d6a996844c838732fe5ecd79c0a4391780e34274035ce0846394fbdf7687ab6a,
  0x1702492329bcbf97b35e70290e45e038d09d00d73844c824900882ebf1809b5630693834aaa530420003c81f0099e6f700902d86592daa65a0442262c6fac630e39c6fe064468a0176f68dfbc61702492329b020dd9a8e60,
  0x7b46fde3148706e45e038d09d00dc4092c3207d4dae748cc95be844b558718c62cc82cb492079020085b0063c40dab1837acd8dd6eeb3716efb897286506e507e8fa1a92a4080000099e6f739c6fe064468a0176f68dfbc6,
  0x9c201c447d11427076b943164b9be43578afb852ebd9b003945540af87a03c8007382e3320a011adfc0ce5fcbd9af380bbc9b918751758fa07c0000902c04417004cf37b9ce0b8cc828046b7f03397f2f66bce02ef26e46,
  0x706e21c6b911c45ac0fe206e984db05b0c241619107923e5e9ca0fd1dae4e4f92c03e00008810d3cf5c43e8cd1da400fe206e801004c9a630e71bf94f1719905008d03397f2f66bce02ef26e467b46fde3148706e45e038d,
  0xc061e40063cc26dcf4ae120b0000020090220434f3d7934c634668e02d7bed5087d217cc0fe02042ce6ef01f0000434668e023a79eb80902d6a843e90008e70638b8cc828046b7f03397f2f66bce02ef26e467b46fde3148,
  0x3e30c02009934c634668e02c0baf7df8c3ada9b085810e34eef5f076acc301d3e02c00002679bdce71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e8062494dae748c113209246bd8c069800bdf77af83b5,
  0x114271f10dd96a3610254054d836ff34c1cc001f1011d3cf5e4d0047382e32fe5e140234d3a8a905501021eb97e3740000417ce71bf81911a2805dbda37ef1a6b042571209f2a671b0001bf8ea2eb1b86b0000220434f3d7,
  0xbfc99d5c3e5222001ce0b8cbf9785008da815f0f4108000e705c664140235bf819cbf97b35e70177937233da1326b153479a0e46880000738dfc0200929e31c080161c45ac6b011d3cf5c0f8c3934c60468a0176f680cc6e,
  0x1cc4248f9732004448422011520e4e18d34e7ac7ccb455e3980039c17197f2f0e623e425bf80401253c6381002c388b58d6023a79eb81f1872698c0be032234500bb7b46fde30921386224e18d34e710f5d0796894f06b4c,
  0xcbc270c449c31a69cf5a67968f955c111000041ce37f02c5ac7100401231ca781105c2e32fe5e44022a374839385ccc69a73d63e65a2af200001ce37f008024a78c70200587116b1ac0474f3d703e30e4d31805c2e32fe5e,
  0x23f1b84e3e21ba3606e800738dfc0200929e31c080161c45ac6b011d3cf5e4d318222420cd90020000008810d3cf5c0f8c30080264d318738dfca78c702c388b58d61cd82043e206e984c5f01911a2805dbda37ef185c65f,
  0xc1021ef9e206e984c6e911200a29519ac5444228399b212360048000237bdce0b8cbf9784924f49b5b8840007c43606c0000220434f3d703e30c02009934c61ce37f29e31c0b0e22d63587360810f881ba61317197f2f1ee,
  0x1b00034cc9ac69a780f8007382e32fe5e008024f01150208d04c9ac9142284e0161d40580000473828046d076314bc0b000336424d8cb50200000882ebde011ce37f032024a78c7021a79ebc9a63007c618161c45ac6b0e6,
  0x6d4024020b8cbf9780fa341240048a9e0bde064468a0176f68dfbc6cd79c0a4391780e3427403578b42b363008cc056ac0d866fb8301695070aa7a9961cc00008def0099e6f71556737786e800c3230f0e011c5976c220cc,
  0xc75d08400002207c025b2c04c6080000650e705c65fcbc010049153c19e6f709246404417664140235bf819cd79c05de4dc8c521c8bc071a13a01b881895a2bad042846ace3cda73a5a472c781ca001ce37f2ea3a80882e,
  0x9ccef5e68df1fa73e12040000e705c0926fe064468a0176f68dfbc60128e40882e03f6eee1341088332f811100186461e1c7382e04937f032234500bb7b46fde3239200d82d5004cbf9780881f4699e6f72326301286c29b,
  0x10e1cc0881f02c4540823405d7bc5f664c9b91b2464a706f0027403100e206e9116a38b2ed8d84f0b2183844650d04b18d9bd80ab100ea2eb228e71c48803944fabc5a039b182dd080b5691bee42c6589728650792e46394,
  0x37ef1804a39c3230ed5087b658700882e03f9932fe5ecd79c326e46222d47160d868258c6c82ac403a8bac7b1b00030c8c37382e04937f032234500bb7b46fde300947397f2f66bce0520008043c1871c6b91b641b6295aa,
  0x1876ab0e5b210e1006c0dfc0b835b534cb77811a8b68c5844dd7040000e705c0926fe064468a0176f68dfbc60128e40882e03f9932fe5ecd79c326e4668258c6cdc515d880751758f637c0039c170249bf81911a2805dbda,
  0x1864630edff6c234eff5de67f95089918000e70750090082e32fe5e02207d1a115cc828046b7f0339af380bbc9b9187116b1ac3163cc8a20846000690be63980039c170249bf81911a2805dbda37ef1804a390220baf7e19,
  0x4736a861804cbf9780881f46800735e70290e35c89631b3228e24410ed819a5b3cc584687116b8f0468005efc3b951b0913beada08d0000220b81fdbbd19a39ce0b8124dfc0c88d1402eded1bf78c0251cdef1cc21edadaa,
  0x5c0fedd8926fe064468a0176f68dfbc64737bedadaa1d45d46191a1ad87469ddebe174e9f3300f21e40039c6fe5d4750090082e32fe5e02207d1a1151c45ac6b0c59151e0820d6000e705c0926fe064468a0176f68dfbc6,
  0x7b46fde32390220bb35e70290e45e038d09d00c2003fb8a1e443918c400a9b8ddec60a6d739240800034668ed20e705c0926fe064468a0176f68dfbc60128e46b058b65875b09180000240239c17197f2f01103e8d08c0dd,
  0x1a334711a001a431e612d2a4600000402207c2031873831c0b0b8cbf978049e022a0411a0a06ff88302df8a0f5f06e9c41384207116b91a65cd6cb40f2001ce0b8cbf978020093c045408679bdc2491937f032234500bb,
  0xcbf9791a0920024573cdee4640bb320a011adfc0ce6bce02ef26e467b46fde3148706e45e038d09d00dc40796d43a8bac060ec4608d04a536b9c22574c59904926306f59b1baddd66e2ddf712e50ca0dca0fd1f435254879,
  0x11ce0b8cbf9780881f46824800b7f032234500bb7b46fde3239cd79c0a4507af871015c411ac00061e190080440fb18012e705c65fcbc8d01736a1ad876ff8d31bb7c2e9b131a60000201103e1018c39c18e058048b8,
  0xf36d7043181a600002679bdce705c0920128c80882e140da9965790f20000881f02ce705c65fcbc010049e022a040490016fe064468a0176f68dfbc64739af3814871ae44200c76301e443daa1ac3a8ba8d380d6cc3b040,
  0x8e705c65fcbc0440fa34cf37b849232630c3c130d6000044203d7d3d864026797678280f816012e705c65fcbc8d08a9e0124dfc0c88d1402eded1bf78c8e41766bce0521c8bc071a13a01daa4c6be95a1b0af4af14b8c4,
  0x6fe064468a0176f68dfbc60128e41701f580a5f100d6b56099a0dc515c0980004052e359ce0b8cbf9780882e008024f01155783100f8160208d33cdee1248c85037f11a09a8395a1a0654e7104540c16445341ea09800009,
  0x1b32e2451951a600069811bde101ebe9ec320133cdee767828176a0d45a9352ea7d51aa80f816012e705c65fcbc8d04937f032234500bb7b46fde323904d5f1a0b18b8b6ac576206d7ab0130001a6044203d7d3ce705c092,
  0x1a647863b1880d5d02329bacd74d77816000e705c65fcbc010049e0cf37b8492326fe064468a0176f68dfbc6472044175c5a686e168504c60a0d6abee23c0000239c17197f2f01103e8d33cdee1248c85037f354406ba163,
  0x22a7833cdee1248c80882e1401001336a6580595e2971895e40b0000800999639c6fe5d47501105cda8026797678280f81617197f2f0093c045408234124006f72320339af38148722f00468bb71a13a018a07b52d51020b,
  0x23a84a97580d9af3814871b96038bb3c14e443b1a7bde2fb3264dc8ce0de004e100e215e1b1af32293f6306f4a0de2bee14cb635eb947caf40c59f86f8f3c7e1bc73b238e6a3a88904adc0f204c001ce0b8cbf97802009,
  0x17197f2f01f4699e6f7092464064468a0176f68dfbc624a7d13f630506fb96abbaa7621105c86c9e1000001105cda9ce0b8124dfc0c88d1402eded1bf78c0251c80403f97f2f234cf37b919016510a29965746317146c915,
  0xb6e3c53ccb005e0019fb6895a1000039c1d40441736a03e0100b28a6fe0673cdee5100245c65fcbc8d04923211a2805dbda37ef191cb2cae8c60b18d9b8a09820079371410c89c81a60980032c738dfcba81105cda804804,
  0x7b46fde30094720100fe5fcbc8d33cdee4640594428aae8c62e28d9bb4098750becc99af3864dc8c521c1b91780e3427388af26e04fad005f8c1bd2d57dcf6497286728f95de8fd726629c909079e6ec19bbc08044edc28e,
  0x4fd8c1bd28378afb8532d8d7ab55ca3e57a14ecc59f86f8f3c7e1bc73b92cc90333620ae4548e8f68e8e6db88243cc17800066cfdb44e50660000fddcb702191d48691d93ccd8330000441736a7382e04937f032234500bb,
  0x660001339c11adfc0c8b8cbf97b35e702902edc6b910080248a8920023a80b0952eb0183b01105cda80fa8a34f9e6f72884688c8503da37ef191cdef17d99326e46c91929c1bc009c201c45daae81c58c1631b3714179f4,
  0xcd79c0a4391780e3427403bb8cd999df071976c226412498c1bd66cb716ec433516557d2d3df5634218005b2186d7b0e8860000440f8046316ec19913bb8cdaedb3cbe8d41a8db2c3a30c2000067edd9b45f5c58d51a9db2
]
private def chunks0RR_7 : List Nat := [
  0xcc997f2f66bce193723148706e45e038d09d00dc45c5b76ddb165db4f0b218380766d58df71361584b9433947ca3f5c9981a0a27d682d49538c1418ac0000133cdee7382e0492326fe064468a0176f68dfbc64720472fe5e,
  0x898b320b766eb89eeeb7a66e2ddf712e50ca0dca0fd1f435254826000e705c0926fe064468a0176f68dfbc60128e4255f0234c4c8c5b310e31000004cf37b9ce0b81240251937f032234500bb7b46fde32390220baf78be,
  0x82341c15995209883028dd210388b5c8d32e6b65d82b0000100b095738dfc0ce79bdca205c0920120072fe5e22a8c8468a0176f68dfbc647204417664cd79c326e46290e0dc438d722da87517580c1d81302f080218560c4,
  0x7382e04937f032234500bb7b46fde30094736d41562c6ed716d5e2015da788d3d723044db282f000046f782a6c78801500004c0440f80402ca28d3895738dfc0ce79bdca20048b8cbf9791a0920022818c0d6bf15f04e1b1,
  0xae80ff0c9e02b4341504b8910820fa4288a5318b7a8eb500bc000260576adce0b8124dfc0c88d1402eded1bf78c0251cdb502207c0201651597f2f234b760ab1635105e21d603d7d3d8670e2635695e8150000576ec08826,
  0xc9b918a43da37ee0de338804c24804a390576d40881f0080594523405c0a9a0d7c581881633ee25ce507eb93314f65c9090758e45e038d09cf3c5f2867cadd0d8d07208738cadab0024544a8f53070203587dcf37b919288,
  0xbb60c813000012011ce0b8cbf9780881f4699e6f7092464dfc0c88d1402eded1bf78c8e417016510a281302bb6b6ac1503f683866ba57c581814178c31bb87088b286a376c0b000738dfc5c6641402340ce5fcbd9af380bb,
  0x59ce0b812597f2f004012454f000123e7ba1480d02207d1a37f032234500bb7b46fde36204ecfb8133182118146e826000059ce0b8124dfc0c88d1402eded1bf78c0251c81105c07ef7804cf37b83e5ab682ca003df0,
  0x6fe064468a0176f68dfbc60128e6d565fcbc0108a9e00020588f9ee8520441726dcf37b919664cd79c326e46290e0dc438d722099b50760802185604a088087166416a2dd713ddd6f4cdc5bbee25ca19ca0fd1f435254821,
  0x7b46fde3239bdf99335e70c9b918a4391780e3427403710086ba34163176abc87cb8b6c9a89b8578b403b0460661b7165dba092d718278590c1cd3b7a5ab58e200377dcf656c9c638e4baa439d72824010800c38e705c092,
  0x9d00dc45c5285368b4d34340006148460da270085aa01a07d1a1631b237c72c781bb100589c4a3713020826000059ce0b812597f2f004012454f000123e7ba1480dd2046b0e01105c9b40fa34cf37b91937f032234500bb,
  0x71a13a01b0723e010049153dc7825aabc5915a02561c472daae2b0bc60098660ca04c0030e39c170249bf81911a2805dbda37ef1804a39b64ca00882e6d576b2fe5e0084540b11f3dc7825aabc4db5a335e70290e45e038d,
  0x124dfc0c88d1402eded1bf78c0251cdaa02d97f2f00422a7800091f3dd0a406e79bdda408d021510a6dddcb504d8813b2c67dc0840039c6fe064468a0176f68dfbc617024808defbbc9e01765fcbc05936e6bce0521c8bc0,
  0xcbf97b35e70290e45e008d176e34270a078afbb5e826000059ce0b812597f2f004012454f000123e7ba1480d6fe064468a0176f68dfbc64739af38148722f01c684eb540870c91a2301d8076204ecf15f76bd042001ce0b8,
  0x728e1df2e201fa7e562b6a726629c94c14776a70d8e49656a154b221b04029a5c40481b508a198c8090000be738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e34273bc7c8099433e577a6ec13000738dfc0c8b8,
  0x54d2fc801980db878108007382e32fe5e02c47c0200922a7b8f001103e24800c2901adfc0ce6bce0521c882601c4608d619186085454b5138264172a3c38234500bb7b46fde3239b542fb3264dc8ce0dc438d25ca193b01b,
  0x339af3814872209807118235864468a0176f68dfbc64720440f8becc993723648c94e0de038d09c201c40c3b540870e28a1326b0084b5138091e2bee14cb61633947caf40c59f86f8f3c7e1bc724e764be4b54f7da5996d,
  0x96aa22bcd7437058c6cd04c9f394e44976960ac0001105cda810816578a5c6102a0000441736a042e705c65fcbc0588f9ee0080248a9e003ea2951cb5184a5c1200002ce705c092cbf9780200922a7800091f3dd0a406b7f,
  0x78ae70503ee6fe0645c65fcbd9af38148722f00468bb71a138130be7b4b61e83e53f0f3cde0807119373264637ee0c53394316df07e0210080248a9e01240040b11f3dd0a40701105c9b40fa34cf37b91936a1d4cb01202a,
  0x3c00048f9ee852034071182340440fa34bdc8c9e323905d7bd3a82bc40b1a5aa885140bc3e183683502ba21142001e61d5cc585fc0380002207c0228a738dfc0ce79bdca201080917197f2f2341248c85031861f5d017800,
  0x464a214502fb6b7099633cae80ac0039c1719905008d6fe0672fe5ecd79c05de4dc8d92325148722e34403887b46fdc1bee14ce50c5b7c1f8f15e004e04c2f96c3d07ca7e1e79bc73b92dc9004cf2085d9e0a02c24804915,
  0x5686c015cb50556d704318056001ce0b8cbf9780200922a7804900102c47cf74296fe06735e70290e441300e01a4608d61911a2805dbda37ef191cdaa4c79e410bb3c14ad1e038d09d00d7d1b0c0c046f7b4ec5807d1a5ee,
  0x480a9c9bcf96a6294402f9821e6ba5c551cb5019db800e00002679042ecf050167382e04965fcbc0248a9e000247cf742901adfc0ce6bce0521c882601c4608d61911a2805dbda37ef191c81103ef01c684e8076a931afa,
  0x980881f0099e6f70be7382e3320a011adfc0ce5fcbd9af380bbc9b919ed1bf78c521c1b91780e34273881240b804a394647808a801468059369ee23f0a40680e0420ac0392e50c9d80db9470ef97100fd3f2dab2c32c,
  0x11a2805dbda6fe065468096cc0133cdee511a2f1abb3c15864e181f17197f2f66bce0521c8bc071a13a01892630c3efc5d36a21170e23f5f4ad0d800d00001f45e190237bc02679c6aecf0538ad21902f71c3b8579587809,
  0x9d00d7d09237ef1931b8ad209cb0a80e00001f45b8ac33a4008a2c0a0e71bf81911a2805dbda37ef185c65fcbd9af38148722f01c684e806249468096cc036dadab4e4c0d60351c3898d7d2b4ace034000070a00451639c,
  0x1240398c30fbf174da8e1c4c6be95a1b00080000680902201d1668bb576d5a880ec380380000d00ee71bf81911a2805dbda37ef185c09247264c0680000fa2f0cb9c11a2805dbda6fe0655a0b8cbf97b35e70290e45e038d,
  0x6ec142d3b626457bc175bdb70d394a679bdd905abb7ac6001c0001100e1411600d012011b300400003404804cf201f45811c6aecf05619bdc70d1601f738dfc0c88d1402eded1bf78c2e32fe5ecd79c0a4391780e3427403,
  0x614c196fa2640c8a2a601c000011bfbce06a071fabf77567d80d8000084a33566917050c1c3a1144f31d03cb17e0580067d3bea10a797b30631c770f58e0044000c0bd8d5c07000cf37b98785e01a002f7e2c69c02400366,
  0x6d57b6ed3256277c010800c3201c04b620a0dcf07e1bc20072d30070000273e9476c4a0828679bdcc9406811bd8d5f186226da0700001c032058088110019f5bfbd379cb7d8330a038ead67a8c58f6540e0006fef4f3ebce,
  0xbded381302ecb0092f6b2500e002d300dcf3796f71c304c00003e19cfa51c10e79bdcc9412050be4a0806b736318b5fede5bb583da03556a78f5b75d2c20d5ef532f0420032c36abe176998313b4e09000007c3369ad6658,
  0x126fa0fd83b0000100cb7f3be0e1e9bce076c096f82b77e069fa1f64e28e1d5abf51957c17800032dfc1c3a13be284df2ca74aea45302b0000100c9285099a85c6690320033e82e054002f75edc53961c802100186403821,
  0x7400e1d08bf098a14360fd06aeaddca063f4684b663a2a0ee31dc287caf750de9c0820000237f79c0d5fa81b22406c0000405e059bfbd379cb7d811f64e28e1d5abf51957c2000002cdfc1c3bf142e540db91098289d03a1,
  0x824a98696cb876cddc63b7cad61b48917bba72a55f6437344bcda8beac742300002cdfc513a0070e85df8bf77ce447e83b762f44951a17f41140028c57e0bc0b37f7a6f396fb0244481a910440000102b8166fe285ca8a2,
  0x7422f4533a50940002bb236ee059bfbab7720e1d08a27403f47a0cd3438edc38810f507425000008d5403e1905e059bf8387a6e85e70a2604b7dd00407e806dc8bdf034a15df8a10982fdcabbe08a889031fa088e16a43b9,
  0x7400e1d086d0ec2fc7e81608a0edf6bb17a228c5e37b3120ec003e7174069fa076000289d0016070e8450bd211c24df086d0000e1d086c0320addf81a7e9910fb0bac8d91c71e497c0e58b604e0001280c8366feeadff838,
  0x2c000020356fef380dbf57e8eacfb01b00001191b770ae12850384070e8427016144f39d03f51fa3d06683b3ec2f5ef8763f42fdc2bbe2558edc38810f507422800070e84513a01fa1b43b0bf77c0ec0d2867460ec000a2,
  0xa17c8068266e6c62e9b4ec1f8b70db606818040680072169ae4e586d4086ed3256277c043000036e444000006a0e1d087d0000d5e987c0000d41c0380000580d81b0000581abce0f20000b37f06a0000b0350320000b019,
  0xc3784013000c33699b10096ec7dedeb2304c0004061901ae42d3086cb0da810e3228f9bdabe4169d8b5aa845b5c03400619cf37b99280d055961b5398be1768a3b306279bdabe4169d8b5bb846cd803400619cf37b992807,
  0x6c57bedfb4e00e00006807c339e6f7325038d881501f012e61b53186a2c3ef65d36af8c1af349c0201c0000dc32141b9b66c1e0730de100380000d83502c1f44000d00f8642703b3ec2f5ef87604c104220506e6d9b0781c,
  0xbb9071602a6d57680e3166536a1998260001f4400811fb771badddc4efc5bd0fa0fd0880e00000fa2c8d69001b7bf4f34e7aee2c0680000fa2c8d690d23a4c1536a6c47b410dda64a092f86956600340061901a09803da6,
  0x7402f4222853f43f43b3b9c74685f2bb85acf3c133666ec9e9840412316cd9682600001142b22479610208000700583e8351000100d807d17a79ebe2b05e0ec203df3f4e14513a01fa7f4223b93438ec48910700e1ef6dde,
  0x1000d40daf9d16c096f82f0768191121aa8a2180002600fa79ebdef6ccdd889ddccc1951a8df4b4ecf19db22ba4ccd955a808c0003e01b0fa0641a8381000580207900fa79ebdedd1646b1662bbbcb7c178406202881dbdf,
  0xa9b55da0497c19409000011813007d3cf5ef780dd160ab0ee54bbacac125f064e2340002600fa79eb81fbde03745846bb621d8c086c3b7ff2a36167244eeeb68656c9ed45d364443ad384600176ede43c10e0003c87c,
  0x6456f5a9b75b51775958927e8f7c0d28577e2842602b74ae545103b1fa2fd1121a3f47f5df3852558edd48912205f5c05597ba28de7bd861a83913be585ab10add2a772acc1300002c0103c87c5f3a2cfb262756acc87892,
  0x3a44153a00f230481374319f81a91498485c1a8000790f80e00d835100249fa01a77e0ac1da1ad168897cb0257eace950460001f01c07d0080d44001b0f205803e8b6057bf4f3d7bda0983c04611abe44309010e175885c9,
  0x144285d28bf77c724394470df8b43d0129f42800000403206d3a00f8cc234000790f81f40b01b06a0100c838100069df82b0767e850ba51442fddf3852558edd48fd3fa24488380146f60263ddd16889cab0205446a854ef,
  0xb9206942a3c644efc5084c056e95ca8a20763f45fa224347e8febbe70a4ab1dba970e245ee91070028de7bd861baf10754531c119dc95b0d4754d89d9a546b677266018236c13738cc2808c00c0000583e8351000e1df82b,
  0x11a0000201b02c1f44003806afd00d3bf05628850ba517eef9ef83b3f4e149563b70f948154ef3aa7645006a0000e03e8351001e43e0160080640d807d16099b1021054da8a3e6f3dac088d2f910c2404905d620fd3293df,
  0xcde1caed05c01ef7dfa01a77e0ac1d9fa142e94510bf77ce149563b7523f4fe891220e0051bcf61af60263dd72aa1729021604092d3b1065683991313478b84350ff31c706a2af4272b8e5f9732b30b8d01f5893466c2b78,
  0x77ce149563b7523f4fe891220e0051bcf098f75c3b9550b948155b3d78c891e06aaff2747f98e2743265fd4a2e65c8acc3a0de1c3168700001f40b03806a2000c8040f21f00d80d00fa2c8d00cc3ad842c02a6d4099b1147,
  0x8110ac46070001a2c1549c1383a6971a990504ce90ac0002001c01606a1f00d3bf142e574582aa8a4e97a2f08504587fcef3aa764e4d151400003e81607006c1a8800f21f0020720eaf7dfa01a77e0ac1d9fa142e94510bf,
  0x142e94510bf77ce149563b7523f4fe891220e0051bcf61af95ec00d019875c386e102131ee8e772b94803e8b234d842c02a6d4099b15da04251f379ed60403c2e07211a99438057620fb103df06262805441a15845a1416a,
  0x74a3f4fe8a217eef89563b122442171a0893465ac8ac00006c1a88002c0ac1d8a172a03403e8b2340330eb610b1726d98442ecee45000010015d03c5011a0000b0380360d4020191001e43e07d7bea15fa01a77e0ac1d9fa,
  0xd16469b0858054da813362bb4084a3e6f3dac0a285450021489d2f4862424b99592413bce08a0644c4ed449dbe032595a0e5c75285607b02b906c2b556df89c5000002c1f41c0351000100dbdf7e8069df82b0767e9c28a1,
  0x40c788c75c96456049d431212482778700001f40b0380360d4020790f8201efbf4034efc1583b3f4285d28a217eef9c292ac76ea47e9fd122441c00a379e131ee80d019875c386e7b01c046ebc8cc995868e772aa1729007,
  0x8623a0749732e5200500000fa0581c03510006c3c87c008f7dfa01a77e0ac1d9fa142e94510bf77ce149563b7523f4fe891220e0051bcf61af600680cc3ae1c3704c7bae5542e5200fa2c8d3610b0c08384664ca2375e0a0,
  0x70a4ab1dba970e245ee8810dc441c00a379ef60383736609d2d45f06441758820eb93af103044a8aee49c95b1401be5f9161fe1a83500006a0583e82a28f9bc391732e50ba1d08c4521be40641c5a3d03780006a05815426,
  0x136ae9cb3ebd7972543268a96c89f50830742960d49d0041bc000380fa0d40d8041001e40b07c01a01f4591a019875b0858054da813362bb4084a3e6f3dac09fa6527be069df8a10980add2b951440ec7e8bf1ce7e8febbe,
  0x75601f4584001a0330eb6104c0a88e1392d459cb890f72eec55789b5563f47d92c7d40e96bbe90e17242b8c82a106a6d2920e40003c80461ac8970a3cb021c0000160702003c87c0fa0100c82b77e0681b30d252239b0cbd,
  0x62152e8608331cf35e11de782a151e3ea93a2944d80002c06c1a8040f21f0401f6076eac03e8b2384e43910f0501c8000800df2f41406f0000e00d8040f21f01a8160322003e9f60760ac5d644c8d91f24b8e7c0efc0d036,
  0xb00a9b50266c576810947cde7b58100b05043e5eaf45e02bc849722ec26ee4857620fb0645c72a169433b5580f8b47780b00006c1a8800f20581c0040fa7d81d82b174efc0d036c8991b23e4971cc349488e644c4d70df0,
  0x6d4099b15da0427b58102815e268878280000580d8351001f4fb03b0562eb22646c8f925f0396137724140000700580d8350081e43e0800fa1a8391f60760ac5d644c8d91f24b8e7c0efc03e8b756afc2000d2340330eb61,
  0x57e0348d00cc3ad842c3022125d8142687d62996c2ba740faa9528515efa5cb1bcd7952e863c131c0a0000160360d44007d0081e43e06ac887d81d82b17591806807d164680661d6c216323e497c05d88480b0e4eac2002a,
  0x6a20006807d164680661d6c21618106ac887d8203ab076afc158bac8d91f24be071c1c8058288621bc3a80b0000580d8350082003e8790f80e00586a0e47d81d82b174efc0d036c8991b23e4971cc349488e7c001f45bab,
  0xda0004005d2b68261706a0000d43e880070e947e82b06cefdfc8670000581a8800fa01f4582a6d4099b1147cde6103ddda0427b45e86d72c3d817dc96277c02e8d12b702c200006d7a6b20e2d6aa0a0000790f806c3e816,
  0x800000d8350320e03e81610001003e8b054da81336228f9bc3da171120840680cc3a469b0858051768f6984080e947e8670761d8d09f60998e85fe3b7beea5eea853f4f974e06abe0c4d9806db660a0000800ae81ca86b5,
  0x66092418012a5d5d94483a0001f43c80410006c3e03502c0ecfb3df3f4f3d868a27403f4fe9107002f43b0bf77ca15fa01a28f9bf2087bbb57275e3226268f2f805d4131722f8300255bd44b0ea70dd47866cb086149f480,
  0x5ae295dc84000006c1a8160321f4400040160340661d43a01f4582a6d4099b1147cde085aae410f68550bdda3dab616b0a2076ee5dbba03ec2f4222bf0743f5fa3df0ecdf00d6433f42fcc4bbe70e1002bb1040f7c22ab13,
  0x50a4a9f28917ac441e7b801460e80003502c1f45e88e7c22680001606aec9d50bd0ce1000008006a06c3e80b01a0330ea1d074f45d48400de0edf086711c0e8000041007d8fd3df0de0000d8351001f40b38528c625e78bc,
  0x1fa29b21a850ece165f1fdc744404fbe57012034e0f00d41b6f1dc06260a00003502c0e040395143919dfe44034fd04d8000fa0101a88002c06c0580d0198742021d074269d28670ec3f45103b17e7f4fb06f77cf45efb85,
  0x1fa0ecd086fc76ea5ec0a3140003436880e400065e850d40000207d0322001c01b06a0584d80704c02d0ae8b05485c0680cc3ada9b15da04251f37b55c821ec1d02830859cb88729ab0c9cbe3b752e1c48bf47be2f437830,
  0xe42b82021d4122683383b7721bc2245db92c4c5700010026c1a85d0f05f0adc2d4122b0338a074a2b80007d0700d4400160360ec7e9fd3422831d8916f6e00880a00002004d87d2b61745c8d11580003e81b06a0e040016,
  0x3081b83d8af05e19c7b5c7b92c4ef805d2b63460580b0001f41a816070200513a01fa280d0a1d70e2bc0008006a0580d80704c8540680cc3ba2c1536a6c576810947cdf8b713e816bda0f208780d4d65bc024cd9a282eb10,
  0x34fd1f1e44c8f925f038e61a4a44720c051905aae2d1de1e05617c7aa68aaa8070002004d87d0f63dae3984b92c4ef805d2b6346058280002004d87d01a0330e807d160a9b50266c576810947cde7b4058ae6aa0e814641,
  0xc5ad88130000fa2004d8ef0f05f20380d0001f03c8045dca95295660180003e0b62821260400b0001f03c89b1001f40b03806a06c03e8b2340a9b500d04c51db11edcde086ed00cc3ad842c00b4408881d82b06c0bc33bbf,
  0x28f8af163d7cb0ddb4f5bdc38c8cfb8490000a9b55efc4ad881d0000f21f01a8160700104007d1360addf81a7e89c4338bd756afc1782a6d4c0803dd9bd8cb2f6df0626cc2e4da70ae1fc641500183318ce0d680c8006dbe,
  0x920003c87c06a0581c0800080addf81a7e89c4338bd756afc17b0200e09824dafb92950230aebde07edfe9e018e09dabd76277c0130000ce0bc1536a28ed88f6821bb59bc140ae0001f44009b05415c645c72a00e806e80,
  0x2a17b5ebb2c3db7c6f7e9e62e0370e62c3ee0980003502c2004d87d04c19c5ebab05e01ed7dc9b54950230496c40842e95b1a2cb7480e6c3a161af8aec058018e0490002004d87d0c45906d40915c002f7dbfd3c2b1ebded,
  0xbba21800080136d27068622c8852160b10002004da290f6612170af0002004da270f05f2168490002004d82abdd7b714bd76587b6f8defd3d872d785740e5418bdd43ef8b0178001001f44d82a00e0bc3382609215d880c8
]
private def chunks0RR_8 : List Nat := [
  0x40cd6d2a05816e0002c6900b00001c01613606c3e835100098513a014024c1d9f67e990c0382f41c56d8805d0dee147e9fd3422448838070e0a9b55ef03e126dfe41c58c6057e306f42c701086c38d472c5da0399b305b75,
  0x68086ccc1840008599e85a2f80007caa9330a08bb0001f47ee0b1a90845c800008a1403e902301630a3734e8d7ed83224796085c0001001f4025ba6ef9b07a007b54da4fb3df50a3f5bc0cbb869e59123c944326a55a9,
  0xed8e8fb3df50af956b3cf70a7f448910700e1c408bf77cfd321a22054da98100705e1758815b41daf2d532d10c51db11edbb59bc57dba0938b5bbb691e81e85b8b84a881aa50b917c30a4d88c13e2da920955220820e82f,
  0x220e01c388117e2304f8b6a4e2187d0f8bb232ee1b774f215d039508436269994012901c430000fa20049b871023f7180bb15e452ecb7710c000020190700580d89b0f21f4400350f80981d86f144e80500931fa685d48bd,
  0x92ddef79141282f86149b10c00015641bbc2bca383ad002dc0000406a0583e5da50b773360be6f126c6590d4f3202c493e1280000b0350360e00c8790081f03e8801369259b313126ea47ee3a50af956b3cf344e14fe891,
  0xbde12720e2c15edd7180fa6f41fa138860000641c0160fa06c400790f80101a82f04c0ec378a2740280498fd342ea45e876c747d9efa857cab59e7b853fa2448838070e2045fbbe7e990c1536acb176af81a266c924430b7,
  0xcb07b71803ad3da80240711f586751065d49a97530601282e25cd262c22a6164091100e80021042d1845c00002c0d4d50988ef2548689400006c1c01606a1f440026144e807e9a114024dc38810767d9fa643054da843362,
  0x3da212f7e2c4f23c280c0a2181200003802c0d44001b0fa0bc1303b0dee14513a01fa7f4500933422448838070eea4fb3f4c868881503a10c3d0780b7c587b41d0001001e40c87d1361f01536a0f40c3208b715fa65ebb2c,
  0x1361e43e026144f35d00a01260ecfb3f4c860e8c91e405e1bc7e9a17522f43b63a7bea15f2ad679ee14fe891220e005fbbe0340a9b56410917c2ef1476c59beed06d0f6610d131366d0eae013e2465f6c48480000e04d82a,
  0xd40b0790f806dc3ba99002304f8b675e1975e5c9a9f4907c820886194000801361f42b95080f31c668650000100c8790f81f5bba0050a9e5a8589c3a50178a08a8a0f75e13280e2a0300000080641c0160361f41a880,
  0xae542e345641e2de5f93aaad515772de198180002154118645b8000f21f1003cf055af2d55c96d352843020a5caf15dd31b2abdaa2a1541186443000036201003cf05514e2187534e4629711a578aef0cd95410bdaa2886,
  0x6a1f44009b0361f03c82fbe0098513a01e8ddc500930767d9fa643400790378fd342ea45e876c74f7d42be55acf3dc29fd1224405fbbe70e8881536a60401db11a6048240d131366ccc336060196de0c286527c42cb9086,
  0x1080001a87d1360e8130a27400a8240f40c07b4425ef8145f0240000700580d8350fa200130a27403d1bb82f0761bdc28fd3fa280499a1122441c03871020a9b55f0228182ee336bd97ac7d37a0fd09c300000080641c016,
  0x50af956b3cf70a7f4489107002fddf3877e990c0d3cd054da81d1e43241203d01206190680d7610851db11ed21667b37ddabe01b5149846277025f0f013f2001d0000f21f01536abdf77b1619f6599604a30811827c5b52b,
  0x92a4342384700006c3e83510026c17826144e80500930767d9fa643054da8a3b623da42ccf66fbb57c036a29308c4ee4cc340c120000040321f40d88007026c1a81605e0981d86f144e80500931fa685d48bd0ed8e8fb3df,
  0x80640b01b1000e04d87d06a0981d9f67e8464a60a279a4081786f70ae807e9fd14024cd0891220e005e87617eefb1d3df50af95c3ba9c860681536a0f404818641a035d8245efbbd8b08619f658261ba8f0950a7ef58fa,
  0x1023f44208630e61213e301f42dc000040fa0d43c8380f826c0ddef2043f4fe910700a141536ac8377b166582669e5ba8f0611406c490c33e5704208621a504c2449b118c1400980010ca0788c10c0004007b0fd8c042000,
  0x7002051130200f765bb8f40c19b08a0b819770d3c85740f71ac4c2a80eba5078cd151542a53406d37dc3000006a0583e37830b200460b6aa82e00007d1360a9b55ef130ddc7a2272f82def632cbe1770ae0980002004d87d,
  0x1172de400201f531c240000f226c020160700640d8351001f03e82a6d4098513cd7402801d9f67be1bdc2bf403424f218fd17a1db1d1a1122e1c5fbbe752a15f2ad679e0bc1d11908e261b15da3db7c18995c344530fe910,
  0x700640d8801360d40b07d054da8130a279ae805003b3ecf7c37b857e806849e431fa2f43b63a342245c38bf77cea542be55acf3c1783a23211c4c362bb47b6f831328f9bca61020c02102406d45261223dc98650d8dc206,
  0xd796aae4b6940d52a5f8be8ad14e21a153d403cd3e19a5c040cc09c91603c0001b06a2001d9f67e80683782a002082972bc96f5c4fa8be0001e43e09b10021036a2930911f5e5aab93700dc2066d32df5ad4a04018000004,
  0x6463360d00f0000e00b07d1000d43c87c0360100c826144e80500931fa6844882a6d4d8aed03b17a1d85fbbe3ecf7d3c8cb0dee1417dd96ef9b0c29edbe0cc189947cdeea71d2857cab59e79fd220e1dfa643444f3581007,
  0x1e3d2108ce01e0001c01606a2000d87d054da9b15da04c289d003b17a1d85fbbe3ecf7d3c8cb05e092ecb77cd8d60500931fa6844886f70a615bc1edbe0c4ca3e6f70e205fa64344403c2ba078ad2fd0ae194310ae63869,
  0x5e0981d86f144e80500931fa685d48bd0ed8e8fb3df50af956b3cf70a7f448910700e1c408bf77cfd32181a444f341536a60401c1d1022984642389828ed88f6e6fbb4092f81a22ae5718984827c42cb94f24f2182ecb77,
  0x16e17000038a02644809c1355108d01b821b2e82e0000fa26dbb8f444e5f05b8480001f41a88003206c17826144e80500930767d9fa6430de8899605cbe0c4d9845340c81ee483a0000100c83802c06c1a8801361e43e07d,
  0x1001f4178260761bdc28a27403f4fe8a0126684489107002f43b0bf77ce1dd49f67e990c0d3df79a0a9b500f0061481d5dabd8d8af785c0281e018047bbd5d84a0221f57ac078001377bc42048bbd8b13cb751e01708619f,
  0x101af2d55af0eec62a55d36858c1bd349baf6e2e93140c0000400190f2012f7a8500215c1edaab5ec62e9b396858b3183766109e9bd371693612ebd4aba4c502e0000f2b842084100081903daf08e0001c01606a06c02019,
  0x100b0380321f41a8800f81e40d89b00ec081536a04c0ed111f67e8f7c513a014024c7e8bd0ed8e85f86f342ea542be55acf3c17e4308e1730e3876ccdd98435108314c3006d6338c30137a6316e0fbb230c00003c87c,
  0x360d44000405e0981d86f144e80500931fa685d48bd0ed8e8fb3df50af956b3cf17efd321a22054da981007d32f5d966583dba7b505efc33a8b526a5d4c11c2e098c589e83005c0002004db39c81752e9e902a0c612a098,
  0x298a01ac8afb17875042f6a8a0e8000790f80103e83510006c4ddf070a3f4fe910700a1449b02054d8af7dddbbc44f058d24901e113dd46d0dda2b45522c54498d49624232c122da956e5384a90c00003c87c0320e00b07d,
  0xf806c4d82f0b97c01536a04c289d00fd34228049b8710803c1d86f7522f43b63a3ecf7d42be55acf3dc29fd122441c008117eef9fa643444c08305da048243139a207492589b361f4dea113f1bba51f3786d453ad75e459,
  0xf6aaf8362bde07eeedde226d8db3b7610ec604c5b0198ce59f60413000189b12ba76e46509800006c3e8351000bef8026144e80500930767d9fa643054da903207b92c4eed362bbd0f0300000320e00b0350081f440079,
  0x122441c03a917a1db1d1f67bea15f2ad670e2045fbf4c860691102a6d4c08038840b97c03003a00215c2903db54262ed62dc4ec4d9b3301f4de9b8dc9845529f8820bbb4b8a3abc5779bd14984a603e5d7a273e53e81d000,
  0x1ee14fe891220e005fbbe70efd3219476c59bf16e270f089cbe681d061a9400f86f162f3668a2821ca4045616a2741ed4ea460801e8000f80100b0350362003c8190fa26c1c00f05e0981d86f70a289d00fd3fa280499a1,
  0xb4e0f6f781f2261702b950ba803c005aa73cd8db38cc672cfb0205c0000e0020801361f01a8160361f43c819054da81783abd8cb2f83366260981d9f67be9243006f144e80500931fa685d48bd0ed8e942be55acf3cd15d9,
  0x3ef6f59182600006c1a8800fa26c1536a00e0985103b7407d8503f412790c1780fbdd7b714bd76587b74f5e9bd96bc3680f00006c3e83510026c17826144e80500930767d9fa643054da80380f075766f632cbe018189b30,
  0x18702e5af0b80003e880bde3f42ba0704d8b2de07844e0bd91455c616b44637a6bf07ad70c90b80001a89b1002885203607a0001a8161362003e8407d0269f08673ed90dfa03a0002003c07b0ae81d14a278aa0bc00376,
  0xb97b233b17be2260000801022102e05c0001f44d8160360d44007900803c2003d740fa04d0670767d9efa850de1d85fbd170a3f4febbe25424488380146f3d86be5772afc22222074d99bb3084f56f420a93b934b903860,
  0x8c468155f0048cd9985dcd2a461bbddd64f87748e930c00003e89b02c0d44001b01e1001eba07d02683383b0dee147e9fd0ec2fddf1f67be4a848910700e1ddc8440740a9b5007bb4183165bc10ec89ebdbdd3cdded7dbe,
  0xce0ec3787617ef45c28fd3faef8fb3df25424488380146f3d86a8577211181007130cb2f6e32234181886bcb5572596b22478461b9a74b041800009b02c06c1a880130cb00784007ae81f409a0ce0eddc844c5621c30632,
  0x6c5768109ed01e1001eba07d02683383b0de1d85fbd170a3f4febbe3ecf7c95091220e0051bcf61aa15dc84460401f5e5aab92951913134797c1969186e69d2c10980001f44d8160360d4400790f80100784007ae81f409a,
  0x50a4a84891070028de7b0d7ca181b11ed0437684c07f40ec42f8024120c4d9852ed2aa4c4e8cc6337ff06b2014846ad6dae6be03c00118d23a4c520000f81e509aee54b4a44e8000fa26c0b01b06a2003c87c0080a9b5060,
  0x7cb5b04aa9193e08400697d2c03c0000701fa2c2838ac33871b9e90c1fa6348e97d27a58038000f826c3e80406a2000b01b0f201c153026d403c2003d7403f5f403a3fa26833876076ee45f9f64441bc222bf77cf45efb85,
  0x5b0df1f598b4aee5ec78dc26f1e8120000081f41a8160361e44034c641a2c28373c1f86f085a63ec2f437bf47bee943387670a06942a741fa370510bf3faef89563b752245c3910102191c00a31d8f3e56c2561a8d83b82c,
  0x3a4b14337c7d63f555397b3c59856c7a0480001c09b0361e4020800fa1f00b0350a001f45b73c1f86ed8e010420ec3382b77e069fa644c8f925c730461ba630cb8ad21a474980fc38f80b60e306cd32f92854e8fa852839,
  0xd16141b9e0fc3780403db1042091d582400026c3c81b070200020190fa1f00b03500fa2c28373c1f86ed8e010420ec15bbf0340d8123e90cefd322647c92e398230dd31865c5690d23a4c07e1c7c05b071b4cbe4b5d61be5,
  0xce1d9c2b8950a9d07e8a217e7f5df12a4ab8ee568911d8441c00600000103e83806a2000b01b695a2c28373c1f86f083ab3ec2f437bdf74a19c3b38550a9d07e8a27722fcfe9a177d8ed2a891220e00760db95a11000016,
  0xb4d9e6f71c33b401ed8e0104974c2f3305cd7458d8445341801d82b09cefc0d3f448ac32dddc56ccd5edbe306da090000790f80103e8351000580dda6cf37b82f044534d297368b0a0dcf07e1bc217c8fb0bd0de835efba5,
  0x49a2c28373c1fa630cb8ad21a474980fc3969b3cdee38676803dd30bccc1952e6ba21103029a0760ac273bf034fd122b0cb77715aa35cbae1100001b06a0e0400040f81e7458506e783f4c619715a4348e9301f8730de10,
  0xc37842d3679bdc70ced0077560ec1586709cefc7181a7e991323e497c05b03060a76617b1adf028ecbd410906a8b1d8327701cc293eacfad0240005c2bc86984800010026c3e8622c836a0606000006c1a8381000103e079,
  0x7bee943387670aa153a0fd1b82885f9fd77c4ab1de437a2245c39100c8e00518ec7b12b50da558c46550244b20d300a712f81951c5802100006c1c0800fa0581a89b0f81e40268bc32141b9e0fd30e2b48691d2603f0e06c,
  0x7e80687e8ad5b9096bf8770582c2b649c12a2f80007cb1f2b4568980001f04d937236596c78440000101a81610006c4d87c0fa09345e190a0dcf07e98715a4348e9301f8703661bc217cad3044698240fb0bd0de085fa652,
  0xde289d00bd0ec2fcfb3df70aef89563b7a23f4fe891220e0051bcf61ae1dfa64350af344c23517d55c5848b938428ce09514f0c2af82c1300000b01b06a1f04007d0767d9ef86f70a289d00bd0ec2fddf12ac76e1c40bd1,
  0x2d841c8ebb9572260610013c28d628b1a47630c584aa9162646299ca790701682d0001f2abd475b830c0007d0f8f445f0b0aff55d6e0c200026c3e48b938428ce09514f0c2af82c17c000020160360d4400790fa26c3e03b,
  0x2c06c3e8190767d9efa850de289d00bd0ec2fdc2bbe2558ede88fd3fa24488380146f3d86be50a0c11fa643d16dcf07e98c32e2b48691d2603f0e3d843786f080ec70e2053a3cd0438341206cbe56998c862429188224cf,
  0x8f1228850c3001a2ef95a6955270628c30001f40d83510026c0b07c076834513a03ecfd1ef86f70a2f43b0bf77c4ab1de437a23f4fe891220e0051bd84361b08b0013c28d61416c23aee65529a7122600007906a0104009b,
  0xf226ed3679bdc70c1d86f144e805e87617e7d9efb8577c4ab1dbd11fa7f44891070028de79a27e990f45e197b086f0de100a03b1c3bcd715a42f9098186018f4ccf20e4745f09800026f45e19715a42f90c323b33c44195,
  0x476476a3d8d5b8018000801360101c01ad1786f085a6cf37b8e1e19715a42f900617c475204cf1106567f48a3920180007cd177cad357fb1ab705f00002c2001a89b70e244031e999e41c8e8c200c0000b07d0360d44007c,
  0xa0dcf07e98715a4348e9301f8703661bc2169b3cdee3877c85103b79ae80fb0bd0de3f5fa3df0ece14fea854e82fddf12ac7790de8891220e00518ec7b0f3d0db0d6080b6e985e661744220981600188b0013c28d628c28,
  0x700d4400160081f03ce8b0a0dcf07e98c32e2b48691d2603f0e5a6cf37b8e19da00e0900302b0ce139df8bd034eac483f4ba6179952e648aa69865bbb8ad51ae5d700c000020351000583c87d03626c3e021c1a09345e19,
  0x13615ca8207ba8090000790f80e00d835100018063f4034efc1583b44401c1536ab76d880fb0257e274108000f21f00201600c01c1536ab76d880fb023ec9c5d5abf01803000007d16768285f200cd06ddb386cc8b003000,
  0xf09d0125c50661208982d7afa78220000f81f40b0380360d440079008fd00d3bf0560ec378a174a2fdefb85144ef89563b7a23f4fe891220e0051bcf61aa1403007054daaddb6260586404e1c0e76c97da66b200b400080,
  0x146f61c3e4300c01c1536ab76d8af7878049714198482261780007d0360d41c016100010063f4034efc158217720ec378a174a2fdefb85144ef89563b7a23f4fe891220e0051bd870f90c03007054daaddb62bdedcdb362c,
  0x54daaddb62bdb77988325b642600004400c01c1536ab76d888d69e230f5c2f62c716cf1bb5f4226d45a861d1200003e81b06a0e00b080018fd00d3bf056085dc83b0de285d28bf7bee14513be2558ede88fd3fa24488380,
  0xbe8d45bb090c32031fa01a77e0ac10bb90761bc50ba517ef7dc28a277c4ab1dbd11fa7f44891070028dec643444d8ae2dbfb659e50d96c6af7bb183256bcdead8dd7b70c86d9b71bed3458eb492f37d6e8b2613a00003007,
  0x74a2fdefb85144ef89563b7a23f4fe891220e0051bd8c86889b1302130f5f506a2d49a944e95040e09b3cdeec83a9836b19c618187d37a6e36e191d4a98429cb9c7213a0003e81b06a2001c01613601c0302a6d56ec2233c,
  0x74a2fdefb85144ef89563b7a23f4fe891220e0051bd8c860180382a6d56edb15ef6797d1a889d048d3ad90440001e40d88007026c3e87c06a05803806054daadd8446797d1a8b76121864063f4034efc158217720ec378a1,
  0xc339480faee60484d11009c38f3ed92fbaac662d7e79bdc821c3878b8a89cbe0b716a1202f32c1f4d66d4d1e628764e455392a2a45b800b6f7581b89d0001f40d8351000e00b090c32110063f4034efc158217720ec378a1,
  0x6e22dc1980000c0a9b5007b897ad8a0be00026c3c81b02c0e04007d06a1f02200600e0a9b55bb6c57bc063f4034efc158a174a0edef86f70a2885fbbe2558ef21bd11fa7f44891070028dec0217738b01203313b6e2eb890,
  0xb8a12019b7a30f8c26a2290180000d87d02c0d41c08000c01c1536ab76d882262c0bccb2f780c7e8069df82b142e941dbdf0dee14510bf77c4ab1de437a23f4fe891220e0051bd8042ee412033b8a2430c809b5575edc0be,
  0x226fc566c1fa62148c6c430660004005d41d170108000701f41a81b02c2004d80600e0a9b55bb6c57bc063f47be069df8a1056e945103b1fa2fc379fd77ce149563bc86f4448b87220e0051bd8042ee42262c0f00911397c,
  0xb76d8af7e2c0f11a0fb3df50ae0051bcf61af95ec00c522c858a5c9cf37b810833ba6cb087113bb769ed9b686b0331b1e137300cc000800fa06f3cdee00c01c1536ab76d8af7e2c0f0e00408fd018ce5a3e0ac1aecc6e064,
  0xf00be341859a8430be3b90661102f113b7b9e6f73b304382ae9b3906600003806054daaddb68b50d71aa5b20bc00003007054daaddb6265843889ddb6d0c4ad45a76b0110000790081f40d8351002981d86f00c01c1536a,
  0x6d56edb1376226f5d9669ed4186751357d4987352b51c056c98cea6ba0110000350fa2000d89b02d7600302a6d58c1e88a60767d9fa6430dee147e9fd144ef9ef92a122441c00a37b08a5c3bcd0f601ee200cb76d8af7e2c,
  0x1001f40c81b50a3f403806054daadd85740ec8c66c1d9441c51dc530bc0000b01b06a2003ebd114c0ec37b851fa7f4513be3ecf7c95091220e0051bd87e990c0302a6d58c003dbb6c57bc2262c06689c198000180180382a,
  0x6d401ee2630b76d99bb27a1e017838da76423251dca20bc0003e8800087d9efa850de019110fd054da803dc4c616edb15ef3e689f163666ec3c02f071b4e3251dca26422400000700c0a9b55bb6a2d42d961d6ae1c400004,
  0xb76d8af7bd114c2881dbbe3ec88837bf47bee172192a122e1c8808170028dec2290662402f62c0f00bdbb8f48d06161912216f7273cdee042ec1965dcbb6cd8108000fa011428fd6423251dca216e0003e80450a3f40302a,
  0x51ec84a94db09e0003e8ef0661c40000700c0a9b55bb6cc1c6d385e0002004d8782f903c198000701f41a88002c3f4108bf77e069fa1f6174ec44d0bc08062c1080006a0584007d03626c7e9fd00c0a9b56300f601ee200c,
  0x61ac213d23bb080f0980a78100840009b0700d40b0800fa0100d806054dab1807b00f712ddb62bdee81d2b9714413c1e8bd1423d81b184b8e62dd5bbf178068970a57d6f95e82857d26f1c008f70a1c71612d6ec1102f17e,
  0x6d56edb162cc82ddaf75bdcf20f0000380fa0581a8800f20104d87c00c0a9b5007b898c2ddb62bde1ec27821126fa0501840560d8338a677e2f47b5c77fe06838bf47c6faf165bfc88a19bb0440bd91df5321c92b5dc73e9
]
private def chunks0RR_9 : List Nat := [
  0xb8b6edb15ef0780341eba07d01004d0670767d9ef86f70a1d85fbbe254e1c408fd0f015edec1dcf23d2f7113620cb2f60240001f44003501ae94338761401305f893048f740680010026c3e9500ae3200680d0000180382a,
  0x6a6d51ade02b638059008f0001f40b09b1000d40d80600e0a9b55bb6c57bee2021b8a15d9183c0f00342003d740335f403a13481d138670761bc123776ed7622b3176257b2f832c0420000d89b02c0d44007d00e0181536a,
  0xa44256df3ae6d37dda7654c32118478000f21f00d8801360d40b07d00c01c1536a042deae2dbb6c57bc0684007ae81f409a0ceee55f83b4441d81d20760423ede82412a2a29102400001c0302a6d4085bd5c50196edb45a8,
  0xb7ceb84860208d8cb0e5ae658d45d85d68cec9ef88900000180382a6d56edb15ef69d9530c8461200003c87c0362004d83502c1f403007054daaddb62bde0342003d740fa04d067772afc3b0bf0768881d207018c085454a,
  0x1fafa01d1fd13481d138670761d9dc9f64441bc5fabf7bee15e8bbe50a4a84891070028de7b0d7cab4c1232311e2433cdee6217b2f532c66d771bb2cd8ad50ca89a011813649973352108120000180180382a6d56edb15ef,
  0x62ac8f4f0bebd96b81335ec380900000600e0a9b55bb6c4085bd5c50498b2ece410797baf6b23c52f5d9669ebe36b81332bc380840009b0fa010400790360581a80700c0a9b50216f57142bb78b76d8af787801a1001eba0,
  0x7bee148828570028de7d4161aae5f28900000f003007054daaddb62c596cb0e35109a0001267904201c0302a6d56edb162c6ed6e2eb80c62b779963b3ba78298c83c00008403806054daaddb62c58ddadc5d7c576fdebb2c,
  0x10026c3e86c2d8298338e30c02980009b0360d43e8802d85905103b7407d8503f412790d0a21b71e298000161360d43e88000806c3c80657e1883604007ae807ebe80747f44d21443619e3183b0ec204289f64441bdbe3d1,
  0x6d401ee2024cf37bb2080cb76d89ebbb3d3d82b0c84d6bd6c6d489064b74c2680000e0181536ab76d8b163666a369c10b76b717d18d024cf37bb20b716bd75c06349ba4cc6fa8a61202400001606a241d5bb917a19c48000,
  0x692cb2e98980000f012679bdd9041080700c0a9b55bb6c58b1bb5b8baed9ae204d666241a8b2ab4f7d2fab1a09a002d95b16bc2400002100e0181536ab76d8b16376baed980604dc1644ee933bbe8d45a85b109a0000302a,
  0xf71318021b76dd8225b80bcc841e0000420180382a6d56edb162c6ed75edc024cf37bb2083c09ac5190898c617602f0240000f003806054daaddb62c58d9810b76b7013590da76a36c812679bdd9040635ec3b8044c325,
  0xf60180382a6d56edb15ef0481e02003a41c89d14c5c1300001200700c0a9b55bb6a6d52d905e0000901080600e0a9b55bb6c41105f5ebb7182db43d7b51a79a987309a00003007054daaddb62658cdaed8440000181536a,
  0x6d56edb15ef01a1001d02f09a0000302a6d401ee2024042032ddb62078136ebb776d17602f5a8beac859f31dba6cb0875f0b4ec9d946010780004009b0f60180382a6d56edb15ef0481e02e8983085f0adc3a1300004005d,
  0x227775f8b35490da20fca6c0816d28c259523a4268000480840600700c0a9b55bbb880f2e2b23b70da2d43536a98098cb20c1a0f000006054dab1802400f6edb15ef09e1341e098bdd7b714bd780ba781e0000480180382a,
  0xc042600032864f6c42780000826c0b0350362003e82400c01c1536ab76d8af780d0800f5d03e813419c1d86f70a3f4fe9f67be1d85fbbe2542448838070e2054283c0420318cbaec158346e064640d32df679bdcecd885f0,
  0x66d7c0268001360581a88003601c0302a6d571426824b76d8af780d0800f5d03e813419c1d86f07489d038570f0dddb43768ac262d45f5634c8edf679bdcc42f65d165843aeedf409e1340002401801c0302a6d56eda9b54,
  0x6c4009b02c0d43e806054da82682400f6edb15ef01a0f5d03e80802683383b3ecf7c37b850ec2fddf12a70e2104083c1f43f4060ca0f0086ebdb884ec547a5d3226cb0278000420181536a00f71426dd7b70c56f632c,
  0xb76d8af780c078134650780ae0342003d7403f47d3e80747f44d20744e19c3b03b7722fcfb2220deafde8bbe7bee1495285122e1c88084701154519a079ec35f284f6eeda1bb0988ad6a0a8b2311f6fa394932e66a421042,
  0x6ef6f82683c1203f4fe8fa6ecc082003d7d1adde689a8aeea4488670ec14451951772f3e152bf08cc348661905af960c4420129d05a9a93896aa9fd4e020dc5542dca3a0400009b0fa010400790360581a82400c01c1536a,
  0x9e0004001b136e1403806054daaddb6808417ad4362bde0903c0102f90a8a882d0200000b08006a2447d82d00006c1a88002c1e44d8040fa1f14280605401db55bb6c407ef78240f115508a20340e15b40420bd7d6d431a,
  0x701f43c8160360d44002d7bef11de1f6d6e06986bab07610095be506cb5df488f0000d40d88002c1f5c28fd3fa13c1691070001c0302a6d56edb40420bd6a0a8b62bde0903c42a020601ef840d6e040000351000585e189,
  0x200001a81b1360e03e8800f21f0020fd70a13cfe82d22023d4280600e0a9b55bb6c4091bbdbecf37b81e04d1f4ddaf780c1941e01097c98a24c5002b0ceefdef0ef1581c40d30d84174ee894124efc85504449362c47800,
  0x8e524c868100001e40d89b0fa2003e03502ce1403806054daaddb6808417ad40fd09e0b4a8df5634d8812377b7d9e6f704d0782407d3766040402908f080fa04d3b170e19c3b2220a2ee4236190136a9b8d4a98429cb9c72,
  0x840f04802400c0a9b55bb6c57bc060ca7560ec2302b0cf865df8090356ab0e3f46e3912d4e476b3926eb3e01982b0410000fa06c0b03500c01c1536ab76d8812377b7c0f0268fa1fada02105eb50e142782d2a20404118d,
  0x1047d85e86f7e8f7c3387670aa14510bf09eef816e3b220ea721b80146f6113810b6ea0047e9e7af776ede0b49034a548100001082683c00c01c1536ab76d8b0c809b55871b8b59b5223c0001b0702003e89b02c0d40384d,
  0xc38dc5acdf601200003806054daaddb6808417ad4321beac75bb0246ee1341e362bde46b4f0587aed8eeeddbb556cdaf32fbec1600000406a0584007d0363f4fe83c09a3e803806054daaddb76048ddc10b62bdf6fb3cdee,
  0x6c4dddbb009b7d9e6f708217a041d280900006c3e88002c01c0302a6d56edbb0096c4091bbdbecf37b84106f70a1341e0fd0201f827e3b70e0400000700c0a9b55bb6d01082f5f5b50dd82683c6c4c7590db70b186404daa,
  0x752e1f21b8010221051c277b03d05aa272276f996679ba77b99ba0eaa62a4998580200000b22f1281600001600e1342103c1200900302a6d56edb15ef75611b0cc0569d9e70e5ee6a22080800002c0d41200600e0a9b55bb,
  0xc01c1536ab76d8af780c078134653d7659a7ae9dd2c32c75a75aa0e6ccafa8580000d40b01b1001f43e02101375c1200600e0a9b55bb6c57bc0603c09a3283c0103ec2f437bf474a19c3b3851fa3e85f9fd09e0b71d910,
  0x9a3283c11a704630490467e8eac5e86f74a19dc28fd77213c5002dc76e1f2184801800010809b70040065d76297498e82400c01c1536ab76d8af783c09a32ae9842c32d3ad50736657d408000042026dc5d7020c5021024,
  0xb7272eec2296a2c86e8df06291a1a1a0dbaf170290228ab4e0c69b688601c0000700c0a9b55bb6c57bc10824084026eb80cc32041a7044b65871a88060000d40d8161001f403007054daaddb62012160898420497bc0603c,
  0xb8ac3d9129cb86174e5b3441cde2eec5dcd851f45680d021cb418070001f40b0350f22000201b3ecf7d4286f17ae95c28fd09f8edd49fd05a441c00a379ec35f28677b0fd321b876e8d82fada8650da73cdee6e221318627,
  0x7e991323e497c02b2f830fb8adc71807b1ec610388070000d40b07d00c2000de1969d6a9b1e206e9872fc360b518159cb286d2e09c502a80b9e6f70783ec2f437bf474a19dc28fd3fa13c16e3b220ea721b80146f6113807,
  0x8f8ee5c4a9a0180000d8380fa26c0b0351001e43e004614eac1dacf05619ddf81a7e99113ee47c92f81c70acbe068922a9aac8024000060360e00b0351001f44de1969d872fc328b54d8f10405cf37b80383b05619ddf81a,
  0x1fa7f42782dc76441d4e4370028dec22701872db8dc3644c86e08070001f40d87900c0d40b07c0de2f5d2b851fa13f1dba93fa0b488380146f3c76867bac0aae8df03457a99d16561e835b8dc1abb5498a13fbaf350b9987,
  0xbeace1a8b7169776ce5bb3ba38299c807001865a7609bf8ce40480000c1f03c83502c2003e81bc32d3ad5363c40dd1b4b827140aa02e79bdd872fc6056c0ca19cda8beb7f003b5a615759a88093ec2f437a287e8e9433b85,
  0x426a94065ed6217c1945abc30c6189b63c6515b103386d2ff0a3821682030006270219bf41e81042000350726f1a2b360100008354d52501800003009c32d3b0e4057056ab3cb8a6c60ab1037400ed058c5ab0e76eee2b28,
  0x7be99942b600e0c35f2a2859ed6a2ad330d6a4d4646a0480003e89b02c0d44007c0f206c0300701a1001eba07d02683383b0de1d85fbd170a3f4fe9f67beef89502d220e0051bcf7d8ee41d22740e15c04e1969d8703c2ee,
  0x88000035ee6217c1d9e0a673903045d1c40dd2d45f5634110000041001e40d86f79ebecfb3df4ccca1b02850af6d8384566a20901e67961f7baf8310084002db5ad6476b8fbb5028e0841e0000082003c8190def3d7d9f6,
  0x6501082235abacd4423679bdcc42f85ea41aa6817e2e450b3e9d0070016b591dc1b5cd40230001360581a88000c06f0cb4ec397e1b000d0800f5d03e813419c1d86f07489d038570f16eda8dd68ac11314dad647712d7359,
  0xc86e0051bd841c031dc8492b61080007c0f2b7d7cab3519484060001360d40b07d10006c03078c32d3b0e00701a1001eba01fafa01d1fd13481d138670ec0eddc8bf3ec1bddf3d17bee149502d70e44040b80146032fc360,
  0x5b8edd4848220109c05c91461c1e78480002000301bbdb7c02eb10d160a9ab078b6b6edb1b2e6a31ac2400006a1f45604007a239d003a0880001a8800fa06c0b09b0ba7d85e86f434fd1d286770a3f4279fd05b8edd4910,
  0x16e1a97e5476d9515aaa25c2c160000066456f5bbb676c96fafa31b639837043390b0001a6b76b7a134000790f81f41a8800080580d8076497b57cb606517c18804474a19c3b0fd1440ec5f9fd3ec1bddf3df70a4a942a66,
  0x1fa7f41691070028de7b0d7e990dec20e70e2074591a704174153560f051dfc021d02ddc7a279d079b05c8418421a89f8ab170178000790fa1f003b2209ac34242f9d160a9ab5a8a8c160a3bf8043a05bb8f44f3a0f36041,
  0x7bee145107617eef89563b7523f4fe82d220e0051bcf7b086b4591a705af19105865417adeb776a7776d53346c78802c00002c06c1a8800f21f403b24bdac42e4b2209a1103383b0dee94fb3df70a2883b0bf77c4ab1dba9,
  0x77cfd1efb852540b71dba922190dc00a37b083a2e8580856d6ddb6369addb09620226d942c00000c01d925ed621a2c153560b16eda6b7609a44f2b8580001f40b01b06a2003c87c00c01d925ed621724220670761bdd29f6,
  0xa82880388178aa05c0007c95362c5b0710016a2fab1a0d600003382b6ad8db3e130d400003310b6ad8d9a6200bc0001a8161001f40d80609001d925edd160a9ab11a0f17c18805d088e09d28670ec3f45103b17e7f4fb06f,
  0x772acc0b83b0de05c0003500c0584001b0081f43c87c13419c3b3a01fa7f42bb24d160a9ab5bb69b7759b5dc6a8dd9c2c566256d2e232f09f15efa02d763addd4851220869efbbe700a15248a37e2f3d86bec7ca1ad6236f,
  0x6a634b365d86f4de2e187100001db1bf30e20019cb3ebfc1a80009b1000d40d8160800f5d03e813419c1dbb943403006000136058400350361619b04800ec934582a6ac4683c5bb69b771bbb540d40342003d740fa04d067,
  0x4715783f00006a2000b18b1781c80003502c0e0400040360183e8fd3fa12189807018036d868b234e0ad3b366497b4338761440ecd08bf3ec1bc2102d77cf7dc2c01220a1524b187001c70433975d836fe8dc698956ff4a6,
  0x79f4b586be5526134478826c7881b4b2f043774a38170001f03caee426a969408f00001803e8b0558218cbaec1a08590147b7c2080003500e1f9d28710e20003e07906a0581c080008b7d7c8bd142eaddfab3518069fa262,
  0x6a0342003d40ee801d0480001f04d83502c1f4400040361e4030076497b57ce8b054d583c0480b005d89da70e37242b87f01a1001eba01fafa0fe89a0ce1d81dbb917e7d837a1a566ef9e8bdf70b1594292a05a441c00a3,
  0x3faef89502d220e019168b054ddc7a2796ab6f4208b7a16fe09f9d03a50b67c90202b11c410000f21f003007566869922f9d160a9ab02128e07c8988f6a78203507100001803b24d160a9ab363c40cd1b4ddd04251c2c000,
  0xfa2c8d017090e09925ed5f21e2e4b136457c02e84473ee94338761fa2881d84c17e7f4fb06f406789df3f47bee162e92a09a0b71dba9220f75c018e146f61e7ebc0b16a84107177256c2484c0000d40d8790fa26d868fd,
  0x7a89dd003a09a00003382b6ad8f101186d2dc889e136a81300000600ec934582a6ac4680b848704132dadbb6c6d37101186d2dc889e136a805c0008006a06c0b8070981f9030670761300007d06a0104001b0f21f00b09b,
  0x74a05c0004d0b02811388200001d9201709a034265ed0897c03f313b921c40068b054d588d5bb69a130260000fa0e04009b1fa1cb258581400ac33bbfc9206b23bf4c88160000161001f449eb7134fd033e430b00001a840,
  0x1971747c2806f1617361410d5202e88b50bf54c2f80000c0340bdf8b577b424c01be0e783880002c1f40d83510026c1d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa6430ba56d070490920001a8170e2e7c33882,
  0x2c1f44003b0de289d00fd70a13f1dba93fa0b488380146f3d86b8717a1d85fbbe3ecf7d42bcd10405c03e8b235631b1e1869d875b0e54bf16ac1507801a5f35e071d32f5d7320d61ed05cf69eb9251e3a322478c7313821,
  0x70a13f1db870dc20473bcd104d872a078626e782b8488ac242df1478e8084108001001f42b8fd6463360d09000006f4582abe117595ddd28f1d0108710001f03ce995cc8354d2ee426a969286a0000184d87900806c3e035,
  0xde289d00fd70a13f1dba93fa0b488380146f60fb3f4c86f3441007d1646ac6363c30d3b0ee54b560a83c3410437c02ea0e0e20840001606a1f40308003605ed5df863001f4582a68246ac6363c30d3b0e8a27403f41d86f,
  0x73401c005edbe01102f800d33006f68440420000308006a06c0b01700fa2c8d58c6c7861a761dca97e2d583b0beee4355ed0438243fc01672caf065d8b98c71a235eb8601c0007d02c06c1a80610005efc03b0beee4355ed,
  0xc8f925c730d06d626b1a8659cfac1080006a0581c0800f81e40202b77e069fa06717aead63b064ef58c0b8000f81e40203502c26c3e8800700180bdabbf001c1586777e2f40d3ab7e991323e497c003410b9e0beb994d245,
  0x2e19c5ebab056efc0d3f4cfac301b3e30267c5263d5cdd58892aa3ac817c0003810026c3e81606a1e4338bd056efc0d3f4c8991f24b8e61a0d810a7c7d6b61675990420001c0801361f40b0350f219c5e82b77e069fa644,
  0x80d40b07c0f2c3c03def5cc19c5ebab5340addf81a7e89140be2d7350d2fc67d6196bee4c046456b5953530422d09f2e90be1c64066e11827ccf3c91220003e10d28249679d64322a8dcd8710001e41c0350082003e016,
  0xe20000303800826c3e88006a0583e07900f7bd7306717aead4d02b77e069fa24502f8b5bbb9a869866fc67d61991323e497c0c3c488572a01386461c6c16b58b0211684f974dc80e32033708c13e679e48710000181c080,
  0x27c05c338bd756c32f6836c8991f24b8e61a4a5f048013e2da93d6410a93c63562324a85e6bc234a778adbc1be0a159b3ea9502944880006a0581c0800081f03c82b77e069fa06717aeac03defcfab994d24561805c38dbb,
  0x7e99f5866250e37b41b644c8f925c730d2522d09f2e90be2473714124b5904faa394ee6c4285f0000e04007c1680addf81a7e99f4cf091282496b2170122000400350700583c87c1360103e82b77e069fa67d168678a22e9,
  0x10026c3e8060e37b4338bd056efc0d3f4c8991f24be075601ef7e7d61805dcd5bbc5b7e1bb85f042c599b32ab517c19905d2b6347040ae681834108001361f43c8381000d4020160f801ef7817c5addc338bd7560addf81a,
  0xce2f415bbf034fd322647c92e3986bab06ca15433e97d6b5d675991220001c0801361f40b0350081e43e233bda19c5e82b77e069fa644c8f925c730d06cc599b24abe0fa9882d8d78faec227c0be0001c01606a0103c87c,
  0x3ba244000381360640b0350081e43e07d100016f686717a0addf81a7e991323e4971cc35f03ab06c8cc2f8917d42941cad85ae1c9f5be972e9f020a491e97c1886bcb92a3068d608420c4488000702004d87d02c0d43c804,
  0x1360e00c87c0f20101a8160fa20002ded0ce0addf81a06c2f5fa644c8f925c730d252f81d5807bdf9f716891b76c2967a7db300c56709e368fac972864f8e5c16bb17d4ef6c8cf51fa0e486bdb10a79a10c1520664a713cd,
  0xbda19c5ebab00f7bc48b3858f7e1a6e191297c18832555b872d535165b75b1035a6e2618488000702004d87d02c0d43c8040ce2f415bbf034fd322647c92e3986bab06ccd924d997d2b5c4a00000cc42dab2d6d388049000,
  0x6e2d5f180a10000e04009b0fa0581a8040f21f0338bd056efc0d3f4c8991f24b8e7568cf5e290ac0260000060081e43e007bded370cac762119d92aadc396a99432dbad881ad371b8a8cf5e28cac02500003502c01810871,
  0x421c6f686717a0addf81a7e991323e4971ceac1b007bdf9f448b77c5ace1bb2c74ef7e1a6b54c32252f8328493871f484e1302b05a8910000185adb516a00003367b517d450db4c0ec745a8000f81e5852cfb302b0005c5,
  0xabd5fd89a904d27baf83e9488a16a5bea10629651083000200020190fa0d40d8160f226c1c07cbdac35df81a64ad5ef865049370df4ad77ca0749628605adf1f58fd7406f1c03c11ef4404a00007026c3e81600c01040035,
  0xb54da71036b65b7c32839eb617e1940830000e04009b02c0d43c87c00c0103e86717a0addf81a7e991323e4971c01ef7b06b77af316b77cd88cf3e9471802d01b30d252239f03ab6aa2530ce1dd16be43f2b34c4bf2e4e57,
  0x60d8b5bb871bda19c5e82b77e069fa644c8f925f067d106d071edf86ad8644a3256af7c19b5d76f370d89db5748da5a0607106000035edb55871b4b28c417c1968940001e43e00600f7bd8362d6ee1c6f6e7d28e302dd883,
  0x7ca074962866f9381f58fd7406f1e0902158302e380ba34434e73db901450428d70c30500280006a0581c0800080198982b77e069fa06717aeada0acf4fb7e2b7356650a32d60ac0000e00b0350f21f04007d13601803def,
  0xac0261463e9b92104108000f21f0020190fa26c1a81607020038ded0ce0addf81a06c2f5fa644c8f925c730d252f81f1bab00f7bf3e94704201448b061684f974e2d6ee20c2b950190c4203dc88e37c018a3366c925f4ad7,
  0x77e069fa5ef12208409921814084000381360581a87d100ddc338bd056efc0d3f4c8991f24be006c0c56740a7d7449433977d43f41cc211220001c0801361f40b0350f20111986717a0addf81a7e991323e4971cc35d5836
]
private def chunks0RR_10 : List Nat := [
  0x3162f25c8a5400f9691a85520fa42f8000f81e41c0351000584d87d00f8b5bb871bda0d815bbf034f8c02ad907c4d0338aa17afd322647c92e39f630d7c020c2f8211e8279cbd123162f3368a50420001c08000f8b5bb82b,
  0x7560daf7e7d0be04e8912172e0b47e92c7d52a16bb167d361020a38b9217c0008006a0580d3f481404e8289f90129c928130001e41c09b06a2000b07d00819c15bbf0340d85ebf4c8991f24b8e61a4a5f03ab1e822dcbd12,
  0x75601ef7e2db76ddc10813062b384f40a7d62449f12150cc59f55845ae8e1f4dc908204c000380f80addf807bdf9f42f8b427c04c098000702003c89b02c0d43e80400f8b5bbdbb0ce2f415bbf034fd322647c92e3986be0,
  0x7e991323e4971c014d11c306cf8d6cbec75601ef781358ec193baad8e986633b25b54cb710371b8aa311c5600260000b0350f226c1c0800fa1f002071bda0d815bbf034f8c02ad907c4d0338aa17afd322647c92e39f630d,
  0x59e9f6b40130000e04009b0fa0581a8790f801838ded0ce2f415bbf034fd322647c92e3803defcfa015f62e834404da0df86ad86592e1c128d6b16dd66a20140003810026c3e81606a1f03c8060081c6f686717a0addf81a,
  0x66ca79943e9c38a1524d896a82d75e313513726b0238062000030790f80130c807bde9dd832c755b19d92daa65b881b8dc5d78a251c5600620004d87d2b6346058210000d40b0381001f03c804056efc0d3f40ce2f5d5b0a,
  0x160001c09b0fa0583e0790080184003500a1c6f686717a0addf81a7e991323e4971ceac1b007bdf9f59c2c760c9defc34dc3204c18b1009d7c30e328062000030790f801003defbf0d370cbf44eec1963ded61a0c6f81a2,
  0x66d8b56c3eb4f8ddd248f49500e5be38e61aef5d89f970a441c00d2bda30494885bde68ac4ae927c0781188e7c79f42b950b8f01c05d55118844fa480943544b1238632d0030da6c1b0e57e2202e6a969489c6fcbc10bd56,
  0x3f2e141cb7cbae23b3edbbc4ac4c05b9eb937e03f619128d5ee19859002305b5550160000c8790360e03e89b06a0104001600c1f003831c4b6ec38df00ce2f415bbf034fd322647c92f801b3ab00aa79f4a857d429439397,
  0xb86231898b79431c6d71150160000d8041361f43c8800700181a8160f81c6f6867056efc0d03617afd322647c92e3986929be0cd803831c5aeac02a9e7d2a15f52d87d69f052b77492f80393971e92a042def3456249f3b1,
  0xe37b43382b77e0681b0bd7e991323e4971cc349488e7c0eaef7e7dbe06899b29ebaefa542a497d4ef4528395b01c9be3eb72eec53e0f43f36265438527c2146091070002da0b0a4fb8f5bcdf8650d5b0e6196aad5c27555,
  0x5adf1f5d121fab3a6dba0b2c6f17e3c1b263fcd8a99a18074000060e37b403831c5a02c49310c3319d92b181297e01c8000f21f003004682ea2fc2386ad19c118001360e03e81b0f81e4020061000d40b0070638b5bb805,
  0x638b4059c36202481c91a03b7e2c631865b6ab31355c3a0140008002c1e4030040321f41a87c1360e0338bd056efc0d3f4c8991f24b8ed78ead44807c5addd86be006d7bd4b07e5f298ae4e57abc8f1f4ad77ca07496286,
  0xc1f03c8a27403d1bb83b0dee147e9fd09e0b488380c762f43b0bf77c7d9ef807b1802ef6de0bbeb9906b374f35405bb4003ada6d4b556a18000580000d6ab033556cb85c0e80065b6a992b55c3a02c0000600e1c6f6805,
  0x1e8ddc8d3a93fa0b488380146f3dec0813ecfd3218bd0ec2fde6e7d5dcd0509dbbd78c61cf5c9caec7005b245f286af685d41d16c2b41d192076d5355aaf51c1298ea5142cd680b000019b4b2dc400740001610006c1a87d,
  0x6acbe50d5edb778942ea0e03b6ab043556818350a06268555d7613785933ca615b2045a8b3bb99002304fbaf9bb055448aba4e02c0001606a1f40307c0f22000d81900a289d00fd0761bdc284fc76e1c03defd171d31687a,
  0x72000036196ee0c6f75e0c536bf2bb29b5a0d80001d64b6a8188000361e4030800f826c1a8160fa0141d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64370e2f43b0bf79a01ef7e7dd171d3168f40f402efc434,
  0xec2fddf01a00f7bc05e1906d8b51333860d7e01c85d41d19d92aadb5587196b60650d47105d66e8cd1b8b5a6f03e1405a8aa77156d8ab62c81a114a9a9c0d119291ae202c0062dbdd78714b37b936bef032b6a96bad6b21,
  0xb5b6bb0e35f0be00003310bdd8a6d35efc5b7859c47466ec5efc5e0b5cdd995ddfc38ca01f00002c06c1a8040f8200030790fa0141d9f67bea14378a27403f5c284fc76ea4fe82d220e0051bcf61af95ec387102fd3218bd,
  0x160000b0800360d43e8060f81e405805144e800383e1e83f41d86f70a13f1db870f4205bb8576217818ac1d19acdaefb37bda836f76297527f41691070028de7bec17a1d85f85f6490d2c02ee426d42a83406778002f800,
  0x360d44007d0f81e40283b0de289d00fd70a13f1dba93fa0b488380146f3dc388117a1d85f80701615df6310bdd7b714a0db4c0f9bb8f40f57819b33762b77e0e8cd0bed56d75a9234c921a365c3abb9098a4aa1a559ddf4,
  0x146f60fb3f4c879f6fc61d42686c3603e6ca17e40b1cbe177ee8c627ae18b4fea6d45a97518610000583e83510006c1d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa643b9215d03c510be002d3df46380f800016,
  0x70a13f1dba93fa0b488380146f60fb3f4c862f43b0bf79a185922f94357c240da7b92d942ba078ad51c5419e8243fe604072ce1c4000160fa0d40301b101a2ef7c74ca76ef1683b0de289d00fd70a13f1dba93fa0b488380,
  0xb1985f0ee9108ba4f2bdc9d2a8f064b724e63b24f87100001b45def8e994edd91ab521c4395f8b1987748e93d2a03db9698b517d58f80f000c91945f00e40000b0350f81e44001b0fa26ed4e8bbdf1d31683b0de289d00fd,
  0x1e8ddc0588101e1c430b24be1206e48576463360e80f00001b0b8610c20000b01b06a1f44000600801c0280b144e8345def8e98b47a0fd0761bdc284fc76e1c3d35501f94edd91a3fa0b48838017a1d85fbbe3ecf7d42872,
  0x4475643880002c1f40d8351001f2dd83b0de289d00fd70a13f1dba93fa0b488380146f3c5e87617f9f465d316f06150f065a8a4f97fd950c20000b01b06a2003e807d177be3a62d6aa014513a01fa0ec37b8509f8edc387a,
  0x70028de780b3447d9efa8561af95ec0817e990c5e87617eefb3eb246acbe50d5f0b76cd924b13cd88196f80c63169ea38710c22541029183a1840068bcfb48557aab0c21840000400c1f1bba854f2d9710607681627042fc,
  0x518254d3a8a040ee6d48654e65c8b01889d01840000b00f7bf45c74c5ad54078830e41840780000d6aefc3181060000b0800360d43e8040f21f0028a27403f41d86f70a13f1db8700fa2ef7c74c5a1e87a3777527f416910,
  0xf4e807a06c79b9f4b60652165c8b047c11035e674cf85f26d1019b680154dc1d31f347f043690ca0003e81b06a2000c80402c01801318076818378a27403f5c284fc76ea4fe82d220e0051bcf70e2f43b0bf77c7d9efe7d,
  0x6d8de430d2d0caee55cda8bead0c42b1dc1b81c2a3698c58210a0610000580d8351001f4513a01fa0ec37b8509f8edc38817522f43b0bf77c7d9fa01a7bf6a6a3b694e62c2b64260582140007d10026c0b03500d8c18c387,
  0x1000580d80600a0ec37b85144e807e9fd09e0b488380016c3ef8313b4f8edc38816eecd83d0f4cf37b90300fc321b1d48a37b07d9fa6434371442942119e0082bb185bf9b041bdf50af3d86be517a1d85f807bde32dbc185,
  0x1f03c8160fa06c1a880008ddc0283b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8603f0ca1b79e02cd130d17a1d85fbbe7bea1403def61ec62f8336492c4ed38614f21c6c4af20c20003e0790320103e835,
  0x6ae195b4e20c0f6a51187568011633071b7175d90b3662970ef85d141ad12aa0610000d43e88013606ed48fd70a13dc38813fa0b4883806f2d76e1b21192c6ed441d2ee15668c6220c6562587100001adae08680c6706865,
  0x6148a31ed526ae83438df0baecd84280002c0d43e87c0f20184001b00a289d00fd0761bdc284fc76e1c3d0f46ee20c07e190d8ea4fe82d220e0051bd83ecfd321a1b79e02cd10bd0ec2fde6807bdf9f430dbb682c291463d,
  0x70e1e87a37701f864363a93fa0b488380146f60fb3f4c8686c05bcdcfa51c32b69c416a51187508b19842dc5180d5c4280006a0580d87d1000183e079bdece303b0644c1b0378fd70a13f1dba93fa0b488380146f3cd167d,
  0x1000ec37c51144e807eb8509f8edd49fd05a441c00a37b07d9fa64370e2f43b0bf77c06b10607b52d012705504182296d234461d550c61ae62204bc230aa0000b0350fa0184001b00f7bd9c005144e807e83b0dee1427e3b,
  0xf43d1bbe79bdc20c07e190d8ea4fe82d220e0051bd83ecfd321a1b79e02cd130d102f7d42807bde8999c30610ac3d032dfbe0cd924b13b1369e28a7a0a5084678556d3821a060d14cee563a8ca62154000160fa06c1a806,
  0x3fa0b488380146f60fb3f4c8603f0ca1b016f7d42bcf61af95bb8550c2143083696e583d955d76bb6ed87a066317c304313681834533b9518ae6968550002001a87d0f21f00d80400c058028a27403f41d86f70a13f1db87,
  0xb6a15d03b198a382b06bb3640191a60dcbe16e612cad66c9241bb780e8956c4c624f405108c680e800002285cd8c3ef8336492cbec4dd84f4de0658610001e40207d0360d44000602c20c0283b0de289d00fd70a13f1dba9,
  0x768984180fc321b0378a27403f5c284fc76ea4fe82d220e0051bd83ecfd321a1b79e02cd130d70e2f43b0bf77cf7f3eb720e8d519f5f50e80001a8061001f402019036e147e9fd09e0b4883801d89cdb9608cf220542861,
  0x146f3c059a261af60fb3f4c862f43b0bf77cf7f04074be823adab1910b835a507400014187afd11c0000207ccf2a1503b19c15835d9b204ab7c2a7336492b72c38850000583e81b06a2003c87c00c01ef7e2d67182183005,
  0xfa289d00ed0d80ec378fd70a13f1dba93fa0b488380146f60fb3f4c8686c5e87617e2842ba078503f897c8fa9c3344280002c1f40d8351001e43e00600f7bf16b066700141da260de289d00fd70a13f1dba93fa0b488380,
  0x6a1f44001b136014513a01fa0ec37b8509f8edc38740eedd003defc5ac191308301f864363a93fa0b488380146f60fb3f4c8686c05bcd0a169efa4660d666d9535389b75c8335d10ac3d89df010a0000b01b1001f003035,
  0x17e069e6e7d66c92597dd8aa6dc5b6a00325460da10b12375ec4ad34f550f111a03eb40c488000fa06c1a88002c0ec513a01fa1bdc284fc760b5bb354b6f6a19095198a2440030f0c37c1bb32f197761b68610001e43e016,
  0x12e0003e81b06a2000b07c0f20ec513a01fa1bdc284fc762f43b0bf6148a2ad8950000583e81b06a2003c87c0080e1ba5efc5ac181da260de289d00fd70a13f1dba93fa0b488380146f3cd11f67bea1586be57e990c5e876,
  0xde289d00fd70a13f1dba93fa0b488380146f3c059a261a7d9efe7d0e82143089112adc5b6dea0e80000b01b06a2003e8a27403f41d86f70a13f1db870ee3b5ba081b72254508576463360e0950002004d8570d85b0a8428,
  0x28e12dabe82c45a134284b0000580d8350fa1e43e679bdce807e86f70a13f1db87752f373edeab8b70d8930a45154d001928a15328c02025e6d02584b0000583e81b06a2003c87c00f7bf16b0600a0ed13679bdc20c07e19,
  0x360d4400040f81e403defc5ace007e1900a0ec378a27403f5c284fc76ea4fe82d220e0051bcf016689868bd0ec2fddf1f67bea173eb57c48d11bc34950174711b36492d505ad8b614214000800f21f2f7e2d60c8983667d,
  0xf81e402007bdf8b58300507689b3cdee10603f0c86c0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8686de780b344c345e87617ef7d42e7d4461d44684b10b715852286f2a06a91e441b62ef83360960000b07d,
  0xc216a425b0f40cb7ef83138a215c01020a46b1d5dbb92d8216b62232ed3442a80002c1f40d8351000184de200767d9fa0a27403f437b8509f8ef219ef2413444280000c01ef7e2d67012f045b564012c000160fa06c1a880,
  0x680116e8db51b6d292aa23b1d565771371644f23e0740001f41a8060f21f00d8800080640b09b01f864360050761bc513a01fae1427e3b7527f41691070028dec1f67e990d0d80b70e06803def0ab8b51333860c1d310607,
  0xda4328910019f5a0b38b76234000040fa06c400790f80580303501620c2ab28be0c3c0283b0de289d00fd70a13f1dba93fa0b488380146f3d7d9f67be999b03d87e990c07e19436c345e87617eef942e20c217dad484b,
  0xe80003e81b06a2000b083cf20141d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64301f8650d80b00f7bc2ab28be083587bb3c141d046891c5a899a8dd66b425450a0712eee54d2c7a7015400006b6b8218c895,
  0x100289d00fd0761bdc284fc76e1c40b741da1de1309800001803def0aad5716b38c416d30384b0960000b07d0360d44003b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8686d0389712e0003c87c60ca6963d26,
  0xc2003c87c02c26c03def0aad5716b0600a0ed130a274039c07e1bc321b0378fd70a13f1dba93fa0b488380146f60fb3f4c8686dc38bd0ec2fc4c62009688c3aa065bf142a7020a46b1ddc96c2ed0c42580002c06c1a87d,
  0xa0ec378a27403f5c284fc76ea4fe82d220e0051bcf016689869f67be01ef78556ab86c73e2d670c1825e0813d837038950c22382580002c06c1a8800fa289d00fd0761bdc284fc76e1c408646983721209e0001f40d835,
  0x70e20403defcfad059c21311b89716e6c6ae3d03d045caf725cf31c1937aa0eb580ad1882b00000c2030c86cbdf6b42ab38c5ad572bdae08a18400006c1027b06895632c8ae48550000580d8351001f43e07900c03f0c86c,
  0x10206803defc5b6ec7a07a08ad01898b783b98b06a794d614c1005441a8522ed6c43c0b23082c0000581a87d1000180c81b09603f0ddae6a7864360050761bc513a01fae1427e3b7527f41691070028dec1f67e990d0d80b,
  0x79e68986b871027d9efdb5ca01073127a0288362e8740a6ee60e8a61d18160c85b08a0000301606a1f4400190360ecfb3df144e805e87617eef91d86f70a3f4fe84f05a441c00c9643822d306cc76ea451bd87e990d0db87,
  0xdee14513a01fa7f42782d220e0003def0c386da9dae0ad7e30432a6c1782ebdac6b8d75908c90581158cb20c1a1140007d06a2003c87c00806c0c81600cc181da26c116983606f144e807eb8509f8edd49fd05a441c00a3,
  0x144e807eb8509f8edd49fd05a441c00a379ec35c39f67be01ef78456d226076877c5b86da985644cc1ad75f8654d82f05d7b58d71ae8c983215c290a1ca0106f827a0288362e8450001f41a8800360182580fc3202c0283b,
  0x7527f41691070028dec1f67e990d0dbdf50af3d86be51022f43b0bf77cd4d95360baf6b1aeb211928ec5bc9f8389753985704119850ebcabc66cd7c4d0400000b0350fa1f03c8061000100c81b09603f0c86c0160141d86f,
  0x16039c6f5ae0a76b5a9856b717e1ae35d040ca9b05e0b583245b82c4f40511341d0ae14adae50cc517506820000c8591dc90a60000b0350fa010400790f806c03b69c5a289d00fd0761bdc284fc76e1c3b8ed6e969b0c86c,
  0x79a01ef7e7dca1716f85eaba2b8506b6c68019316c6244cc18caa11897548832ff10b6081600002c0d43e8040322000301b09603f0c80b00a289d00fd0761bdc284fc76e1c409fd05a441c00bd0ec2fddf1f67be01ef7845,
  0x8a00b00000402c1f41a8061001e40d89b0f808007e1bc2ed82fb04bb5d6b18ddf400a0ecfb3df144e805e87617eef91db530a76e1aeb5cb4d8643606f1fae1427e3b7527f41691070028dec3f4c8686de780b344c35c3a85,
  0x4361b025820c400b2d6853b536d073b220c3725118750ae81e2800f0000583e81b06a01840020c4012c07e190d80141d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64343786c2b5aebec0b02ba0764182111875,
  0x84916dc48220100000b07d0360d44003b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8681c2ba230eb1401000002c06c1a8060fa2000283b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8601c07e19,
  0x70e2045e87617eef8fb3dfc3899472090b68ca17ddf041a0218782c0000583e8351001e40c8040361f04f03b0de289d00fd70a13f1dba93fa0b488380146f3d86b871022f43b0bf3ecf7d42dad0aac7977213b1c0212b550,
  0x1000180de200761bc513a01fae1427e3b7527f41691070028dec1f67e990d03857cfa0830c02c648d35ab072be16ee28b1308a0000b07d0360d44007c00c1e70c5f70761bc513a01fae1427e3b7527f41691070028de79a2,
  0x360d4400161360ec378a27403f5c284fc76ea4fe82d220e0051bd83ecfd321a07be17a83537830aee6639500a80000201b1361f142b36492c4e2b43f4f23fec4c2a27c12c0001b06a2000303bc300b10d02c0000583e835,
  0xc2000d8050761bc513a01fae1427e3b7527f41691070028dec1f67e990d0385779e02cd130d70e2045e87617eef9efbcd00f7bf3ee8b8e886844a1742a65f16dabbf020c483770f4f733636b0a8c4c25c566a012c0007d,
  0x6b4d64c2a2633d89621a181ff31c2b00002c1f41a88000c06c07e1c00a0ec378a27403f5c284fc76ea4fe82d220e0051bd83ecfd321a070ae01ef7df8106ce2d6e2d644c7dbbb508a77d7365b76d81500007c0f20583e835,
  0x7e990defa8500f7bc2282c4461d425e19c387b072090b681517d8700ad8b6dcb516b36dc1600002c1f41a88003626c1d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64340e15dc3bcd00f7bdbb87a6a19b2dbc56,
  0x50af3403def650bed0505a08b8b43d350bbf75a2eb5a33d6ee2407038310c2580003206c37a266a21a22e8450000100b07d0360d4400060f38800780b00a0ec378a27403f5c284fc76ea4fe82d220e0051bcf7b0e1c409f6,
  0x1000b31005701e0141d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa643c3812ed5e184461d42a04b0000100b0350fa1e40c880036289d00fd0761bdc284fc76e1c5e87617eef8053a93fa0b488380146f3cfb3df,
  0x446f722a8150871593cb500ad5617e2ff0a812c003406778002b00000954ac41e70a8000020160fa06c1a8800f21f01d86f144e807eb8509f8edd49fd05a441c00a379e7d9efa850e0b8578043a9810c000160fa06c1a806,
  0x1180542a0150000581a87d00c2003c81b0f8014513a01fa0ec37b8509f8edc38bd0ec2fddf02c015881d49fd05a441c00a37b07d9fa64340e15c07bcf016689ef807bdf9f425e8b8e88690ba15c5b6aefc6181061e977213,
  0x7b07d9fa64340e15c07bcf016689c38bd0ec2fddf3df00f7bf3e8f40f49e5a861c0ada2e3a6076838940aa234437de2ab190d37f6ff34b02a0003c8060f80d40b6074279f5a0aeec767d9fa5585f8bfc9e4d02c458240086,
  0xc0e87977341ab02c89e4d02c45824009f1c016d7c9398fc054000790f805b3eb415dd4a047aa19d816c000066717e1a6b51c381500007c0f20580d8350fa2000302cc400141d86f144e807eb8509f8edd49fd05a441c00a3,
  0x1360580d88d63015c1d86f70a289d00fd3fa13c1691079a5407fbb98861aa40df00b60004001b0fa1e43e01600c0d425805144e807e83b0dee1427e3b752e1c1602701e2f43b0bf00f7bf3e854c5a3d1a8015c3815907e8b
]
private def chunks0RR_11 : List Nat := [
  0x1fae1427e3b7527f41691070028dec1f67e990d03857cfa42ccf48010d158460430860000d88006a0583e83b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8681c2be7d8525ca40407118336638610001f41a880,
  0xcfad050988dc4b9b065b7830a10c2d8692c059cb94bb99ca951084a98e10c0001b1000d40b07d0761bc513a01fae1427e3b7527f41691070028dec1f67e990d0385790101c460cd98e1a40007d1000d40b01b0761bc513a0,
  0x7527f41691070028de79f67bea16f7e7d0877e303b565f21c9a05bb0e1803360cbb4ed29b65f50860000b01b06a1f44068b00a289d00fd0761bdc284fc76e1c03e2d0f43d1bbba93fa0b488380146f60fb3f4c8681c05def,
  0x14000020160fa0d44001b00c02c0283b0dee14513a01fa7f42782d220e005e87617eef8fb3df50b7e303b28681745a52551b72ac348000080583e81b06a2000307c0f201f16b77c4003c058050761bc513a01fae1427e3b,
  0x144e807e83b0dee1427e3b70e2f43b0bf77c0b0053a904f880fe82d220e0051bd83ecfd321a070ae03de6807bdf8b5bb87a0878670e0e40d22373631819769ad6b2262cc7e2b5e0bea6790f0596d910e299c10eb1230c328,
  0xec2fddf1f67be995c38810a9759ad35902a260485f7b88021878080000659405a08a054000351000180c81b01e02c0283b0de01ef782c02a02913338bf0d342d068c38ca2f845d41a0280001606a1f44001b00c05425805,
  0xf201807e1c0140141d86f144e807eb8509f8edd49fd05a441c00a379e02cd1007bdf7e1945f00118b5b4df7632d03068150000583e8790360d44003b41b8719406f144e807eb8509f8edd49fd05a441c00a379ebec720bd,
  0xfa0d44001b0140141d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64340e15c07bdf50af3d86be570e01ef7e1c02ace046e2d6301e9a85a6b5ac898fc56bea6790f37258910e971a902a0000b07d0360d44007c,
  0xbdf9f745c74c5b601ab0726496eef8313b4e056fb3696e57defada863c05400377cd8159a00cbc00db1a55f502a0000300f01601ef7e7d01405745c74c5ada6fbe18632d01ab072c1b6ec1f372beb6a18f80a0001e402016,
  0x10026c1d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa6430ea5d911c2908a000400910956a42180000c03c05807bdf8b5bbd806517c18788db7624432b5ac7b882f536b058002d6dae0a609c0000601403c05807,
  0xc76ea4fe82d220e0051bcf016689ec1f67e990dc38bd0ec2fc03def0ae81c05015c3387013e7905820d1333860cca2f820d61eecc3a60a772254a804308ba431038a6e83b43bda864753a628a72e50180500002c1f40d835,
  0x7b07d9fa64317a1d85f807bdeda5ba62dbeb6a1133060a8d36d7e1ccf2ca2f85d641aecc3a35aaa7829dcdc56e38c2e2184452d098a4d4ba2601a1dd702a0000d8350f20584d8060fa2003e00f00a0ec378a27403f5c284f,
  0xcfa0fda6dbb07e000035abcfa51f0ce1c6500b2eb5ea0a990add917058000035ab6b571721630692d12e882c0001f40d8351000183e07902c26ed580f0156a80283b0de289d00fd70a13f1dba93fa0b488380146f3c059a2,
  0x8697a81f36c0940000300701603c050150597bf45c74c5b9f4395f8b00e79a85f0bbef5f5369fd4ba8b5184300001ad7e1c61ea701600000c0280780b00f7bed588d02b8830383fb5f8701667965182af83b302a000035ab,
  0x1e02c0283b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8601ef780ab540541668b8e98b5bbb69cd812b100720861d511df8b0020d09b9e6a17272bdd66396a1b65d18ca188050000596aad83226276a2f8370,
  0x7527f41691070028dec1f67e990c03defcfb6a81668b8e98b5b4e20446056d8313be0f5e1a06ad3e84d8e3b9d45800bb6a368134352964d4d7382180000c01ef7e8b8e98b40500f016d7c3958002a0000b07d06a0180d880,
  0x70028dec1f67e990d038572a0114228000fa06c1a88002c26c1d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64340e15e1a6590d4ee4a80450960003e81b06a2000301613603c058050761bc513a01fae1427e3b,
  0x1516a6a535b5ff53e889a00c20000b01b06a2003e83b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8681c2be7d8525ccb906180ed6c66da90b20000b07d0360d44009b0761bc513a01fae1427e3b7527f416910,
  0x1361f4513a01fa0ec37b8509f8edc387a1e8dddd49fd05a441c00a37b07d9fa64340e15defa8579ec35f288117a1d85fbcdcfada43aa2308aee42c8ff0c307609293368678ead3182215859d580c20001a87d0f8e805f8cd,
  0xcd8289d00fd0761bdc284fc76e1c3d0f402aea4fe82d220e0051bd83ecfd321a070ae029e79a27bea1586be51022f43b0bf79abb9a0a130c37df0c3405f286aabc5156e16a94114359542899920c20003c8040360d440016,
  0x7527f41691070028dec1f67e990c21a070ae0280780b79b9f47304bbe0c4c30df8c1ad59a0056bef159b48754466782cc431fe1a40000402c2001a87d00c1f03c81b03202c03defcfa01407843d171d025df06277b716b77,
  0x16e1de6807bdf9f7458158e98b5bb8f40f59b034b19beeda71004b0c21d511df0bf181d89b560ac1662b0ff33d10c0280002c0d43e80610006c4d807bdfa2e3a62d6ef9b0028a27403f41d86f70a13f1db870f43d00a91a,
  0xd4faa354b4d65d87596b5fbe16c18980a00001ef780f01402c1f80500a000035efc3986db05f8b00ce31680b0000581a87d1000184d81b00a0ec378a27403f5c284fc76ea4fe82d220e0051bd83ecfd32184340e15c0500f,
  0xbda1ff01b2f0860000280fd337b43fdcdbe0d0301dccbeccbc0a800d337b40eb69b9b7d9a000f0000174cded0fe01ed500ac5a075b4dcdbe0d0189dccbed6c19380a0000174cded0ff6a803e09d177bf3ec9ad3fa8b51ea5,
  0x695830050000702003e81606a26c03005d337b40a85d01f826e65f6087729a584b05619ddf8bd1a2069fa644c8f925f015b15d8202180006a1f40d8161017b42e8a2076e80378fd1e8e1427e3b70e2043d0b909600002e99,
  0xb940ac33b4b77e2f468e08034fd322647c92f80ad8ae08600003377cd80174cded0fed0306608694ced8e5f51976cdb605600001c02e09d337b745defcfb26b4fea2d47a9753ea8d52029a9b61c3aca9b034db978b421b40,
  0xc18c4d93b4207d70db604300002802e99bda1fdbbe6c086d56d501db9b7c02534064f7300e8000700184007d02c0d44db7701401c02e09d337b745defcfb26b4fea2d47a9753ea8d5387407856b9982ee58430e4ca02e84b,
  0x65572af85f8094ab425000694d330601d0000174cded93582403defcfba2f4fea2d47a9753ea8d52fd80501dc5ad344b61d087762e604ab958319b34cb960280033c68832c25000d337b43fe09c1772d9fb1f6979b2d45ca,
  0xc6210f16836058a71aa81501400003005d3202b18807bdf9f4a3811095732fde0bc3772c2b60767e10c6004300001b4ce31c3212ef829c626cbed3856001a66f687f64acd2d504b00001805005d337b403def03b72efd336,
  0xc397f19435167c4f6eb80f0002000d806d3386efd01db9982f0cded0ff8259586cb9b7c03133e64f1b2ebb4b686d1f03dc36e81ac0a80000c01ef780a07e0174cded0ff6d6d589401ed540780000c0174cded0fe01c05633,
  0x1b0ce99bda1fc02e41bf6076e5dfa66d82d955cabe16aefc617638c96e05aa676dc6ec00700001803def00ba64055ab07e03efd81db977e9950050000180380fc5b7bc0503f00ba66f687fb6b6af0ddfa03b73305815,
  0xd47a9753ea8014d0ae6df8c10ca9995f505800003699bda1fc0edcc656d2ed560766803c006807ec02800006d337b43fe1900f86efd01db98029a5e0709615af85b564ecbdba5a70d601c00699c377e80edccb957e59380a,
  0xb9b8300834a69603ee65f6c10cd00380000ba66f6e41c12ff00f94700fa2e4d69fd45a8f52ea7d50029a160c07e1fee5e0bb980b18e5c0676cf2ec62d021a074181000001b4cdcb00b7b720e097f807ca3807d1726b4fea2,
  0x6e2ff318356c32c970e360650d6aeb0326a218c8b947020000035ed62070c02e417f8d2b06df8b556d704325684d1f0ce6c6acceb1614712d9bc0780000c01704e9993407ef6bfc28f90403e8bd3fa8b51ea5d4faa005342,
  0x1fafd1c29fd09e0b71d91075390dc00a37b083914c5f0960003e0790700d4400165beff2f682b0ceefc5e81a756fd14602309400340e830860019a005bdb905b8dd865a70f1633a6cb7708c32a23418c1902c000016f6e41,
  0x360d44009b0420ecfb3f4144e807e86f70a13f1de437527f41691070028dec20e0ba56c578560000e04007d02c0d44d87b0ba0ac33bbf17a3d80d3f4c8991f24be03080841080006a0584007d0361ec2e8a2076e80fb06f,
  0x20418434c7c213260e61ce38b11c094fa0027861582c0001f03e8881ae2b46ad5015705a101b8024ebe438690001f04001600c0d43eba017e434a09262e74663e0ab1af2203080002c0181ac2e9905cc4447c0b20000b07d,
  0x6e81aee00590002003e81b13605803035070d2b06df800e016f6bfcc8270d8805d01ecd1b8dd80201ec160211440ede6ba03ec2f4378fd1dafd03b3853fa0685f84f77c0b71d9102caea5c3e4370028dec20e452164a6119,
  0xc32166f7629b5c09d95360c3818704319b74d5dae5e70b20001a87d036202f76290a6dd19a061b7415c270971440ec203a00de24c7e8ed19ae1427b871021de0e061000d5db8de80c20019261900ac4233b2561f6a839832,
  0x534b3e9387a0001f03c88006a06c0b005bb2c930cb575cc01dc85ae04f6b029b5cb70ce9aa62cbc6f9989b0ab841384b83b7728351429a59f49c34800c337bb14827654d830e3576b979c3080000cd2afb60dbf001416324,
  0x6e38c317b7400e2881dba03ec1bc7e8ed7e8e14fe84f05b8edd49102cb90dc00a37b086c42bb92d933c441958f9260bb109c3e218000790f88a106b0a5cca6967d2710a0003c87c1000d40d816614b9827097076ee506a28,
  0xd7e1920596958344309561e09c34b600d20000303806a2000b0040f81e402859bb37e1926196aeb99a55f66e38bf1808605619ddf8bd034eadfa29a48ac30430001001f40d81600c0d44d8050b3766fc324c32d5da55f6,
  0xbc6c3da8895b856edba3710af6a307b23054c28430a2076f35d00bd0de8a0428fd1da1d9c2bb917e13c501500b18edc3a0798f53c3b97414f018150000700d4400160081f03cae605619ddf8bd034eadfa29a48ac3043000,
  0xd213ae15c06a81ac440000fa2001a80402c06c3c87c66c2881dba03ec1bc7ebdf70a7f542a4950213c16e3b752441c00a379ec34d158b0d20000307906a06c3e89b02c2003e0050b3765a55f6c1b7e192069c38d8194027,
  0xcde0a0460001000d70ce1c6ae13b405c0180ce84600006a0581c0800081e43e02b77e069fa06717aeadab5ac518b7d1c3a81120000307c0f22001adf865051c02dd96958341f895c33871ba3716af8c34030ac7aceb11343,
  0xb4e3b1c38817e990c5e87617edcafc68b5f22590d66f685821b8877bb0d96e005740e1b628bb90534b549c1c19a2a2a38290000181c0800fa26c0b0357f851ef6df800a0ac33bbf17a069fa644c8f925f0089119a2c4b07e,
  0xb4ecbc4608e6acc2b0ce1cb58d5c089176861a415000b4ed2afb60d0538670e357d018c06036d6756dc4700006a0103e07900c2004d81b02c0643e83b3ecf7d4286f144e807eb8509f8edd49fd05a441c00a379ec35f2bd8,
  0x3fa0b488380146f3cd1005bb2d5b0cb0a61a7d9efa8566cca124e1c6ae16434947c58e603d5bf61f709bb3084f56242c800d0045f1ee226ec1a4003790d2164000060f81e6fc0056957d82cdd9054ff2ef5f028eca044313,
  0xba378d06b4cc1ac64312148b6168443606a209ee130f1180003e81606a2000de190761bc513a01fae1427e3b7527f41691070028dec1f67e990f0e4624362200007d02c06c1a8800f81e40203b0de289d00fd70a13f1dba9,
  0x118001ab61900ac96f68610f56e84a00000d86402b60650d6813e79bdd9058832506412ed530f65a0431008e0001f40b03500c2000d819bf0d581d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa6430540142cdf0,
  0x7b0fd3218bd0ec2fddf01a620c95075aa65b8819a3746e3762d46300ac8a425bb911d701a88326ea9e47830f40c18d49e6c30b330a642b96e008dc09fadf26cda063000c8990dc411c000035f86ac2304a61c650d68475d6,
  0xc60deaebdb866d745a631ebed6d45089f000015b032804e18ef85e361ed46dd8630001e43e81b1000180b09b0080641a83b144e807e86f70a13f1db8700b9e6f7641108ca1b06193ecf7d42ba93fa0b488380146f3d86be5,
  0xc82d5dbd63013e0000307d06a2000d8040f81e40b61cc320ec37b85144e807e9fd09e0b48838017a1d85fbbe3ecf7c155f800b6edbb27a13f7baf6861c52b9906dbab5d6b04b85316eee6de88b0e822c0000600b90592b57,
  0x70a13f1db871020144589fc501844235764b8c337b7a1f451dcc30fb5d6fc298cd0af078458000fa0580d8351001e40261cc320ec378a27403f5c284fc76ea4fe82d220e0051bcf61a7d9ef8056ecc213d66c0836b33cdee,
  0xbecbfd7bb4cab38211188b0001f40d8351001e43e016076898378a27403f5c284fc76ea4fe82d220e0051bcf00b6eb20bec12f7b5dca0d0e829400628cded5c520000360d40b0060fa202fc08c0c78730c83b144e807e86f,
  0x2c06c1a8800f20103e0061180ec378a27403f5c284fc76ea4fe82d220e0051bcf61af60fb3f4c862f43b0bf77cf7d4282abf00170c863be98710d88bc5851c520a50c2d5d92e30d0068af1b7ac44cd924b6d50162f10610,
  0x7527f41691070028de7b0d7b07d9fa64317a1d85fbbe7bea14a3e6f6848a70436bc40dd1b8a73c4ed9414df06208399a6bcb80c891e5825feb96aa0aa0000161a5edc82c4d978290520034591ad20e2ca389614829c0007d,
  0x2c1f41a81b1000161a5edc820ec37b85144e807e9fd09e0b488380c76e1efc5bb1558b2ef62b0ba8180e00c66e15aeee306eadeb360aa0001f40b01b06a200030790081f2dd8058697b720e8b0761bc513a01fae1427e3b,
  0x70a13f1dba93fa0b488380146f3dc39f67bea16dd870b817250300c0ad8c337b7a28f9b00e37566f774550001170d04602a00b7d0560aac1b7f5a60a7c000a800006bdb7e1a6e2cbbcdd889b65c417d996b4cc102b000006,
  0x6ecc42ee32a117822dab47cd82300032d665a430988b0019f4ed02e05c0000301b06a2000203b3ecf7efc00511822e1a02a0e4d81330aa69ad471602a0000103e8160360d43c87c1017b42eb1000b9057c83b0de289d00fd,
  0x8697b588005c836ab0400f14ed0afe80f0000583e835036202dd805bdb9074591a0761bdc28a27403f4fe84f05a441c063b70f8b2ef62b6201750301c018ca82b08bc616a9af08b00001802c34bdb9074591abf0d37165de,
  0x68589f003526879b01600005c018465f80550d045947cde016f6e4162003db0b60b54cb710605058d0b0000f00006c1a88005c0100308cbf00aa1a08b28f9bef6e8b2340ecfb3df15499807b2dc41a4309b7401e0000302e,
  0x58000170160fa0d403080036232ddc3401f7c189df80e4016f6e410767d9fa0a27403f437b8509f8ef21ba93fa0b488380146f601508b28f9bd14b87108d86d805740f164165f7698c670680f000019b0dbb6d788302b71,
  0x2c0d44001bc380ec378a27403f5c284fc76ea4fe82d220e0051bd83ecfd321b87b7789c23b500cd8b2e00578a71590f08b0000b80302abf00174591a8697b72088c11651f3780f059821b5e20d2184dba00f000d31a160d,
  0x6a0180207d0322030de190761bc513a01fae1427e3b7527f41691070028dec1f67e990dc38bd0ec2fddf3df50a21114b576d7873106904cc391ba3711da1ddc509895d6a13988e116d443462cb808982ba078aa1a00007d,
  0x7d97baf6e2941b6b58f08b44c0203a6207721140400000d906f7629b5b6eb16026b59884458000fa0580d8351001f03c805c837b41d86f144e807eb8509f8edd49fd05a441c00a379f6e9f661bc3201c528080100000b01b,
  0x540230434cc1ac66dd5aa058d7b180080000b80300f0557e0028080d18c1af371c3988303b286b2d29a65e6ba2cb4040000fa06c1a8800f21f003016c360ec378a27403f5c284fc76ea4fe82d220e0051bcf00b6eb20e28,
  0x7403f4fe84f05a441c063b70e015bd349c1a2558ce6cb540b21a5ed0c38b2ef3766ea176ee81cc160700002ed1651c4b66f0c2000176306bc0170c8630c2c9407947cde27ee05e36260b000005bbd6fd8780f0000b803005,
  0x5a4431dbcd8ac67a219c11ff11e6390d14e00017005c32d5f0e3280c6d42f189f000c42f75edb9f8a59232a62b6b44600000b766dd6416337baf6dcfc52c9195315b5a0b0000160fa0d40d8061018c3045f80761bdc28a2,
  0x5661caf6df0bbc92589c51a5a169448aa8aa29d07b3b4f34f6bb2a11180003e81b06a2000b03b144e807e86f70a13f1db877522f43b0bf77c7d9fa01a0240c2bb0aa0000583e83510006c4d82e0761bdc28a27403f4fe84f,
  0xaa82ed76119b0e0700007d06a0184009b02c0100d819c117e00402c038d0b06b490767d9fa0a27403f437b8509f8ef21ba93fa0b488380146f6114b871082f43b0bf77c069ef80700a15d0386d640ee6dcdc411827e1a21a,
  0x761bc513a01fae1427e3b7527f41691070028de7b0d7b0e1c409f67e990c5e87617eef9efa8500e0170402c0388a5a160d6921906e08cb556d5abe19bfd0d1953606b97b6fee6c4aad5313b3bb80c4ef805d41d07c6a0ab,
  0x11c8a5b5e206e8cd2fae1f6c02308d1184e70d01febc47960af689f41c27c0007d0360d44001605c1f01d8a27403f437b8509f8ec5e87617ebfd72d5413e0030ce1c6ae2300000402c06c1a87900c2003e82e0f826c045f8,
  0xb7f002d68aa0000b803005b740731614713edc71036b65ba02ea89f0001f40b01b06a200030790f801002dc0c596e80e008bf00ec378a27403f5c284fc76ea4fe82d220e0051bcf61af60fb3f4c862f43b0bf77cf7d42e30,
  0x1802dbabf18c1b5e206e97d70fb6011846a1a118be17799783fbb0c4db2dc015600003005b74070045f813e2ab1836bc40dd19a5f5c3f761b03651184608d09f00001802dba00edc5bd6206d6cb6f75edbcf8a59232a,
  0x7bea1402dba13e2adb8b7a1f5881b5eac0c203ca3e6fd00301bb5c0bc788989a80b68c8464a3b94827c0002ec32016dd5efc5977adf80fd54f5f3cdbbd417b9d9b51c158735435ed4f84352ea2d4803c00005868186ef061,
  0x4cc18c725d14aa36e558200001f40b01b06a2001d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa6434361b0100200000100b03510006c3e82e00c070045f80761bdc28a27403f4fe84f05a441c00bd0ec2fddf1f6,
  0xc376f6d73230400000363013f7e1bd0206217baf6de7c52c9195315b5a080000160fa0d44001b00c01017630038dc703b49c4027c045f80761bdc28a27403f4fe84f05a441c00bd0ec2fddf1f67bea1430e19041871b0328,
  0x7527f41691070028de789f7d8070045f800b9071402cbda83430df5116dd1136200e8115dc80800001720deec53865b061b6a9872d70a56476f43080000c0b84f808bf001410641c500b2f75edbab8a59268028f8b045b76,
  0xbdb905880840da8a5b5872be1779dce20c0a460a383f12cacdba0ed0eedc589829c4f4b628b655261683341c14e3340400000c0b81001cbf00140406811818c040000fa06c1a8800f81e4030160761bc513a01fae1427e3b
]
private def chunks0RR_12 : List Nat := [
  0x5660800000605d7b718371c40cb6ef14769b9bc0e0000f20d40209b02c018170800360643e83b3ecf7d4286f144e807eb8509f8edd49fd05a441c00a379ec35f2bd870e205fa64300b7e00e09f0ae81c10008d1646a1a21a,
  0x100ec038056497b4103b9052070165dec56c418c5b50b40001714769b9bc160000fa0580d83510026ef683b0de289d00fd70a13f1dba93fa0b488380146f60fb3f4c8601c028560db7c1cf5de11a0a4000790f88697c88f,
  0x70028dec229b5684d770bd0ec2fc1486d308f5d7320d73d7274fb1c645a8b51da8d4a18ee7342c0d744bbb2baa1332aa1565ff1f84509ca52f884c9ac04b05c128000ada9ae8b420c60034f62b7ae1840001b06a2000b006,
  0x360d4400160f80b81d8a27403f437b8509f8ec5e87617eb8d7a5540520000d8800fa26c3c82e0f805803035d1646ac600710601430bdc6d7860513a06af8747383b1fa1bdc284fc76e1c3735e6c27d9fa6437527f416910,
  0x6a2000d8040761aaf680754ad85099f67bea14378a27403f5c284fc76ea4fe82d220e0051bcf61af95ec3f4c862f43b0bf77c06802b100ba83995b9eb9317d8e3224794d6d42890521c132a5b07d5bdb62cbcd80a40007d,
  0xb6048090000081e40b08006a1f43e02e13606c513a00763f437b8509f8edc3881120ea4fe82d220e0051bd83ecfd321a070aef3d868bd0ec2fddf3df50af360d0a8a9e5057a42b22c3fec0a650bf0fccb83e0001f40b079,
  0x7e990dc38bd0ec2fddf00510816ad5883b181863a3dc452daf0c357c3ad85af06e1cf89c12bb90d4a94149a2be0cd924b1373c15d03c5907cc7d49df5b0f7f92b237236941a16062eedb273e6cb16af15db752832ddd7d6e,
  0xb75907145eebdace31486ac58099dce1c12e0940000800e01409641c517b59c3d7d3c0480003500c1f40b07910006c0209b05c1f34591a00e0217703b3ecf7d4286f144e807eb8509f8edd49fd05a441c00a379ec35f2bd8,
  0x4a04b0c83b4261bc513a01fae1427e3b7527f41691070028dec1f67e990c353b90539e441b18bdcecda8832c142330e6304361b1bd462bae1899b5d105200316619b7e25c1361c0520000d835100058096190100ec03805,
  0x258641d86f144e807eb8509f8edd49fd05a441c00a37b07d9fa64300b7bf1662bb7e1a9dc86d12f8c30e37a0799b1a783e0000480400700ace316029bdb8aeef0836300c8148000fa0d40b01b100014040076718b1bb33c,
  0x5a441c00a37b0e1c409f67e990c0380501004b0c8250536ed8c03e28f9bc5208cb5e15c36bb90d57b633df0651861b5e206e83b43b85a6bf6b9918cd838020005adbeac7c2d0000fa06c1a88002c26c040070536ed8c025,
  0x7bea1402812c396b1913135c28f2d6b5dc376144a281bb37c04607a22f6fca3812000018170076837e1ab35a6c032f42827b5ad4029e2db7c51f400430240000d83505c26c0b0061001f41d86f144e807eb8509f8edd49fd,
  0x6837e1ab61900a04ae10250f5871ad360651758230120000181700800ed06fc356bdb19c2cdf004a0003e8160360d44007c00c1e40202e01001da0df86ad8658503b0de289d00fd70a13f1dba93fa0b488380146f3d869f6,
  0xbdd904040076837e1ab61c6b4ca2f83100976a996810c400400001b06a2000b00605c04b3cdee01001da0df86ad8641d80510ac3dd9bb9b858284bb1012b8702cde308ad8310374beb6a0153236a17041280000c0b804007,
  0x520000302e01001da0df86ac0970e619bda049928120000b80301000e021a0df86b4d45945d604a0000302e00e021a0df80b37c00900000c0b8040076837e1ab6190259e6f7025020c942cdf00200001700604a01409679,
  0x70a13f1de437527f41691070028dec21b0208a1853cf00add98455244d6fd87db50540a7100754465da188250000b8030076837e1aeb2abae0a80003500c2003e82e6e802003b41bf0d5b0c825c381b0513a01317d47382a,
  0xce2f5d5b064eeb1c098100002001a81b05c1f03c805076021852280200497320d04b8b183226aa40200007d0f806c1a81605c1e40308013602003b41bf0d5812e1cc320ec090857725b03d20d5cc1b0fb3f4144e807e86f,
  0x27708275c7c3845dad012000018170076837e1ab00810d7b409df08ce1280980000c0b803b41bf00219431311204c0000605c01da0df86ac020435ed00b8b315dde0940c80900006a0581c0800f81e40202e056efc0d3f4,
  0xea5da070250000e04009b02c0d43e805c820480406717a0addf81a7e991323e497c0c4192856b558c0550130000e00b00605c0d43e880136020338bd056efc0d3f4c8991f24be000e015a0886bf17b5ab641c32048a3810,
  0xc016f6e41024020338bd056efc0d3f4c8991f24be0b560941fdde62015ada81c04a0001c01606a0183e8801376ac02dedc820480406717a0addf81a7e991323e497c186409df06518704604e1c61b0b6630b6adc7100eb,
  0xe04009b02c0d43e82500b7b7208080ce2f415bbf034fd322647c92f80038291060a030bdc0520001c0801360581a87d04a016f6e41024020338bd056efc0d3f4c8991f24be00fc0a03082c0520001c0801360581a87d,
  0x77e069fa06717aeac02dedc8209414e1905004ef85de650c4ca388cb599bd1c28c5bec193bac7ac004c0003810026c0b0350fa0181702500b7b72081201019c5e82b77e069fa644c8f925f0007bf020c1462b28ece337828,
  0xeb9815bbf034fd122b9a869866fc01200b8c1bd66c04b7bf165bf6ec13b0e360078094000790f80d40b03810001017008056efc0d3f4026914338bd756a697301228e05f378250000d40b0381000b83e0790080480402b,
  0x2401587825b758a027017c398b0130250000e03e03502c1e40207d10026c09b0f01019c5ebab53401d7302b77e069fa2457350d30ce44c8f925f00256af71ed78250000181c07c02c1e40208006a04d878080ce2f5d5a9a,
  0xf82001a80600a01c0402b0ceefc5e81a756fd0090135cca6922b9abf10d30c825b7605f16351c3813add5b511828718620155ab0078050000e03e0160f201040035026020338bd756a6803ae6056efc0d3f448ae6a1a619,
  0xd988303eacd55aa35380fc2186c093a50ce39c4f00f0002003e8750c41b0718eb1b508c0900005da8b52ea401e001af3716937d80400000c0baf7e196af6d450e30c40d7b56610d55a8b546a4d4fa940380007005802079,
  0x2d8180128000fa06c4001605c0181ab741440edd006f4503f476b8509e0b71db872a22043bc2518b1bcb990998f23cc6817000c858a5a7bb0d94098000a183db2b5db73762dc5d76280480008000a0181a87dc32c96e9def,
  0xba61880400f6e8048128a2076e80fb06f1fafd1c29fd09e0b71dba922190dc00a37b085044028b7175c0b81300e001aeb47bea0a0005b96cb69d8d01702e0001c0800fa0581a89b0d80ac33bbf17a38c0d3f4c8991f24be0,
  0x77c0b51d910948e006481200001802b57d016d6e15ab6e8dc450e240d38f5bab5a6a9702f1df50d6cf59fdf4ba4cbc0780000c0b80283502c2003e81bc339e6f73256ae1b2dadc2b5607f165de6ecd45ebbb3d4182803b41,
  0xc339e6f75ab0d8d5d9280728e03eda01211ba66e6808c601a5ad345bf201c0002e00a0180b08006a0103e81b28fa02e9e070118c3120100d38f5ba8a2076de5aa5c07407d85e86f13cc847ebdf0ece14709fd50aa045f84f,
  0xd2e80fb0bd0de8a11307b1fafd03b385ab51a05f84f05b8edd4b872a390c181fca56ee4dc18498e800c6d52a22b680380005c018a3e206d7a6996e226b58c1ac8120240000280670d7db4cb497fa0480008005c01adadc2,
  0xd2e80fb06f4508983d8fd7e8f7dc2d5a8d0a1427b0dc76ea5c3be5c860c34e1fc0daee40980000c0d40d8800fa1e43e01605c26f3cdeeb5770ada807c381cda8e2cb8051d830126e8dc6d408e642c280835ab722881ddd6,
  0x8a205f165de6ececf05319ba6d059e630ba2de81b807000014170790f8c19fe94544cb1d8c9fcc1b8c1a4817000018028350360104007d05c1e43e09b02d796d5b51c5851d833fd28ac6706b206936e6e230a020d685103b,
  0xb7b87029b5eb5c0a00003f0c205c0002e00a01ad5e79bdc01dab03fbb58b34f3767af982ef5eb6216d5b8b2dc4001c0008002c0d40d80505d9e6f761900e15c3fb10bca04f0e08c09c1b04b8a2076101dcba00de0e90da07,
  0x600034063d058001bb351119a031e82a0002000302e06a1f403817c336ac0fe2cb7e0a5bb3510516f70e5ac0a62382706cb696b9a08a2c36e80738551300a00002e00a01aed5e5682c42e85f112ac5d9a5b4052001bb351,
  0xc76ea488380146f3d86be50540c340069059755ad2cb8cf870fe00f77225c078000fa0d44001b136058170790f80ec378a27403f5c284fc76ea4fe82d220e0051bd83ecfd321b874518644607b6aed6ad7c680da0c1dc9fc,
  0xbe319c3f8130260000302900e05ed580fc61710460536c16b40780000b796e13100537b7580290000183e88006a0100d82e0f21f00b02828e01c0be19b56c18082641440ec29ba03ec1bd135b4b723f5efb853faa142782d,
  0xa0ab0c80769cd5ef7dd528e51633dd301f8931837705804c000086922570680f000018175ab00e05c1414705203dbd013c38231af68004f88daa007001a671882a0000180280f05201c0bdab6c0d4413b596bd75ad7b27,
  0x6a06ef70926ee1e2dadf70ae034243390800f426e0a740ecdf45f01340dc33c560761bc1400000c0b803dab05404f0e36004f6b42981711ad04fbdbeb88dddbd35913a04c00006b6801c48db96e37dc4ab49c1a05c0002e,
  0x102ee409e79bdcc42fbb39c14ecef803a1f4f3426b4909015dbd07803f865a0aeebb4d44145dd64f82d09aa5109154691a092b088c91c620408a8e4b82080a0000066c6dc710029000018143696c78801400000c0584d880,
  0x396ce6e983200001adadf712ac83068300017bc03829bee0a0650280001f40b01b1000183e07905c0d40289bc396ac03def0536d40684007ae81f409a0ce0ec3787617ef45c28fd3fa7d9efbbe2540b488380146f3d7db87,
  0xa0d40b0800fa1e44d81b683769a8db7c601ed770783ec2f437a137e9949d28670ece147e8a21042fc279fd05b8edd491030b90dc00a37b0f3d14afb9a955c862083311728e05238b10c1e00000c01403817060d8f10605,
  0x7e8e9433b851fa13cfe82dc76ea48864370028dec02fb6ad8f103696e97d6d434b67ec7590b1422775dd9b47c157441e3270500000d8381001f40b0351361ec1d82b0ceefc7b0ef034fd322647c92f80c20330660003e02e,
  0xc60ddc1601200001802e42685881feb713960cc006236ef8b7123516e204809000c137f2fd009684d1d9f6230640001700506a0584007d03601ad5e1c6c004f3cdeec3201ef781f0500c9a0ddab897af1805e0667d85e86f,
  0x6a78b40788d67f7e80780000a01f0c81269cd5c0b813cf37b992dd301e03c0002ebde51f126306ee0b00b80000a01809e79bdd86403dabc38d801403228a05c180126d60cf028120000b8a3812d000480002e28e049bd624,
  0xb68cd00900000c0b802807b56d581fdc5bd9a79883d7bda03c0002e1362001a81b02c01ad580701ed581fdef03fa79eb84c01a1001eba07d00e84d02f0cf8c01dbb9052083040ca00e00003e19024d39abdef02edeb11b77,
  0x6983707ebe8bd56fae09fd13515f3cb510ce1d8408510c8ecc1dbb96f8ef9e8ddd3ec1bd142cf03cfeb05bdf8d0441240187015e1f882283e0780000500cc42f8dd062e256da3340260000280600f716f6310be37418b895,
  0x1041245f89d3fa7d837a287d0ee5df3d17bee1567a852540b488380146f3ea1b0d59af940f00000c0144d83502c0b84000403206c3edef02403f0c807b5615c09dd9ba6ec0068480f0d399c84007a1370e60ac1ae81ad320,
  0xc87a710755326ab6a6554c216636878280000180287d06a26c0b08005c0100d87902403f0c807b577bc0f5ba80b6d5a76796c787039deec41815ad3696e8ce6e1df5b5174d9085e089706e939f74a19c3b35168c3f45103b,
  0xba4cb592e200e6dd2fada863a0bc0000600a1f01a82e0360103c8161001f6da807b74c2807e19b576d1b4b34b837c5830108cec945103bc38e80fb0bd0de8a11335a6a23f5fa3df0ece16ad5c3baca145f84f61b8edd4be5,
  0xd6d403dba01f6ac183796b5870195b8baec50198006a6d9d9f5f5064002e1dea6240c00000600a04807dabbdd74314b390a77893202f00001ada807b7404807dab0500bd9a6206c6cb41b03905000002806b6a03f0cdf1,
  0x7403f437b8509f8ef21ba93fa0b488380146f6007e19c3886c363df50af3d86be570e069133cd60d6d5850070a6c8548da7b86db5bcb44503882fcc62b221d5119954089e80a4508974c40085238c74cda57188e0d000800,
  0x70e19040bf4c862f43b0bf77c3711322879ad32da807b74c2807e19b5787036032436006dc35d6f0b4efadfa84970dda3741cec6c5be20be8051118710020003e07902c1f41a82e00c2000201903651c160100767d9fa0a2,
  0xc76ea48864370028de7b0d7ca005b035a4ccbeefadc3bd4d9d90a3b06f60569adaa57548da192a300bc0002e02c1e40d8351001f03e8060080640803b3ecf7d4286f144e807eb8509f8edd49fd05a441c00a379ec35f2bd8,
  0x6ec46e92d3490349da4a80291a2108180455e00c00000c0143e02e06a0584007d0360103c81e05174eda807b74049855ab05e0cee934c681791830101440ede6ba03ec2f437a2844c3f5fa3df0ece14fea8517e13ddf02d,
  0x2c1e4030351000143e01b0080640f01205e01edd5b5b68da6e08100767d9efa850de289d00fd70a13f1dba93fa0b488380146f3d86be570e2045e87617eef9fa01a44c8a1ba028ba6c2ad5b606b4d46fada8b877a9a633e,
  0x361f2eb80fc33870363851fa7f42782d220e0142b0a00f82d9adea5023e1b6d910a11993d01433682eefc4daa5174e31d315200e4400300001802db5b68dd2e981200f6adaee2abeb70ef534c63574afa32f0440001707d,
  0xb68da5ba5c160c0405103b79ae80fb06f4508987e8ed7e8f7dc29fd09e0b71dba970e4432187770028dec3cf61a0630e34e06486c16014ba400dae822b5000c0007d1002047eb4c1b8192128140001e41707d06a20002019,
  0x70a7f42782dc76ea48864370028dec207030ee4068972a18726280b0a8d68c05f513adbc018000360d44002e0f21f00803b44cc19639fc0300000307c05c0d40b07d10006c3c80503c51c0900fc3201ed5dbab6a0a2e982f,
  0x276d4141cbbdf881b1813000014030910cb88303b636817bee981305007800007bb36e80980b000014030351001f40d81613604807e1900f6ac0f003027766e9dc66338359034c6816d2e08101440edd01f60de8987ebf4,
  0xbdb736e301fb560cee6001698d82fd0010000b80280600601ef6341b8d6d74cdcd03f765b49a6b680cc0900000a0b801807bd8d074cdcdb8d6e6ec0330160000281200602c0f5b9bb004ee9833640c670680300001805803,
  0xb98d300180000a0b81a8160700183e88000603c03decbb2d074c81fb8c026e6df0b6a04b16810030289dcba01403f4499a170e006da3741da1dc0a5fbb9805593e1c0020000300505c04805807bb203c01dec68202716e99,
  0x4d6f00380005c00402dedd337bb14dd0b9e515a0b1fbb56f59f8030000140300f00200d885eebe38a58bb37b5d6d30db2b6696b6fbb1e63373c0080005c0180080301f86403dc5b6ad074cded65ac9710073bf8cd1ba5f5,
  0x7723f5ef87670a11d639fd50a2fc27bd105a441c00a379f4c586a937ca00c000381001f40b0351361d42b82b0ceefc5e8eb190069fa644c8f925f01502ed0180580000a005885f162f7b5ebdeec53a7ad761b6576b70e322,
  0x6836bafc61b6576b70e3226b4c9edbbc8bcc7dc2194700600002806136058400350081f40d879002c42f8b37006c66f7629b4cc5ef6e9900f1d19c5aec1186d95b34b5a153103220162881d8457407d85e86f44c101f403a,
  0x2b7d850210ac0eddca06450b3d4652401e00017005bb4d5b0c80366e01d92b2bbdd7b6f162904ed81aede7d32e98465ba01600003003b5f6ab3cb34bdd881968070000b80080600ac42f75edbe38a74cb1700776af1653,
  0xba579233b25062b7f0e5aab74d8196e206e2dd2fada863a0740902b0ceefc5e81a756fd1460230160003e07906a004170800361f40b2df6142881dba017a1bd032281fa1d9c28bf09f53f1d8120001f03c88006a06c0b02e,
  0xd4ac9753e1dd50cac055e46ab6e807b42b938318e00a0000b802dda016d040f947d337b401e19054c970e007bf9732f234c06372efd5ba64c03ee506968a04c000050f21f00303806a2000b02e00376801df86ad86405df1,
  0x77253232201e0001701606a0044009b01400da0e09d3207ef68100300442e8a2773725e6ba014056c2c31c41d830311644290b00580000c0b80280100776805b41c13a664d01fbda51ce1813234d5b4fd8cd44cb751e18,
  0x1e1f9a6867bde0ed030420196eb160566ed8c2dc37a01e00003003c32c970e5aa6c0cb6d46206e803c0002e00c004050030177e1ab61901f9e6f7325c396a9a8b606b4cb6dbe20644dd2d400b000018170010177e1ab00a,
  0x3ec1bd033b97e8f7e2b28c0349980156a56caba988130002001a81b00226c03679bdc1740580a0061f9a6b9f74a19ef781fd3c0ed8c3d740c108065ba14056c2c05641c073186081620300008006a06c00e79bdc02c05003,
  0x17a069d5bf458ea313ba38ac0030000790f80d4008800361f40b3065be2881dba017a1bd032261fa1d9c28bf09f53b1d8140000d40b01b1000040201900603d9100a0199e6f761964b871a8dc00881e1cfba50ce2081d849,
  0xf80e01a88002c01000b065be0ac33bbf17a069d5bf458ea313ba38ac003c0000600a1f03c83806a2000b0040039e6f72df01400c07b2201986592e1cb5401da8b6065b703100316e97d58fdd263a04ef7b060280ac33bbf,
  0xd3207c078a2076e80fb06f1fafd1c29fd09e0b71dba922190dc00a37b083809bb92b60530634b63972d9bdcc6796def5b440180004009b0c45910a42c0280003c87c0360d44000101e0ed1320660cb7d63a8ca4604c00079,
  0x69acb98e32dc1986192e1d6577300a82b0ceefc5e8d1034fd322647c92f80ad8ae0380001a87d0362000b3611440edd006f1fa39dc289e09e1bb1db8702a000030351001f40d8161360040280b0159e6f705d0197e041e09,
  0x1e58402200006e288210002000d01a000016ed01e0002002b81d0000044001b006032e4b22b4c0282ec670391d2f7e9eb7f6f43c3d7878dda3581c000004030381001f40b0351360323385d007726d300ac13a640f896,
  0x1f47e83f00006dc003e0000113d03c000016f6039000014a28380000b9a08370000058c036000059dc8340000d451033000016f4832000016f88310000e28082f0001e58682c000014d302b000015d802800020036023,
  0xb20000360700c00002dd30ae0003e880c861580009b2ec15400006c0a14400006c301400001b70a13000006bf012c00001644128000015181240007c0021e56f847000005030460000d4fe8450000d5d00440001f45f842,
  0xb7ac3300002d8ec0b000136590328001364643200000b7943180000b790300001360581abe8032000400780080000c80400200801000100f7c2f80000aff42f00005c8a02e80005cd582d8000f20b83e30a0b4000172cf,
  0x6a96eaf040500e000170010480040000105c170208000021041d8001361b41a8000360d44003b0360003e8800ec13800035100138088000020440700000a0380280005c51c35000100188310001001d43480010020434000
]
private def chunks0RR_13 : List Nat := [
  0xce06c3784c07e114fb05f09c109df12a05a4401f387075865a761c04d6f0255bdb5ad502583707210405000bdf6fe0280700000c06007bdfa7adfc050060000e03166e00c065c909402c195a60151d19c61900f6b425b57,
  0x68010000070038b031b7604d6f6d604a0020000381dc337bc0684869c0102003d09b8702203f0321144d06709c06c1a0423ec1bddf3d10be1309502d70e4403403e1460280f03700212c0080000f7bc0684007a1100c89a,
  0x2cea48805607c28dec3cf4360b01103b04200829004c600205303409358296aae0040000d86f0661101f84c09e059d484505a4401f0a37b07d9fa056034119e6b39cf37b82385a0bb530cfcf038269c17d240c87902c814,
  0x68d080bb4900cdc6d50a600e0018cdd90c6d080700f0278c01a34900cdc6d50a6008001eb803bdfa7b0c801cf211c1b083bdcecc2be0a67376716063684dd9a8e1c0460941981b0887d83784607efd02f84c08a0f02782d,
  0x3c02ad7e1c632d81ea60db5a45da004ac5b6dc21e850160000f61969d8b5bbb55b5c09c29b5db700280067908eecf05319008ce40381ec5a169a00066d36a8128a60360d02305d092166920080000119cb1901c03c09839,
  0x160300a00b00005829814b5cd540a000c32d3ad6a646a60140b00009414ed65aeb72d45acdb702800005bd70060081c05ec3202025daf0a98718cb60c1a09ed6b4064012adcdb76b2030003d70060081c05ec320202586a,
  0x3c0080000207012deb8030bc1ab0c80801776431805b5e1530e319bc6d8306827b5ad259384a0cd6ddea00300186425b57d00032d6a646a801402800c3212829dc9b5cc6408e0d02a030003d70060081c05ec320202586a,
  0x397c00183706c0e00f0390c221e1e5c9bdedd806e602261001e8660880a40c89a0ce06c1a0200a195004000d1646af681c09615c2d81e07225af7dde6720a06560d2276e5a63546417f9c10030000081c04b007a2c2d896,
  0x64ed6b42e87beb6a6dbe896de12adc68a01a000015ed0380042b808c337bf195de7300a19c847c1a145b1daa01a1219004007b6e4220ca0320e44d05a0ce06c1a05d0921669200b000020015ed0380d81c001002000015ed,
  0x56ddda060bc7b75f068066bada6d5025024d08088006f20c2e184ab50049b781200000af681c00215c0461969cce6d50516c604400002bda0703180b0d40042b84b011866f8319c1ad31a0320c5a182dcb4ed0187021b60,
  0x380042b84b0117c00f03900b6bf0e3196c183413b4964e1980280001600af681c00215c046190220781c80f02601c19834c1a145e6844140161a4e306d60d5abdaa01e00005802bda070008570960230c80e0c603408e2d,
  0x280e00c0000203500b000016f680a0000040f8080000074c8050000070480200000af681c0100042580f00a02c3180a01b6bc0080000a03c05802bda070008570960213204a0196b02a35ab6e02c0000f0161a8015ed,
  0xca03ad302a65c88c348558600180000c010004028030c70071682b6ef82eebdcb690010000050180200100d00202801e1905401003809c5ad00035fb6d2d56d50030000340106201e00006005003734068000140043f80a,
  0x100000380d004d08010000080301c8070000100f0060000100300400000c0280101a0080500801c0400c02ab920d1a684a00d6a85361d02b73305dcb690cfedc0060000040400201a03c020100661100c034140f342c214,
  0x10060170580100000802801b960040000400a006e60030000080180667e0080000900e035a48040000080400b008300010000040131800900000805e80
]
private def tree0RR : CTree := CTree.leaf 11 11 2047 63 2652 103 (tags0RR_0 ++ tags0RR_1 ++ tags0RR_2 ++ tags0RR_3 ++ tags0RR_4 ++ tags0RR_5) (chunks0RR_0 ++ chunks0RR_1 ++ chunks0RR_2 ++ chunks0RR_3 ++ chunks0RR_4 ++ chunks0RR_5 ++ chunks0RR_6 ++ chunks0RR_7 ++ chunks0RR_8 ++ chunks0RR_9 ++ chunks0RR_10 ++ chunks0RR_11 ++ chunks0RR_12 ++ chunks0RR_13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0RR : checkSymTree 946323 453408 autsM0RR autsA0RR autsB0RR specs0RR (cubeToCls [(43, true), (71, true)]) tree0RR = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0RR : Refutes (946323, 453408, [(43, true), (71, true)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(43, true), (71, true)] hc specs0RR tree0RR autsMOK0RR autsAOK0RR autsBOK0RR check0RR

private theorem close0R : Refutes (946323, 453408, [(71, true)]) :=
  splitEdge (i := 43) (by decide) close0RL close0RR

private theorem close0 : Refutes (946323, 453408, []) :=
  splitEdge (i := 71) (by decide) close0L close0R

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro pr hp
  change pr ∈ ([(946323, 453408)] : List (Nat × Nat)) at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ofRefutes (a := 946323) (b := 453408) close0

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1.closes
