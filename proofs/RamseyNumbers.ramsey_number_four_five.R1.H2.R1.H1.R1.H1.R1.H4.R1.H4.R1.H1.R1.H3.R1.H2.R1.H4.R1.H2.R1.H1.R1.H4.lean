import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy and contributors, H3 graph checker and soundness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/35a2b9cb62597dc85b7c29e289cff78d3b115ee3/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e9d1f0c6f99790afbfc6ab9d94d7b253d721b44/proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.lean
-- 24頂点のグラフに対する既存の検証器を使用し、下記の分割の辺順と判定条件に合わせた。
-- https://github.com/lefttosolve2/open-math-agents/blob/9289651bcc2e394291182ca34dda2ad0edd8a45b/reductions/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H1.R1.lean
-- 条件を固定したグラフごとに導出を生成し、Leanカーネルで各節を確認する。

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4
open Finset SimpleGraph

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
private def autsA0LL : List (List Nat) := [[1, 0, 2, 4, 3, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0LL : autsA0LL.all (isAutWord 7 480904) = true := by decide
private def autsB0LL : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0LL : autsB0LL.all (isAutWord 7 1755936) = true := by decide
private def specs0LL : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0)]
private def tags0LL_0 : List Nat := [
  0x49671000416710005d471000494710,
  0x51871000498710005d671000516710,
  0x51c7100049c7100049a710005d8710,
  0x5de7100051e7100049e710005dc710,
  0x5e671000526710005a471000520710,
  0x496810005d481000494810005ec710,
  0x49a810005d8810004d881000498810,
  0x5de810004de8100049e8100049c810,
  0x5e681000526810005a4810004a0810,
  0x5949100051491000354910005ec810,
  0x3d8910005969100051691000496910,
  0x51a910005989100051891000498910,
  0x5209100059e9100059c9100051c910,
  0x5ec910005e691000526910005a4910,
  0x5daa100051aa10004daa100049aa10,
  0x5a4a10005dea100059ea100049ea10,
  0x49cb10005eca10005e6a1000526a10,
  0x4a0b10005dcb100059cb100051cb10,
  0x49ec10005ecb10005a4b1000520b10,
  0x5dec100059ec100051ec10004dec10,
  0x526c10005a4c10005a0c10004a0c10,
  0x51cd100049cd10005ecc10005e6c10,
  0x526d10005a4d1000520d10005dcd10,
  0x526e10005a4e100049ee10005e6d10,
  0x526f10005a4f10005ece10005e6e10,
  0x527010005a5010005ecf10005e6f10,
  0x454618005ed510005eb31000569310,
  0x49661800456618004d461800494618,
  0x498618004586180059661800556618,
  0x49a6180059861800558618004d8618,
  0x45c6180059a6180055a618004da618,
  0x55e618004de6180049e6180045e618,
  0x5a4618005e26180056061800460618,
  0x5aa618005686180056661800526618,
  0x496818004568180049481800454818,
  0x49881800458818003d881800516818,
  0x51a8180049a8180055881800518818,
  0x45e8180051c8180049c8180045c818,
  0x5e2818004608180051e8180049e818,
  0x5688180056681800526818005a4818,
  0x594918005549180049491800454918,
  0x458918005969180055691800456918,
  0x598918005589180051891800498918,
  0x59a9180055a9180051a9180049a918,
  0x51e9180045e9180051c9180045c918,
  0x5e2918004609180059e9180055e918,
  0x5689180056691800526918005a4918,
  0x51aa18004daa180049aa18005aa918,
  0x49ea180045ea180059aa180055aa18,
  0x5a4a180059ea180051ea18004dea18,
  0x49cb180045cb1800566a1800526a18,
  0x5a4b18005a0b1800460b180059cb18,
  0x51ec18004dec180049ec180045ec18,
  0x4e0c1800460c180059ec180055ec18,
  0x5a4c18005a0c1800560c1800520c18,
  0x4dcd180049cd1800566c1800526c18,
  0x5a4d18005a0d18004e0d180059cd18,
  0x51ee180045ee1800566d1800526d18,
  0x526f18005a4f1800526e180059ee18,
  0x56931800527018005aaf1800566f18,
  0x554520005145200049452000454520,
  0x556520005165200045652000594520,
  0x518520004985200045852000596520,
  0x51a5200049a5200059852000558520,
  0x49c5200045c5200059a5200055a520,
  0x55e5200051e5200049e5200045e520,
  0x5a4520005e25200056052000460520,
  0x5aa520005685200056652000526520,
  0x5947200051472000494720003d4720,
  0x3d8720005967200051672000496720,
  0x49a720005987200051872000498720,
  0x49e7200051c7200049c7200051a720,
  0x5a4720005207200059e7200051e720,
  0x454920005ec720005e672000526720,
  0x596920004569200059492000514920,
  0x51a920005989200051892000458920,
  0x59c9200051c9200045c9200059a920,
  0x5209200059e9200051e9200045e920,
  0x56892000566920005a4920005e2920,
  0x59aa200051aa200049aa20005aa920
]
private def tags0LL_1 : List Nat := [
  0x59ea200051ea200049ea200045ea20,
  0x45cb20005aaa2000568a20005a4a20,
  0x460b200059cb200055cb200051cb20,
  0x5a4b20005e2b20005a0b2000520b20,
  0x51ec200045ec20005aab2000568b20,
  0x4a0c2000460c200059ec200055ec20,
  0x5a4c20005e2c2000560c2000520c20,
  0x5a0d200051cd20005aac2000568c20,
  0x568e200051ee20005aad20005a4d20,
  0x569020005aaf2000568f20005a4f20,
  0x454628005ed52000569320005ab020,
  0x496628004566280051462800494628,
  0x518628004d86280049862800458628,
  0x45e6280049c6280045c6280049a628,
  0x4a0628004606280051e6280049e628,
  0x56662800526628005a4628005e2628,
  0x4d4828004948280045482800568628,
  0x556828004968280045682800554828,
  0x558828004d88280049882800458828,
  0x55c8280049c8280045c8280049a828,
  0x55e828004de8280049e8280045e828,
  0x5a4828005e2828004a082800460828,
  0x5aa828005688280056682800526828,
  0x49ea280045ea280055aa280049aa28,
  0x566a2800526a28005a4a280055ea28,
  0x55cb280051cb280049cb280045cb28,
  0x520b28004a0b2800460b280059cb28,
  0x49ec280045ec28005a4b28005a0b28,
  0x460c280059ec280055ec28004dec28,
  0x5a4c28005a0c28004e0c28004a0c28,
  0x4a0d280049cd2800566c2800526c28,
  0x45ee2800566d2800526d28005a4d28,
  0x5a4f2800526e28005a4e280049ee28,
  0x52702800568f2800566f2800526f28,
  0x494730005eb32800569328005ab028,
  0x51673000496730005d4730004d4730,
  0x4d873000498730003d8730005d6730,
  0x5da7300051a7300049a73000518730,
  0x4de7300049e730004dc7300049c730,
  0x5a4730004a0730005de7300051e730,
  0x5ec73000568730005e673000526730,
  0x5daa300051aa30004daa300049aa30,
  0x5e2a300051ea300049ea300045ea30,
  0x45cb30005eaa3000568a30005a4a30,
  0x568b30005a4b30005e2b3000460b30,
  0x49ec300045ec30005eab30005aab30,
  0x460c300059ec300055ec30004dec30,
  0x5a4c30005e2c3000520c30004a0c30,
  0x51cd300049cd30005eac3000568c30,
  0x568d3000566d30005a4d30004a0d30,
  0x568e30005e2e300051ee300045ee30,
  0x568f3000566f30005a4f30005e2f30,
  0x5ed530005eb3300056933000569030,
  0x5daa380051aa38004daa380049aa38,
  0x526a38005a4a380059ea380049ea38,
  0x51cb380049cb38005eca38005e6a38,
  0x5a4b3800520b38004a0b380059cb38,
  0x4dec380049ec38005ecb38005eab38,
  0x4a0c38005dec380059ec380051ec38,
  0x526c38005a4c38005a0c3800520c38,
  0x51cd380049cd38005ecc38005e6c38,
  0x5a4d3800520d38004a0d38005dcd38,
  0x526e380049ee38005e6d3800526d38,
  0x526f38005a4f38005ece38005e6e38,
  0x56933800527038005ecf38005e6f38,
  0x4daa400049aa40005ed538005eb338,
  0x45ea40005daa400055aa400051aa40,
  0x5eaa4000568a40005e2a400049ea40,
  0x5e2b40004a0b4000460b400055cb40,
  0x4dec400049ec400045ec4000568b40,
  0x4a0c4000460c40005dec400055ec40,
  0x5eac4000568c4000566c40005e2c40,
  0x526d400055cd400051cd400049cd40,
  0x568e40005e2e400049ee4000568d40,
  0x568f40005a4f40005e2f40005eae40,
  0x5ed540005eb3400056934000569040,
  0x45ea480059aa480051aa480049aa48,
  0x5aaa4800568a48005a4a480049ea48,
  0x59cb480055cb480051cb480045cb48,
  0x568b48005a4b4800520b4800460b48
]
private def tags0LL_2 : List Nat := [
  0x55ec480051ec480045ec48005aab48,
  0x5a0c4800520c4800460c480059ec48,
  0x51cd48005aac4800568c48005a4c48,
  0x5a4d48005a0d4800520d480059cd48,
  0x45ee48005aad4800568d4800526d48,
  0x5ab048005aaf4800568e480059ee48,
  0x526d50005a4d50005ed54800569348,
  0x5aad5000568d50005e6d5000566d50,
  0x526f50005a4f50005e2f50005ecd50,
  0x5aaf5000568f50005e6f5000566f50,
  0x5ed550005eb35000569350005ecf50,
  0x5aae5800568e58005a4e58005e2e58,
  0x5a5058005e3058005ece58005eae58,
  0x5ed058005eb058005ab05800569058,
  0x526f60005a4f60005e2f60005ed558,
  0x5aaf6000568f60005e6f6000566f60,
  0x527060005e3060005ecf60005eaf60,
  0x5ab06000569060005e706000567060,
  0x5eb36000569360005ed060005eb060,
  0x566e6800526e68005a4e68005ed560,
  0x5ece68005aae6800568e68005e6e68,
  0x5e70680056706800527068005a5068,
  0x569368005ed068005ab06800569068,
  0x5a4f70005e2f70005ed568005eb368,
  0x568f70005e6f7000566f7000526f70,
  0x569370005ecf70005eaf70005aaf70,
  0x5eb37800569378005ed570005eb370,
  0x9906201005ed58000569380005ed578,
  0x99462010b9062010b1062010a906201,
  0xb9462010b1462010a9462010a146201,
  0xb9882010b1882010a98820109988201,
  0xb4e22010aca22010a4a220109ca2201,
  0x99ca3010bd083010bc883010b522201,
  0xb9ca3010b1ca3010a9ca3010a1ca301,
  0x920c4010bd243010bd0a3010bc8a301,
  0xba0c4010b20c4010a20c40109a0c401,
  0x9c904010bd0c4010bc8c40109c8c401,
  0xb5104010b4d04010bc904010ac90401,
  0xaa4e50109a4e5010bd244010bd10401,
  0xbd125010b5125010ba4e5010b24e501,
  0xaa506010a25060109a5060109250601,
  0xac9060109c906010ba506010b250601,
  0xac9260109c926010b5106010b4d0601,
  0xbd126010b5126010b4d26010bc92601,
  0xb2507010aa5070109a507010bd24601,
  0x9c928010b5227010b4e27010ba50701,
  0xbd248010bd128010b5128010bc92801,
  0x72883110628831105a883110bd24901,
  0x6b0831107ac831106ac8311062c8311,
  0x628a31105a8a31107b4831107308311,
  0x7aca31106aca311062ca3110828a311,
  0x62d431107b4a3110730a31106b0a311,
  0xab14311073143110b2d43110aad4311,
  0x6b163110b3943110ab943110b314311,
  0xb3563110ab5631107b563110ab16311,
  0xab983110b3583110ab583110abd6311,
  0xac1e3110ac1c3110b3da3110abda311,
  0x62cc4110728c4110628c41105a8c411,
  0x730c41106b0c41107acc41106acc411,
  0x9ad4411062d4411083cc41107b4c411,
  0xab9441109b944110ab144110aad4411,
  0x9b1641106b164110ac1441109c14411,
  0xab5641109b5641107b564110ab16411,
  0x9b984110ab584110abd641109bd6411,
  0xac1c41109c1c4110abda4110ab98411,
  0xa2d451109ad4511062d451109c1e411,
  0xab145110a314511073145110aad4511,
  0x9b1651106b165110ac145110ab94511,
  0x9b5651107b565110ab165110a316511,
  0xa3d651109bd65110ab565110a356511,
  0xa3da5110ab985110ab585110a358511,
  0x62d46110ac1e5110ac1c5110abda511,
  0xab146110a3146110b2d46110a2d4611,
  0xa31661106b166110b3946110b314611,
  0xa35661107b566110b3166110ab16611,
  0xb3d66110abd66110a3d66110b356611,
  0xb3da6110b3986110b3586110a358611,
  0xbad441909ad4419062d44190b45ac11,
  0xbc14419083944190bb1441907314419,
  0x7b564190bb1641909b1641906b16419
]
private def tags0LL_3 : List Nat := [
  0xbbd641909bd64190bb5641909b56419,
  0xbbda4190bb9841909b984190bb58419,
  0x628e51905a8e5190bc1e4190bc1c419,
  0x6b0e51907ace51906ace519062ce519,
  0x73145190bad4519062d451907b4e519,
  0xbb1651906b165190bc145190bb14519,
  0xbb585190bbd65190bb5651907b56519,
  0x62d47190bc1e5190bbda5190bb98519,
  0x73147190aad47190a2d471909ad4719,
  0xab947190a3947190ab147190a314719,
  0xa31671909b1671906b167190ac14719,
  0x9bd67190ab5671907b567190ab16719,
  0xab987190ab587190a3587190abd6719,
  0x5a906210ac1e7190ac1c7190abda719,
  0x6ad0621062d06210729062106290621,
  0x7b506210731062106b1062107ad0621,
  0xbb146210bad462109ad4621062d4621,
  0x6b166210bc1462109c1462109b94621,
  0x9b5662107b566210bb1662109b16621,
  0xbb586210bbd662109bd66210bb56621,
  0xbc1e6210bbda6210bb9862109b98621,
  0x73148210aad482109ad4821062d4821,
  0x9b1682106b1682109c1482109b94821,
  0x9bd682109b5682107b568210bb16821,
  0xab9882109b988210bb588210bbd6821,
  0xac98a210bc1e82109c1e82109c1c821,
  0x629272905a927290ac98b210bca0a21,
  0x7ad272906ad2729062d272908292729,
  0x9b5272907b527290731272906b12729,
  0xab147290b2d47290aad4729062d4729,
  0x6b167290ac147290b3947290ab94729,
  0x9b5672907b567290b3167290ab16729,
  0xb3587290ab587290b3567290ab56729,
  0xb3da7290abda7290b3987290ab98729,
  0xbb14929073149290bad4929062d4929,
  0xbb1692909b1692906b169290bc14929,
  0x9bd69290bb5692909b5692907b56929,
  0xbb9892909b989290bb589290bbd6929,
  0xa316a290bc1e9290bc1c9290bbda929,
  0x8292831072928310629283105a92831,
  0x7ad283106ad2831062d28310ba92831,
  0x83d283107b528310731283106b12831,
  0xa314831073148310b2d4831062d4831,
  0xb31683106b168310b3948310b314831,
  0xb3d68310a3d68310b35683107b56831,
  0xb41e8310b41c8310b3588310b4d6831,
  0x73149310bad493109ad4931062d4931,
  0x9c1493109b94931083949310bb14931,
  0xbb1693109b1693106b169310bc14931,
  0x9bd69310bb5693109b5693107b56931,
  0xbb9893109b989310bb589310bbd6931,
  0xbd18b310bc1e93109c1e93109c1c931,
  0x62d2839082928390629283905a92839,
  0x7b528390ab1283906b1283906ad2839,
  0x73148390b2d48390a2d4839062d4839,
  0xb3948390a3948390b3148390a314839,
  0xb3168390a31683906b168390b414839,
  0xb3568390ab568390a35683907b56839,
  0xb3588390ab588390a3588390b3d6839,
  0xb41c8390b3da8390b3988390ab98839,
  0xab14939073149390aad493909ad4939,
  0x9b169390ac1493909c1493908394939,
  0xab589390ab5693909b569390ab16939,
  0xac1c9390abda9390ab9893909b98939,
  0x9b9494109ad4941062d494109c1e939,
  0x9b1694106b169410bc1494109c14941,
  0x9bd694109b5694107b569410bb16941,
  0x9c1c9410bbda94109b989410bbd6941,
  0xac9ca490ac98a490b4deb4109c1e941,
  0x59082000510820004908200041082,
  0x538820004b8820006908200061082,
  0x5c082000540820004c0820005b882,
  0x6d08200065082000648820006c082,
  0x621020005a1020005210200042102,
  0x639020005b902000539020006a102,
  0x651020006c1020005c10200054102,
  0x532020004b202000432020006d102,
  0x4ba020006b202000632020005b202,
  0x5c2020004c20200063a020005ba02,
  0x6d2020006520200064a020006c202
]
private def tags0LL_4 : List Nat := [
  0x6c3020005c302000543020004c302,
  0x4c3820006d3020006530200064b02,
  0x6538200064b820005c38200054382,
  0x5190a0004990a0003990a0006d402,
  0x4c10a0006990a0006190a0005990a,
  0x6490a0006c10a0005c10a0005410a,
  0x4a98a0003a98a0006d10a0006510a,
  0x6a98a0006298a0005a98a0005298a,
  0x6d18a0005b98a0005398a0004b98a,
  0x6c28a0005c28a0005428a0004c28a,
  0x4c38a0006d28a0006528a00064a8a,
  0x5b992000539920006d40a00064b8a,
  0x53a120004ba120006d19200063992,
  0x542120004c21200063a120005ba12,
  0x6521200064a120006c2120005c212,
  0x5c392000543920004c3920006d212,
  0x53a9a0006d4120006539200064b92,
  0x4c39a0006d29a00063a9a0005ba9a,
  0x6539a00064b9a0005c39a0005439a,
  0x5c3220004c32200063b220005bb22,
  0x6d3220006532200064b220006c322,
  0x64ba20005c3a2000543a20004c3a2,
  0x4c32a0005bb2a0006d422000653a2,
  0x6532a00064b2a0006c32a0005c32a,
  0x64baa0005c3aa0004c3aa0006d32a,
  0x5c3b20004c3b20006d42a000653aa,
  0x5e14b0006d432000653b200064bb2,
  0x4b0630001b0630007624b0007614b,
  0x56163000780630006c0630003c063,
  0x1000f38b0c02d28b1002718b0007c363,
  0xc000000041001b38b1001738b,
  0x56c000005640000003400000024,
  0x9e4000009cc000009b4000009a4,
  0xa4400000a2c00000a1c000009fc,
  0xa7400000a6c00000a5c00000a54,
  0xac400000abc00000ab400000a84,
  0xffc00000ff400000aec00000adc,
  0x10540000104c0000103400001014,
  0x108c00001084000010740000105c,
  0x10e4000010d4000010bc000010a4,
  0xee0000015d000004de0000047e,
  0x31e
]
private def chunks0LL_0 : List Nat := [
  0xb00002bfd7bafd60ebf000aff68ec0d90b00002beda3b0160abf000afb5f2bf57c001606d1d8fafe002beda4aff5f4005a5b4963ac0800b4b692c0d80001696bdd80afa002bdda3af95f6be000b475eebe57c00168ebdd7b,
  0xadf64eb7800b45662b9d4a00168aa454a5b9520002eb5d959ac1000ab156570d810015fabdd7fb115f80057eaf9602c3d7e0015fad25a5b0d5f800580af95fac2d7e001602bed92b00002bf5a3afb612bf000b015eebed91,
  0x602c019b33702604c002fd0d35fac52fe0001a6bf5895fa002d22fd5fcbfc348690000d45c93a5e44e800012044cd2c200059aaea9ad83001522d14f6ab15654dacfa995cc0054859cb815751fa92002d1549a91520005a2,
  0x21620d7c1395fe788930145f361c0031c666670ce000b47602be89c32e0957c586000bf409d7e249614002fd026becf057e000bfd931e466a002d1d80afa2718499763c002bed8063ccd4cbaff000728e5b20396002d25a5,
  0xb1e002ac55959f638002ab555436c5000a90bf54da7643668a8942b35d6240011027ac72c40003302757b89d000bfac5b1e63c002bed7faf75f2d1da5618c58859395fec9841af8b0ecd80a927afcc580057fb475f2bdd7d,
  0xb47602bdd7fafabf0859395f0c984e2f800168ebe57d1065f57c5900001a57eda4af968c0930002964041d875e6bcc000695fb5febd8125f84e493b2dafd6400031b664668cd000b4968ebfd7b602c001b33d1704e41baf3,
  0xb240015c9ae8ab644005a3b015f44c19103ed3ec8000638ccccd2fc0015febdd80afabe04e0b82720dd88197048c21990141700017c5a55fa1a57fb260280919b33202563c5c000b015fed189c170c984e000b20be17c000,
  0x61443ed5000b4b5febdaf866c7880a0130d64e4933265e00958b96b5f4bc4435a90004949e2f05f4bc4435a80001a57eaf80289b937b3cb080e1935873c4c657c925b4e0014e29ea0169800556ab4ab6cc000afa694d3557,
  0x59b4c2d6000a9168ad62dfab2b39752e7a9747d594f857560e98d83000b7e6d51353ca8968cf89f0002ab55a5bf6b0002f87a2d3ed5810b560017e8697a2d3c0780eacd6ac005a566ccdd222cb460375f9a44000218782fa,
  0xa0abfc005a259aaea9829d5856b55050b5453da7f2ca5a13de9aadf5fe00041aff138002be5a310627041800aff5eebe580afabfd841392fa65d882ff0016959bb36ac9595205ae00168aa5d46b58aead6800b4553298adc,
  0x15f2c057daf65e0c89057fac78005485b8b7966d20a493857fa9b9cf36169aaf9ed60d654f76120017f083af95f6bdd8b63cc24be90b620c20005a2b4352166abaa60b0ad6aa053b42e6b2a25feb3969d575bf3dd652c6,
  0x43e8cdf519700168aa5d4c5ac5f40057cb015f6bd97d32e42d8810b0015214f58a9eea6d6a4f6b16002d0d835875a56350f9acb614ed20a22ae6c1800b45686875305bd48159d6958d43e6b29db06002d0affa3943d5f2ff,
  0x13c0017c06906a0e011586672ce4002f05e843887000b4a27034afd5f1691805af024c741c03567acd922b370d63c05e2f05e8ccc9290e140be9870871400017c5a51381a57e81260ec759b2450d6bd98e0bdb5e002a42fd,
  0x24cc0c502f121c4f45d33364569c4f000b4a1a57eaf8b48c000931d0700d59eb3960ecdad786b2d62804f2f121c2780009c21620d22b0b614c0ccdd87666cb45e8845e2c3cb596b0016944e33766c2e84f3223c278ad4b13,
  0x6000514d0375f8a68005a45f0271803010260501b3320460919ab195f649d6f000b44b796ed4b5ba002d154ca636b56e2ba5db514b5800b4a1a57eaf8b4820c4e300024c741c03567ace59b24566f6bc3589e61cc60f0af9,
  0xb600004e10b5f1691802fb026cd4121996415f8f23315e4918351cb2febd98e30d1104ed7d1cb0003c042af15ecc34c099b276c92d80005fa27092127634c640009c216be190014636cc8cc824676664005a4138be009a46,
  0x6335f97d9e4662919800140d4b7990335332090e5b04336c6138333176bc57b13b302c359408513ac2c4280013804d235b0638ccccd99b000272d22f8106c218006aafc04d7d9e46636c1858bb5e2bd89d981336c5d9409d,
  0x98d09ad1301010c5d59d6176002d257faf6be04e2fd61020d80014026c049c837534cc811824620cf0f22fb64a4904eb0206e002d209caff5ed7c30002804d8cafb3c82149c837620cc8120850016904e10b5f0c2041813,
  0x4e29224945e3982ec005a2a90bf6a5a153ad2663b24853400085883b482717c5a2b475fed0869a90bf6960a5a96c000a31b0269197e0373321a84293c5e22f18554c37cc042e332048c997d21366abec9210d6233929402a,
  0x490f22493ee82e4445d80061042c41869b48be2d109ca90bf6a5d4c5b9449800140269197e0376640919ab260d4214cc93c5f484d97281a3cc0411b3c0320b54e31b5e22f1851be5f649086b11616276868bb44ca6a18ca7,
  0x28cc812326b587fd8d81348cbf0cc86a10a4f1788bc615530df2dc5f484d9aafb24843588b2e17abdd80823678c2c4e9271f26ba965142de618168197f720c7d28114b47a888bb53caae904e044ca6a18bd094e4c1388d5,
  0x72d104f91119700b816cf0a293b6c491100168ebfda1afb5eea42fd6109fc5292b0550266fcd71f48555fbcd86b5986a9a07b2444002fd2176917c5a26115f2c0069b435f6bdd7fb46272a4083a965ae893000ab35804837,
  0x17abdd80a7fb132e27802e4e200085883b48be04e5a2af81a6d0b08a965ae8954c6001566b29c0120dc0a332048c9ad61ff63604d232fc3321a84293c5e22f1851be6021716e3355f484d970bd5ee72886ab944d48e8f511,
  0x63000085883b482717c5a2a96c000a31b0269197e0373321a84293c5e22f18554c37cc042e2dc394cc81233564cbe909b2e5020a9cb2de0016904e2f8611685800140269197e06a10a0dccc93c5e2cc81233564cbe909b2e,
  0x66abec9231b5e22f18510d622c2d80823679448b58bb2234814f50d9c8b798c224a294a016819906c669606f1442880010b611128b69838bcc640010b106c213a8a28aaf4cd00a20016904e2f8b421a5800144e32e28a02d,
  0x48cbf01bb32048cd59306a10a6649e2fa426cb940b01046cf1788bc616275954b8906890fa52e176000858831396917c5a25fa1a6d0d7cb47532a5b000ab3594e00906e0519902464d6b0ff86a10a04d232fc3324f17d213,
  0x48cbf0cc93c5f484d9aafb248c6d788bc61443588b01046cf18589d654cb85da8925e0b8545149db39a6baaf59e7d273d3981232955aae29363a089d94161f27bbe459486e7b0ca00020d845a4138be2d0afd572c000a013,
  0x46cf18589d6547299728925e0ba8a4e69aeabd679f4a73024a4c113b280cbbc4575a6240c4248de9848880061042c4189cb48be2d157fb435f2d1afda975316e2cda22c002acd65380241b814664091935ac3fe1a842813,
  0x9be6890da76859090005a15007d241b1800042c41d7c1396917c5a2b42bf584580afa1a6a454ba98b7166d116001566b29c0120dc0a332048c9ad61ff602170350850269197e199278be909b355f64918daf1178c2886b11,
  0x3e54827229e14400085883af8272d22f8b4568ebfda10d35f6bdb085fb532a5b000ab3594e4e3a5a0241b814664091935ac3fec042e01348cbf0350853324f178b355f484d970bd5eec6c5e30a21b20c5292b6b9024148fa,
  0x75a0a414800af95f57e8712de73de6c2400020d8409cb48be2d15a1af9532a5b000ab3594e037028cc812326b587fd6e06a10a04d232fc3324f17889f66ac0411b3c178c2c4eb2a5f484c512cda2232a96d1f5844458c424,
  0x9da0b81480021620d7eda2af8272d22f8b47602beda10d2c002a80906e0519902464d52ed61ff6035302e2dc0d421409a465f86649e2fa426cd57d924636bc45e30a21ac4411b3ca5b44888acd8cb4444798903345212483,
  0x61042c41da2af96904e2f8a901a57eda106ec000a332048c9aa5dac3ff530350850269197e199278bc44fafa426cd57d9246362f18510d622c0411b3c616275970090ab3594e0a21261e0568291951d80cd144489fd38cb8,
  0x636bc45e30a21ac45970bd616d7dd90781940017e90b10768abe09c5f1692a40376000519902464d52ed61ff63604d232fc3321a84293c5e22f18554c37cc042e2dc5f484d9aafb248435889ca616e69a6acd0f0ec851000,
  0x13aca9970bd5ee6b91227f9702a0968a231232966d116feae49845385ea78eb50d9c8854fa3a70311be4ca48222000858835fa2717c5a2b495218054b6035302e037028cc8123260d421409a465f86649e2fa426cd57d924,
  0x3324f17d21365c2a1448ca4e200041d7c138be2d25a2611686d1d7faf7602be90ba90bf434d4ca973594e0376000519902464d6b0ffb1b0269197e1990d42149e2f1178c28df3010b8b717d21366abec9210d62208d9e30b,
  0xbf43480b0160017e869a90028050005f027004809000bf43480700e0017c09c00c018002fd0d2010020005f027001002000bf434801002002d0d25b050900009c5f1692bfda306e04d800146640919ab260d4215232fc,
  0x400003481e03c0003481d03a00034d48038070002f803606c0006903206400069030060002f802e05c0006902c058002f81380540a800138be00a0140001a57e8120240017c09c020040000695fa038070005f02700680d,
  0x1a422044000be021843000be0210420001a420040000be01f83f0001a41e83d000be01e03c0001a6a40390720017c0380700003483506a0003482d05a0017c02504a0017c02404800034822044000348210420017c020,
  0xbe17c000690bc178002f80ba17400069a9016c2d8005f01642c8000d35202b857000be02b056000be02a8550001a4298530001a428851000be0280500001a42604c000be02584b0001a42504a0001a424048000be023847,
  0x102002d1d7c0fa1f4005a3af81f03e000a901e03c000b475f03987300168ebe06f0de002d1d7c0d81b0002f80d61ac002f80d41a8000690ce19c002f80cc198002f80ca194000690c618c002f80c4188002f80c218400069,
  0x1662cc005a3afe2c458800a902b456800b475fc540a800168ebf8a514a002d1d7f142284005a3b0026c4d800b476004c09800168ec009512a002a4093126002d1d8011e23c005a3b0022c45800b476004488900168ebe081,
  0x1f6002bdd7d1f43e80057bafa3d87b0006103c879000af75f4788f100168c738e7001520720e40015206f8df00168c6b8d700168c688d100168c670ce00168c658cb00168c618c30015205f0be00168ebf8b716e002d1d7f,
  0xbf492124000bf490120000bf48f11e000bf6a411c2380017e9192320017e91522a0017e9122240018410c218002bdd7d2124240030820c4180057bafa4148280061041082000af75f481903000c22a40ff1fe001840fb,
  0x2ae55c0057b2a654c0057b29e53c0057b2985300057b2905200057b2825040054827c4f80057bafe4e49c800af75fc9a9350015eebf932264002bdd7f25a4b40057bafe4ac95800af75fc941280002709392700027093126,
  0xafb5f0bd97b000c20bc9790015f6be1782f0001841772ee002bed7c2ec5d800308a905d4ba8006105c8b9000afb5f0b8971000c20b81700015f6be16f2de0018416d2da002bed7c2d85b0005482c25840057b2b656c0057b,
  0x15f6c019532a00184192324002bed803226440030831e63c0057db00638c7000611520c698d000c20c518a0015f6c01893120018418730e002bed8030c6180030830660c0057db00608c10006105f8bf0006105f0be000,
  0x6106e0dc0006106d4da800afa6d0da0006106c0d8000afa6bcd78006106b8d70006106acd5800afa6a8d5000610698d3000afa694d2800610688d1000610680d0000afa67ccf800611520ce99d000c20cc198000c20cb196,
  0x5fa764ec800138760ec0005fb520eb1d6000bf4e99d3000270e89d1000bf4e79cf000270e71ce000bf4e61cc000c20e21c4000c20e11c2000c20e09c10015f4e01c0000c22a41bd37a001845483786f000308a906ecdd800,
  0xa9080d01800af87fcff800af87f0fe000af87dcfb800af87c8f9000af87c4f8800af87c0f8000af87b0f6000af87a4f4800a90794f2800138790f2000138788f10005fa780f00005fa77cef800138778ef0005fa76ced800,
  0x44c8980009c44a894002fd448890002fd444888002fd43e87c0009c43c8780009c43a874002fd43686c002fd4328640009c430860002fda908550a800af883506800af882d05800af882504800a9081903000a9081502800,
  0x5fa8fd1f8001388f91f0001388f51e8005fa8ed1d8001388e91d0005fb5211c238000bf6a423646c0004e23546a0017ed484668cc0009c4648c80009c4628c4002fd45e8bc002fd4588b00009c4568ac002fd44e89c0009c,
  0xafe9d13a000b009a935000b0099d33800a9098530800b009752e800b0096d2d800b009592b000b009512a000b0094929000b0093927000b0093126000a9091d2380013891923000138915228001389092100013890520800,
  0x640c2c00083616c280010b106c2981800106c0d81000106c0980800b48c0580000b48c017c000a90b556a800a90b3967000a90a6d4d800afea514a000a90a4148000afea1943000afea0941000afe9f53e800afe9e53c800,
  0x77800041bbc77400041bba77000041bb876e002d0bb776a002d25a276ae5c005a172ee50005a1728e40005a1720e1c005a170edf4005a16fadec005a16f6de0005a16f0dc0005a16e0cdc005a566ecd8005a566cc800010b,
  0x7b00004190b7b0f5800083216f59ea80010642deabd300020c85bd379400041bca79200041bc979000041bc878e00041bc778a00041bc578800041bc4786002d0bc378400041bc2782002d0bc177e00041bbf77c002d0bbe,
  0xb430720b000b4305a07000b4303a06000b4303204800b4302601000b43009f8000b42fc1f5800b42fadf0800b42f85ef80010642defbde00020c85bde7ba0004190b7baf7000083216f71ed80010642dedbda00020c85bda,
  0x21716a2c8002171662c0002171622b00021715a2a8002171562a000b431522980021714e29000b4314a2800021714227800b4313e26800217136260002171322500021712a20000b4310210000b430820f800b4307e0e000,
  0xb4336e6b000b4335a69000b4334a66000b4333265800b4332e64000b4332261800b4330e5d000b432ea5c000b432e258800b432c644000b4322243000b4321a41800b4320e3d000b431ea3a800b431d62d80021716e2d000,
  0xa5f4b4005a1a5b4b0005a1a594a4005a1a53494005a1a4b48c005a2a47488005a2a45484005a1b454868e000b434728d800b4546e8c000b434628a000b4345287800b4343e87000b4543a71000b4338a6f000b4337a6d800,
  0xaf8c22bc5770015eebed77aec002d1d7caed5c8005a2ae55c4005a2ae35c0005a2ae15b4005a1adb5b0005a1ad9530005a2a9952c005a2a97518005a2a8d514005a2a8b510005a2a894c4005a2a634c0005a2a614bc005a2,
  0x13969ebe80061164984000216c22c8af30002717993a000c204e89d0001a49d069000bf434d845fa002a459fa90002a459eaf8002d1597af6002d1596af4001842feb18bf80057daf8c22bd5790015f58457caf35e00057d,
  0x6001717d21366abec9210d622cb85eaf761408d9e1ae4490bceb3b246442ec245150aa0aa2d890006ccd7d45b08001850703e8fb2c000085e75a414659281c04981869642c0009cb562700010b1076a8418001396a6bf800,
  0x1610c4d46a96b72c94513e41c54bbdaa882cecb000a8d52d6e5848a3632414620f022dec8b5167512c90001f2619fdd91000a1541545b180001baf8028cc812326a8d6b0ffb1b0269197e1990d42149e2f1178c0ea59be,
  0x61679198885396434bf9246225fc003166280918a000600be29f5430a9678005455f15198054b0b805009a465f81a8428373324f178b32048cd5932fa426cb85ebb46c41f4cc8006b4eac40080000d2da08930f02a232d97,
  0x4d232f80281a81b88560066c348b95e4bdc93d88624be9789e4426ca588823048ca99d88706cc0d8dd760d20017c01406e04d803253c8cd41233206cc2d9d17f60866c9212762466c00037600be00a01366a09199036,
  0x35c8913fc2e9285c80c08c216d2c5690b0010929751e5736840054ba8cfb26ba9c42f36df00c4b3e000d72248616440006f1171919d8007d4ef48bb3a0000dce5b29426849982f20000dd802f80460919d9cb0005bec899b,
  0x60152c2e2dc0269180a06a06e2144e869afc781928b95ef6217d2f15e40d97e31b6642f011824606ca9931ca37c84885d29a47092d0d44a3ca055c9f4a5019506b9d326415c1130b45138c30f67fa64c001723631ead1000,
  0x4e0c6d78a126664ed868880000dc09af82d44917d9e466acc41221264ec3000037026be0c996ab0a49034afb3c8cd5988244e0c9d942123260017c0140d421409b00618c598a1e00485a9992fa62a0d9382f22d40017c546,
  0x992d3cc30b38a242c000f006e04cf03350d227444270650220000136146617d8f0afc5fc780005f00503503710ac018db0406c3c185af15ec43c7800024849d80998000c30cc2f70269197c0140d40dcf23352fe22198824,
  0x6a00197299276cbd7d2f110e4ec0031064c4e49c80005a01d7c3000260dc3501448c3c0c9a38110bec9216a13a1a5928b9520bde4b58837a07049afa2170c579529a47090b9036ac749c5dafc636cc95ca810aa134d8824,
  0xaee216bb3e10e10086614978c6600000901150c0400006a3c0440135f6490b509d64a2e57ba3837aa4217993000c017c0550a950cbf8000241ac1ab2066cc759a2fd48a050ce58627361cf12f924ac089da142fcca193d7d,
  0x28c0078013110bec9216a13a1a923325172bdec42fa5e40d9990242732c4170a825b50e6bce63feb3e9b9980520a4000355f0051800f00262217d9242d42743524664a2e57bd885f4bc81b31b0d2cc811b2a5e2bf05e303,
  0x5c9c15cd1172c661008188c442c005139b4a793800006a3c0098885f6490b509d600be00a06a48cc945caf7b10be97903666408d950695e2bf05e303af20909c837a44e58f9018992660000352ff34a8754b53943e9f2f8,
  0x4489fcc9d4b052b7004d434e00b95cd22a227c900c7a0520001a8f00262217d9242d4275802f80281a923325172bdec42fa5e40d9990236541a578afc178c0ebcb1b2165fe874d2a1e6b91227f32752d6e05c37c0a404d43,
  0x66408d952f15f82f181d770484e687d4335c9fcc9d4b5b948a889f2402a2a3d10b0000d57c0146003c0098885f6490b509d0d4919928b95ef6217d2f206cc6c34b32046ca978afc178c0ebb82427242c0d019a1d34a879ae,
  0x1e02217d9242d42743524664a2e57bd885f4bc81b31b0d2cc811b2a5e2bf05e303aee0909c9ae4fe64e3d54b3e4b72911980000d409d0e9a49c1132b95f0051800f0110bec9216a13a1a923325172bdec42fa5e40d98d869,
  0x6086b93f99333152e58adc5122a69151ea22328f95825087ea430a90000d478088026bec9216a13ac945caf735c8993f993600be035246b10be9790360d28bce9d413309c4cc00084949d8200006a04d132b9a1cbe00a300,
  0x5f82f181d790484e58db0435c8913f993a976b088adc0b86f8ffa32882ec8eb10b00134a8702906abe00a3001e004c442fb2485a84e86a48cc945caf7b10be9790366361a599023654bc57e0bc6075dc121394e0ae51310b,
  0xb10be9790366361a599023654bc57e0bc6075dc1213935c890c9d4bb584442e1be3fe8c9d90ca3ac1e0543ce8f41c088800153438148351e004c442fb2485a84eb005f00503524664a2e57bd885f4bc81b332046ca834af1
]
private def chunks0LL_1 : List Nat := [
  0x76842c0002906abe00a01348cc00780885f6490b509d0d4c945caf7b10be9790365f94385490b572a0488c24a1f4a2b1abab595051c1bd5206e117a898622a40050e06abe00a3001e004c442fb2485a84e86a48cc945caf7,
  0x172bde8450b34486d3b42b2220001aaf8028c0078013110bec9216a13a1a923325172bdec42fa5e40d98d86966408d952f15f82f181d770484e691c24a5d4a2b19f40ca8355f5139b4a8953508a16a6d54a76a8d1d42e9e5,
  0x6555de3ac880e086217bce15a2b4004da3275193811154564c1aaf8028c0078013110bec9216a13a1a923325172bdec42fa5e40d99902406e2853a4542f0644cfb3b99af2c0c00268e660000351e022009afb2485a84eb25,
  0xa966f82e2dc10ab32d639a3123eac4b7f26086000193a8d44e6d27015a2b400563ac56088880006abe00a3001e004c442fb2485a84e86a48cc945caf7b10be9790366640909c9113d864ea32f15f82f181b1ba966f834823,
  0x2e46e1d91980002a4148351e004c442fb2485a84eb005f00503524664a2e57bd885f4bc81b332046ca834af15f82f181d79222ae54090b35c890c9a1815a42c0019815a2b4005465f01a978814026919800365f82f181b1b,
  0xd2c945caf7b10be978af206cbf18db3217808c123036544e6bbd790522a485b0435c8913f993a8d52d0c2dc0b86f856d22a3d446209f2b04b2ceb5433309c5d922f85ca2c148003a67ea174865089c4002f8a8cc02a585c,
  0x5f644454d307641cd009f76bf50c499d385cf35410ada5348e1233b32207dce8a90000519906a2220603847190c6440fd8273a2b40028b85d1391791b26150db5a01152000888355f0c00098f01101a80a2465f6490b509d,
  0xd42149e2f1178c0cdf30066408c5c1e41e0bfac696a13aca97d2136575e42e2dc7342a4eb078882d355c8ab89e2a400546a96be00a31b0269197e06a10a4f1788bc6066f98005c71eb71990231e0275952faaf2e69970bd,
  0x9a54f9d936b4e0624982b9a447cac90a900151aa59be5f484d78adc3ac1e220c2f79cae438930a27369381e89a51d4dca72a8746a731b859eabe984f09e63e95637f9eab1456800a8d52d7c01405363d8d83767a04d232fc,
  0x24cc4c85800024c800a3365f2cac929262fcc699710c672c3c56800a8d52d6e0295f0c000988506e3c2c786a0282e02e24667abf97e31b6647909e58d046be97896a4262f04eb2e656c0d9557937c2a456998a866e47e174,
  0x24c00088a1041b598858002162b45680015a498bf3215fa0e19eb2d532851960ad0000499b32002842d7c92524cc688630248a1ad87b393384ec93000024c800a24566c1acf09e26624e4bf025668c3ec42fa5e221978125,
  0x13aca83508548cbf01bb3d278be909b2b5e22f181d79326a0a1819cb0442e43193001479ceab9021150ce0002226bcb88fa3121a8934828f44c1ff0932fd48e1204d73a64c0008c030d2cbf000a61678dc13b000624b8c62,
  0xb1ec6c1bb3d0269197e06a10a4f1788bc6066f98005c5b8cc8118b83c83c17f58d2d4275952fa426caebcafb861144ce13021603dda36d2448500000f021598078002226bd802f80280a6c7b3204604c5c1e41e0bfac696a,
  0x6ecf409a465f81a84293c5e22f1819be6001716e3320462e0f20f05fd634b509d654be909b2baf2cb8c9a141669c407bcf0e0850000700df4a4380005f151aa5b000b8b70099e40d4e7485a977689c400546a96be00a029,
  0xa960a456af802963d8d83767a04d232fc0d42149e2f1178c0cdf3000b82a56e3320462e0f20f05fd634b509d654be909b2baf24449d9af4287583c43f79c270078701661f5cec86b048500011135f51aa5af80280a6c7b1b,
  0x589d80000701002000111166be2a354b6001707834f4e21e138800a8d52d7c01405363d8d83767a04d232fc0d42149e2f1178c0cdf3000b8b7199023170790782feb1a5a84eb2a5f484d95d79860672c110b90c9d800546,
  0xb80a45c06a10a05009a46b1ebf01bb3d278be9099114ec5e082b6d05921832864acc0b000546a96be00a029b1ec6c1bb3d0269197e06a10a4f1788bc6066f9803320462e0f20f05fd634b509d654be909b2baf2cb93b271,
  0x79a1c13b02c2f04c242a82a614bd4582c0002ac5452f4fe002a354b0522b57c014b1ec6c1bb3d0269197e06a10a4f1788bc6066f854adc170be909b2b1e0c010a00885d0f0eb11d0581c1e68ab1514bd0a0005f151aa5b00,
  0x1e0bfac696a13aca83508548cbf01bb3d278be90982c85d13c03ab92ff50e915114027ca3d02c00151aa5af80280a6c7b1b06ecf409a465f81a84293c5e22f1819be5b82e0f22fa426cb9958f06004441754300f0f0eb27f,
  0x170790782feb1a5a84eb2a5f484d95d79512150bf807928c0845ab9a347d0c99d60f0f38c9800608e580c30200151aa5adcb2748a6b2b94e0a40004d28f49c0f92b9a44a2400546a96b71802f80280a6c7b3204604c5c1e4,
  0x426cad788bc6075e58d911a8d52d6e0a90b86f90a02c2766bd4819305c9fd41276a870c0ce1f200f09085c54b0004121441768758160002e26257c01405363d8d83767a04d232fc0d42149e2f1178c0cdf3000b8b7199023,
  0x278bc45e3035f484d95b1b22334a859ec54559a941933e82a68d27f37313c548008ea9d17997838b218c98000e07d1eb51a3722a40002915ac017c014b1ecc811813170790782feb1a5a84eb2a0d4215232fc06ecf49e2fa,
  0x27963411afa5e25a9098bc13acad973036555e41623837b0bd49c4157344e6d2a11529c28dd0e54d5995e2a4a873c0dc22f8780b0002b99b40a456b005f0052c7b3204604c5c1e41e0bfac696a13aca81bb3d48cbf035085,
  0x6660509d2f866d5f4ce000616c7ce5838338000c98120d6c81788142782789e0005f02143513c5e264c005af5f004ec7af70d4051231e05f8bd9970bd152000148ad5f0c000988506e3c2c786a0282e12333d5fcbf1991e4,
  0x1524e99031b334049231ca66672d818bc1520000a13a13cbe59b1252740010919c10ec0cc0daf15363d9599c00078109306302c0cce0ba338001231e366c7800058f0241ad9031d5e20501c10e67a2e85d0006446709e2fc,
  0x42800009320028446a305b542e428584a5454a0f1800024c800a4da4e146ea32a60b74a1c804a174002c78120d76bd902f11740518189e21e2a4000862742a59058f02a2180019c4262185c3315f0bd2bc5af10c0019132b,
  0x94bd285a4e81d2e8942fe00004990014086df59b9451e34217a000573469904da9f0a8a9ecd6a1142d5786f536ab154cf59cec7a242b658a906afa14000c8088a14488f3a8d08d1a01c18f523a510fd2088d0003905754b,
  0x70cf435af1b5ec800a09e21ec0e178ae79ccd892b392747889ca45278ccd37b172a55fc870a957223580a445fc234000b015d52c5700057344e6d0ba3c60499b32002827892b1d6720a49d1e22729bd8b911a349550a528,
  0x60c000093200284468450b0806754db7d09548e942414d4aa657b0600093a074ba250bf8000126404468450b536bd025523a50905352a995e78c005939ac2e800012640ae66d51317478e6923a11a2340002c024c1d8e829,
  0x95469bc25526332186000a1d3493830b0000a537b3831a1ad78b3962e5481c33d024c8122b3657336983270a37609535665789007651a7ea954574c860c00014a6f6706355ccda174c197f2551174686eacb7acefa978fa,
  0x60c00035af1024cd99002c02827892b1d6720a49d1e22729141c33d278ccd37b172a55fc54b38b5e43d8190e60eae585cdaa264444698d60c0291d51ba8ca85862a654542c46800a8d46d9cb17024c800a2b961759a942bc,
  0x49752e070e5116f397a000174049900145e942d7f08b62152c72bce2ea3fdb483c6facdc78af400016d031616d2c400001264005088d460b6a84b0d0b6f0a8825528618000093200284440523a239519bc2a109542e942a2,
  0x57336a898120d76bd9033660ec7578a450284e8f10386724384f1806624e59e92521e4f181b334df5fd8b95211aca8421f5602bd13851ba8ca998852809423400317052ce0888ba60cc317a04aa5136d5150b3c6a6ca298d,
  0xa507ccfabda7864157a00006a2b40931d070c809d1e21661f6449f50000d4568126400504f5af0d64e99b1255e020d7890f606916c12401d8fd4468000580a4430a911abe0098370289199eafc2780a4000290582185499c,
  0xd6c741c33db50ccd37d7f544c1a2a0b36280001a8ad024c741c30789ef58560a8a60c30003da786419830000d60d4568126404ead781413ccd892af0106bc58eb393c44e52283867b6a199a6f62e5495cd7f3c2cc488aa2,
  0x5e243d81d46a9639585d135ba8e92251aa869c1484da63ace4f113948a0e19eda86669bd8b952afe2a4f0b3160ebf8c308b4aaca8423015e8c30d8314a89514b3aed7871505b2f40000481a8ad6404e8f113948a0504f336,
  0x8a2f6459b160000499b32006a2b49d1e13c4cc4b906bb5e0504f1255e020c5493948ac741c33db50ccd37b38314ce58bd7f60e210f6b0128a3edb33f900e14d23cac62a0015c81206a2b59001413d6bc3593a66c49578083,
  0x24c800a09eb5e1ac9d33624abc041af121ec0ea354b1ca784f133163ace5838d21b8f663b1756340001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0c533962e5147dc0e48f06c980ff,
  0xa8d52c72b0ba26b751d244a3550d381e22729158e83867b6a199a6fafe2a59c1e1662ce5861b03145c98ab2a4aac5980b1f77c3498d3d931ac680006b06a2b4093202756bc0a09e66c495780835e23f47d52f63e0001a8ad,
  0x6669bd9c1e16625d4c6c637f84c19300006a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b383c2cc4c517263efed908005475166d0430240d456b2002827ad786b274cd892af0106bc487b03,
  0x66c495780835e243d81d4b1cac2e89add4749114831d6727889ca45070cf6d43334dec5ca957f3c2cc58d06f116c7993214891150ed93581e8500003515a1ac093202756bc0a09e66c495780831527889ca4563a0e19eda8,
  0x274cd892af0106bc487b03a9639585d135ba8e922543520c759c9e22729141c33db50ccd37b172a4c1d51d454285bcc331e642c9a24227888f403a8ac908850002b9a8c9c17a508a16a8ea281206a2b59001413d6bc3593a,
  0x70cf6d43334dec5ebfb2164cc69e81d48152109692fa60c9c0030b0240d456b202747889ca450282799b06b63a0e19eda86669bebf9255e0c1c3ac0a9084b4565306340015cd464e0bd285d080240d456b2002827ad786b,
  0x274cd892af0106bc487b03a8d52c728a93c44e522b1d070cf6d43334dece0f0b316734c0d78d17b25d4c6c766500000903515ac800a09eb5e1ac9d33624abc041af121ec0ea354b1cac2e89add474912a1b1d6727889ca45,
  0x24abc041af121ec0ea58e561744d6ea3a48950d4831d6727889ca45070cf6d43334dec5ca957f152ce0f0b3160ec9cb786f618628b931563eef9940dc6025158b40e32241523c1f3c66c4f180006a2b40932002827ad786b,
  0x24c800a09eb5e1ac9d33624abc041af121ec0d22b1d070cf6d43333c2ce6a354b5209c11d0e548950e8d2f4a1142c219e330c22d2ab0c654c54f18004284455ccdaa8c9c17a50b0874200903515ac800a09eb5e1ac9d336,
  0x13d06d25c159844a094d0c3e00000903515ac809d1e22729140a09e66c1ad8e83867b6a199a6fafeae6d79255e020d78b3962e54a0506f77d44e6d2a1a853a0542ce560b52ab9f09190489a134000ae689add6173681a8ad,
  0x15a0499013a3c4ae435daf0282799b1255e020d78b1d6724e52283867b6a199a6f62e54abfc0aa3550e89cda3c6a842d9e1662c1c37bbe26814c6e0ac602585b59f040c955951f00000d45681263a0e19eb202747889c814,
  0xd6c741c33db50ccd37d7fb5e495780831521d5df06f11692e85afe5e800185cda024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f5fd3851b3f2a9a44c0f26c4d49bd654960028e0ba4e085000035,
  0x3c6a850a30b0d60d4568126404ead781413ccd892af0106bc58eb393c44e52283867b6a199a6f62e54887b03afe2a59c3075e9028b786f77c376a19f02686285644f2680010a30b9b40481a8ad6404e8f113948a0504f336,
  0x3c44e522b1d070cf6d43334de7c18b44f90861925d0b5fccb00001266cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b1725e4b6a13160008501a8ad024c741c3072de1be27bd61582a2a11f0000ae689cda,
  0xa26b766d06b06a2b4093202756bc0a09e66c495780835e2c759c9e22729141c33db50ccd37b172a42a4f1aa1268c7d9612e89e5bcc348449742d7f13400144d6eb1f4293681a8ad0d60499013ab5e0504f33624abc0418a9,
  0x65e1fde1aa654542cf18000240d456b202747889ca450282799b06b63a0e19eda86669bebf95381eff53532f000b2c0932066c8c01a8ad02827ad786b274495780835e243d81b1d070cf6d424560e9125e0ae3c60015ca14,
  0x5d942e8429ba8d52d1d0e57eacd4005135bac7d0a30b9b40d4568126400504f5af0d64e99b1255e020d7890f6067889ca4563a0e19eda86669bebf9e16623756592e7ad4bcb79863c67591d51b578029b4d4623aa8698953,
  0x240d456b202747889ca450282799b06b63a0e19eda86669bebf9255e0bb207bc30fedf4002dd06a2b40932002827ad786b274cd892af0106bc487b033c44e522b1d070cf6d43334df5fca9b2f0faf0da1a6a5440420faa6,
  0x654344423c3686c055103f6215193850ba10cdca2c8c0000499b32006a2b40a09e24ac759c93a3c44e52286b070cf6d43334dec5ed7af0106bc6a24122ce59ab2c12000444093366400d45681413c495bed646f618e09000,
  0x66cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b17a174219b9459ac000f1d1aa26b758fa149b40499b32006a2b40a09e24ac759c93a3c44e52286b070cf6d43334dec5ebf9e1662c1e0915366a6192abd6,
  0x24cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f6bd780835e3590b38636f758c002ed5d9592b1000a26b7697d1a9b454c68bc354549e85d08536ab2a34e79f0abe9ecf8001369382a6a3749c00012,
  0xa975c91d0e5654fd52aabd83e78c0054457b58ebb0003c744d6eb1f428c2c093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bd7fb5ebc041af1a5f230b7bd69f1512b15635d634eb2bc32cf3e000111,
  0xae40fc00214a26b7585cda06a2b40932002827ad786b274cd892af0106bc487b0363ace4f113948a0e19eda86669bd8bd7f3c2cc583b1f3c746a7c15ea85230b7bd6aec54c68bc36869a95152707e04285d089aca6d80d46,
  0x21ec0c6ed1aa87368f0b316f60fde18d113150a0f8dc4aac05951f3a5136c1eb379ac3c461b4707e00009320028cd81a8ad13c495bd93a3c44e52286b63a0e19eda86669bebfaf03c2cc59cb074d4a881fc1f9ac95580b2a,
  0x60f42e8448c53610d80d4b19037072b47a8467468bd99f000285cd6087230002b9a369c10a03515a0499013a3c41aed781413ccd892af0106bc58eb392729141c33db50ccd37b172a55fc9a02b60e29cf1b0b77c1d60516f,
  0x2680ad838a73c6c2ddf0758145bc87b031bb50e6d513a369c01f9059f0a88a0bda66e3441e542a5a14c6e0e56eec05a58ff07e0001a8ad024c800a09eb5e1ac9d33624abc041af121ec0cf113948ac741c33db50ccd37d7f,
  0x60e29cf1b0b77c1d60516fa26b766d10f6060fc69cf854549d20d0ba10a6ea354b474395faaec07e001e1bda20b3e0002b94280d4568126404e8f106bb5e0504f33624abc041af163ace49ca45070cf6d43334dec5ca957f,
  0x6727889ca45070cf6d43334dec5ca92b9afec1e89b0b5ba4d0158a73c6ef81fd44ac558d758d3acaf0cb383f000ae50a03515a0499013a3c41aed781413ccd892af0106bc58eb392729141c33db50ccd37b172a55fc9a02b,
  0x548f06868bf0f2a6ddbc0da183c4b7bcaaee000093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bd7fb5ebc041af1a40f0d6ed445d659eb29340001ac1a8ad024c809d5af0282799b1255e020d78b1d,
  0x2729140a09e66c1ad8e83867b6a199a6fafe4957850e9a4a7862a9c76f434793caaf00028c01266cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b17aff6bd780835e2afab150e9a5511532dd5b952e98962,
  0x48a0e19eda86669bd8b95257243d81d7f15278598b07aef4809a2dd1d81fea2565a6259c318eb16cdf58096faf08c5660d3af2fcc570e5a8c16cb0b6d6f45d415c508a87189a0000147588e36daf20000903515ac809d1e2,
  0x81b434f2a9b8f700e861288f60001a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8e8383c4c1c7607facb4c45b48957d58a875445b8df400111a300fc3583515a0499013ab5e0504f33624abc041af163ace4f1139,
  0x1293209a00006a2b40932002827ad786b274cd892af0106bc487b03474395e8d780000499b32006a2b40a09e24ac759c93a3c44e52286b070cf6d43334dec5ebfdaf5e020d789e1662b76902bea1d3496e2a6a974c4b12a4,
  0x8f600088d1807e1ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b921ec0ebf8a93c2cc58393414a1bc45b7d8f7512b12eba41596988632cec9a079793b683995578a8c16da78ae,
  0x2747889ca450282799b06b63a0e19eda86669bebfdaf24abc0418a967078598b3981e8399525583f1ee87abb4ae7e2a0cc37f64b6bc8000d60d4568126404ead781413ccd892af01067889ca45462b3297bf34ba1cc54462,
  0x4dec5ca92b921ec0ebfb07a62b711c8e5a8958ab1967a414ac2502baf25bc37bc316d152bf4d29b68c56624454668297bf31ac2a2784e89789c9582e08934e4d8585000a794e4e1546682863ca880286bf0000240d456b20,
  0xafec1d6e2391cb512b15632cd4802502ba5d5e4b786f7862d22a57e9a536d18acc488a8df98d69e13a153ab09cf5e400134ac946c88d1807e1ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d4333,
  0x6669bd8bd7f152ce0f0b3160f4816ed442ccf0c5a0eb8a8c04bc9922c2db665a064aacaac3000b0a4d2b251b2234601f86b06a2b4093202756bc0a09e66c495780835e2c759c9e22729141c33db50ccd37b172a4ae487b03,
  0x152ce0f0b3160f61ab15445ba589e08ae1c81e62930131a6fcb2b6d2f283a29b2a4ab07d2d41b98ea0d8b25a0014603796f0b6446b206306a2b40932002827ad786b274cd892af0106bc487b0363ace4f113948a0e19eda8,
  0x282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b9a494b96e84aa8958ec3000a301bcb785b22359031d1b06a2b40932002827ad786b274cd892af0106bc487b0363ace4f113948a0e19eda86669bd8bd7f,
  0x824002c3579a9761488934ac818e8c03f0d60d4568126404ead781413ccd892af0106bc58eb393c44e52283867b6a199a6f62e5495cd7f60e1bd2d02bac6deea21655ba58980bc11c8968005792681ac1a8ad024c809d5af,
  0x3c44e522b1d070cf6d43334dece09b1219966484d3d1b0e0012d579a964449a5640c61ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b9afec1c158a76f7048b2add2c4c05e08e4,
  0x15a0499001413d6bc3593a66c495780835e243d81b1d6727889ca45070cf6d43334dec5ebf9e1663482b15442c50343c9d62ea819e0b2a11761da341f1342680003515a0499001413d6bc3593a66c495780835e243d818a9
]
private def chunks0LL_2 : List Nat := [
  0x5047de311340001ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b9afe78598911269592c2d79a976192d412134b76a25622cd03d0732a4aa9b20f89a00016c88d640c746e8c035,
  0x58699e7ba090002681f86b06a2b4093202756bc0a09e66c495780835e2c759c9e22729141c33db50ccd37b172a4ae6bf8a967107c4c01e4d4f0dbdd20094b769486f81e9692e9f78c4fec96c120014bd66acca829680025d,
  0x6a2b40a09e274cd835b1d070cf6d43333c2ce58388b0e564c5d32a4ab4866e29c0e40015d52006a2b4093202747889ca5d48a0504f3360d6c741c33db50ccd37d7f3eb03de19783ee22e2a56fb262e9412095295b54f466,
  0x274cd892af0106bc487b0363ac1de94491863185250cb0c0001a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8e83867b6a122b077e72f0575850000499b32006a2b49d1e13c4cc4251cf694f3404d7900004990245,
  0x3102681f9255e020d78b393c44e537b172a4ae487b03afe78598b075754810487278634459c5435f5e69725565421180d87340f4ac30c318c4b68629ba96395ebbbd1fe318004db9c2a7ac380006a2b40932002827ad786b,
  0x60f38ad625a116b756e162a41491e0a6a4aa2b83c8e465514a06b013e6634dfc002f114d8a19d53761951274880c50004ec59abfe75d8600136e70a9d6294298a000024c812283515a0504f13a66c1ad8e83867b6a199daf,
  0x77a3fc6300006a2b40932002827ad786b274cd892af0106bc487b03a1743064d890000499024506a2b40a09e274cd835b1d070cf6d4333b5f048c451b1340fc92af0106bc59c9e22729bd8b95257243d81d7f152ce0f0b31,
  0xd60d4568126404ead781413ccd892af0106bc58eb393c44e52283867b6a199a6f62e5495c90f6075fcf0b3160f048c431457482463520a561c92abc3654344598843e715180d8735e681e90c3b12a6c5254b89239496bd7,
  0xa40b752d25d2a705a0aa315984a5f34b41510480010526a0d4568126400504f5af0d64e99b1255e020d7890f6067889ca4563a0e19eda86669bcf0b31a976b16e2391ca9755d1538a86220b47b2de5c294b1400146c4d03f,
  0x15d6180051b628a6c82935024c812283515a0504f13a66c1ad8e83867b6a199dafa17432c4a1c555048c445457561a0900026a0d45686b024c809d5af0282799b1255e020c549e22729158e83867b6a199a6f67132d3524d,
  0x67b6a199a6f67078598c12b26506c31882df32d3524d912fe0f541200146c1a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8eb393c44e52283867b6a199a6f62f5fc54b078a914d352ba99696845add2c46fde0c52,
  0xa360d45686b024c809d5af0282799b1255e020c549e22729158e83867b6a199a6f3c2cc4c44cb4d54816ed874b45c12e953912fecfbd8d00146d8a10526a0d45686b024c809d5af0282799b1255e020c549e22729158e838,
  0xf2caa069f38240028d83515a0498e83826a4158a454b0caea7131400146c4d03f0d60d4568126404ead781413ccd892af0106bc58eb393c44e52283867b6a199a6f62e5495c8c626a4158a412b1b152c32ba9c431800135,
  0x134c52095205ba96a8dd7f116825e18d11675e6c31afb0c0028d89a07e1ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b9afe78598a6a57507e715ac4b422d6eadc2c5491e0a55,
  0x24abc041af163ace4f113948a0e19eda86669bd8b952134c52095205ba96abfd8683e260c8bc38a81bc9a40fb0c0001fab918d48c3583515a0499013ab5e0504f33624abc041af163ace4f113948a0e19eda86669bd8b952,
  0xa461ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca909a62904a902dd4b546ec35931755b54f2c39ef5796a2d5b173da8529bb0c0001fab918d48c3583515a0499013ab5e0504f336,
  0xd60d4568126404ead781413ccd892af0106bc58eb393c44e52283867b6a199a6f62e5484d3148254816ea5a094dee8dd7f3c2cc6c98baadaa794e2c39b941eaf17d56957c19c542f064607c1f3e6955954dc0000fd5c8c6,
  0x48a0e19eda86669bd8b9525735fd8a412a40b752d4dc269150bc19135f03d9dbc3af23449a000a40b752d01206a2b59013a3c44e52281413ccd835b1d070cf6d43334df5fc59bc31161bc9a40f268002c354b07eae463523,
  0x9b89aa094cb26a3180001206a2b59013a3c44e52281413ccd835b1d070cf6d43334df5fe902dd4b49758a1f781f2249acdc001189fd92d628000635231340fc3583515a0499013ab5e0504f33624abc041af163ace4f1139,
  0xafec1e6e2be57543a69541a7d6b12d2a60acc242dadd2c4129bbc0d2b81e580bc11a04d00009a07e1ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b9152785988c6a464d0c4170,
  0x9a5506d625a54cc2584800024c812283515a0504f13a66c1ad8e83867b6a1999e13c4cc6d79882685bcb85298240006309a07e1ac1a8ad024c809d5af0282799b1255e020d78b1d6727889ca45070cf6d43334dec5ca92b9,
  0x7a54240058ba1142400509a1542155508000b741a8ad024c800a09eb5e1ac9d33624abc041af121ec0d229a07a4316c4cd25368c566546a968e872bf3b160001a8ad024c741c3079c2681e944018762452586000af95d50e,
  0x5e2c759c9e22729141c33db50ccd37b172a40fc4d0c6825426bfd209f0b7459a5a8a8344d7d79a140000903515ac809d1e22729140a09e66c1ad8e83867b6a199a6faff4a437b09a414a27c2dd16696a2a0d135f424cf8c3,
  0x15a0499013ab5e0504f33624abc041af163ace4f113948a0e19eda86669bd8b95207e26863412a1212abfb07a14af95d50ea834fad625a0ac16cb137068457072301a140015c86b06a2b4093202756bc0a09e66c49578083,
  0x152ce0f0b3160f424e7d0a0df38a8e25d5741ca902dd47562e0b231599252510a831afce178ae0e40001a8ad024c809d1e227297435daf0282799b1255e020c54a4563a0e19eda86669bd8f92d85d30d18d8b000ae435835,
  0x481a8ad6404e8f113948a0504f3360d6c741c33db50ccd37d7f5747d67c08ba388249a9058a87d40041218c2681f86b06a2b4093202756bc0a09e66c495780835e2c759c9e22729141c33db50ccd37b172a4ae487b03,
  0xaff6bd780835e36b02d96281ad083c8c60002681f86b06a2b4093202756bc0a09e66c495780835e2c759c9e22729141c33db50ccd37b172a4ae6bf8c68241c89a1f59c496845adda40af984d0e0956b02d96281ad083c872,
  0x5e2589a10e4602b729690f606b315f0dda803ec2837b41241428000024c800a03515b6bdc9b9437e824003776943ec7d800a374395f1340009696e81266cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b17,
  0xd60e19eda86669bd8bd7fb5ebc041af160f3892d2dda404d2d60c60b6588b7b421c8c0428541a7c158ae3700a00000903515ac809d1e22729140a09e66c1ad8e83867b6a199a6fafe4d2d63070b696892b3962f6bd78083,
  0x24c800a09eb5e1ac9d33624abc041af121ec0cf113948ac741c33db50ccd37d7f60e3945fd4b76ef28720f1603420794120000499b32006a2b40a09e24adc1a531f18c000093366400d45681413c4958eb392747889ca45,
  0x5bcb8529b16002870505754826929e024c811d2dd06a2b49d1e22729759b01413c4958eb3948a1ac1c33db50ccd37b17aff6bd78083152ce0f0b319f02605987d1a231804856824d09a597531b2b233931a140001a8ad,
  0x2827ad786b274cd892af0106bc487b0348a0282dbf3a8d52c72d8d0001400903515ac809d1e22729140a09e66c1ad8e83867b6a199a6fafeaea7c0d1a40b752edaf24abc0418a9670ce68723aa1416c0e0c601215a5650a,
  0x6669bd9c09aafeae578b3962e5481f872056c1c5385057478598d8b9f01f487b03a148c468acca40b751d3f315c2cc4c0798ce63472d8d3e75e5951af7270cc0700facce54761214ab07ed100053d04acf00006a2b409320,
  0xa14b3118850afeaea7c0d10fa2cc4c5205ba97487b03152ce11d5857e64b4570e50f2d06a5c670ac39180d9eb4561d4da47a172786191276d6880003515a1ac093202756bc0a09e66c495780831527889ca4563a0e19eda8,
  0xafe2a59c1e166362e7c0981661f468d0a462b32c6da2a8cde098961602391a597531b19ed100007eae43583515a0499013ab5e0504f33624abc041af163ace4f113948a0e19eda86669bd8b9521341c815b0714e78598d8b,
  0xb50ccd37d7f24ace58b85b6f0585808e42636bd78083152ce27c34b1302cc3e98d8cf68c002b91340fc3583515a0499013ab5e0504f33624abc041af163ace4f113948a0e19eda86669bd8b9520e40ad838a70a0aea902dd,
  0xb50ccd37d7f1301f638c0f65f692840c3282edad280006a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b38672a6d23a1593d6900054606a2b4093076404e8f113948a0504f3360d6c741c33d,
  0x672c5c2db782c2c047250e5988c4282baa40b752edaf5e020cf0b316b0fcc2b1d6b46622d2bc32a769e8429b42b62685d0c7ccaaad1800282eda0a889b4e000093366400d45693a3c2789989d62729140a09e0d6c741c33d,
  0x31054dfdda50001415d03515a0499013a3c44e52ea450282799b06b63a0e19eda86669bebf9255e16be8dd0eb4634c3acf8786620a9bfbb46002a303515a04983b202747889ca450282799b06b63a0e19eda86669bebf925,
  0x24c800a09eb5e1ac9d33624abc041af121ec0d8eb393c44e52283867b6a199a6f62f5fd83a31598fcec68e50f352db48e42c2c06c68000240d456b202747889ca450282799b06b63a0e19eda86669bebfdaf0e63467c3c3,
  0x48a1ac1c33db50ccd37b17b5ebc041af160eae4a903f1341c8158a70a09755d5205bb68ad1a3ab4b636855a73100fc0001206a2b59013a3c44e52281413ccd835b1d070cf6d43334df5fc92c162a6cbde187db4e0001a8ad,
  0x1340028e593a442ea6ea9d0e40015d03f0240d456b202747889ca450282799b06b63a0e19eda86669bebfd205bb48a889865993e2874d2a142cd4f04a057151821afb0c1400001266cc801a8ad02827892b1d6724e8f1139,
  0x552876743e35a6b3870ae77d1569101520000499b32006a2b40a09e24ac759c93a3c44e52286b070cf6d43334dec5ed7af0106bc4b10724a8b769008bafec1e8429bb133a2862d359ca910e5647c6b9c8b55a78288070be8,
  0x43a871e550d33b3740024515c2fe293e343a871e550d33a6200029d9b0b34093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d78adca965896e8724a9492901861175fd83d777835905fc12,
  0x782b4d670e15cefd2ad2202a40016e5315ba0d4568126404e8f11390e49529254b30c22c0a09eb5e1ad9b1255e020d7890f606c741c33db5091583a9d9b0b344d152256458c43d89ba28464cb243b1028699d13400122be3,
  0x14814f52b9c8afd4e510a44001f7cbb15c6200003515a0499013a3c44e439254116cd80a09e24ac759ca450d60e19eda86669bd8bd7fb5ebc041af160eb756e520a974915d16213534918acc57d361f6d64540459614e8,
  0x57f592782a3b44002a5d31536afe7858d0004469029e06a2b40932002827ad786b274cd892af0106bc487b033c44e522b1d070cf6d43334df5fd83a9c1934c5e53b75d659878d647874205b1a08a961800072256458c4577,
  0xb6072560500004441a8ad024c809d1e22720fc39254583481664d253cb34c308b66c0504f12563ace52286b070cf6d43334dec5ebfdaf5e020d789e1662c1ec350db1b68ab29677862da2a1793655fa44d7991200088aeb,
  0x2729502850e268b32905115ba1400003f0e46181a8ad024c809d1e227295045a5d02827ad786b66c495780835e243d818a948ac741c33db50ccd37b38672c1ca951ea22b35662c19a54811d522aee142cf489056319ad809,
  0xd4568126400504f5af0d64e99b1255e020d7890f6069147523c7e95e40003f0e40d4568126400504f5af0d64e99b1255e020d7890f60691556ab2ab3560752e8478fd24480057160ca900007e1c81a8ad024c809d1e2,
  0xb315e67dc1912a639dc8fa25af50cf38f89c1585749e7a0856c300007e1c8093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d83cfe9d13d82b14e6b233dddd595d15e6c1800196521ddbbb,
  0x1401a8ad024c809d1e22729741f87202827ad786b66c495780835e243d81b1d6729141c33db50ccd37b17152c1ea350e26816d18acca233616e96254148025b781ec4aca94899eeaad2850b9744a050d835a652d67557,
  0x67b6a199a6f6716367ba670c5065b9816b1a002a5ad3af2b3aabaa00b60d4568126400504f5af0d64e99b1255e020d7890f3c44e522b1d070cf6d43334dece52841993c254c70027e8ee5b98fa25a032173d422c679cad8d,
  0x71e458babac7580001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334de22450cbab44002834f05896780054b59cb4ebccfbaae0d45686b024c809d5af0282799b1255e020c549e22729158e838,
  0xb1a0002858607f4466c29d5b952d5050b0e44aed101266cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b172963da692315a75e679ac60b6976d7af010678598b07b1a159ac86f19afd1dcb601f44b40642e,
  0xb5ebc0418a96704aca5d8d75812825846a98dcc8b016003265d6000a1768a692c606a2b40932002827ad786b274cd892af0106bc487b031527889ca4563a0e19eda86669bd9c0f128c4a28359e9743bc2b0164a0f55a41b5,
  0x152ce0f0b3181c615238164a02260db371f412de63b73981be019850016181fd115b952d69ace9b0a74093209a48c6bccf35af5416acfba72a802803515a4e8f11394ba1c99b01413c4958eb3948a1ac1c33db50ccd37b17,
  0x24ac759c93a3c44e52286b070cf6d43334dec5ed7af0106bc4b10504bac1ebccf39f6b5ea82d5758614a358db3c0ac538566b26140003f0e40481a8ad6404e8f113948a0504f3360d6c741c33db50ccd37d7fb5e49578083,
  0xacb2a7f94675948025c896b33dc52da25fd60cc2800574af961564758002c303fa233614ecd25b952d6e87259c616cc55aa40ae95f2e7ac86140058607f4456e54b59cb4e9ccd853aa828581264134918b3606a2b40a09e,
  0xb15380a83011c8341adb4b6b0588ba98d376025ff1972e3118cb800b0c1401f8720d60d4568126404ead781413ccd892af0106bc4549e22729158e83867b6a199a6fa233616eadc53b52e692a046342cc2cfe9d13d968579,
  0x2729158e83867b6a199a6f670ce65618d4c3112571713b4ffced00007e1c81a8ad024c809d1e2272974282450282799b06b63a0e19eda86669bc929855990587b2cd9d13499cb17aff6bd78083152ce1789e1662c1c2da9b,
  0x66c0504f12563ace52286b070cf6d43334dec5ed7af0106bc454b07ab34f2cc2ad2bb0589594898665ea5a395394027a2ab43a10d63a873b402516cb71484a99f9da0000d45686b024c809d5af0282799b1255e020c549e2,
  0x67b6a199a6f62f5fed7af01062a59c30709676967ae847952c2da9bb153f0cb8fa25b30c960a78060265744631e768003586941e47216f602da4b0c0300012cc2acd5994ee744d2b0c1401a8ad024c809d1e22729741f872,
  0x13c4958eb3948a1ac1c33db50ccd37b17aff6bd78083152ce178b0782c3e89695d9874f053ae847900e7e00995d118c798f00061566acca773a2695860a00d4568126404e8f11394ba0fc3933602827892b1d67291435838,
  0x66c0504f12563ace52286b070cf6d43334dec5ebfdaf5e020c54b070b6a6ec54e009463c95950986c04968e41a065dadcfc5a063c0018559934966ce85376281fce009416e9dd860a00d4568126404e8f11394ba1c99b014,
  0x32f48025ab2b31401702aba8b3d5412e299757c4c19103cae0a734c19a33de40cf000b3d68da632e000c2acc9a4b36c353b3b463ea596b59f482d32d131e000c2acd5994ee744d2b0c1401a8ad024c809d1e22729741f872,
  0x24b08ed7af01062a59c3390be985c04ac01217c0003fa96b728f4d25381c8093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bd7fb5ebc0418a9670bc583acf9cd3d0aeabf2fab1e0b5661ec4aca5cc3,
  0x6880701cc6f740798ed000598b34093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d78ce62bb058a5c230bf556ad2672fa0001a8ad024c809d1e22729140a09e66c1ad8e83867b6a199a6f,
  0x21ec0c72cd2670c1e9052253c45abbcf79fb2ec37ac9586b6098568ad219ca738308c76a5601c31ad122204c364e4c3380006a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b383c2cc4049d3,
  0x670ce65601c31b110d939301c18e2414e0000d4568126404e8f11394ba142c318559863d6696b19e9140a09e66c1ad8e83867b6a199a6f24ace58b94bb5ebc0418a907e1c895cc325b08ea5a390bf55533d371ecb728f2f1,
  0xa1ae0c0054b06a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b3860e070c6b4469a4c0d9451890f445b1da0000d45686b024c809d5af0282799b1255e020c549e22729158e83867b6a199a6f,
  0xacc19c2594e01289ce9b453b4e0c2c4460df5dda51b273007831caf0b00001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece2379e68d2e800b017a1b118000726b61bdd39e68d2e800b017,
  0x88c7680003515a0499013a3c44e52e850b0c6156618f59a5ac67a450282799b06b63a0e19eda86669bc92b3962e52ed7af01062a41f87225730c96c23a968e42fd5512b4dc7b4d25385f56e51e5e243d818e567078598b07,
  0x25b08c2fd55a6e2542c2bf9ae45abbcbb0de4c0ed4ac4c4ca8423012a0c103394e0961600029c06a2b40932002827ad786b274cd892af0106bc487b031ca2a4f113948ac741c33db50ccd37b383c2cc4049d368ad102301c,
  0x12318b7c463a743e9baae0b00001a8ad024c809d1e22729742818531ecdac354b472b326929c59a5ac6797d07eb728f07202827ad786b24abc041af121ec0d8eb3948a0e19eda86669bd8bd7f15278598b071ec4aca5cc3,
  0x9eeb6d61ad8ad217c0018f30ab32692cdb0c1401a8ad024c809d1e22729741f87202827ad786b66c495780835e243d818a948ac741c33db50ccd37b383c2cc59cb07a965ad6e2391caa706785882c4b66182b14ed6c0e4ac,
  0x6404e8f11394ba0fc3901413d6bc35b3624abc041af121ec0d8eb3948a0e19eda86669bd8bd7f152c1d6e0e5a3cb069004b564d6c528cd9864b60b14b18c19d6aab8aa233c002c3298339e40c60015a6b52d60ce0014f2d4,
  0x3b551e90383a3cafe245985c93d657000b14aa94dcf08900014ead39eae0c002c3592ae960d5b3b4001672d52fb54564ac3ad05f4002d559cac975520aa0ae960adaa885f40058630ab326918f0b017d6705b0a00d456812,
  0xb30b92244fc5373c064cae5653dd0ed102fb48aafb1d6727889ca45070cf6d43334dec5ebfb07296459f18cd18d60c00569ad4bbaaf80059cb32692cd0e4e0e8f2c1a8f4815fd98890b927ad22000b326905f59cb34392c9,
  0x6669bd8bd7fb5ebc0418a9670bc4f0b3160eb06a3d205d659825d8383eded3601e65548c421f3620c06c1800024c800a33606a2b44f1255e0615664d2b5e1ac9d0835e243d81acdb0c63c2c05f19eb06a3abf07e1c967520
]
private def chunks0LL_3 : List Nat := [
  0x66c495780835e243d81b1d6729141c33db50ccd37b17afe2a59c30782c3e89695d9873c0158a719287201b5101205a4f40300033ec3185599348c78580be140093366400d45681413c4958eb392747889ca450d60e19eda8,
  0x66368da597531affad18000f22fdff35148e0064f5a30000499001466c0d45689e24abc09d3446941e4b8b6bb1a0002c18f07f60e8f2d359d618c2acc9a4a767e29b0b6b342803515a0499013a3c44e52e87202827ad786b,
  0xb50ccd37daf24abc0418a907e1ca0192b9864b47b05831f60e8f2d359d61a6929d9f8a6d9cb175e25882f8cfa452b8be85b59a43d81b38b1a026d197179a45a92510564b1c174f7a0ce550e8c933af32c680066cc80f09e2,
  0x48a0504f3360d6c741c33db50ccd37daf24abc0418a907e1ca0192b9864b4c7b3962e52c2c2ceb0747969d57b0d3482fab24cf48211aba5ceb8eb20500006156603515a0499013a3c44e52e85048a0504f3360d6c741c33d,
  0x9412ea61167c72cac48a10a00002818f024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f00ca59850b1619664d20be5f41f8cfa4557c3957f60e334630c60006156603515a0499013a3c44e52e850,
  0x134a870722563d922be39ba85a17bce15c318005890d828444c5e0b00001f8720d60d4568126404ead781413ccd892af0106c741c33db50916c3185599348c785859c33e57583a3ca7569cfc53700c958509ee8746358d,
  0x5e243d81b1d070cf6d424560f53067a9da3d5dd1d520a22b0467800024cd81a8ad6400504f54c22d3483912b1ed6bc3593a24abc041af121ec0c549e22729158e83867b6a199a6f67078598b079c03182c0a4964c650e8cf,
  0x43a93929ab44452851100008010e7ec030000499001466c0d45689e24abc09d31d60e1b82c0c81494222f08931e0026950e48aa7555aaaa3d446722c1aef4811d18500134a8703515a0499001413d6bc3593a66c49578083,
  0x6669bd8bd7f152ce0f0b3160f34a618cf094ab8a8301ae46166c2cd31ed44631cf8068880b00107327a368093cae9d1100006a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b386734227ecf2,
  0xfc3912b0a02a01a8ad024c800a09e274cd835b1d070cf6d42454448c566511972b748b520a484d16e2220000fc3912b0a01cc5403515a0499013a3c44e52e81413d6bc35b3624abc041af121ec0d8eb3948a0e19eda8,
  0xb5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0f0b316721000b0010731b64f1e5012e9e368000e44ad22a315994465cadd22d482921345b8ad00007225605092af09868c5660dd9294466c116a2135d4fa53,
  0x6404e8f11394ba1403983f1501c99b01413c91435b1d070cf6d43334df6bc92af01062a57890f60694d2a2b419e129839859b0b34f0b31afece58b9506035ca6918f6a2318e7c6d444ab9754fc4440001a8ad0d60499013a,
  0x6404e8f11394ba0fc3901413d6bc35b3624abc041af121ec0d8eb3948a0e19eda86669bd8bd7f15278598b071ec4ad29a54569348679850945426c30159b5c8c7b5118c73e36d084453a0140438f3100b60c60000d456812,
  0x70cf6d43334dec5ebfdaf5e020cf0b3160f4227004a19ed4421d0d538872a5be30b673cc28791c8da58096119e00178b426b6588c2800024c800a33606a2b44f1255e04e98eb070dc29044c5e19e000280731500d456812,
  0x9b0b328729ba963951cadc081349669e22729758eb3948a0e19eda86669bd8bd7f152ce0f0b3160ed45ad86e31e2900e45e6032b0c1945012d95b358b1f4e18c780007e0499b32006a2b40a09e24ac759c93a3c44e52286b,
  0xa1cb34630500e62a01a8ad024c809d1e2272974392450282799b06b63a0e19eda86669bebfdaf24abc0418a919ea6cb598f0940ac25b04986a8cc35451a33e06780006a2b40932002827ad786b274cd892af0106bc487b03,
  0x63a0e19eda86669bc2502b0973826198631e17e902ba58226aa209a0001600903515ac809d1e22729140a09e66c1ad8e83867b6a199a6faff6bc92af01062a59c1e166352cb5a9ca414314f31976e4a0c780007f361664d2,
  0x6404ead781413ccd892af0106784f133148a85ad23e39c073d29800024cd99003515a0504f1256e0e3c7d2220000fe6c2cd19f3a1664d2a1c318280731500d4568126404e8f11394ba1c835daf0282799b1255e020c54a45,
  0x9d0b326950e0e40504f5af0d6cd892af0106bc487b0363ace52283867b6a199a6f62f5fc54b383c2cc58385b59c17cc28ae0f239232b0131a585b4d8b44402529c311f505ad1a549f9482852d3583511298000d60d456812,
  0x1500d4568126404e8f11394ba0fc0a09eb5e1ad9b1255e020d7890f6062a522b1d070cf6d43334dece19ccd859ab32874d219e26929d4b5b88e472a9c6b73c00e15d958dc00489a0000d4568126404e8f11394ba1626c2cd,
  0x2729743901413d6bc35b3624abc041af121ec0d22b1d070cf6d43334df5fc54b383c2cc59cd46a96b711c8e5a3d445adac159ab300e4d2958aa952809ac6dc068953786f012a13088d07e32d8b3285d5ec8cf00031828073,
  0x6400d45693a3c27899881413c4958eb392729143583867b6a199a6f62f5fd838e46025842daf06f01e5b4d8bb5e20c54b3831abc487b0315c97669222b14aac04856b4904a18a541f5059110000e62a01a8ad024c809d1e2,
  0x5e020d7890f606c759ca45070cf6d43334dec5ebf8a967078598b0719e16cc28ae1c8c04b0b780f3195b498db1688918acc1bb4454eaa0494161298566eee3c7d0cf000cd9901259e1278a340e67c950013b74a600009336,
  0x6a2b40932002827ad786b274cd892af0106bc487b0363ace4f113948a0e19eda86669bd8bd7f152ce0f0b3160eb74b15207824d05707990f196c598d8a4888000731500d4568126404e8f11394ba1c80a09eb5e1ad9b125,
  0xb50ccd37b17aff6bd78083152ce0f0b3160e3184d0cf0940ac25a22a8d52d6e51ea22b0566acca4134a61a9eb0e6198c98f1484a9db89a0000d4568126404e8f11394ba88a8f511582b3566520a1d34ac385f5373a111000,
  0x2827ad786b274cd892af0106bc487b0363a0e19eb071542b2a109a0000fc3903515a0499013a3c44e52e8501501cc4d0a50de22e31050000140398a806a2b4093202747889ca5d07e1c99b01413c4958eb3948a1ac1c33d,
  0x24abc0418a93c44e522b1d070cf6d43334df68a79bb958c4a27bcba4a033c002dd0d60d4568126404ead781413ccd892af0106bc4549e22729158e83867b6a199a6fa404d14eda27723d0944ba8809386300006a2b409320,
  0x14b1884d25a024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62ec1e98541a848c56612e9b0fed500f69d93a0a5ace5a633463489b315e467a9d5564d27b95231e0001a8ad0d60499013ab5e0504f336,
  0x2c4d11b587931e0001f8720de2942825a5ba0d4568126400504f5af0d64e99b1255e020d7890f606c759c9e22729141c33db50ccd37b1715278598b07a8c4d02d962a40d11b584b15c5d5d4c503008880005007e1c84586f,
  0x67b6a199a6f62e2a59c307b5816cb134415c1e631c8731a12dc7a220000fc3908b0de2942825a024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f6bd780835e31884d18f0acb3497bfb1ec88ad605b,
  0x24abc041af121ec0d8eb393c44e52283867b6a199a6f62e2a59c3074455189a05b2c5481a204b15ce3e6418d4440001f8721161bc528504b4b741a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8eb393c44e522838,
  0xb5816cb13446ee1e425c0d4a60002825a5ba0499b32006a2b40a09e24ac759c93a3c44e52286b070cf6d43334dec5ed7af0106bc6a31340b658a9037709694c0003f0e422c528504b4b741a8ad024c800a09eb5e1ac9d336,
  0x1527889ca4563a0e19eda86669bd9cc1b49527a0a928975174e6a4a0001404d03f0e41bd2d2dd024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f5fed7af0106bc4f0b310acb3497d402e48887b253,
  0x13c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d78b0713494e98541a8458918acc25d361504ec9d0b39698cd4943d8a58c6913662bc8cf53aaac9a4f72a43180003515a1ac093202756bc0a09e66c49578083,
  0x6669bed79255e020c548c6986b326c0504b54c1504e819ab4d6754231e1d518b3962f5fd5a14b913662bc8cf9e6b19625515ab5a8a60ce7905480029d5564d27b95219e000c783f0e422c378a50a0968093366400d456814,
  0xd6c741c33db50ccd37d7f24abc0f0b31a410349a0793ac5d5e82530001429825a07eb326c2a09d0b4d670126408c439489b313debcac69e69280003515a0498383f0e422c52b202747889ca450282799b06b63a0e19eda8,
  0x6a2b49d1e13c4cc42803f0e422c5293948a0504f06b63a0e19eda86669bed79255e020c548c6986b32a01729b01d51886f4b4b759cb175e34c0b12a09d854929c8919ebf9251520000481a8ad6404e8f113948a0504f336,
  0x13c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d78d204a64d0b15ac81a0001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334deab17f50b76e001652c65675a58c80031e0499b320,
  0x7a31800546b591b40015231e0499b32006a2b49d1e13c4cc42803f0e422c5293948a0504f06b63a0e19eda86669bed79255e020c548c6986b32a01729b01d51886f81b2258ccf7556ede068004b4b74093366400d456814,
  0x66cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b17aff6bd7808315278598b0731e31a61a315981d66c5402e45482b40d1ecad11104b912c64ae4f7602aad282ac1a130a85b049b6284fc38f2ea679d5b48,
  0x15a0499013a3c44e52281413ccd835b1d070cf6d433318c9826c46d19e2955050bb4412d18daf24abc0418a94dece2a018a0361bc2d9e1662e3cba99e74ee183abcc00492a7bb192a40001f8721161bc528508da16d2d012,
  0x24c81188c606a2b43593ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece028260a806281f8720de9699cb175e31b4b105b21ec0cf0b310965487b3786d2b703c9d62eb4b5e80dd2a40001f8721161412d035,
  0x25c06c0050e9a4a74c780018c0d45686b024c809d5af0282799b1255e020c549e22729158e83867b6a199a6f6701413054031406c1f8720de9699cb175e31b4b12dd21ec0d18952a404d16e52d1ba94c7b2b44444b8a9000,
  0x374b56e29f26939a902d255b4d40d8000a09681f83515a0499013a3c44e52281413ccd835b1d070cf6d433318c9826c18f2a48c6d79255e020c54a6f671500c501b0e41bd9cb175e31b4b12dd21ec0c6ec894a63d95a222,
  0xba974cfe2a4001660126408c42825a07e1c81a8ad02827ad786b274cd892af0106bc487b03912ab46ed34a6b4b5690c60001412d2dd07e1c80932048a0d45681413c4e99b06b63a0e19eda86667889c8c64c1360c7952,
  0xe443d818564a6d644d0dda5ab714fb789ae4ac8b4b94a60002803f444b32a04d84b4b742504b6094815dabe5ff591298004b5504c7acd9b0888000508da9696e83f599361500c6a404d15f29d2a54d56fd64584b9e740c6,
  0x5413a169b1d6727889c83867b6a199a6f62e5896ed7f60ed642504b08d531b01161c2f042300007e141112cc9b0049902310369699b03515a0504f12563ace49d1e22729143583867b6a199a6f62f6bd780835e31b4b105b,
  0x5e020d18af121ec0ea10dd7dab4d8eb393c44e41c33db50ccd37b172c4b76bfb0709412ea6116440f05fa0e14c00000d83f024c812286b06a2b49d5af0282799b1255e020c28222462b317890f60694ea10dd7db1b52d4d8,
  0x4dec5d789620e55fc0a2f03c2cc5bc18553a3903c8e19e73ed80b697e8b18711cf23e8827bd517914b9281584a927a0a9121c40001f85044431a36a5a599361502539d0b3aad01b024c812286b06a2b49d5af0282799b125,
  0x9b0a82742d359d56abc8a93c44e537b3808c065300e222d4d4391482563da7625419e92ad14f39f69416349e975544009285aadcda3c19b3c6784aa9f72afd006112000b326c2a09d0b3aad32048a8c5f6ad366c494f1139,
  0x18d362a02a04a750a740dd59cb4df6d5aaf21180ca601c445889520a484d16e01b00006c1f8126409143583515a4ead781413ccd892af010614111231598bc487b034a75086ebed60ec759c83867b6a199a5a8da16c63540,
  0x28ca7e070f6256522d14196e6d1c4a99e7e8e540600c0013c2cf2c45aaae2b58460000fc1a8ad024c800a09eb5e1ac9d33624abc041af121ec0c549e22729158e83867b6a199a6f670ce5838504b4b763685b03688918acc,
  0xa2c87dfa4be1620300003f9b14455001b5bb44e44ce955742c0932048a0d45681413c4e99b06b63a0e19eda86667889ca500b76bc92af010612dac8724a863d7890f1529bd9c339af33fa79acea7355e7d8190a727800846,
  0x558aac2800c5a73a27f0535a0ba2a1d1b9feaf14fd1d018002a354b5b81400023000f50c2300007f36288aa00d60d4568126404ead781413ccd892af010606d6ed13096d643931d070cf6d42457da032cc2ce9d15642982f,
  0x2c416c3901b5bb44d2a04b9b063ebf9e1662c1dac846912fb674aab4a00308b37830b03872079602da4e7b04a2d36c261426f40300003f9b006e88adda260499033631e1ac1a8ad2756bc0a09e24abc04184b6b211a44ce9,
  0xa23360c7add0e4784f13310288c0ea046a64e9dd4adc2ea601bc3901ec3880003515a0498e83867ac800a09e25cc586300007f444093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d78850,
  0x6811a51e0c6065064c71728ac0c80051ba23360c79122ea679d39f92e4eadc303d224000093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bd7f60e340a830128400288cd831ee41c79802e6ea489000,
  0x24c819b13a0282789284b0a016d8eb393c44e52283867b6a199a6f62ebc041af12c41c80606f1c522674aab14a951db9429b74595050b1529425d128b455fd9c1e1662c1c298199d127866ace5a652c009cc7e956aabbc5,
  0x2c416c3901b5bb44d2a04b9b07859880c14a1bc714899d2aaddb8f6284c128b4db064448ac3a775281c060000a016c093366400d45693a3c278998daf3f05c9c797533ceadc303d2b00001fcd80374456ed130d60d456daf,
  0xa016cb12a00181d46ed43a64b714fd1b6f13c26b8d31ec4ac8b0531583725cb011c48a08c86f7e2f3db59c62eae400600007f444093366400d45681413c4958eb392747889ca450d60e19eda86669bd8bdaf5e020d78850,
  0xb740a1255e0914c7acba64b714fd1b9ae34d5e9167e2d7520a4001d598190000360fc3903515a0499001413d6bc3593a66c495780835e243d81b1d6727889ca45070cf6d43334dec5ebf9e1662c1e88cd85ba63e8984b,
  0x64448190005bab729915d6d61e4bab4b2b00003912b06a2b40932002827ad786b274cd892af0106bc487b033c278998a45a3743869abd596d74713f122c73e6bb049c00f54db51193626d1112000cd99024148003ab30e2,
  0x13d6bc3593a66c495780835e243d81b1d6727889ca45070cf6d43334dec5c54b383c2cc583add0a144cb12542b1438193586942b8dd4c87206341900006a2b4093202747889c8725bb44d2a0500d76bc0a09e66c49578083,
  0x63ace4f113948a0e19eda86669bd8bd7f3c2cc5839730a00c8b13a72b05d68739071e6e8190005e205092af0b509168f35b2243943cd4b1c8c04b0b6b2bb4ca8823aaee5cc0051ba1caf4890000e44ac7b03515a04990014,
  0x2729158e83867b6a199a6f3c2cc59c8322b143985a542e6d29c7b870e66fc4d541a7cd6e61a001cacaa96a5f064000b9171a7c5cc002cb0eb50da51722b0000390f606a2b40932002827ad786b274cd892af0106bc487b03,
  0x2563d937b17afed28554c311f5069f0dc6025426f83970c5b47936633c000958f64de5626930b2e6a712a34a9ae1cc55541a7d30d0025f654560000722563d81a8ad024c800a09eb5e1ac9d33624abc041af121ec0c549e2,
  0x70cf6d43334dec5cf0b3128a4fa863fe1865d5ec9bf0000303583515a0499013ab5e0504f33624abc041af160ec752283867b6a087b0307e06c1900a0b6142bbd46a973494e4d72ba7889c8726169519c9e1662ccc54958,
  0x9d03a55914b78a3a40003515a0499001413d6bc3593a66c495780835e243d81d46a96394f113948ac741c33db50ccd37d7f152ce19cd4537ec046234c01c07a579bf0000499b32006a2b40a09e24ac759c93a3c44e52286b,
  0x2720e19e81413c495782450d76a199daf1062a57890f6060fc3901b0180c82dd46a96c1c05050aee56095988a3c9bd9c01c1ecc5ebfcd2616a712a4d72ba678c61b2987118551cf60943e6f8396a01b9b31bf0c6aed51b4c,
  0x60ec7590245070cf40a09e274cd835da8b5e495780835e243d81872256622a354b1ca3d8549e2272ccd37b383c2cc59c98c3746c9ca45306751459bd92eb1bce7b0401c07a579880000d4568126404e98eb3966c784f1331,
  0x5e020d7890f606c759c9e22729141c33db50ccd37b17afe2a59c1e1662c1c1900a0b6072a354b0a15dcac0e959750e8d4d74a8a70c434a7220c01db8613531e2709033ac066d9500640005409a1340002851e57a0d456812,
  0x79af80b91b017f041c9b5b2024040000c0360fc1a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8e83867b6a122b0709412ea65135bb47abb9124743a40003f0e44ac7b00c0360d4568126400504f5af0d64e99b125,
  0x6669bd8bd7f152ce0f0b3160e406bbadd0a05896e513a6416d2a15d59734a8798f0a606403ce0986a6c555a379a5c8808006081c8958f65e243d8181424abc09c80a3ac8e91cd13a64950aeacb9a543d0b01900e132618aa,
  0x5e020c54b385e278598b0420346ea350e22416d65846a3d50d6e96203213289b5d4a834e4a3cd18c5c8dd4107205d480800024cd81a8ad6400504f1160e44ac7b5af0d64e892af0106bc487b0363ace4f113948a0e19eda8,
  0x48a1ac1c33db50ccd37b17aff6bd78083152ce178b07a8d438890e459611a8f5435ba58829819a275092a49418c2a1e21880000499b03515ac800a09e22c1c8958f624ac759c93a3c44e52286b070cf6d43334dec5ebfdaf,
  0x2729141c33db50ccd37b17afe2a4f0b3160e458809506035c99518837eb74cf5134a840400245aee0291cb5ba96390df8005ba140b12dc1c94c8aeacb4bef12618aa33c0003901266cc801a8ad02827892b1d6724e8f1139,
  0x662c1d6e8502c4b7289d10a3a950aeacb57e63cc43012a0c1287ce009814d4db5d9d03515914b788f14708e10015c8cf32a3100007483207e1c89580c0360d4568126400504f5af0d64e99b1255e020d7890f606c759c9e2,
  0x24abc0418a93c44e522b1d070cf6d43334dece19c85303201e5619e0014428eabf310000808e90640fc3912b01806c1a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8eb393c44e52283867b6a199a6f62f5fc549e1,
  0x4dece00e19ea867859cb3160f5fd8bacba1e54180d7265497df79cf9a4a729f30b2ba1c8958f69862a81782e02f18c983c432ea7a9dce956405c001753ccf5dd09710731a67781702e0001a8ad0d60499013ab5e0504f336,
  0x3c44e522b1d070cf6d43334dece070d1e3108e472b5b0b6070cf543596c2c0ba5402e0000d8e90640499b3200184041f8e1a3c6211c86b06a2b49d5af02827892af0106bc487b031cad6c2d8a93c44e522b1d070cf6d4333
]
private def chunks0LL_4 : List Nat := [
  0xb50ccd37d7f3c2cc5838ae4e4d2cba8aa7890403a8e10001ac1a8ad024c809d5af0282799b1255e020d788fd18d1266118233b420550002023a41900c0360fc3903515a0499001413d6bc3593a66c495780835e243d818a9,
  0x1d20c880817a8d4388905b59747aa1d1a9af4416e9620a60652a29fa843866418d696e40720c0374c05a8c4e2a02a1824e07a40f4d039302e0001a8ad024c800a09eb5e1ac9d33624abc041af121ec0cf113948ac741c33d,
  0x70cf6d43334dece0f0b312ea63637bab3f0300000ae1cb3208918d720e4cc017975e0c80003f0e44ac7b00c0360d4568126400504f5af0d64e99b1255e020d7890f606c759c9e22729141c33db50ccd37b17afe2a59c307,
  0x6669bd9c1e1662c1c72832a8c16c19000014759d58e90000d45686b024c809d5af0282799b1255e020c549e22729158e83867b6a199a6f13530e310751c20001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d,
  0x1800c8003932f26c074bd02a00001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece00505b0386788080006a2b40932002827ad786b274cd892af0106bc487b031527889ca4563a0e19eda8,
  0x3c2cc40c80706438425d4ca264596ed1e2248e472d8794491cc6c997a0730b9469064002a1d0f5966000003515a1ac093202756bc0a09e66c495780831527889ca4563a0e19eda86669bd9c1e16620640384c1c20c880950,
  0x66c495780831527889ca4563a0e19eda86669bd9c2f18783f4c60e1944d100e1bf00006c060172846001fb040e422c3792b1ec0d4568126400504f5af0d64e99b1255e020d7890f6062a4f113948ac741c33db50ccd37b38,
  0x33a88a5118c4b30d652a19494000ea2278df2952ca22000c2c1a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0df9d444f2121f8c6134649a24a50387180003515a1ac093202756bc0a09e,
  0x29ceba37a004d8ca8a700094496652c713b6940001806081c8958f606a2b40932002827ad786b274cd892af0106bc487b031527889ca4563a0e19eda86669bd9c1e166353289b0b22cb768f112472396c3cbb260718ba98d,
  0x1062a4f113948ac741c33db50ccd37b3831a785989755e243c0f2571811bc181723f0eb9c8abf4a60001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0f0b3167276c073ab8e216c18257,
  0x4a60001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0c69e16625d57890f6729408b14e4a71c4bc9f88dee9cc605b060e4657abf0c6e60a700006a2b4358126404ead781413ccd892af0,
  0x31b18d29d1e2248e4a71d344f1bdd398c4b216c184a58e32bc8b1790c6e45cc2bf29c0001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0c69e16625d4282dc0b746e873a73f2eae3881e,
  0x66c495780831527889ca4563a0e19eda86669bcf0b3160f1c4bc9db3f0f45d387f0fa16e65d4516c94c000722563d81a8ad024c800a09eb5e1ac9d33624abc041af121e2a4f113948ac741c33db50ccd37b383c2cc59c975,
  0xd64e99b1255e020d7890f606c741c33d60e2d05b0b3aca2d00003515a1ac093202756bc0a09e66c495780831527889ca4563a0e19eda86669bcf0b3160e5e4edbd10fe1f665d6416c1fc0003515a1ac093202756bc0a09e,
  0x3c4cc58eb3994a459e89b071e16e57863577110e9a6057eea26b8b64c00000932048a0d45681413c4e99b06b63a0e19eda8666784f13318e6eb85b4d759697e694464c00014e03b9b6e80f28b60000d4568126400504f5af,
  0x24abc041af121ec0c72a393c2ea05b09c71e6c15a00006a2b40931d070cf59001413d254df93037e000093366400d45693a3c278998ba89ae2d85b00006a2b40932002827ad786b274cd892af0106bc487b032243951c9e1,
  0x2248e472a530ff1905a26044e6fc8b2b4596afe6947353897c70c467a05c8df80006a2b40932002827ad786b274cd892af0106bc487b031ca8e4f09e266335d4e2b49a45c83abd05680001a8ad024c800a09eb5e1ac9d336,
  0x2240499b32006a2b49d1e13c4cc40a5af2e49826929c88c980002bd374e5130000024c800a03515b6bc282dc0b7439c838f37494c0003515a0499001413d6bc3593a66c495780835e243d81a4563a0e19eda8666784f1331,
  0x688038983d18a22d01900006a2b40932002827ad786b274cd892af0106bc487b032243951c9801527889ca4563a0e19eda86669bd9c1e16626fc0f257324385c9a607a0f6ce9a27af11be1f8b422d1445b03057ee605b000,
  0x98039d39d62eb0fc5b0000360300b9423000fd820721161bc958f606a2b40932002827ad786b274cd892af0106bc487b031527889ca4563a0e19eda86669bd9c03249412ca7253a3c4491c8e516c071c78fd3186c870b93,
  0x16c0001a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0f0b317265d4603ab0327e1d39bf0000499024506a2b40a09e274cd835b1d070cf6d43333c278998daf2e4630d90b6726300a7000,
  0xd60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0f0b312ea63638a4a0000d45686b024c809d5af0282799b1255e020c549e22729158e83867b6a199a6f670785989bf0980785b38f3f05d4c6c71,
  0x63a0e19eda86669bd9c1e16625e4c91b0494e3c263af75681ca7000a9616c1a8ad0d60499013ab5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0f0b31310458a70b62f26492538f00e1321e0e916c0001a8ad,
  0xb5e0504f33624abc0418a93c44e522b1d070cf6d43334dece0f0b3116d4796ed3259743a6918f9c0538df84c03c0f5039723f0e3d2503d000e9dd01e640e0028f03515a1ac093202756bc0a09e66c495780831527889ca45,
  0xafe2a59c1e1662c1c7b12b02e1bc459426086001954b07a12ea65139b4c2c8b2dd5434788923a9762b8988b638c14c0c8079d03864a0cd296b50633c502e000ba98d4a08885b000a9616cc03040e43d81a8ad0d60499013a,
  0x6724e8f113948a1ac1c33db50ccd37b17b5ebc0418a96707859897531ac99fe463a964c41e8007a0f6d1d0320000300d83f0e40d4568126400504f5af0d64e99b1255e020d7890f606c759c9e22729141c33db50ccd37b17,
  0x6a2b40932002827ad786b274cd892af0106bc487b0363ace4f113948a0e19eda86669bd8bd7f152ce18383215c3943cc63a9624d809616d212e89cda4e0a857f50b19a000b90fd7f62d80001266cc801a8ad02827892b1d,
  0x20c482bc14b0000fc3908b14a05c0601b024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f6bd78083152ce1789e1662064039011c22d866d462254796e962a26de02594200005c1f87214a22c1e81b,
  0x7e1c85288b07a0300d83515a0499001413d6bc3593a66c495780835e243d81b1d6727889ca45070cf6d43334dec5ebf9e1662c1ea19802bab2c250d0a1d4fa0b30131897c47b2a62152c282391cb479eda590ff191fe8b4,
  0x62f5fcf0b3160e16c66b4d3a62b83c8e4904c04631618103340003d06a2b40932002827ad786b274cd892af0106bc487b0363ace4f113948a0e19eda86669bd8b8a967152d1c8e569a0c83f81c44eff6324af26e1fc00017,
  0x24abc041af121ec0c549e22729158e83867b6a199a6f670785988cda961fc72a5706474e313fb18c1fc0014202e0fc390a51160f41a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8eb393c44e52283867b6a199a6f,
  0x8141d4a700002e0300d81266cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b17b5ebc041af16354c02595e6e0da03a94b0006305b0b600052ca101707e1c85288b07a06c1a8ad024c800a09eb5e1ac9d336,
  0x6a2b40a09e24ac759c93a3c44e52286b070cf6d43334dec5ebfdaf5e020c54b385e23844808f60252c2d96129c574af5422960000b81b0240d456b202747889ca450282799b06b63a0e19eda86669bebf9255e0ddc25b0b,
  0x66c1ad8e83867b6a199a6fafe0ac25d139b4c2ddf2a1596cb0df80002e0300d83f024cd99003515a0504f12563ace49d1e22729143583867b6a199a6f62f6bd780835e35188905ba3cb74b15136f012ca70000180499b320,
  0x9b4c2d3803c918118ea3507401b0e300029c05c1f81266cc801a8ad02827892b1d6724e8f113948a1ac1c33db50ccd37b17aff6bd7808360e16cdf9850f2391b4b012c26fc0001701806c0903515ac809d1e22729140a09e,
  0x8ac9400014e07e1c9592adb1c8880003515a0499001413d6bc3593a66c495780835e243d8194e37f52c7283f0a0d6c0b80c0361c87f8327b6719114d253d3a5592adb1c718002cb08d50da09194440001a8ad024c809d336,
  0x24abc041af121ec0ca71bfa963941f8506b605c0601b0e47889ca4563a0e19eda86669be6930b538951114e953cf6d93253a8735e7310159e9e9a0a5018d5562b1bb4a0000aea5f82c94c0003515a0498e838694d04d28c6,
  0x9a4c2d28254444caa7488453cc05ed9c62eaff12800006a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b385e2b2d5ed43202d29a09862aadee0f81e4c00001a8ad024c800a09eb5e1ac9d336,
  0x360fc3903515a0498e87f37e9401584b7acc9cc307f0000fca707f37e1428f03515a0499001413d6bc3593a66c495780835e243d81d4b1ca05c0601b0e47889ca4563a0e19eda86669bebf8a967078598b3960ed6c0e260,
  0xeb50dfdc0a03212db42b40003f4c63fb82c1d53000002e0300d83f0e40481a8ad6404e8f113948a0504f3360d6c741c33db50ccd37d7fb5e495780835e27859887f1fa631280b682d50d6587f00022d2a3be4a0000a7017,
  0x474c58000170360d4568126404e8f113948a0504f3360d6c741c33db50ccd37925568c2e0b04b11edc29f5410a6ad00001701806c0903515ac809d1e22729140a09e66c1ad8e83867b6a199a6faff6bc92af01062a59c2cb,
  0x1527889ca4563a0e19eda86669bd9c05b03952e2329c6340001a8ad024c800a09eb5e1ac9d33624abc041af121ec0d8eb393c44e52283867b6a199a6f62ec1c808070983018b185180000c2b5b0a0614001e215c1e645431,
  0x6727889ca45070cf6d43334dec5c54b383c2cc583a60568574af543a8423c398e105629c6034001416c0e31aa961425646f9a439513975aec3458f3d1180001d39850f2d000003515a1ac093202756bc0a09e66c49578083,
  0xb50ccd37b17aff6bd78083152ce17887f13430045a54a26c2d6ea3a5961d68f5438152115e955056dec2600e03c18da005b0392bc3f8000fe268a701701806c1f83515a0499001413d6bc3593a66c495780835e243d81b1d,
  0x602480aa80001c3006000006a2b4358126404ead781413ccd892af01062a4f113948ac741c33db50ccd37b3803816c0533903c18e578c00005380b80c0360fc3901266cc801a8ad02827892b1d6724e8f113948a1ac1c33d,
  0x3c4cc6c581413d6bc359255e020d7890f606c759c93948a0e19eda86669bd8bd7f152ce00505b03952c280e5a3cfbce7980202300aab7b686af669370538a946295d2bd3c270351080554001082ce555a6545682260694af,
  0x262217d9242d42757c06a600be9bf21321716d95023698000440f0026bec9216a13ac95232f80281a9801391700905cb325ee0dac42f25f4cc8000135f0790440b8110002c12c0a4ad00000720de0499b32006a2b49d1e1,
  0x2d4275802f206ccc909b22046ca978a46028bf05e303302df9a65823e45bc37d25686bb4775205eeb7688b966806f68913d000220780135f6490b509d64a9197c01427b6217e2f7b1e2e45c800a58445b507d68622d990f0,
  0x262217d9242d42757c06a172be9792f148c051800365f82f181885260401a58930f119da88001e004c442fb2485a84eaf80d42e57d2f25e29180a30006cbf05e303636150dcb4a698002962f80d42e57d0f00262217d924,
  0x600be9790365f82f57b8bc606214de900a964000037a5f01a85caf11103c009afb2485a84eb2548c051802fa5e40d97e0bd5eecc909b22046ca8389f22de7d1a1d2e1301f4599cf6a352d1c131204f38498788ce408000f0,
  0xa504f4001116f44017c06a172be878013110bec9216a13ac017903666484d91023654bc5230145f82f181981a584f48136a0fa5e085b4314a22da7b9d15e24c3c4632040017c06a172bc4440f0026bec9216a13ac9523014,
  0x167592b29c527a001bd1001103c009afb2485a84eb252224089eb932f0645b5070686d2c598930f0d4633d4b262408001115f01a85caf11103c009afb2485a84eb2548c051802fa5e40d97e0bd5eecc8d758b608da95ca0d,
  0x30c29631b590003c0098885f6490b509d5f01a85cafa5e4c944293026352da8800204de8802f80d42e5788881e004d7d9242d427592a46028c017d2f206cbf05eaf7178c0d8d9c42f2649b5070b16d0da58930f0ed098c67,
  0xe429800013110bec9216a1e022c4652927a0003f07d2221f800529a586b8810005f01a85caf11103c009afb2485a84eb2548c051802fa5e40d97e0bd5eede88010227ae4ec5b6a0fcd0da78930f0d45acd29a586b880000,
  0x6549180a2fc64a0c2a5a934b151298a104b0000098885f6490b501c6a3079800f013abe0350b95f4bc81835b0f05d43f00a06ccc909b2224e834bc3c77a2174edd1ba1d5995e258a5ac50fba58000ff231b516b6000530a5,
  0xa5e8bcdc28b8629600033241abe1800f00262217d9242d4274350b95f4bc81b213644090939f762862447a56034f4210b6857246dd53600005e4edbd16ba00078013110bec9216a13ac017c06a172be97903666484d91023,
  0x64408d951d139f4b9821f46c0000098885f6490b51000380297c06a172bc47809d64a9180a3005f4bc81b2fc17abdd9921364408d9536a0fcd0c9e8a66b65d43c2586ba44485a0d2f0df9eed665ba1768dd0e578d82a153f,
  0x1324444c8004b162c78070200028098885f6490b509d600be0350b95f4bc81b332426c8811b2a2ea1e1e71d139f4b9ec1f45ba175bf511224e50004008ced45c80001e004c442fb2485a84eb005f01a85cafa5e40d999213,
  0xd42e57d2f264a2149b137aca4d8000f00262217d9242d4275802f80d42e57d2f206ccc909b22046ca9230145f8bc48001c4b01c1a187e728265c80b5166dfaa21f43ecb7689d20a484d02e10000004c442fb2485a878098,
  0x5f4bc81b2fc17abdc5e30363758975d20a36175c99bd37d52d490006a346078013110bec9216a13ac017c06a172be97903666484d910236549180a2fca620c1493696f9510f91f4ac54ad2c0001e004c442fb2485a84eaf8,
  0x10b440c4154a5f020ba0737aed31de4d217e0e9e93b66a43d41d000a30ccac59f2524a480001348cbe00a3001e02217d9242d4274350b95f4bc81b2fc64a14149b90000be0350b95e2220780135f6490b509d64a9180a300,
  0x2485a84e86a172be9792f148c051800365f82f18188520ec945eaf74706f61fa26074a0288abf5814ca8a2cc07400175d1b5f01a85caf11103c009afb2485a84eb2548c051802fa5e40d97e0bd5ee2f181b32426c8811b2a,
  0x74000098885f6491992f80d42e57d2136224009b111a303c0b509d5e4bc5230146000d97e0bc60621633b514b041dc8544ac4bae8dd6447ea4a433ab8e20c02e986a400e81d00007552c1d0005f0bae8d85d1e004c442fb,
  0x1dabaddfd656a28fe4c0ed00146078013110bec9216a13ac017c06a172be97903666484d9102365562cf934b79cf60e7add0bb4baa21123e9444838000262217d924664be0350b95f484d8896a1e00e80e18d126eada5d8b,
  0xbb52e98d2099ebad13351ac92192c293a2262140188000afd60532a28b312c0005f0c0078013110bec9216a13a1a85cafa5e40d99921364409093885a20620aa52f77a23c39c22804da02a9880004457c06a172bc409d1b,
  0x426c447807e074758ba87820e4009b3002d4275790366440901bb4b79c070c45445bae41ec49899e899213b04b0000098885f6490b501c26ccc97c06a172be909b111e01f98009d5e40d99102448c0517e32506f5887685c,
  0x3c0098885f6490b509d600be0350b95f4bc81b332426c8811b2a10aaf0aa201804a4c000f00262217d9242d42757c06a172be9792f148c051800365f82f26c51631e34913abc7e4a4800013110bec923325f01a85cafa,
  0x5d7590768000262217d924664be0350b95f484d888f00fc4da8c1868c81e0eb1115e25a84eb2548c051802f206cbf05eaf764408d950bc0480dc42add410e4298c9899e90890c74ac86b940a925274c96622ba1efc86934c,
  0x1a40e8002f80d42e5788881e004d7d9242d427592a46028c017d2f206cbf05eaf747e71219988001592b2aeb2440028c1860262217d924664be0350b95f484d889d62ea3c03c10726c5a98001c699510769880b929698922,
  0x5f01a85cafa426c447807e200bc4b509d64a9180a3005e40d97e0bd5ee2f181b22046ca98d83710b46088936074758ba87820e960c34641dad09a89888e9592b292235ca04e2d44866b75041218b0a4949d325988ae87bf2,
  0x5e29180a0365f82f18198164a2f57b9b88870c545a2b000049992f80d42e57d213110bec92085028c007816a13abc81b31b5e29197e0bc6064358880a470759d6936000b3166d1420e0029952d5743b400013110bec92332,
  0x48cbf05e30321ac459482365460623b9d3b6174182587548bd15a92000918092f8028c00350b95f4220782fb2485a84eaf206cbf192ab95034a25c2244b0000092f80d42e57d0f0110bec9216a13ac019921365208d952f2,
  0x30ca02289d20007dce9542456748000125f01a85caf11103c17d9242d427592a46028c017d2f206cbf05eaf7178c0d8d9bd37d518df000024cc96ed4441b4797c06a172be9098885f6490428146003c0b509d5e40d98daf1,
  0x8863e8c4b6892c3d895a828a2748002dda3c0499954441abe0350b95f484c442fb2482140a3001e05a84eaf206cc6d78a465f82f18190d622ca411b2a3026fa239db73a17418258a3950ce929200e06515c96a851c28ca82,
  0xcc8442a107942dd29ec4b0000093325babaea220da3cbe00a3000d42e57d0881e0bec9216a13abc81b31b5e29197e0bc6067143221310a43588b29046ca8c09be88ee74ed85d0614712c50e5787492d1ff598155d5232,
  0x10ac6c86b1164a2f57b81c126e743251ba47495153f27a0624dc2928a25f9a8b7f2ff3492429c93b1a6769cc1780007b186628a48000125f01a85caf11103c17d9242d427592a46028c017d2f206cbf05eaf737a6faa59be,
  0x302c7145b29046e41a892d150c52239dbacc7745e3fe9452a83c006060f75a21d22ff46e6929c32f398a4a0a8222f000246024be0350b95f43c0442fb2485a84eb0066484d94823654bc97881406cbf05e3033026fa23d2c,
  0x6391c145b290460de2a451720d4496d434642f0052383ac4d9ceb7fa8d52e390062ff0c2691db01e9214e49d9da8545e000024220782fb2485a84ec70a868c9090855f01a85caf110ec0c0a3005e40d98d90d623189929e0,
  0x8e0c701b28b17ac6d7b90d370c44e90bc21676e1800626cd74498787fc7480001406cc6c3502e372dfe8701c0baff9ee8783a400109012110bec920855f01a85caf110ec0c0a3001e05a84eaf206cc6c86b118c4c94f0181,
  0x5160de2a45172150c5e23221710ced9368600185e000640cd8099e106a2b49d1d20007480983515a670ce0003c084a289f78c44b43e8125f0c00428371e0221990b96a2e40350145f6835789248a821cb530313a60592af2
]
private def chunks0LL_5 : List Nat := [
  0x86a91cc15081780011c54ba8c049802f81721a97d332426220782fb2485a84eb29046a794e248a1b2750a9dd000748090b95f01a97d3324262217d92410abc443b03028c007816a13abc81b31b21ac463132548c6058e470,
  0xacd46e872bc178000e9012172be0352fa66484c442fb24821578887606051800f02d42757903663643588c6264a918c0b1c8e0a2c1bc548a2e41a892d1788be2180a4707589b51f7fc0195d893860f75a780f3bb3790d499,
  0x24884cb509d652ca81199c001144fbc6225a1f4e901248cbe1800851e0221990b96a2e40350145f68357d2135e24909399c10e5a98189d302c95793298e0c701b024516c6c86b111780b9cd00a03910dff2320f1089ae85d,
  0x274cd92281413c1ad8e8383a4789985a86675f6bfb2d00e74db43a02321b180d080da7840037082c064f00000260d456b2002827ad786b274cd892af0106bc487b0360e3947254b3ba000092f86003c0443321721a97dafa,
  0xfc3900c03605c1a8ad0d60499013ab5e0504f33624abc0418a948ac741c1d23c4cc2d4333aface178b2d272ce4aeacb616951299e065543cf9a130000499001466c0d45689e24abc09d06c0dd35905000024c801a8ad,
  0x24cd99003515a0504f12563ace52293a0d60e0e91e26616a199d7d62f6bd7808365a6150d15539ec10aa80007e05c093366400d45681413c4958eb3948a4e8358383a4789985a86675f58bdaf5e020cc280a0b6fbc2821a,
  0x2756bc0a09e66c495780835e25747ed4319a508a58cd00005ca703515a0499001413d6bc3593a66c495780835e243d81b1d6729141c1d23c4cc2d4333afac5ebf8e50f2776a5b010b6585b4a1a0000fc3906f01806c0b94e,
  0x318f6d880004340fc3900c03605c093366400d45681413c4958eb3948a4e8358383a4789985a86675f58bdaf5e020d78b2d0b65858818565422c66b7728550d65a5319a0001f8721160481a8ad63ac1c5380c03653835b20,
  0x2020010d03f02e0499b32006a2b40a09e24ac759ca452741ac1c1d23c4cc2d4333afac5ed7af010661480b68682dc03a9010000300d81729c0499b32048a0d45681413c4e835b1d070748f1330b50ccebe925b5f34a0b29e,
  0x59734985a5456894d95084602336a5a229d2c414f0ff7883340021a07e1c80601b02e5381a8ad0d60499013ab5e0504f33624abc0418a948ac741c1d23c4cc2d4333aface178b2d60e4045388b28452c1e8b63c0da0191d4,
  0x65ac1d8f31414e615a180a0b60702846f959478ba919b04f4580c1f0215cab332a4d84040021a07e1c80601b02e5380932006a2b49d33648a0504f06b63a0e0e91e26616a199d7daff6bc92af0106bc596939672c1c80d43,
  0x152ce09c8d120222d2a18630ad0e7c00a0b6071350660212bc808000181ac0932006a2b49d5af0282799b1255e020d788cd2bac759ca45070748f1330b50ccebeb172bd5084787f2223443995303750d0d03f02f5fc54b38,
  0x18c0fc3901b02ec1e89cda5bb47ac114266acbe0f8a73ee95a3114b00022cc33d62840003f91119a030358126400d45693ab5e0504f33624abc041af12bac759ca45070748f1330b50ccebeb172bd508a9a1a07e1c80bd7f,
  0x106bc4aed431fa0fc3fb0402e53922b1d070748f1330b50ccebed7f60e29c6803d6020c88c8a70004043f91119a030358126400d45693ab5e0504f33624abc041af12bac759ca45070748f1330b50ccebeb172bd508a98fd,
  0x6729149d06b070748f1330b50ccebeb17aff6bd780835e2cb49cb070fe868888cd2ba3f4af5422a6404a5a5414e6fc2851eb04dee0f820131599e026c38cca9808840400000d80c0d60499003515a4ead781413ccd892af0,
  0xd60499003515a4ead781413ccd892af0106bc5c9b7b2103340003515a1ac093202756bc0a09e66c495780831529158e8383a4789985a86675f59c2f118c3f64b43131a29c0003f0e40300b81266cc801a8ad02827892b1d,
  0xd6cd892af0106bc487b030405545714e42606c72d3247550c0ba45b50ccebed7f3bac0596d8b07e1c837b3962f52cb085b1f601c54b3803229d6ed1e82d06d5e98d19a131821cf3e6f35951b287e042b31214d907c66800,
  0x70748f1330b50ccebeb1729d6bd780835e243d818202aa396a5d7f3bac04b0a130374c91d05b60e2baa183f0e41bd96d8b01805c54b382723ec0381914e335280a70000300903515ac1d8e8383a4c809d1e26600504f5af,
  0x6062b9098e5a5a29c4789a0e7194c683f0374c96ed1e47552c2dd430e41bd96d8b01805ebf93967201d8b1b272613088b04b04344e79f387eca8085669f04853625483e3340001266cc801a8ad02827892b1d6729149d06b,
  0x6675f58bd7f152ce196b0704162d0995515c3943c9dda974b58085b2c229c4d07311f194c68cd71eddc7e8200000d45686b024c809d5af0282799b1255e020c54a4563a0e0e91e26616a199d7d670538101550f2c1d7890f,
  0xb0e9c03fadd474b2ec586fa3c7c15e8fd3186c8b91ba77d14c5a3daac4a889ad0b086a6d8ad4b6503946e3d9780c047f80c0000300b94e06a2b40932002827ad786b274cd892af0106bc487b0363ace5228383a4789985a8,
  0x70748f1330b50ccebeb3831acb4bab3962f195ff13126152c0b80006a2b40932002827ad786b274cd892af0106bc487b0348ac741c1d23c4cc2d4333afb5fc54b2d60e5380b83f036030390200940ac25b0430144e6d30b,
  0x9af39a78aaf4f4b3d0eaaba670d55699d8ad3f0dd820000268358126400d45693ab5e0504f33624abc041af148ac741c1d23c4cc2d433365a3f4c60172e61d40d80006a2b4358126404ead781413ccd892af01062a522b1d,
  0xa6371808ff820dad1d05b9500ac0001b13403083d2c06a2b40932002827ad786b274cd892af0106bc487b0348ac741c1d23c4cc2d4333afacb49cb390ea1ce874d2a28c2e9f2004a8018e9b2a85c94e96adc4723954e3ef,
  0xb50ccebeb17aff6bd780835e2c1caf0531b8dad8096107e0001a8ad0d60499013ab5e0504f33624abc0418a948ac741c1d23c4cc2d4333aface0c6b2d2ea26806107a58ce58bd7f5e24e583d0ea28c2caf25400c05c47d3e,
  0x672950034a80b60fea15199b30f847a9b00e05e32d084e62a8153b109410d2745e0d85b1c5bcb53844e0704b0000481a8ad63a0e19013a3c512a3e96c0940002d81266cc801a8ad02827892b1d6729149d06b070748f1330,
  0xd6c741c1d23c4cc2d4333afb5fd83d139b49c26f2a1a2547d5daa91ac4467c07f00003083820056b2ea181b06a2b4358126404ead781413ccd892af01062a522b1d070748f1330b50ccebeb3831acb4ba89aa58bc487939,
  0x3c4cc2d4333aface0c6b2d2ea26806107a58ce58b9390400ad65d430975181fd429b223d4dc65a104c539c1c09495150d13036000061070400ad65d43024cd99007f0968e91cd32096000060126400d45693a66c9140a09e,
  0x450fd415800024cd99024506a2b40a09e2741ad8e8383a4789985a86675f6d79255e020e8dd0e22507069a284cafd4100000194b00d86f1162941e81b00006c1a8ad0d60499013ab5e0504f33624abc0418a948ac741c1d2,
  0x6616a199d7d0562d06988e9960ac0000c0d60499003515a4ead781413ccd892af01060ae92abb580445b0b1e0ccf7415800a5812e74ad455b63825800542a7a6f04b0001ac0932006a2b49d5af0282799b1255e020d22abd,
  0x4c026a1757f152ce070890602465969d360e43d81c4e15c23c0610789ece6a152d261020eb4420b6819950205b812c15cd253879a754018f24a0100001c20d45686b024c809d5af0282799b1255e020c54a4563a0e0e91e2,
  0x6616a199d7d106bc53009a85c3840610f606cb59c9d3040b2c48d0ea28ca815d4b8848e41000006a04856b1d070c809d1e265a8181f82b0000d456daf024c809d33602827892af048a1ad8e8383a4789985a86675f441af1,
  0x14759b583f00006c4d00c20f4b0358126400d45693ab5e0504f33624abc041af148ac741c1d23c4cc2d4333afa1bc458a51c29822788f00c082a1d3e5960800003515b6bc09320274cd80a09e24abc12286b63a0e0e91e2,
  0x21ec0d8e8383a47899832d60e2b8983ce014759b584b00003083acba860499003515a4e80a33613c495780751356bc358835e243d81b1d6729141c1d23c4cc2d4333afac5c54b3865ac1cc608f03313aa152d15c578983ce,
  0x15313a451ba4751405380006a04856b1d070c809d1e265a7580500c20eb2ea181466c27892af00eace52286b3a4cc2d4333afac5ebfdaf106bc58395e1b8dad8091c11c0001a8ad024c800a09eb5e1ac9d33624abc041af1,
  0x2740519b09e24abc03a89a01841d8eb3948a1ac1c1d23c4cc2d4333afac5ed78835e2cb49c80a3ac23a894d9537420539314e6dae610fd49c1285380006a04856b1d070c809d1e265a758061070d76bc0a09e66c49578083,
  0x106bc487b03232dac3d87965546c8941c1a68a04a3cfa214b69902a5bae66a21af14e0004d00c20e0d4568126400504f5af0d64e99b1255e020d7890f606c741c1d23c4cc18383f92811853bce85e2b81f800024c801a8ad,
  0x14f0c47e98c6d72883d87965546c89094a214b69902a5bb510d7c3f1c4901ce07b0000499b32006a2b40a09e24ac759ca452741ac1c1d23c4cc2d4333afac5c0601b8855fd8382079c391809610b60fc83acba86bc03adaf,
  0x5e020c54a4563a0e0e91e26616a199d7d670ce42980703329053800024cd99003515a0504f12563ace52293a0d60e0e91e26616a199d7d62e0300dc42afec1c103ce1c8c04b0daf5e020d7890f6062b82d83f0eab2c4d107,
  0x66c27892af00ea0800da450d6c741c1d23c4cc2d4333afb5fd96b3960e0fc5387b01475847542a254644782a948ec51c91da3644a0e36b1a646580d721c8ca9e02652a7510050000180d45686b024c809d5af0282799b125,
  0x472395e703f00008006107a580d45686b024c809d5af0282799b1255e020c54a4563a0e0e91e26616a199d7d6704e59cacb0eb50c0525403144e6d51a0ff5b2a3255542caa6c82b0140000610759750c0932006a2b49d014,
  0xa580d4568126400504f5af0d64e99b1255e020d7890f606c759ca45070748f1330b50ccebeb1765a4e40550ea28c2caf25482c23e9f03fa974b448b2a4000ac0500006a2b40932002827ad786b274cd892af0106bc487b03,
  0x62f5fed7af0106bc66f4d92bcef8378a581492c0d80001841c0932006a2b49d33648a0504f06b63a0e0e91e26616a199d7dafe49578020014018025139b545d8587f5bb46ea3112a8834d50cf89bd49c0500004006c06107,
  0x24c801a8ad2756bc0a09e66c495780835e29158e8383a4789985a86675f565a5307e0000610700c01289cda036a868951f576aa69402000003083d2c024cd99003515a0504f12563ace52293a0d60e0e91e26616a199d7d,
  0xb50ccebeb1760e16c571316882b8002ce5d555c5500006a2b40932002827ad786b274cd892af0106bc487b0348ac741c1d23c4cc2d4333afb5fd8385bab1565748eaaaed15a71bb208d35808e411c00168ad4ab01ec0006b,
  0x6d6c819b1d2274c1d8ea450287881c33913c4399812521f6a181b33afb5fd8b8d0a8d52c728fb000390b0b011a0000b99722e2b2e9f8cd0000d4568126400504f5af0d64e99b1255e020d7890f606c759ca45070748f1330,
  0x31262e9f10e0001a8090b95e2be00a0886004052332964a72c5e8365f84100032066c04c3581406a4944f0ad0d6000350123382e5092fa202002a5d466407740a30a5e0394358000d41ad7c06a000bd9788b91fa0481a8ad,
  0x94eaf5421fa44874002c6775748c0f0050001a8090b95f467178887606604df24657289a53c4130c52c0006a48c0485cafa338bc443b03302c70441be0a06608746551744697cabb0963119433a868a8dcd1f616ae48e000,
  0x5f467178887607519802f80b8220029982e85c69f8050001a923012172be8ce2f110ec0cc0b1c6646f82839a4021d9015433a70c515d1252052d85d1a284015409f48c60140006a48c0485cafa338bc443b03302c718051e,
  0x5f0051801cb06cc6c5cafa338bc443b0321ac443c32e48cbf05eaf730249c118246795182e03737c14002bb2238e6945acd8cb1561891b45f50d65cd2a7ca714f08fa1a2f9e9bb83443c6860050001aaa581210a475a88b9,
  0x5165380006a0d604878101110bec920855f0051801cb06cc6c5cafa338bc443b0321ac443c32e48cbf05eaf730208c1233c13a6f828443862a2e8947603406687a2435d0f08e0000d552c3581210a475a88f02022217d924,
  0x2e45c69f9550001a8358125f0051800b95f4220782fb2485a84eaf206cc6c80b29238538c510e29c0003506b0243c0808885f6490428b95f467178887606be00a3002d4275790366364358887848c6058e3250a11da32cab,
  0x489185cafa338bc443b03302c7192927664c00df05000a020a71558870c500876404a2ea1d42a2406496a9029650a0eca222e0140006a202048442fb2482145cafa338bc443b035f0051800f02d42757903663643588974,
  0x638220782fb2485a84eb256646f8281558870c500876404a2ea1d42a2406496a9029728a1e18629c000092f8202220782fb2485a84eb2904849c8ba2683a508a58000d552c3581210a475a8af8202220782fb2485a84eb29,
  0x21d34a9f4768caa707d0a805ca2e6bce6a22abd6795fa72f186f91c0001a8358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c1045ee6e0c54762e8000352460242e57d19c5e221d81981,
  0x13abc8df1f4501145491850001a97d4d79cc7d15795f74ee042294e0001a835901024220782fb2485a84eb29172bc40289fa962148eb515f467043b035f0051802f206cc6c86b110f0918c0b1c64a142a300829c470ba17f,
  0x6060517903663643588878764d45949045ee660874650a0918c0b1c5174bec6584a223f8df14e5382e8c2d1536562c379cf85f28895818b2e6e8003a78de060d90000d4918090b95f4671788876066058e0881e0bec9216a,
  0x5f6490428b95f467178887606050b509d5e40d98d90d6221e1d932548c6058e3516524117b99821d19545d114fe6e8dcd0f3641c4e7be10e20003506b024220782fb2485a84eb25a97519802f80b8404428b95f467178887,
  0x5f0170781015f6490428b95f467178887606050b509d5e40d98d90d6221e1d9351208bdd23181638ca5929be0a06608746551744697d84b190cc38a3245550e8f9b9572c2c388000d41403581211152ea33005f017078101,
  0x13aca45caf113ed4442afa33821d81af8028c017903663643588878208bdd23181638c9493d4ba8c1701b9be0a0ec838b9a516b3632c558629784911b45f3494e29e9de2f9e9bb83443c6860710001a83581211152ea3300,
  0xa8c171991be0a0d448e80513e470389557348043b202a8674d15c3172f44896a90124978a5ca2878618028000d40485cafa338bc443b03302be00a33237c91985ab944c7ca20be16b22480006a0d6404090881e0bec9216a,
  0x5f6490428b95f467178887606be00a3002d42757903663643588878a975182e36075b1c8031421240025143c30c1c40006a0d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f0ca4c0d4b,
  0x48c2e57d19c5e221d81981638f34160a63740003506b0243c0808885f6490428b95f467178887606be00a3002d42757903663643588878a5944a8fabb1244723958b0e0f3449000116619e691c0001aa9606b0243c080888,
  0x5f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b113a61d0492900f0918c0b1c64b52ea305c2386fde69ba0de298fc47103c649da36d47e4de181c60003dac5bfc37e000350121e02217d9242d4274822f7,
  0xa22e682a50f616ae4fb3ad8e4060e80004b47fcf98000d41ac80812110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d6221d0e995500a1e04929038c45d132242854b9fe1d03a00003506b2aa40409088,
  0x6cc6c86b110f152ea305c6646f8c301871eeb42a1f26168480006a30143dcd17f4040003506b0243c0808885f6490428b95f467178887606be00a3002d4275790366364358887830352ea305c6646f8281553e6742a1a01,
  0xd604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f0606a5d460b8cc8df05040484a391f26165fd65b9a4260003552c0d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf2,
  0x512ae54551145000035281257445be2cb030c2dfe1f2444000870fc7fc8680006a3a0014358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c1045eeca6892131fc439ff2130001aa96543,
  0x338bc443b035f00518016a13abc81b31b21ac443c246302c7194b25a975182e33237c142a1a13520869012224505fd65b9a42600035012600be05cafa1103c17d9242d42757903648c671788876066058e332202142a330b,
  0x2d4275790366364358887848cc7192b325208a15ca263e429895a22a23479be304804ff01511a30c4726fc3c1aa2410ac7686aaecd03cf01c76dda24b0001a9658547348680006a3a0014358121e0404442fb2482145cafa,
  0xa975182e33237c1410d30b4974b28951f3e48bd5dc72124619093024fe24291c24630ffa931560c8e09090000d551aa58500d66f8092f86001705cafa338bc443b03302741099744353494e30b00a3c0808885f649042814,
  0x172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f152ea305c66534985a9c3e535dd6c7a05492c0006a3a084cba0050d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f0918c0b1c,
  0x4bc0003552c0d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f0918c0b1ca975182e33237c140f93ad8e4018c30186050ba91c24500e0a930644a60003552c0d604878101110bec92085,
  0x302c72a5d460b80dcdf050a2547d17abb1249fc483fe2ac94d384daa3537954d284bd62cfa44f72c0a9300000d41ac090f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e2a5d460b8eb639018,
  0x2482145cafa338bc443b035f0051800f02d42757903663643588a46302c701b850b161c16f3d689e9fd448000d4848e82132e8014358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c246,
  0xb80dd85d1a512ad0a11bf8deb780d44f6d6ec897ab40001a835974512a40090f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e1231816380dc2827f1211bcc32de89ead00006a202048442fb,
  0x2022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e065476032c400006a4c0a41091d04265d00286b0243c0808885f6490428b95f467178887606be00a3002d42757903663643588878652c96a5d46,
  0x53924a164db3068480006a0a09815a2b9a221ac093325207c9131d04265d0028f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e123181638c958822f516470dfbfc85c4b18a8000d41ac090f0,
  0x53c84c0006a3a01ac090f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e12318163952ea305c6646f8282132e884930290568ae5131f262a9fc484768cb1bd179860e2e5a1701805535d39217,
  0x4b47400286b0243c0808885f6490428b95f467178887606be00a3002d4275790366364358887848c6058e54ba8c171991be4fe23dff4761f446d66d11734156690bb630a729651f584559099f24a69795dd0f42e00272520
]
private def chunks0LL_6 : List Nat := [
  0x21c3e9ff1740001a90951f5854b0282cda221ad192173a004878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f0918c0b1ca975182e3321441566931853884cf93ad8e40188e2600001a828212,
  0x4c0000352120d60497c300172be8440f05f6490b509d5e40d90b974144154041d00a0b35305111769800006a0a08492d1d000a1ac090f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e194974,
  0x25b399ff2cf0334de87ced1be2f95a28b8868d10abe400a0028953b55cad00006a4241ac092f86002e57d0881e0bec9216a13abc81b2172e82882a8083a04117ba46338bc443b03302c700a260a24c4287a2435d2c5e68a6,
  0x804f95571490028550db5778d10c0581d13e43a568df0001a8358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c246302c71929be0a152ea30053a08492d2172e8288040559a4a713002e,
  0x638cc8808bb6314b28fa5e5847c9099740001a8358121e151aa5acfa6e37c28511a7d43e6929c00a2145cafa338bc443b035f0051800885f6490b509d5e40d98d90d48c6058e101652410df27f05c4b66bced3e8abc5f25e,
  0xa225d06fb9a21c6c8fb1f4426b0ad68df0001aaa354b9a4a7035812172be8440f05f6490b509d5e4c00170df9cc37c0006a0a0b368886b46551aa5cd2538049802f8172be8440f05f6490b509d5e40d92319c5e221d81981,
  0x72c298960188051bc7d11b11ef346f8000d41ac090b95f4cc95c9f64bc7400006aa7d43ea354b9a4a70358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c329302171991be0a07fd192cd,
  0x72cb78530189aef35008908de8480006a0d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f04117ba46302c7192d4ba8c171991be0a143e9f0df61750ce8072a227c94525e4486b900c7a,
  0x5d35cfa25e8de890d708c79a2300006a0d6048780885f6490b509d208bdc6f9b845f51aa5cd2538404428b95f467178887606be00a3005e40d98d90d6221e123181638c942e33237c14166a8b616740391f24bc890d74b1,
  0x5004b6c63fe6a3214c29782f2444ba0000d41ac090f0110bec9216a13a4117b8df3708bea354b9a4a7080885172be8ce2f110ec0d7c014600bc81b31b21ac443c246302c702e33237c14109511a5ee68e80196167fcba27f,
  0x75b1c80313d2389fc3a3189be2f90abe22e8000350df0d6048442fb2485a87809d208bdcdc1be172be8ce2f110ec0cc0d4ba8cc017c05c0a0e680cd2fa222329490110a051790366364358887848cc7192b326174b8ffb18,
  0xd423035812172be99919c0a1444ba1f63e94b8ba0000d41ac090f0110bec9216a13a4117b8df3708bd23050172be8ce2f110ec0cc09be88744446529a8d52e6929c00a40442af8028c017903663643588878638170ba2b9,
  0x24cc8465292e8b35859f21103c17d9242d427592a46172be8ce2f110ec0cc0b1c5164117b8df3708bc808855f0051802f206cc6c86b110f152ea305c57347dd68925760183b090a472c58c24b8ca4ae9335152694d09000,
  0xa3cb028fa26962298962174960a9be3518aaa78cbce9564ab6ac08c00137c5f2157c492c0006a45e404090885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b113026f92322b882d44c31bf42e0003506b,
  0x5e4671788876060dd3d1a78651591a8df0001a80286b0243c0808885f6490428b95f467178887606be00a3002d42757903663643588878208bdd23181638c96a5d460b80dcdf0509a4a706fa2f3702329497459aa2d85a12,
  0x30cd6cd38000d41ac093323e43c0808885f6490428b95f467178887606be00a3002d4275790366364358887830352ea305c06e6f8283961ec619adb7c6a31546fd3d5a2ac956d582e800035012172be8440f05f6490b509d,
  0xa152ea3511a3cb3565980516b01179b8a3e8990b9a714c5d26bbec53837a6d8be42af7d090000d41ac090f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e1991f244c69cba02a2e8002170f6,
  0xa8c171d6806a3e4117ba46302c702822f370aec8e27f0e824217465256d46042532ac92c0006a0d6049995293e4230028f02022217d92410a2e57d19c5e221d81af8028c00b509d5e40d98d90d6221e0822f748c6058e325,
  0xf04117ba46638c95991f2424ae68fc7230c92cbfd43a7f454ffacd584a01cd0fab2cdada8a12000868dca530001a8358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c3323e51c8c354b,
  0x4a64044290d6221e0822f748cc7194b256645fe8bd3f3feb3688b9a3e8a00870fa525649b5b514c0000355290a01acdf0125f0c02a5d460b82e57d19c5e221d81981028220782fb2485a84eaf206cc6c4625320221486b11,
  0x338bc443b035f00518016a13abc81b31b21ac443c54ba8c17149bfc38c45d8a8000d4b342ab9a55c001b5bfe032a4c0006aa5d4a42806b37c0497c300a975182e0b95f4671788876066040a0881e0bec9216a13abc81b31b,
  0xd4140359be024be2a5d466001705cafa338bc443b03302230780885f6490b509d208bdd09260370ab917d292022140a2f206cc6c86b110f09198e3254fe4bc4914262b18da88920001a8358121e0404442fb2482145cafa,
  0x2c27e0b8920001aa97012172be8ce1f45135b18b0000d4140359be024be2a5d466001705cafa338bc443b03302230780885f6490b509d208bdd09260370aba9490110a051790366364358887806e24a278f630cd6c49000,
  0xa975182e0b95f4671788876066040a0881e0bec9216a13abc81b31b11894c4290d208bdd2331c202ca592b32a5284a9726045e6e157270a2736a6d8be62c248532802560aa88b966f8a2cc335145637e7313f7e0cf9da9ef,
  0xd41ac281be024be18054ba8c1705cafa338bc443b03302050440f05f6490b509d5e40d98d88c4a6abaa1a2f4294684910110a43588878208bdd2331c64b4468f28b58147d121ae51269d6f09f0001a82806b37c0497c300,
  0x39f44632d804fe6c80006a124140359be024be18054ba8c1705cafa338bc443b03302050440f05f6490b509d5e40d98d88c4a64044290d6221e12331c64aabaa1d1a4288bc4f9f4500979121a74fe4bca146362ad444f800,
  0xa8674117872a227c925a8b4486b90b9a772c5d0530187d928c4808c0001a8df0125f0c005cafa338bc443b03302050440f05f6490b509d5e40d98da5320221486b11208bdd2331c652554dc10e1fc5fea1bfe3648c966b51,
  0x606be00a3002d427579036636435888780e623e3b0920001a80286b0243c0808885f6490428b95f467178887606be00a3002d4275790366364358887865208c822f748c6058e325a975182e33237c140462531246c95709f,
  0x5e221d81af8028c00b509d5e40d98d90d6221e194823208bdd2318163952ea305c37d1d8389f34027eaa1ca338c5d1a892d8c62989582a5bcd05d59ae098c10028000d42329806b0243c0808885f6490428b95f467178887,
  0x10ec0d7c0146005a84eaf206cc6c86b110f0ca4c0d4ba8c170df30413eec98801aa1e0140006a172be9991f33f480a38a5713e0003508ca241ad130925721c88e0126647c82851ea234c0028f02022217d92410a2e57d19c,
  0x243c0808885f6490428b95f467178887606be00a3002d42757903663643588878a975182e2937645fe6929c9ccb3e9bab413e0003500511944835a26124ae43911c024cc8f9050a3d44478101110bec92085172be8ce2f1,
  0xa8627c0006a0d60499908ca24ae4391f20a144513092a603c0808885f6490428b95f467178887606be00a3002d42757903663643588878208bdd23181638470029ae79a29a319a76a2a289689f3e671aa18050001a84606b,
  0x6cc6c86b110f0918c0b1c652c96a5d460b8cc81b9be00a27e3b3b26200240d202a8734945228444d462a997a6ead0028000d4404090885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b116647cd009d3,
  0x5685d00006a1194c0358121e0404442fb2482145cafa338bc443b035f00518016a13abc81b31b21ac443c1553131d88e0000d414046512573444390920d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf2,
  0xa868504914220221486b110f04117ba2435c7196f3518c669c0006a2380144908c0d604878101110bec92085172be8ce2f110ec0d7c0146005a84eaf206cc6c86b110f0ca6a5d460b91d9d931003534a87b0b2d7480cbd37,
  0x2485a84eaf206cc6d85a53a34a26a1a141245088088521ac443c4636b6d448b9c63640003506b0a0049991743e64704651200a6f97c300a975182e0b95f4671788876066040a0881e0bec9216a13abc81b31b61694e8d289,
  0x606274c0af26380d98d90d6221e046512124470029743e6c2d0a1424a7469449a7364a0015511a3cc10fd471756078028000d41ac280126645d0f991c119448029be5f0c02a5d460b82e57d19c5e221d81981028220782fb,
  0x10ec0d7c0146003c0b509d5e40d98d90d6224117ba46302c719295537c29940d11a3c1d8fd3d7b16618d74716082640f19269e2300006a0a152ea306b024918df19c202be1800851e0221990b90281717daf15f44904396a,
  0x5ee918c0b1c2aa6f81bb5b1ec45c16092572c2e27a534ff50da69f80991c44c99269e2480006a0262217d9242d42e57d2f12aa670df511a3c8043b1faa86d363884c132649a78920001a809901110bec92085172be8ce2f1,
  0x4fe2300006a026404442fb2482145cafa338bc443b035f0051800f02d427579036636435889812aa6f89e9862fcf5d010742380003508c026404442fb2482145cafa338bc443b035f0051800f02d42757903663643588904,
  0x606275790366364358888ca584723958b0e0f5c39876a5e2300006a026404442fb2482145cafa338bc443b035f0051800f02d42757903663643588a46302c70aa9bea975182e33206e014282901184704958b0e07c9ebc4f,
  0xb5e4e892af0106bc487b0348a0e0e91e26616a199d7d152ce18bb2d27347e8952c0a01cc3ad2fa7cc2caf2c033c01a8f1e02a2560490000d40142854ba8cbe18001310a3c0440b9028170df19c2025557daf15f44904396a,
  0x7078996b39a975191ca4500a142541cf124561f99d33a943cac0000194b03789206a2b40931d070c809d1e265ace59b54ba8c8e6541cfb16334c03d633c019a51580001a80603515a0498eb3966d52ea33204732a00a09e,
  0x2e92a0ac4721088003b9fb60350e38a449a543cb9b0ba7c455fe0ff7b6f414f1972353a69bc1655a95ac71115c0230003203c44e52a30b4881d6a19422e45d00006a0194b0378126400d45693ab5e0504f33624abc041b1d,
  0x24a8e40652c60f2a239004108c048abfc82c4c08d4639da2949f0396a0d95051800001a802850a975184601206a2b6d780c640cd8e931d274c1e96512a3e9140a2393c40e19c89e65acc092da85e0ccc41d7d5e35fc87b03,
  0x2e21cc9cb3204a9740903515b6bc06334640cd8e90b82754b2891070709151cb316602782b5a824accd7857d1062a5f9b5e67074cea50f34f2a0c01cf118000c308b030d28d3800a8d52e6929ca1e0499003515a4eabfb36,
  0x22a54580ce31e93bac51800001a978839190e199fb541e83d000546a973494e50f024cd9901250a14440652c06a2b6d78f682c3188d4c39af39a76acf55e9e81cd379cec222b857348e28c00000d40142854ba8c2312d1f3,
  0xd423002850a975192d1f32e21cc9cb3204a9740903515b6bc06334640cd8e90b8274c1e9651220e0e122a39662cc04f056a225d6d41257a0d3599af03a6752be8839a543ebfaf1152a719c1a7950010c034a14b30c63416,
  0x198000350049a54b1a6b700723d88a91670cf5dc3b019c6690660c86ac3200006a024c801a8ad274cd92281413cc741c33db50ccebed7fb5e495780831520329630782c4ac7b11522d30debb019c60bc66040190d4c20000,
  0x9df4dd56d8e0c4ba9702e7223598fba290809586400805e13c660f67fa5989bcbf8c84c052bbd0800003501266cc801a8ad02827892b1d6729149d03867b6a199d7d62e032961d27ae2959dc4e1684dc9836a68c4581cba1,
  0xa8c8e4201723a6f40200000d41400932006a2b49d00ca58cdaa5d46472788e933102827892af0b5e20d7890f6065d18eb3948a0e19eda86675f58bd7f2eb47e89307a869126950f2e6c2e9f29c3cc011e83db234a78cbce9,
  0x66c7498e93a60f4b2892450288e4f1331070ce44f33d24b6a1783331075f5788a962e43d819749505602009a0e61d43b892a5f34985d3e654294af29c00c67a61b7012245a6b8400000499003515a4e8f11d26625d59b54b,
  0x14c1d87b31e88e9c6c14860ec000352f8028c005cafa1103c009afb2485a84eaf206cc6d2319c5e221d81981638404df44e726d44e290590ce09a30b50ec00039876a5e1880006a30023002850a975180903515b6bc06320,
  0xa6f4b28faad455639702e7223598fb84e124472528760081000001337c264c8b4f12400035111a5804c808885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b1148c6058e3252086faa5d460b8cc82835c,
  0xec0009612ba581380006a00a142a5d46118600202f860004c428f0110cc85c8140b86f8ce1012aabed78afa24821cb530313a60579036636435889d60c4d35e83db13e74e88d2fa86808bf82e9a4c2eb729e32eae4fb4e9,
  0x2022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac4523181638c948254ba8c170200056c11e85308c6b8a051230413e000350b95f4220780135f6490b509d5e4c00030040554b84600063cd3dfe87e,
  0x575446b62cd22f1da7c1d616634a2a3d035e3300006a026404442fb2482145cafa338bc443b035f0051800f02d42757903663643588a46302c7192904a975182e04000b1e85304e119009ae10044c54d85c6d19000035013,
  0x800146647a1902984604c6b943d120c80001a82801337cbe18054ba8c1705cafa338bc443b03302050440f05f6490b509d5e40d98da5305c27c8088521ac4493b3206e10002d8b39e1c0e8b4ba5d43d8588c3e801c0ca5a,
  0x6cc6d2982e13e4044290d6224102000514c1384635c684a05122266a344687b0b310b340c9d68ec3300006a0a004cdf2f860152ea305c172be8ce2f110ec0cc08141103c17d9242d42757903663694c1709f48cc7082101,
  0x636435889045ee918c0b1c64a6faa5d460b8cc81b8400a094c1709f191516a2562388a5c6647ab167462a0c80001a809a46172be8ce2f110ec0cc0b1c0a0322a20881e0bec9216a13ac96a2a9737cbe18054ba8c1700a2f2,
  0x5985fd8b13b3603e9ecbbe1a4330005460266f9ec5871e02217d9242d4274822f7a96c017c05c9a543d85a9c53c13166cf0546689b13ca1883300006a026404442fb2482145cafa338bc443b035f0051800f02d427579036,
  0x338bc443b035f0051800f02d42757903663643588a46302c703f0b590c2d40006a026404442fb2482145cafa338bc443b035f0051800f02d427579036636435889045ee49cdf3320a162ce78703a2d82971f4a235b08b8cc,
  0x3acf40dc13ba24c508b93b0005fc262f80aa04c780885f6490b509d208bdc939be258349eb9b82774487d11777c4dc000131e02217d9242d4274822f737d52ea33005f0171ecb623884b00006a026404442fb2482145cafa,
  0x5f0171130066b85600001337d52ea33005f01709bb4b00c4dc0006a2fe01d7c013202220782fb2485a84eb29034154028c81982145cafa338bc443b03028c0179036636435889045ee918c0b1c37c1002813d14d18a37a7f,
  0x2485a84eb29034014640cc10a2e57d19c5e221d81814600bc81b31b21ac44822f764b52ea305c080408c30f68defeceb1746a2d08462928c5508979740006f8284964564b69817400004c780885f6490b509d20952ea3300,
  0xb18b08d9c54276000352f8028c005cafa1103c009afb2485a84eaf206cc6d2319c5e221d819816386faa5d460b80dc028500aa4ecac1746964dc0208ca4709026b9d362f5e27a7f26e0003513b2fe01d7c013202220782fb,
  0x202102011172931ca08a042e80003501348c2e57d19c5e221d819816381413f8c8a8d52c9bcd253935c028cc10abe00a3001103c17d9242d427579036636434822f764a404df0370805613825a25b008271171ef44a8fbd7,
  0x14c2313d0726b8d2e45a2430c81287c6f032320000881e004d7d9242d42759293b27a5d09792da604ec0006aa8d52c641379a4a72732cf9ae01466085172be80999c5e221d81af8028c00440f05f6490b509d5e40d98d90d,
  0xb81023d04e119009ae3a7684d607d2243acd4687c311a489de89c463d514660000d4c017c0b95f4220780135f6490b509d5e40d92319c5e221d81981638410809bea975182e04000a320661379a4a726bce659e4ee3d318,
  0x37d52ea305c0a027d858ccb1673e9750f3e94468f56c59ab048bb5f1a4f667c1c4a8a3300006a0a0014ac30b4b427c640132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f764a6faa5d46,
  0x606be00a3001e05a84eaf206cc6c86b11652090df54ba8c1701b850b1673da5d2e1187d288d6c598a266498b26e000350052b032009901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d6224117b927,
  0x28c007816a13abc81b31b21ac4523181638ca5929bea975182e04000a1411213ba2e9c26d9748df188f288c8d2e800b13b00062c4834d2e80003525a599445cd28124c4ec0006a2b004c808885f6490428b95f467178887,
  0x26e000350052b03217c0146002e57d0881e004d7d9242d42757903663640594904338bc443b033026faa5d460b8100280cc4a64dc9dd126b82323118b2e8abaa18cc0001a8640132022217d92410a2e57d19c5e221d81af8,
  0x2544a6781370001a8660052b032009901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d6224117bb2537d52ea305c6640dc205434e144d0a4da30cd2c4644f3306e0f4530a251e47d1178024a89450b,
  0x26e000350500266f97c300a975182e0b95f4671788876066040a0881e0bec9216a13abc81b31b4a6014ac0c820221486b1148cc7194b250804dd2d2cca22e68c58fa6fed46329d692c8ca8916b44845d40d20b0e7963cc01,
  0x59ab048bb5f1aaf667c1c4a8a4ec0006a00a560640132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f73026faa5d460b814129937b1673db052e3e94468f56c598a26a19b8360d7dec8d5,
  0x5e40d8822f72026faa5d460b8100029581984dc4fb0b2771e84634b2046184f8000d456009901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d6224117b92737d52ea305c0a162ce7d2e3e94468f56c,
  0x1a8640132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac4523181638ca4df54ba8c170200050a027c3813d14d1ea312533165d1cd54359827c0006a190c017c0b95f4220780135f6490b509d,
  0xa1406409f4fed346528b25e6e288d2f6fe43ac65846a2330ac3580094a69718513e000350132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f748c6058e1be0e04f4533fb8a24087b0cc,
  0x2022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44df3ce7b27584c87e8ce3200006a5f0051800b95f4220780135f6490b509d5e40d98d9045ee918ce2f110ec0cc0b1c202ca5929bea975182e040
]
private def chunks0LL_7 : List Nat := [
  0xa251d89699b3acf38640000d427c09901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d6224117ba46302c71929be0800142828b25f4bec658426ef38641d66a2ff864000b166187b3fb26e00035013,
  0x110bec9216a13a4117ba46172be8ce2f110ec0cc0b1c64a0de71518a581c881290574a08d7ab9503150ba0000d427c09901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d6224117b9be08001464530,
  0x64a4bc96d3030a00035085172be80999c5e221d81af8028c00440f05f6490b509d5e40d98d90d202ca40d019a7d008969800001a97c0146002e57d0881e004d7d9242d42757903663640594974190628870c80001a8098f0,
  0x2482145cafa338bc443b035f0051800f02d427579036636435889be69af5c1707027b1bceb4a246401ea19c60001a809a46172be8ce2f110ec0cc0b1c1103c17d9242d427592850a5f4c1459b2000220780135f6490b509d,
  0x1a8d91850269185cafa338bc443b03302c702827f13e404442fb2482157c0146003c0b509d5e40d98d90d6224117bb25a975182e04000b630e30c83716103813d1991bda89d668928817232a863200006a026404442fb,
  0x2d427579036636435889045ee1006410226e3200006a0269185cafa338bc443b03302c702827f13e404442fb2482157c0146003c0b509d5e40d98d90d622410df54ba8c17020005190d7e3b02e3acf389eca201201ea18c8,
  0x21ac4523181638ca5929bea975182e04000a1413f985364320c4b4d05c0680ccd2a1f50d4e0099af399e82cfa6e8cd5a28ba227d15798088a524bbc1119000035185026404442fb2482145cafa338bc443b035f0051800f0,
  0x8f562c383d7300000350132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac4523181638c94df0a609cf5e0158b300000350132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b,
  0x69a7400006a5f0051800b95f4220780135f6490b509d5e40d98d90165267178887606604df10e30094d5754338c00035013202220782fb2485a84eb295f0051800b95f4bc81b31b21c214ce2f110ec0c86b1137d4f847980,
  0x338bc443b0321ac44822f748c6058e040a6144847b4d03543cd73d70e029a3d1d10001a8099011103c17d9242d427594af8028c005cafa5e40d98d805a975182e1be3a0438640400a0600e317fa60d34479c6000064c5090,
  0x636016a5d460b86f8e810e19027c4299c5e221d8190d6224117ba46302c7287d3e96223c533d07ae75ac590230c6ba391c60001a8099011103c17d9242d427594af8028c005cafa5e40d98d805a975182e1be3a043864085,
  0x2ff50dcd2cc3a2000352f8028c005cafa1103c009afb2485a84eaf206cc6c80b29338bc443b033026faa5d460b8014281d021c744e325355d50ce30000d4718098885f67448d9011e0490b509d652be00a300172be979036,
  0x9d0090510230c6ba37d1220e7588dc43424000bf3ce8de759050000e029a3d20200151aa5cd253943c284d79ccc6167d11a6eb355a1fb0001a97c0146002e57d0881e004d7d9242d42757903663667178887606604df253,
  0xa084ac597e79cd2ceb4768ca8c966b519294442702a3ecf067229e424000350401e004c808b95e29197d19c10ec0cc0b1c600be0442fb2485a84eaf206c2140a31b21ac446420238c27c822f764a6faa5d460b80142847a,
  0xa1e8090930b3ec8288118626e6ba37d123ac46c38a170007d8f90723ec000350401e004c808b95e29197d19c10ec0cc0b1c600be0442fb2485a84eaf206c2140a31b21ac4464202a8d52e6929c38c27d9292737c17199005,
  0x622918c0b1c64a6fa9f2021f488ac5bce3ad195ff3514500023d40209c8880006a38c3204f8132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f748c6058e1bea975182e332080014281d1,
  0x13abc81b31b21ac4523181638c94df54ba8c170200050a085d142532ff4fea18fa599445bfb518ca75a4b232a24a0663a1885f4a4c32170001a809901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d,
  0x42b0d649183454000350132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac45231816381c09e8a68c48a00010226e8600006a38c3204f8132022217d92410a2e57d19c5e221d81af8028c007816a,
  0x57a35513beb454000350500266f97c300a975182e0b95f4671788876066040a0881e0bec9216a13abc81b31b4a6100641c645085c4f90110a435889045eecc802bce69675a3b4653708bd5742e05535e8d29c4e47d9054db,
  0x44e000350401907191421713e04c808885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b11208bdd23181638c94df54ba8c1702822ab164090c1868df188eb4a200e46c65530a243e9409ae735479820de,
  0x454100641c645085c4f8132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f748c6058e32537d52ea305c00a142c59024311e8c346f3ad2880391b1954c2890fa5026b9cd51e60835513bee,
  0x26214780886642e40a05c37c67080afb5e2be8920872d4c0c4e9045e4bdc1b31b21ac444f8c838c85d1422a9a4a7113bce69675a3b1b845f2c41524b424829859f613e001ebbce9be8561a9a29c7684691a07b292c0006a,
  0x3a47898e8386616a2a5d464729140651fa24014282bba1f355222a3a874566f231598a7288ce655e9e9104be38c000350126400d45693ab5e0504f33624abc041a45a4709046bf5acc904640000d410002850a975197c300,
  0x63acd99001413c4959ca45274748f10386616a199d7d62e1380652c14b52ea323988547e8930700a140e3111a46320468b41ac262b33d7482c7e4c3bd2608280006a13e0d4568126400504f5af274cd892af0106bc487b03,
  0xd40499003515a4e99b245028278e91e263a0e1985a86675f6bf9390194b1fdb684a815a052170001a80932006a2b49d33648a0504f1d23c4c741c330b50ccebed7f272032963d763efedb42500ac8480006a13e0d456812,
  0x1a84f81266d52ea33204720301a8ad8840504f12563ace52293a3a47881c330b50ccebeb17b5ebc041af1272cc68fd12a58c1c200050a02942720a39e011a5a121acf650b95e2ad44697b4318019888da563c95033000,
  0xa8ca7109a0a0001a802b4b0a027c0651206a2b40931d070c809d1e208121166d11a3eb082b01413d6bd9b1255e020d7890f606ce5229d26616a199d7d62f5fea5d46472c1d8f9567af1386b030786545d42449a4a71098c0,
  0x3eacaaa220e2cf03c600000d41404f80ca240d45681263a0e19013a3c410033139a591892a48459b4468fac20ac22c0a09eb5ecd892af0106bc487b033a4cc2a5d46472015a58c06d0545054d24888c5d44960603000054b,
  0xa1f45e6f2315995f9f9bd91ac7d40006a0cc27c09336a97519902390180d456c4202827892b1d6729149d1d23c40e1985a86675f58bd7fb5ebc041af1272cc68fd12a58100284624a92112d2cd58544460004a5d4a0a8a55,
  0x6a2b62113a3c4749989cf48a0504f31d070cc2d4333afb5fe8fd1260e014281f522348c645091acc31df31f3ea0003554600af62c389f024c801a8ad2756bc0a09e66c4957808363a0e2a5a3948a0328fd1260e1415daa3,
  0xa2aaee91d2611a1980006a13e032960c00de198093366400d45681413c4958eb3948a4e8e91e2070cc2d4333afac5c9cd1fa24c1c02850a967d52a4c726106d8f9567aef006b1f50001a84f80ca581bc09336a9751990239,
  0x4720328fd1206a2b5838050a06795db4a190358600000d427c1a8ad024c800a09eb5e4e99b1255e020d7890f6062a5229d23c4c741c330b50ccebe93966352ea323901947e8952c00a1422106618073cfa916a5c95261a44,
  0xa580152a4a88de018e786f181354ce82609c719e041e222260130000d40d4568126400504f5af274cd892af0106bc487b03152914e91e263a0e1985a86675f661a44a2b50ca8856892e19a102604c0004f81266d52ea3320,
  0x2ad5fed7af0106bc583d2e2a2f01e08d6b0e675e905818e1600006a0a027c0932006a2b49d5af0282799b1255e020d7880ca24c759ca453a47881c330b50ccebeb170801980b95ea2352d989758ca4c28f95663e4e6a3239,
  0x415348f18000d40499b32048a0d45681413c4e8e91e263a0e1985a86675f6d79255e020c54b38030ce58b9560194b183bc03c63582b1a738c0003501266cc801a8ad02827892b1d6729149d1d23c40e1985a86675f58b817,
  0x4140c2693a848805c0006a04c1404f8126400d45693ab5e0504f33624abc041af10194498eb3948a748f10386616a199d7d62e100330172bd446a5b312eb1949831fa8c8e68fd2c00a1bc2c1cf950718271516190b961231,
  0x4c0003509f06a2b40932002827ad793a66c495780835e243d81a453a47898e8386616a199d7d152ce19cb1766352ea323901947e8952c080014280662ea05e3295e63e4c2888263c71bc4585803071827151618159613a7,
  0x4148c66906600074985c904881600006a13e0328903515a0498e81705e3199001413d6bc9d33624abc041af121ec0d9ca453a47881c330b50ccebeb1766352ea3239080014284a88defec021162ea139a5b1a9a49123dc90,
  0x13d6bc9d33624abc041af121ec0d229d23c40e1985a86675f454b38a975191c8400a00980c2172a35dc130000d427c1a8ad024c800a09eb5e4e99b1255e020d7890f60678aa5d464729140651fa24100028500b0b35613f3,
  0xb5e495780835e24e6a5d4647347e960050a0198e308b04d5b0a8a5059ab09f9d28462aee8782600027c1a8ad024c800a09e63ace59b54ba8c8e406040950fec8b1c60001a84f80ca240d45681263ac1c0b8ac0cc31990014,
  0x415348f18000d40499003515a4ead781413ccd892af0106bc40652ead8544e300048ad05df2cd584fcd18c160314a287abb0cc0003509f02e3180651206a2b40931d60e2b19013a66c9140a09e3a47881c330b50ccebed7f,
  0x13e0328903515a0498e81705e319838ac6400504f5af274cd892af0106bc487b0348a748f10386616a199d7d152ce2bfb31a975191cd1fa58014280260de198e31cf7defa8a89e3617469220260000328fd12024c8161231,
  0x1a84f81266c0d456b200282780631d67352ea32392747889cd2c04c9525411624a914e90386616a199d7d62e13803512a3e05d4282f66210002850a86aec8886639f48e9308d0cc00237ba82ea0c228cca3221980006a,
  0x4724e8f1139a580992a4a822c01a8901705ec1c565af24abc041af121ec0d228050a078d2206659a8c5f986600027c0603515a0498eb3966d52ea33204732a09d1e23a4cc68fd12080014284d263473e87abba47498469e3,
  0x4724e8f1139a5895254006a2547c0ba8505e319838ac02827892a453a40e1985a86675f58bdaf5e020d9884000a140270666bcd61a22c00de4c2a246f9945d4c8c510cc0003509f024cd81a8ad6400504f00c63ace6a5d46,
  0xa0318af31f2ad4bdf9c4e4ba4689854383caed2b11104c0004f8126400d45693a3c44e58eb3966d52ea323901944a9630708005c560c605e0992a4a800c199a0bfb0de05c0006a04c27c0603515a0498eb3966d52ea3320,
  0x312f5c190266d00bc2344e9a44c14e4083cd1e60092a251430130004b4974330000d427c0652c0df52c458a564c05c093366400d45681413c4958eb3948a4e8e91e2070cc2d4333afac5ed7af0106bc49cd4647347e89005,
  0xb5e495780835e243d81a453a40e1985a86675f58bd120800159332700c09a9795e6d067a9fd3e4880980006a0a027c0932006a2b49d1e227205c3333602827892b1d672914e90386616a199d7d62e0328904000b52ea308f,
  0x2827ad793a66c495780835e243d81b1d672914e91e2070cc2d4333afac5ebfd4ba8c8e4065120800142852f2bd0280336833d4fe9f2441580003509f0180d45681263ace59b54ba8cc811cca80a04e8f113902e1980a09e,
  0xc359eb02600150e87a443c60003509f0180d45681263ace59b54ba8cc811cca80a04e8f113902e1992281413c7481c330b50ccebed7f6634b18380504c2945608f312f5cbabfc8e43fc4230104c0003509f06a2b409320,
  0xa0992a08b616912a198a0fe508130000d41404f8126400d45693a3c44e40b86602827ad7b3624abc041af121ec0d229d263a0e1985a86675f454b38672cc6a5d464720328fd12a58c1c02ca804c1bce79e3314aec600c8,
  0xafac5c1304e618032a5d464734b12a4a800d6bd78083152ce2bf99e180d288a8906021fc0006a0a027c0932006a2b49d1e227205c3301413d6bd9b1255e020d7890f606914e931d070cc2d4333afa2a59c54ba8c8e40652c,
  0x62e0982705027205c335af5e020d7890f6075fd98d4ba8c8e40652c60e015862549501fea19e348873c8ad3e60223eb93d78e45d43f8000d427c280126400d45693a3c44e40b86663acd80a09e24ace5229d2070cc2d4333,
  0x670cc583d728e45d4e803b70ce80f296ca100ec00543a7c910fa8000d40499024506a2b40a09e274cd8e91e263a0e1985a86676bcc498ca5e3000006a13e0d45681263acd99001413c4959ca45274748f10386616a199d7d,
  0x22ac06b903b65497cfa800a474984688d0001a84f81266d52ea33204726781a8ad02827ad793a24abc041af121e1400b8c004c0318eb39a581fc45ca822c014201e26064e43306f0b0019c8cd748a7481c330b50ccebe8a9,
  0x9a4fcdaf3db5384694f4e3a1a3d01d8000d427c0933606a2b59001413c0980631d67352ea3239a581400b8c00fe22e541162747889c866b5e495780835e243d81a453a40e1985a86675f6bfb31a3f44983805a5e7d55d88d,
  0x3ea23c4f80c06a2b40931d672cdaa5d466408e6960501801fc45ca800a1009d1e202827892af0b5e20d7890f6064e43306f04c4582c00648a7481c330b50ccebed7f66347e8930733caec469156035c81db2a8e49112f975,
  0x63ace5229d23c40e1985a86675f58bd7f272cc6a5d4647203296307080014280170cc0986007f1161be541160b07d44783ba8678d221159a4c054e5729c6caa3925f2ea79a88bf37b64694f4e9808ac4a3ce702e00035017,
  0x6400d45693a3c474998d8b26e31a310a5a24cd80a09e24ac759ca45070cc2d4333afac5e8f956b5ebc041af12bc3daa5d46472c1c028507e72586b1307800980006a13e0d4568126400504f5af274cd892af0106bc487b03,
  0xa00ec330c015950c47a44064f6e6911a53ca70f33688080be3e92a2514302c00013e0329601730c0499003515a4e8f11d266362c0a09ea24cd82054ba8c4dc1311aa8615918cd25391181d8000d427c0652c02e61820012,
  0x5e020d7890f6067889cd4ba8c8e4028503c743c3323104c1fc0006a13e0499003515a4e8f11d26625d40631d672cdaa5d464734b00b9869503dac581413d6bc92af0106bc487b0348a0e1985a86675f58bd7f27344820005,
  0x66362c0a09eb5e495780835e243d81a45070cc2d4333afb5fc9cb070800142807f0080ec2c0661806fe390aca864c04208f488d6580cd21fe0c9ed91a53d3bc9f40176c1b8190000d427c1a8ad024c800a09eb5e4e99b125,
  0x3a4cc6c581413c495228386616a199d7d62f5fed7af01064e4200050a019856256076da2050060b00015da452ac5720fbfd6036083f1dc7ea0ec0006a13e0301a8ad024c759cb36a9751990239a5805cc34a81ec4e8f11d2,
  0x1075f578d7f62e05ec58f630d2a01919e5764442c13704c318af1562b80ee313011302946e0c86bc0118d3439bc0f9a81e100a0003509f01947e8903257644409336a975199023933c0d456b1d6734b00b9869503d89d1e2,
  0xd4142a5b5e69ad61a20cd1162943793026f18942c512f0646320260001a97895e2b8d79808dc02e00035050a975180284013e0481a8adb5e031903363a4c749d307a5944a8fa450288e4f1331070ce44f33024b6a178333,
  0x6a2b6d780c66c7498e86b274c1c4f52ca2547d1c83867278892853576cc196af02236a041b331535f59c57f62e070c681704c3586403b06422da5987080002c586f6960ec0003515a0498eb3962e3842721782c1d419000,
  0xe88611434b0fe00035040640048780885f6490b509d208bdcdc22f2022145cafa338bc443b03600be17903663643588a46302c7002893a975182e1be0a14b1ae03b26cf413f8744501600006a00a142a5d4648a0517c012,
  0xa06f99954ba8c170938051264117bb29048160dc246302c703fb4d45ef40eb08d0e02989eb2552052e4a28b05d4455cd1a83a3dc1495009827c0034bb164087b1864306b8f9c1d573479820800982340006a172bc47827f,
  0x21ac443fb2904849d9922f370161a6bd03ac2349e8a60e027d2d1f355cb358a2289a54448b82e5389226bce6932abd0ace7b1427c0006a080c8080812110bec92085172be8ce2f110ec0d802f81e05a84eaf206cc6c86b11,
  0x172be8ce2f110ec0d802f81e05a84eaf206cc6c86b1165352ea30552d734a9029c534a7a868ac0001a828040640048df54ba8cc017c05c1e0014442fb2485a849a46172be8ce2f110ec0cc0b1c13a4117b90110abc81b31b,
  0x110bec9216a1262748205037c9185cafa338bc443b03302c717b90110abc81b31b21ac443fb5f6520901ba18696e589e8a60e08a15cbfb22e334888294ecae94119199a3d0000072a0130668000d4c8080812110bec92085,
  0x302c700289324f52ea305c6646f82807f13ed7e890071e85c8f9bd05207581d94b2382345349405c0a688d1e72c7e9421ae1d31921201e0520015cc1da343dc148cd0520003509fa254c2a5d46080c80093005f017078005,
  0x484117ba46302c719280512752ea305c06e6f94803b2381fd40ab99921fc0006aa23479cb1fa35c3a61204c0fe00035040640404090885f6490428b95f467178887606c017c0f02d42757903663643588b290484117ba46,
  0x172be8ce2f110ec0d802f81e05a84eaf206cc6c86b1100a24ea5d460b86f8b91d37a0d343f87f0014482c0580001a828040640049991f3052614808885f6490428b95f467178887606c017c0f02d42757903663643588b29,
  0x5e221d81b005f03c0b509d5e40d98d90d6224117ba46302c719280512752ea305c37c1403fa28696d62c59021ec618d70078c4d0940b51a3cc10261006b42004c9d60748aca9d3007400035058080c8080812110bec92085,
  0x5f44904396a60627449981208c957931c5ee0d98d90d6220a4c28580741d11434bb164087b18635d18940d11a3cc106ab5a01c078263a73acd75e8bfd388416a28290001a82c040640048149852022217d92410a2e57d19c,
  0xb164ee27bd93600e8004628f46196644f7b26c02000001804c780885f6490b509d208bdc0289337d52ea33005f0171e73ee35cc111f80e6c40e80006a00a142a5d46080c800924637c67080af8600214780881721717daf1,
  0x8494a291abe0cb13dce9b1080000350d27b2100d839a0800003500c0269185cafa338bc443b03302c702827f450404442fb2482157c0146003c0b509d5e40d98d90d622014499be06e0a439511a3c3541d22444c23182040,
  0x636435889045ee918c0b1c64a01449d4ba8c1702827f074a042058b20461a3103a0001a95c80c0269185cafa338bc443b03302c70440f05f6490b509d64aa053fa285f0051802f206cc6c809be06ef3912529a5cc60fa040,
  0x338bc443b03302c7192837502ae664c4f30c1600006a600be05cafa1103c009afb2485a84eaf206c4117b8051266faa5d460b8329a69b80800003500c026404442fb2482145cafa338bc443b035f0051800f02d427579036
]
private def chunks0LL_8 : List Nat := [
  0x20ac11ec9ae01c00185d1a4a62340006a01804c808885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b1106e1fe27c2e44c2000058b30d1883f8000d40317c013202220782fb2485a84eb290489185cafa,
  0x2022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f730c6ba34c999be7304f8000d40305caf11aa2157d01333821d81af8028c00440f05f6490b509d5e40d98d90d208bdcdf0de57afade100e,
  0x5f0051800f02d427579036636435889045ee918c0b1c652c940289337d52ea305c6640a4280404fe0e9141d676466117b9a59aa402c51e1aab02a29991001384602a11a7d8074d25389204fbd9496c780c00e0001a806013,
  0x2485a84eb2550347a8884e14c0380289337cfec1d5301f4f5c6abd963c4449604c074000350131e02217d9242d4274822f700a24c5caf137c6e1603d7a8a3558f3d90740003500c026404442fb2482145cafa338bc443b03,
  0x6066058e0881e0bec9216a13ac9540d116000a57902a1182980700710abe00a036636434028932026faa5d460b91041d3022fc130960d2b3ef5d29a8a1f88881d0000d41400601348c2e57d19c5e221d81981638220782fb,
  0x302c70440f05f6490b509d64aa04822f735cc102607230cc0014af2054230530072022157c01406cc6c86b11652014499bea975182e0507d4758ccabb388d3ecfa539a4a714d4df1000003505001804d230b95f467178887,
  0x747da9708d030b345603a0001a82800c0269185cafa338bc443b03302c70440f05f6490b509d64aa068f51101c4117b8051266faa5d46600be02e1ae608130400d56c4d3ce20800001a80700c0269185cafa338bc443b03,
  0xb8cc81b9f60e0f39eb9d63702b04682c3e813288d1e258665420995db334400000d40380380c5f0051800b95f4220780135f6490b509d5e40d98da46338bc443b03302c71929bea975182e3320521404628105544440441,
  0x26bec9216a13abc81b1045ee0144984c3328fce259113e0003500c0269185cafa338bc443b03302c702800e00e8901d029110bec9216a0312513f90110abe00a3001e02757903663643588b290484117b8051266faa5d46,
  0x7a06c179b9d69ebb05a89f000a094254419a0003500c026890808885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b1148c6058e1be6641428f4415087584fd82217218560000d4031802f8172be8440f0,
  0x36404d230b95f4671788876066058e0504fe890560cd13e4453b178323190560000d401c060132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f7302014499bea975182e0370a01304f9d6,
  0x1e0bec9216a13ac9428545a88a5c4f8000d40e80700701804d230b95f4671788876066058e0881e0bec9216a13ac94148504480624a27f3642005651116a27d41545a88a5c400000186c888a765045e0c8c6416a0003500c,
  0xa24cdf04c1582646907e13ecedeb9b83614c2288fa6a2ce9de9d622e6661823f13e0004f8b313e000098f0110bec9216a13a4117b8051266faa5d46600be02e36269e710560000d404d230b95f4671788876066058e088,
  0x338bc443b03302c70df54ba8c1701b8501014a44f911609092d0d235727d294065612e758582c36245e27b1e4fe508070000d401c060132022217d92410a2e57d19c5e221d81af8028c007816a13abc81b31b21ac44822f7,
  0x525189fd9b218c0b00006a018be18001310a3c0440b902867080afb5e2be8920872d4c0c4e9045e4bdc1b31b21ac441d00e2048603f98501c0003503a01c0317c0146002e57d0881e004d7d9242d4275790366364117ba46,
  0xa246e28fabb2226c8c2a8215010016d8f67acadeb82e27a1c0491781003301680067721ac809200004c8099c37ccc888d4ba8c8345e5669ae7ad4e2728ea2000001337c3c0494640fc5e1a787f0000d45683a0005bc7b186,
  0x1e004d7d9242d42757903648c671788876066058e00512603a8922f2020dcdc51f5774b01482c05a8a2171580095b29744fa474a18c2be05a0000752c0580e8099011103c17d9242d4275948051266faa5d46600be02e037,
  0x10ec0d7c0146003c0b509d5e40d98d90d622604df54ba8c171990501323443f46d11a7d9febfb2ac1d80006a22360ac8040acc7143239d080000355822221956139d11a414e29f60ed498bf0400001a81d3005f02e57d088,
  0xd404c808885f6490428b95f467178887606be00a3001e05a84eaf206cc6c86b11652090c080512649cdf54ba8c171991110a0f5c205230301d9ec99120ac78fb08d8429695d0400001a809901110bec92085172be8ce2f1,
  0x818ff6c802d0001a809901110bec92085172be8ce2f110ec0d7c0146003c0b509d5e40d98d90d622ca41198100a24e8922f37d52ea305c66547d5d9110a01f906bdd780d451591d94694e6929c490a7a71c99a1a86c3b000,
  0x5eebec8212413a5a8200000d403a8951f5764469602900b52ea31b8074be18001310a3c0440b9028171231be3384057daf15f44904396a6062744998164aca58e2f206cc6c8682d6222982708c054100b7986430c78ab076,
  0x82c138100000d40a402850a975180752ca2547d5d82d0800481adaf0a6c819b1d263a1ad8393a48a0511c8386727884f330662496d42f066620ebe8a9afec5d9c01c31a05c9bc4200c010e30c81acd781000e00004c78088,
  0xa8c170d92853ee248168000d4038148050a152ea301206a0301d32066c7498e86b60e4ea8951fb5e9140a239070ce4f10535762799833124b6a0b91d3400bc199b0f1075f454d7f670070c681769a2686b07519006002494,
  0x1e0014098885f6490b5093a97519802f80b84708089d6520919283709c0b64a4c900c0b40006a026404442fb2482145cafa338bc443b035f0051800f02d427579036636435888051261403115537c3d9eb87064a13994d4b,
  0x5f467178887606be00a3001e05a84eaf206cc6c86b116520919280512649c283323e752ea305c9286c8c2a853ef074fb07f90d1900f81f000be0099011103c17d9242d42759482424e0dc0308c83b324c2880000141991f3,
  0x69a01de81d802827579036636918ce0876066058e10165221414d2ca2547c8e2bb2220b44001f14c0a9eb96f63c1fe692537d8475de9560ed02c0f80000b52ea329c490a7a71c99a1a86c3f8000d404c808885f6490428b9,
  0x1261405caf15f418aa5d46600be02e34d00ef412319c10ec0cc0b1c13abc9928400522994082a7af444d7201608132cf8ac05a000350206640380995537c1405caf15f4188f98f000a2217d9242d424dedd4ba8cc017c05c,
  0x12752ea33005f01700fa902386f8aa8b95e2be83134d00e27579036202ca41224633821d8198163849c1488005b250d918583a7d95cd11a3c334fd4868c96084c81e1580a40006a03e038100132aa6f878005110bec9216a,
  0x1e02202e1be5f6490b50933a007c0006a00a142a5d4601c0817c3000263c0443321721002e1be2aabecf9af15f44903116a13a24d92b4d00e07d4802909c45c7c89f3740380006a0a0038103323e63c002813110bec9216a,
  0x740d49d5af02827892af010603289307a3e014e91e263a0e1985a86675f454b3831a14c070c00d6071a68d611f4bd603f5576d840856624226abf9390cccc4e98758633489829c78f3c54f02000003802d4ba8cbe180013,
  0x38d3447d2f5814795dd4ba8c8e5838d61915fce83015e23e08ac421000009813f0ec1387c11585e1fc0033781c0603b00078f1549804c0013a9d1b8b2d80b40054ba8ca714f4f10520003501f024cd828320a975191ca45,
  0x1f478641d0602ce58b8175e243d81d2c12208014cde07c0b52487f6eef003b01814a4a65d0200001a82801f01944a8f80e00a0499b32048a0e80a09e06a4e8e91e263a0e1985a86675f6d79255e020c54b3831a14c6006b,
  0xa100605284a5fc1280006a10152c2800e03e3000906b074c741c320028278e9035274789981390cccd922da86675f6bf805b5e49578083152ce0c680ca2414c0e34d134c1e8f8d611f4bd60361a8c8e5fa8105775989084c,
  0x1915fce8301134c5c0baf121ec0c9c86622334a6f24407c0b4253660eccdcf6818a1107d2600f0001a8064de024cd9902450740504f035274748f131d070cc2d4333afb6bc92af01062a59c33962e4e69612927e515bbbc0,
  0x9d34cd5680e0001a80f80ca24048e93200740d49d1e2662c759c820654800403360a152ea323948b6bc0a09e24abc041b07a3e0141c330b50ccebe8a96706342980e1801ac0e34d1ac23e97ac07eaaedb0810acc484078e2,
  0xa152ea300e03e0481a80c074301903363a4c7435b072754b28951fb5e9140a23907078829abb13ccc09c925b50199783331075f5788a9afe43d9c303038635a689a1ac23e97ac07ead840856624213007a70052a78cba44,
  0x58065156d11b1cac6a4ce7b04aa20fce32a20400006a01cc34808500260e99001413d6bd780835e243d8186b4894f99b1d23c40e1985a806a2a40651fa254b122d4b13423e618a509d058af1562352f1e013001e00035005,
  0x3124de0b44209c01a6182f6bc099605440200003530d202c80f1139026032965464e09500750f48a0e80a09e66c7497e8386616a199daf5e020d7882262f47e8906b00a6340e54b538141a6bdb09ea78cbb6169f3a69b967,
  0x48943c0f82262f4497e81001e15966b5e01e00045986030d2c0f8000d4039869010a004c1d32002827ad7af0106bc487b030d69129f035152748f12fd070cc01131701947e8952c6624e40298d0395193825401e040b9b1f,
  0x260329600ea1e07e9f1d26407897e8386600ead781413cbc04182262f47e893310a152da6b5e2e6c7cc4ac06890589bd44260138d7c5102000035005038635869010d604c0652c01c1401d32002827ad7af0106bc487b03,
  0xa1e07c113173a478998d7f2bcb02a207d130080b78f68c90581f8a5180ca9debdb108a7980cef27c91ddb3f80dc080000050386348086b0260329601f3a4c80f1331075108031cf697190528200001a80281c31ac348086b,
  0xd691287d2ca965bc7b416180f6d4f1979d34dd56d8ea92b9c88d660fa2618f2298c90cc5293077a0980006aa8cc34808130194482803a6400504f5af5e020d7890f6061ad2200f168c1e8f8d6020159380050386369600e,
  0x3e03c5a0d602015817a70041445f9826884018e7b4b14a499edc4d53c65e74d3755aac6c74e7a9269088c4a7a6292c48c301e0003530d20204c1d3200282799b11aa8c9c00651260f47c6b0b401c142d7af0106bc487b03,
  0xa7298410231a1e0400f80f00003a9c850a972f1464be8cc764100009873393d0100001a9869010260e99001413d6bd780835e243d81835152748f12fd070cc18380ca3f44a9633148a1ac0298d0380382854ba8c91287d3e,
  0x1104044eb290520000903a640cd80a12513c0980006a00a6340e546a96a700705061a4059033602674835a450287881a80c074bf44f2f0272cc696512b5e0e041b301536a007d43a7f35e7305659a19967d116bcabc4d073,
  0x10abe00a30006cc6c5cafa338bc443b0321ac442018505c329a20a2465631a8974313610661378a2d61f508c0940003501206a0e9903363a44e922814afac3991b33b500b40054ba8c0a409026640cd807a3901e000098f0,
  0x35cf38278000d4141991f301d4fa878132022217d92410abe00a30006cc6c5cafa338bc443b0321ac45232fc0803c025202099449afa24012fa82600020249188a327a0fa87f1cf4441300006a0a0cc8f98132022217d924,
  0x48cbf0200f04041fc27d120fe000ce1550e6755e80800001a80753ea1e04c808885f649042af8028c6c5cafa338bc443b0321ac44c0a465f81007805040488a3d04f1f846c2751f862f42219566a2b01e05441a21fc00224,
  0x5f0051800366362e57d2f110ec0c86b113029197e00503951a76cd79cc7ed0aacf4686169bb6b4c2ad004acd939444c49f455f00a229492ef044468000d403a878132022217d92410abe00a31b172be8ce2f110ec0c86b11,
  0x26404442fb2482157c01460072c1b31b172be8ce2f110ec0c86b1148cbf07809d64a24d2418d038a71b580905c80911180b167d8e797e7b12654f215a1a2480006a0a0cc8f9d4b10a4740999c3ae03a9f50f2022217d924,
  0x13ac9449840664920c681c538808510a611ef5c530002045c0d70f6a2547cab40b7801f85300013f1e82736903001234c9939c856868a200162cfb1cf2fcf624ca9e42b4344f8000d414007d4ba8c0153202d6647cc0750f,
  0xa0249381f615855439a013aaf1288a9e32eae674d37a58ab51aab1b1d114e1092000dad1102e1580003500fa9751802a6405a6140753ea1e04c808885f649042af8028c00e58366362e57d19c5e221d8190d6229197e0f0,
  0xa02487e11a14c7cc39a014e0f6e88a9e32eae674d37a58ab51aab1b1d114e10920001a80753ea9603ea30054c80b44291d026670ebaf8028c00e58366362e57d2f110ec0c86981110bec938f013ac944990148c1019901c,
  0x5f0051801cb06cc6c4298d038038281d723a2352997f3a34fcaa8fa6d62340000fa9751802a6405a72d2429c01c24aa188d11a0003500ea7d52c07d4600a9901688523a04cce1d7172be9788876066047809348c1019918d,
  0xfc000350132022217d92410a2e57d19c5e221d8190d622605802f800a6340e00e0a152d2997f3a350e9fced9af398aa9891f4b3288b7f55e53a9c9e5406986358920001a807d4ba8c0153202d172be80999c5e221d81981,
  0x39ef384e0000d403a9f50f026404442fb2482157c0146000d98d8b95f46717888760643588a465f83c04eb2500a24c2033231a0702854ba8d50e6bce63e6b3cfdd374fead1192cdb18f4288974b087d14001f1382643f464,
  0x100404442fb2482145cafa338bc443b0321ac45232fc13ac942001c0a06247e2181389fc1704a194d113858cb08d44663ce2b01280006a01d43c09901110bec920855f00518d8b95f46717888760643588a465f83c03fa02,
  0xa7c04c808885f6490428b95f46717888760643588a465f83c04eb251266340e05011a1f84004a0109fc3f89cb16020003d069a020040000d4014c680fa975193202d0263c04988d01ca71242f8028c00e583663624a9f07e,
  0x8d21f80006a01d4fa878132022217d92410abe00a30006cc6c5cafa338bc443b0321ac45232fc0803c02827f11e1890104f6b94b0023ce2e00b03f82a9ae1280006a01d51aa5a9c00a03d2426405abe00a3003960d98d892,
  0x6a36301645105800035005038634780930262748208864abe00a30006cc6c4904a01d4fa879015f6490428b95f46717888760643588a465f8cc82854ba8d50e76cd79cc7ccfdacfa6ead145a32a22f40fa1892e92740f9cc,
  0xfc131381f605855500b4d7b74441729e5733a677d2c56207e7387f3449e22502c0014323516c0d8f4c3f8000d403a9f0855f0051800366362e57d013338bc443b0321a2217d9010801fcc282e804d35a20ca09c626c2174,
  0x5c8091147a7ae5608d8df20461a4d04c0013a4ce155402d368882e56312a73a780940003500801d51aa5a9c00a03d2426405abe00a3003960d98d892a1e04d232fc1103c04eb252082e57d0933381019903731a0702804a,
  0x6647d809901110bec920855f00518003663667178887606435889d601d4f82004c3123f2c22184450085658c09cd462884c0001a85cafa6647d809901110bec920855f0051800366366717888760643588a465f81007834d,
  0x46b4dd30ab493e130250000d403a9f0132022217d92410abe00a30006cc6c5cafa338bc443b0321ac45232fc0803c0c48fc43088a010ac05c5d0273511956483f00064a670aaa01a22ae69601f0fe6882504a0001a85cafa,
  0x3ec1294f3db2aa1f8250000d403ea5d4600a990168b95f4cc9381f6026404442fb2482157c01460072c1b31b338bc443b0321ac44161d60100394e24812543d232fc1e0275928930800dcc681c0a13a677a150941f9ed997,
  0x28c001b31b172be8ce2f110ec0c86b11080cc8781891f81f90c1f60e0f60260000d403ea5d4600a990168132022217d92410abe00a3003960d98d8b95f4671788876064358882c3aca71240921e0275928936646340e270,
  0x2482157c01460072c1b31b172be8ce2f110ec0c86b110587580400e5389204950f48cbf07809d64a24c2018d038a795584c69a0b9013d72045c0c31ae8f44d8838040553ba4d2150fe0003500ea7c04c808885f649042af8,
  0x5389204953ea1e9197e0f013ac94498406646340e0500947cc3fd0d42a200c487e0981c0cb89fa6e8c95a04a000405a682e404f5c8117030c6ba3d1360080aa4d0800001a82800fa9751802a6405acc8251f3026404442fb,
  0x3029197e3320a152ea35439db35e731f33f685567985a6e8cd5a23259b276889893e8abe014452925de0884c0001a807d4ba8c0153202d026404442fb2482157c01460072c1b31b172be8ce2f110ec0c86b110587580400e,
  0x381410a870a24890d72de9345f8380000d42e57d013338bc443b033029197c0146000d97e1010808c966c92a22c605dce33449e21c0700001a80753ea1e04c808885f649042af8028c001b31b172be8ce2f110ec0c86b11,
  0xa1e275928936646340e07e13e888380fc0e000044013464025d907e0000397c0146000d98d892a1e014780930264059918d0391e838508a1b64cf601f8d21c00000e5f00518003663624a878881e0275928051261000998d,
  0xa1e24c1b98d038289a8c5553c65e74cefa6e8d50aa619381fc0006aa8d52d4e00501e9213202d5f0051801cb06cc6c490f00264045caf148cbf0442fb2482157d19c10ec0c86b110a00201604c0941893fa0201d4f8479d6,
  0x5206b96f01f9351a50a9ce9de0200006aa8d52d4e00501e9912402d396be00a30006cc6c490080581305cafa02667178887606214808885f63c04eb2521a1402506248cbf13fb320e09c0fb2221f849188a0201d4f8479d6,
  0x24803c0006aa8d52d4e00e00a1400e18d01e9912402d5f0c00098851e0221990b908072c0a2463384044e8935f6bc57d03664a49043b1b5f8c0c86b1112543e9f0080581302527f11e189010704e07d8ac2228f41fc8dd12,
  0xa070065120acd784d4bca7e1cc9c866044ccebeb17152cc45d18d4929ca4945e2267326a81f81d2e82702c0001a80781206a0e81332066c7489d5af63a9140a1e2070279783301076a054b336715f407800026220b52fb,
  0x1944aa1856598d783989aa228c4f11390cc7497e8386616a198a4505935e732af4c4080100000d403c09320a975199b239011348070500d60980a2f00740d49d5af13c20d7890f606912a1acc3a47897e8386616a118a45,
  0x740d49d5af13c20ea5d4666c8e57890f6069129f805038032895430acb31af0733c44e4333319bd3b5239ed8d80b00006a01e03809050011348358266400517803a06a4ead789e10752ea3336472bc487b034894fc0281c,
  0x606912a1acc3a47897e8386616a118a4500a070065120acd784d4bc0589c8110206554fc399390ccccebeb17152cc66f0ba31b24a2f1133db3540fc0e974138100000d403c091d20440819500e0a00226906b04cc800a2f0,
  0x666bc454d7d21ec5d81a44a8615966231584d784d0d69780b13902048f4226acd303eaa2a23f56c2930318331c559a6592109d07c100000d403ea58126415199b239011348070500d60980a2f00740d49d5af13c20d7890f,
  0x5f467178887606435889553734fc7d21813ac9599228696f28021f6928fec2702c00003c350081753480298d0380382854ba8c0481a80c074bf411026640cd8e906b27544a8fcdeb5ec1c1c2450287891cb3013cbc2d4083
]
private def chunks0LL_9 : List Nat := [
  0x6a210087101110bec9208521ac44aaa1848cbf07809d64a6353f8cab09632288cc09ced8198000d403c0281c31a080780930102e8072479aa07e84089304100148509a47457c01460072c1b31b21c04c808885f6490428b9,
  0x45091e84089304100808885f6490428b95f467178887606435889b9a7e3e90c543599444163ca464ae68902c0001a8078200a02e4044d201c5fd7c0146000a4e58366360140e1d15f404cce2f110ec0cdcd435994fc7d37f,
  0x26671788876066e6a1acca7e3e9bfd4b10a4fc2010e2022217d92421ac44aaa181e024cc6a47a11356141821127b9b3033450d2c0202c796008160000d403c100130a00226900e00a070e8955052be00a3003960d98d90e,
  0x3960d98d8050387457d013338bc443b0337350d6653f1f4dfc808885f64904290d622438aa8f0a964fc163f93ce7b83f4ee6e473036827067248160000d403c280201720226900e2febe00a30005272c1b31b00a070e8afa,
  0x6000a4e58366362e57d19c5e221d8190d6226f87834b74e1e0040000d403c2800501c070044d2040be1800131720a4e8814338bc57d1cb10e0d981b1b3720b27689248e0140000f0d4140100b90113480717f5f005180029,
  0x14350b95f404cce2f110ec0cc0a3837c918200373708be21c4f5980800006a01e04c808885f649042af8028c00149cb06cc6c5cafa338bc443b0321ac44780930f0ffa32b5101c0003500f026404442fb2482157c014,
  0x670e54f2218132e1a884c0013628f2cc5964494f29ca641300004a560baa6c4e95981280006a172be80999c5e221d8198148d39e1cacc47d3a425000a274812d2baa895881980001ebe00a30005272c1b31b30860a8582c,
  0x39c73270ce057212800040352cc82650c3d85b02504a0000143500f0806a4810f6026404442fb2482157c0146000a4e58366362e57d19c5e221d8190d62362cc0a465f83c04eb25470cc8b704a3d9422859e5098a055cab0,
  0x6000a4e58366362e57d19c5e221d8190d62362cc318148cbf07809d64a6f99904a3dc7be7850d4a6b2cf281ca22d6d4084a0001a80784035c04c808885f649042af8028c00149cb06cc6c5cafa338bc443b0321ac459904a,
  0x1a9af09000003c4e88d00003c1102200003d7e88000003c4987f0000147207e0000145807000003c4806b00003c0c8190001a9be0620001a9cb0500001a9bf04c0001a807ce89b2100810f6026404442fb2482157c014,
  0x16570bc0001a9788b50001a97b0b00001a9c90ad0001a9c60ac00003c0b01600003d238a600003cc18a200003c4508a0000154d89f000014b109d000014de89c0000151c0930000142d85b00003cc689200003c0e01c,
  0x15c18f7000015698f4000015670e9000014be8e40000142f85f0000156a0e2000014678cf0001a8418830001a9bc8df0001aad40de0001a9d20d20001a9aa0cd0001a9b08cc0001a9cf8ca000014b08c8000016240c0,
  0x3c1082100003d2e13e000014718e30001a9c213d0001a9bb13b0001a9c69360001a9cd93000003c0e81d00003d3312c0001a97d1250001a9b891c000015031000001a9ba0ff0001a9c08f900003c4b096000015468f8,
  0x155017000003c0f01e0001a9c496b000014a01400000149893100003d2b96a00003cc516200003c0c0180001a9cd1610001a9b91580001a9bf9500000169114e0001a9c714b0001a9cf1450000156d14200003ccb13f,
  0x143d87b0000141582b00003cf01940000152c1920000154798d000014b01600000156a98a0000156d9870001a9b19850001a9b218300003d359800000155097e00003d2697d00001539977000014610c200003cc9174,
  0x24a04cce0b510ec0cc089337c918201b846510ccb8009b53a55902900003c1480f00003c0f81f00003c3b07600003ce819600003cd38fb00003d498d00001a87d86a00001468005000014570ae000014550aa0000144708e,
  0x3300016ecdaa40b309a4e753a5c26f0cf0003a414998598b747a5579ce5c0cf1a29eeb1a82a9d19e4d290029000aca902be3326880018a285540cf0005ceb7eb21990000a56625aa22ae4198e29eeb1961987ad2660000b9,
  0x53a628a12caa073a04f9a40000a47a2ea9d33dd2d2c658666014800acf5a4c51980003a6ab99805336819a5a1c53dd631875875a4148000534b074aad9d33de7eb1913f364148001d355c14d2c33c33d56ce99eeb1959d69,
  0xa18be18001310a2e42000f32eaa820a9c0281542ea4637c67049a2416a494811cb3a3484438361f46bd81b1b5f85621f9a35004a50cc2b37400156ab10e46c8002be5beb0ab21a700066161ce2a5eacd6ed20268b4279d52,
  0x67692a3da828621c0e60001000e2902dd8a82d1413dab0a22c378e138c000400383686be2a0b47b4f78671c20014816ea5a598be01bb3232e174f99d13126be2a0b3504f69141bd000b316ed114b427e8c51ca534b2c980c,
  0x824c819b1d22756bc1c2450287899809e5e037841b331215f468d7f9f0344005205ba9681489f9d0b30de81206a0e8403202740e0f12314744e4331c238c5e0c89a0880731e55891426f4000126408c41d3071009684586f,
  0x6404e81c1e24628ea2d13950419ac2da538c000098371111697d8b326a49de19bd0000a44fce8a406e96ea5a5986f45292b4fa3457c01306e220cb85d5f6744939b435f3e22d0b31a2002902dd4b40481a85b07420013056,
  0x2de3d8c35205ba96a6e0136642e5231be33824d191f316a49549087312c0e2198138c0001489f9d1480dd2dd4b4b30689861ec5bcd531e38d3717c33232e174f99d1524624688005994816ed114b42953e9bd0240d41d080,
  0x24e74000037070294674547bc2cc1c00006ef68de8b34fb1501c00006e0e01b8000702001c00030c3d8b79aa63c71852a7d37a730001bd0240d41d080640cd8e913a0709140a1e26611684f0de1684d599bc3afb5fcde800,
  0x274cf4508890d89140a1e2aff1844f26f1bcccc6200006f1324097b3a00000988824ebec9380013e30c625891e0310000370705ecca9d07b42cc3e8988a91a13e8380000dc1c109116294378ce8a937059935026221e4afb,
  0x34e732205205ba968d79c120a5e0c89d5794286c4d0c5f0c00cb855082745c50570ae0004586f1963399d8b34e8f2493d897a823c709d50000e0829783226806208b0deff46200006e27de50c49f049c0903507562590336,
  0x29815cce9a08a82cc9aa827b422c378ce24cf262715b24e1585708f1c215c0003705227e744f734f480dd2cc398310a612b88015e2a0b326a9d53a3da67b430673c924e0481d589640eec0a12913c15c000375980a6744f7,
  0x4b4b300903a168df5903078b546d188d650c8eac29d50000de2a15b02416c1d08016818d83a8569e4983844e24c0017c3000263c04400f028918469cb64a0d97e2972b60001b82913f3a27b9a7a406e96ea5a5987306212b,
  0x66c7499eb0748a0509d09e3c437998b332db5f6353f8afe210793013aa0001b98aabc04c780882b624c46c5a310c94c69260000de902dda884892d08b14a1bc67126354f78eaaf801e56c4c82499a26400037a40b76a2122,
  0x5f0c0009b3201e56c9310141672e2a17b06c9e53ec8d1dc0001b9980240d41d0b4640cd99eb078a89149d0ee4f29f4f10a92791689cb3332a99ebecd01680001b98aabc6805119d13e6187b16f354498090350180e811320,
  0x66ccf5ed2450284e8458a50de3384c89e3c4f781e8de272424ca94866699e12d7d1320001b9985f0c0009b3201e56cdf10141672e2a12606c9e53e97b91a7540003734f4816ed442453ccc555e374660ce9a0132755ed0b4,
  0x6f480dd16f1ec6184facc0240d40603a0440982b32066c7499edaf48a0509d09e5e07886f083662ccc5ad7dafec5cb3c0f41c7aa350162fb07d52a0f3f23485a00006e69e902dda88488c555e330754090350740985a320,
  0x272cc5998b50cc99cbcd7d2115fd8b8d26da400f2a038dc75de50ce116294378cb7aa384da3d41dc002c48893ae000c555e190014b03011203ac6dbc91a4000d3d205bb510914f3315578dd1981326a85a01324c6f84c800,
  0xaf275c000291dd36a749b25d35607700006e66014acc3493dd74cf3ab1548c554fa0827e741a7abc6ca902dd4b46e82bd442443b84c9c1388102d781206a16c110260ac18c5a32066c74983b3d48a0509d09e5e07886f083,
  0x80946cf4d815c723eb09352d1050b40009b55bc9ca54566608b640e808530af3baa6c35cee000330ee07e95a7a6ee8c109b8345680024555487064be83b00001d0126400504f5af06a4e8132f01062d487b0366cb2c6ea30,
  0x5356274a3d04c051780350744ead789e1062d487b03ab23a8ebcf13b13784fd080449159e8de6675f58bd7f3c46626d56f56739e7abe82265683a9dc2d0ee9ea90a2140001bcdaadeaceac4e91ae2045bd70a6d4b4af58e,
  0x47a43d81d591d475e789d89bc08922b3d1bcccebeb1721451c4fd08a875fc549e23a46626d56f5661d4ee15a1ae2044d8b7ae14da9695e05763a0232aa367a527ae391f3153a02b000ee9ea9092b40001b80c1dc04990336,
  0x183b99b029ab13a51e90f607564751d79e27626f02248acf46f333afac5c8514713f422bf9e233136ab7ab3056ee0af0fda6cf4cab96c77501c4082b0000dc1a83a024c809d5af028278132f01062d4060ee66c0a6ac4e9,
  0x330acc8517028e0ae9a8811aeee8ad14c3050381580006e0a6ac5593af50c09035074c809d33648a0519e89e1bcccebed7fb5e0997808360e16ebcbb808c464483010fc2040003706a0e8093202756bc0a09e04cbc0418b5,
  0x21ec0c751d79e27626f09fa100ac525a21121b095a7d81c7407882b0000dc060ee024c819b029ab13a51e826028bc01a83a2756bc4f08316a43d81d591d475e789d89bc27e8402248acf46f333afac5ebfcdaade7889ca54,
  0x2320015504126c4280009f1ea4aa8450da081b07ed8a0824d87e80006e6623aa7d899200be0fd0000dccc4daadeacc14d59ab13a47701206a0301d08004cc819b30767b6bd228142748f44f2f03c4378419396662d52a57d,
  0x48c0517e56f1fa55ca386c0db4207e8001462867c957000428d190a0011d5f812b28e0001b9011266fa74d580c26626d56f5663f67b4e89f4628508f1a082f88522f371379e844a44c1d03592f8788607e8005966e42a130,
  0x2ae0001bbd58982dc6d00006e6623aa7d899200bd88200021d81981331369598164ee09e7a9362dcfc0a63ba80c2080b00006e21d819819b4acca396e3dc56a73cf526c26c5b8da899319e990902c6d61481600040492311,
  0x9d3368771980535beac5595660ad7c300026214780886642e42000f24e05030a4633840446afb3e42d4929cb048c949208706cc0d8dafc302434e19199e350c850fd02c3cc948823dd39c6d1577a7128558160006e0da536,
  0x606c6d7e18121aa0621b111fc624da1372d05b4163f91e63c68602c0000de200a3794f5467168000b74b85209d069cab8005874bcb84f69d0b287e8000573dd61ab39c4368004da9d205815816000ab6960725720ac00037,
  0x440982b063640cd8e930767a9140a13a13cbc0f10de106cc5998b52f35f4a8908afec5c6941f6da9548032a13200288a5a018be18001310a3c0443321721000781448c6f8ce0932028c846afb3e62d4929cb64a49043836,
  0x89828c51800a884895416e0000a40b0ee59939ccc0fd9ee368abcf63154104c8ba9bc0b04c80006e058149985983ba738fd9ee69cc555ead74106d157a220cd554e456b5402bd44244a968dad11325d0e2040b5e0481a85b,
  0x9ce6607ecf71b455d2d1a713227e845932dc730b41af3805e0c899f36a2953ca7d7942862644b2f6655414681320001bd938802853a3ca6766d400037b260e095c544e82ce203da2d86084586f8ba5a0000372d02953ebca,
  0x57564ce016830c3d8b79aa16ef783e8983b8264000ce16e6f45b80006eff49ac5a8c89f4ee000b26414bc1913806187b16f7fa7000003733e644bc5939ee6d452a794faf285086c898740bda0b8fc7000003702c0a4772cc,
  0x16e5a0000b72f0644cf96830c3d8b7b1e16e0001b9b514a9f5e50891421b22617b32b180b40000fa5a05b800a113e84f8980006187b16f3542ddef07d1307703e8000526600b2cc1dd39c7ecf71b455d2d0999d027cb7508,
  0xaf27886f0b513423c9cc972a24212a57d83e280001702dc5b8003acac53a2a217038000014899130059660eea6b5bccc4e71fa5a016033a405c1d64e833e002b78fd9eeb743dd442dd46d52cf69d1378c502ca080b0002ba,
  0x2c63e4ab163000420f93fd38ec800919c172840929dc000050f12f85f2098e380006e4e59901206a0e81332066ccf45c41f48a4e84f26f1bcccc8400006eb30ba1c40816bc0903504c71d9033667ac0d228144624e84f0a0,
  0x4cc805c5af13c4e9781511062d4f00003e471d900123382e4ad9258c8840f08004a89489c9c7640048df12724d09c849e000058d9901206a0e8133201716bc4f13a5e0598418b52c6000e3b200247917c0851725fd7d861,
  0x5e001922a3147b26ebccad39a1d53646c2580001b99838ec80091be338404f22f86002e40795b24d161929253965ecc683691c840f08006640481a83a04cc805c5af13c4e9781511062d4a88003c0770959e16640481a83a,
  0x97cc5eb2b031649e84e8637ed251bc18300600c002cc9ce5ba744f6a6a70088d57ab3562b79981fb446a22b92453795daaa54b38e8d87bb1d51c501633c05f4961803c24e5991510cc95009035074098ebd636407485c13a,
  0x3703f8c49b46d0feca28180934540180006eb327396e9ec50a74111a6b566ac56f272cc812a5d4a80481a80c0b60e81332066cc1d9e8b89bd6bc4f13a5e091518a3d1bcaa94e883af2cce71d1b16a2686d8d3afb6055290f,
  0x720bec2a86116a494e5c2f10e0d913303637378e19815544c2718fe2923e45900059939cb74f62843f4c556b9d14d6acd58ade00cf91ff38ec800919c3c8be1800b908003d7d8550c22d4929cb10e0d981b1b38660498119,
  0xb1436c0019f02cb3077099a6a0a6acd58ade662738fd9ee5ba7b4e8315410960032563d8591396649752a01206a0301d32066c2e26f09e462aaabcce313445a4a0b2000b32739c7640048df19c1267917c30010a2e42000f,
  0x13460c0014f256b3273a2522a4b0c001446271d7c5792722683988f4a918896000640048ce1015f0c005c80f24a72cf70368eabf13b980000c05891c764004880af860003c469cb0d20d9958690007c8e7b12258002cdcdb,
  0x1043cc4100013f6727b59d3155f2af5a0a9078800099ade4ac7701659939c59198052262ca595af55eeccd9a1b667e9ad59ab03f686d04b1462a7b170a224b0c19f238ec80c0246380001661396649752a0126408c6bcc94,
  0x38062a7b082272cc92a01206a0e81332066ccf45c5af13c4e97824546237841d796662d46bd7d28d5fe071821125680b0003e471d9001248c670809e45f0c00428f017203c468b524a72d928873dc0d981b1b5f84353c3f0,
  0xab162a86939664950090350740999033667a2e2d789e274bc122a311bc20ebcb3316a362be946aff038c10892b4208000370526607701659939c7e899adf562acd57a6a262ca595af55eccf8b2575666cd0db3c54368258a,
  0xb154367bd58ab3538b40823e471d9001248c670809e45f0c00428f017203c469800aa1845a925396c953e8873dc0d981b1b5f870cc090d4f04c1f81b61e71304100006f39c1481658d410c54f62dd422c99704b5538b4559,
  0x33824c809e45f0c00780b908003c46afb0aa1a05a925396c94439ee06cc0d8dafc3027213c099766515191038863e47f0b20000ac198610b33ee3f96103a4c87d1897fe264000379ce0a40b2c6a0862a7b1704b45ba84593,
  0x878210b8b1f602ffc8f0fd0000dc093366409141a83a274cf44f0de6675f413080832dccc10288983b8000cb1cef0def1051ce0000b2c6a0862a738299ec5ba845932e096a7b82b2d157eb558aa1a7cd059c7640049231be,
  0x170cb6d789e274bc122a311bc90c41b3316a2a6be90f28d5fd818ef1fa39dfb00d30a8f4244fb66e0a09f8ee8324e044bba01a0008f1326033104224f6544fc0003a024c1d904db3146acde13f2f92c11ea359f67650fc77,
  0x167651da200910dce6801104d9c940010000de2027d3a02080019d3430fc2400006e059634f79ce0a68450da0962ac998a9b73d8b816e4b4ae84102b2d00ceb555f1644e5990254ba99c090350742001332066c74983b3d,
  0xad1540090350180e811026640cd99ed2c9bd6bc9d24502890d5505713cbc27fd441bc20c912a56662d45a51bafa43d6b23aafec5d81d312ce3bc243f623e004008001963a1e184800027e6f2aa9c9431901c73a4cc696336,
  0x37c67049a325f67cc5a925396490438360d2c0d8d98139110cc48fa4301205d1ba0020017c0140269198000f3960d97e0b916a6f8c555e146310d05442444982400006e0a44fcf6314059634f79d069eaf02b2ae0ceb5aee,
  0xad6bbab42f860004c5c86837c67092926420424bdb6e104002ccd9a0ae0006d9e20900004c56fa405a01602c0000a40689f9ec6280b2c6ad6bbab44e89ef39c159a72ae0ceaf25a002be180013110cc85c84001e49c0a246,
  0x58d3dc0689f9ed3a0c556b5dd542b4001adf562acd35130eb2ca595abd5eabd82c09015c01d44a224895cabb9bcaa952ce3a361eec754714058cf001e1040481ad63640cd99e80648a71d21a3d3069f53d2809800040018a,
  0x1bc20d2a33316b5f4a357f81c6084495a1023600f0000262e42024637c67049a2f16a494dc087886c0cc080d0013a66d02bade0a44c594b2b5eabdd4a5660588896e9ed3a0c556b58950d5dd64acb6040180006f39c0b029,
  0x60004d990b901e0340a06148c670f90b524a72c4398006cc0d8dafc30270d40119a32078000379ce0a400ce99b40aeb7898b29656bd57ba94ace8218a9ec5c2c550d02c0481a83a04cc819b33db5e4e92281438e27978139,
  0x5d35600f00002c0a6738019b53a415d6fab155c4c594b2b5eabdd4a56600c2b81e13e1227b2e331546eb587bb1cb129900100000674cda0575bc14898b29656bd57ba94aceacd589cf436824efb1462a7b170a22ae40f2f8,
  0x58d41286d089eeba6ac1b22ae0cd2d01206a0e811026640cd8e933db5e4e92281446271d21b3113cbc09c8de10697533b3316b5f4b214621f5fe0cb031fa608448ef7aa204002e9ab06c8a92aa9c93fd5782c00136a749b2,
  0x1331fc7d1326d820800016052079634f705827e8218aa105b974d5836455d2d5932d15a96255f57543557d2ba20a9c33d1b102be18001317203c0a0680c86705a92539621c1b303636604e29c819420400037b140581481e,
  0x5e04e46f0834ba99d998b51535f4a310fafec0c7e8ef1330643b13205131050000304225ea89900027ec525a5f0c00098f0110cc85c80f11a65cbf81448c6f8ce0932028c9929f34162d4929cb10e7b81b3035f86053c443,
  0x9c3420b2132aa690c778fd133310940280ec2d0000370020581481e58d3dd74d5836455d2d5110660b04f96ea114368258a9c364cc5168ad4b1040d3c1040481a83a1000881332066c7499edaf2749140a23138e90d9889e,
  0x45410c54f6a1b421218ef1fa2660c9291e244deacb49383084d2357e6264000370740499001413d6bc1a93a04cbc0418b521ec0d9b24567a37999d7dafe2a67bae9ab071c9ca6703c9692e9d2662088401b2067410c54f6,
  0x24c80e39394ba32a7bae9ab06c8198b41322d00001e4b5410c5508b273dd74d5836554eb5168a89589725611940001b83a024c800a09eb5e0d49d0265e020c5a90f606cd922b3d1bcccebed7fab13dce39394ce74998b07
]
private def chunks0LL_10 : List Nat := [
  0x126c94f9a0b16a494e5d3c10eecc1b2af6061657e510a326056b2245025865c0fa6a25405a00002c0a40081e58c3297750d1400481a83a04cc819b5af2749140a23113cbc0418b521ec0d218ef16887064be91680000f25a,
  0x1de325f48d80002826c00102c0a40f2c69eeba6ac1b2a086285a2dda404d0d3adca48abea9d3c5882d00000102c0a40f2c69eeba6ac1b29c2282774d84b40cc652c4168be1800131e0221990b901e234cb8140aa918df19c,
  0x2079634f75d3560d90a09b02d04fcf62a462ab58d89c93fd57801000bb86c2f860004c5c80f0281a02099c16a494e588706cc0d8d981346720a58d8000bb80903507409990336b5e4e9228144868704f2f01062d487b03,
  0x169466952bb0020001bab35540481a83a04cc819b33db5e4e92281438e279781391bc20d2a33316b5f4a310faff039819821123bcad0e7000aa97c300026cc80781448c7c8e598006ca017e0b40001eec75321400000b029,
  0xa0862a7b1701694468f1120060015c8e72a22d0e38126402d000519a54aec7380002c0a400acc596b166d4e903d3c6a1cf505600eb7d58aae262a6d94b2aacebd57b0ae2828d912b02b8eb3561091410c54f62e14795c8e7,
  0x205814cda9d207815d6fab15644c12bb29656bd57ba94acc01acb58875e73d075f004d992aa028918f918000600274cda0575bc14898b29656bd57ba94acc0f557ab00040b4f1a862828dd815c759ab0aee9ea00c2b848,
  0xd6601658d3dc15829ab0ba69ace70035bc95d595542d1991830193784f9709b7444960e8000aa8f91c7640601230b400000d6601658d3dc1482bab0ba673801ade4aeacac43af41d7c013664aa80a2463e460024000,
  0x5801ac69ee0041482badf562ac8985d3652cad7aaf7528a60481d141e6baee1dc71d900125f0c00428b90c21a0a493d090000240e89ae00d6601658d3dc15829ab0ba69a801ade53c95d5966460c093363a4459898ee,
  0x29055d058f94b47cdd991b1f510c7700038ec80ce0121724945a887606605802f801e72c1b31b02c00d634f70c215442848598004149c3260464740f92905268858ea364d2c0d2b1dc000e3b200247917d8401f43faa10e8,
  0xb5e4e92289e5e00ce888835a25445ad1b26939087d2b554c0d53a409bc3b2a209fa114105b98aad557d218ef7ee33c0000359939c2401658d3dc0082938ec800924637c670499e45f02e57d8550c22d49288760660477559,
  0xcc0481a83a04d3919033667a2e196daf274aa922a3113cbc27f0de10627cb733316b422822baafa518878b73155fe0cb03ad460844a431de3f5ea82500000d664e7090059634f70023b99901206a0301d026640cd85c0cf,
  0x13e049231be3393da744fe5f0c00428b901e628d39975542d4929cbad757a9cce49fe21c1b2ee0d053581b1b5f95a09e9c81461642285e340e4c2f00006e00d66029090059634f7ab055e888334b4004a413966454412a67,
  0x31469eb5d205bb444160d89c93fd5782c0001200b00358c0a671518a3964c5d56d5754204f8d19ed578c50a300000d664e70bd64c5d50855427e8605e00000d664e7090059634f70020a47b0cfab0520ab83304a71c59320,
  0x2a05400016006b182f4f70585484fd043140a574d58090b769013434eb72922afa7954d620b200017824016006b196602905827e86d04b1462a6c0d8aa632957add5a54901600005205801ac69ee17974d58090b327b4e8,
  0x26221990b932e0502a86437c67049afb4167cc5a925a3245dd988784016422303726714008000521780b00358d3dc1615213eb326c0b219412019a5a002ba6ac0a32900499023138e2649c86613200157951a7871ccbb20,
  0x600014816006b31634f709017974d581460b0a909fa1a004ab825195444e3ac4102c829e01210400400016006b1a7b85e5d20b0a909f9f6122708011463d814d58599362770b206632962015a20b5a8d934a562657c300,
  0x10ec0cc0b1b1266f9994fe174b10341c8a868c8f9c433163e8019809feba0301c328a0540000c110bec2019b5f005009a4660003ce58365f83c046b25502ae4939240d22e4928933386f8379f4a5c89027c2f0fe1e1a8bfe,
  0x16a21d81b1b21a60685b323d84067f0ba9feba0301c3260464aa98b1f535c018f98ea524943f002c00000aac9ec62955cdea22ae419987ad60317c0140269198000f3960d97e0f011a22192a8156d3a006d2f3382e4928b5,
  0x2481a45c925a16cc8f60f011ac94808933386fa7b18a1754455cab65035a00a8163009dec59f43e34ba4022431b0bc0a800002ab155cde0193a00697f5f005009a4660003ce58365f83c04688864b44540d2f10a2e49299c,
  0xa36b745d1861ecc79f845825050459c75818f74529db1ccfac1600001804c499be080aed1f9c4a2d0fcd7029000af97fac2ac809400520a26af97fac2ac805800001558aae6f00c5f005009a4660003ce58365f849c442fb,
  0x2855a0d50f630d5796eb1e8b050459bdd7bc1e83f89b37f288b016a84e13c0019c24a2d443b03302490499be48d0f6179553163f8dc12b1bf0a9fd8180900018d8b517546d6e5640590f6179b91fc4ae880df0540b000037,
  0x7202145c9253382d443b035f00518000f3960d98d90d30249c442fb2481a41250b3d83c046b2520224cdf24608062a7f055464096af0290581207b1ae7e1458941b88eb0c4978df05413eb2ae15793fe8829f04a0001b98a,
  0x3e42145c9253382d443b035f00518000f3960d98d90d20342cf60f67e00967b2b8720604938885f6490348241266f9230f09fc13c165655c2af2c0d3d0560b000001558aae6f00c6642ea740155ba058f901344d3d95c2b9,
  0x110bec9206904942cf61011266f8200f09fc3d8d73f060945814a2f3711542c84f059592b282e5c36069e82b04800000aa2ac959571ae15794f42c800002ab2742ab9bc030098155ba0595c84035d45917a266080a5990ba,
  0x7e01fc608f100e12117d40a866e62abd2150054000131266f8078405f0068bf8070e26e00380006e09400aac557378063321753a00aadd02c7c809a269ecae15cb9010a2e49299c16a21d81af8028c00079cb06cc6c86927,
  0x2373baa1d1313e6e56ecfe3a2ba01ccff2b02b0798240000dc00aac5573a2858ba9bc0317c300026214780886642e42000f0286f8ce093202becf60b524a72c43836606c6c868155bae400b2b944c7c81282485e29495bce,
  0x5f6404499be080cc85d4e700342e7f1ec5d13fc12c432aa62c7f0038ea4a013b66006001802f801e72c1b013126051c82d09700940000c0266705c92516a21d819815f00518000f3960d98d8885f62140acd857339d17a32,
  0x21b0e1f80f10480001b8159b0004062b95f0c00098f01101000788d028918df3253960d97e28100627cbf4db0666b9c8452006000120159b00307808d110c957c0140269198000f3960d97e2813382e4928b510ec0cc0b1b,
  0x5fc3c4940297140944d44b4f20c6ac8290005bcc31622e44de3495c0d8c04668dc052001a6b481840940009f9dd4205d2f860004c42b321721000781448c6f8ce093202879179ec16a494dc1cb10f0f01b3031ec5bd8d981,
  0x9dc5f85d0f12500965d09a1ba1d46e0a5054c068845c2b812c89c559688c41600006e0981101266cc81228350744e80a33d13c37999d7d62f5fed7af01062a44fd0838e4e5271d2662c1c2185b9dc2ea6c4e730c3d8d440e,
  0x5e020c5489fa1071c9ca4e0862002dcdb174e3c0c02c81c4ae5d5a22ee3362709a0580001b89f9b60041205b71e0601d0126400504f5af06a4e8132f01062d487b03044cd922b3d1bcccebeb17afe2a6841c727293983843,
  0x1bcccebeb17aff6bd780831522d4e39d2662c1c4005b13f3ba6dd081753627387625652827b010fc3700f8cdb4413c000c82b9061b5a513ad2ea1797709e0001b8010480499b32048a0d41d13a028cf44f0de6675f6d7826,
  0x1062d487b03afe2a58385b1752e85292b0b2c04ae36b6ef06c801d6054ca9e70c2128336880dd0b20000932006a0e89d01413d6bc132f0106c1c3f0dc19aef4360c68bc1640003704c088093366409141a83a2740519e89e,
  0x24c80e393949c7499883a60e10c2dcee9b62e81482c2c45c8278f10b222c0c01f68e3081480006e004120260440499b32048a0d41d13a028cf44f0de6675f58b84313f420e393949d3b8161623a4cc4b904f2804a2d7af0,
  0x2b8dac9b9d609e3c4940590e10bc52bcb22739a6baaf09e0005d01f79d2e8528590000dc13022024cd99024506a0e89d01467a2786f333afac5d8385b13f4205086c1851786309a6ccd10a002c00000401cde13f4200a824,
  0xe01f8028c2602334ae09a6d7154eb231862164000370020901d0126400504f5af06a4e8132f01062d487b03044cd922b3d1bcccebeb17afe2a44fd0838e4e5271d2662c1c218800b73ba6d8ba9b139c160cd1ba371808c8,
  0x6622002dcee9b62e8279620b207ccb34d602374478c82b8e6697b6b5b8400eb32a4cb07095cba92a5dc2780006e0981101266cc81228350744e80a33d13c37999d7d62f5fed7af010671ce933160e004218800b627e7717e,
  0x7378120126400d41d13a02827ad78265e020ce39d2662c1c2185b13f3b81484f0ea5c9a68cd1840a4000370020901d0126400504f5af06a4e8132f01062d487b03044cd922b3d1bcccebeb17afe2a44fd0838e4e5271d2,
  0x13a5887dda237e29495bcd8388c5182dca641780003704c088093366409141a83a2740519e89e1bcccebeb17b5ebc0418b538e74998b0700210c2d89f9dd36e840ba0ea750b90fb19a30ad109014a275e69bf09e00000815,
  0x2871d9889e1bcccebed7f62e0a44917509e1918087e1b817801800190571b58640000dc278260440499b32048a0d41d13a028cf44f0de6675f58bdaf5e020c5a80113f420e393949c749988430b73ba6d97e1743344802c,
  0x64a7b05a9253974b88b88706c7d181b1b5f843540bf08ea4a01200002b39c00803052be1800240aa1527f1525d14f40180001814e6f4ee13e0a40003702a00401cde13f3b81201206a16c1d02204cc819b1d260ecf49d245,
  0x2e97420cab1014a40680002e9f812b3313ce8094c5a101a41a050bc0000acd89ceac557916ab36610f8292b009df3c9f12a13c000550a94f414800a17378062b95f0c00098851e0221990b901e2340a246338405122fb,
  0x2fc2ea73af860004c428f0110cc85c84001e49c4680d02808d231be33824c80a1e45ebed929ec16a494dc1cb720490438368621a581b1b25e73cc090d87060878bf028e4ac7b0a18a4ac42785e0d00a4ac0279af3d162027,
  0x49cccc54d7d62e13c3b128280de1b49750f207da14ba14a00c00037024c801d035274cd92281467a2786f333afb5fed78265e020d838530b60105d12b22ac043f0dc6b033445da209e0001b8150033600182413f3ba6dd08,
  0x6e14c13022024cd9902450740d49d01467a2786f333afac5ebfb070b6d09ac0c81b8c040f80006e0566c00117400c1209fa1136e7700404e0481a85b07408813043640cd8e933d2756bd2281438ecc44f2f027273c6f083,
  0x60e16c0f88b14a1bc1e84f13a5000bb6f07a00013012640051781c73a4cc41d03527416dbc36940e7583a9d42e4f402780006e14c13022024cd9902450740d49d01467a2786f333afac5ebfb070b61f802b016ee57013800,
  0x13d6bc132f010616e775030a609ca101fa5e2405286f0e623d8a0680000300089f2fd3b82780604e0f42f000a274815f2c2a4a13c000370a6004218260440499b32048a0e81a93a028cf44f0de6675f58bd7fb5ebc0418b5,
  0x4c088093366409141d0352740519e89e1bcccebeb17b5ebc0418b538e7499885b01814c1381f14a1bc3989d6d2400f2c6a04e000093200740d49d01413d6bc132f010616e978900e623d8a073000628093200740d49d014,
  0x6409141d0352740519e89e1bcccebeb1738e749988800b61cc3783b684d604913113423e638730000dc13022024cd9902450740d49d01467a2786f333afac5ed7af01062d4e39d266216c0607313ada4801e58d41cc00037,
  0xac0bc2354396837450be60f40001bd400740499001413d6bc1a93a04cbc0418b521ec0c1133648acf46f333afac5ce39d26622002d87314ad09ac09d2622686e87511f50d18cbc3ace9e3283b1241cc0003704c08809336,
  0x6a4e80a33d13c37999d7d62f5fc009c7272939781d2662c1c4005bb261a013d400f41cc380056eede0630fa0f2da6c586f71ed284907511f1941380006e0e80932002827ad78352740997808316a43d81b3667a37922880,
  0xdc13022024cd9902450740d49d01467a2786f333afac5ebfdaf5e020ce39393a4cc400a1d60e2002d80cb2609d2a08b30c13d6ea9ea5ede09880503ed2c3d0922ea2404d07511f1941380006e0981101266cc812283a,
  0x86f282ba19d466f38340000a61e82f0000740499001413d6bc1a93a04cbc0418b521ec0c0080343a91583b360b6032c98159b139c2f4f631409c0300409f4b96e98755f4beb5cff56a88c64d687d235c718907cc15823046,
  0x21ec0c1133648acf46f333afac5c00a1d0b73627389019a274508c968831a5a2314614f66baaf0f400000b2038e4e527307b2726d2a18609f0dd6e96c1e34bc480170ea23dfc87300136273cee13f3da4d98a11661928818,
  0xafac5ebf9c7272938e933160e2002d80cb27362738680e65f82184f5629503d0dd0ea371808c82b8190801d62eaca84093711f4be96a655b90703400079c29617c912ee204000370740499001413d6bc1a93a04cbc0418b5,
  0x62e016d7af01062d487b0338e4e4e93310b60300097e086308278cd4a83743a8642005d43cb2a0b3070b10949334c9188590000dc0a8010060499021d0bc1181d01413d6bc1a93a04cbc0418b521ec0c1133648acf46f333,
  0xbc0001b8126400e81a93a66c9140a33d13c37999d7dafec1c3f30104c0898b80538e4e4e93310b60326c15c0b326d2a018a5c95595100400dac3980006e0499003a06a4e99b245028cf44f0de6675f6bfb070fcc0413022,
  0x1ba8c1f30680013d8018150bc09c1380006e05400803024c810e85e08c0e81a93a66c9140a33d13c37999d7dafe71c9ca4e3a4cc58382201964e6c4e70d01f9808739dc27e7b49b3146192881886f282ba16c1e27648f3fa,
  0xe6001de88b14abf83980016a2404eb440bc0028cd3c55e16400001024c80e393949c14c0180ca580880ac9b9325883985e07a1641e800024c801d0352740504f5af04cbc041a450194b0958f69230b85089a7cc1cc00245,
  0x1040001b89fa101b05083a024c800a09eb5e0d49d0265e020c5a90f6060899b24567a37999d7d62e2a4e39393a4cc40652c13a50019a5494905495951975174649cf9be1e80013949cf103992b2a32e92a520a484d16e033,
  0x2740997808316a43d8182248acf46f333afac5ebf8a90194b02d85e0a60643d3c40e63244ca54a40af954d250bc0028406c14203296022025290413bd14a1be2e899001420360a1024c80e39d26620329612b2a31766f9cf,
  0x1062d487b0366c9159e8de6675f41100c223596d70ec5792a5f75322e88e5eec1c1241e80017e13f42290513544aa6b22a657d3483980006e0e80930718427e840a1002c80e393949cb2d564d89dc5f99b23002827ad7835,
  0x1bcccebe80ca580982dcd29b76885292b0ecd080309922228eb207a0f40001b83a024c1c61026044cd99024506a4e80a33d13c37999d7d62e16c3194418ed185180028230de00990000dc1d0126400504f5af06a4e8132f0,
  0xdc4fd081420e80932002827ad78352740997808316a43d81b3667a37922acb1ba8c02f4b418c2c800122acb5115e4d79ccabd70ce79eb3f1629421d35485400006e0e80930718427e8408966cc81228352740519e89e,
  0x64a72cbba8c522bf145a809672c50f8440000de870e9b1c0ad67ab9a28b340903507408813053640cd99e93ab5e9140a1c713cbc09c9511bc20d2a33316b5f487d7f62ec0caf0e53290582216270040c9995f8acf104d044,
  0x9de33c0033f6903c45c000987058958b70000dd98acd31897e2ab2a2621c0803c48201dc598000e6ae692d142fc27e6958aa1d422c9cd79db3995daafa4739e7e2cda64b70222f80263c04400f11a051231be12687917a2b,
  0x13c37999d7d62f5fed7af01062d4ae9076174b09ca5460e16e6950e31897d95084602320dfc107888005fd0f1a2874730ee13e10e840b81dc001901c727326e1ba4e14542077000008455bb8e60013bde999d1a20004f843,
  0x224513cb1f2000065141000bc4d0126400e81a93a02827ad78265e020ce39d266216dac34a2e61a8350009370dc510f3000608515081440001b81264071ce93312ea248065141000bc4d026044cd92283a06a4e80a33d,
  0x1bcccebe9076174b0e39394a934a8702882cdc0c60ee53d3a47102b08e23823800024c80e39d26625d44909a0194504002f15c41d85d2c2729501103a9a5438958f68c61bc3500692a8587989fa103e6488a10504a19f828,
  0x7f059b832a3180184210069ac04028bf6d68003521d11d4205c24e19f26c1f80064071ce9331a5827c79c9b37e29847000770f4e778f20d40001b80ca282001789a0740499001413c0d49d5af04cbc0418b52bacd922b3d,
  0x194b0e39394a8bc0e933160e16e870050f22fdb597371e2e0030431e61a80003708e0328a08005e26813022024cd9902450740d49d01467a2786f333afac5ebfdaf5e020c5a95d20ec2e961c7272950e933160e16e6950e,
  0xb6938353db7885ccc60cf00c0ee34ba73cc0ec00037024c80e393949c0981133648a0e81a93a028cf44f0de6675f58b80c1e724421940142cfc6780006e049904d243a0981133648a0e81a93a028cf44f0de6675f58bd7f,
  0x48acf46f333afa2a483b0b38e4e52a0229a54390e83ba1027c79d0c22ca728eaa450732e2886a076000c89742221a800037024c826921da1ca781d035274cd92281467a2786f333afb5fc061076174b0e39394a874998daf,
  0x20ec2e961c72729528a3360442026950e1340bc5704707e4ac7b03b9d20ac55558ab20791e0ea3b14344fce322d0bc79a1605e0001b80ca580fc7b12b08e0e8093200282781a93ab5e0997808316a5744d5141000bc57336,
  0x67a2786f333afac5ebf9c73a4cc58380ca5841d859394a96bd780831522d4ae82f16e97d950846023208018ca282026950e9d20ac3d8b38201dd003c41a22fc1d8000740499001413d6bc1a93a04cbc0418b521ec0cae80c,
  0x1bc20d2a33316a2a6be90f2bb5fd8bb0305e2dcc625f654210803011900ed4f2ab43a2ce08077400f105f83fa743a4ddc567b838058d5805e0012282b155562acae94783a9f403f0000dc13022024cd9902450740d49d014,
  0x49c098885f6490348f00d81b68406c0001ac47d3e08e000098f011a410442fb1266f8203ce00c8999f35268e3d41d80006f34a8701206a0301d080044099903363a4c1d9e93aa5945083daf48a050e3b3161627978139,
  0x8f4139232fc24e49034a021266fa6950e8d26112407100ccf9d11142550b0388001e01b234889115420448006642e4929f61e0234443255f604c499be080f381d80644c1b1b2d147444507a92a2370b01d800a581c95c86d,
  0x6c214ce0b510ec0c0a31b21a88a6904248cbf0939240d28088250ea2846c389ec39d4204f9e56a46fc032489321c4000132022217d8f011ac95802f801e72c1b085172494ce0b510ec0c0a31b21acc8fb222a2846c4486d,
  0x6642e4929f68f41384299c16a21d81814636435110425569197e1272481a501093080f6c2383b30c1c55c9ae44d3828f3041aaf01f711843328a4ca48076001990b924a7d83698611204c808885f63c046b25600be0079cb
]
private def chunks0LL_11 : List Nat := [
  0x30c1c68a11b878018363a26ca878bb8f58580ec000131e0234823323d81b28435213e1b0000133382e4928b510ec0cc089337c9195ca268821c4000379a54394f01337d155c83510da3c04688864abed802f801e72c1b101,
  0x5b80248d46508ed28154a61f73804f8be6aa224000370da3c04688864abed802f801e72c1b013202cc85c9253ed1e8270853382d443b03028c6c86a229a410a8729e48cbf0939240d2808499be081155a8b900761fc3c3fc,
  0x1ee2f2afa7d3551644500005e04c5c925338804079cb5f00512330006cbf1450b510ec0c42901110bec7808d64ac6c86b323ec8887e03b20e8995cacd0db1ea6904255649c92069404410499be047439e70718782bc3f878,
  0x6000d97e28a10a2e49299c16a21d81b1b21a8047808d110c957d901080cc8fb2228f43f03683b20eb355cd411126ba7009f9d03913e1a956422a8f2c157e2bea38671120001b86d5669f4d545915e0001bacda8334a872dc,
  0x110c948089337c1026950e53caac21089a4144c1987354c41d66b905b93a2a0d241d23907a0f7574c62abac7a30446b2199a0c620d1a95115148b582a1120008396f3531e84508a00134955d0e53c0bc079cb5f005009a46,
  0xca11c048003322a82380006f43819adca48f603f8788ca11cc4c310131481534a012002a0cd2a1c17d68d3b166000ed2c3a406616c0b10000dc1780f396be00a01348cc001b2fc5146705c92516a21d819816368047808d,
  0x5e3c0099011722d57c01448cc00079cb06cbf0938885f6490349253388054520210a21d81b1b21a2359289337c102874da20eb36a08b19ee2ce90033582ae9c82dca634918c009a303d8b79ae4451ea7095405427c264e8,
  0x5146705c92516a21d8198163680480cd2a1c0ac5507bb1d562acae93861808550d13f5ce742c89ea63c23d1e57eb002654705e0001586d154262ca595af55eea5558080b8eb15250ae1c4d70db0980015cb189c611c00089,
  0x24a6e0e5c3110e4bc173032b06047ac3808e0000f50d1b4362b502f00134a870890121b417ce99ee41d66ac9566ae55c54133019ced2d817951e9dce857e27e8f58a5a13d4048000122241780f396be00a01348cc001b2fc,
  0x2729518388001227e774d89a4361218ef7d22925ba874fb2d24891a00c208ca0600009144fd03315422add6a4863bdf48c2186f1dfb9210980004fcee5f0c00098f01102e42000f11ae402124637c67049a2f43cbed928b5,
  0x48acf46f333afac5c369c7272950e933160e2004fd039dc290610c90dd37c328a509c9f40fcb700c8b11b3ea9682680f800923174e78650000dc1d0126400504f5af06a4e8132f01062d487b0366c9159e8de6675f4369c7,
  0x640cd8e930767a4ead7a4502871d0eb3113cbc09c8de1069512733316a2a6be90fafec5d8189d098acc3055455e07c6689a1b8c04ae0b7122ca8802006d607c000370740499001413d6bc1a93a04cbc0418b521ec0c11336,
  0x9360182604c0013fe71aaf0c00001d5af04416c092bb0c743ce7a1f9406421d0f12da674d03f87263d82600006f4396e2dda8e024c7ce71e8b42ac53b9b0ac436cd213f42277503315548178470240d42d83a04409829843,
  0x1e62387b1d621129490865000ae6928630756bc2d8121e80190fc3a350705048820003d036c9b00c73d0fca032098e1d16d33a682353932006fc3280006e9140a2f8024cd81d035274cf44f0de66671d9686d2729501124e,
  0x6cc0d8d90d10515618a32104000093005f003ce58361e0234443255f6100809551fc8884100006eae69286d48a050e3af82720481a85b0740881325466ccf49d32db5e279780de106ccc5ad7d62e27431865144298be882,
  0x5af54844800a1cb716ed4701263e738f45a14ee6c2b15721b66901f9ec62a81d68abaace7bd510c0a9292abba1e2090e86503e0001badd0dac80091be33824d7c30010a3c04433217203c46b90310c94f90b524a72d42887,
  0xa075a2ae89f5661827bd51ad6a986c52557620a87d4048a050e3a1d5f04e43281206a0e813254a634759b33d2756bc4f2f04d45446f083210ccc5495326b5f60b4cb4b69fa6881f0015627b55213e0bd532a9a4a23800142,
  0xafa43cb357f62ec0c4e8ef7d230863bc703e0015cd25a1cb716ed471e8b4044d3b56263c36cd2a075a04fab39ef5795d882a1e87432865000bb57652511c0001bd0e01263e738f45a02269dcd8562ae56e06d9a407c4718a,
  0x5e020c54b0713437047b0116e5704100006e1b404cd2a1cb74c7adc9cf3607a2d05734eeac08903e23aa3aeb5c9496cc0653153daa955313e0bc2381206a0e811026640cd983b3d2756bd2281443a90c4f2f01bc20d998b5,
  0x1a446b301206a16c1d02204c14d9033660ecf49d5af48a050e389e5e04e46f0834a8ccc5ad7d2cd5fd8b8821201f802879184c04320cd3ee0f9b68050000dc13022024cd9902450740d49d01467a2786f333afac5ebfdaf,
  0x2416c1d0220c75fd9033660f6bd8ba450288744f2f009820ec48b521e599818917cc0f88d22d0a4fa5c28ce1c6530b03bd07c0006c8d47d2f2491891000241f30e345afa41f00006f4455c88ea294bc36d0e13eaa2772bb,
  0x664100469e13882180004c0240d41d08005ac1c4326e17ac901680006e2d45c81206a0e816b2067a9b92293c6661300000903f4455c88e9a5439728050c0a715886d9ec62ab42b39eea7aa3aaaad6362af551a0745007b0d,
  0x1053a44825d0fd0598095c1220019886dad1541598e99ef5781587bb1d51d3632a108401073018263204880001207c02d1157223836cd2a1cac572cf60c06295529cad0ace7bd6b53c362a388604c0b41f03e00062aaf0f0,
  0x566622b092631a720da4c18868b81f00006e01688ab99a539d554e355623a8a52f0db438090350b60e81102605ac819b1d260ecf49d5af62e9140a1c7afe279781392a237841a546662d4b390812262a7b0e9aaf4e415853,
  0x91ca710851d1480000481f00b4455c88ea294bc36cd207d39d554e3122be1800131e0221990b901e49c4680d2b672c0a24637c670499015f6c94f90b524b4e41b0872483a58dafc6061a67b28030262a43568216840bc9db,
  0xa3a0fc694f753c2f19510041d04c1f0005dc9b53642617800074ae5aaf39c15aab9ee2c400514a22be1800131e02205c80f11a034ad9cb028918ce10164a4941b2fc1493d874ae5a72290004d2a1c6294c56b56abb908ce3,
  0xa8ea78c3cf700a0001b80903e01688ab911d4526950e07cadc5201206a16c1d02204c0b5903363a4c1d9e93ab5ec5d2281438ecc6bf89e5e037841b3316a59c87b031633d8c5169ad75795aaee0c738dc2aaa53887064852,
  0xa4aa9575ce7a54b8957d981d35601f4f6ac15484fad605f51d4f0050001b557d981d2ac55c98a07cacd77d6807c0026950eac33dd5aa9ea0751c4fa9c0c00f80000903f4455c88e9a54380283e54abae73ab15ca1827b29c,
  0x9d2acd7f85f0cf51c17800a22ae68a52f0db34a7b09fb153ba7380d0a60481a85b0740881302d640c1c9d5af62e050e3d7f13cbc09c951106950410900fc309808cd2b810e0b01e0cc0bc0000903f4455c86d9a543847005,
  0xa60481a85b0740881302d640c1c9d5af62e050e3d7f13cbc09c8834a82084807e17ec04ae0529ce33557c039c6198001399a4aaec54e913e97671c162a2148005115734529786d9a543a9502f1d366157ce7aaeaac15cf7,
  0x27220d2a0821203345f8a40014455cd25a294bc36cd2a1c0bd520661d33d84fd8a9dd434068530860481a85b0740999013ab5e050e389e5e04e441a54104240668bf05e002692a4a22ae68a52f0db43acc2e1aab4dc1580d,
  0xac5e0bc0002f0550bc0001eeac58ea8eb8c5e0009ef3a5650b10014455cd149a4a90330e9b020ac522ab9ef3a5650660014455cd14a5e1b66950e9ce1804fceea1a034298430240d42d83a04cc809d5af02871c4f2f0,
  0x640cf49d5af02871c4f2f027254441a544d42a60f95326b05a65a5b4fd3445e8003141b559aefad02f0004d255739e8729e573452b354707caed4e4e39dc27c1f000a22ae68a4d2a1d49417866a542f058aab54d39c1f02f,
  0x24c800a09e06a4ead78265e020d838630b6774758cc17a002692ab3142f2b5d4405f4be88d0e07ca89532a9a18a728eab51b15a05e813172101231be33824d210b524a21d81d5d38911cc083e0000dc3681206a0e81302d,
  0x5560faa88661d22906c55c57743e7709f17c0481a85b0740881302d0c62f59013a62e71d0ed7f272c052a0c82ca30e0fb7a2fa01a4d82f0003d88a8f3186000098b9080918df19c1268fc5a92538821e239816062f80003a,
  0x62e050e3d7f13cbc09c8834a8208290902b81f98083e00151288ab90db348c50bcad60bc15ab1154262abce7b29656c52aaaf427ebdce3a9415d5a8dbb39576ceda0af9520178003142f2b5d4405f4455cd140db34a870b1,
  0x14455cd14a5e1b66950e07c27ec54eea1a034298430240d42d83a04cc809d5af02871c4f2f027220d2a0821203345f83e0014455cd14a5e1b67b4e31d366157ce7a7355c068530560481a85b0740881302d640c1c9d5af,
  0x133483681f00a0bc1f2aa9ce14a7709f9ec3a6cc5375d0014004d25554455cd14a5e1b68700d0a60481a85b0740881302d640cd8e93072756bd8ba4502871d0e331afe27978139106950410900fc1e45fb010c8f98e9852,
  0x18c94a618980014bc06812018c80e38662235115d9220cc0015556b1b0662824d8574732af0c457654692d2a5481980000561602697d0e9a40cc2fa9e55539e7b09f03f548d22e99ee15c004d2a1ca79550d85b03280f800,
  0x2729753389817a310e60bd0000e8093200282781a93ab5e0997808316a0b6bf82262ec1c2d80c3155784fd31244bacb30631a4de80201893707cbe8bd0000d41d0126400504f13ab5e099780831520b4cc12b29053211c25,
  0x1e72c0a24637c67049901464becffa0b16a4941b087636c0c869818863fa0893229122e012873e32345f80000a0cc2b98731534a8729e9ee025554e75cd579858b30cd43eb58d83301ed74d04a5ea7009056640cd8e3a1c,
  0xaa554c6c0570014c6b22a417a00004cd255539c02b0ba1d4bc19a9e0ae628c3cf7ad74117487b166360cc0bf0242f59054438eae8e6139abc975338c413015c0019800ac2c198b3a1c1ec04d2f5f0c0009885110cc85c840,
  0x5b959273cd8a48a9957d0018600002b0b01334a872dd53d4be868b10be27e7b0c4000bfd5d4e79b14be75add5b8a8a9250055e30c000056160266950e554a7273cd80aeb747a2d0a414929dd58584abc5eaba5bf3ad510b1,
  0x1520620b01018c0400018aad6be180013172100079cb0286f8ce0b524a7101b08724cc6d819c818e00002b0b01334a875411880cd4f05fa1b3a04f8c4001438c7ce71e8b429d8c4000015858099a543862520066b086198f,
  0xa1a0400005718830c02b0b01334a87511a5e0cd4f0e25a21ee86ce413f3da864ff31461d57d6b9cead6b4168223512b112254aaee8781017e31c0800006e0481a83a04c0b59033d2756bc0a1c713cbc09c95110697533d63,
  0x2138a8c529a5964c392ba019422902f860004c780886642e42000f11a72c4fadd0be0502ea4637c24d122fb64a7fc810369d0bf1192811770bc9782e6a25400280000a02687057020b74c7adc9cf362922af1e93fc4f873,
  0x4162d49283610ec6d8190d30310c7f1b735f0449948b504a222d0100000dc02cd2a1d46294d2cb26ae80650c5f0c0009b3208003ce5a9c028918df0934488c8ff90206d4405dc3c5f8a01411af5e6024004d2a1c02402b0b,
  0x7946d6c4810000c2d2d01264071c9ca5d0740504f0352756bc132f01060b42dcd2a1c3184d4231205220b08b30d0482b80006e0ad85a5a574b357c300026214780886642e42000f11a72c0a24637c67049901464bed929ff,
  0x13cbc09c8834ba99c5a8a90ae59e670d24f330c0c37a2a2262882d60ae0001b8b1056c2d2d2cda22024c55045755780801206a0e81302d0acc809d5af02871c4f2f027220d2ea6715215e6727952930ce34541161a8d0178,
  0xaa4040004d2a1ca7a7b4e830e2c56887b056c2d66a5aa2202408111a8958891057026100639be388660ea926354024002bba1e2c415b0b59b4452d18aad60168701206a16c1d02204c0b42b063640c1c9d5af62e050e3d7f,
  0xa283027400c5721c44f8409c06b80800000b34a8729e01227ec501003cb369e0b3a773dd742c99ea02400005a1cc2e748a0056078000059a54394f00913f4354e510a1164ec55119dd39c292af03c07e9e1a40cd3dcc52d1,
  0x67e15c0003700b34a8753253939aa18b731865a2ab01262a30734561026942b80006eb357c3000263c04433208003c469cb028918df09343c8bd929ec3700d915b1b5f85dd4628b859158c217631d17c0f8000120cc02cd2,
  0x66c8e52285b0560166929c9cd50c4d028688650af80678afbc658280000dc02d32a1c09809320028bc01d09eb5e0d49d08316a43d818e51529159b33d1bcccc16d7f38e74998a39044c5c4005b0ae269a6b442e6630a002c,
  0x18aae8f4e0580489513400ae248ba82816e6312c8667883406e1f860304c731209521b8000c82be501808841b8ca85c3c512e1b83e3fa0cc00287026024c800a2f007427ad783527420c5a90f606394369c727295016d7f,
  0x56ead6b0aeb1d8901fa8440000dc04805020b369950e9a550c0f58e5393981982ba1007c130126400517803a13d6bc1a93a1062d487b031ca0b4113172bc2a522b3667a379999c727293836a54afe74998a1d60e10c2985b,
  0x106951270b5936578031166e01b8004d2020b340f2ab0893d8c52c8a06110005080120ce87005020b369958e0573494e4e69ae07955d4303e0481a83a04cc819b13ab5e9140a23913cbc0418b521ec0c7286e088abd534f5,
  0x13f3da8618a5902f27ad510dcbe1800131e0221990b901e234e5814084918df19c1268bd929ec24a0d915a0c5f8a31d328b0172f40580000ab36a186d9a40481a80c0740881302d0a6c819b13ab5ec5c0a1c743a27978139,
  0x2756bd8b86002871d0e57f554279781392a220d2a0b52cc348ee37a00d26e8197d0200017598aabc31c4304400002c048339a54394e58e1480ad55cf703c000080090660166950e59b50e9901e53963955cd79cc0ad67844,
  0x123a6cc51100b35c1f2af3142f2abd5105602c004d20120cc0581013f62a770a40a40240000906602e88ab90201b402cd29ec6285e02fad623aaf01ea214caa3ab55d74942201206a16c1d02204c0b42b0910c6c819b307,
  0x9c021d8d89f606436784025384b68814e8f557d3d0af05e00004cd2a1ca78714e94b417c0f00001334a8730b0669682f8100000266950ea5e02d858330be02c005110123a402cd2a1c1b6cc00b554a7273d1055e02c0006d,
  0x8003c469cb028918df0932028bd929b806c8ad7e0f851ca2e2b03b2ec7f24683e0000780806d0123a6cc00b00b34a872cd4b441c6000c5721c5590e45f0c00098856642e42000f3963d8b79ae352050ce1013fe2d492836,
  0x789228331730880004fd0802002474d0e0db6600f00505f4c967d550573494e4f1a8602c2001fa281c4d70440000dc0f00505f4ca870670200247486db30b3eaa82b9a4a7278cd7a8602e78506a18b58372f860004c78088,
  0xaa21480003702002474d0e0db6600f00505f4c967d550573494e4f155750c0589fa113802201206a0301d02204c0b421b203a4c1c9d514b5ec5c0a1c743acc6bf85313cbc09c8834a89385a88221e578573030ae394ba828,
  0x43acc6bfac0680279781391bc20d2a24e6662d45490f2bcc0c2b8e51245d4140b73189649f0666883403b9f83fb1e00f8000123a40850e0db6600f00505f4c967d5505614a6929c9e2aae6b83e13e1127e2af07c000c50bc,
  0xd2a2e2b03b2ec7f6468090000dc02cd2a1c07817d325380fa755410123a40806db30b3eaa82b0a419d59d519e2aae6bd4301627c0fcfc0240d40605b0740881302d08614d57b2066c74983b3d2756bd8bd1e9c09140a1c7,
  0x3530088512d0622280580006e0166950e0123a4058100db6600f02fa874c94e2cf9af3c6aa82b0a419d59d5107d5067501fa0c1b96b2f860004c7808808003c9388d396051231be12640517afb64a6e01b22b248bf07c28e,
  0x9e02e4928b502667043b03346604499be082e42882b944c02cb5c2f05402c0006d012b7402d0e5b94c8c7cf61e939c8380c6647c95c8133382e4928b510ec0cc08855f00518000f3960d98d90da5a7fc8084059b3c2690f6,
  0x28c00079cb06cc6c5c92516a67043b033466044290da5acc8ff901082100080f62de22a0112d0200001b805a1c0256e51031eb74b5c52054040000095ba016872dca6463e7b0f49ce41c062f8028c00079cb06cc6e692cd,
  0x10ec0d7c01460003ce5836636435232fca5acc8ff90137ce428800ba403b68c010500c60fa45225a3da0100b0013d804add00b4396e53231e3d2739070183c04688864b34966cf0a403b45e91172004c499be310a568c2f8,
  0x3c0000498f1d23d27e0100000256e805a1cb729918f9ec3a47a4e759b3c00855a01602c000095ba016872dca6463c7a4e720f349595201dab9c5e8100000dc04add00b4396e53231f3d87a4e720e030428b924a2d40999c,
  0x9a4b429dd5259b36157ce6aa63600f80013f42004add00b4396e532a2063e694e79ea41d6480c9eebe1800131e02205c84001e234e5b900e6109231be33824d0f2fb64a2d492ab944c21e7030335c6061b42f1e21381511c,
  0x9a402c4fd0802007e73cf503cb3483889a780317c3000262145c84001e72dc80140c26f8ce09316a4941b087636c0cc09c3215434398425728989b4e01e26b87fc2f2920a88e00b00002c4f810012b7402d0e5b94ca8818f,
  0x31eb7288532a5a02cc51421ef40eb44f513eb0d684e8ad6b366c2af9cc362a7810a4151c32aa400a00002d0e012b728818f01650a7aadda653487b98aa0627e742cd9b0abe730ed5842f408000012b7402d0e5b94ca8818f,
  0x64a7fcf912510ec6d819ca3462b0c49b83686ce7714b13e0d024c5a744a143622803c0001bb3d06a03ce5810000c819b0130280e81309e5f2378058000249197c300638ccc0a036334024000050020040050e9a401404add,
  0x5f24e583b171075fd2a25d16a43d818c97cc2683a8d61aefa491a237932524c95614a2889bbcb03e0000281006e0055586d632b326c4e7562abeaa0d8330ad5d62b902467004af86003c0443321721004699353205021055,
  0x9d60f42302800001400acc7cd3615aa5d1aefa51ba239452645324ea100a00001000201436b19598aae6c4e7562ae68852d55eeb2aa54756a36152198a4a0799033602674805a4502871d0ea310740881302d662c704f2f0,
  0x2aa3f8dc10e362862a001e369594a58340b41262d0085048a0040000200040286d598aae6c4e755f66074a9ca36a918c934ac2360cc32066c04c05a4502871d0ea310740998e09e5e0be49c9511069505a90f60632414540,
  0x60668c349811583f88721887e019b43a225679641ba70600780000100a0401baab53946d5206d6324d2b08d8330b326c2b5050048ce0095f0c004433217210007927326a640a0420aabecf912510ec6c923033461a4c08ac,
  0x10000028751340b41305b00c73dd38323ac5d47d43105000002801020b3155cee13f5014e51b5493615c808a544d2b306d0246f8ce0932020251faf8600221990b908003c939932fea640a0425f67c8ff92538821d8d924,
  0x26e0780000100a041662ab9b0ae436a9ca364d15256601039ea04eea2a0799033602674805a4502871d0ea310742001102605a15998b1c13cbc17c93962e20d2a25d16a43d818c97cc26a5a2720512524c84e14d0725111d
]
private def chunks0LL_12 : List Nat := [
  0x2960d024c5a744a08362280100000800100a1b5662ab9b139d57d981d2c6558d5456aeb15cb2066c04ce900b48a050e3a1d4620e81102605acc58e09e5e0be49c9511075fd2a25d04f625f30751a635df4923446f2479953,
  0x906e9c0881c0612a80880000a0401b801598aae73cd80daae558b190114429681f55eeb16ea9e2fd5528d8d856aa90cc53103c048ce0095f0c004433217203cc9997532050210553e47fc92887636c0cd1981158438d89b4,
  0x1161bdfe81e00001400810598aae6c4e755e0203981248c670499014640257c3006642e42000f326a65400140841541192510ec6cfa3033466045615537043aa05387583a6904f653c628c39b7ad6ad4a5849740738f443b,
  0x2aac6c2b546e661f48d703e00008005002044098266400517800801813d4f51b5560e84f2f90169158e08343ab31188b521ec0c64be61a6a909a2dd4b40b6bfd2c9b071ca8ce755f4c6ba8d8330b0ce60389f01a8bc105,
  0x560ae67407302200004011a20a728d9345494ac0400000204002808598aae6c011640cd80980b48a0510ea310180e81331c13cbc17c84f106b754f0b54b546c9a10f548c0c64be61352d00f27297807eb0ac658666008800,
  0x55739e6c2af03f4b03009f0e742277027024c819b1c74608749c9514a81181e8280000055589f9dc11c068270003a57555a03e00000805598aae73cd803c0226bce655e0200001103c07800059a323a5752afab407800001,
  0x66c4ead7b0748a0511821d13cbc0590830d0f99850dc04e0000081000a021662ab9b00315caf860004c5c840a5c0501b1be33824d190b524a890d731b10f0f1819b905e00000aab9cf3615781f0513fd5c87305000000805,
  0x12be1800b953264c0a05408449443b1b6066e4c09a31580c00001000201555b2066c04c05a450288741d026638279782f91062d487b031921a01800000ab30040270500be7182f00000402aab13e09e7701206a0e813320,
  0x33824c04a1e5f0c00428886642e40792753264c0a05408408d7d9f224a21d8d9246061a4dc9811586107895825c0c8e991a7540181a2af9e8ad4ac8492760d0004df9340601a0008870c5c8032000040008055560c00919c,
  0x2ee0e00000100aab0130145e02c83402f00004000805598aae6c4e70100c0178119b20d19033602602d2281443a0e81331c13cbc17c8b21061a05ab0321e0200000100a04155cd89ce0466c89f9dd42039d2c060049231be,
  0x6841e41d800002c80e39390260326f09fa1093a6d84304c0b4113173a4cc44005b028248ba83809c1d9b49400700000800164071c9c8130193784fd0849c2e839a5406a0e80a09e04cbe405a45638bc0418a905a2025d4c7,
  0x638bc0418a914e0ec95cba2ee3d8e93319b673c0301907118a271720700000800164071ce93310260326f09f9b673c39806273421270ba4a80d41d01413c0997c80b48ac717808315210c1682262e16c3b2fe280295bc369,
  0x260e99001413c02d22b1c04cbe57808316a43ce39391740326f0734a827e6dd08086749988a700c73c1d8f62a20e0173887425b0170000200040980c9bc201901c72722e839a5405a27e8424e06a0e80a09e04cbe405a45,
  0x20014098266400517803a13c02d22b1c5f220c5a90f606374e39390100326f09fa109385d0734a8b31564d89b73b82182d044c5d838800b6cd91802e19a30ad109014a1384e876076266521112d428e660a807a00000810,
  0x400280164071c9c8080260326f09fa109385d0734a8b31564d89ceac66dcee0740504f0265f202d22b1c5e020c5a84305b5fd83b333a4cc41107625652ad10cd03229c1c11518cc060c3b91082599555a4d006400001,
  0x7e051c958f62ef13817000110bec200f51e342c0c80002000402808598c819b0130169140a00c0b60e81102605ac704f2f05f337983b171075fc4faac0862d6774d89ce43d818dd05e0648982e07a334018c20bc3d00b817,
  0x24a7bc938885f649034b005f0151191d374a0e0000050200040b81210a0254caf8028c6c5c92533864c43b0321a604dc8f011a22192b000a8cc88089337c918040ba599362738ac032560970324640466c89f0e7420f91ec,
  0x3380485c92501264c43b03302a657c0146366e4938885f649034b000a8101990f010a24cdf2460102e96602e3deab285cde07110c192dd25c0f43a06b74a66c0b43c44c0b8003d01703041e80000a004172ac02e049990b9,
  0x1e937aab99e34541562506ad4a7c1c0f62de6a5b41800549f2920af07a000028100020dc044de02e04804a995f00518d8b924a670c98876066e566246126604df443720b7580054878091130ad8a42301c00000204002817,
  0x102e81ecd89cf0e07a0190073a00889f0e74226d9f23d8fc1d512b1ec0121783e0000040281002e04842acc48c6f849809532be00a31b172494ce19310ec0cdc9810644ba21add1e02344432560015020008174055560e9,
  0x6640f8ffacc48c60621b9010a435800542020205d4e78713ac7a0193d800e7409f0e736cf90fb7e118c958410000400280102e04804a995f00518d8b924a670c98876066e566246126604df44372021486b000a8cc844101,
  0x532be00a31b37249c442fb2481a5990f01266f923008174b322183e0e8f40209ef5583041c3cc1ec5bcc30a2032fe00c8000200140081702449c442fb2481a47809337c0254caf8028c6c5c92533864c43b03372f403c07f,
  0x5020a856838000004080094eeab26f50b024cc85c9253de2154caf8028c6cce19310ec0c868f011a2219290148c2e8c014714a9f13e8f185b2d4d519544324c7c8380000140800105c0080b99c0242e49280932621d81981,
  0x660cc0000100a0dc08008559379660151d205c0ca3205c008ce0121724940499310ec0cc0a995f00518d9b924e2217d9240d23c046b25600151991be174b75c80f4aae678d150558cb12cf551ad4a7d16038b167ca29524,
  0x37c0e05284e79cfc03c1407f80f0000100020499909fa107b05d0733e43c04688864a0254c9011266fa3ac2f2ee0e00001000a004170173380485c92501264c43b03302a657c014636c00df008598ab26f038a2294d5c83c,
  0x64a03d800230804044983c1ecfc07a92a281220df8a54f6a003c3bd25c46a25c7c94c694d3204aac08c000100020499909fa107b05d0733e421404a995f00518d8b924a670c9887606434938885f6490348f011ac9480893,
  0x11acc8df008174b30170020328c8e98339b139c08cde13e1ce6d9f27540100c4700d608c0e07f32c060000050020400933213f420f60ba0e67ca6d885012a657c0146362e49299c32621d8190d37249c442fb2481a47808d,
  0x5f0c0044332172a64c98140a849443b1b6066e4c0818a807fc0cd0b9bc7b01181507a3a5194e5a72e941c8f443405c00005010b326c4e7022ac0018230000044faac9dc0640000500205c09127110bec92069600be02a0f0,
  0x174ae5408168a53c0b798004800002810002b30044de04605474818a7342c063323d83c04688864a04c04b005f00d82a81402f444cb9f3048a06783a54ee00a44002000ac07a5110300000800100a021660170246f8ce009,
  0x3d83c046b25012404df2460aab301181508005c5d5429e09dd4fd1005c1393e02a1be3a0968ad2de6a4a3c4b1e20b8000371742d0c0452b160b80001000a0dc044de018009c82dd1e023444325026024df2465f005011817,
  0x63621d8198103155e9c8025bae40d155a0480b9191b802c0c8f922625e1207b1a91be4c022d109aea7c0100000a0040802401137806002720b7442b005f00d80a31b1724940999c16a21d8190d30249c442fb2481a685b32,
  0x5b882241808000005560f52550e21628b010000008055980200b80213eab26c4e703c00c7481f9f6ba0010000200140b808174b326f00c046be1800131e0221990b908003c468150281541b24637c67049afb64a2d4928e9,
  0xb452e89517702a2683ac8a89c5d40b00016a3359f95e02a000010100025fa995430e61b44fd08640049231be33824c8080943c8bc428f0110cc85c84011aa64c9afb64a7b0f9125370c6c43b03302434041477e05dc95a2b,
  0x16a43d81812016cd92297ea641cd5609f07ef8e9ea8c8ac69a6a1a8046000084d77160a80b800002014010370100517c0350742789d5af04cbc0418a905a0898b9c765a1cc369394a827e8424ea8614c218805585f8958f6,
  0xa103c41d09eb5e0d49d2f01062d487812afec1ce3b2d66c4e52a5430a610c2d97ea642683a8dc602570323777f65d447c550e012c0b913046266b85710566953c8af046000008100040dc0a2f807427ad783527409978083,
  0x40dc00808028be01a83a13c4ead78265e020c5482d044c5c0930738ecb43986d2729504fd0849d50c298430b736c0b0765fc0ec78940046094491757f808c0000100a0081b8730da2940a2f804c0b4113172802009509f,
  0x3ad0bc0a8000040041b8100100517c0350742789d5af04cbc0418a916a9140900b6660b41131738ecb43986d2729504fd0849d50c29843100ab0119722c40b01212b974384950150460000283ab5ec845b4e70063d012000,
  0x2bcd120841b1284019500a00136273aaf02c0000080206e020e38145f00d59689f9b608ce7d8b0742789d5af04cbc0418a905a0898b8730da4e52a50849d50c29843100ab0bf2feb452e80b12a2ee5c8b101513531e45092,
  0x9c1d878940014e180b91386af2cea0c20f40b04caa92236b8b54a9010000008370040981682262e5004fd081e20ead790f6060d5968123a4cd83986d272951275430a610c2d97ea64ab0b9162058d1de59139af3980b00a,
  0x988699ee0950140000080555827c042cb9ce00c7481f9f6ba00400006e0140100113f36c3986da105faa180802871d7c1390240d41d080044098168430a69392a336274cb6d7b0713cc5d7857f1062d487823b161bce7815,
  0x6368314b0878fec0c9510d7e00280000100a0084fcfb1d3561562cb9b01ce73ab10320226d86da100481a83a1000881302d086c819b03b2756bd8b81438e8c04f2f027220d2725416a2a43b4a421ebf8951626069e61f0dd,
  0xda27e842f860004c428f0110cc85c88d0280d8ce1015f6c94f61f216a4958da0c8ea21c9530380a4340a80000a004082ac59739d740730da27e8400a5f0c00098851e0221990b911a0501b19c2020257db253d87c85a925,
  0x21f2e98192a1badd46685102e002aa55317805400005002ab165ce70e61b44fd085d13ec74d580144aca40150240d41d080044098168436404ead7b1702871c4f2f027220d272541532e8953738320740500002000574073,
  0x110cc85c88d0281501b19c2020e17db253d87c85a92563601a3a8877544a9819fe21b0180b800002014cc0730da5309589fa02b2c0cd085580481a83a1000881302d086c809d5af62e050e389e5e04e441a4e4a82d454da2,
  0x60004c428f0110cc85c84011a0501b2463384050f2fb64a7b0f90b524ac6c43b0337260486bf01ea4aa1c4754589f65b01d000014080010e6ab165cd89ceac40501f02ab10cc0080da27e8412b1ec5300baf860004c428f0,
  0x9b61cc36d08558b2c0ccd89ceac40501f02ab10cc50102e074090350742001102605a10d903360764ead7b1702871d1809e5e04e441a4e4a82a43b4a45fc4a89f27d98a028000100020144fd01330b2c0c8730db421562f8,
  0x8ea9f6404b63be054000020020144fd0133002005542a8736c3986da100481a83a1000881302d086c801d93ab5ec5c0a1c713cbc09c88349c9505487614ebf87892a4fb3152d89b32a086523493a80b00a80000a0040409f,
  0x5f6c94f61f216a4958d91500c45a3a8870d2c149510d80c844fecf5754ba17482902e0000800113f404cc0730db4200aaf860004c428f0110cc85c92711a0501b19c2028797db253d87c85a92563649043869606435f812a,
  0x240d41d080044098168436404ead7b1702871c4f2f027220d272541532e89541a6ea0840a800004040008053301cc3681529853c7b12b13f40679808015466a1cdba10ab17c300026214780886642e44681406c67080838,
  0xac3581548080000080087302e5fa9906d55827e7ad0303cb48c551ead4b90472b3ac20640006da79660748170000040117e0154c8042ac02ab59774f503d3608951e5a43d29e0150000043986d13f420cc50102a4aca6017,
  0x5f0c00098851e0221990b90802366c01406c67080a265f6c94f61f216a494d72cb63621c38838a64c0d6e20809c43604bf02800200000200a0043986d5585f84f8080154ca8c81502e0580cac53313ce80ab359e62a8dae1,
  0xa10ab0bf00c572be1800131e0221990b90802366c4e00281081b24633824d0f2265f6c94f61f216a494d72cb63621c38d32606b71c81819710d8271a31e335db282a0140000800100a0083986d13f4215617e9b6020062b9,
  0x2e000008100040dcbf532a86028040730da27e842f860004c428f0110cc85c84011ae400a04206c6f8ce0932020257db253d87c85a92586821d04303906436049406ca0aa8c9b85171540a800002014010100101cc3689f,
  0x240d42d83a1000881302d086c80e900b2756bd83b1748a050e3a1d662ccebf89e5e04e441a5416a2760e3781249940232a14e211808177c629437cb216c5de2a8c61344a99f804000004042a62fc30862bdd78e41483111,
  0x16a2e40932038e4e52a09fa10938130145e00210ea4566c200260041ec4ac8951e2fd4c9564911425dc1fcc8a7a2496942f9eb3f11a2c52843a5f45521d4054000100020081b912a3c27d564e0a365fa995430101cc36815,
  0x24b20d0401d000102d781206a0999013a0282797808302e000010010e61b40214f2254784faac9c150c050b016a2e44e9100240d42db07640cd85481413c43d8181522a45980d190fc370af053688054000010040143986d,
  0xa360540200855827d524e655eb867acfc58aad474d52a046280f000004004042a6a8602a6baa41cf5980a8000020088917ea641cc36d1e0084ac0e83a0440981681762e054020000201b57c300026cc85cb9006c670809f2,
  0x38e8e4b3b85666279781396f612487a5400cbd4840e54b2fbe520a50de7518a02300000402aac13eabe7acfc58aad474d52a046280f0000020080407355946d5300402a07810cf5562abe9e804000ad55bd6104200000805,
  0xc00036ab33155796e51e1380e8e22f860004c9305c1268fcd51c90a10fc03006000004080050e61b5629985660296e51e11c62aaf09f010a72812bda4ab00205af02e0481a82204c0b4318b5278c819b13a62e5a522814,
  0xa8408c035525acb140c8040000055609f31401a818060000055609f1d2b967e0230000140800158a660052dca3caf69288e0101cc3689fa10018200170460484013c256c819b24502871d0ea3913c4e48b24e4a92465d977,
  0x10011658060080000081004e0d19033602602d2281443a0e98e09e02e2d41790f6060180000100402039aac2fd4c8024d89ceac69e8169ae0554e51b0080000080200a5fa9900a0100116e29c9af3996781ea3caf692ac0,
  0x6066057c0146000d98d9b948c101990ba59600c748189cf55e9c80d45eb74cf513a0aae5132b25890f6b55063522d057a790060000080400401565aab0613627380605138d5ca70a4f4ae8dabc010000020119b201800005,
  0x1724945a81333821d8190d37342d991ec1e0234443255f60248089337c1505d5115bae40cf5138ab414f912eb3c9dc5a29f28e1386f82aa3aaf1419438185ea2c4333bc02800010004014020089bc0300999c1724945a887,
  0x5960226f00c5f0c00098881721009381406c151231be33824d7d8b524ac6c4390c6061a4dc9810073a074818a720295cd135ba94e219923a600c000010040100281006eb2c044de0073a00c4e71d203042af8028c001b31b,
  0x25e37cd706903401c26b04336071d59f800e000020020073c2744d903139c055115baa7e99011000004080020060305c9251e023444325026024ce2465f005155ab9503468c01f401400001802a860200001000800802801,
  0x2a0000400200e044062b901b44d6e80f000004020030040dc08005010044394d8a22aad6ecdea274c80629f5b8be1800131e0221990b908003c9388d72135e8d81d37c67049a2f44cbed929f224a6e22a82a09d0f086208,
  0x9cf4b003d1a02c5467353d03ea9064ae94d33daacd6631461d5dd6baca3615a99802acb17a40ab167c0e100b00000401802020010cc51a64071ce93319bc8752281766caae960a54f29fa68252136655f49bd446c7879d8b,
  0x80040100301003e6f2ab9ce01d4f51b54c02d58d3d02d35d520e7acc02c00001020020020030040456e80d0740499001413d6bc0b8b521ec0ce393904cbc005a456660d45482d2755fce933101f3794f51b54c08a97aab,
  0x937955cd99af39957cf556ab228300d0000100280101000801d329b213e6f2ab53946d532a4acc39c10cf5562abe9e80b0000100280200200c0401100e03e6f2ab9ce02c27d325634f40b4d753946d532a41cf59803800,
  0x548a9ab30e755f4f558cd9a580481a83a04409816b203a44e80bb0762e050e3b31afe2d5781512bc06c3a8dc1a702980d8b0dec18088000060040400400f3666f00d016a7a8daa65495995d8e756ab22b000f00000401807,
  0x6e00a964de9b2aac0680b5baa7a8d91254ca92a25661ce03e7aaafa7a07d58cf631461eb40110263c0440b9080234ce00964a494dc2805167d2278f630c1f58f00b00000c0080400e020028029bcaac07cf501a02d4f51b,
  0xa0a9c293d1b224a92b356017c0180001000601c1b80201002c061270802217d90c0d204cce2b9a342e4929f41e02359280950344d6e89337c851179b85168ae278586a23d8c306b7a01fc3c3fc01a0000080300802008007,
  0x10ec0c869811e0234443252026f8203f02511d452a7c054140c31a9017158aa8e82c4fec0680002001c010b916a04c049271564b5df00b0000183900a00000c0280400401c0580c57346a89add01b3c00300a9eab155b2b5,
  0x2c46c1df00e1aaf6405800014018060133382e4928b510ec0cc08885f624cdf2461ec45e2080f00001c020010200180500206e00c0400c66544d6ed1e224a7a859ec5f0176740e2a35508428146000d98d8b924a2d40999c,
  0x1e94c94fadc9eb46d62ad9abf41559aa6549584068000140180803700602001007a840300999c1724945a88760660493840110bec860691266f923332600be28d5135bb4788905d01e036c586f0a11040582a6c113caa8e8,
  0x4fd164070000200280300700a00c024e801810005cf05643a42900d0e26a42551e224cc8f90855f0051800366362e4928b502667043b0321a3c04688864a4054e067a16fc0944754f82bc0700000400c0380500802800add,
  0x1a0380780b0000280300700a008018010080401bce801810005cf05643a42900d0e26a42551e224cc8f90855f0051800366362e4928b502667043b0321a3c04688864a40407510a64a7a85d057e0b60944754f82beb51ac,
  0x8aca5818a8c28b442990490ba188070000200285c92516a04cce087606be00a30006cc6cd29c3ab00440001000e0200103701804c05a2f1e023444325012a2c499be0806e2188f835315807000006012784e81d202d59052,
  0x64a0254589337c100dc4317214788900e5642801580e0000200200706e0400100300c0300980b45e3c04688864a0254589337c100dc4317201c68f11201ed44ce0b924a2d443b03302c017c53d01d3d8c52c81786b6b5811,
  0x18be18001310a3c0443321721004681406c6f8ce093202025928b524ac6c43b0321a02d179b85170c5a8b90a3c03c8900ea3544d3805da16188f602a0405bdf847525002000010010018038020060300980b45e3c046888
]
private def chunks0LL_13 : List Nat := [
  0x2c01802a7a02c0000905602c0580015402c0580000201c05004ab13daacae85913d40580000402403806a269c16e912a3c02400009002aac008000100126c80a000020024de01200003803004010030010200200280a,
  0x5ba0140000300a00c0000300e020018005ba018010060000240680900001c052c000e000045250100000380a59003000004a0c010000049ec02c0000b5a4018000019ea00400006a3c0140000700aaf40180000600a99002,
  0x80080300a024008000020140200100001405802000004018025b20040000101801400006002004000050040080000300c01800003
]
private def tree0LL : CTree := CTree.leaf 11 11 2047 63 2549 95 (tags0LL_0 ++ tags0LL_1 ++ tags0LL_2 ++ tags0LL_3 ++ tags0LL_4) (chunks0LL_0 ++ chunks0LL_1 ++ chunks0LL_2 ++ chunks0LL_3 ++ chunks0LL_4 ++ chunks0LL_5 ++ chunks0LL_6 ++ chunks0LL_7 ++ chunks0LL_8 ++ chunks0LL_9 ++ chunks0LL_10 ++ chunks0LL_11 ++ chunks0LL_12 ++ chunks0LL_13)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0LL : checkSymTree 480904 1755936 autsM0LL autsA0LL autsB0LL specs0LL (cubeToCls [(143, false), (155, false), (43, true), (29, false), (99, false)]) tree0LL = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0LL : Refutes (480904, 1755936, [(143, false), (155, false), (43, true), (29, false), (99, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(143, false), (155, false), (43, true), (29, false), (99, false)] hc specs0LL tree0LL autsMOK0LL autsAOK0LL autsBOK0LL check0LL

private def autsM0LR : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0LR : autsM0LR.all (isAutWord 8 m8Word) = true := by decide
private def autsA0LR : List (List Nat) := [[1, 0, 2, 4, 3, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0LR : autsA0LR.all (isAutWord 7 480904) = true := by decide
private def autsB0LR : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0LR : autsB0LR.all (isAutWord 7 1755936) = true := by decide
private def specs0LR : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0)]
private def tags0LR_0 : List Nat := [
  0x3d871000496710005d471000494710,
  0x49a710005d87100051871000498710,
  0x5de7100049e710005dc7100049c710,
  0x5e671000526710005a471000520710,
  0x5d48100051481000494810005ec710,
  0x4d881000498810004d681000496810,
  0x49c810004da8100049a810005d8810,
  0x5e681000526810005a48100049e810,
  0x5949100051491000354910005ec810,
  0x5189100059691000516910004d6910,
  0x51e9100051c9100051a91000598910,
  0x526910005a4910005209100059e910,
  0x51aa100049aa10005ec910005e6910,
  0x5dea100051ea100049ea10005daa10,
  0x5eca10005e6a1000526a10005a4a10,
  0x4e0b100059cb10004dcb100049cb10,
  0x5ecb10005e6b1000526b10005a4b10,
  0x5dec100059ec100051ec100049ec10,
  0x5e0c10005a0c1000520c10004a0c10,
  0x5ecc10005e6c1000526c10005a4c10,
  0x4a0d10005dcd100051cd100049cd10,
  0x49ee10005e6d1000526d10005a4d10,
  0x5a4f10005e6e1000526e10005a4e10,
  0x5ecf10005eaf10005e6f1000526f10,
  0x5eb3100056931000527010005a5010,
  0x4d46180049461800454618005ed510,
  0x496618004566180059461800514618,
  0x4d86180045861800556618004d6618,
  0x4da6180049a6180059861800558618,
  0x4dc6180049c6180045c6180051a618,
  0x55e618004de6180049e6180045e618,
  0x5a4618005e2618004e061800460618,
  0x5aa618005686180056661800526618,
  0x456818005148180049481800454818,
  0x518818004988180045881800496818,
  0x49c8180045c8180051a8180049a818,
  0x5a4818005e2818004608180045e818,
  0x454918005688180056681800526818,
  0x456918005949180051491800494918,
  0x518918004589180059691800556918,
  0x55a9180051a9180059891800558918,
  0x45e9180059c9180045c9180059a918,
  0x4609180059e9180055e9180051e918,
  0x526918005a4918005e2918005a0918,
  0x4daa180049aa18005aa91800568918,
  0x45ea180059aa180055aa180051aa18,
  0x5a4a180059ea180051ea180049ea18,
  0x4dcb180049cb180045cb1800526a18,
  0x4a0b1800460b180059cb180055cb18,
  0x526b18005a4b18005a0b18004e0b18,
  0x55ec180051ec180045ec1800566b18,
  0x4e0c18004a0c1800460c180059ec18,
  0x49cd1800526c18005a4c18005a0c18,
  0x4a0d180059cd180051cd18004dcd18,
  0x45ee1800526d18005a4d18005a0d18,
  0x526e18005a4e180059ee180049ee18,
  0x527018005a501800526f18005a4f18,
  0x514520004945200045452000569318,
  0x556520004565200059452000554520,
  0x598520005185200045852000596520,
  0x49c5200045c5200051a5200049a520,
  0x59e5200051e5200045e5200055c520,
  0x5e252000560520004a052000460520,
  0x5685200056652000526520005a4520,
  0x5947200051472000494720005aa520,
  0x3d8720005967200051672000496720,
  0x51a720005987200051872000498720,
  0x59e7200051e7200051c7200049c720,
  0x5a4720005a072000520720004a0720,
  0x454920005ec720005e672000526720,
  0x596920004569200059492000514920,
  0x51a920005989200051892000458920,
  0x59c9200051c9200045c9200059a920,
  0x5e2920004609200051e9200045e920,
  0x51aa20005aa9200056892000566920,
  0x51ea200045ea200059aa200055aa20,
  0x45cb20005aaa2000568a20005a4a20,
  0x59cb200055cb200051cb200049cb20,
  0x5a0b2000520b20004a0b2000460b20,
  0x45ec20005aab2000526b20005a4b20
]
private def tags0LR_1 : List Nat := [
  0x4a0c2000460c200059ec200051ec20,
  0x568c20005a4c20005a0c2000560c20,
  0x59cd200051cd200049cd20005aac20,
  0x5aad2000526d20005a4d20005a0d20,
  0x568e20005a4e200059ee200045ee20,
  0x5aaf2000568f20005a4f20005aae20,
  0x454628005ed5200056932000569020,
  0x496628004566280051462800494628,
  0x49a628005186280049862800458628,
  0x49e6280045e6280049c6280045c628,
  0x526628005a4628005e262800460628,
  0x494828004548280056862800566628,
  0x4968280045682800554828004d4828,
  0x4d8828004988280045882800556828,
  0x49c8280045c8280049a82800558828,
  0x460828004de8280045e8280055c828,
  0x526828005a4828005e2828004a0828,
  0x5ec828005aa8280056882800566828,
  0x51ea280049ea280045ea280049aa28,
  0x45cb2800566a2800526a28005a4a28,
  0x59cb280055cb28004dcb280049cb28,
  0x5a4b28005a0b2800560b2800460b28,
  0x51ec280045ec2800566b2800526b28,
  0x4a0c2800460c280059ec280055ec28,
  0x566c2800526c28005a4c28005a0c28,
  0x526d28005a4d28004a0d280049cd28,
  0x5a4f2800526e28005a4e280045ee28,
  0x3547300056932800527028005a5028,
  0x496730005d4730004d473000494730,
  0x518730004d873000498730004d6730,
  0x4dc7300049c730005da7300049a730,
  0x526730005a4730005207300049e730,
  0x4daa300049aa30005ec730005e6730,
  0x49ea300045ea30005daa300051aa30,
  0x5eaa3000568a30005e2a300051ea30,
  0x460b30004dcb300049cb300045cb30,
  0x5a4b30005e2b30004e0b30004a0b30,
  0x49ec300045ec3000566b3000526b30,
  0x5e2c30005a0c3000460c300055ec30,
  0x5eac3000568c3000566c30005a4c30,
  0x5a4d300051cd30004dcd300049cd30,
  0x568e30005e2e3000568d30005e6d30,
  0x568f30005a4f30005e2f30005eae30,
  0x5eb3300056933000569030005eaf30,
  0x5daa380051aa380049aa38005ed530,
  0x5a4a38005dea380051ea380049ea38,
  0x49cb38005eca38005e6a3800526a38,
  0x526b38005a4b38004e0b38004dcb38,
  0x51ec380049ec38005ecb38005e6b38,
  0x5a4c38005a0c3800520c38005dec38,
  0x49cd38005ecc38005e6c3800526c38,
  0x520d38004a0d38005dcd380051cd38,
  0x49ee38005e6d3800526d38005a4d38,
  0x5e6e3800526e38005a4e380051ee38,
  0x5ecf38005e6f3800526f38005a4f38,
  0x5eb338005ed038005e703800527038,
  0x5daa400051aa400049aa40005ed538,
  0x5e2a400055ea400049ea400045ea40,
  0x49cb400045cb40005eaa4000568a40,
  0x4a0b4000460b400055cb40004dcb40,
  0x45ec4000566b40005e2b40004e0b40,
  0x5e2c40004a0c4000460c400055ec40,
  0x51cd400049cd40005eac4000568c40,
  0x5e2e4000568d4000520d40004a0d40,
  0x5eaf4000568f40005eae4000568e40,
  0x5ed540005eb340005eb04000569040,
  0x51ea480045ea480059aa480051aa48,
  0x5aaa4800568a4800526a480059ea48,
  0x460b480059cb480051cb480045cb48,
  0x5aab4800526b48005a0b4800520b48,
  0x59ec480055ec480051ec480045ec48,
  0x568c48005e2c48005a0c4800460c48,
  0x520d480059cd480051cd48005aac48,
  0x45ee48005aad48005a4d48005a0d48,
  0x568f48005aae4800568e480051ee48,
  0x5ed54800569048005a5048005aaf48,
  0x5e6d5000566d5000526d50005a4d50,
  0x5e2f50005ecd50005aad5000568d50,
  0x5e6f5000566f5000526f50005a4f50,
  0x5ecf50005eaf50005aaf5000568f50
]
private def tags0LR_2 : List Nat := [
  0x5e2e58005ed550005eb35000569350,
  0x5e6e5800566e5800526e58005a4e58,
  0x5a5058005e3058005ece58005aae58,
  0x5ab058005e70580056705800527058,
  0x5e2f60005eb35800569358005ed058,
  0x568f60005e6f6000566f60005a4f60,
  0x5e3060005ecf60005eaf60005aaf60,
  0x569060005e70600056706000527060,
  0x569360005ed060005eb060005ab060,
  0x526e68005a4e68005ed560005eb360,
  0x5aae6800568e68005e6e6800566e68,
  0x5e706800527068005a5068005ece68,
  0x569368005ed068005ab06800569068,
  0x5a4f70005e2f70005ed568005eb368,
  0x568f70005e6f7000566f7000526f70,
  0x569370005ecf70005eaf70005aaf70,
  0x5eb37800569378005ed570005eb370,
  0x9906201005ed58000569380005ed578,
  0x99462010b9062010b1062010a906201,
  0x99882010b9462010b1462010a946201,
  0x9ca22010b1882010a9882010a188201,
  0xb5222010b4e22010aca22010a4a2201,
  0xa9ca301099ca3010bd083010bc88301,
  0xbd0a3010bc8a3010b9ca3010b1ca301,
  0xa20c40109a0c4010920c4010bd24301,
  0xbc8c40109c8c4010ba0c4010b20c401,
  0xac9040109c904010bd0c4010b50c401,
  0xbd104010b5104010b4d04010bc90401,
  0xb24e5010aa4e50109a4e5010bd24401,
  0xb25060109a506010bd125010bc92501,
  0xb5106010b4d06010ac906010ba50601,
  0xb4d26010bc926010ac9260109c92601,
  0x9a507010bd246010bd126010b512601,
  0xb4e27010ba507010b2507010aa50701,
  0xbd128010bc9280109c928010b522701,
  0x628831105a883110bd249010bd24801,
  0x6ac8311062c83110828831107288311,
  0x83c83110730831106b0831107ac8311,
  0x828a3110728a3110628a31105a8a311,
  0x730a31106b0a31106aca311062ca311,
  0xab143110b2d43110aad431107b4a311,
  0xac143110b3943110ab943110b314311,
  0xb3163110ab1631106b163110b414311,
  0xab583110b3563110ab5631107b56311,
  0xabda3110b3983110ab983110b358311,
  0x5a8c4110ac1e3110b41c3110b3da311,
  0x6acc411062cc4110728c4110628c411,
  0x7b4c4110730c41106b0c41107acc411,
  0x9b144110aad4411062d4411083cc411,
  0x6b164110ac1441109c144110ab14411,
  0xabd64110ab5641107b564110ab16411,
  0xab9841109b984110ab5841109b58411,
  0xac1e41109c1c4110abda41109bda411,
  0x73145110aad45110a2d4511062d4511,
  0xa4145110ab945110ab145110a314511,
  0xab165110a31651106b165110ac14511,
  0x9b585110abd65110ab5651107b56511,
  0xab985110b3585110ab585110a358511,
  0xa2d4611062d46110b3da5110abda511,
  0xb3146110a314611073146110b2d4611,
  0xb4146110b3946110ab946110a394611,
  0xa35661107b566110b31661106b16611,
  0xab586110a3586110b3566110ab56611,
  0x9c5ed110b3da6110b3986110b358611,
  0x8394419073144190bad4419062d4419,
  0x6b164190bc144190bb9441909394419,
  0x9b584190bbd64190bb564190bb16419,
  0xbc1e4190bc1c4190bb984190bb58419,
  0x828e5190728e5190628e51905a8e519,
  0x6b0e51907ace51906ace519062ce519,
  0x62d4519083ce5190838e51907b4e519,
  0xbb9451908394519073145190bad4519,
  0xbb565190bb1651906b165190bc14519,
  0xbc1c5190bb985190bb585190bbd6519,
  0x73147190aad47190a2d4719062d4719,
  0xac147190ab94719083947190ab14719,
  0x7b567190ab167190a31671906b16719,
  0x9b587190abd67190a3d67190ab56719,
  0x9c1c7190abda7190ab987190ab58719,
  0x5a906210b518b190ac1e7190ac1c719
]
private def tags0LR_3 : List Nat := [
  0x62d0621082906210729062106290621,
  0x731062106b1062107ad062106ad0621,
  0xbad4621062d46210839062107b50621,
  0xbb1662106b1662109b1462107314621,
  0x9b9862109b586210bbd66210bb56621,
  0xbc1c62109c1c62109bda6210bb98621,
  0x9b14821073148210bad4821062d4821,
  0xbc1482109c148210bb9482109b94821,
  0xbbd68210bb568210bb1682106b16821,
  0xbb9882109b988210bb5882109b58821,
  0x9c1e8210bc1c8210ac1c82109c1c821,
  0x72927290629272905a927290bc1e821,
  0x7ad272906ad2729062d272908292729,
  0xaad4729062d472907b5272906b12729,
  0x83947290b3147290ab147290b2d4729,
  0x6b167290b4147290ac147290b394729,
  0xb3567290ab5672907b567290b316729,
  0xb3987290ab987290b3587290ab58729,
  0xbad4929062d492909c1e7290abda729,
  0x6b169290bc149290839492907314929,
  0x9b589290bbd69290bb569290bb16929,
  0x9bda9290bb9892909b989290bb58929,
  0x5a928310bc1e9290bc1c9290bbda929,
  0x62d2831082928310729283106292831,
  0x731283106b1283107ad283106ad2831,
  0xa2d4831062d48310839283107b52831,
  0x6b168310b3948310b3148310b2d4831,
  0xb35683107b568310b3168310a316831,
  0xb3da8310b3988310b3588310a3d6831,
  0x73149310bad49310aad4931062d4931,
  0x6b169310bc1493109b9493109b14931,
  0xbb569310ab5693107b569310bb16931,
  0x9b989310bb5893109b589310bbd6931,
  0x9c1c9310abda93109bda9310bb98931,
  0x629283905a928390bd16a310bc1c931,
  0x6b1283906ad2839062d283907292839,
  0xa2d4839062d483907b5283907312839,
  0xab148390a314839073148390b2d4839,
  0xb4148390b394839083948390b314839,
  0x7b568390b3168390a31683906b16839,
  0xb3d68390a3d68390b3568390a356839,
  0xabda8390b3988390b3588390ab58839,
  0xaad4939062d49390ac1c8390b3da839,
  0xac149390ab94939083949390ab14939,
  0xab5693907b569390ab1693906b16939,
  0xabda9390ab989390ab589390abd6939,
  0xac56a390ac1e9390ac1c93909c1c939,
  0xbad4941062d49410ac5ed390b45ab39,
  0x9c1494109b949410839494109b14941,
  0xbd169410bbd69410bb1694106b16941,
  0xbb9894109b989410bb5894109b58941,
  0xac96a490bd1ac410bc1c94109c1c941,
  0x61082000590820005108209c9ca49,
  0x638820005b8820005388200069082,
  0x650820006c0820005c08200054082,
  0x4a102000421020003a1020006d082,
  0x6a102000621020005a10200052102,
  0x541020004c1020005b9020004b902,
  0x3b20200065102000649020005c102,
  0x5b202000532020004b20200043202,
  0x63a020005ba020006b20200063202,
  0x6c2020005c202000542020004c202,
  0x4bb020006d2020006520200064a02,
  0x4c30200063b020005bb0200053b02,
  0x6530200064b020006c3020005c302,
  0x64b820005c382000543820004c382,
  0x5190a0003990a0006d40200065382,
  0x5410a0006990a0006190a0005990a,
  0x6d10a0006510a0006c10a0005c10a,
  0x6298a0005a98a0005298a0003a98a,
  0x6398a0005b98a0005398a0006a98a,
  0x6528a0006c28a0005428a0006d18a,
  0x6538a0005c38a0005438a0006d28a,
  0x5b992000539920004b9920006d40a,
  0x5ba120004ba120006d19200063992,
  0x5c212000542120004c21200063a12,
  0x6d2120006521200064a120006c212,
  0x6539200064b920005c3920004c392,
  0x5ba9a00053a9a0004ba9a0006d412,
  0x5439a0004c39a0006d29a00063a9a
]
private def tags0LR_4 : List Nat := [
  0x5bb220006539a00064b9a0005c39a,
  0x5c322000543220004c32200063b22,
  0x6d3220006532200064b220006c322,
  0x64ba20005c3a2000543a20004c3a2,
  0x63b2a0004bb2a0006d422000653a2,
  0x6532a00064b2a0006c32a0004c32a,
  0x5c3aa000543aa0004c3aa0006d32a,
  0x4c3b20006d42a000653aa00064baa,
  0x6d432000653b200064bb20005c3b2,
  0x4d0630004b0630001b0630003e24b,
  0xc02d28b1c02d18b1c01718b1002718b,
  0x240000000c000000041801738b,
  0x9a40000056c0000056400000034,
  0x9fc000009e4000009cc000009b4,
  0xa5400000a4400000a2c00000a1c,
  0xabc00000ab400000a6c00000a5c,
  0xff400000aec00000adc00000ac4,
  0x104c000010340000101400000ffc,
  0x15d000004de0000047d00001054,
  0x31e000000ee
]
private def chunks0LR_0 : List Nat := [
  0xa660029952ea634da98800a655329a541a660029854ca674d698800a614be98d2f0014d2a6540a640029854da654c00054ea9b4fe9a000a9d5369a53300153a97533a600029754ca5f4c297800a994ba97d2f0015329752e,
  0xb5298d3c5aa002a6ad45aab5831ad40000380f306a6a002a5a9c9d33a1535340014c697532a774c400531a5f4ce9d5310014c6a6d4ea734c400533a5f4c69c5310014ce98543a6600298d4ca614de98800a674ba98542,
  0x1262b97c87f0014cea6188126085679880014c297d4ca634d97c87f2d4b7d6f800a994ca9752fa614c4571285beb98b5536000be5839c260e002a6533a6024cc12dfa62002a6d4e5b0b5d8430901e03c002d55a94c69ead6,
  0xa22b029c000a5f4c299d32a99510e706b2bec644289883d078001aaa21444d5d3700152e815035514d800533a60bcd82d2da620029852e0fe3f08bade3060016b53e12860d670ae000b516a82fa6a24c0052fa674caa607f,
  0x5fa07c10031060c3165800a9ab616b9c53cabf17d81fa0200266cd75334000007fa9ab5d6c0635f0b4c95ad24e003cc1acb2d4b78082f9040c117d8303dec08c1000a5f4ce9816a304b98b5000a973fe805015693fc00510,
  0x1085b9668840003f03facf59e0007e07f5bc5a800530a5c3f0b50fc0014ce984008ba688bb1789eb4e800533a609c018af360abc98252da72002a6af85a6b5d6c0635967c17f2d225618c0054d0fe03d69983596b616bafb,
  0x15c608b60002d403d699c210221040800a5d4c9732f92502100054d2d4b55678fc0fe03d699bf384c0d652215ae190082d8040c10188305ec211692de5dcb8d2416c5f4b6c4a0815c22040015a252bcd82a4830cbbd6f000,
  0x25620d64982001534b507f59eb547e532a982116bad801e04032020442450c1b045e2b65740310606fd873025ec5b1692c93de5b971af31fd4a96d96c0003f0b52cfa9ab5c08084040c1018ad8060bd807a212b440175af3,
  0xb21660ff1fe002a5ab556d4095a800a9629451d035940016a9b12bafb8f780098b31d409bf00153aa596a9fec2281213809188bd183000b516ad4e2d4b3c3f96c01cc2008220108085833090cabed6824722ac15752da,
  0x5a8b3cb50105aead80f021108c34e08955eead8002cfa9ab516ad4e2d4458082d701cc248aa2060cad8e0af712abc177a47256c155b000a9c5a967d4d5a8b54082d701cc188b30922a880422ea380bdd2389560abbc95ab6,
  0xa9c2c03a2f7040b5d6800e56cc20c4000a5f4c0b4167a345a00054ba0540c6d9870015356a2d5a9c5a9678105ae03984a2022a4595b0b0252c14c30325e8c18c3986000b547e2d401cc397b02f30cbd1832f03106180054d,
  0x2d55356a2d5a9cb5c073085a6459849155b46207f982001538b52d45aab3c3fd4b9feb680702160c0c817b08440c2432aff5d47003ad033c8bed72a47304c156912b0ea001682c80e8b4c002cd164bcd5b00059f5356aad4,
  0x5ab5356a0fc2d4b5c0702160c0bc192f5612c2032ad322a459788753826096e8fd5ca5acf8afd5fcb4894875000b3ea6ad45ab538b52d701cc2184ad322a4583a9c1042c191006556c609692c93e22c97db0548e6080007f,
  0x4fb28a54abd50e9e65c988001538b52cf5ab5356a0fc5ae0398302f064bd584220304bfcb5ae52024ad7998200153967ad5a9ab507e16a5ae0398302f064bd584b08382b408a9165e23f57296b3e2bf57f129304002a72cf,
  0x10245c8b800a654ba103c823ab7c002d6a7cb7d6b000a5f4ce9954c0de2284fc205f20015aab49babd40054b9ad3855a2c59f8bc0002a653134d7400093b2713bae6001536a52cf5aab516c2d708410c01ce55bc002a5272,
  0x5a9538b52cf0fe4a08b80e610c251001022cb41641c0382c0d81084042bf8c115b5bab957708048eb8582895254bbc4a8005a8b56a716a59e45c07308020459642d00cab49648825fc002a5d03a05326642725fa000b500f,
  0xb516ad4e2d4b3c0730802088032b06304ad96e928000b3d6a2d5a9c1fc4a80e612c208aada0ca61872acd22e0016ad4e2d42556a2cf10203984220612700e0aea10845410aee60c91c1783260ac38951160014ca972d5,
  0x22ab41640821020016787f12a20432916592b496d0835d4ba4f8929000b56a716a12a1fd6a2cf1f8b584080e610041103090ca459681155b445d660ff59abcc948b15ee4a00f02161a210c20975ec9c17a3002d67c57d116,
  0x5a8b56a6acfa945aa998105ae08407201465154ad8009fe2056a14e3c81549e8413a8cf0948005aab500700509a05e2c916000b3c7e07f0ca20872ad25c04a080082000b556a54e59e5a84080e0cac218481022cb4964929,
  0xa3c9c00054ca953fd7ec977562f8604b4a1aa9cf88005aab3c4a87fa94b501080e99ee24368c8679394208158aaf1512186000b3ea6d4e2d55296aad4020b5c07309400804dace520a00d9e1840014caa63ab8d8260b5800,
  0x5c8000b52cf0ca041101155c8b947fac916225d82897000b3c329171cab2572800a65530510a013f3e170800a955327fcc8a883005f4b9a1aa9d66800a614b87e07fa65532a211b1d6b726696b9ae9fccec1374a2a4558a8,
  0x5fc00299d32a981a05ecc94502620eafa0014ce9952e9908a240bdc230bbc002d412a1fc40cff0aa34826ad967c5397700012b4ca970817ab1149112424744574800a662543fd32a5c20652cf59ee8a0694815b2460a3bdc,
  0x482bf0402d929ccf88b4f10a001e2c8f5000205e3c23242c000052fa994cd6a54e59e2069952e5aa19472ac901cc204506f13ef6caa1559474e1771228486ecde4ef91634cbe8002fa3d5ed8f50014ca9741d7824608ccc9,
  0x5ba704424c937e27c3788a5fac01114c83f2a047aca275f2cd205129e285d52cee1ea002a72d45ab4ce97d4ca642543f8819fe5a96789f0de2280702160cc01842200ca3956492b60a91d6e3093801547ab932fa9091dd12,
  0xa6ac01111161260c98717d11e574081155a0b20e08681089007acf123201e260f50014368750f5805f40052fa994ca7f87f1f8b556a54e2d4b3e99b08020c248aac801e24e9a83261c8816801e104b7032ac9200b8058182,
  0x22c1a62cc4c0a09384d4f99e2e4d202181093b8e0aa41a6bde2c2cca5a1a40007f12ab3cb52da00f3e678806412b4677069430e4c348005acb5697d4ca653fea72d4a665a96780f03d321844c96127e4df89f0de2297e9c3,
  0x2d4b5aa52200da6d5c8bab2c0a4d494e5126002a72d55a94bea65320fe25440cff59e5aa99ad6a61324df89f0de2297e9c301f4d5802221260c98701e2fa5ec4795d0aa196643086127e408220502b69788fd29cb759f2b6,
  0xa994ca970952fb324df95d386bf4078550cb321843093f2041102811141bc4fd3503cc011106922a3d5682c867c704e00820d053890884592b652012b30544982adda52bf120ca2126dd61e027929260adaa6236f4034800,
  0xfe2556b081a9c5a96780f0cac211001e60cbc47eadd56cb681783261c04184ac81fe25d692c910625c0054a9c538d490f500025440ad65a8b3c0781e042bb47eaf405e0c98581e00153967ad65aab50b54ff0ff4cc40d2f,
  0x5aa024048005a8b567f8080100016796a00e01c002d45aa014028005a8b5401803000b3cb50020040016a2d50020040054e2d4b3d84010612b204b91512e002a72cf0fe5a84ab0802003d84ada5cab40e09c05d43f4002d4,
  0x5a80700e0005a93fc0d01a000b3c0c819000b500b8170015280b016000b500a815000b3c0a014000b5009012000b3cb5011022000b52cf020040002d45aa0380700059e5a80600c000b516a80b0160016796a014028002d4,
  0x7c0f8002d407a0f4002cf0780f0002cf0760ec002d40720e4002cf0700e0002d406c0d8002cf06a0d4002d49fe0cc1980059e0c81900059e0c4188005a80bc17800a940941280059e0841080059e080100005a80740e800,
  0x5a93fc2a054000b3c29853000b527f8510a2001678500a00016784f09e0016a04d09a0016784c0980016a049092001678480900016a04508a0016784408800167d4a08610c0054a084108002d40821040054a0801000054a,
  0x15283686d0015329786b0d6002a652f0cc198002cf0ca194002cf0c8190002d40c2184002cf0c0180002cf0be17c002cf0bc178002d40b8170002cf0b616c002d40b2164002d40b0160002cf0ae15c002d49fe1542a800,
  0x138002a65321302600054ca6624849000a994cc488910015329988f11e0027f88d11a002a65331142280054ca6622044000a994cc428850015329787d0fa002a652f0f21e40054ca5e1d83b0009fe1cc39800a994bc3786f,
  0x1530670ce001530650ca001528648c9001528640c8001528628c5001530618c3001528600c00015305f0be0015305c0b80013fc598b3001532990ac158002a65321502a00054ca6429853000a994c84f89f0015329909c,
  0xa603d87b0005ac3d07a000a5d4c0798f3000b5a7f8f11e2000408f01e0002975301dc3b8000811da3b40052ea603ac758001023a8750005ac39c73800a5d4c0730e60015306e0dc0013fc6d0da0013fc6c0d80013fc6a0d4,
  0xb5440914226000409132220016a9112200004091021a0016a90d2160004090b2120016a90920e0004090720a0016a905208000409042040016a902202000409011fe0016b0fa1f4002975301f23e4000811f03e00052e,
  0x2624bc0052e25e4b80008125c4ac0008125649c0052ea6449c92800a5d4c892924000204921220014ba991222420004092123e0004091f23a0029753223a4700008123846c0052ea6446c8d0001024688c000a5d4c88c114,
  0x298528004ff2945240008129251c0008128e5180008128c50c0052e286508000812845000052e2804fc0008127e4f80054a27c4f40008127a4f0000812784e40052e2724e0000812704d00052e2684cc000812664c400081,
  0x2c458400530a5e584b00005ac580af800a614bcaf95d000b58ae95c0014c29795c2b0000409582ac000409562aa000409552a6000409532a4000409522a2002971512a00004095029c0027f88129c5340008129a53000081,
  0x2f6002985332f65e8002d69fe5e8bb8005ac5dcbb000a614ccbb174000b58ba1730014c2999732e00016b1702de002985332de5a400530a5e5a4b3800a614bcb3966000b58b31650014c2979652c80016b4ff2c8588002d6,
  0x3366680054a3346640054a332660002d63306540053032a6480054a324644002d632264000530320634002d631a62c002d631662800530314624002d69fe624c08005ac604c0000a614ccc017e0014c29997e2f80016b17c,
  0x5aa6d8da800a946d4da0005aa6d0d98002d46ccd88005aa6c4d68005ac6b4d60005ac6b0d50005ac6a8d4800a606a4d38005ad3fcd39a6000b5a7f9a634a0016b4ff34a688002d6344680002d634067c0053033e66c00530,
  0x3ac7540054a3aa74c0052f3a67480054a3a47400052f3a073c0054a39e7340052f39a7280052f39471c0052f38e70c004ff3867080016a3847040016a3826f4002d537a6ec002d53766e80016a3746e4002d59fe6e4db000,
  0x3f80016a9fc3f6000b51fb3f4000b51fa3f00016a9f83ee000b51f73ea0016a9f53e8000b51f43e40016acff3e47a80052f3d479c0052f3ce790004ff3c8784004ff3c27700052f3b87680052f3b475c0052f3ae7580054a,
  0x4220016acff42283c002d59fe83d070002d4839060005ab3fd0620b0005a905a0a0005a905208000b55042050005a902a03000b5501a020005a9012010005aaa5201400002a52003fe0016a9ff3fc002a51fe3fa002a51fd,
  0x456002a522d45000299a2b44a00299a2844400299a254420027fa22440000b52212d4000b522043e000b521f43c000b521e438000b521c436000b521b4320016aa19430000b521842c0016aa164280016aa14426000b5213,
  0x4ae0029925d4a8002992594a2002a525749c00299254496002992514800029924b47a00299a404760027fa3d4700027fa3b46c00299a3846800299a3646600299a34464002a523346200299a3245e002a523145a00299a2f,
  0x55c002a6ad854e002a6ad75260027faae5240027faa751e002a529351c002a529251a002a528f510002a528e50e002a528d50c002a52884e2002a52874d0002a52864cc0027fa714be002992684ba0027fa664b20029925f,
  0x1fc4ab8a5da0003f895712ba80007f12ae1d728000fe255c32e00001fc4ab825b4002a6d4b700b640054e612b600054e610b5c000fc5ecb54000955e2b50000955dab440007f1f8b81660000fe2556d2c80001fc4aad9,
  0xfe3f1d3b870001fc7e3a670c0003f8fc74ae080007f1f8e91c00000fe3f1d1b0b0001fc7e3a16120003f8fc740c200007f1f8e75818000fe255c83020001fc4ab8f6000003f89571cbdc0007f12ae357b0000fe255c5af1,
  0x7d6e9c000957d0e98000957cce94000957c8e90000957c6e8c000957c4e84000957c0e80000957bce74000957b4e40000957b0e3c000957aae38000957a4e34000957a2e2c000957a0e2800095798e240007f1f8ea03f800,
  0x152e65be300153aa5c7e7c4002a754b8faf800054e8f8f78000fc8363f0000fc834f6c000fc832f68000fc82ef60000fc82af54000fc826f48000fc824f44000fc822f40000fc81ef30000fc818ea0000957da25400095,
  0x152e93c7c00152e9341b00152e81c1a00152e8141900152e7ec1700152e7e41500152e7dc1300152e7d41200152e74c1100152e7440f00152e73c0c00152e733ed00152e6e3eb00152e6dbe800152e6d3e600152e6abe4,
  0x557374f78005ac5a0b40005ac7bcc18005ac60cb60001025b0408005ad4ea6e0005acb3e9cacf000b5a9bcdb000b5a98cda00152ea44d500152ea3ccb0014ba98081a593140054ca654ae59800a994be94c7e00152e9447d,
  0x17ce1d7b8f39d0002a249792e0016b8105b025c7e9155a06f40781e60c0bc1930e4e278974ce700003c0f30606413414cf57aa582730005b0b5cffa00007396718009ef3e1524e20010660d2725ac00249ca281ea3946ab5,
  0x5ba1bcb03161b4355573875ee3d27b8001e83ccbe8f4000ad66780f12e3f40f2d7020b608aad010487c5a2739d05f547d10a71445388d542f291d79f89d2001474975ae800078971fa078082d822ab404121f509290fc3ab,
  0x5fe210e030e67c7843aafc62c23170ae93b85f4e542078846a7d00001e1556b81003c1944b8fd5b0455680825926096e9bd108c181783261c9c67bb3e0eb39d8b0a29ce000078555ae0400f06512e3f56c1155a020964982,
  0x9d73a4002b55b0b5c4b8fd22a03c2a81069aad2754cf51cb40de8849cf28139c9745f3a67d2842fb44147ce700003c2a86f2c0c5a74ce900003c2a8971fab5d0f81e020b608aad0104b7032ac9200b30c12dd60c0c8179bd,
  0x2c2774daafc4733ae52ca0444f708a481144c586d0d555ce1d7b8f49ce0004b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a476149ccfc45344531cb7a207eef8475ceb000f8d42271,
  0x5926096eb060640bcdeaff0e05858b3875ee3687a2ae9d20016baa656b33d0000f0ca25c7e81e020b608aad0104b24a385560c0bc1930e43eb70802cc1606f44212760a91cc12dd5fe701a6ab49d539df1cf545f3a6524fa,
  0x72cb8436c209f60000781e60c0c817ad7020b604b8fd22ab40deaff0aacf8b121f104b7032ac9200b30c12dd61d3ad70ae97aa7713117d7b05927d80062ce1d7b8da1e8aba7580001e1556b81003c1944b8fd5b045568082,
  0x5c21c174b3e3b81d8becfc000b5c082d812e3f48aad037a211532b599e8be73aa49e93aa7ca0001e1940f08259251c2aa1f5b8401661825bac1893b050640bd7f9c061d3a59f1b62c47857e23f9f65e5f091a1d713d65316,
  0x92e9d53b4c99f80015aaa69cea92754cf51c03c328971fa0796b8105b04556808259251c2aca49e93f27dd4492ea0941cc89f60004b8fd5ae87c0781e020b608aad0104b7032ac9200b30c12dd60c0c8179bd5fec386b316,
  0x200b30c12dd61cc59daae10da272104ff00025c7ead743e03c0f0105b0455680825b819564900598d35090db550ed6500c84e524a7e8004e2a10bed1051f3ec002a656b33d474e75493aa7da719f8a10bed1051f39c00544,
  0x45ea91534f4948194412c9304b7452a9628ec390fadc200b305812760a690bc99d7c3060474ea8193313ba244a29997f15b5d26b4fc1dc96a6740000f03cc181902f5ae0416c0971fa455681bd5fecf8db21f104b7032ac9,
  0x20b608aad0104b24a38559cefa08d34804f4026ba96a3aa99524f943eb70802cc304b741902f37abfd874e967c67675ae15d2770bea402c8f60ce8005b0b5c080971fa455681c003c03d8303205e6f57f9e15f81d0b1084,
  0x67ce29749dc3945f46b000548a9a7a4a403cc180786512e3f56b8105b04556808259251c2ace77d0469a402713887d6e1005986096e9bd108674700d61af3a93bcb93f0a09d595b17a88a648d60000798300f0ca25c7ead7,
  0x104b2493b050640bcdeaff108b050b26696128688a295048ee15c5b9806b4d2000a0d4216099d00139df411a13803c328971fa0796b8105b04556808259251d5305543eb70802cc304b758303205e6f57fb0e1acba970870,
  0x10849d82a476146097f89c234d20138d69f733e4aaea9a89dd56870962cf9c5292542accf095da43491259cf50c674ee1a4a212e51da403f0a0a133f99828acb7c551ac0016c2d702025c7e9155a07000f2fc43ec1807865,
  0x1fab608aad0104b24c12dd14aa99524f99cefa0a385524e0c8179bd5fe87c6b47436ccf8381de2c26d61f86d2bae546b00054939df400f0ca25c7e81e5ae0416c1155a02096494754c1558302f064c390fadc200b30581bd,
  0x20b608aad0104b24a3aa60aa87d6e1005986096eb0624ec141902f37abfd872a433a3598b2e10e0cf8db3b51902204e4cc9a93fe3a4fb2f33d174a623b8f60be9641ac0016c2d73fe8026a19d000079832d702003c32897,
  0x12e3f56c1155a0209649825bac181783261c87d6e10059851c2ab165c2359a6ce77d135d5312760a6f57f8843808be7d9a45313ea6b0720de8497e4f576a8e4da89c89c690004cc9e93f4d20009cefa00786512e3f40f2d7,
  0x36c84908b3e99f3a83906f9f6a617e4a48273f91ca784feb92639f84beeae648bd3480000786512e3f40f2d7020b608aad0104b24a38551acd3673d009aea98d24cf92b3513a27753132270d1e4f0690002d702007807865,
  0x9993594c4e9000b616b9ff40067667c955309d13bce1a3d3213c418000b5c0801e01e1944b8fd5b0455680825926096eb0605e0c98721f5b8401661470aac59708d669b39df44d754c2c0de88424ec1523aff380690643b5,
  0x4e89de3a4a09904693322269144813a8f2b72e8011036893fc003e812e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91cc12dd38133e4aa114e89de3a11a5d4b84392ef5f82327e800,
  0x9ae51c2a8d669aa9a8041834836e748c860c0bc1930e37a2103ab3e304b7452be853104e7ecfb9493fe7f2784ff31d2fcc99902f4fc3ab98e001f44fb5b0b5c4b8fd22a03c2a81069a079830655a02096492737a2110fa11,
  0x43eb70802cc1606f44212760a91d851825babfe6bd007d0359a6c183482946d87567d3a4644c79f33aa0616136a84437b958e85747597078ad20bb8266ca358000971fab5d0f80f03c0416c1155a02096e065592401664e7,
  0x940aa93bb0605e0c98721f5b8401660b037a21093b0548e6096eaff3813de7a9613babf11caef144c5a758d56ca001534d492aa654c51e9c29e0d20009ce03c328971fa0796b8105b04556808259251d5305560c0bc1930e
]
private def chunks0LR_1 : List Nat := [
  0x64c390fadc200b30581bd10849d82a47614bfc6b28e51b33e4acd49ca9dd5234d4e9282642aaa88d959f4fa2c41d0b9815110c786b00001e1944b8fd03cb5c082d822ab40412c928e1546b28d54ca3a6a2a469b33e4aa74,
  0x54d3e5524a74bf322a24a005251d0fadc200b327dac199f34956929962a86584180da3204409c5cd155e813235a3ade04c7000c2d750eb8300017bb871e8d940000f0ca25c7e81e5ae0416c1155a02096494754c1558302f,
  0x37a21093b0548e6096eaff380bbd1108a2f28e57e0803c2ab8c24c79e2d95478e00f12c688ae9524a845308f3b7485ec2331e9099e51253b60000781e60c0c817ad7020b604b8fd22ab40deaff0ca209649825ba2015704d,
  0x2f28e60c2fc190220f09a48aa61a6b93e7940015300f1ac1367caa494e97e645443b72924acfb3b6000078d609aa9a7caa494e97e644a09ea079830290ca25c7ead7020b608aad0104b24a385505e0c98721f5b8401660b0,
  0x4447e1414b15432c12153858316e771fb794f9e459214840016b9db54d254fc0105b025c7e9155a06f44222299e9dd5ad4401e35826cf95493d43281e104b24a385560c0bc1930e43eb70802cc16049d82a47614bfce008a,
  0x5ae87c082d822ab40412dc0cab24802cc1606f44212760a91df3c8b242f28001db54c03c6b04d9f2a900f3060521944b8fd5ae0416c1155a02096494705e0c98721f5b8401660b037a21093b0548f5127dccf92b34956a77,
  0x3cc181486512e3f4081155a0209649470aa0bc1930e43eb70802cc1606f44212760a91d851825babfce04fb99eab658cb45428ee582c1794228bca39830bf04e0803c2f41570eb308618c300012e03c0f30605e0c9870fd,
  0x5493d40f3060521944b8fd5ae0416c1155a0209649470aa87c93b050640bcdeaff1087007ac1b92f2611da8e27c10667aad962a86582c17942291caea5f81b4f0b3c84c000eda42992a056bad83f203c6b04d54d3e5524f5,
  0x3c328971fa0796b8105b04556808259251d531825ba87d8312760ab701902f37abfce008a2f28e60c2fc17c201b2aae484001211864be6fcc300098c6fcdf80054d09a7d98692a618001db4853254080f1ac135534f9,
  0x285e499bd984c001534a45052c550cb012e3f56ba1f01e078082d822ab40412dc0cab24802cc9922f65a1f854851d8302f064c38581bd10849d82a4761533d3a2427ca8911b45b7946f0fe2685d27c4379605eee1c79c26,
  0x592401660b037a21093b0548ec29f2bca46d318004b154225c7ead743e03c0f0105b0455680825b8195649005993245ecb454d291411f828ec1893b0537a2101783261d0994720045eeacf886d13830d7cc6c6513a17b919,
  0x1fab5c082d822ab40412c928e1550f92760a0c8179bd5fe700dfa5f9632d14904b543486584261eb25e4c28e4d04f820ccf4e9318452395d4bf0369e16790980009701e0798302f064c387ead743e0416c1155a02096e065,
  0x5a06f4422a694888aa22823f003c3281e104b24a39825ba87d8312760ab701902f5fe700451794728cd214e85f8a39000981011b15724b480d964108f968000078d609aa98c34f151e76e522829f2a927a81e60c0a432897,
  0x98e1bc672fa76131c002d7020b604b8fd22ab40de88445f4e2522823f003c0f30605e0c98721f104b7032ac9200b305812760a91d854c779516d601bc974ba45e9609d131c0008f46cbddf093398e0016b8105b025c7e915,
  0x43eb70802cc16049d82a476152c5492a1a432c29c4b498f33d5aa7498cf956023697516c5ea683f8eae6b8c83492d0004a45052c290ad73f025c7ea1f01e078082d822ab40412dc0cab24802cc37a2110022f51714e92206,
  0xdf31c002d7020b604b8fd22ab40de88445e8014700f03c2090fbab0da2717cc209d0582630005ae0416c0971fa455681bd108a98c34a484c88aa200f1ac13678a8f3b6a08fc4f95493d40f306052194412c928e0bc1930e,
  0x98c2291caf65f82945b9e1887399d59770da272108d600133c4b8fd5ae87c0781e020b608aad0104b7032ac9200b3263cc6a214e2888e042eebe630005ae0400f00f0ca25c7ead822ab40412c9304b758309b16e1a20eaf6,
  0x60a91d851770da2721098600003c328971fa0796b8105b04556808259251d5330605e0c98721f5b8401660b037a21093b0548ec28c12dd5fe7006b04d0533e5524f53b661a524f13f0a0947c26a8888a5a27799ea390022f,
  0x3b6a3917cfb30d291dab2e444430224ea4ee7c8ad9db00025c7ead743e03c0f0105b0455680825b8195649005993520c0c83b60000781e60c0c817ad7020b604b8fd22ab40deaff2c4c390f8825b8195649005982c042127,
  0x53147a7f2782b60016b8105b025c7e9155a06f4422773e456cad800a88b616b81012e3f48aad038007807b060640bcdeaff0ca209649825ba358a6aae8fcbf06d14e23e51d5305543e49d82adc1085e51ccf933a1346931f,
  0x20b608aad0104b246b14e60c47d0fadc200b3093a8e40135cad8c81393a63a10c2b60016b8105b025c7e9155a06f4422a6a893ee5222201e1940f082592358a728ea0135d001825ba535570da0aa87ddab2e218110adcea,
  0x20b604b8fd22ab40de88454c56e4aa2299e9dcedd4401e0798303205ebfc328825926096e8d629aaba3f14e43eb70802cc61c1b46408813869272cd482a31d3c2e6853384e1c4149896a3fc260015100786512e3f40f2d7,
  0x5b025c7e9155a003c0f30605e0c9874b48ab318da4b4000b5c082d812e3f48aad037a2110f81e60c03c3288259249d82a473f040dee4c7000b5c082d812e3f48aad037a03c0f3060650a6209c398c0012625a8ff2d0002d7,
  0x2e60558f1772c5399e917c2cd0965a00012e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91d2625a9032253a4e6000b5c082d812e3f48aad037a03c0f306064f4a2096698c0016b810,
  0x1b4c181902f37abfe3f21f5b84016630e9684f9752e11a432e7aaf10de3da1eb822bb2d0004e54f13856b8105b025c7e9155a06f4422224ee03c2a81e60c0bc1930e43e2096e065592401660b024ec1523b0a5feb9a63cb4,
  0x3c2096494e60c47ca382f064c390fadc200b305812760a91cc12dd5ff0566ba8d9a8a925a11a5d4b84692ef9ea7e14106f5fcbe9c51581272d00028d9a92553c4e199f5116b81003c03c328971fab608aad0104b24c12dd,
  0x54939c0009701e0798302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548ec28c12dd23409d754551a4056694e60010996b8105b025c7e9155a06f4422a62b7255114cf4ee76ea20d629aab807865,
  0x24e6f44202f064c3aa21db2b733e4aa7744509a5a1a451a7fddab2e3e5398b5a829cf061752702b60000786512e3f40f2d7020b608aad0104b24a3aa660c0bc1930e43eb70802cc1606f44212760a91cc12dd5c234977cf9,
  0x1fa0796b8105b0455680820ca87d973ab9c69c0000971fab5d0f80f03c0416c1155a02096e0655924016628d3fe321d59db000b5c0801e01e1944b8fd5b0455680825926096e8d629aab86d14e28ea982aa1f5b840166306,
  0x12e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91d851825d49c07613e616582133f93025bd8f45502b098002d7020b604b8fd22ab40de80f03cc18191b49c70f59502984c00007897,
  0x12e3f48aad037a03c0f3060650f5ba8299ce0000781e60c0c817ad7020b604b8fd22ab40deaff1080511242190a70814b1f6d65827300001e0798303205eb5c082d812e3f48aad037abfc42455449086279b6968000edce5,
  0x5b1320fca8112e3f50f80f03c0408aad0104b7032ac9200b305e9db9cb256679bf60c0c8179bd5fe6096ec7e61c2c04212760a91d854260da22463c9830d2d271ce685270a7396063e0a5e847f1d6465eccb4000b5c082d8,
  0x54cc385808424ec1523ccf92a9d26a2a47da8e65a06f5c3225122fe2b824dc543d23446e4c4b40013f65a4b4000079834e65d44688dc989fa0016b81003c03c328971fab608aad0104b24c12dd60c2704f4989cc00264ad7,
  0x5bac18938d629a47ca72ae1b456cdfa5f991324fca8117a76e5a28e400fa26ba709d2270864741ac00264ad75b1320fca8112e3f50f80f03c0408aad0104b7032ac9200b305e9db37e7018303205e6f57f9825bb1f97e147,
  0x9922f540a0051c7e5d5bde1101b57cb0605e0c9871278d8464c31db3e328e4a28a51f4482205537abfe6bc749d26d90690c75ecf0a98eb706470774102b60000785512e3f56ba1f03c0416c1155a02096e06559240166182,
  0x1fa87c0781e020b608aad0104b7032ac9200b318312705e0c9874c89927e5408bd3e2f79d5c6c1101b48caf92b6ab2583af56443a5fb8328430dc215b00035a710971fab5d0f80f03c0416c1155a02096e065592401664c8,
  0x3c03c328825926096e8da1ad28e4a28a51f4490028e9c41558302f064c390fadc200b305812760a91d8516b8d81b4640c218e6184c1145f2ebc873835c03b8a422263f3408b27000035a51c94514a3e892d7400a3a71097,
  0x104b24a71c060c0c8179bd5fe6096ec7e5f92514505561c87d6e1005982c04212760a91d85270968a90a42399549cd413e5440d365245900e9c0002b59569d540cea954a965a0005ae0416c0971fa455681bd10856ea222f,
  0x130451c191c1dd04138000a8825c0781e60c0bc1930e1fab5d0f8105b0455680825b8195649005982c0de88424ec1523b0a5fe7a8d6c4f2ee881f995d1d7071e011497e0006b25f946ab00786512e3f40f2d7020b608aad0,
  0x9fe0016b81003c03c328971fab608aad0104b24c12dd1b43592fc9408928d0028e9c41558302f064c390fadc200b30581bd10849d82a47614bfcadd4445f2fd384d765d1d0368c8184618db2f99d30848622067912c75934,
  0x60c03c328971fa0416c1155a02096492760a6f44202f064c3a7fa2245532636249a06002524b2538a2148d22a040016ba1f03cc180786512e3f4082d822ab40412c924ec141783261d12d24c929925211c898228e0dec934,
  0x5ae0404b8fd22ab40e001e01ec181902f37abfc328825926096ec7e5f83686b4e24bf25251a8aa041114705543eb70802cc108c39f44d765c8bc368c8184be674d033f06b6644aa444a920e4ab493434002d7400a390f81e,
  0x998ebc3694821cbe5c19f1000b5d0028e12e3f50f80f03c0416c1155a02096e065592401661825bac18939bd10951117c4b2d64504c06d190309d7af921d3fdc1ccc2913fc004a35592a9524b4960ac94f4c3a1c001382d8,
  0x12e3f56c1155a0209649825bac181902f37abfc421c08fcbf13850d559438fc2823e288a7fa700000798300f0ca25c7ead7020b608aad0104b2493a8e40087e362dc200b30de88405e0c9873de9928bc5ea4923276cf8bab,
  0x3e2514002d7020b604b8fd22ab40de88451d25d17cb003cc1807865104b2493a0043f1b16e1005986096e96b228260368c8184be5d790e706520a2ccc708ac461d2328a0006b4e24bf25251a8aa04a3e892d702007807865,
  0x8d86f4421457d08be6ba8fa24b70802cc304b741783261c7c4b59141301b4640c25f33a5d7a0d21d1d1c1a49291248f88001ad38a4a4a35154094128fa2456cf89f100035a71494946a2a8128fa24ab287282960ac8a295b,
  0x28afa117cd74e0ab8a68440aab70802cc304b741902f5fec38b59141301b4640c25f33a5c191c1dc52255a4930d0423a0eb36ccf13800003cc180786512e3f56b8105b04556808259249d4720043e35a71494946a2a81282,
  0xa04b5d000971fa87c0781e020b608aad0104b7032ac9200b318312705e0c9872828d89c26495b17a924edce92b60006b25f94603c328971fa0796b8105b0455680825927c4a9b0624ea390021f9c5251455025051b0de884,
  0x4e06d9ef0001ad388078555ae87c0f3060ca25c7e8105b04556808259249d82adc0da575c8958302d78771792c0f055880003cc180786512e3f56b8105b04556808259249e1fb753bc9c00028e4be5166b8d69c525251a8a,
  0x22ab40412dc0cab24802cc1606f44212760a91d851825ba515f44d745e56e644aa444a955244b9e32ac8a09822cac5ef2ca492cba748c82b60016ba0051c0798300f0ca25c7e8105b04556808259249c1902f37abfd0fc74,
  0x5986096eb0624e0c8179bd5fe2118725f9472502228aa0456cf51ad3f13225550ea88889524d78e88be55aca65c1b46441c9d2924ad8001ad3892fc94946a2a8100f088a3d6ba0051c1544b81e60c0bc1930e1fa87c082d8,
  0x51c0798300f0ca25c7e8105b04556808259249c1783261c87cfc4aaa1d2d661aa49aeb0133217510a7a55cb79d29f53f9f3a331d13221d4c71e9588005ae801470d69c403c2a8971fa87c0f0105b0455680825b819564900,
  0x12e3f48aad037a2111154445f12c4c28e9ae87c0781e104b7032ac9200b318312705e0c9874aa96b30d522c04cc3810ba889572de74a7d4fe9268cc74420391d721000056c6b4a351f2b5491bfa893ee894e29294096ba00,
  0x1e1540f065104b24c12dd60c49c1902f5fe7010fca3928a3c2250293f44a56a22524ac4a2c4b9ae4504c2105047c4b59db93454c368c29d231dc2af929a4a49e3835f8cf08e0ee20f40cdb1627ea514001bf5ae800082d8,
  0x1913a50903205e6f57f9b60db0fcb68d69c4212a222f5f26191144b2306096e89b9f61554797d93f44a5b8be41a54d5e2bd758e0e700051dc111383643e2000ad9bfa893ed6b8105b025c7e9155a06f44222f400a386b4e2,
  0x5ae0416c1155a020964b06064b00aa4f2706a948e0ee7aa9c0001bfa8825d6c17da252b65b8be41aa49072c0a14eb862a10000b5d0028e03cc180786512e3f4082d822ab40412c924e87e3a4d75b84016615b37e5154196b,
  0x2d626c8c06d190be67490c4247c50820b4e0ebc600bea207c4002d7020b604b8fd22ab40de88445e6186b00f0aa87c0f3060ca2096492760ab729c0be7589c279aa4290d35c18072673a1ec9794e00027100f0ca25c7e81e,
  0xa88c408e0ee635040ac0eb7809c0001bfa893ee524b2994a894e288503306912924200016ba0051c0798300f0ca25c7e8105b04556808259249d0fc749ae514ad9bfa893ecde88445e35a712dc200b30c12dd4449dd41c4b,
  0x1fab5d0f8105b0455680825b8195649005982c0de88424ec1523b0a304b74bc81770cf567ccf11b44795228f55d3a279365a22381c28005ae87c0f30601e1944b8fd020b608aad0104b2493b0537a2111d0078a6ac4002f9,
  0x5a06f44215b37f51117a1f01e078413060cab2493a0051c515082832d61b57ca22896460c12dd1372681e2779f67c4a71864e0ac5c2c5300b3e678aa4290a3decaf69e4368602ae7064d4f88001ac25c0781e60c0bc1930e,
  0x43e0798300f0ca2096492760b1b225a7650735e524caa04a693f27d44e8e952c5fa3f19253a02404000a2ad7020b604b8fd22ab40de8842b66fea222f40035a7101e60c8411144b3e2928f88001ad3896b8105b025c7e915,
  0x2300912516b0da619382b158f3e653aa42d6000028178a6b1c004c1980a21635244fc001494c1980b1d6352444e002524b2544a7144521a44a49080003e2514ad9bfa893ed6b8105b025c7e9155a06f44222f400a386b4e2,
  0x24ec1523b0a304b74028178bf1382211c644f646393c55c7c4001451ad388ad9bfa893ed082835ae0416c0971fa455681bd10888917a0051c03c0f30605e0c98721f104b7032ac9200b305812760a91d851825ba7c50109b,
  0x45e808f8a703e20004b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a47614bfcbb962842808002d7400a384b80f03cc181783261c3f50f8105b0455680825b8195649005982c0de884,
  0x2bae140028e01e25c7e81e5ae0416c1155a0208329f16441b5ef0005ae8014701e60c03c328971fa0416c1155a02096492743e99a5728850ca7a582ab9af1d14b2bc42504a8ca7870a0016b8105b025c7e9155a06f442544,
  0x2067cc2244f7bc5dc4d0667e7070aebde000b5cfc0105b025c7e9155a06f442222a888bd004e201e0798302f064c390f8825b8195649005982c093b0548ec2952aa49e93e67538592534c819f308913def177134199f9c1c,
  0x60c0bc1930e1fa87c082d822ab40412dc0cab24802cc1606f44212760a91d8510398ed100bc3f000b5c082d812e3f48aad037a212a222f40003c0f30605e0c98721f104b7032ac9200b305812760a91d854f49d499a494d3,
  0x37a21093b0548ec28c12dd00a05e2745f1401117b0da16eab99113c0da301e23652c11e80009701e0798302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548ec29ee34402f190002d73f025c0781e,
  0x37f5127da102d67e0a2a77506a3a4d00f078e16504a7020b604b8fd22ab40de8844448bc2a86503c20964bde29119095c7a69b3de7d3de000b5d0028e12e03c0f30605e0c9870fd43e0416c1155a02096e065592401660b0,
  0x2bae55ab00012e3f56ba1f01e078082d822ab40412dc0cab24802cc6443206035673c634c817d6ac000078555ae0400f06512e3f56c1155a0209649825ba6f44230605e0c98734d62c2dc3ab1a67c5823d0005ae35a7115b,
  0x51edc43332263830c62d221400004b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a47614bfce041c39a75219b71038dc4002d7020b604b8fd22ab40de884a888bd0028e6ac19a0e06d,
  0x37a2110f81e60c03c3288259249d82bde47435a7115b37f5127da102d67e0a2a77506a3a4d03c70b28253a7e44e88917a005b84016602f064c38a443f8c84ac731148fe2823d0070920a22f8446ac580cfb5c5412c160512,
  0x5072693b8105b025c7e9155a06f44222245e0798302f064c390f8825b8195649005982c093b0548ec28c12dd70b29e503de4742825090398e4707748190a26cbb9f182057450000925285334a1000b5c082d812e3f48aad0,
  0x64c397088a8fee140009701e0798302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548f29e504642383ba40a34114e1a7a2c01c12ddc39a23e20016b8d69c456cdfd449f6840b59f828a03c1e28e,
  0x54b280f8ca1206688002d70200780786512e3f56c1155a0209649825bac181783261c87d6e100598b2a7a4ea4c4bd88e0ee7b0e18d14b796ab00d100012e3f56ba1f01e078082d822ab40412dc0cab24802cc304b758302f,
  0x140b288fa4a70a6895214894f2821faf662d1911d00709239a3fc5f050111ab16033ed71504b058144947b710ccc898e0c318b488500005ae0400f00f0ca25c7ead822ab40412c9304b758302f064c390fadc200b31651a2,
  0xaa1944b8fd03cb5c082d822ab40412c965cc50a7145000b5d0028e1ad3880785512e3f50f81e020b608aad0104b7032ac9200b30c12dd60c49d829bd1080bc1930e2b66fea222f9f6515082224eea0e4d16b0787e113a7e,
  0x16049d82a476147e1413ab17a2d264cab444a90a434d22cac6788b400035a714a3928a2a810a003cc196b81001e1944b8fd5b0455680825926096e89e400a390fadc200b32872ac3f0a0a583ab5642f655cc454056c0000f,
  0x10849d82a47614eac8b09a16ad226611c1dc999ec4832f45ac002d7020b604b8fd22ab40de88451c56df422f03c03c328825926096e8d692811050306236278a28da55c536714a351540947a000aa0bc1930e43eb70802cc,
  0xca209649825baa38a28da55c5368917d0aa87d6e100598c181916b00440d910b50cd3319c2663952b9442863a142624a9249748cb58005ae8014709701e0798302f064c387ea1f020b608aad0104b7032ac9200b30581bd
]
private def chunks0LR_2 : List Nat := [
  0x94725147a53088a288d89ea05448a28da55c534adbe89ae8bc5a4c895488952aa49e32acb59324fa9fcd14cc16ac3c0111669041e29ba91142d00026695ca214351934400278ad7020b604b8fd22ab40de8849908880f00f,
  0xa30b14f88005ae0400f00f0ca25c7ead822ab40412c9304b74a2b2216e5ac0051296f2d56015b0002816ba0051c35a7100f0aa25c0f30605e0c9870fd43e0416c1155a02096e065592401660b037a21093b0548ec28c12dd,
  0x51e7c55214894f190958e6228b2a3d00502f17dab00012e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91cc12dd5c222a40aca000a3a79cd34cd2ba5028654aa7a754b055735d5e1a2,
  0x592401661825bac181783261cb844506f83ad700000f51c2d05025f37f5104e11a1ad38a7da10078a0cb58445ae0416c0971fa455681bd1088893ba2f4000798302f064c390f8825b8195649005982c093b0548ec291395b,
  0x22ab40de88416897cdfd449f6841113565062804e21f400a380781e1047e1d586860c195649825ba26dae0b72348bc93b050640bd7f9c0290e20a692b55cf663f2395f8dc4000971fab5d0f80f03c0416c1155a02096e065,
  0x20b608aad0104b7032ac9200b30581bd10849d82a476146097f9c051c800500b44be6fea222f9f62708d210078a0d1116b088d58fc3ab17a1a1b8cd395009963b6f2c06d5acc011cc575e00a000035a712d7020b604b8fd,
  0x97cdfa7799f36552a785012828f51d572aee894f351ed580025f12e3f56ba1f01e078082d822ab40412dc0cab24802cc1693296d0bd2d60012f9bf4ef3653c2804f94745a0001ad3884b80f03cc181783261c3f56ba1f,
  0x93640d1d2a5902b288e3881b42dd571db60734e66170252f857e08e6de0012f8a01ad3884b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a472d6d5a654955b48e95289a7b92048e359,
  0x3f28e9529db12734e660414e4c519e0a53c2bf0473e5912471ac80001e1944b8fd03cb5c082d822ab40412c96b24c52f9bf22839895d4414035a7130605e0c98721f5b8401660b037a21093b0548e6096eaff380d5a65495,
  0x6065c1e206f2c0e21c900736ad364fa8f3213c9cf0d52d60012f9bf14035a7100f0aa25c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91cc12dd5fe701ac92b1cc4c5b78b49952564d8bd,
  0x9952551d3dc2563988a131206b29c40b7126c0cb83c42c06d5c936f00097cdfd4414035a7100f0aa25c7ead743e078082d822ab40412dc0cab24802cc60c49d8283205e6f57f8841685ae654959364ac7313117a7e51d093,
  0x5004ac73114a3d4768a2ca9029687121a572aed4e2548f5430242a09831ec24a1d66f2104916b000d655225f01e1944b8fd03cb5c082d822ab40412c92905ae539bfa882806b4e237a2110fb0624ec15239825ba0c817aff,
  0x9034323d25a4a8a80244c18f61250eb37908248240004be6fc500d69c425c0781e60c0bc1930e1fab5d0f8105b0455680825b8195649005982c0de88424ec1523b59548520b5ca7940dbd3b83c50733e6cc6444e8e93c29a,
  0x1cc451d425400097cdf8a01ad3884b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a474ee0f141b5699f36513aa42908e93c29a50129e50464a3d4768a12b1cc4507121a572aed4e2ca,
  0x97cdfd441d6468500d69c425c0781e60c0bc1930e1fab5d0f8105b0455680825b8195649005982c0de88424ec1523b0a5fe1224aa3a54b29d2a3dc2383ba40a4a8205dcb14898466d6283f24226d2203370015107591a,
  0x644ab86d31e2c5100484f251eab65c09000025c0781e60c0bc1930e1fab5d0f8105b0455680825b8195649005982c0de88424ec1523b0a3f89a1d645696e2404800001e1944b8fd03cb5c082d822ab40412c927c10591359,
  0x4be6fc5016b66e2d2a20eb12e3f56ba1f01e078082d822ab40412dc0cab24802cc9942f5819585027e4edc9554a6f44230624ec151d0324a926c8d0d69c4154c12dd05ebfc1224a6b334ca43c10de581880078026d271904,
  0xa882806b4e212e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91d8516b2343ad9b8b49952564da5417aa04fca3a60676cac0906b90dcda44b8d8ea40a93e00f34d8e9482c0f0448000,
  0x5a01b57c81e60c03db79581cd0701224a4e0619b880001e079830326340f0123a86de0012f9bfa882404e0d69c42216b8105b025c7e9155a01b57c8a001e079830321dc58213bc42b01999b8b44a8ea1880242d60012f9bf,
  0x786d495cca94ed20fcce3896dc40025f37eb5c082d812e3f48aad01201b6a209c110e14500d69c45adb896b000b5c0801e01e1944b8fd5b0455680825926096eb060cc26e0e38500097cdfd441382216b8105b025c7e915,
  0xda35a710072d63ad3847f6e2470b03c42d60012f9bf5ae0416c0971fa4556806da882704438503cc1807918048929381864e00012f9bf70abe40785503cc181902f5ae0416c0971fa455681bd5ff0723f958238c69e23d9,
  0x22ab40de88443e0798300f0ca2096492760a8e92f9bf1201b6a209c110e146b4e25f291e0e47f2b0471c91b2090f726510309000152ad7020b604b8fd22ab40de88443e0798300f0ca2096492760a8e92f9bfa882404409c,
  0x1d738cdb10c6781200025f37f5104401e60c928c31185ae0416c0971fa4556806d138e14de88443e03c3288259249d82a47064f65ee0eb168f46651f98a69c2790c03f8eb1b880051eab65c2700005ad52ad7020b604b8fd,
  0x2d6120771606e309de21581d6cddd40b4090000b5aa55ae0416c0971fa455681bd10887c0f30601e194412c924ec151d25f37f5104809c1ad3884406d5f2b70802cc1902802a83205ebfc2424a30cdc48e148821139faccc,
  0x2f2581a694d23e5295738e8fc3683b42a5ee1a1709db87b2267286d2ee1058f090000280244cf92a9dc240004be6fea209013835a710885ae0416c0971fa4556806d5f22810f81e60c03c3288259249d829bd1080c91d2a5,
  0x9c4154c12dd120f404f91c616d346114a5ee2400000f03c25d8302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548ec28240d6946a3c504cf55b3c64acaa3f0459412742fb25271055304b757f8ee,
  0x10849d82a476143d64b97351a6666a364290809a691f404000ae95f1ea5ac0000f03c25d8302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548ec28240d6946a3c504cf55b3c64acaa3f04593a494,
  0x5b025c7e9155a06f57f96b1412546b4aa50533d3a4a355aa3cbec949c4194412c9304b750117031abe5c38c214d061ec11c4040000781e60c0c817ad7020b604b8fd22ab40deaff2d62802ab0e43e2096e065592401660b0,
  0x14c808000d609128d478a099eab678c959293884b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a47614bfe551f85044584816b4043b8b038a1d64fa4b89000003c0f3060640bd6b810,
  0x7d08099b8ee2c0dc4e538e5d24d04faea1200016b8105b025c7e9155a06f40781e60c0c9c543d26827d7bb8e0ecdc4003d061627d9b80001e0798303205eb5c082d812e3f48aad037abfcb58eb2e06357caea2383b9ec387,
  0x5e6f57fb0e1dc5e4b02ea714b8574afe2c81d8e55448f86fe644c9336338ae0bd73e808000d609128c504cf55aad54797d9293884b8fd5ae87c0781e020b608aad0104b7032ac9200b30deb0605e0c987090549351468c8,
  0x9c403c328971fa0796b8105b0455680825926f5830327b05922286f616ba8c69487d135146b850003582449403cc196b81001e1944b8fd5b0455680825926096e89013c46e518a099eab54797d9c487d6e10059849d82832,
  0x37abfd898078b26c8fc9f899332a4ed4451a7fca2b951b45acb82ae780405010001ac12251a8f2fb250504e25ae0400f00f0ca25c7ead822ab40412c9304b75834cf55a2412991b13c809c289f238ba84800014133d5a8d6,
  0x9c61041383f1eb395334ee70ae54039b569e529a6b8867c1d43a80001e0798303205eb5c082d812e3f48aad037abfcb59707b2f10dac593647e60e4c9228e14002d70200780786512e3f56c1155a0209649825bac181902f,
  0x4040025549401e1544b8fd5ae87c0f0105b0455680825b8195649005986096e9c037a1d4368c89ca10463aae29ad2003c593647e4fc44a0ea002554a351f2500785503cc181902f5ae0416c0971fa455681bd5fe21187202,
  0x69e9983a80012e3f56ba1f01e078082d822ab40412dc0cab24802cc304b74644e527831d573de000ca98e8da1d6ab87a93c73e0004b8fd5ae87c0781e020b608aad0104b7032ac9200b322c9f93f13264ed443fe32075b95,
  0x946282710971fab5d0f80f03c0416c1155a02096e065592401662ad9b2a694a2bfa3d4747121a4f89ea4ea8d3fe321dba020012aa4a4a301e1556b81003c1944b8fd5b0455680825926096e87526880803bde73e1041fce5,
  0x358244a351e80a89266120a96552d7020b604b8fd22ab40de88443e0798300f0ca2096492760a8e8be8a09c4b70802cc304b741783261d326559480eab8437bca5fc5e8479b20d0560edb08504e7c000d609024152caa,
  0x1e0798302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548ec297f869a88561128935f2f108d8690003582409054b2a84b8fd5ae87c0781e020b608aad0104b7032ac9200b31cf8bd3f2a04edb9f,
  0x3f316407b060640bc080971fa455681bd5ff28d47a1f104b7032ac9200b305ea8175f3b8da97d9286096eb0e0eab85e52fe0d3004000971fab5d0f80f03c0416c1155a02096e065592401662c01c085dd7baf0001bcbe897,
  0x29041e662ae4e51f86d2fc8548f245a629125dd1fb1e828cb8cca3c0005f44b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a475fe5e91e2419132dd312492b90351e00003d2a96bad8,
  0x5fcbe834baf7941d40000f1ac1224a0a073f39420ca351e80a8909054b2a96b8105b025c7e9155a06f44221f03cc183288259249d82a3a9c41541783261cb70802cc16091d851825babfce00bd3f2a062cbaf9dc6d60091c,
  0x9ca1d45e9f95030051e3af8b231e772ae20e1d40039f1ac12251a8f405448482a5954b5c082d812e3f48aad037a2110f81e60c03c3288259249d82a3a2fb250504e25b8401661825ba0bc1930e957274a41f85041d57086f,
  0x5986096e82f064c39a4313294b85f3afe0d21a4002d7020b604b8fd22ab4036bde6768f0000d609128d47a02a2424152caa5ae0416c0971fa455681bd10887c0f30601e194412c924ec151d4941413896e1005986096eb9f,
  0x10887c0f3060ca2096492760a91d6e1005986096e8bd3f2a05d7c593b601e728414781a48d93427c4f1f3c97756ab9129b41b4be595069000a3c078555ae0416c0971fa455681bd10887c0f3060ca2096492760a91d6e100,
  0x5fec3820a3c626ced709b42d6bf8d90682b0e451e00001e1042aad7020078328971fab608aad0104b24c12dd60c0c8179bd5fe4f89e0eb55c3699731e29c5899f23c0012aa51a8f2fb250078555ae0416c0971fa455681bd,
  0x1cc450fc3ee7560016b8105b025c7e9155a06c834158722e7c0000f0aab5c0801e0ca25c7ead822ab40412c9304b75a414529a369572fa0015104b8fd5ae87c0781e020b608aad0104b7032ac9200b30c12dd60c0c8179bd,
  0x640bcdeaff3647e2153c199420080aae478002a24aa946a3e4a00f0aa0798303205eb5c082d812e3f48aad037abfd1e4e551a7fd334ee756be81383f70ad3dcf94a854cf8f083f0015100781e60c0c96b91b1d6e7de0a54,
  0x90000500d69c4b5d0f81e60c03c328971fa0416c1155a02096492760a6f44204894725147890474a9655202a241d4771600d3326a223c8b201c1f86d7bc221e203f000b5c0801e01e1944b8fd5b0455680825926096eb06,
  0x640bd6b8105b025c7e9155a06f57f884104888b4893606f10b80690000fc500d612e3f56ba1f01e078082d822ab40412dc0cab24802cc60c49d8283205e6f57f8849932aea222210a5a4a449593a8e8643032d63acb83c4,
  0xcab24802cc1606f44212760a91d850140252e25bac21200003a9bfa881a43a80012e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91d852ff0245bd910936325d5e207500003c0f306,
  0x60c03c3288259249d82a475b8401661825ba0c817aff3812a85e9f950276e728900ea1b5ef0c7788ab84414d252f997e272446f943a80001e76e728410ead643a80012e03c0f30605e0c9870fd5ae87c082d822ab40412dc,
  0x24ec1523b0a304bfcb78937f601dbab6b38488c0003f14025c7ead743e03c0f0105b0455680825b819564900598c1893b0537a21152aa492b3511122a9902f4fc9db40400251a8f928b5c082d812e3f48aad037a2110f81e,
  0x51e121014aa5028f007c9414087c0f0825b8195649005982f4fc9db9ca104484e20aac1893b0547488c3a8ee0ea000dfcb7444b0a5c23c00025c0781e60c0bc1930e1fab5d0f8105b0455680825b8195649005982c0de884,
  0x9280fc504e212e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91d852ff09080a550bd3f2a04eda3c2de24c3accf9a8ab4a437171446c240005ae0416c0971fa455681bd1080fc6b4a3,
  0x2e0ea62e9ea0900006b4e209058037ca351e0fc5009701e0798302f064c387ead743e0416c1155a02096e065592401660b037a21093b0548ec28c12029542f4fca811208f0b7b1a7f601c02ccf9e2ab43a8001ad28d4797d,
  0x8ce1d40019031a5f448000738b68758750000fc500d69c425c0781e60c0bc1930e1fab5d0f8105b0455680825b8195649005982c0de88424ec1523b0a0901bcb0075993511110852d332a4ac9d0248811d1ff190c69ce007,
  0xb5c082d812e3f48aad00da2704442030c0012fc9b37f5104b80f03cc181783261c3f56ba1f020b608aad0104b7032ac9200b30581bd10849d82a476141d46009c110e78483a849461a083d12389c1c18f32fb444bda17,
  0x5ae0416c0971fa455681f9207280ed86d180270442f926a1d5cf007120dbc3a800138b5c082d812e3f48aad00da2217c81e01e194412c9304b758303205e6f57f8ee2c0e0de21337bc5f617135100ab89a800606b68759db,
  0x73c3827994869ac586ab59000a3d1e23c00003c0f30606425c4e202750e784834f00097e4dc9537f5116b8105b025c7e9155a076c3689c110be50113573ce48480076de88c000be1805f68828f4040012fc9b92b328dfd44,
  0x22ab40deaff10421449d441dc581e2069110dbc000a05ae0416c0971fa455681bd1080fc2425f37e88a4aaa51ac03c3281e104b26710852d287d8312760a8e83aa232628f27911825726ea20555b84016639200ed3dce090,
  0x1e078082d822ab40412dc0cab24802cc304b758312760a6f44202f064c386b4e21400fc2425f37f511110852d32551d2a50ea88c98a544793c9d7cf36de521acae10de6183483f0005a56b80f03cc181902f020b604b8fd,
  0x834b5d6c41942425c0781e60c0bc1930e1fa87c081155a02096e065592401660b037a21093b0548ec28c146680c5dc3a80092b0660d2b47c95123e3e85294d146cd9965275552d69401a4004aa956b582400012e3f56ba1f,
  0x6b20001fd365aeb604b80f1fa078081155a02090fadc0cab24802cc30f06a0ca1256828272cce5353866ca985553ce892854780016b8105b025c7e9155a01b4443de78888c0016b2e03ade20d600087d469ff190ed450000,
  0x82333a554a05074d91e4d782a9a14a4b09b2a895550ca24a8142cf34780016bad812e03c7e81e0204556808243eb7032ac9200b301f987835065092b414139608cce92b2756b4a04790554a4d95552c9515345614869128c,
  0xa24a15b7c976441b44e088180f7863b8a5f2ab8b03656e2001344b0520a8285b6f000d641fc118330695a23c4e93654d29482a8f0003595aeb604b80f1fa078081155a02090fadc0cab24802cc07e61e0d419424ad0504e5,
  0x139044369bd1088bd7ccce304b758312760a31d5713c6ca5e4b03c470a0001fc1199cb5d6c09701e3f40f01022ab404121f5b81956490059861e0d419424ad0501825ba6f6728416b28f267cd44e8522554a0078a0e9b2aa,
  0x1e1944b8fd03cb5c082d822ab40412c92906096ea1f60c49d82adc0640bcdeaff3805e51cb655f8ab84039c00003c328971fa0796b8105b0455680825920fe9b2719e85210fadc200b30c3c19834ad147212400ed4603e8,
  0x5ae80147065020b608aad0104b2493a1f424fa16e10059861dda89c8e84820886d37a21117af999c1105830548ec297fcaa940a0e9b2711813d0a42f65eee164d39c73ef840d224678f70e1118838e1400133269445cf800,
  0x2deeac0003f83403c0f30605e0c9870971fb0655a2d7400a38328105b04556808259249d0fa127d0b70802cc30eed44e474241044369bd1088bd7c8a070ab593a4925ec521c280007f0680781e60c0bc1930e12e3f60cab4,
  0xb5c082d812e3f48aad037a2110f81e60c03c3288259249d82b7170a8e81fc19834ad10028e424fa16e10059861dda89c8e904436a2f5f22801783261c2c123b0a5fe4707714830d1382449200e6d41e2d6492c6a53c7f,
  0x5b04556808259249d0fa127d0b70802cc30eed44e47405e0c9870b037a21182a47614926364c7206889a21bf00e882333af0010660d2b451cfa04e0655921224903c506b5924ca08d94d9388c02073ce893830b254d93048,
  0x5982c0de88424ec1523b0a4446fd102793e889a34a26000b5c082d812e3f48aad037a2110f81e60c03c3288259249d82a470640bd7fbdc706889cf9bf6706b5f2800954a0c0783c8330695a2d7400a380f3060ca25c7e810,
  0x5b04556808259249d0fa127d0b70802cc30eed44e4742401b4de88445e2c182a476146096eaff8d889a0e48435b242600c7470ab9f093c4700020d2d75b10650909701e0798302f064c387ea1f020455680825b819564900,
  0x1fa0416c1155a02096492743e849f42dc200b30c3bb51391d26702f064c38581bd108c1523b0a9552801e53675f2bd57a64470461ee34444401cdfc664408e00028383403c0f30605e0c9870971fb0655a2d7400a3832810,
  0x5051b1d7ab162c08988118228bf424000834b5d6c41942425c0781e60c0bc1930e1fa87c081155a02096e065592401660b037a21093b0548ec29110145fa6fc8c22062119803baf0010660d2b45ae8014701e60c03c32897,
  0x6e2a39f4048a04a1138a8aa201200003f83403c0f30605e0c9870971fb0655a2d76e280147065020b608aad0104b2493a1f424fa16e10059861dda89c8e84820886d37a21117af99ae28182b85474a69d584853147d1c1f8,
  0x614bfd47200088e15f44d776a8e91786d138d657e9bf078a0c5e46c55c7e0d6901838ce11322027937a3329800f341a210747400111066838d640009b130bf55880007f04667359a049c5454f24700001fc1199d0660d2b4,
  0x60c49d829bd1089114183c5628481902f5ff1a4fac6c368e299c1d63841aa1a06a000079832d702003c328971fab608aad0104b24c12dd07e12158a3899c87d6e10059861e0d419424ad05002f064c38581bd10849d82a47,
  0x12e3f40f2d7020b608aad0104b24a441a56887d6e10059861d8302f064c38581bd10849d82a476140691232e594f706039c3ea001404174f06fd6b81003c03c328971fab608aad0104b24c12dd178ab897c19834ad26ba1f
]
private def chunks0LR_3 : List Nat := [
  0x10487d6e06559240166187835065092b41406096e9bd60c1211c2b14748f272ccf9a81053a14895528141d3655544942b6f9aea6270a8082e9e0df8bc55c4bc9e1f50d4279753b50de6d1c50480000fe0ca74940aa807865,
  0x200b30c3c19424ad0500485492498302f064c395299d9a8a3893be876a2723a2490da6f44222f99c1127c8b060a91d852ff380d641e28337f1b0d6c1c86c21cef42d6d605ca400007f046672d75b025c078fd03c0408aad0,
  0x204556808243eb7032ac9200b30c3c1a8328495a0a0549351473e83bd2924930605e0c98719d24eed44e4744921b4de88445ed64a42fd29000138a8a509440ef00007f0696bad812e03c7e81e0204556808243eb7032ac9,
  0x9a9249472d67d135ddaa2f0da2723a2493bd2927a5364c45225728818aabd4f5244700f141b289601855e519a30a002400099cc297eca344430a25c1c906008d6958922164bdb1b470000242a507f3396bad812e03c7e81e,
  0x61d352494f933a1116b04d8d840d88344684b846907055d0d49e1ad934520002d75b025c078fd03c0408aad010487d6e0655924016603f30f06a0ca125682818302f064c38581bd10849d82a47304b757fcce090a955219d,
  0x44d0703080007ea916b9f89414d80786512e3f40f0105b045568082592120a3aa66881367aaf9738f951c0008330695a5009b0b5d6c09701e3f40f01022ab404121f5b81956490059861d090a0304b75831270640bcdeaff,
  0x7e1215300f0ca25c7e81e5ae0416c1155a020964947078a0ca42a48330695a5009b135df421243eb70802cc30e6096eb0624e0c8179bd5fe800221de8d8ed4fc4a0a6c3011c10395ea8157cb057545c633280c33068a9ad,
  0x9c243d788eb2085b03080050603c1e06512e3f40f2d7020b608aad0104b242414754c87d6e1005980fcc3c1a8328495a0a0304b74decd7a01360a42a40c3396679a40829d252b22940be5ef0c7554301c52ae2c0d9430800,
  0x54cb5d6c0971fa078081155a02090fadc0cab24802cc07e61e0d419424ad05030605e0c9870b037a21093b0548ec28c12dd0c2a3a72ccf9a89d1524a0a6caa934512960a855050b0b2a15934e49b03006fa991bca01573bb,
  0xcab24802cc07e61e0d419424ad0501825bac1893b0505e0c98728e2eb39667cd44e8a92505365549a2894b0542a8257d0b0b2a15934d818037d5c2991bca015751c7773866310f4087d92d2f18d6410a400050603c1e048,
  0x37f471c13193121840028301e0f0242d75b025c7e81e0204556808243eb7032ac9200b301f987835065092b41406f442061290fa28022f11136272b220821840006150603c1e04854cb5d6c0971fa078081155a02090fadc,
  0x22ab404121f5b8195649005980fcc3c1a8328495a0a060c0bc1930e1606f44212760a91d851825babfc3086d3685addaa8e3ab39667cd44e8a92505365549a0e6d12960a855050b0b2a15933729b05b0c1ab853237940015,
  0x12e3f40f01022ab404121f5b8195649005980fcc3c1a8328495a0a0304b75474e599f3513a2a49414d955268a252c150aa0a1616542b269c93606011a532379402f1777384878de000a0c0783c090a996bad812e3f40f010,
  0x5b025c078fd03c0408aad010487d6e0655924016603f30f06a0ca125682826bbb5348800a40000900fe0cc1a56803c4b8fd03cb5c082d822ab40413060ca0f1418611bcfa28009c9b0c8813861000a0c0783c090a996bad8,
  0x21ebc47593e7053624e1893ecfb8da4e398cc64168356688e80054401e1944b8fd03cb5c082d822ab40412c909051d5321f5b84016603f30f06a0ca125682804e11a290a3a6a1a45d50553c4e1196eed7890f470000242d7,
  0x9a8a9267a3837a2111154428ec1893b050640bd7fb0e4742a465879882baa0c1b42d64f8bcbd293931cc4bee4740016bad812e03c7e81e0204556808243eb7032ac9200b30c3c1a8328495a0a051cbf60aa789c3511833bb,
  0x60c0bc1930e16049d82a4751d33e6a1a44e8a920aa789c28e83688883870e20a5a24cbbdc69791d6f411d0005aeb604b80f1fa078081155a02090fadc0cab24802cc07e61e0d419424ad05028e0c2bf4241a482a9e270aa6,
  0x54c87d6e1005980fcc3c1a8328495a0a0304b758312760a0bc1930e9253e48184d620d55709798fe8f00003f0c2bf51c2d7020b604b8fd22ab40de8844455100786503c2096484828ea990fadc200b30c3c1a8328495a0a0,
  0x46b5222a49253e51e10309a3ada10610000096b8105b025c7e9155a06f4422fd44403c0f08243eb7032ac9200b30c3c1a8328495a0a094129e9b43fa252ea4ca854880000786512e3f40f2d7020b608aad0104b2424147,
  0x5e0c98721f9a9248cea8e4931d0d900001e1944b8fd03cb5c082d822ab40412c909051d5321f5b84016603f30f06a0ca125682818303205e6f57f8840c2bf6a22224708ea6bd002906926c06d110800221de83912cd9158,
  0x48ec291e4c74405be278152ea2218ca440000fe0c84854d33d5500f0ca25c7e81e5ae0416c1155a02096494743ec1893b055b85e4454187383011e00043ea39004744740000f30601e1944b8fd5ae0416c1155a020964927,
  0xa6d0696bad883284aa23e05faa1541b6f5080001fc1a5aeb620ca1256825c078fd03c0408aad010487d6e0655924016618714012153061364a90a3ad660c0bc1930e232009a204d9eb29d249278e88ea72ca01606f442305,
  0x7a4e44c4a9e0000fd524a0a6d064242a699eaaa892d75b025c078fd03c0408aad010487d6e065592401661878348495a0a09ca51cde88460c49d82a470640bd7f9c027ca1688b6f454f711ca425f93d4ee9d47149080003f,
  0x24e0bc1930e4928ea67aaaa253948c9478e89a1422444853614cc1553d2c150a879860914024d689386398294091c5220005ae87c0f30601e1944b8fd020b608aad0104b2493b055b86f4420325068a97ec5547a9e0ba888,
  0x47490a6c29982aa925026848938cda53699eaaa894b0542a1d5050b9861641228049ac9a630c01d6c3c2c80007f0696bad88328495a09701e3f40f01022ab404121f5b81956490059861c5004854c184d92a45ad2829b306,
  0x5b840166187140121531b260a6f4422429b0a660a8595068a97ea3d4f1106631c32e03ade00590000fe0cc1a5681216bad842425c078fd03c0408aad010487d6e06559240166187140a98309b25acc181783261c46493a49,
  0x30e280242a6364a916b4a023251c581bd108c1523b0a0b335cd22fd37f29412283478d11913dc052221104850b20016b8105b025c7e9155a0910da01e60c03c3288259249c1fc1a8328495a06105e0c9872494744656b21f,
  0x200b30c38a0090a98309b2548c189382f064c396b2499414d91d4e599eaaa89059a88fadf42fd50aa0db785900091271ad703cc180786512e3f4082d822ab40412c924e0fe0d419424ad03082f064c3924a3a43eb70802cc,
  0x9414da57aa055e9348a1a49ae9a1214b0938a0d268009410660d2b40cabf65e118048a0da24b04d135e802ba9b145c2084b644ca061a4d0015124b2440000fe0d2d75b1065092b412e03c7e81e0204556808243eb7032ac9,
  0x3c0408aad010487d6e0655924016603f30f06a0ca125682818312760a7011ca358510c4e1a35000b5d6c09701e3f40f01022ab404121f5b8195649005980fcc3c1a8328495a0a00b2910242a60c26c95214760d39667a74,
  0xb5c082d812e3f48aad00da03c0f08243eb7032ac9200b301f987835065092b4140910242a6364a90a39bd108c1893b0548e6096e83205ebfd872222288d5ee1f84e914d7b2e15f261a7a9b546a0014c2d75b025c078fd,
  0x424ad05030605e0c9870b037a21093b0548ec28d92a40b291126a2f51c8011d4d7a00ed4904d882e1b4221de46abf4df9180484e17caf64e92829b0c0738bddee39f440f842c8009eb27a3e84d17ca2c61b422664e180138,
  0x9aba9c52a49ea1bc308000900fe0cc1a56803c4b8fd03cb5c082d822ab40413060ca1842ca385fa091418de7d14004e4d864409c2c8000c203c328971fa0796b8105b045568082592120a3aa643eb70802cc07e61e0d419,
  0x5e0c9870b037a21093b0548ec29daa009c667672ccf65ca914c13c4e806a70ca50d43780003f8330695a048a013600786512e3f40f2d7020b608aad0104b24a3aa642487d6e10059861cdeb0613846813bb5684800da19d,
  0x5ba2f15712f60cac4a3aa643eb70802cc30e848504cf9a8f793a2a45312967086a3ea1a80003f8330695a048a013626b8595ae0400f00f0ca25c7ead822ab40412c9304b757e9bf178ab8a3aa643eb70802cc30e84850306,
  0x55c4bd4183c60cac55321f5b8401661874242809383205e6f57f9c00d4802361ad838ce11313c9bca62494f910e1357e36b3ba1a8000de07f0660d2b40914026c4d737ebf42cad70200780786512e3f56c1155a020964982,
  0xca25c7ead822ab40412c9304b745e2ae25e0f02421f5b840166187835065092b41414026c0611bc22035044083394308005ae0416c0971fa455680de0da0fe0cc1a568122804d89ae6fd7e85903c03c328825926096e8bc,
  0x61c2c0de88424ec1523b0a5fa6fc1e283178ab89786151d33e6a27454890a504a56893629b268478a645da804f211e583dc7773859a2a150ea80b7a1aa45456578543ecd187d91024afc42380037e0fd7e8595ae0400f00f,
  0x5a02090fadc0cab24802cc07e61e0d419424ad0504d4549280a39bd108c1893b0548f191ee4f54781840001e60cb5c0800f0ca25c7ead822ab40412c9304b741f859562120a3aa643eb70802cc30f06a0ca1256828017832,
  0x352049125a8def48fe1708c42ec0004854cb5d6c09701e3f40f01022ab404121f5b8195649005980fcc3c1a8328495a0a051d351524a04d1270994b0542a1e618870002f097aae0d4000242a65aeb604b80f1fa07808115,
  0x5eef48600eb5e23780004801e136582a107ea996bad812e3f40f01022ab404121f5b81956490059861e0d419424ad0504d45492829b2a0a1733d555129c251d8302f064c38581bd10849d82a476146096e8d21bec59ce2f7,
  0x9c2a9a6a059170eed0221a21f33d3a2a4940aaa9b5124d08e0de884444c18c12dd56251c1783261c2c093b0548e39843a830d52c253aa150ea829150c95f42d2312c9087d892bec2f82ed571521bd205f79790d40005125a,
  0x12e03c0f30605e0c9870fd5ae87c082d822ab40412dc0cab24802cc1606f44212760a91d852ff39c789acce702a21c002d75b025c078fd03c0408aad010487d6e0655924016603f30f06a0ca12568281470470906920aa78,
  0x12e03c7e81e0204556808243eb7032ac9200b30c3c1a424ad0504d454928155536a2539423a3837a21111306304b742cab128e49d82a470640bd7f9c061cf7030a394780d57e4f510077426aae10eba5c70a2292c5830800,
  0x2003c328971fab608aad0104b24c12dd07e1655884843eb70802cc30f06a0ca1256828023a3810e521471a40c30549706a1709e17893e08e0016b8105b025c7e9155a06f44206d110d644380007f064242a699e9d16bad8,
  0x8330695a04854c11e4aca451cfa2801de9b00fc0004854cb5d6c09701e3f40f01022ab404121f5b8195649005980fcc3c1a8328495a0a008e3d6a23eb7d12597ea8e5aca0e67cd45492829b2aa6df44942847000079832d7,
  0xb30d4b4a57610ea0c688700044d570b3172214330980c2cb44e0590d4000088813821141b3700c2000358888381640028e0910660d2b408e77a5250254d388240009f612024000421292712a6090002674d8a0011c0003f,
  0x22204ed419526a9e0d0564f2bf43506b1382205f0872b0c207996431a5e9702df2285d1d440b4ae21c000be92a044409da832a4d53c1a0ac9e57e86a946ae2894ce226b5030887228b80a59342a2d284380017c27035c95,
  0x9654d290cd9561489464e508537e4d8561027693cafd9472a95eab89614128927b4cd44e7706a10e280308a25b476c7598a302d84308001cc4b98195d1d6bc59e879144000ac1c33b6c0c9715d2e03ad78bc612228000495,
  0x1382205f0a20d4000512e01e64cd841582d2f005100092a450733081e6590c697a750b7d2b9748162880006a1cc4b9818eb31abc5840dc0d400265cd510e0016d1db1d64ccc52e070437035000022a9d49cce92b0660d2b4,
  0x55d516a30870d42cc5c8850cc2605d86a0002ec3595d65ac79c100b06c6047b19a6aabc4039057eeed0f50bb000044409da1765c04438265a3d8cd0365e2dac8d10500f0d5ca89f1760020e09c234bc5e012e1760003506b,
  0x34ec618413b184bc4260009e50660d2b49ae9ecfb811526a9c2b06402044d5718a30262db52ce0160d8718879dc115b3b6b33e5760536231e378003086066345d8001381642c800226ab90a0df75c21c00495022204ed113,
  0x526a9e0d05692a204ed0cf66201c22b9266a5d06e3081763ccb217a0d6270442df10e0027941799d2560cc1a5692ca9a4d9561489464df9ca87808a9354e15889ad455c38c43b949dc6b0d299f6ce01c2284c724da8650f6,
  0x19e575cdb5533411400214352ff06100099d2560cc1a5692ca9a4d9561489464e5022a4d5385693737c21417a921aa5e2d697699a794bd5fa7de5621e1027686f04c59c6b1ca0879dc850d4bfc17600089aae1b105e0c811,
  0x22204e091355c19d710ae0c6be04ca6e7e2264004ce92b0660d2b49654d26cab0a44a3272811526a9c2b49b9be10a0bd490d52f16b4bb4cd3c97e9f743c204ed11355c2ec598b9178cd56700b06c6b0c58c29dc11598b6b,
  0x9862cae2ce5c425031af815e114004ce92b0660d2b49654d26cab0a44a3272811526a9c2b49b9be10a0bd490d52f16b4bb4cd2f57e9f795844d57087178130260009e53394649b96487808ace35830a7709972821c43800,
  0x534a520a84c0010660d2b4091255534ce964a8a9a52108aa3672a8ca4548d578450001224acb25450660d2b4a694841f811526a9c2b2a699d3895288138244d574d7535365585225193964dcdf0841860bd490d4bf65f045,
  0x6080c41830e10e00089aae0222b9242d11280000888138244d6a127254c0443800022204e0a930c844d5716a5c4b9c571f00c6be1690af24eb39798ff0d400008aa75261094685656819089ad42b44f4a7b4b0c2001534e2,
  0x5c6081688bb15cbe043800226045498205a20416a2ae2d449d79b051fe401672cc15e6156daf259e2c1870bb000a9d4984251a190409f03ca74dbc899000044409c152604089aae54e5a843af360a3fd670945f0bf05781f,
  0x568159b10610001224aaa507e044409c15261900811355ca9cb5419834ad02b045099365554a05ad275468420c221d692c93e0b8c1001f5a22b97c2fc59e20d862cc0605b979198350d8822800022204e091355ca4c43899,
  0x51a114b72b659c69a6d04892aa9a712d46c4ad533cd97a2a694a09c23504dc0087132c0c5b35706ed8da60f710e0015ab80022a4c322c9226b51538e8318b69b08b606ed0c4c80099497c59cc9606b6873087000a4c322a7,
  0x92aa9a7106110e06c2bcd9534a502651c82699de891a1320300e82c8a406c00011526191692c9106b30b71135a8d8da60f71320001f8115260415381f0405a889ad159ec30182f20c8b4964881382ab8572fc106b30cc042,
  0x1732526f9fe19e001c12f11ec308003035b4398750e899221c0001154ea4e094130bab0c4c85d0000fc08a93020a9c0f8202d444d68acf6180c1790645a4b24409c155c2b97e0835986602128d08a5b95b2ce34d36907848,
  0x1027c24a9da55c21c6785d1bc6fe6506613037e1c89f238f38963887a61cc67800330a9d4984251a190c703a502d5c6f80002244d570ae1027052f8b30ce21a15174114e886f00041e44d5716a5293655ac031842e0dfa5f,
  0x51e37cbecc917c38c512ad9b2f4426267036000dfcca1f6ea24016924400153a93084a343224f046451a18fb0002702cba82d23dc0006610a2620e0e3000045498105e4191692c9106b30cc2a7084a34d31135a83f83516e,
  0x2667903b2e073a2140d80056a99de88cf00100df9a671440000d83f022a4c082a703e080b51135a2b3d860305e4191692c9102705570ae5f820d6619808a5b95b2ce34d3682449554d388ed2a519e1ac4e08824497e51caa,
  0xc85a969081382a9c0f91355c081688ae5f8b2441acc2dcad9671a65a804167b0c060bc87f06a9b483c2449554d388ed2a551a108cc01b23428882c944be6fe6549b4a837cd9ca094edd93301785c8a06784c9b29c288c33,
  0x55c2b840aa69c4769529c15bc414d9ae892934dbb4154be980df92a1110b8ba01782129d2518e7504d00012a606280c4c357a4930950000cc2621a92a0000fc08a930c85a95b2ce34c83c514d720aba09100008a0fc08a93,
  0x59e83e4a88154d388ed2a523433c264d99c24889a3f327097e51c94954ab544a819652c1511220006fd38254946929d418e2b10e5e711c2700002449508a0fc08a932d40416791a19e13270c9d9ca44d6a2a7060bc87f06a,
  0x2d4ad9671a6226b50082f21fc83c40aa69c476952c037e64d12fa4a37eea07318e2b10e5e711c2680002284892aa95534a39292a956a895032ca582a22680002449d08a0fc08a930c85a95b2ce34c44d6a01054e0c1790fe,
  0x2680001f9135a24882449d9ca11408a930c85a95b2ce34cb50082a7060bc87f06a59eab857495102a9a711da38233c264e12687f8d9ae892934e0aa5f4c06fc9508885c8ca43ba424c4a80004892a1326c84507e04549864,
  0xd4378df89810a198b543983a6394097411500003b1d02ae4095902746fe1384f24d00fa5bb331a84e00003f226b5008a93020a9c182f21fc1a840aa69c4769529c15bc7f8d9c949a6dd930007873074c703a2e8ce1f7902,
  0x1381150786456cb38d304892b3964e92210ea9a710813b4378df86610a2609a3960e6a949c09f238981dfccc4b100d7aa767a64b1c83ce02c6381d35726800089ad155c83c08ace34ce5846ad410f254409da526041790fe,
  0x59844d6a01054e07c102d159ec30182f21fc1aa6d2ae15d25440aa69c4769529c12444a84e0871bc6fc3308526928e5542a51e0ea4fb7002e3780003f226ab9662d4022a4c082a703e080b52d159ec30182f21fc1aa6d12a,
  0x9806c0001110270489aae51e1ddbf1220006fc89ad192aab808aa75266381d1220cc21481102000c69cf00702ee624f8d42440024ab9022840a4040d7de9000397d6d6d601e9020001224e84507e045498642d4ad9671a6,
  0x91255534e23b4a94e0810226b51572a72d40800fad115cb3d7e30c1060c1662f22dc3fa6d2b60d4b38d301b9cb2746f1952ba5c07589092934e1725f4c05d04510294129c0bb7607cc809117d9701d960b7e96e9c13b4d9,
  0x10270489ad455ca4cad0315f02b968aeb0400c40001152604089ad454e5a8938bb5e6c1080031060b541880007e044409c1526191691f007cbe17d81b03600089aae0222b84a2ec07c0001f811102a4c322d23e0b2422a0f,
  0x51cfa24b8ae4bf32264a810360020cc1a5682b80003f06206ea21bf836f904a495948a395b8487d10660d2b41280001f831037510dfc7c7c8f8d52a945392c8244198341a55a28e7d02500025f947251452ad9b212000011,
  0x55aa91301dfa24f421c0ee3c6f4c5d80051c0fcb501152619018ad21027041f2a73e0bec0fafc59220d6616e5e6080082f8226b4567b0c5a8ab9532619a8f40ef8ee2e90d57f4860dc2180b3191280000dd4437e25153495,
  0x526190b50813820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce34c3d6a21bf4bf260caa0f3fcbcc0dcc850525d2c3f37c732408020226b4567b0c060bc8c703a1bef9924ad41fc1a8c189494698d4791f4e4a3a67cd4
]
private def chunks0LR_4 : List Nat := [
  0x59c6990781b226b50080205a2b3d860305e43f8352f37c6f907ad4437e97e64498992a08c703a32a7f86fc977cca392c2727e647d2498312928d47a63176a94f02946e012003d128003b8cd3d37a478d28c380900001f811,
  0x1fc1a8f004854d388771741aca94b72b659c6990781b5e6ab86784c9b29de51c949550a9479fe5040ecb88a26e0a2403cb789c2180b0886322500003f022a4c3216a1027041883e5f0b49539f05f607d7e2c9106b30b72b6,
  0x54e7c17d81f5f8b2441acc2dcad9671a641e44d6a010040b4567b0c060bc87f06a5e6ab8ff25872d00c398a45eb1085200007e04549864062b49648813820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f2,
  0x13941f81152619018ad2592204e083e54e7c17d81f5f820d661135a80401016a5f0b4567b0c060bc87f06a3c0121534e21dc5d06b2a50362504e0a492897c5a1bf79d0e48a09400139408a930c85a8409c10620f97c2d2,
  0x54a5b95b2ce34c83d799b138afe1e9a5823efcc8100054d3887703f022a4c320315a4204f02a5036b24e083e54e7c17d81f5f820d661135a80401016a5f0b4567b0c060bc87f06a12871cdfa5f3852aa64a72884f4c8f8bb,
  0x5f607d7e2c9106b30b72b659c699079135a847c9614a7e6f348d1ca7964a80003f022a4c320315a4b24409c107ca9cf82fb03ebf041acc020080b52f8226b4567b0c060bc8c7272036a096a0fe0d4780242a69c43b8ba0d6,
  0x5f607d7e08359844d6a0100405a97c2d159ec30182f21fc1a8f004854d388771741aca94b72b659c6990781b55d28e5503b4e4409b8007254f4c399e672cee2018c92040014797d022a4c3216a1027041883e5f0b49539f0,
  0x1686fdab1c74c0f3a1c914204001534e207e0c40d96a022a4c322d21027041f2a73e0bec0fafc59220d6616e5e6080082f8226b4567b0c9ca2ec4fa609a7248ff102168d585d80007e04549864062b49648813820f9539f0,
  0x5f0b4567b0c060bc87f06a2dc3b8ba0d6176a3421102954a081d8df6af3247316938ef045d80007e04549864062b48409e054aa980dac93820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f21fc5b979a5f,
  0x2d4204e083107cbe1692a73e0bec0fafc59220d6616e56cb38d320f02008089ad159ec30182f251a108cc3438004149500054d3881f81152619018ad210278152848036b24e083e54e7c17d81f5f820d661135a80401016a,
  0x102704322d23e0bec0f8202d4be089ad159ec30182f25f8b2441acc2dc4d272a8d0846606f92a6af3247312a000045498642d4204e083107cbe1692a73e0bec0fafc59220d6616e56cb38d320f3fc6560013400004549864,
  0x54a1200dac93820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f21fc1a8b72b659caba4a4aa5040ec950076e06c4e39bf99219ce115c1be9c992ce513e7f8cac427229244e18317600008a93020a9c1883e,
  0xa3a33ca085e234d302f00054d3881f81152619018ad21027815281b2d47041f2a73e0bec0fafc59220d6616e5e6080082f8226b4567b0c0602ed3b9029b2470262673ccad2210bb0002ed534e207e04549864062b48409e0,
  0x9bb3326b2743925053d4427ac47c81000176a9a7104807e045498642d4204e083107cbe1692a73e0bec0fafc59220d6616e56cb38d301b5e6040101135a2b3d860305e4b513b8b42053666eb56534a514004c51a108cc413,
  0x9ae961f991f7a6719b809400e4a84a00007e04549831036a995285e9540ed41494177388322d2102781649c107ca9cf82fb03ebf041acc226b50080202d4be168acf6180c1790fe0d45b88e0ee25401db81c737f324e10df,
  0x33037e01b57992414733431280001f831036a995285e9549d15a902022a4c1da829282ec322d2102780b51c107cbe1539f05f607d7e2c9106b30b72b659c699079135a8040102d159ec30182f21fcbce72ccc9d2654ff260,
  0xbd2a94103b1293666e84c51a108cc0df6ae33e648e6234d0c2600007e04549831036a995285e9540ed414940c85a8409c107cbe1692a73e0bec0fafc59220d6616e56cb38d320f02008089ad159ec30182f256a25146842,
  0x5f8b2441acc2dcad9671a641ebcc08020226b4567b0c060bc9ab8a231c46a64b431cc178002a554c1201f811526190b50813820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce34c06d7981004044d68acf6180c1790bb,
  0x5f820d661135a80401016a5f0b4567b0c060bc87f06a6763580b90200004549864062b48409c107ca9cf82fb03ebf1648835985b82d2c06b62ec000ee2e83584a000022a4c21a8e0c85a8409c10620f97c2d254e7c17d81f,
  0x2d4be168acf6180c1790fe0d4250be98d2dcbcc5dcee20447206a6b056d6c5d800022a9d4983107c204e08645a47c17d81f0405a8082f8226b4567b0c5a84508ccc92700007581152619018ad2592204e083e54e7c17d81f,
  0xc80c5691e054a06c082a707c704f82fb03e080b52f8226b4567b0c060bc964afc106b3251c94954a3d00a820774482f0eb6864e05d98e1cd3245d800022a4c320315a4b24409c107ca9cf82fb03ebf041acc226b5008020,
  0x86a92a080ee2e8f049e80037e5a41f831036044409c7526191692c93820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f21fc5b97991c4c0f39e098e02f2a09e8000901327d83f022204e9293086a39534e2,
  0x2dcad9672f36d601c9eb5732a3accc09468734c8c2607de4f40003f022a4c26043102120e90310362ed2f9bf38e191691e06d6a0d472a69c4a94b51c107cbe1539f05f607d7e2c9106b30b72b659c698751696864687593d,
  0x5985b979820020be089ad159ec308e2602047c5fc20128e0001f831036044408bb4be6fce384c51ca0e4d1fa0907494984354d388322d23c0b24e083e54e7c17d81f5f820d661135a80401016a5f0b4567b0c060bc87f06a,
  0x5a4780b51c107cbe1539f05f607d7e2c9106b30b72b659c699079135a8040102d159ec30182f21fc51e1ca4a228f38773f500edd9009957f051c0003f022204e9293086a3a7116a0c80c5691c107ca9cf82fb03ebf164883,
  0x4bea0cdfc9a38e4f41da272b69f9479471d4f388e0ee872929fa8076ec804ca8a26bc2702885472c4899b0d80980002404c9f60fc1881b176a0d2f8115264f41d95b51e89d52ca71026fce3a8e9349dcfd1d2086a9a71064,
  0xe62340b91a1d70858e8881b0000771747822ec0004807e045498642d4204e083107cbe1692a73e0bec0fafc59220d6616e56cb38d320f03644d6a010040b4567b0c060bc87f06a5e6ab9532a53c13882628e08674a7d8bb,
  0x1e0681e0cf52f03600025f37e5a41f811526190b50813820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce1d41202601b4ef33ce904338e69889ad402008168acf6180c1790fe0d4bcd570bb7aa27c8e26070cf05e5cf9,
  0x2390009eb1d70205c9b1068aebdc6f8d496a4180009c1110849e8004be6fcb483f022a4c3216a1027041883e5f0b49539f05f607d7e2c9106b30b72b659c3a80d9c74ee130d32f302008089ad159ec30182f21b138930bd5,
  0x1027041883e5f0b49539f05f607d7e2c9106b30b72b659c3a80da830989de67a8e9341227d9d20867e8d320f226b50080205a2b3d860305e43f8352f355c9284c0d83be1c67ccf42c26d5eab862689843988d9a7388cc266,
  0xc85a8e083e5f0b49539f05f607d7e2c9106b30b72b659c69889ad402008168acf6180c1790fe0d4bcd570d87aa77c38a619f33aa7a3869c46d44691c268cb00bba5296bddd30d411e5f4388004be6fcb483f022a4c3216a,
  0x5e6080081135a2b3d8611f4cf35c8302a9d4a627f4134f04d80001152610d47064062b48409c107ca9cf82fb03ebf1648835985b9b134b1d6418000484be6fcb483f06206c0888138e4182ca830989de67a8e9353ed49843,
  0x62b49648813820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f21fc1a86c0713be5867c8710001301f8310369de67a8e4be6fc24011526190b50813820f97c2d254e7c17d81f5f8b2441acc2dcad9671a6,
  0x980fc1881b4ef33e7d81152610d472833f497c322d2592204e083e54e7c17d81f5f820d661135a80401016a5f0b4567b0c060bc87f06a2dcad9674f92c2682710946aefe01da0144e56cf8a8f1b00009b04c07e04549864,
  0x60bc87f06a5e6361522603be3bca3cf594e2501db571b00000888199e7494984351c190b51c10620f97c2d254e7c17d81f5f8b2441acc2dcad96701022608168acf55c680bb102914fe00d08d402c7a1708828e00038848,
  0x7aa9813087109133e7d84351ca0cfd25f6aefe01da0144e56cf8a8f0e20003893607e0454984c06206d3bccf086a39419fa4be1203216a1027041f2f85a4a9cf82fb03ebf1648835985b95b2ce34c44d6a010040b4567b0c,
  0x59c6980daf302008089ad159ec30182f24be9dd41ccf51d2689b0d87aa9853007132a662698710000fcb501152619018ad21027041f2a73e0bec0fafc59220d6616e5e6080082f8226b4567b0c56cb38d301b4ee4d8260d8,
  0x526190b50813820f97c2d254e7c17d81f5f8b2441acc2dcad9672f304004089ad159ec30dfc9a38e6564a4296da985029a02d200811bef1b00002603f022a4c3216a1027041883e5f0b49539f05f607d7e2c9106b30b72b6,
  0x40b4567b0c060bc87f06a5e6ab9eaa61143389c311c0e62345993d78ae0496147000045498642d4204e083107cbe1692a73e0bec0fafc59220d6616e56cb38d32f304004089ad159ec308fa670544189b00007e0c40d811,
  0x592204e083e54e7c17d81f5f820d661135a80401016a5f0b4567b0c060bc87f06a2dcad967161340252711480000fc2404c99e4d8088813a4a4c3216a3820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce34c44d6a010,
  0x7cbe1692a73e0bec0fafc59220d6616e56cb38d301b226b50080205a2b3d860305e43f8352f355c5c075998924521ea9474c22846c4e2946e1941275238a3c39caa96b35c812965507652dc461b00001f81152619018ad2,
  0x54e7c17d81f5f8b2441acc2dcad9671a641e44d6a010040b4567b0c060bc87f06a5e6ab9eaa6114338a4a3862388043988d1450009e91a00ac4ca380007e120264cf9d44da7dcf4022204e9293086a3a7c8710c85a8e0831,
  0x1327c8710900fc08a930c85a8409c10620f97c2d254e7c17d81f5f8b2441acc2dcad9671a641e06e67cea51c4d86c14734125100c039694381d85e1b00001f811102120264cf3a4a4c21a8e0e2190b51c10620f97c2d2,
  0x3820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce226081689a02ed38a51c941dca3d5697d28e5280028e51b350a4800022a4cb50101027041883e5f044c322d23e0bec102d159e80482ba1110895753a613e48646147,
  0x5e538a51c94956a3d569051be5f6894aa9909994b1c71f72d60927828e471e809c616308660fb00041408ade226a4c1883e102704322d23e0bec102d128e2280baea6aa164b7947000360264f90e21201f811526190b5081,
  0x7ea2708d02a616174660c24fe9e1a1b579923a02e8000993501f811526190b50813820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce34c83c6c2b529300ca501b5bcd881a8579af3e4388485e6040101135a2b3d86030,
  0x6c40d42e9d2402db4e61c76af324af05d0000fc08a930c85a8409c10620f97c2d254e7c17d81f5f8b2441acc2dcad9671a641e3615a84c29300ca501b5bcd881a8579af3e4388485e6080081135a2b3d862d41f698502bd0,
  0x2923615a8712dcad9671a641e06d6a28231cd0c96106034149e29c63c6db5b9994402d60028178ba3ec0004c2923615a8710900fc08a930c85a8409c10620f97c2d254e7c17d81f5f8b2441acc2dcad9671a641e06e01ade,
  0x5a83ee641c7670db47312c4024180d05278a78db99946b00140bc5d1f60002604807e0454981054e0c41f081382191691f05f607c1016a5f044d68acf6180c1792c95f820d6605d3313527dcf408724a664f92903acb815d,
  0x9f2520b72b659c69907af37eae48508a10001302403f022a4c082a70620f8409c10c8b48f82fb03e080b52f8226b4567b0c060bc964afc106b302e9989a93ee7a0439253327c9481d65c0ae8d856a1c4b72b659c6990781b,
  0x2fb0d5204943290342e8000e20fc08a9306206c7d83b9901202e8eb2e0204e395d020a9c1f1c10c8b48f82fb03e080b52f8226b4567b0c060bc964afc106b30cc4cc924b50264d40865246c2b506ad2c963c010a5a401136,
  0x36045498645a4b24409c107ca9cf82fb03ebf041acc226b50080202d4be168acf6180c1790fe0d45b95b2ce9f23615a9490ba574b80eb330522664929a810c7d83507608da5cc825871de0169142814dace29464094791c,
  0x9e2a3e51cb1524a85489976bb490250d80001207595d07e044409c10620f953a930c8b48f82fb03ebf02e9df2d4b2441acc2dcbcc100105f044d68acf618981520710360c2644aa38e4261cbcb228284000710981201f831,
  0x3be5a9648835985b979820020be089ad159ec31302a4098ad9671a60360c1eac424e83ec000489f60fc08a930860c40d8a1076a08ae8813820f9538645a47c17d81f5f8174ef8710985a97c2c9106b30b72b659cdb5b5805,
  0x2841f8115260415383107c204e08645a47c17d81f0405a97c1135a2b3d860305e4b257e0835986602401b5a83f83516e5e6a386c1c737e7087da6726d35e748d80000fc088813820c41f2a7526191691f05f607d7e05d,
  0x20be089ad159ec31302a40e21302401b5a80c1790fe0d4ad96715d1d6660508d899f3953a1957db251731091ac2297509c20471a1abcb2322840003f022204e083107ca9d498645a47c17d81f5f8174efaf81f6f3c8f902,
  0x3e0bec0fafc59220d6616e51c10dab9020005a808a930c80c5690813820f9539f05f607d7e2c9106b30b72f35f0271cb2de6dad5d2c0d80000fc088813820c41f2a7526191691f05f607d7e05d3be5a9648835985b979820,
  0x99e1cd3a0fb23ef4c84ca36e0a3d568059e23600009c20404549864062b49648813820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f21fc1a86c396366b7a6935500a3600001152619018ad21027041f2a7,
  0x5a80c1790fe1b132255439228425e70d80002841f8111027041883e54ea4c322d23e0bec0fafc0ba77cb52c9106b30b72f30400417c1135a2b3d862605481c42604856cb38d320f036b50182f21fc1a957282076409e80d8,
  0x5a2b3d8605d4c01c426048036b50182f21fc1a9570a11b06c4e61c737f3203383b204f404e391632b785080007e044409c10620f953a930c8b48f82fb03ebf02e9df2d4b2441acc2dcbcc100105f044d68acf61898152071,
  0x59ec302ea6041e285faa6723e77d5207109806d6a0305e43f8351b138efbcdfcc94927086fce99ad35d3d1c951d33d3a3d37ac5046c00007e5a808a930c80c5690813820f9539f05f607d7e2c9106b30b72f30400417c113,
  0x62b49648813820f9539f05f607d7e08359844d6a0100405a97c2d159ec30182f21fc1a96f1b36da51c0011a1d6f407d80007e5a808a930c80c5690813820f9539f05f607d7e2c9106b30b72f35f0ad9671a604004089ad1,
  0x7ca9cf82fb03ebf041acc020080b52f8226b4567b0c060bc8b707199237cdf81b076a095b2ce34cbcc2ea6041efd48faa40981216a0fe0d4aba67ce52549d1f68fb28f000ae9708528822ebc51141cdcc14a00004549864,
  0x2044da6b9989d25280003f2d404549864062b48409c107ca9cf82fb03ebf1648835985b979af856cb38d302002044d68acf6181753020f7ea99c38848060bca648df294a389b4d79d237c0003f022a4c320315a4b24409c1,
  0x5e6c302ea601f6ad9671a641efd5339df03669272c1528e9e20015d2e10a510ba427e4b9e59510000fc08a9306206c1da822d4191690813820f9539f05f607d7e2c9106b30b72f35f099c2401004044d68acf6180c17928e,
  0x34cbcc10010226b4567b0c0ba981078a17eaa903884c0360c1792820763606f94a99e4a93a3ed2a2a34211986ae360000719280fc08a932d4040409c10620f97c1130c8b48f82fb040b4567848098a9c0fafc59220d6616e,
  0x620f97c1130c8b48f82fb040b4567848098a9c0fafc59220d6616e5e6c302ea601f733d5b2ce34c06c182f251a108cc3627a00d44e30f1be0001f811526190b50813820c41f2f85a4a9cf82fb03ebf1648835985b95b2ce,
  0x620f953a930c8b48f82fb03ebf02e9df2d4b2441acc2dcbcc100105f044d68acf618980182a403671e1c8982712aa502b659c69907bf54ce132678df3493966b9344d0b9927cb0542a1e618df0000fc08a932d4040409c1,
  0x7ca9d498645a47c17d81f5f8174ef96a59220d6616e5e6080082f8226b4567b0c4c0a903884856cb38d320f0360c1790a17ea47d338d899071e1c8df51c10ce913620d35c114e96da66100c0014200038cc807e044409c1,
  0x3ebf02e9df2d4b2441acc2dcbcc100105f044d68acf618981520710373206c1c71b000008a930c80c5692c91027041f2a73e0bec0fafc106b3089ad4020080b52f85a2b3d860305e43f9e74392703600003f022204e0831,
  0x2d4be168acf6180c1790fe884f4c8f9360000fc088813820c41f2a7526191691f05f607d7e05d3bea90242c9106b3089ad4020080b52f85a2b3d860305e43f8351481293d49500007e044409c10620f953a930c8b48f82fb,
  0x56cb38d320f036b50182f21fc1a9570a11de3614103b25440a67a747da5d09b1c60e6529cb1475bd395aba8d142000a39fe28e0003589c111080a5000022a4c320315a4b24409c107ca9cf82fb03ebf041acc226b5008020,
  0x686a3495000022b79498642d4204e083107cbe1692a73e0bec0fafc59220d6616e56cc8d879052040001f8111027041883e54ea4c322d23e0bec0fafc0ba77cb52c9106b30b72f30400417c1135a2b3d862605481c426048,
  0x5bc284409c10620f953a930c8b48f82fb03ebf02e9df2d4b2441acc2dcbcc100105f044d68acf6189803884c09006c182f2504638b8cc938e3988109883a4aa4e36d51a749a1cd21f65d895000022b7818a930c880482ce5,
  0x5f044d68acf6180c1792c95f820d6610231c4aa6494738e408000a107e044409c10620f953a930c8b48f82fb03ebf02e9df2d4b2441acc2dcbcc100105f044d68acf618981520710360c2641c71cd0e4810982040001f811,
  0x3e0bec0fafc0ba77cb52c9106b30b72f30400417c1135a2b3d862605481c42604856cb38d320f060bc94118e0bd33d5aa74806fb5468bb5cc291e80a40002843883f06206c08a93020a9c1f081382191691f05f607c1016a,
  0x6180c1792c95f820d66102254638524c91480002eaa40e20fc08a930c85a8409c10620f97c2d254e7c17d81f5f8b2441acc2dcad9671a641f2a86c1091e1000950001425a47303f06206c0888138e408e083e54ea4c322d2,
  0x5a47c17d81f5f8174ef96a59220d6616e5e6080082f8226b4567b0c4c0a903884c0360c17912a504638b885e99333de81c71cc9d05dbed0980005087107e0454981054e0c41f081382191691f05f607c1016a5f044d68acf,
  0xbc130000115260415383107c204e08645a47c17d81f0405a97c1135a2b3d860305e4b257e0835993266418e2040001f8115bc28438831036204e09c71cc5a5b6bc020a178000481482705083f022204e083107ca9d49864,
  0x6206c088810e2284811c73820f953a930c8b48f82fb03ebf02e9df2d4b2441acc2dcbcc100105f044d68acf6189815204856cb38d320f0600ee550d8872424783f51be47d3382220c0880003f0e22848104814813035888
]
private def chunks0LR_5 : List Nat := [
  0x3e046d1a232466bec2ec1c5a207d9cacf91008c2e800a891f1f23e327e5084a85d000b5d6c00f03c25c081150cab4164882098000731697801200003f06206c088810901c45090238e398b4822098574b80eb7800880003f,
  0x6701309f05e0000441883e52620432020382b497d9f00400001c812526a9c078810c804c1883e382b49869f0040bec098007c6f914a54451b2594747c1eaf009f13c5a81300896a07ca4d53881020190279c13b4b497c427,
  0x7d70640896a0620f8e0a935f00403204f0ae461692c969c7c08e2fb86a96182cda12cb6c2e800a88a364b1bf8f83d5f185d026178089133fc7dc10293102ab96884f3b45bc433396d6e44a1040188c480980001e25c208fd,
  0x12e1310f81041045481b063044a0939315a00bc191185ba4004130e8da2f1662e175a1740054437ebf497ad41081756bad8020454dead00ba001f18ae7d0a3a4a8843b5510dfafd25eb460d28d92cb50963e452936434aa5,
  0x7c6f914a4d95552b957d240d2bf4dfbeb1ea1740983902244c10293102ab96884f3b42240aa306d60485dba063a508453c10260000785e0720e4000ae7d0a3a4abe30d2a96a228d92cbf4df92f55cb502e8205aeb600781e,
  0x15cfa1473e37c92554a4d90d2a95f5c1a832044b51130620f8e0a9354eb457c0100c813c2bacf5a4b24f806e5f607d7e30c1060c1662f22dd368d42586cc669c13d21500e4000aea891f1f428e92b4d20d41951b2596b4b2,
  0x30e571dc89f1951d86124913cea02e80015cfa1473e37c92554a4d90d2a95f5c190720816bad801e0784ba1f020821088fd0984549413e5a04004106d598308c38ca7720e400084072b5d6c0970206f47ead022a0e400084,
  0x10672c182cc5e45b8af0fe9b4fe83525833660dae8230260001c81315cfa1473e37c92554a4d90d2a96a228d92c6fdf5c1a832b5d6c00f03c25d0f810410845830fd05e0c82611561c6089413e24eb416e90037a209662ff,
  0x72002a20ae7d0a364b2d651cbf4dfbeb8f83d5f23e38350664a869a68a5152cb29b2aaa5728707204c2e8112d444c189fe3ee0f81029354e2056a2d1020190278573b4705692c95f1404f82cf6eadf57d84041407d7e30c,
  0x7a45f0b319a90f0960808911a27dd103900020d6628d51d510dfbe47c6a50f3cd40801b9c8b3710c5805d840000f91f1c3e4a30f208163080001f99b67dc21033b910d82241cce152879e1f25190d040ba039000930e4c3e,
  0x22a0e400084a882b9f428d92ca397e9bf7d63d5f23e38350640896a2260c4ff1f707c70549aa755cb5168af802019167ad25927c17d81f5f8c3041830598bc8b70fe9b46a15b06a4b0b38c5bee230925f99b607210270a4c,
  0x25e2a493269670eed811ad42a44092c6e0ba000573e851aa3a70839040b5c0801e12e3f4261825bab608aad07d64f807b060640bd87013a88bf41e0f5083259f211856293187cc60da10000084072b5d6c0970206f47ead0,
  0xa16af04b8fd09803c0f128200b30c3ad7020b608aad027c0f020a1237f1f1f20400ba308540ba98cc64da18172c1000000f03cc181902f5ae0416c0971fa455681bd5fe13094100598208c12dd61c1050f8c70da315574c6,
  0x15cfa146c965acbf409a8307f289344a07d64f98303c0cb06a0ca1243ea39f23e39c21004f0c21942e9923b900e8266a03c0015117e8135060e41003f9442b9f428d51d3860d41992cb59344ae55efad448f59b2ac29228c,
  0x835065f1be4a88fa17ea8e51b2596b0135060e4102d75b003c0f09707e87c082121fb288261154d04a1684a020020966187078a526a2091a6ee4098000720804b8fd09803c0f128200b30c3ad7020b608aad01046096ed44,
  0x72c960358887e6fb97ca490792829b26895f28a582a0080000271a363e0f0000ae8350650f8105260396c01e12e0fd090fd81f33426115528a34942d092b33e6a1001049e13a2cc5fa61d41ca24d1281048d37720e4000ae,
  0x81e3795327899f3513a2a494a100004e5072b5c08a930c85a81883e1027057c2d254e7c17d81f5f8b2441acc2dcad96741983408089ad159ec30182f23513682b01315ca524accf9a89e13a1bf5faa01419f7317360ff403,
  0x59220d6616e2d4be167b0c060bc8d405d9ca0555b2ce82303e6e2a640b3527aaa40d2001498646c500d6f05e000191468426c4174000395ae0c408a930c8b48409c107ca9cf82fb03ebf1648835985b97c01315d06420411,
  0xc8b48409c107c7c17d81f5f8b2441acc2dc5a97c2cf6180c1791a80ba10046ad41fc1a8399e75bc1a54a4954f0bf54037f868030be4020d20016b8115bc08089ad115ca4d53c19834158188645a4204e083e3e0bec0fafc,
  0x6f4100000ae0225aa0ca93834a9c2b0310c8b48409c107c7c17d81f5f8b2441acc2dc17838ac5437024be4608d08c43880010279e0ca93834a9c2b37f868030be4020e20001cad704044d68aae15c04549aa78330682b031,
  0x58ed838800022204e0c19527069538565bc7f8d9b7a0d2000570395ae04549aa78330682b0310c8b48409c107c7c17d81f5f8b2441acc2dc5a8101135a2be167b0c060bc8d405d9cab507f06a55c1003988d0d21c4ff1b3,
  0xd42ba0cc1a0ac5b8d405d9ca6d834ab659cbf4c5bee01879c38bf4150e5c4413d85e926490a482303d532a499f2953a071000a5128a3290c290000ae08b25607a941420013c2805fa2540017c1ecf26179202182221f0a8,
  0x4b01c446b1e110be41e4a0a6c9a155512944a15b78bc0002ba0cc1181ea9a67cd44e8a92528a4000100098a14f06fcf50395ae0c408a930c8b49648813820f9539f05f607d7e08359844d6a16a040b457c2cf6180c1790fe,
  0x55c2f035b1e6322cc5e000072b5c08831526191690813820f9539f05f607d7e2c9106b30b74198345a8101135a2be167b0c060bc8d4061026284570560ba9e05229499e9d26a2fd506b507f06a0806da72cda3ceab9bbb7a,
  0x55544a512856de0f00039166e19c43160176310000131420e56b81110279ce0831526191692c907ca9cf82fb03ebf041acc226b50b50205a2be167b0c060bc87f06a0806da0cc1a0ac255bf8384f06fcb72b659cbf4c59a8,
  0x54e205572d45a21902b1e7382b4964af83e0b3d7d81f5f8c3041830598bc8b70fe9b46a15b06a59c1767284036c1a450a7812a6fd7e9ea50662c5229499f3513a4d86fe2f1fc25802afb88c0c40d61c57c88d0792829b268,
  0x93aa0d3cca90e2000080645ae044b51130620f8102a7102b45692c93827c17c2fb59e07d7e30c1060c1662f22dd3695b26d59cf4a439aa2ff4682000015c0f20bc1558a0f00001315d06a0c8395ae044b51130620f810293,
  0x3c25c1fa1f422c187eccd05e0c82611551ac38c112824e559684e55e0b748030537ab0d660845ff468c38b048ec283893e18ee3557168376f4854b991e2588bbbc51420005741583305e66a8d5e0b0e8d41a99ca54c449c,
  0xa342c1239680f47acdd85c614ab97e2431b0311a53611e21e80001a189148150c40006fd7ea791b00006203593a2e981ada1cc310000bc174199b60c4000c65878e61780005741582e0f26c813832270440405260396bad8,
  0x82b05e670715321c40041a8321858f2580e6de8620001422ba0ac170793660d4195aeb600781e12e0fd0f810422c187eccd0e20bc1904c22aa349f30e3044a0939565a1395782f15ba401829bd380105618ab5982117fb8d,
  0x225a88983107c08149aa7102ab96a2d10201902b9c15a4b257c1f059ebec0fafc61820c182cc5e45b87f4da350ad83526d0bab3a72af0587468d52181b0f488d0c402ab7a0125899a3794c1f238f2482427d7f01e8000ae,
  0x382b4964af83e0b3d7d81f5f8c3041830598bc8b70fe9b46a15b06a4da175674e55e07f961a98a3524a6a1aa4303613e9da54af4a014aa4b06d8f92796c4df5fc4a702a5a5638a10001c45741582e0f26c8138350645087a,
  0x9b4ad936a5859cf48d5040000a367284152603c408100c85a88983107c080e0ad25a2be0f80155f610012a585e5368128000e22ba0ac1707936409c1a8320fc22a990225a88983107c0813a4e2526a9c40ad45a204032057,
  0x4a0004b9875ae0416c0fd22ab40de88403c130c12dd60d06508a2206a2f1588ba0ccd72493b17104285d000694c78788c4000a4d5380f1020403216a2260c41f020382b4964ad15f07c167afb03ebf186083060b317916e,
  0x99aa3672af05874686c0250800382e2d75b00784ba1f020845830fd05e0c82611561c608941272ac4f9682dd200c15789bd3806d1660e1108bfcc38b055c91cea30a188e597e01a1e258921bc91752564ea34310a54ec432,
  0x174bc4508a81221e4b117784af24900c4000b5c082d812e3f48aad037a2103589c0f4e35289d62950f51a0ba0006f578b960f26d1c68a10001ac4e4c60f4000488797921000003c9b204c5741a83305e0a8710f41ac50c0f,
  0x1067b0182cc5e43fa6d1a80d49b52c3d22f83da4388802ac783988d84af24900c40000941e4d90262ba0d41901cb5d6c01e12e0fd0f810422c187ec0f05e0c82611561c4a09395627cb408030537ab30422ff30e2c123b0a,
  0x1fc6a15b0610d41742f2ce5bc05a709b63e4a62494d44fa76952bf86fb2a8c59bf94e5a5638c40000941e4d902706a0ca8d9cb3846229354e03c408100c815cb51130620f8101c155cb51692c95a2be0f82cf5f607d7e30c,
  0x90cf40ba4f52ec378004194e8a9952caa940a0e9b2aaa24a15b7cf31bc0001e4d90262ba0d4191893368003f08b3880896a2260c41f0204e8a4d538815a8b44080640ae705692c95f07c167afb03ebf186083060b317916e,
  0x3ebf041acc834040b5113040b457c2cf6180c1791a82dcb5027b666fa3b8d1978414d3a2f10c1be0000783107c204e0af8526191691f05f65a8898205a204153acf03ec30182f29b496146ce5079364098451bd351302a4,
  0x3e0becb5113040b44082a759e07d860305e53692c419592bf041acc8346a0b72d40793642ba8d9c20946f40f1e24912882c6d2d48cd120820378003d290e5f07880015d03c409da83203c18a930c8b49649c107ca9cf82fb,
  0xf0574d751b38412c1a2482a016105704d4a08c0f33c48130c1020a00012a5120a414003d22f85987b3c984a480830000782ba6ba8d9c20960d1241500b1c13523344820810500003c1883e1027057c0ae9aea4c322d2,
  0x2a4920c2174414000ae18935d46ce504a0f26c81383506549aa701e204080640ae5a88983107c080e0ad2592ab96a2d15f07c167afb03ebf186083060b317916e1fd368d42b60d4961670de1100558f08d20a1cc830de,
  0x82b5d6c01e12e0fd0f810422c187ec0f05e0c82611561c4a09393e5a0401829bd104b30422ff30e2c123b0a20a1e8610ca7721009faea62601c2000004a0f06107937b3660ca1115d35e0d0a171a588bb9d508111c90040,
  0x1bc0004b84c1fa1300028d9ca0941e4d90262ba0c83127cb5c0781e12e0fc3d21f020844209281fa45e078c2200b40652cc10461ddc8a11dcc2d8e8071880017531300e28400025079364098ae8323126ba8d9cb3846f00e,
  0x9b46a15b06a4d8cd5b48732ccdfc8800051b3941283c9b204e0d4191881300896a2260f81029354e205572d45a2c1c080640aebe1692c93e0bec0fafc61820c182cc5e43fa6d1a80d4960788151bc2218f0c40001cc46906,
  0x5f00c80000f03c0c9830320000f146ce10800966c81315c310920a82200fc2640f27c3085d0ba0002a05741a832044b51130620f81029354e205572d45a2c1c080640aebe1692c93e0bec0fafc61820c1802c598bc8b70fe,
  0x5f0b49649f05f607d7e30c1060c1662f22dc3f8d42b60c21a82e85e59cb780b4e136c7c94c11092535078a7d54ca94f009c234fe27137d9543087515e00e329e73951dc100000320225a88983107c081498815a2040e0acf,
  0x5920818383e54e204f82fb03ebf041acc226b500830c060bc87f06a833068d42ae744e54398690bc0017530b1dc1740003204a0f26c81315d06a0c8401753366b83f08a044b51130620f810274526a9c40ad460e04032057,
  0x5e43f8354198346a01e4d90aeb45570ae08ea367286917423597b9602c37c621bf95329c5c28210e2e8001ea44114c6200006408008aa75260c41f307102191691f05f607d861135a9095e392017400019031022a4c322d2,
  0x106b3089ad4020c30182f21fc1a8b52f82dcada0cc1a3500f26c85755c100dc87365ee596f0df0000c8204ce414a9812879122045498642d40c41f02060ebe1692a71027c17d81f5f8b2441acc2dcad9671135a804186030,
  0xbc0001902519437c08a930c85a81883e040c1d7c2d254e204f82fb03ebf1648835985b95b2ce15c10023a8d9cb3381e0134147682f0ee334680ba3d21744682f0000640c408a930c8b496482060e0f9538813e0bec0fafc,
  0x8346a168cda55c0f05704008ea3670ce599d364098df0d217a0784554c9853a0a49a82e0e39df5490e67aca0228814d0536554f3985c001f7448a088b3e482dd23914505a62b05e0000c81283c0263282f30b0ba6688d3d2,
  0x4a04e0d05e1743088d0f11bc0559785e0000c84e0881e22e8000250262443c85e0d6270444220bc00019025122045498642d40c41f02060ebe1692a71027c17d81f5f8b2441acc2dcad9671135a8041860305e43f835419,
  0x598bc8b74da350ad96705e2482a13602c4b8d49b492033d0404e11a18415c00032062045498645a4b241030707ca9c409f05f607d7e08359844d6a0106180c1790fe0d45a97c16e56c0f26cc190aeb45570ae08011d46ce5,
  0x5eb5d0f92760a0408bad037a21123b0a3042b82004751b3941e4d9006054b605e0000c81e0ae08011d46ce19b133812cd902706a0c8112d444c1883e040a4d538815a8b45838100c815d7c2d25927c17d81f5f8c3041830,
  0x234f402831d0de598be1245fe6096ece5835064da10455c3486f1628200a9af8d31be6fe53a3d86a7106f000066709b58df0000c84b8fd09807807928200b561e3c9240378000320ae25c7e84c03c03c941005aab3058306,
  0x2cc669e82340a0c759686f03437a02162846f249002d0000c82b8971fa1300f00f2504016aacc160c1817ad743e49d8281022eb40de88448ec28204d805a61c128a80bccb40d0ae07f03c1e3823353392e01308ea3670905,
  0x9825c8bad037a2121e986468378000320260f0128ae08011d46ce10ae0fe078971fa1300f00f250401662d520a469834d805b3392e0a82481785802f5ae87c93b0502045d681bd10891d852ff30e60a6cc19423069c117c,
  0x1be15c4b8fd09807807928200b30c3ad702045d680825aa0fe07b060cb06508a1f9c3362670250269708291a05a1ac442f9772378b01b77a0142505364d0aa8605126641459802d0010656b27493a37c000320d6b5c0800f,
  0x5a1e87511a1843342ebb90a02858e8ee0260001902d0ae25c7e84c03c03c941005aab305830605eb5d0f92760a0408bad037a21123b0a5fe6081e4d983284420025835318da4042c45dc830ea0000c81e4d915c10023a8d,
  0x83506409a8e99a0fc0883107c08149aa7102c1c08064086b49649f05f607d7e30c1060c1662f22dc6a03081300004c574190793641284099d3602bad701e0784b83f09887c082112506087e91781e4016ead0598208c385e,
  0x60e205691f05f607d86120592bf041acc1e45a968810060bca6d2f84c20955350008e5b95b2ce32a661572013bc5c0aecd77ea816684f13bea90032987892826f23232318dc38041a83759a82d0003b884bf504a000190ae,
  0x4c211c09afc59220d6616e56cb38ca998834fa075c190ac10da5ad41e4480a786a2e05741283c7ea816681df788cec4502d04a0004a160078000190ae51d3341fc1a026fa075831022a4c3241954e15821b4b226b501003e,
  0x106b30b72b659c6540830c060bc8cc1135a336a0d3e81d70642b043696b50791204c20941694840afd4128009a13d55202d0000c85728e99a0fc1883e040c1c08881526191691f05f65a889ad1020a9c0fb0c060bca6d2f8,
  0xa3e9f4200000640fc1883e040c1c08881526191691f05f65a889ad1020a9c0fb0c060bca6d2ae7ea27c8e260626e626801711b174168000642b9470470273341f811526190b503107c08183af85a4a9c409f05f607d7e2c9,
  0x4b3881e02d081340efaa4530982504dea6c6442b85e62601dec2534814441680027e4282e8910f2f182f00062aed80585d0003ac450ca1ac4fc8531576c02c2b80000a6d5ba87338cc7db588a19509d96bb402402e4d499,
  0x2cc3d9e30400000c85728e7d02702381399a0fc08a930c85a81883e040c1d7c2d254e204f82fb03ebf1648835985b95b2ce32a041860305e466089ad19b506875c190ac10da5ad41e4480a786a55c804ef1702ba1166ba74,
  0x3761780003f022a4c32113040b456a2a70620768fa989244b01ba7d6861740003207e0c408a930c8b496482060e0f9538813e0bec0fafc10644d68ad40aecf5e301da3ea624912c06e9f5a18570007b03ccde0ba15c0017c,
  0x86d2c89ad41e4480a786a4025c0aecd7080f68169b621817830b77128a624912c06e9f5a182d00137a3180b128000f64de8c66ec308000640fc18811526191692c9040c1c1f2a71027c17d81f5f820c4885d6ee7b26f3b6,
  0x56cb3889ad41e4c30903c61f0435fb1b6218dde31a989244b01ba7d6861780003215ca39f409c08e04e6683f022a4c3216a0620f8103075f0b49538813e0bec0fafc59220d6616e56cb38ca8106180c1791988343ae0c856,
  0x2183500003207e045498642d40c41f02060ebe1692a71027c17d81f5f8b2441acc2dcad9671135a83c9861200bc7b030cde2186a8ddbf60bc0001903f022a4c3216a0620f8103075f0b49538813e0bec0fafc59220d6616e,
  0x2d40c41f02060ebe1692a71027c17d81f5f8b2441acc2dcad967195020c30182f233106875c190ac10da59135a83c89014f0d4804b815d9ae0b60b85e0ba3519eb771f0434db3f605a00041acc1e47b03e4de3546edfb3b6,
  0x54e204f82fb03ebf1648835985b95b2ce32a041860305e466089ad19b4fa075c1983415821b4b5a8ab9009702bb35c4e02d1549b136cde82e4902bb1521807405bb48c0234168000642b9473e813811c09ccd07e04549864,
  0x60bc8cc1135a336a0d4190ac10da5ad41e4480a786a55c80422cd789e2342bc737b49d012ce25f20f1cc31f008c8448879844010000aa4d8c85cccde01615c0003215ca382381399a0fc08a930c85a81883e040c1d7c2d2,
  0x226b5018811526191692c9040c1c1f2a71027c17d81f5f820d660f20f21859085d04a0001901315ca39f415d2e03ac2002d08f3341f811526190b503107c08183af85a4a9c409f05f607d7e2c9106b30b72b659c6540830c,
  0x7e045498642d40c41f02060ebe1692a71027c17d81f5f8b2441acc2dcad967195020c30182f233044d68cda834fa075c190ac10da5ad424053c352ae4025c0aecd7080010db10c84223412c3e6ee9b02e8940080001903f,
  0x106b30b72b659c6540830c060bc8cc1135a336a0d3e81d70642b043696b507912029e1a9572012e05766b82d00905d3685e0ba094db47321a8619ed1f3d80100042187c234f607c9bcc84d50250000c8168ae51c11c09ccd,
  0x33106a0c856086d2c89ad41e4480a786a55c805fb00c6fecf4399c264224466422138ec595005211340efa9800cf2e6f12c172ea8128000642b9470470273341f811526190b503107c08183af85a4a9c409f05f607d7e2c9,
  0x258eaa2a086008001361249bccf5e301d03a0001928e15c11c09ccd07e045498642d40c41f02060ebe1692a71027c17d81f5f8b2441acc2dcad9671959aefa0228044ff26962c174f0bf4fb95d2e03ac201ed020c30182f2
]
private def chunks0LR_6 : List Nat := [
  0x8e0fc2295d2e03ad008112d444c1883e040a4d5388155cb5168b07020190218565f0b4964b4b3e053d7d86a03ebf186083060481662f22dd368cc2b659c654021ed4feb164d4174f0bf4fb81d04a6d88643e6ee2701c343,
  0x1fc6a15b06a59c656724ce9b011d4cc0f078d98234929a89f427ca29409a00e8000640100985f58a0e66c2d732a044b51130620f8102ce102b4964ad160e7c17c2fb164c166d0965b6074000320262ba0d41951d335f44d7,
  0x5322342040f6420f0488ca6cd21dd209c280ba90504f9414d9342aaa2501d058250000c8040049ca04c5741a8320766cce11be8456b8112d444c1883e040a4d538815a8c1c322f85a4b24f82fb03ebf186083060b317916e,
  0x3cebe1bf8af36c18c04000064074040049ca04c5741a833366708df422b5c0896a2260c41f020526a9c40aae5a8b4583864372be1692c93e0bec0fafc61820cf6030598dfd7916e1fc6a15b06a59c656724ce08f0c075890,
  0x7c08149aa7102b45838642e6b48f82fb03ec301683004abc9364da010000190111020c5498645a47c01f02060ebe089aae026574afbeb59665457ace05a0001900800804d628399b0b5cca8112260c41f02059c20557307,
  0x20190b51130620f8102d2592b5168af83e05cd7d81f5f8c3041830598bc8b70fe9b46a15b06a4d8b38cace499d36075a9981e0f202a0a212e851908a90eba84e01d0000c8024e50270640e8089b338508ad70225a889831,
  0x81f334ab92805e49d680ec200c14de8825985d4422ff30e5adc68793acbc41291c08e8d0454d4772428040005ae0402601e304b7583186840fac4f047000211c53c446809400032009384044e50262ba0d419526a9c07881,
  0xc8024e5026021628399b0b5cca8112d444c1883e040b3949aa7102ab9838645f0b4964ab615e2c8f830e60abec181855e40200000801e2040e9c1010000190049c2020098ae01cb5d6c01e12e0fc2621f020c187e917,
  0x832bc27287132a074070971fa130abaf103c4a0802cc30eb5c081175a020a6ca1143e0fd6c0ae9a832ddcaea214174000c71c2bc42b80052603c40ace020190b51130620f8101c15a4b2568af83e02c97db0512d3696d81d,
  0x823acb815d5e21751a05e0aef105086f0ba0016ba1f07e2b83abb919a178000049ca0220b871026f9075ac5832bc161d1a32a074072dd12e3f4261570aeab85703f99ab620d10a20f248c40570000220bac500804df20eb,
  0x2006f4412cc5fe61c1e05d13cbe471bb90ae094da9b794f280e40c0090e7804000064021f20ae0093940987132a0740703f81ebd017ad70201304b9175a06f57f83c1fa0789410059861c4208283305d7815758b36508add,
  0x22f03c941275bab41829bd0da5d4129d671a4922089c13cfac2b8000640127281315d064043e482e1c57815d2e03ac482c532ab0e6cd1a1be3600e80e0821716b81e12e0fc262f45ba87c082111fa45e079572500bd6833d,
  0x400b549aa7102075572d160e0403205632a225692c99c9338201f0192271052055f6b6e4acd474207e6d19912ac3058ce15986a1b482c90e8ca07cf55481740003215d35e0a804026b5c0781e12e0fc2621f0200e583182,
  0x251384179275a04018730537ab30baaff30e5ac1286f3ace21c692024843e3c05d0000127281315c0448982003ab44ca97399c82902cd4742ba84540f9eaa902f0000642b8044d782a012728138350642b8112d444c1883e,
  0xbb3901e40536d0c0468690acd9804415080da57538852843270bb208c17c000ae01135c024e50263adf599527c074260110bc000190ae01135e0a80402706a0c85d0bcb5d6c00f03c25c1f84c43e0401ca1260c3f48bc0f,
  0x22074cacce2260816897305a17830aea0bea982f8001141bde20610000c8898205a2ab81883e60e0127282d0265cc0881d32ab514981054e204322d23e0bec0fb0c060bc964afc106b326286a15c5b8b54198346a02f4d8,
  0x5a20415381f6180c1794da5f80127281303a656674e45f00b42f0ae81e1155326114933e6a1c71be77d523cb872450318000093940981103a65667113040b44b9aae0bc2b82fc0f54d351d0aea54822e7a85f00001272813,
  0x9c817c4e0ae05a178044152260816897308106549c1a54e158320315a4c1c1f0813e0bec0fafc59220d6616e020c30182f2350da66c4ce08aa984aba19c28c81648708a0001903107c08183811102a4c322d23e0becb5113,
  0x1020756a3075a20403205632a5cd692c99c9360201f05f607d7e30c1060c1662f22dd314d406a6d217c4e063078115b304652876a708d60588ca4382c0002b8044150092566a09508d3842300006418c024e50260440e995,
  0xbc2b8044d700939409c1a8320b16bad801e0784b83f09815d0f810424c187e91781e4a0179275a0401829bd104b30baaff30e5ac30bb914217420cd80580001905e15c0220a8049ca04e0d41902244c1883e0400b549aa7,
  0x80396b8970980401c9175a06f5c68793acbc44e0de0720001902c2382b80441527e17a6b8049ca04cca81d01cb5c0f097098bd16ea1f0200e48b92805e49d6830537a5d4422ff2d6e343c9d65e227823c3d4680b400032,
  0x11054020138350660793f2383b816ce49b0574b8040072a4d5380f102040320560620f8101c15a4b24f82fb03ebf186083060b317916e350d99b4846528769d2091464bc4a502d00004c16ce42ba0b08e0ae0110549f85e,
  0x15d0667280882a1781602d07e0448983107c08149aa71020755701b60eb44321955f05cd694e499d360f8090280474782a612abee67cd474807c6faa4122bf2502f13bf4d95514aa248c85fcf570e22c020000640b02f0ae,
  0x5985b889ad434d3355acd99269d9c00b610e9fd414c84f02f01c34c6c62647c51e02600002022010000190ae02601146ccd07e0441883e040a4d5388160e040322d25927c17d81f5f8c3041830598bc8cc0040000c802013,
  0x99f3640d89c0440380f0970983f464128598400160000100101928d99aa4d5380f102074080642d444c1883e040704d32d2592b457c1f05f607d7e30c1060c1662f29b466067822000f8df229403600004004062b4964883,
  0x5a0401870825980b501a0808aad139cc89552814da665520fd4a2789d8ade894b251ea8e58822000fb54a412588ede3a8e215747822800827474712c376e0fc003ed69a8d08e489072000043b38e4b8416800010a3666ab5,
  0x7dad354a10a20f04a92ac4536ede8f0e208a0000200800e80c72ccd9269d95a2735a72a94d83f5293d8da90767c114000320100101628d99aad66cccf9269d81100e5aeb600f09709887c081ff60c6087e9172500bc93add,
  0x11c5da280460000201900401cb5d0f84c03cc1893b0502025c8bad037a2112382f5feb60e030e304b7659ccd29c3942ac1252e865623ed76f4711a07b1c522609d1e47e180aaafc680784230000103940821f40601d04045,
  0xe4add7e4bb452230993dc08a000190080080396b810098078c12dd60c0bd870971ca87c2aad81fa45e6694e5a06f57f8da55c115d9ae196649d8288448ec28529c008ca527b3ed1a61c2064f80a05199f1e136c5897e3f5,
  0xc80200851b33649a7656b33e6c82c01cb616b9ff0360888d04c29cbb4232739900404b9175a6ad072a1f0aa3f40f30605eb40deaff304b746d2ae08aecc93b0510891ce02944f13da060d3955280281464ccaa59f4ec,
  0x1e2043203107c705692c93e020d7dafc03e0fc00008008a3666ab599f3640d8222340b249a7601c1556bad803c25c260103fec18c114e5babb46d2ae08cad02283f58aa6c3051c92855413b4a07e00072a1f07f4750c83f,
  0xa3c5542e34a0580010fa1a1c4b0ddb8220000fd642cc0260380f04c250400098000100c81facc51b3355accf9b206c1111a058a4d5380f102074080640840c41f020382b48f82fb03ebf18601349c661790130000fd49aa7,
  0x1c25c7e84c03c4a0802cc19004d6ba0051a118214a456f3eea241b0840000400499b24d3b2824f1320210002e65c07a83f0000200200e5ae0402601e304b74a28da55c25c7e928200b308bad0105334a72d80ab0481151b,
  0x8ef0310a8ca76e17000008008a36498139f611e5928299a9d822a6695ca1a6252452415c0000800804d46ccd9269d95acfe9f89d67d845344a0a590470ac00145a8808c11c00004a4148949046000012894ba51e11400004,
  0x1087c69a097661740003201001146c9399a15d3a8139f611e5928201c25c7e84c03c4a0802cc190b5c081175a02098302f61c6096e92740087d6c27656a999294a0972ab02e2084133a82e00001124d3eccd4eaecd708d3,
  0x5f4518a1cf61944fd81006000020070971fa1300f128200b316b81022eb404121f5b019666ab59d4175f685e766cac030060000c80701e60c0bd6b81009825c8bad037abfc7e928200b31871825bab8437c458867702f000,
  0x840000400499b24d3b4c8992a04160000640100428d01c25c7e84c03c4a0802cc190c1817b0e04c51409ad74000b0210560206096e8da55c2948bad010419666c934ed3ec238574ea1728928fa2328e58a401b20182832b,
  0x2611e7da7604c514032d36781093325295d2e5431d051f490bea9239548e24a4b00c000040040640396b81009825c8bad037a0798302f61ca364982ca8815d4081308f3ee66a76a2543147a864ab2e68884639a900e7c49,
  0xcce442b0000100384b8fd098078941005983216b81022eb4041013400b6146c9399a0b2a20574eaad42ea089d4098000080080c8070971fa1300f128200b30642d702045d681bd60c0bd8728d99a5382ac930595102ba81,
  0xc804004026a34165449f611d3350c50d24c2ba8199a9da8928f962a4a60046a220396c2d70201304b9175a07000f2fc43ec1893b054523f4991bd10891c9410059832017aff4003ac9d9337be2498007811f0acac1ad,
  0x1cb616b81009825c8bad03800797e21f60c49d82a2937a211178fd250401660c805ebfca72000ab1542245b3790ac3305e0be000ac1c2722cf0b585e00001009a8d0595127d847a18a18230922fd44947d1111e5ec3f85c,
  0x50d24c2ba8199a9da8928f962a4a6000e5b0b5c0804c12e45d681c003cbf10fb0624ec15149bd1088bc7e93205ebfc2f9ad7810ace685f0000c8040040ac04d4682ca893ec23a66a18a1a498575033353b51251f2c5494c0,
  0x51b24c165440ae8a47e9322504016602f61c2c0de88448ec28641825bb334a728102611e7da7695528133512a18a3d435119621182b05f11e5ec2e3df2863e43f8d11b2e202b00006402002056026a34165449f611d3350c,
  0x3cbf10fb0624ec16498574533355aa751fa208941005983202ecea8188d22982f61c6096e82d2344c85824761453a7da660bf44821236780f162e9b00be000190080080396c2d70201304b9175a07000f2fc43ec1893b05,
  0x50211e7da7656abf1148560ba09a7540c7660b51a2e1234f662985f95d2e54328f5594329217d96a949491ad8ef48de010e284740e538f0ac0000203201004c072d70201304b9175a06f44228d05951117a000ac0996c1c0,
  0x818ecc16d2496b3c11a0701a0469ecc5300c510011ad6f6d7024898624018000320080200980e5ae0402609722eb40de88451a0b2a222f9263f42b93203c4a0802cc190c1817aff104b60e021f24ec15871825ba80266a75,
  0x4c000190040100396b810098078c12dd60c0bc4b9175a06f57f856100ab8f0a8d92687c93b0510804c165449f611e5922a45e3f42b932250401660c8104b60e030e40015666a755029d95aca095d2e42e82650ca3d564ea,
  0x20ed20130000100101901351a0b2a24fb08e0193350c50d24c2ba8199a9da8928f962a4a6051101cb5d0f84c03cc1893b0502025c8bad037a2125922a45e3f499128200b3017b0e16091d852000052fd32c49242f099d01c,
  0x640100401351a0b2a24fb08e0193350c50c118072d70201300f1825bac181789722eb40deaff0ac2015749343e49d828849648a9178fd0ae4c8941005983204130e99a539000554ecf00211cd39e0b4134550884a668805,
  0x2b06b43339100c0001900800804d4682ca893ec238064cd431434930aea0666a76a24a3e58a929800396ba1f0980798312760a0404b9175a06f4424b24548bc7e928200b306402f5fe5390005504c6b4334550bc11013000,
  0x100c80228d9260b2a205750204e7d8479653353b00e5ae0784b84c43e041003061fa45c9402f24eb408030e60a6f5660b0108bfc642476144c9150064cd44a8628f50d44658846525300130eb2764cdef8920b8c003c3c2,
  0xc03c1883e102705498645a47c17d96a2260816881054e07d860305e536907af85f8b2441acc2dc074d3198144468099d29f611e591c70af24d2785999ae585b391090b507f06a4ec9991451251f44615a4037513413000,
  0x382191691f05f607d8616a226b44080305e5369278139f611e591c70b2b257e083598660b72f803a698e920f5033353b0a272c4685b39109009a574b950c8b547d0ca485f52929244b20a91a4b04c00004032008a3416544,
  0x86db64a0310c8b496483e54e7c17d81f5f820d66010040c30182f23305b889ad155c074d30574eaa055aca0972a3d564b59e00ccd031e6c02340b84f09d23c168000640200228d0595102bc9300c03c102a75260c41f081,
  0x200c1794da49e04e7d84796471c2cac95f820d662d41fc1a8e94cd4ec09900c2905a99914512a18a3d435119630ac231ba4571362d121222e9c130000640100400601e204e081351a0b2a24fb08f2c8e39d299b24d3b293,
  0x226b44080305e536927ac95f820d661982dcbe00e9a60273ec23cb238e7490784399a9d82c826004db5008a272c4685b0bc04c00019008008a34165440af24c0300f040a9d4983107c204e08645a47c17d81f6185a889ad1,
  0x592204e083e54e7c17d81f5f820d66010040c30182f23305a889ad19b45b97c01d34c83c09843a893ec23cb21444684e0bc722008168000640200228d0595102bc9300c03c102a75260c41f081382191691f05f607d8616a,
  0x4c0b500b6d024109334b996aa3c030000100101300601e44c102d110270409a8d0595127d84796471ce94cd9269d94984305a805b68120aea068950c51ea1a58cc052410800032008a341602610a5a40300f062a4c322d2,
  0x2000bc93add5a0b316ab0537a208da4b31c8211d824717ac2a6488513116e3822c496098130001c62f6648260000380f04c25004c00008008a3666c934ec04c165449f611c2bcb25020194980f10210c89820382748e3ad1,
  0x58ca0a49a8e9ca0441883e040a4d5388160e0403203b0c4b49649473e071d7d90203ebf186083060b317916e35cd74168000080200303250524d474e53f6a3e58a9258d4856b80f03c25c2621f0207e0fe81360c6087e917,
  0x3f087409b061fa45c801275a0b30410e47602f43424499324a4e0851304f820b5c0b31c125a5e8d6284850420000196328205ab5c0781e12e1301321f0207e0fe8131fa45c8054492cb41660bd104391d802600002003032,
  0x52528d634c104c108089130620f81029354e2056a3075a20403203b0c4b49649f05f607d7e30c1067a0182cc5e45b87f1ae0d4d748115c2d2dce1581c04c0000400400ca496352150524d474e55aeb600781e12e1310f810,
  0x60e204322d23e0bec0fb0c060bc889ad4592bf041acc1fc1a80e9a651f2e41dad141e1194149351d39658ca3a21510e3b7307a0240e42b2e22151041e6da6558c88817c30c64cdc77881c21000008020192823df28947cb1,
  0x4c93723ca070ae00002032022a4c082a70400c41f307102191691f05f607d860305e483c234b19474405f0c3092ef10385700007591b1932a1580000403a698358886db370ca849000020030040640454981054e0801883e,
  0x321390c935d7b60b82e0000080c803011526190b503107c08183af85a4a9c409f05f607d7e2c9106b30b72b6226b440830c060bca6d01d34cab907a8e9caa3e58ca36e60f40481c8562191005619215c4e8899c8f9a27995,
  0x60e204322d23e0bec0fb0c060bc889ad4592bf041acc1fc1a8b52f82dcad968cda03a6981daae41e11a49a8e9cb28a924a30844082b9b10ce171c889d182224362f97e6c9d328098f2eb10385c00002003032926a3a72995,
  0x5983f83516a5f05b95b2d19b52c947cb9076ab823282926a3a72ca2962a4a51cc10b800cfd9fe28e6ce721b10ce5702b09d182224648c35f2ef1d62070b80000400606401147cb15252e6592829820454981054e0801883e,
  0x9652c54952404ca08f7ca20225a88983107c08149aa7102c1d688100c8b48f82fb03ebf1861e8060bca6d26a0b87b937c480b80000400406401808a93020a9c1003107cc1c408645a47c17d81f6180c1791135a8b257e083,
  0x893234eba3379017c000460c017c2f80001001a49a8e944ad555cdd0c60002338f0fa75d8008f7d28ce123c823a180000040100c82a8652c81d9800d11b22b1983db052140cdbd80be00120a457d2178000080080c947cb9,
  0x20130c12dd1fa03c099005aab325982f43e49d829175a06f4422476142082a865964a3e58ca30de5817b850660c5c6c83d0120703fc5b320050b7b550d20004238e0a08d19fbc80381800003208c17ca18f924af6cb217a,
  0xc0c80201e60c25d6b8100986096e8fd01e04c802d55992cc17a1f24ec148bad037a21123b0a5fe1556c49351d39547cb1525492519432985647c9129821a4301643b86e9cd33e1a21417b8600000c80400403cc184bad7,
  0xc80200851f2c5494a3a212e659524505288f782608c1716b80f03c25c2621f0207e032855026c18c10fd22e5508002f24eb75682cc5aac14de88296621123b0a0c617c530606003446c892660fa42581c6a617000008,
  0x444050dfcc92de2f5920930dedd5b59c20d2000020085ae041681bd108a3e5c9f812e07807cb194613425ca96a60262da220285be64b1c17a18000004566a8e6785f0000100428f96328e5c85c566a8e67ca451ca0a4985c,
  0x12f2cc0782f5ae87d82a476143f432c9351d254fc2d89a92c5494a30bf4922da220285be648bd728c91032e18db1448c8a66221ac000060080c80400f03cc1817ad737abfc420971fa2082a8653f124d474e551e0f404c5b,
  0x1b51d95711d29a1e1d6c9c17a1d4000060080c40785551d3949f0416901e00000800c7bd198637ce4723b48b4c4f9915a4089c1d400209214f9c388000112cc5eb94648819708d38db22c8c8a66221c00000400c0200f306,
  0x4446fc3000006401004006926a3a6a0315aeb604b8fd01e45d0f81e60c49d828105a06f4422470b8a3e8823b9732c5494a30bf4924a82608c7bd19871304b74099005aab32598820aa194fc4cf9ca18d061fb0ea34d980a5,
  0x848f208e86b00001804004064a3e5ccb152528e49a8e0bf4924a82608d350f785ca200c56bad801e0784ba1f0207e009b063043f48b90005e49d6ead0598b55829bd1052cc42247476c29f497e1248cc300690e21d62b06b,
  0x3e0bec0fafc61820c182cc5e45b87f4da56c1a9eba6a3dc75e608180d607047b7364e19c0c0000640100406a022074d302060ea4d0796a51f28cba4052121d40c3d40300000200803a6994986451ed99ad0512b8dcc3a800,
  0x526a9d688100c8b48f82fb03ec30182f29b49aa244793ae029ea33f09c180000080080c947cb9962a4a51c9351c17e9249504c118319ef94417288060098044b511307c08149aa7102ab96a3075a20403203b3c8be1692c9,
  0xc0000e0ad70ea040dead00f6000190600ea0448983107c08149aa75a8040322d25927c17d81f5f8c3041830598bc87f060000b5d6c09722a3f43a8000c0b5c081bd5a018000008064118929ef944044b51130620f810111
]
private def chunks0LR_7 : List Nat := [
  0x92a098234d40b94400c14324a180420810400851d8135aeb604b84c0eac187fa1f0207e07e95905e49d6ead0224401873058e0209660b048e1f1d80d112523453383228466648180002f44c4c90f8000f20600c00003007b,
  0x40c1c1f2a71027c17d81f5f8b2441acc2dcc301828fa207925c83b0205a8234b152528e49a8e0bf49272c488f27b8b39fb015304213732046c5ff06000025c260fd2a8084000060100101928f9732c5494a3926a382fd24,
  0x116000040040640c41f02060e04440a930c8b48f82fb2d444d6881054e07d860305e53697e2c9106b30b72f8962a4a51c9351c17e9225e4de4941734727022c810e605c001aec0d33622c0000601001019031022a4c322d2,
  0x9733524a82608c06079921042044b503107c08107a9354e2040eb070201901d9e434cb49649f05f607d7e30c1060c1662f22dc0ba240602ce75d03c051dc68e2202868a4e2071021cc06000004010a3e32a2046d0ae2c1b1,
  0x60bca6d26a5a9314ed292926a382fd249cb4425c8f305d120f71be6bb0389c34509e12a2f4cc28e9c8e294b7a623400004022a4d47cb9076204e384228e108000060080c80428f962a4a51c9351c17e920633df2882e510,
  0xa493965c82607622c232310853248108d05c180210000d6f500e04f67e1ac00032008020030469460440ecb1414698b506341e0c5498645a40818383e54e204f82fb03ebf1648835985ba029a13de5d07730c94444d68810,
  0x28e15c1700000c0c80400451f44251818022a4c898205a2170409e43de7681883e60ebe0322d23e0b2553afb03ebf041acc5a80740830c060bca62ca22d53693520a34c18d0796e80a3b8ba06b1e668254cb152524d4705f,
  0x3432a4358f30852741d18e05cb183135d05c000040060080c818811526191692c9040c1c1f2a71027c17d81f5f820d6628f972041860305e524d4749d31c0e889ad403b314352ae962a4a5185fa493942302e8901f584867,
  0x17a7e5d80260000101900800c06147cb152528e49a8e0bf490319ef944172884b90225a88983107c08107a0a526a9c4081d5a8c1d688100c8790ed1a65f0b49649f05f607d7e30c1060c1662f22dd36a62c054d43b8d0174,
  0x17a7e4211590bcb95f4afc2fc20184aae1ce180000040103446cb300ae00004004962a4a51c9351c17e61046a48ec0892e57d25f98495c2de39e15aae100108000080080190fa8f962a4a51c9351c17e922c604c8747249d,
  0x5fe2096c1c00aa19651021962a4a51c9351c17e921ef5205642f4e4938fa57e22b17a200f0aae29a6122aa220286fd9216f4401bc49c2c0bc0000400400c118082d037a211239c043f2c5494a3926a382fd249452e64ecc2,
  0x5aab325982f0eab40de88443e49d82a47614bfc2aa8e9ca200f0aae29a61094bf91d80fdc5bc58aa89031000064018020085af2e4fc04603cc184b84c0206096e8fd01e04c802d55992cc178755a06f44221f24ec1523b0a,
  0x2002006020b40de88446887e49a8e9ca1c037b3075a295042060733306d88b000dd6160150e00000400660a91cf7814440c90382e10df3321236e4c470a1186b0000181900403cc184b84c5ae040c12dd1fa03c09900,
  0x60c0bd7f92760ab5659a476141802f1f8760a4a49a8e0bf490349126a6034233e92fd304e04e51261897e06b85716ce11fb11a8f83808b0de535982ae1b40340000400cb616b875020b40e000f0aa079f33784561062a88d,
  0x7d2035224c99248ad110718b714cfd80d000570b7c2b78420073aae0d60000303201001147ca396218c1700f0ca1540c05012e3f40f0755ae041680820986096e85743e172881bd1088ecf7a34972b600990059809a51021,
  0x100100328f05c07a51021098b5c081825ba1d5681bd01ec1817aff0b94404223b12e3f4099005aab3259a1f24ec1523b0a962a4a518180a07bd1a4b95b0208130630ca1542b8600bd304359f808d24d4705fa49395d8112,
  0x5c03c328550301404b8fd03c1d56b8105a0208261825ba15e5cad80264016602660cb565982f37a2110f92760a91d851ef4681728823b5ff28810c9351d395490603f017a6086b01a2f4344c993888a158623a803400032,
  0x5b003c0f0970981d50f810026c187ead03044001792737ab75662d55fec14424b348e8ed8500d2c81d8dd01817a7e5c9c5b2d25bcdf80d0000196b875020b40de88403d276649f844516c0c0000100c80200651f28e58863,
  0x962a4a5185fa49395fe9901e6c0d0109c75cea08911970809800004064b5c3a8105a06f40781e60c0bd7fa8f2c81d8dd3938b65bc0c00000c01147cb90b803540a824892767d80d000010040320b8a3e884b9926a38172d7,
  0x94724d474950a004c32cb152417e6116f024c9068b0904c0281731b404c0cc9196a42098000060080c84b8fd09803c099005ab394c80f36068084e3117504641700000c010190971fa13007813200b540f2d70206096c28f,
  0x264016a81e5ae040c12dd5240b84e0888971548ca9018cb9690b091f20b80000406425c7e84c01e04c802d503cc194729260676c1f9198971552b290799484c902e0000200201e098b5c081825ba03c4b8fd0eab404128f,
  0x5c000030080080c947cb152528d40c9351c17e614e50408ed6bad801e0784b84c0ea87c081f9026c187ead03044001792737ab75662d55fec1659a476140601345b3f60b83595c2170ad5708004c0000203212e3f42600f,
  0x5e45b8c74da98aad83505c07a0240e05613a304360880bc6b4a3c2b0928801300000c010190089cae4dd61905f233e0785e0000100401d962a4a51c9351c17e614a26e6c9cd68c17f4c0cd003c9ec170002d70ea040dead0,
  0x3ebf186083060b31794c50d419db9c2b0381240000601001019281926a3a4aa8f962a4a5185f985396510261087903d82e0225a88983107c83d0529354e075572d45a2be008064074699692c93e0bec0fafc61820c182cc,
  0x5e49d1d8825bab316aaff60a15e59a47760c290e91203010972950258d4581036194c901b00009203c4b84c0263f45e90059812400004064a3c089130620f810307526a9c4081d55cb51688100c80e8f20865a4b24f82fb,
  0x606c26010c119c7d109bac04c0000300406402147cb901b2e940c9351d256884b152528c2fcc20920980dce14f53655ad167cc9ca722907c8f8e922d75b003c0f0970981d41721f0207e432855026141830fd108b40c1100,
  0xca3a728033f6159d60c108400002020226b4507c5d8a68801b0000100180228f9472c65c80d974a0649a8e0bf39651292a2130a4a84904cf8df25448f93900dd1606c04418a0f414408ff29303a4d0321a632a684cd2c9,
  0x9cb28947ca3414fe8d04f63b45d02109f0b800cff0569c85282100004044d68aae06c0fc44b910b800003032022a4c3216a040c1c1883e5f0b49538813e0bec0fafc59220d6616e56c44d68aae51d394213a906c22421000,
  0x5e53143516a5f05b95b2d19b46995728f962a4a51a8e0bf492728033f60b4ff1b30ac11a720c111227461bae0bc81c168000080c804006022a4c3216a040c1c1883e5f0b49538813e0bec0fafc59220d6616e56c07649a8e,
  0x5a4a9c409f05f607d7e2c9106b30b72b6226b440830c060bca6d2ae51d395478c10dc2244eb275f2025c99901e6fb9c19380bc0000203200c0c408a930c8b496482060e0f9538813e0bec0fafc106b3089ad403a04186030,
  0x5a0001900800ca3a67ab581e0c408a930c8b496482060e0f9538813e0bec0fafc106b3089ad403a041860305e53143516a5f05b95b4e50bc159c88162d6656720eb5d41842f00000801819011526190b502060e0c41f2f8,
  0xa20702b42b0dc2244ea206db13d4819523e99e6e109414d3a6a04a050d75e81a1084000020320100c408a930c8b481030707ca9c409f05f607d7e2c9106b30b701d34c83cb549351d28947ca308533d5a82d0bc3c084c05,
  0x2dc074d320f2d4a4a54cc140a681594050bc0000200800c0c808a930c85a8103070620f97c2d254e204f82fb03ebf1648835985b95b1135a2041860305e53680e9a655c83d47cb152528e49a8e0bf4927282d362dcca383d,
  0x11509053121708f20a18600000101928151f2c6518110620f810307526a9c408100c80e8f22d25927c17d81f5f8c3041830598bc8c705e0921082480006401004031022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc,
  0x5ba49d0fad81a2228698607944648546d0e20000203201103c0f30612e1316b810304b747e80f0264016aacc9660bc1708443e49d82a47614bfc3aad010415432b240d21bdbe36e3841b0004cf9b2a6d3e2b7a3a18c0006f,
  0x43e49d82a476142f51d9f803128d40c9351c18d5ac0f0eab40412d89625b4cc86c0521426a07175a42904bca2e8c2de807b0d80027309ca881ec0003200c02249a8e01e1426a01e60c0a44b8fd09804c802d5598b5c08182,
  0x5f30921e8de07ef900dcc64ba06c0000800c0c80986543f24d474a2648eb4148509a90f5049607a064dcf41614c22c0000400c0201928fa212e406cba04c1240f30612e1316b810304b747e80f0264016aacc9660bc17084,
  0x5f222c0003f02ac64468000100101906c51f4425c80d9740982481e60c25c262d70206096e8fd01e04c802d55992cc1782e10887c93b0548ec285ea3b3f00617f8755a0a044109394724d4706356b03d6c07b116b843788a,
  0x9720365d02609207983097098b5c081825ba3f407813200b55664b305e0b84221f24ec1523b0a17a8ecfc018946a0649a8e0c6ad607aff0eab402acb15c23443788a0e218212069480dba723e638409c9f12c6780600008b,
  0x4c1244bad71fa13007813200b305e82e03cc1817aff0ea041681f850220849ca3926a3831ab581e6096ead59662110f92760a91d850655b13943601b11a22c0c32475a1426a10a9fabaaa211a0300000403200801947d10,
  0x9803c099005982f41730605ebfc410930c4bf251a8e0c6ad6079825bab565988443e49d82a476148ec32cb152417e9201837f2a660a2222ca1caca458b6c91f49ba5c21bc45121848060000320080200328f97344006cba,
  0xa042a6a018000010078550de1c5ba8270000c80f30612e1316b810304b747e80f0264016aacc9660bc1708443e49d82a47615155fc83f03600019004010a3e5cd1001b2e8130495b0b5c3a8105a07000f2819267e04b8fd,
  0x9460365d281926a381306356b03c248971fa13007813200b305e82e03cc1817aff5ae040c12dd0eab4041084476154329f843eb6272cb152424c3101802916cfd9ba85606d4804127d304e133c29aab86d0c704ecc1d68a1,
  0x980b90f8103f004d830fd1086088002f24e8ed6eacc5aabfd82cb348ec280c0278b65bd111bf0300000228f37409cdfa222b039a15bc210042d57027000010dd28f2b85bc35c2b216201570270000c80200800ca3e5cd10,
  0x1e04c802d55992cc1782e10887c93b0548ec297f8755a02082a86551f28e58c9351c17e59292a49396511bf9533051115822ca41591598b615d1608f8aac00d993709009800004064a3c06cbaa212e4130495ae03c0f097,
  0xda728e7b1e71e364893b00c00000300406439aa201e098b5c081825ba1d56800f0aa0b84ba8e9caa4890937090574369b439515548041a42c78e78d98921fc9297e786124000060640200201e60c25c262d70206096e8fd,
  0x200301e098b5c081825ba03c4b8fd0eab404121f05cb6249a8e9cb28824863520180248000640b80781e60c0bd7f84c5ae040c12dd8aa6ce148481004115706300002003004525486a2055a4924d474e50824f82415d,
  0x28618c003b0600448318000640200200609924c9f00f51d3942081e60c25d6b810304b747e813200b55664b305e0b84221f24ec1523b0a2debfcae0755a02082aad878046473c1c6b8ab84f25675a36a3820662933096060,
  0x200b55664b305e0b84221f24ec1523b0a2debfcae4553670a5e00801ceab8348000100c802013200b542a86552524d4705fa4818d43ab22b2d4d8004b0ae18c00008008a4a49a8e0bf492908631a22b43e89283e465c1bc3,
  0xeab40410559472c540c9351c17c0c4b23f0b61495249cb28a88026302570b7c5b458070bd88f093298319370d2a4020860a4257c36b1e1b4365573b00fe39c8917e2cef0c0e00006407983097098b5c081825ba3f407813,
  0x9ca8b0049fb17a1d5680820aa7e16c292a49304c095c2df154248630832988586055c57c368da63c098000060640200201e60c25c262d70206096e8fd01e04c802d55992cc1782e10887c93b0548ec2947cb901b2e85eaff,
  0x598b557fb0596691d8501c3f609d16026521154b7a2237e070000060640200228fa2128e58cb901b2e940c9351c17c0c4b203c0b84230612e1316b810304b747e80f0264016aacc9660bd0f92760a91d852ff03809c4797b,
  0x51e0365d4b90380441883e040c1d49aa7102040322d25927c17d81f5f8c3041830598bc8c701c00001804004064a3e51cb19720365d281926a382f8189653956b80f03c25c2602e43e040fc01360c3f4421822000bc93add,
  0x5206552c52172cfcdf70c11129249c3e678030c999396000b4004296da0541380000c01019031022a4c322d25920818383e54e204f82fb03ebf041acc226b500e8106180c1794c50d469907a8e9ca57c3739604c00002032,
  0x68e129a2b5a1e0124000080080c803031022a4c322d25920818383e54e204f82fb03ebf041acc226b500e8106180c1794c50d45a968cda34c0e97c2ae51f28e58a810bc83e49a8e0bf2ca72ca25240b4430b30ce51c13027,
  0x51f28e5885e926a3a729ce04c108598260000c8020060100440ec9351d394ca9a641e51c103070620f97c081526191691f05f65a889ad1020a9c0fb0c060bca6d2587e6a417e2c9106b30b72920bf4920e138492f0266139,
  0x60e0c41f2f85a4a9c409f05f607d7e2c9106b30b72b603a69889ad155c179078270926540a8890ace5859849000020030040640c408a930c8b496482060e0f9538813e0bec0fafc106b3089ad403a041860305e5314352ae,
  0x74699692c93e0bec0fafc61820c182cc5e45ba6d2b605a6c4a3826092219100422c81d99383d0a2159b689d112a40ca8cf7e73720791f2128297cb4e9a8e1c251a16ba098000040640200349351d394a3811526190b5020,
  0x9caa402093e05aca025b240dedd5b59c208400004006926a3a728410ca344633ad6482842810a9a80b4000320080200328f9472c540c9351c17e59292a493940896a2260c41f02041ec1c2f29354e2040eaae5a2be008064,
  0x75a118850c39fb0980a000010018194e401e25c7e81e0eab5c082d0104130c10130cb24d474e5650c714399608cfe4cd8037a0c644e0490000180449351d3959206f1141c0e11dc6d6db81e83d000018020080aa19649a8e,
  0x2f40f40003200c0100401e60c25c262d70206096e8fd01e04c802d55992cc1782e10887c93b0548ec283aad0104bfc498550cab6147cb152528e49a8e0bf4911101437f299100429c80f41485009733e6a2b50923446c8e4,
  0x110308258000709f14a2d907000267cd95369f14a51d09200004006926a3a07ca656abd667cd97daa6d4ba78a3a10800004010a4a49a909824f83282d084ca207cf6096539920781a45195702d000078262d7020609fec5b,
  0x82412df30390de3299db0227e0e4000080080410fbad660820528da11cab81c94d072000030080088d00821f926a3825a064113302b33014a368472ae072534258005c21bc6533b294bc49f85600002249a8e75b14c6503f,
  0x46c81a2e84b00001003008064a0649a8e0bf2c8210494e8ad5494c105e2110f92760a91d852ff0264016aacc0aa194fc010a4815dd8112073351033ad5c21be22b7514c484e1063072000040063f004140c9351c0e270a7a,
  0x36a402093e05a1081c8509a812dd6a06214ec1750c601a0000203200c02249a8e01e1426a01e60c25c262d70206096e8fd0264016aacc9660bc1708443e49d82a476141d5680825b0a482fd249caa3e880d11141c5d822c,
  0xe0166a4ee412050000040640180428f97344251cb15240365d281926a3a7285fa480625901c04cb5d6c00f03c25c2607505c87c081f8026c187ead0304400179c0104b75662d55ff2cc5e8930c4bf00a03d4167ec049ba,
  0x52604c0704c12e3f4802cc03c1d5680825b01543290a4120626eccf9b20717a8db66009800004526155f6838038000040045260384b8fd03c1d56808209804c7fadd0aa1955aa74660d346d14d55c06000006020a4c072d8,
  0x4831b524c7636c83611c564480700000894524e4a4a3512060000060100100829301c25c7e81e0eab404104c0263fd6e8550ca87e49a8e75a0519202692535266272410072774d956a061981071b4ab80a00000801804010,
  0x925352660504111b524c7636c611be4233aa311ba81504c000190060101084506f020a4c0704c0263fd6e81e60c0bd870971fa401662e143e49d8282e5feb603aad03802115ac9351d288400d25f93b869c929a933277a08,
  0x28b843788a038ab8a682609a519a6aee0f034cdb49c9a93310446d8ec9240a0000640100300829a0414980e09804c7fadd03cc1817b0e12e3f4802cc5c22c01708443e49d82a47614bfc3aad00aa19649a8e9cb27e770d3,
  0x1019008062045498645a40818383e54e204f82fb03ebf1648835985b80e9a641e5a9029a080a070000320080180401808524d470494e8ad406a1f020a4c070550260784b84c0ea0b87fb061fab7417927200c397facc,
  0x61820c182cc5e45b80e49f9dc09a028f0346580ba4929a9330c704f0b8d14a392c38cd39e381a028000190060100c408a930c8b481030707ca9c409f05f607d7e2c9106b30b7018926a3884a0a9a8138d1b456b439881026,
  0x5f607d7e30c1060c1662f22dc09a028f0346582494d49993bc279e868adb89605269c0b4000040640180401808524d4704956b394068145ae044b51130620f81020f60ea4d5388103ab5168864076699692c93e0bec0fafc,
  0xc80ecd30865a4b24f82fb03ebf186083060b317916e98a098354050ce5d0a38368b08c4130000080c80300803010a49a8e092ad65100d3e4008fc2d70225a88983107c0818381c526a9c4081d5a93b8321b134cb49649f0,
  0x43e0414980e026b600f0970981d4173061fab40421272001a1660bd0f891264c92938889048d30824f82cc6d23a0a589826000018020320100602149351c1255ace55ae044b51130620f81020f60ea4d5388103aab96a2d1,
  0xc02002018926a3a72842092ad41681404c0716b80f03c25c2607505c04032855026134c10fd5a02116e9001041a1660bd0f891264c9c4441049f35c0b2cc1898da28cab80a00000c0201681403124d474e501b27e77026,
  0x5c2111a06f5fc0e0000320100100829301c0b80f30605ebfc4b8fd0eab404104c0263fd6e8550ca87e49a8e75a820da82d6603695714d67cd343a0360000180229301c1d4260555ea539a682d0000200340f7dabd413000,
  0xa354754a84b000a514dc15a3ab102100000d3766ca72529056092c407a000032b55eb3654a29b8254793d03b00002249a8e2fb03cf782656b44a6ca9b52eade8e8390000c80704c0263fd6e81e60c0bd870971fa401662e1,
  0x261356c01e12e1303a8ff3f23f5682dd200209660bd0b8a482f857a0d4916321d760134000080080414981301c1304b8fd200b300f0755a02090fc9351d25658aad964a702352358c870723b00b8000022920bf4582b000,
  0x5a4b24f82fb03ebf186083060b317916e80a3c0d197468b3327792c3d0d380d05278edb8e283a0000180449351c0600a49d92a0341c83b09a0716b84d00001804004926a380a49d92a0340c0390760f50f81052603832855
]
private def chunks0LR_8 : List Nat := [
  0x7487c0829301c1942a8130a0b600f0970981d47f9f91fab416e900104b305e85c52417c2bd06a48b190ebb00280000203200c02249a8e0720ee512d70225a88983107c08107b07414a4d5388103ab516886407413ced1a6,
  0x38eb49649f05f607d7e30c1060c1662f22dd368d1b6049e0fcca0ed6d0d242402b23d0341d00000c052574a09253114e8390000180a2815049124e49d3bc11e590140000200300401b24d470180292764a8390760f426cee,
  0x26b600f0970981d41720960c3f4992d01080bc939001048bd872cc0ba34c36acd0f6eea390e321c479c183d00001003032010a3a66a75998ab2a20479f72c96b8112d444c1883e040c1d49aa71020756a2d10c810c271d2,
  0x96544a84aac5253c01ca759980f56b83a02244c1883e040c1e4a29354e2040ead1086138e91c734c681b6833024d7a1483f07200003032008021474cd01a0526454408f3ee84a920729d6664b955944a5021f0208014980e,
  0x3d09ae1d0570000100a4ae50f2e406a92a114914485f92813400006008052572879720364e4c4512a4a84048000018020390292ba502b59bb33d3aa9f9894914903d000020030320080526454401b2d65cca051c11e7dccd,
  0x81f39406cb5972b5c0896a2260c41f02041ec1d49aa7102075572d45a2be03204e34cb49649f05f607d7e30c1060c1662f22dd36a629a356c1aa02b6606672d278570a8dd0e887d3aeca5b808640a09e7828904e00284507,
  0x964a7c2e00000802266814972a264a04c2a6b081708403cc1893b0548e1d607cc8a880365a97d7ba23d174553d4ee452c7697e4748d3d95ee8d02b800452905ee85400001802032010052504ae53a0e41eccd09b48c24287,
  0x53e31584ae51f2178000080640100a4a004e0414980e12e04c260fd200b306982e10887c0f30624ec152382f5fe1d5680825b07007fadd95ca741eccd0904c9048550732e406ac22a74482a2fc1007855714d30815d15495,
  0xeab402a9b63d4838c245c4608de2986700001019008026038260971fa4016601e60c0bd870b005c21093b0548ec282a865660ee48b1ea0c60000440f5289fe0a86200001156cd952ea515fd1d0c0002a21724542164a9db,
  0x1b3c00980e09825c7e9005980798302f61c2c18502e1081d56c065029322a217d22ccc83c00aa24439eeaf744a8d22abd92080280003200853408293026038260971fa4016601e60c0bd870b005c2110f92760a91d852ff,
  0x1400003032026038260971fa4016601e60c0bd870b06140b97f8849ca0526454401b2d40500135a1a03586c0f62225f801001061caa3407e3adec86c0005805d86b000ce1e00150d2000019b3208ce0340000640100414d,
  0xc0c8020080733940681496b2e6574a0990a741ec0f99aa1c2404da4609d0f81052603809ad803c25c2607505c3fd04b061fa4c9680845ba0bc93900104c3982acc48e34c2e4f00bc18c528da1aeab9dd001a1047833c76,
  0x200004006064010a683105c2116ba1f03cc1893b0548e03c17aff5b0041681c0029322574a007202a6a29f97324a6627581e18259222304b742aa0801b448a98570a86117e1e104e0000200843ea483186714b1d807000,
  0xaa1950421f01b2d400aae1b4cc1dc8503d51640080000c0100403105c2116ba1f03cc1893b0548e052644ae9400e4054d453f2e6494cc4eb03c304b2444040c12dd41003c06d0999b3965a8279e018c070a51ae471dd001,
  0x60c608422d020049d6ea34444209662d5002b84680ca01d1d851a49777130fb0010007a90720d8991584d08f75c038000060080200a4c895d2801c80a9a8a7e5cc929989d6078609640c4170844448d16b81003c6096e80f,
  0x24048000320080200881d34d03c409da5261901030741e5aa02b664140cdb800e0000181900801524a662750733500a4ae940a7e5cc0f0c12c8314e14fb05406d09a252d66417d0625696bad801e0784b82e43e04104013,
  0x6dc78c0080012e1307e9320240000903100225c7e801000020030320292ba500390153514fcb99253313ac0f0c12c806cb59901300891307c08183a9354e2056886409e768e3ad25927c17d81f5f820d6616e01c3b85db39,
  0x4d63ba1d138046d140500000c0c80400d0292d65ccae9413201c80a9253526629f4eb03c30512964004090112260c41f02060ea4d538815a8b443204f3b471c962d25927c17d81f5f820d6616e01c3b8ba34e0340cc293c7,
  0x3ed1d8a54cc76828c0700000c0101900801a0525c801944b0a892ac81f24d44c9c0312d6574a0990044b51130620f810307038a4d538815a2be2788100c813d4fad25932c8f81c75f607d7e30c1067a0182cc5e45ba6d00e,
  0x48e03c17aff12e3f4099005aab303a8105a02096c1c0304b742a80d0292e400ca258544810aac81f24d44c9c51c0626454496b2ba5029f0848211a4b29c28895e3dd82a905172fc1007855714d30815e29ae10de34c651ea,
  0x80284b8fd09803c099005980783aad7020b40411825ba0b84221f01a0525c801944b0a890215b0ab249a8e0312d6504c89a925678a091a6888318da1aeab97b946030000190040100180502e108b5d0f84c03cc1893b05,
  0x1a604a4900a000010190060100340a4c89412ba5c80192728944ac29380296bad801e0784b84c05c87c0801360c6087e8842000bc93add598b5582cb348ec280c29f01d426590e6206a491101b3faffe2e18000200004006,
  0x93a09941222594050000049472c551a925643469230077a4480a00000c034094925b0b5d0480a01400000ac05821140700001124e5126801a0000400612e3f42600f0264016601e0eab5c082d010487d6c2171c0b01dd4a2,
  0x1e04c802d55992cc1782e10887c93b0548ec283aae1594bbe7b1760300001900800d3344b8fd09803c09900598004228e05aeb610b80e5aa0783a8105a0208c12dd60c49e4e4c905c2110f80d774b863b92302894e39200,
  0x3cc1817aff12e3f43aad7020b404104c304b764e492992910420550cab600080d02801c8502d69a11d17a000889ce5934844446875c4b004d540c32b62c1646d1ad55d2649e0140000c80401e60c25d6b8100986096e8fd,
  0x88911178971fa401660e05aeb610b81e60c040c12dd5ab2cc17a1f24ec1523b0a5ff2482a87521406170aca5df3d9f681736b3e80b8000080197baf6246369570f47e04064cca7278015a40180000c80400400d3341700f,
  0x42e0396a81e0ea04168082992450c12dd60c49c74a4405c2110fccd56a4b40a4cf9488014122202eee970aca8ef1ca76240028000190060100100080d0253241708409803c098e9228114054cd25a052522225052715accf,
  0xeab5c082d01053248a1825bb2724924405c2110fad808a85c7000a028a389f4e593a09820a82444b2a553ba2142843688818e0955716029ad943c050014000030320100040681208a0284b8fd09803c099005983816bad8,
  0x3cc1817aff12e3f43aad7020b404104c304b742a8655b0824850265940509f3de99acad5a80799e0500000600809a728a10da2202c8c704aab8da94d94ecf0e1014000018040040020340900e12e3f42600f0264016601e,
  0x5c0490f8100266087e8844893264949c5a04016e914104b300527142d2754122202805c69aca04c0280000401001800a7193a03a64bba1c12e947aad1af3c25b4dd9b218d5a2785770480b8000080c80300801f3942082e,
  0x195aa759ba05c001a32c609a1c89f0280001900600802808881062a4c322d2002034e62829ca0415382007cc1cf82fb03ec30182f2592bf041acc27124a4e13434658c1343913e048000060020356b80f03c25c26075,
  0x295075818850240000203200c02005031022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc2dc041860305e4074d31135a2b509c20f2d400406a823980480bc0f80a27c3788a1dc0521ccd499813c9634e0340aa28012,
  0x6069624a0429c29f4984155e22e00a0000080c8030080140c408a930c8b496482060e0f9538813e0bec0fafc106b3089ad403a041860305e53143516e34c4e10796a0020340949d50272c7401799103e02d4413e1bc4503c,
  0x9c29f60a99a170e080c000008020190060140c408a930c8b496482060e0f9538813e0bec0fafc106b3089ad403a041860305e53143516a5a3368b71a65f04e10780101b2764aa813963a00bcc881f33602d444a80f07bba8,
  0x393c258856062045498645a40818383e54e204f82fb03ebf1648835985b90796a9c29f40e9a681f054cd40942644d6a0106180c1794c50d55101e05b5f0ad957018704375d63270040840027f4f10540d8000100180bc0f,
  0x100180080d505322a2271062045498645a4b241030707ca9c409f05f607d7e08359844d6a01d020c30182f298a1a80bc0f2e85801e01b9c29f60a82117452928821000018190040100056080d4e205d414c803736556ca3,
  0x6401804004002035388145053207300a02220418a930c8b48e60120b6b04082a70400f9839f05f607d860305e4b257e083598be089ad403a4e010c923463bcb1caa872680144f06a0a3e58cba342978d592381c04800032,
  0x32a0866681b4b1365f740b55a008144ba6b06ac1180000c9c55aaf59b29e15dc120420001900800801800a719ca028188115261916902060e0f9538813e0bec0fafc59220d6616e03a6990796a01a04a0293402f27009000,
  0x2d444d6881054e07d860305e53697c01d32a961e83374a22e813800064018040040029c67280a022a4c2d83107c081838810c8b48f82fb2d444d6881054e07d860305e536964afc106b317c01d27003664c92939274731fe,
  0x9e00b47d83307e054440a11843281c800742e91190330000c8030089a9394188115261916902060e0f9538813e0bec0fafc59220d6616e61827c14251830da05d19005a000030329ca0c41f02060e04440a930c8b48f82fb,
  0x1b2764aa814152aa51860072000040120029c40500d046a040bcc881e0e40dc954152aa51860046000030040100c80080d046a06645444e205e078129ca02808a930b6b04101135a2b526cce155a9f4984a382a81505109,
  0x4204800008008018190230240053880a022a4c082a70400c41f307102191691f05f607d860305e4b257e083598be00e93801b03cb00395047326401b9b338556ca39628282f9a19a868cce4394bc9687e01200001800a71,
  0x592bf041acc5a93143516e56cab80e4f051f2c5b9a920bea413287737473a90b271c68c51422b8d5238889237d40e4000060020355aaf502f33e6ccc993a1153c282824a5d5ccaaa3ca6c1180000c00406a7102405e64c9d,
  0x5e52482285a3560e65504e346da01c80000c020020320153964e1fe022074ca938002035414c81cc0818383107cbe040a930c8b48f82fb2d444d6881054e07d860305e53680902399a961f700234c83df98450b5510e6268,
  0x6402266c0f062045498645a40818383e54e204f82fb03ebf1648835985b80e9a641e5aa02b6804e01c1e8000640180400101aa080902399a9a005031022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc2dc04186030,
  0x5053200dce10729f60a8e6a8802808881062a4c322d23993353440f9ca0f8103073e0becb51135a20415381f6180c1794da592bf041acc5f00749c49495528cff1954b0a3df7512004168d583d3465826a37009e0f400004,
  0x6adccee07739cc9e1601811002c0000400c0201901c9e103e72831022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc2dc074d31135a283cb5405414424168fb066054440a15e2328168000640200200602408c0080d,
  0x800406a8299006e66a680393c147cb10ad3853ec159b351008881062a4c322d239903e72ac9040c1c1f2a73e0bec0fafc106b3089ad403a041860305e53143516a5f05b95b1a65a2ab90782d2e85801e19a81202db481a,
  0x99a9a20780a062045498645a40818383e54e204f82fb03ebf1648835985b80e9a6226b5006a8299006e708394fa4c20a83d0393c147cb152417c2b5240161442c3526d24b0a6166335331b304a682d50f700b0000c803008,
  0x5e468c2736805a000020060020340900b51c0b2a2047964a08050115260424a4aa946a3e89509074a4a494c3988a740a0000100180900a00203411c0f0172764acb2028a054e20a08d2a94f80b0000c80200601000409023,
  0x9a30e4ca8287e6d248d00e00001004032062045498645a40818383e54e204f82fb03ebf1648835985b98601d34c83db40287eaf55050390000c804031022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc2dc04186030,
  0xc802006010050050111020c5498645a400406812016a381654408f2c8e6282040c1c1f2f83e0becb51135a20415381f6180c1794da99a99d5a843592bf041acc03a6989c20f92527007045402168d582d07268078163,
  0x60b317916e9b531435012016a3821ccd058ad533d4408f2c9411cc0280393accc9ac9f4060397eaf550500a0000201654423c0a1b03491d60e4000040100c81654499aad4d31a034658cce4f68720f12d3637b4fd80600c,
  0x7ca9c409f05f607d7e08359844d6a01d020c30182f298a1a8b71a65a25ac1fb380800dc1ab690160000400400c0c80080d014044b51130620f81020f60e4e149aa71020756a2d15f0040321a65a4b24f82fb03ebf186083,
  0x5a20415381f6180c1794da03a6997c20f4b07f8cabf301800004006064ad666a8e0020364aa8299006e70d441f604440831526191691cc01505413c9c016f404e0c2830328058000080c95ac15062045498645a4b2410307,
  0x5a20415381f6180c1794da592074d320f002035faa0a40a425eacf656b33547495505322a201b1f73840649c4fb054058167420cc452322490624389d01c0000203200ca3a7283107c08183811102a4c322d23e0becb5113,
  0x99aa380080d92aa0a645441f606e67c0f0620f810307022205498645a47c17d96a226b44082a703ec30182f29b4b260a80b02ce841988a4644920c48713a02c000040100181903107c08183811102a4c322d23e0becb5113,
  0x673184dc00e000010040060640c41f02060e04440a930c8b48f82fb2d444d6881054e07d860305e53697e2c9106b30b701d34cbe10780101a03933ccd80aa39051099cb255414c803738405a7d938960cabd001600004032,
  0x2ca048000320080200301154e0814983107cc1c408645a47c17d81f61802c141135a8478b52d10200c1794da5f8b2441acc2dc074d32f841e0280080d23e99da740f99b0140d02a13ea39053e69bb06272c9506a220e6147,
  0x432740700000c00406a8e01805e4e0140000c802008062045498645a4b241030707ca9c409f05f607d7e08359844d6a01d020c30182f298a1a8b71a641e5a80080d99b0140e36651c9a1054cf92b3c01a9cc51e145b9b68,
  0x41e005338145580b2785440253ec21d12072168d5bf56d00140a00000c0040682302e0864e8120000c803031022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc2dcc3089ad40020340582801c0480a02c07210c11817,
  0x5e4074d320f2d400407494946a3c0a4cd80aa393400c9e0015b302a9baab68905a356da0028000640100400e946a3c1883e040c1c08881526191691f05f65a889ad1020a9c0fb0c060bca6d2fc59220d6616e03a6997c2d4,
  0x5f607d7e30c1060c1662f298a014d18ef2c60392201493b3ec23cb200a000f800a002035411cc79c0500000a002035409cb79c0380003200c01004031022a4c322d2040c1c1f2a71027c17d81f5f8b2441acc2dc04186030,
  0xa880294722f4000582ea220da1ed011867b314c71b830044cd8817d052a3e5181a000019412814892740b0170000127d847964058000082e85da7b0140000c80300402244c1883e040c1d49aa71020756a0100c8b49649f0,
  0x5c03c0f30605ebfc6b0971fa130099005aab301485030cba88d3d27042a4118000100040681799004a6684ca880291193e7020840000400ab616ba0912e3f42600f026401660d303c1d4082d01040b8423060020340bcc8,
  0x2503e72d4403cc184bad7020130c12dd1fa03c099005aab325982f05c2110f92760a91d850145fe3583aad01041543280a44406de0ce12b019810c949389f60a99a046cc1880da004ab9fc94d9c6411a4023000018194e1,
  0x9ec0a0000320100140f30612eb5c0804c304b747e80f0264016aacc9660bc1708443e49d82a476140517f8755a02096c00101a05e6454423c3b88540f9ec048b0a8e400058c305d766b9013800064018040040020340bcc8,
  0xea02a553dc2e48a842c9d92ac0c211869c29693e87a82a0b00003200a0b80781e60c0bd7f82804e25d6b8100986096e8fd0264016aacc9662110f92760a91d850140ea0040681799151005016034889ee01a000020b0161,
  0xea041681c0304b74098552e421514b03042bf0c349410078414aae67c534198000640200300101a05e6401a02503ea200503cc184bad7020130c12dd1fa03c099005aab325982f05c2110f92760a91d8501404ebfc140d6,
  0xcab600080d02f322a200a02809c140d603404a07ccd4d00b069a090460cde09580ccc0c1086d404220c3494706ee812829266cc8be809012000190060092740080d02f322a202e01e0798302f5fe3596ba1f09849d82ad8,
  0x5ebfd6c075020b40e01825ba210098970020340bcc8a88028b922a10b274eda29404bf1c1b9e1003d1570140000c80200800a079830975ae040261825ba3f407813200b55664b305e0b84221f24ec1523b0a5fe1d568082,
  0xcc08c0000900a03c0984c27c3b24a31d0a00840000800803c4b8fd03c1d56b8105a02090fad80020340bcc8a880283687b40422071b83774f650b21726744a88a8f0340001900600802402ad743e1300f30624ec141700f,
  0x1a60516c2d74120040681799004a66a6881f3940481e60c040c12dd5ab2cc1782e10887c93b0548ec283aad0a880280d06c9c66d011c18042e05898660a01a62c8020040000400101a05e6401299a0141700a92a085c0b89,
  0x20020055b0b5d048971fa13007813200b306980101a05e6401299a9a20780903c1d4082d01040b84221fa88028012348301b43da0211038dc1bba42c85e8938751e3ce888020000c80300800a25c7e84c01e04c802cc,
  0x5aab316c2d71a68240111e0340850b2174174480100001025c7e84c01e04c802cc03c1d56b8105a0208c12dd60c49d0fbba8ee380538a6a220840000800803c4b8fd03c1d56b8105a0208261825bac1893a1f7731d85281a,
  0x60a91c4b8fd01e04c802d50ea04168082304b742a865a880288f029028cc1ee0da468aba67c1829a809a6ceb5540840000899a9a16c2d70340850b2174174480d0000640200080d02f320094cd4d00144b8fd09803c09900,
  0x2503e7280900a0b8422d743e1300f30624ec1523875020b404b8fd5b1510050210344280a3dc4690607d86d0f6808443c07a038cac09073c050000320100100080d02e00a554c802503c0480505c2116ba1f09807983127,
  0x60c49d8282e10803c0980101a05e645440145c9150853b608c0003205c2116ba1f0980798312760a91c4b810304b747e80f0264016aacc9661d40080d02f322a200a5def70b90853b608400006010010190020020340bcc8,
  0x8525401000064020030140020340bcc802503c01005a881bd6b810098078c12dd60c25c7e80f0264016aacc5c2228c3023594b601090a99a0243aad09c232ca0af127c3b08d49c7e49f5261b482b3180a0005ae87c2601e,
  0x64010028970020340bcc8a88009472d75b03f42600f0264016601e0ea04168082400175010d305c2111786d0f638c052d560c49d0fa098e4479c18164440247993373cf00ac0120000200080d02f3200940f0052a80a01b
]
private def chunks0LR_9 : List Nat := [
  0x304b756c00a2faa3e58d11a70a49592179d9491dd10a40cf71dea341b2bd80a00000802002ad7004801470971fa13007813200b300f075020b404121f5b00040681799151069a090ba0490117d51f4469c21777404800008,
  0x5fe040c12dd12e3f42a8755b0028853dc036369573654680667b3ed36ab4d9f019000bd98b019036000040040240142600251d334a72b50020340bcc805c212a201644411d6ba1f03cc1893b0548e03c4b8fd0ea04168082,
  0x1225c7e84c01e04c802d503c1d4082d0104c1893a1f0140500cbb30da1ec71c7223ce0c7993373cf00ac0140000c8020080240142600251d334a72b50020340bcc805c212a20164453ec04ad743e0798312760a91c0782f,
  0x3cc1893b0548e25c7e80f02640166075020b40411825ba1556c00a028b34703b3a241168610a51e9d5033dc9634466b01b564365020224fa355df4121b8050000320100040681799001417084a880080b2225ae80117a8e,
  0xa880080b2225ae87c2601e60c49d82a4701e0bd7f8971fa04c802cc5b01d4082d03806096e80a214f704508c9ecbf0daaee3c20640000800c01009005098009474cd29cad40080d02f32017084a88059110475ae8027da1f,
  0x64020020140020340b8129553200282e10951001016444b5d0f84c03cc1893b0548e03c17aff12e3f409900598b603a8105a0700c12dd014f704508c9ecbf0f08725dc06c000320100100a00101a05c094aa99001417084,
  0x2f322a200a00ab5c0781e12e1301721f02004d831821fa2108002f24eb75662d55fec1659a476140240128e45e8000b2220252a80a2e10331c88d01b0453da68ca711514cd69ea781174af977800008000d228cab811000,
  0x13e228a52685aeb600f04c04687d0421760d164939f38ef1d93180900001804004002034014929989d6078ee13f334a4a6851c02c212d703c132708103049f56ec150443289fcf051f2c42f8d1286c08028000640200080d,
  0x13e228a54cd51d394a48ee00b252550090220c41f02041ec1c9a1fe018a4d5381d5f082003a590c8698cab0e72c0c0150a35e4d99661af00a000030080080040681795400a494cc4eb334a4a8e81f28c3028fa25322a206f,
  0xde27c4514a22608005ad1334e081f95d1d61840900000c0101900800a0080080d9253313accd293250048110620f810307018a4d53af84b247c3204f61cd38150090000180203201000406817991510014929989d60786f,
  0x295334a4a8e01210a70a7d82a328092d701e0784b84c0ea0b81181041004c1c3061fab408015805eb557f8d6184e088d19a7e502cda24c98c02400006010004068029253313ac0f99aa38a48429c29f60a8ca00a05e64544,
  0x526a9c40ad4020190ed2d25927c17d81f5f8c304180e060b307f2f201200003008002034014929989d666a8e81e05e6454413e1bc4514a00a026550210240140000800c0c80280101a05e6454400524a6627581e1bc4f88a,
  0x234411f980e0000180400400a0080080d9253313accd29205e550095ae03c0f0970981d4080650aa04c281821fab40802dd104b31980da1b6ab9a694d012000030080640080080d9253313accd29303c089130620f810307,
  0x240001900400c0200080d00524a6627581e01404ccd292b5d0401a51c10a70a7d82a9444b8fd09803c099005981540f075020b40410650a0cc05ab06304b745294d05c0bd7f8844693940bcc8a880286b33e0f46d8b1381,
  0xda1ee2080e0000c802006010004068029253313ac0f01c5804b8fd09803c099005981540281e0eab5c082d0104196669490a0cc05ab06304b756acb305e0b84221f24ec1523b0a012821474e502f322a200a046e0436104,
  0xa0080080d9253313accd2921400733055c3680700000c0210f805002034014929989d666a6842e381dd01200002003032002014068029253313a80999a5256ba080341d4082d005c25d4740f0853853ec154a2038eb012,
  0x92810a70a7d06f055b499a012000030080080240100101b24a6627599a5254740f5aeb600781e12e1303a81041004c7ead02002096601201d28d47860a2403800006010010078971fa0783aad7020b404104c304b742a865,
  0x20190279a601896587030054bc9b331f35e28d6600a0000c80400400c0080080d9253313accd292a3a0780a0120380883107c08183a9354e2040eaf80c813ced1a65a4b24f82fb03ebf0419cb598ce4b703469cd988f80c,
  0x104b316aaff60a109984b348f384528da1b6c293eaae9130548397711d29db22fc4405b4f0c816f8930eb447002000030040640200080d00524a6627581e0247711c00b334a48170220c41f02060e02d49aa703abe24a4aa,
  0x2e02800005a880240000237e0140000100897c01000064018020080020340b8029253313ac0f99aa38a48050124707700a5aeb600781e12e1303a82e03487c080650aa04d831821fa211040075a0400179275ba8d2551c0,
  0x26401661825ba154070173f22f53903669a348a6aae0240000082e108b5d0f84c03cc1893b0548e1d65000d2628a5ee00e0000c80202e01e0798302f5feb5c0804c304b742a8803c2ab8a69463bacf80580001000a54ca7,
  0x960d86589f0de6186b30370462405000010010078971fa0783aad7020b404104c304b742a86528c089573301b405000001010018024cd51d03c214d94ef27417084468b616b875020b40e001e01e1400500b5f825c7e84c,
  0xc02000804014ad53b49301aa3a500260920ee4e80a0000c804001008018048055b0b5c3a8105a07000f00f0a002805afc05cc1817aff12e3f426013200b304240f99a1091a28e9b33853bc9d028038090174f47e45eccc,
  0xaa1945b89b0cc2159835c032000190060133941700f03cc1817aff5ae040261825ba27c378d21946186b2ae1844e809000538a7c2300e0000040400400aad53b493944a39565389b2a6d4bd1d56e9e25905f53f45c05800,
  0x60c15432ad8660c901b0da04840d572e51f44e984b812d25602c81a0000c80200100402402cd94ef3081700f03cc1817aff13e1bc091861acb95818e60240000200100a0220780f12e3f40f0755ae041680820986096eb06,
  0x40200300a0173354740f0853865481b01e1400a01901c0b8422340340480900082a12d6181b000018010080080040280901e1400500b9520500cc0f085335474d94ee03a6149d9ca25c7e81e0eab5c082d0104130c12dd,
  0x34000048c51874880a00000c010010080120140083201e1400500b03303c214cd51d3653b80e984a49384e112e3f426013200b300f0755ae0416808260c1941700d9534280d8121a03906287e64948c500241590ec09000,
  0x5a0208261825ba1543282e0a002805c0f99a109474e19cb3653bc9d01d309490190244c53ec150341b44e088028be572b301b4ab89d0fa712c24ac00a0000100080900a0c9474d94ee03c0984c5b476c7611a312e09e90a8,
  0x264016a9350245a4ac41c7809307607a0240001900100c020020090eab5c082d012e1b66cab581e270442f94049de4ece19ca3f42600f0264016ab4f73c9304807a024000030020020240400400a03c4b8fd03c1d56b810,
  0x20624d78b8d0f20480000400c0240083200b3653bc9d9c21d56b8105a025c7e81e60c0b83689c0244612a13086ee34e18120000c80400100c010028091102704ba020eab5c082d00db3653bc9d56b33607ce19ca3f42600f,
  0x640500292e9b29de4aa54024bc45c01a000050034e502c00004808002a380b49350605000004010018008050640281700f03cc1817aff12e3f43aad7020b4041084098b626cce156a9de07ccd93a8d00901a2623992a130,
  0x60a91d850555b0bb58a2b54ee00c0a81993ab1c8180300001802832028020020010984c4958971fa03c099005980783aad7020b40411825ba87d6c01a4f12764aa542060294a40f9f00995aa091a6bb5d68b703400000804,
  0x264016621f9babb5c58db36d0494ba195893c9f12ac042000020010289dc5a28099f2828ea9702a000190020100140080402c0180a0855ae0402601e304b745b9319524ad830971fa03c099005aab325982f05c2110f927,
  0x75a34c01800002050020020100682613101b2880ac950140855aa7081f0567900e57d2c8108000100141900100c0500209701e3f40f0755ae041680820984c41730605ebfd6c00d0340564e9031cc9500189392a02a5112b,
  0x100080249593a9f65100d5793ca7980e984a4a8550b53a068000010080080301400a0c8040971fa13007813200b300f0755ae0416808243eb6098ca201b2a40d0219b33855aa774e006e0ac9d92a952792bc20600d044f3,
  0x81e9de4aa700140694a0120cc079832d7020130c12dd136215ae0b743e03c4b8fd0eab404101900eee41708446804c802d55992cc1792760a91d8520c81119d1d97b2fa04c0000800c05207c150353868f2c503400003014,
  0x52e03c000140020140400200803c4b8fd03c1d56b8105a0208261825ba0b84230643ead53ba7081f2551a00a034a50090b7136198428190d6d7003bb90272ca5c29c56682e82c088ce5e80380006400802001028014042b5,
  0xc0500100800800667cd901404e4e80f51e5f65c2c256eafe5151e4ec9f60a81500000402a834f00340a8130000080200102802007a9481e09a76a7656e0365929fa14a49594c101e000020010280180d2765ea036094f2,
  0x60c80cb070360000180441e06800003040064000030240f80a8000060c40900000644c088000065a805000006044038000020100100900a0516b8970ea0416801556a9dd3800792a00c0506d1382200d00f1c604801800,
  0x58000140213e00a800025024b241480004a04969028000074021a604e0000f06404a0000f0100200000a81b5f009000011032b4408800022b5011800022ab81100000e0740e80000e2041080000ea9c1000000ea4c0f000,
  0x400880a059368088000200741181f98a0c00001f02a0a0b702f0000b8082f20200000facc03e0000c81e0400c01700002a0a41408303e0000f819064c300c80003e0540dafc02a0001601e04007c0f80005406c0aafb,
  0x1c9aa614f3524a76858120000080081403c0841401b00e09c1781f0200201281200c0101200356b03d3bc953b5335384a201b3c80704f9647a5bf0536cc3b8d1b4e9a647c0600c0000c00186a062000178240140955b02c,
  0x3601c0c82004e0bc0402503e0413bc9d01872c0ba5056b03e4a9da4e1442791e409f0e9bf02b0a73cdb31a30320000402402a0040a0060420a01502e032044010044ef274061cb02e9424aab599b03d382683d33ca5743a,
  0x80402802a0040a01e0360840e81003e010188160060b0038060480440c85b0249de4e80c3969415ac0f92a76a66a7009edf8f217d9b6488e702d66734c4fa5886a01c00002048044140150080040a0060420781502e,
  0x39601e5929c01c11a1cab023827de712b4a8f4c39b8c71032403800010084120110500540302e0080040a0050640a8110310600a53bc9d01872c0ba5056b03e4a9da99a065550078724704fbce256951e9873718e2064807,
  0x500c40282303e0740a032012ad53bc0f93b2540381c41410a54c059c29413e9cb0790547b99a704060540877a44680180000c020108110480541402e0080040a0050640a8110310600a55ac0f4ef254ed49d99a03128017,
  0x51e0180000600a01c0180f00a0000200100a050030094ec02c068269400ec0300001000c02c0f0840240000702801a4e80600000c0980700000c0a4d90060000181499e014000040060081382f0140680400602209000815,
  0x600403415002000010010089d80080000a00d62003000008044a200400003007a3a0140000200ab080100000400c02abf00e00004802006adc0300000c00803cb80040000317d01200002804
]
private def tree0LR : CTree := CTree.leaf 11 11 2047 63 1853 89 (tags0LR_0 ++ tags0LR_1 ++ tags0LR_2 ++ tags0LR_3 ++ tags0LR_4) (chunks0LR_0 ++ chunks0LR_1 ++ chunks0LR_2 ++ chunks0LR_3 ++ chunks0LR_4 ++ chunks0LR_5 ++ chunks0LR_6 ++ chunks0LR_7 ++ chunks0LR_8 ++ chunks0LR_9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0LR : checkSymTree 480904 1755936 autsM0LR autsA0LR autsB0LR specs0LR (cubeToCls [(143, true), (155, false), (43, true), (29, false), (99, false)]) tree0LR = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0LR : Refutes (480904, 1755936, [(143, true), (155, false), (43, true), (29, false), (99, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(143, true), (155, false), (43, true), (29, false), (99, false)] hc specs0LR tree0LR autsMOK0LR autsAOK0LR autsBOK0LR check0LR

private theorem close0L : Refutes (480904, 1755936, [(155, false), (43, true), (29, false), (99, false)]) :=
  splitEdge (i := 143) (by decide) close0LL close0LR

private def autsM0RL : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0RL : autsM0RL.all (isAutWord 8 m8Word) = true := by decide
private def autsA0RL : List (List Nat) := [[1, 0, 2, 4, 3, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0RL : autsA0RL.all (isAutWord 7 480904) = true := by decide
private def autsB0RL : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0RL : autsB0RL.all (isAutWord 7 1755936) = true := by decide
private def specs0RL : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0)]
private def tags0RL_0 : List Nat := [
  0x41671000396710005d471000494710,
  0x5d871000498710005d671000496710,
  0x5dc7100049c710005da7100051a710,
  0x5a4710005e0710004a07100049e710,
  0x494810005ec710005e671000526710,
  0x4d881000498810004d681000496810,
  0x49c8100051a8100049a810005d8810,
  0x4de8100049e8100051c810004dc810,
  0x5a4810005e0810004e0810004a0810,
  0x3d4910005ec810005e681000526810,
  0x516910003969100059491000514910,
  0x51a910005989100051891000596910,
  0x59c9100051c9100049c9100059a910,
  0x5a4910005a0910005209100051e910,
  0x49aa10005ec910005e691000526910,
  0x5a4a10005dea10005daa100051aa10,
  0x51cb10004dcb100049cb10005eca10,
  0x5a0b1000520b10004a0b100059cb10,
  0x5e6b1000526b10005a4b10005e0b10,
  0x4e0c10004a0c10005dec10005ecb10,
  0x526c10005a4c10005e0c1000520c10,
  0x4dcd100049cd10005ecc10005e6c10,
  0x526d1000520d10004a0d100051cd10,
  0x5a4e100051ee100049ee10005e6d10,
  0x5a4f10005ece10005e6e1000526e10,
  0x5a5010005ecf10005e6f1000526f10,
  0x569310005ed010005e701000527010,
  0x49461800454618005ed510005eb310,
  0x4d6618004566180059461800554618,
  0x45a618004d86180049861800458618,
  0x55c618004dc6180049c6180045c618,
  0x460618004de6180049e6180045e618,
  0x5e261800560618004e0618004a0618,
  0x5686180056661800526618005a4618,
  0x5148180049481800454818005aa618,
  0x498818004588180045681800594818,
  0x49c8180045c8180045a81800518818,
  0x4a0818004608180049e8180045e818,
  0x526818005a4818005e281800520818,
  0x514918004549180056881800566818,
  0x516918004569180059491800554918,
  0x558918005189180045891800596918,
  0x55c9180045c9180045a91800598918,
  0x59e9180055e9180045e9180059c918,
  0x5a0918005609180052091800460918,
  0x56691800526918005a4918005e2918,
  0x59aa180045aa18005aa91800568918,
  0x59ea180055ea180051ea180049ea18,
  0x55cb180045cb18005aaa18005a4a18,
  0x5a0b18004e0b18004a0b1800460b18,
  0x4dec180049ec1800526b18005a4b18,
  0x4e0c18004a0c1800460c180059ec18,
  0x5a4c18005a0c1800560c1800520c18,
  0x5a0d1800460d180045cd1800526c18,
  0x49ee180045ee1800566d1800526d18,
  0x526e18005a4e180059ee18004dee18,
  0x5a501800566f1800526f18005a4f18,
  0x454520005693180056701800527018,
  0x498520004585200045652000594520,
  0x45a520005985200055852000518520,
  0x49e5200045e5200049c5200045c520,
  0x4a0520004605200055e5200051e520,
  0x5e2520005a05200056052000520520,
  0x5aa520005685200056652000526520,
  0x496720005947200051472000494720,
  0x518720004987200059672000516720,
  0x49c7200059a7200051a72000598720,
  0x4a07200051e7200059c7200051c720,
  0x526720005a4720005a072000520720,
  0x51492000454920005ec720005e6720,
  0x596920005169200045692000594920,
  0x45a920005989200051892000458920,
  0x45e9200059c9200051c9200045c920,
  0x520920004609200059e9200051e920,
  0x56892000566920005e2920005a0920,
  0x59aa200051aa200045aa20005aa920,
  0x5e2a200059ea200051ea200045ea20,
  0x45cb20005aaa2000568a20005a4a20,
  0x5a0b2000520b20004a0b2000460b20,
  0x5aab2000568b20005a4b20005e2b20
]
private def tags0RL_1 : List Nat := [
  0x4a0c2000460c200059ec200051ec20,
  0x568c2000526c20005a0c2000520c20,
  0x520d2000460d200045cd20005aac20,
  0x45ee20005aad2000568d2000526d20,
  0x5a4e200059ee200051ee200049ee20,
  0x526f20005a4f20005aae2000568e20,
  0x569020005a5020005aaf2000568f20,
  0x454628005ed52000569320005ab020,
  0x458628004966280045662800494628,
  0x49c6280045c6280045a62800498628,
  0x4a0628004606280049e6280045e628,
  0x56662800526628005a4628005e2628,
  0x554828004948280045482800568628,
  0x556828004d68280049682800456828,
  0x558828004d88280049882800458828,
  0x45e8280049c8280045c8280045a828,
  0x4a0828004608280055e8280049e828,
  0x526828005a4828005e2828004e0828,
  0x45aa28005aa8280056882800566828,
  0x5a4a280059ea280049ea280045ea28,
  0x4a0b2800460b28004dcb280045cb28,
  0x526b28005a4b2800560b28004e0b28,
  0x4a0c2800460c280049ec280045ec28,
  0x5a4c28005e2c2800560c28004e0c28,
  0x460d280045cd2800566c2800526c28,
  0x5a4d2800520d28004e0d28004a0d28,
  0x49ee280045ee2800566d2800526d28,
  0x566e2800526e28005a4e280055ee28,
  0x527028005a502800526f28005a4f28,
  0x5d4730004947300056932800567028,
  0x4d873000498730004d673000496730,
  0x49c7300051a730004da7300049a730,
  0x49e730005dc7300051c730004dc730,
  0x4e0730004a0730005de730004de730,
  0x5ec730005e673000526730005a4730,
  0x49ea300051aa300049aa300045aa30,
  0x45cb3000568a30005a4a30005e2a30,
  0x4e0b30004a0b3000460b30004dcb30,
  0x5dec3000568b30005a4b30005e2b30,
  0x5e2c30004e0c30004a0c3000460c30,
  0x45cd30005eac3000568c30005a4c30,
  0x5a4d30005e2d3000460d30004dcd30,
  0x4dee300049ee300045ee3000568d30,
  0x5e2f3000568e30005a4e30005e2e30,
  0x5a5030005e303000568f30005a4f30,
  0x5ed530005eb3300056933000569030,
  0x49ea38005daa380051aa380049aa38,
  0x49cb38005eca38005a4a38005dea38,
  0x4a0b38005dcb380051cb38004dcb38,
  0x5a4b38005e0b3800520b38004e0b38,
  0x5dec38005ecb38005e6b3800526b38,
  0x5e0c3800520c38004e0c38004a0c38,
  0x5ecc38005e6c3800526c38005a4c38,
  0x4a0d380051cd38004dcd380049cd38,
  0x49ee38005e6d3800526d3800520d38,
  0x5e6e3800526e38005a4e380051ee38,
  0x5e6f3800526f38005a4f38005ece38,
  0x5ed038005e703800527038005a5038,
  0x49aa400045aa40005ed538005eb338,
  0x49ea400045ea40005daa400055aa40,
  0x4dcb400045cb4000568a40005e2a40,
  0x4e0b40004a0b4000460b400055cb40,
  0x568b40005e2b40005e0b4000560b40,
  0x4a0c4000460c40004dec400049ec40,
  0x568c40005e2c4000520c40004e0c40,
  0x5e2d4000460d400045cd40005eac40,
  0x51ee400049ee400045ee4000568d40,
  0x568f40005e2f4000568e40005e2e40,
  0x569040005e704000567040005e3040,
  0x5ed540005eb34000569340005eb040,
  0x59ea480051ea480045ea480045aa48,
  0x45cb48005aaa4800568a48005a4a48,
  0x560b4800520b4800460b480055cb48,
  0x5aab4800568b48005a4b48005a0b48,
  0x520c48004e0c4800460c480051ec48,
  0x5aac4800568c48005e2c48005a0c48,
  0x520d4800460d480059cd480045cd48,
  0x51ee480045ee48005aad4800568d48,
  0x5aaf4800568f48005aae4800568e48,
  0x569348005ab04800569048005a5048
]
private def tags0RL_2 : List Nat := [
  0x568d50005a4d50005e2d50005ed548,
  0x5a4f50005e2f50005ecd50005aad50,
  0x5ed550005ecf50005aaf5000568f50,
  0x566e5800526e58005a4e58005e2e58,
  0x5eae58005aae5800568e58005e6e58,
  0x527058005a5058005e3058005ece58,
  0x5ab05800569058005e705800567058,
  0x5eb35800569358005ed058005eb058,
  0x526f60005a4f60005e2f60005ed558,
  0x5aaf6000568f60005e6f6000566f60,
  0x5a5060005e3060005ecf60005eaf60,
  0x569060005e70600056706000527060,
  0x5eb36000569360005ed060005ab060,
  0x566e6800526e68005e2e68005ed560,
  0x5a5068005e3068005aae6800568e68,
  0x569068005e70680056706800527068,
  0x5eb36800569368005ed068005ab068,
  0x566f7000526f70005a4f70005e2f70,
  0x5ecf70005aaf7000568f70005e6f70,
  0x5eb37800569378005eb37000569370,
  0x5ed580005eb38000569380005ed578,
  0xb9062010b1062010a90620109906201,
  0xb9462010b1462010a94620109946201,
  0x9ca22010b1882010a98820109988201,
  0xb5222010b4e22010aca22010a4a2201,
  0xb1ca301099ca3010bd083010bc88301,
  0xbd243010bd0a3010bc8a3010b9ca301,
  0xaa0c4010a20c40109a0c4010920c401,
  0xbc8c40109c8c4010ba0c4010b20c401,
  0xac9040109c904010bd0c4010b50c401,
  0xbd104010b5104010b4d04010bc90401,
  0xb24e5010aa4e50109a4e5010bd24401,
  0xbd245010bd125010bc925010ba4e501,
  0xba506010b2506010aa5060109a50601,
  0xb5106010b4d06010ac9060109c90601,
  0xb4d26010bc926010ac9260109c92601,
  0x9a507010bd246010bd126010b512601,
  0xb4e27010ba507010b2507010aa50701,
  0xb4d28010bc9280109c928010b522701,
  0x5a883110bd249010bd248010bd12801,
  0x62c8311082883110728831106288311,
  0x730831106b0831107ac831106ac8311,
  0x728a3110628a31105a8a311083c8311,
  0x7aca31106aca311062ca3110828a311,
  0x838a31107b4a3110730a31106b0a311,
  0x83943110ab143110aad4311083ca311,
  0xab163110b4143110ac143110ab94311,
  0xb3d63110abd631107b563110b316311,
  0xb41c3110ac1c3110b3da3110b398311,
  0x628c41105a8c4110b41e3110ac1e311,
  0x6acc411062cc4110828c4110728c411,
  0x7b4c4110730c41106b0c41107acc411,
  0x9ad4411062d4411083cc4110838c411,
  0x83944110ab1441109b144110aad4411,
  0xab164110ac1441109c1441109b94411,
  0xab984110ab584110abd64110ab56411,
  0x62d45110ac1c4110abda41109bda411,
  0x9b14511073145110a2d451109ad4511,
  0xa394511083945110ab145110a314511,
  0xac145110a41451109c145110ab94511,
  0xab5651107b565110ab1651106b16511,
  0x9bda5110ab985110ab585110abd6511,
  0xaad4611062d46110ac1e5110ac1c511,
  0x83946110b3146110ab146110b2d4611,
  0xb4146110ac146110a4146110ab94611,
  0x7b566110b3166110ab1661106b16611,
  0xb3986110b3586110b3d66110a356611,
  0xbad441909ad4419062d44190b41c611,
  0x9b94419083944190bb1441907314419,
  0x6b164190bc1441909c144190bb94419,
  0xbb984190bb584190bb5641907b56419,
  0x5a8e5190bc1e4190bc1c4190bbda419,
  0x62ce5190828e5190728e5190628e519,
  0x730e51906b0e51907ace51906ace519,
  0x62d4519083ce5190838e51907b4e519,
  0x83945190bb14519073145190bad4519,
  0x7b5651906b165190bc145190bb94519,
  0xbb985190bb585190bbd65190bb56519,
  0x62d47190bc1e5190bc1c5190bbda519,
  0x839471909b14719073147190a2d4719
]
private def tags0RL_3 : List Nat := [
  0xab167190ac147190a4147190ab94719,
  0xab587190abd67190ab5671907b56719,
  0xb516a190ac1e7190ac1c7190ab98719,
  0x5a906210b51cc190ac9ca1909398a19,
  0x62d0621082906210729062106290621,
  0x731062106b1062107ad062106ad0621,
  0x62d4621083d06210839062107b50621,
  0x9b14621073146210bad462109ad4621,
  0xbb9462109b94621083946210bb14621,
  0x7b5662106b166210bc1462109c14621,
  0xbb986210bb5862109b586210bb56621,
  0x62d48210bc1e6210bc1c6210bbda621,
  0x9b14821073148210bad482109ad4821,
  0xbb948210ab9482109b9482108394821,
  0x6b168210bc148210ac1482109c14821,
  0x9bd68210bb5682109b5682107b56821,
  0xbc1c8210bbda8210bb988210bb58821,
  0xac9ab2109c9ab210bc1e82109c1e821,
  0x8292729072927290629272905a92729,
  0x731272907ad272906ad2729062d2729,
  0x62d472909c12729083d272907b52729,
  0xb3147290ab14729073147290aad4729,
  0x6b167290ac147290ab9472908394729,
  0xabd67290b35672907b567290b316729,
  0xb3987290ab987290ab587290b3d6729,
  0x62d49290b41e7290b41c7290abda729,
  0x9b14929073149290bad492909ad4929,
  0xbb9492909b94929083949290bb14929,
  0xbb1692906b169290bc1492909c14929,
  0xbb589290bbd69290bb5692907b56929,
  0xbc1e9290bc1c9290bbda9290bb98929,
  0xbd1ca290bd18a290b518a290b516a29,
  0x5a928310b520f290b51cc290bd20a29,
  0x62d2831082928310729283106292831,
  0x731283106b1283107ad283106ad2831,
  0x62d4831083d28310839283107b52831,
  0xb314831073148310b2d48310a2d4831,
  0xb4148310a4148310b39483108394831,
  0x7b568310b3168310a31683106b16831,
  0xb3da8310b3588310b3d68310b356831,
  0xaad493109ad4931062d49310b41c831,
  0xbb1493109b14931073149310bad4931,
  0x9c149310bb9493109b9493108394931,
  0x7b569310bb1693106b169310ac14931,
  0x9b5893109bd69310bb5693109b56931,
  0x9bda9310bb9893109b989310bb58931,
  0xab58b310bc1e9310bc1c9310bbda931,
  0x5a928390bd20f310b4dac310b4deb31,
  0x6ad2839062d28390829283907292839,
  0x7b528390731283906b1283907ad2839,
  0xa2d4839062d483909c1283908392839,
  0xb3948390a3948390b3148390b2d4839,
  0xa31683906b168390b4148390ac14839,
  0xb3d68390a3d683907b568390b316839,
  0xac1e8390b41c8390b3988390b358839,
  0x73149390aad493909ad49390b41e839,
  0x9c149390ab9493909b9493909b14939,
  0xabda9390abd69390ab169390ac14939,
  0xac60a390ac5ca3909c58a390ac1e939,
  0x73149410bad494109ad4941062d4941,
  0xbb9494109b949410839494109b14941,
  0x7b5694106b169410bc1494109c14941,
  0x9b5894109bd69410bb5694109b56941,
  0xbc1c9410bbda9410bb989410bb58941,
  0xb4d8a410b4d6a410bc1e94109c1e941,
  0xac96a490b4dac410b518b410b4dca41,
  0x3908209c9ab490aca0a490ac9ca49,
  0x59082000510820004908200041082,
  0x538820004b8820006908200061082,
  0x540820004c082000638820005b882,
  0x65082000648820006c0820005c082,
  0x4a102000421020003a1020006d082,
  0x6a102000621020005a10200052102,
  0x4c1020005b902000539020004b902,
  0x6d10200065102000649020005c102,
  0x532020004b202000432020003b202,
  0x4ba020006b202000632020005b202,
  0x5c2020004c2020005ba0200053a02,
  0x4bb020006d2020006520200064a02,
  0x4c30200063b020005bb0200053b02
]
private def tags0RL_4 : List Nat := [
  0x6d3020006530200064b020005c302,
  0x5190a0004190a00064b820004c382,
  0x5410a0006990a0006190a0005990a,
  0x6d10a0006510a0006c10a0005c10a,
  0x6298a0005a98a0005298a0004a98a,
  0x6c18a0005c18a0004c18a0006a98a,
  0x53a8a0006d18a0006518a0006498a,
  0x6c28a0005c28a0004c28a00063a8a,
  0x5438a0006d28a0006528a00064a8a,
  0x6d40a0006538a00064b8a0005c38a,
  0x6c1920005c192000541920004c192,
  0x5c2120006d1920006519200064992,
  0x4c3920006d212000652120006c212,
  0x6539200064b920005c39200054392,
  0x6529a0005c29a0004c29a0006d412,
  0x653220006c3220006d41a0006d29a,
  0x5c3a2000543a20004c3a20006d322,
  0x53b2a0004bb2a0006d422000653a2,
  0x6532a00064b2a00063b2a0005bb2a,
  0x5c3aa000543aa0004c3aa0006d32a,
  0x543b20004c3b2000653aa00064baa,
  0x6d432000653b200064bb20005c3b2,
  0x630630006e24b0007614b0005e14b,
  0x1c01b18b1001b18b1002718b0001b163,
  0x41802738b1001738b0c02d28b,
  0x56400000034000000240000000c,
  0x9cc000009b4000009a40000056c,
  0xa2c00000a1c000009fc000009e4,
  0xa6c00000a5c00000a5400000a44,
  0xadc00000ac400000abc00000ab4,
  0x100400000ffc00000ff400000aec,
  0x10240000101c000010140000100c,
  0x106400001054000010440000102c,
  0x108c000010840000107c0000106c,
  0x10ac000010a40000109c00001094,
  0x15d000004dd00000446000010b4,
  0x31e000000ee
]
private def chunks0RL_0 : List Nat := [
  0xad2002b4564acf5b2b3800ad1642b5577ad2002b3590ad35aeb3800acd596b3d650015aac8576ad0002b3591ad159800592b235d6b5000b25646b556900164ab2569acc002b2590acb59ab2800b21592b2d65001642b2564,
  0x52ca694f526ad4002c7d8e576b16b54e4a16a1d4b29a9a75a8002a255eaca9bd6a00159eb2568ae359c00567acb5a6b856700159ec8d92adf59c00569acb59eb75670015a6b3579ad2002b3d90acd5b6b3800ad3592b3578,
  0xada002c7ab657eb0ab656d5314a14bd0aa4eacabece45055b00058ea32a5ec3cd7ada001612bf534a7a8cd6c0016396a515534a7a675269b6ab557a8da674e697ce4558af54650fa233c5492a59a15ac0058fb0aaeeb5515,
  0x163a77ad4b073f2a3d49af4b3d682c8aa54f68acf153ca35454db9a2a8151aa856542698a8458d3727d28fad8002c758f56caed615539f8a0a722b2a14a5d4f5879b55ac002d4ad560ea4d6daab5aeb656a000b4168d51,
  0x39244d6fb17001642b4d66134ba8c330100159ab4b0162e61971000b23649722e3630c6408811000b8036567ae6b840006cacf5c970000b22b8170ae20d81b000010048c581200052d49abd2915413326acd6556a32724d6,
  0x5f2001700133924596fae200159ab4564acb642c92e05dabe47e12a5c4c20422dca4cc60099c922cb7c7e000ad1642b2d64acc3f0422dc254b88e5915024b76930005fec54c598b001642b4d6613461813adc04e00170011,
  0x163d5b2829c95bc0058faacb4eaba9853548e94515b14a22794ff596a0a78cdd5133fc0058e99d44557aad57aafe97d6e0015aeb656b0003fc96afface000c389b5b626c002e1ae8c05808000d8b8008838048c587e027,
  0x62c62d37000b24c62b922a62a67c0006c5c1646c8568ac959a690105c70a85aa814dd0a0952d807467d74a2a024bfd8ad7216a0017f3143135c800566ad35961516d30cc2215000af55eeb8800ae15eabf5700015f6bfd70,
  0x1644362e0b24049718106326256cad84ae959792fc3964516e989001644362e0b24049718106321b9829ca396bd88a2fa200b796b0875b0002c886c5c1648092e3020c643718960a728e59705ecb788a1005f462400300,
  0xa9e002a754f59f5380029755934693000b1c049098086d0b60001682fe3c9ed0f2000456932dd5aac212bafa2beb796b0874ac000362e0b2267c092e34520413703b0dcc54c598922b4996ead561095d7d15f5bcb584398b,
  0xb0098090a7195b2dc8ba467e75cc00590ad163eb4d669c8a0a85d7a4766184d571afd602a7bb814c23e1ca714c10e25b97da9e002b4d68b2163eb356430c26ab8d7aafd60272282a162ac6b0c3872474533b71e0e61cd93d,
  0x9c8a0a859791d64f4b257a4768c44d571afd601ce0a6ae75d48b92e95b2c08d2467f95d400565ad363eb4564ae35eabf580504f45f99cd3a2919ebc752415d400569ac95e91da3127a4d1f813d0015a2b258fad35eab8d7e,
  0x25d5dc0058fb20e71cd8d6aea002c7d66ac9596b4d909c8a0a85d7a4768c6b8d7eb00590bc8eb27b5daba879126f609e800ac95a6c7d65ae35eabf580a165289c3d47f8750eca468a6face6d76001596b3590ad1592c7d69,
  0xacb598971171d15c6bd57eb003c49c3980e628c61c447a81bcb23aeaf2002c7d64ae35eabf5807e0fcc9c57800163eb4d68ac95c6bd57eb015cebc2467e72c08bd73001592c7d68af55dc8d4ad96e966bc000b1f591f83fc,
  0x13461974adc5c6b900881204c8a98a3150724ad892ee3ecc200058e568ad6752f2001592b42f26104a837000b221b4372e30da002c72a054336ec2800b1ca12c1d7ba92b06815575a55f40056d5134f6bd800b1f592b4590,
  0x5e2becb72e81742156d2ecb262716aad91fd64c00566b215a43709a30cba582afa3944557b59300159ac8569b22268c32e95b96297181204c0e98a58a00159ac85695c01b04d1865b80401383b62d62800566b215a6c886e,
  0xb14268c32dc0daba580d935c6b9008b08024099833140724ad81b125dc5bd738b810cb69760ff5ccb88afb0a5f426cb7800acd642b4ae0b241b03758a1346196e06d5d2c0408027630c658b2290240e18ab1f61e4b096a80,
  0xdab796b1f62e2c2d772ff1122e16badb5ce44c8b5615fa22400566b215a6c886eb14b917189a30cba56e01204cc501cb126060451506d602960b7b155e0b58fb0b8110bb973aec1fa26d733095c4bc000566b215a6c886e,
  0x5e0224b78b85fe3fcc52fb2264597e88900159ac8569b22b803758a5c8b8c4d1865d2b70090266280e5892f011204495afa22645896af460e7245c000b21646b4ae0acd592c51865c8b8c4d2e95b804813314072c0c08a2a,
  0x63ea018aa565fe2e1730b75aab647f0b80001b170592acd642b486e13461974889020c6114d8a04ec581c31f500bfd6e0121fe57975ad516e2e000566b215a6c8ae00dd6284d1865d2b7171ae40220481322a6280e581b12,
  0x170b796b18a228b756a887170000362e0b2559ac85690dc268c32dc0da2e16b2de5d22240831804e04ac522962c0e18fa8062a959732f61106280006c5c164ab3590ad21b84d1865d2224083185b81b413812b148a58b038,
  0x52cb9d78000ad955973800aa15396b800b1c7da6728d9c93cd57a96aad60d6a584b0d526b5d4e500002c757a9a67d80058e540a4285d159c0a2d512a6aa26280006c5c164ab3590ad21b84d1865d2b70448106300498c86d,
  0xacb59ac92e00d8b8436aed29a210b69f75d2b78093180208a8e62df22cb96ba09b60e4b57fb0e2002d96d8b6000b803606e1136280830f5f25340015e29a51daf94700154eaa5555a4c180058eb0f35d7a000b1c7da672af,
  0x5ee002c8569acc1b85c09a30c09974b14024be4002e00d964ac8569accc5c800100dcc604d186024ba4a68000d82d88006e1122e2c502604ec718783816c002c8565acd648362e01085b574812630040e61135be40000590,
  0x5beb911506d16c534fbade5c4b957ed745ee3f04db0725b59d8aaffae40e41d30316c002c886c5c0b86c9566b2159436af93eeb785b14d1085b574812630b897e95e5cb5d0081cc5beb911558a04cc517b839136c0d83d67,
  0xacb599700732c46e5d214d0016498c22a5fe67c1d0005c359ac8565b241b1705915f2210b6ae9024c60082e416c730802df22cb96ba0fc136c2c12839074c741c800b2359ac8565b241b1702e15f2210b6ae9024c60081cc,
  0xacab857c8842005b574812630040e62df22cb96ba2fd16c0997730b2bc9604daf804c00170ae0b2559ab286cad36417c8842daba409318398041c39005be45972d7416c3f01c89b02ac157f45b2f6cc847890a6c67c00590,
  0xb25642b3564ad163ab2d69b1e210b6ae9630040e62df22d4166b9f699c3a4b017260e469303dd3b2752232337e4a0a8ad0b516a9943d51610002c72e093d18cdcb07000170d4b315f0002a154335ebdc0006c5c164ab3590,
  0x61c002c8d920d8b82b3590acb63a670555680981caf91085b5748125fc1b58c010398b7c1d0b66204b56b3055c809540b1d172bacdb515a36a9a90d11554b0c2e1a9a1edd8d0b0b00163d41515516a9943d51612000362e0,
  0xae35eabf580adf42d50581b04a00e8b181085b574d853ff3394683a398c41408105bebf87498c610f752c8ea23463e90b1c5254cd5255250e968c6c3a1d2002912a436533e1aa5b63800145a5c31f0e8c7800b1d51a7bacd,
  0x1b00a0140001b1700100200017006c01c038002e00d8034068000d8b800580b000b803600700e0017006c00a014002e00d800400800b1ea0984d0b612001701683de7020d3080001b170590b25596c758fac95a2b3505,
  0x1b02b8570001b0298530001b02784f0001b02504a0001b0230460001b0210420001b0200400001b01e03c0001b01c0380001b0190320001b0108210001b00f81f0001b00e01c0001b00d01a0001b00b8170001b00a815,
  0xad222845000b2159442084001642b2880100002c85650fa1f400590aca1e43c800b21596c78780f0002c85650ea1d400590aca1cc39800b215943786f0001b0340680001b0320640001b0300600001b02f05e0001b02d05a,
  0x1642b40ab156002c8568b1e2a855000b215a0530a6001642b40a3146002c856813e27c00590ad22684d000b215a44b897001642b489512a002c856912624c00590ad363c49092001642b488f11e002c856911c23800590,
  0x1e23c400564acd63c780f0001592b30eb1d6002b25661d43a800564acc3a074000b2036c6d800b2163c6b8d7001642c78d61ac002c80ce19c002c80c518a002c80c3186002c858f1762ec00590ad02c458800b215a0570ae,
  0x248002b256824248400564ad163c90120001592b411d23a002b256823446800564ad045c8b8005c044c898005c0440880005c0430860005c041c838005c0410820005c040480800ac95987b8f7001592b30f31e6002b2566,
  0x2c8002b35652c458800566aca580b0000ac8540a8000ac963ca594b001592c794a294002b2143286002b2139272002b2138270002b2134268002b2131262002b258f25c4b800564ad04a895000ac95a093927001592b4124,
  0xad260cc1800acd5a4c018000159ab497e2fc002b3569b1e5f4be800acd5a4bc97900159ab49752ea002b35692e45c800566aca5b4b6800acd594b596b00159ab29692d2002b35652ce59c00566acb63cb316600159ab2964,
  0x380700002e037a6f4002e03766ec002e03726e4002e036e6dc005663566ac00566b1e690d2000acd63cd19a3001598cd99b001598cc999001598c9993001598c8991001598c698d00159ac798c318002b356930c61800566,
  0x3da7b4005653d47a800565b1e79cf3800acb63cf31e6001596c79e43c8002b29e03c0002b29dd3ba002b29d93b2002b29d63ac002b29d43a8002b29d13a2002b2d8f39a734002e0392724002e038e71c002e0388710002e0,
  0x44a894002e0444888002e043c878002e0438870002e0430860002e042a854002e0422844002e041a834002e0410820002e0408810002e0400800002e03fc7f8002e03f87f0002e03f27e4005653e67cc005653e07c000565,
  0x4a29440056949e93c0056949a9340056949492800569b1e92124000ad363d23a470015a6c7a4648c002b4a43486002b4a3f47e002b4a3b476002b4a3646c002b4a33466002b4a31462002b4a2f45e002b4d8f4568ac002e0,
  0xb24c658c800b24c618c000b22b9172000b22b8d71800b1eaed5d800b1ead95b000b1ea0941000ad09dd3b800ad163d39a730015a2c7a714e2002b426a4d4002b42624c4002b42604c0002b425a4b4002b458f4b296400569,
  0xb1cfc5f0000b1cf95ee800b1cf8ddf800b1cf81cb000b1cf75ca000b1cefdc7800b1ce59bb000b1ce51b7000b1ce3db4000b1cdb9b2800b1cda1af800b1cd95ad000b1cd69ac800b1cd65ab000b1cd59aa000b1cd518e000,
  0x95728400592b1d2aa4f000b1d29236000b1d28a35000b1d28633800b1d1b231800b1d1aa18800b1d19e17800b1d18e16000b1d0c614800b1d0bdfc800b1d0b1fb000b1d0a5fa000b1cfe5f8800b1cfd9f2800b1cfd1f1800,
  0x9df36c0058e9d535c0058e9d134c0058e9cb3380058e9c13140058e9b73100058e9af30c0058e99d2d40058e98b2cc0058e9892c40058e9872b80058e96b2b00058e9672ac0058e9632a80058e95d2900059295928800592,
  0xa4400170d745c2002b3569ac741800566acb58a82800b215a2b0502001642b2d5fa00002c8565abd3f00058ea0d3e40058ea0b3dc0058ea053d00058ea013bc0058e9f93a80058e9f33a00058e9ef3940058e9e93800058e,
  0x3deb35df86c0013debd3942350b04fa59ae35fa911381d46d970a8d9872d6714f89e2c21573bf9deadcd7d118e3069529e940144dd029d186319cf3b02723eeab06c000b8036024048002c7d82a9c002c7d81a84002c7d80,
  0x1d20027badd04c0e6bd3942350b04f8ea36c0416daee5c80957089b618b7eb8d7ea44a3661cb50d8acc2a1a19c534274c1761ca84dda1170e1080281574116c6189033ed04d706c0013deb8d7aafd489ca13851b4be9986c,
  0x2710b12c86c31863c74ab3a5f4cccfcf155d36d5bd1158f54943a5a31b0e8360003deb35df99f000210b6adc5d2b74093180200981c83a398c4036adf25ab585d2db5dcb9012a8163a2e5759005e73debd1d99c5341508e9,
  0x3ec5dc001660f05b44243876e2a0748001085b56e2e95ba0498c01004c0e41d1cc6201b56f92d5ac2e96daee5c809540b1d172bac800fc5e6b8972ae1136c316f1ff454bfa7bd7a96ac24ec9d1ae35fa9128d504a31ca11a,
  0x22ab98442f65de7e04f315172c441c28163eb700006d5acb796ead510e21c0016d0da1b40009a108ba4c30001342116e16d0005b4c306e1340004209a0dc210002e17101e0c6ad730225999ae0000254c033331a000ba977,
  0x200918031662009d8f09e310c298216e048000421861345b4092e61ceb65718105ecbbce589e60a62182303076091803116145b8fb800108b98442f63ee7e1882f525a2200016d0da6184231845204808b195bcb5843914,
  0x3980e96fb1025a2200016d13421036986024b8c083194520916ead53967287386e2debaec50274aec592b2faacebd8120002da618420125c60418ca29228455730e75b23f97f8b9256220fb9ca0480e140b1f0480004d305,
  0x1100418c229024c656d2dd2284547f2e65b20ed3731625609d82afc1382700008430c5b444010632c60092dd228455732290700ed8f8b760a2717e0274aebed8a92d076002995405602780016d30cb8c088890240981c8b6,
  0x2da61836884134b696b088020c604e1cb632728b78120dd62813a565ec3fd759145aa8a566a1f1c0f2495800a453dab857122a002720b7516ace6b8fe0013165aa911ce00272533516ae67cd2f5042dc0016d0da618422d6,
  0x91d3e6b8d7ea4535cb7a576327280958a4acbd88a2fa5aac4cdb9f92dc1dc673d18a850cf89e873cd40a996e0005b4c306d5ac22008319630270e59ca2de0483758a04e9597b1144ae8a495bc921a809f2a3348d24cb7000,
  0xda2104d186554b696b088020c604e1cb632728b78120dd62813a565ec3fd759145aaa88f45379e73ed098d555e4ae6d9f7000a2d43cf93d0002c2557b0ca5ec39880005b4c306d10938d635465ac2200831813872c37027,
  0x5f42e0c4ae818223172be526a9b80016d30c1b56b088020c658c09c396728b78120dd62813a565ec4512b8b87cb2ac90a02000618b686d5ac22033ad1020b698c09c3965bc5c0120dd62813a56312ba0708c967e7e00016d,
  0xa855380831813872c3716f4ae09d8c9ca0256292b2f6228bea75d38a5d4209b24329eaeabe96e2dc0015ca84a6140d51aad9d6b640016d30c1b44d0845b4b5844010630270e5b193945bc0906eb1409d2b2f61febad2b914,
  0x95445c48800a1344d542e900133e8428950944d730002da61836884134b696b088020c604e1cb632728b78120dd62813a565ec3fd759145aaacc6aa12256b88004eb2dca10b70002da61836d3e5ac220324f9ae35eabf522,
  0x3965bc0906eb1409d2b13daeb53c78afb000a55475465ea002a2d4351cbbc0006d30cb5844010630ad10992b5dc000b69860da2104d2da5ac2200831813872d8c9ca2de0483758a04e9597b0ff5d64518925717024453be3,
  0x736beeba8781ad4d878beb7705957d8009c735d472ae9e8a794bd3f610000b69860dab5844010632c604e1cb3945bc0906eb1409d2b2f622895d59948488f8d80000af44e2bcd77124bfc0016d30c1b4422d61100418c09c,
  0x4ae09d8b038634b685b58a4ac62580c8e8305e9888002da1b4c309c5ac220083183961b8b7a5704ec64e50b6b149597b1145f48a4ab10d792c280016d30c1b44d0845ac2704401063072cb78b60dd62813a56602c64e5313,
  0x2fa3c1eab4100026a152598930d8beb330001b844b0f04e0401c31661e002bd07311cf409558a0dcfc8e892a0002684231576a1cc473d063c000ba9627a0c54002cc56d455898002da1b4c309c5ac220083183962e03716f,
  0x398b7c8b2e304ce69ff8927e4002bd07311c28c953d039aface8bc9254000b686d30c1b844af98e404013920630b71f496f4acfac0016d30cedc081cc5c6b7c131167e4f2400186630b70e5824138edc003d5892481a8000,
  0x5be458802e55c2bf8d8d51aa46c8d8800134210b69860dab5ddb810110b78e62e45c60981c8126280956f916200b947e2e1136c316b03a16cc4140b1d172bacb88ba5b6bf54f84b6ead78d88f5aa51c40016d30c211db810,
  0x110b78e62e45c60981c8126280956f916200b947e2e1136c316b03a16cc4140b1d172bacb8a2a8410793410ba15451551b20005b4c306d1082696bbb70202216b2e304c0e40903a16c731882815c8c5012b1d172bac5d2db,
  0x3a35b58abd03a8fc878120294c7a1b3d277e2ec6b01d6440fc011b183c6e694267058dd60f0002da210c31b1adab5ddb810398b7c8b2e3200b94130fc364831113bc9175444789054d4d20f000134210b69860da3c1db810,
  0x728059a383f8e2dd598373a369a03f03d71537145c930002104d1862da1b5db8105c62d8801cc5be4597e8260720497f0885ac0e9882815c8c5012b1d172bac7eaf35bcb947e2e1136c30b892aa17456b8d7aafd489e4a87,
  0x9b8e2945b0b0006184d0842da1b4d8d15adab5eb8d7aafd48a0f2332eaedc082e316c400e62df22cbf413039024bf8442d6074c4140ae46280958e8b95d63f579ade5ca3f17089b6185c4950f02405298f4367a42ecea390,
  0x6d0e52942a656876e88d091b4368001862da1b5718260720481d0b6620a057231404ac768a83f616dd40b0050595658580030c5b68a83f5c60981c8120742d9882815c8c5012b1da169a133b0ba5146c0b1b9698cc01e87e,
  0x20b8c5b100398b7c8b2fd04c0e4092fe110b581d310502b918a02563a2e5758fd5e6b947e2e1136c316f12aa1745649b9a0f0248550bb7203699003f6601f84b3d989a49892d529ec000c316d04c0e40931416c05802cb5,
  0x5fabf8442d65c8c5012b1d172bac7eaf388c7b4ea39402cc81a603f0051c640d1b3800f6a33bd21b54c00084ae35eabf52250eb15c83f813e4865a550000268421600de745d6d400001b44d1861085b4d8ad7af5078babb7,
  0x7406321b55402a0b2945540001b6b6ad76eacc133a680fc25a6e3d989aa2c92d52aa80003689a108618b6d71af55fa9112176e040e62df22c4aa0f175a81455718260720481d0b6620a0519d50926e685db900f13dab6900,
  0xf0248550bb7215559003f005551bab3074154c3f096318f49ecc4d86c750932687150780006d30c5b6b6ad7020b8c13039024c50442de16c8a80b01596ae52942a63b754610222aaa000c316d1355e8baa81a2a0fc01029,
  0x5d64516ad51aa438a49800108618b686d1344aa85d15ae35eabf52276e040e62e35c82216f81204c0e4800b65bcb588b2fe6280e9880fc5fab9412a815c2c744d8b9618bacb88fd5e7078baa33a815416bd6d3633da49b9a,
  0x64ccc262cb51e8b2563ae5a8c6b27b4d331ce8100ba292037e7b000334351974f6000618b6af2630c066ba1391c90c0cd36a705e9970d5032000b69860da2104d089020c616e0245b41b813af9b145bd2b3191387297b0ff,
  0x4b33d800186ada224083185b809114b1996b35d04a9f55554649a2478f540001860da268b68845ae224083185b80916d06e04ebe6c516f4acc644e1ca5ec3fd759145aa2e0c4ae84aec581c31a60206555056aa354a49aa6,
  0x154c78000840da5b4c309aa2b078448106301b813af9b14b70b7a56254e4143ad7ae35eabf5224665d45c25762c0e18d024a160fc208025e53d80ad28aa0a9909d5155534671c8e05ab1989a43a8d4da9c3115c463101436
]
private def chunks0RL_1 : List Nat := [
  0x50f5b67b32002b4a2a9cb5aa08254fa8baa324d123c7aa6000b69860da21095320a2b078448106301b813af9b14b70b7a56720a1d8b50bae35eabf522612a9aa8aaa9a338c1684563c3c0d198c734cb06b5530002698f436,
  0xaa2aaa68ce305a1161b32c3473d800089020c658c06eb14c3e5ad50412a7d463a09b26deaa800134211dab9a1e15500016d0da210c357a2eb0785c06e1120416e16f4ae09d8b038634c617cd8a4ac09114b1925542e8ab90,
  0x9a338c1684a08ab1989b5086d4a2a31ba346a3dd032c9ca006a98002da618368841350785c06e1120416e16f4ae09d8b038634c617cd8a4ac4aa85d15ae35eabf5222eb550550bb1ace427b55350ec80b0015a5155584aa6,
  0xaaa0000804a00b0864c181abc000b686d30cb5c448105b85bc37027170c617cd8a4ac0916d1894aec581c31a6035426bd2855412802d514490864c181ab20004d51550eb5c083185b80904e50bae35eabf522612a9aa8aaa,
  0x4ac0916d1894aec581c31a452c06a8c93449579e3d2853f5640016d0da61a8aa875af5c6bd57ea44224083180dc09d7cd8a5b85bd2b5541ac2ec550920f02e0122da31295d8b038634c0685960aa756545d5144957a94555,
  0x83c224083180dc09d7cd8a5b85bd2b12aaa82edc8287ae35eabf5221ac2a8490786320904e1ca5ec4512bcf67c0c5a85d557a06eaacaaa5173466b82daa6c78c631e0005b436986adab5c448105b85bc37027170c617cd8a,
  0x30c5b60f089020c616e0245b41b813af9b145bd2b3191387297b0ff5d64516a8b84aec581c31a63ec3d8092aa17456aa0781242a85db9050eb5d8f32007e1040101955554a49b26660494c096a89ac78000842da61836d15,
  0x4ace401250ba2ac801f841004bc8a72aa9ae84e473114874d8a70002da1b4c3515ada4803758a11204013b16070c7d6e3185f25bd2b319048270e52f62588a685d51aa524d5322464d54092d1b21453a5414e0001b44d084,
  0x84429e2b391ac4280006d30c5b4448106301b813af9b14b70b7a566320904e1ca5ed42e8acd1555546a949354c89262d5058eb269451ba8c0142110a91af14010d6658c98000840da5b4c3089020c60370275f36296e16f,
  0xdb456b8d7aafd4889541e0dc2257cd8a02009d8c3195b8c581216f13895d2b1ca5ec4517d4f67c0c78b119162a580e686f7d6fa5c8287ada53816b26516a3020b09aa354a49d1498a890a7ac759344ea329f5214a28d805,
  0xa50059408059009665d4362fa5380006d2da6184d084aa35b56b86e1122e17cc9360362808027630c656e3164528901216f070b684e2574acc68c49ca5ec4507fad55d64aa9420953ef1c6512a000056af12a000210b6986,
  0x20b8c130390240e85b1cc620a057231404ac756f916ae35eabf522aa3549534c596ab1d6484302d3edfc4af05224c4fb2229e000b69861355e88d0eaa2aa1d45b0996a4a9db8103987fd71ae40240981c8b6096c501d310,
  0x30c1b44d0841120416e16f0dc09c5c3185f36292b0245b462574316af4468750a24b30d8b318c8e4eb439b260005b4c32d776e6c4081cc5c6048130392002d81d3101f8a04a7a225113680281581f2bd2e31e0005b4c33b7,
  0x46624e57b9513ec980016d30c212b8d7aafd488851382343aa85d1529cc99dbb1e02073162ae35be0481303916c4581d3107f0a051989395ee544fb1e0002684257a2343a83758a64d0a8b018c8cb0d8398aa76ac980016d,
  0xe62a9dabc50005b4369861095c6bd57ea444e08d542a9d60d629399e6c98370895f36292881004efd58c2dc1265bd2b39513e1be32be43a8ce40016d30c212b8d7aafd489db810398b8d6f81204c0e45b116074c41fc281,
  0x6280958e8b95d63f4f6bbf593545552cc9c6b300031eae35eabf5222144e08d50ba2ace5e2b2629eb31554e329e0004d084af44687506eb14f144fa5986c598c647275a1cde28001342103758aaf44687542a2c063232c36,
  0x5c64017e8260720497f0885ac0e85b310502b918a02563a2e5758fd3a35c6bd57ea444289c11a7a4efd19a4603b2e9a4a590052020f0000da2104d16d30cedc081cc5be459719005fa0981c8125fc2216b03a16cc4140ae4,
  0x3a8d802252802b1112ccba86c5f5bb800134210b69860daedc080885bc731722e304c0e40931404ab7c8b1005ca3f17089b618b581d0b6620a058e8b95d65c57eb606ee3b475d386c000036884134618b6bb70207316f916,
  0x2da26ab8d7aafd48a8ad0b2144e18f14f50e745663b70202216f1cc5c8b8c13039024c5012adf22c401728fc5c226d862d60742d98828163a2e5759714546c6b6ad75e4468752aa44534671cd720cb182ac20a8ca4e0f167,
  0x2144e08d50b76e744081cc5c6b90442df0240981c90016cb588b2fe6280e9880fc5fab9412a815c2c744d8b95d63f579acc6ef546a92a698b2d56381609751a9400583c790ea1eb8a5111472599f51c12da5b000210c306d,
  0x5f4b55148b8adabc89c04a281462945139a041422b7751e32a6dce56acf115783c1aa5ba540001342112c8aaaf4468754a4a22239da98c354fd1bb800aa24a9534b5254000b686d30c2684251529ea1d6bb1eae35eabf522,
  0x9b7395ab3e5788abc1e0931aa5b8b70002da1b44209a30c96c3758aaf44288d571afd488f21d48e41e68ad0b1d453d4392a63caaa71b135aeb1aa3089020c626ba1354cb70122da04ebe4b7a56632270e52f61febad2b914,
  0x5af5b52d86e1122e17cd8a02009d87b18632b71148242deb684e2574ac7297b1141febe97592a55538e6bb1354c84e6884509450254518a5144e869052dd30dbbc36318c44db802692114002f29a138d635469aeb55478ca,
  0x5b4270440b6020c618cbb73941b85c3c52df62813a876129598b56daa33117b0385544507fb1a5aabe975940a26dde1b1663186aa3935a0e60080c94f0001b44209a30c5b6b8d7aafd488851382343aa85d1563cbc8a7a87,
  0xa6ca88b700030c5b44209a04804044ae32007316f9165cab845b026072c400903a174b6d409a84ed0d8b70002da618a7824020b8c09026072c50a7800630b70120240001b44209a30c5b68ad0b54d44422d7a214468752d6,
  0xf2751b042c0c227d2ca5e9b70da75aaf34c630d0d3f774eb86796e000a1d9ca5b000210c316d0da090082e304c0e4092fe36c224801cc5be45972ae116cc401d0ba5b742c2aab4a2aa9a84b725866869f16ea5caa8d0551,
  0x2cccccd30002da6184d084af44287511a08b45685aa6a22090082e304c0e40903a5c853c128b61127318828163a2e57596e200b7c8b2e55fc1552dd51554ad16bd71afd4889c3093a331271acc20cb1949c1ea8d38a98167,
  0x11d110b70000da53cb72d6110041db86e2de95ca78002da6184d571af55fa9110a27046875024020b8c4481204c0e45b1cc074c414096e64c7b4d3160318f4a1b2334b32bcb700010826abd11a1d50a84fa5975b0d83988e,
  0x2019d8c31976e8a4e506e170f14b7d8a04ec252ba56312c498b4d15ecba01c1142583fd8d2d55f4baca031e032cfcfe8e1160b965393e4134a03380010832a9413e192b958f000134212bd11a1d4580c6436154965da873,
  0x22ca058eafc5ca5b85cae134cbad849d136c3f668ce3598bcc832c684107aa329f52659cf21d4a374c1b005970a770b2b886c80fc338002da2683698610853e8ad0b54c4292dd515555b56b845af4468752d65b4270440b6,
  0x9af4dd459e0aa3549cb06523add617a9f4b346e1b1663531d09600030c2684216da2a4292dd6d5ae116b8d7aafd4889c0eaa16a995a55155453c338240208a9112e35c8224090260724005b0553986c57f03a628b7d88025,
  0x174b6d15571afd488f01dca6c6803b14d71441a0f16738108d9980072c3bc8fc2f81a964dcc6e29e000421862da1b44d0105c6098449cc5be45972012072c5012afc5fc2216b03a63a2e5758fd36c744d88b696b456b6d0b,
  0x429546a90656eaa7e9433372c53c8f96685f0d92c92c0005b4421860da19e5a845a2a4292d8101126c6bd0eaadab9171d0b55554aa88656eaa7e944c5520b2563d4656a850801cc5be45972ae116c0981cb10110b580903a,
  0x1095e88d0ea0f059a1b3b54b21cc4744429e000b688430c1b44d10a2dc69833cb5a2a96eb6845af44687550b020b8d72089110048130392002d8e61b13a2b597f03a628b7d880ba04a4596db1d5f82e5759b61fabcc962aa,
  0x249597b114602c3cb71a696a116b8d7aafd4889c11a1d4ce6393334e296c001862db5c6bd57ea44750dd3d281207001349672000c316dae35eabf5228888cde91c0902009aa3646f659475d346660003988e888bf00009a,
  0x666000c316d2580904e3b7630428b71a60cf2d422d7a2343a8a7a5b13e96639073374ca9d00024b6000c306d2da428a786798b4552dd0b55554564d5258f518960110acedc5c06e5b85bd2b82762c0e18d3196300904e1ca,
  0x48270e50124acbd88a2fa170c581c31a602c3c8516e34c19e5acc508b5e88d0eaa175c6bf5220ac96ce686f6671c92ca71672008dbb2a6a8d926988e23e594bd4484b600204a0190302cbf339000618b6873374ca9d0002,
  0x74c41408670005b43698613419e5a845af44288d0eaa165b8d312c630c6408adc76e0900906e1705bc4e0274ae958e52f622896e9ba437c64765509f4b2cce1b4722cc1140006d30c5b4963b70dcb70b7a5702209d8cb18,
  0xaa41959807e12d135ec9252dc000b69862fa59808089398b7d718262003f0d8ad781240cfecd774d03d5507e12d549ec925258000449b15c8b8d6bb7d517546a9065660e283f10a0005b4c358a0dcedce60105c60481c8b6,
  0x24cf65bb80030c2683396d020b8c132e404ac74449001f86c4e62d7a174561b1662fb2e80b16e554a2e6b85550296cee07e6fecc01fb5a0002580fb30502000b6986020224e62df5c62d813039621135ec9264b60016bd51,
  0x1fabcce6310174b6d72ae1af47457e2dfa2aa1cd8ad725d42c5539a76a53cbeb77aa35495306525841a8a1a8a7d46018005372cf9c507e29e000b6986020224e62df5c6098800fc16c0e5882aa51688a6890674d03c3f096,
  0x5c2c744d8b95d63f57994f86cd68be9a396b0b25d2a6568c242a9d44675462b446554b19899214f5519b003329e000c306d2da26842067630041718b6112400229171d10a89a2fd04c0e57f0885ac0e97231404ac745caeb,
  0xce2128ad0b5550a945cd754d346523f4a226aa89940478e6a8d8d9354000369861082683396da2a1148b8e8854a1d6b93425d42eb8d7aafd4898c0105c6b904488804c0e4800b63987456b314620bf81d0fc5cabf57e025,
  0xda5b4c3067024b8c08319048270e53b70dc09d6e16f170b68c4ae861e21586515a16aaa1528b9a2bd87faeb4ae4517d2d52cc6a8dd2097d74a0a004a3f06a8001869af34671c093fa409e3ba69d6a4c6ad30748669b0000,
  0x135c809029cb3ad711010005b43688413419cc350ba2aaaa1528b9ae84e71ac65e47e0092e30200916d2dc76ec644e1ca5ec3fd759145aa5bc3702717062574301452384d53603540003389a1090d9da8aa3f00004209a,
  0x3740c639101000bcaa85283544da1ecfa51cc4c004b598b38a682903540003386d2da618420125c6041dbb19048270e52f65b85bc37027170b68c4c2aa174555528b9c6bca6bac662684ea31aa5ca4060c31191c5e69b101,
  0x6321148b8e88544d01209c394bd88a2fa5b43fd8b0b831345543d6d5ae4ba85d71af55fa911f82cc5f480d51aa524c952a698b2d564ac7a8cc4c9b841354ca95aa451774de5539a14c475eb9646c81399fb3e010501d2514,
  0x9483a215134048b698c89c394bd87faeb04e625741145aabe9f5b1e194c498b12ea174549b94e612105459aa98b4515aa456720c69bd0f954408a40a66ccc9c17031000210369862da19ca78125c6041db86e5b85bd2b827,
  0x2deb684e0274ae624e52e85ec4507fad55f4bac8087311cbf2521cd194fad8f0315e53461eaaa26d544d52a6062000368841346183396dae35eabf52229e0497181076e4043984522ebf0e6c724e22a85c06e5b85bd2b88e,
  0x146114970e8a174544415e020c61db8240241b85c16f5b4b5413a574ac3fd8b39a5d60e05db1a75aa1ea8aaa9a20b5950190040640006d2da6184d0840ce1148b8e8a17456bd42a268a1ca78125c60418cadc76e090370b8,
  0x5c6b904481204c0e4800b6399501f93145fc0e96fb104660948b44663ae69729670f2790f68b9176ec575a8736c3f56bd6daa26c579aaa44538e68ac64d151a1030b410ca9965280880640006d0ce268421862db5e81891a,
  0x5b804171ae4112048130392002d8e65407e4c517f03a1f8b7d1981604a45a234b463ae69729e450e2e4490aa362bacb70fd5e61100006d2da6183389a1095e81891aae35fa912601461148b92e1d142e8a8195acb700822a,
  0x1095e81891a146114970e8a174540caa696b35d550441100418c3b70480483716f13809d2b39a0f02edf4bad666a1c950190001b4b69860ce26842515a16065534d755531564cb5af40c48d571afd489300a308a45c972d6,
  0x1f8b7d1982522d1198eb9a5ca59c3c9e43da2e4490aa176ec575a87612a2c7e9b196abcc0b16e032000369860ce2684216d25c3a285d151100418c3b70241b8b78274ace685dbad50ea2c2092a6541100016d0da6183389a,
  0x22b71db8240241b8b789c04e958e52f6062000b6986020b8c44900398bf56f9160620003696d30c19c4d084af40c48d571afd489300a308a45c970e8a2a064222d65b804171ae4112048130392002d8e65407e4c517f03a,
  0x880001896d0cf5e82292e22e064ba9621d41116e0105c6224133f21472be221d10320001896d0da61833884af4064751622ea1148b92e1100418c3b70241b8b78274acfa43c1cd735110518440005b4369860ce0c58c319,
  0x4de404000670da2104d16d30cb70080893635b56b94a1e0b8c09026072bf96b03a5c8c5012b1d172bacdb1cc5be8a9664d1555546a951458e42ea34253fa872058450005b4c3067020224e62df22cb8c1308e146ffe5d120,
  0x5d6400e62df22cb95708b66202e96dafe0325c84550bae35eabf5223226629451b32e405793cc9a2aaaa8aa698a6a822a8408a000369862da19d6e010112745718265c80481cb1404ac741d0b65bcc25461aa56a78e87c2f,
  0x5d66d8802e51f8b844d8b66202e96da2a8bb34485aaa429546a92a60cd314d547158f46de6546509096111fd438682503bea68298858000ce5b4c306d1082696e0101127468aa8725cb597181204c0e41d2e46280958e8b9,
  0x41040485acc08a000c30672db5b5718265c80481cb1404ac7444c710580fd9014e000618d93a03fa4a8000670da2104d16d30d42d792dc020224e62df22d5503c1b1a2b5b56b8f05c6048130395fcb581d2e46280958e8b9,
  0xa500b133b206ea0fc160000da2681888430c19cb6d7aae35fa911205b8041718260328ae5d260113454221cc5be4584512e720a1cd8d6d3a2528090395fcb581d2e46280958e8b95d63f45b172a16e5022d541ac4a8a7528,
  0x72bf96b03a5c8c5012b1d172bac7eaf35ca3f285d542545383c52800ac814083f8b8cc03f10b00019c4d0311086183696d5b8040449cc5be459c82e316c40009026072bf96b03a5c8c5012b1d172bac7eaf336c588951b9,
  0x30c0c4b6adc020b8c5b089200048130395fcb581d2e46280958e8b95d63f5799cc5be45972b10174c801f829798a2da038a0fc53c0006d1340c4421860ce5b4902dc020b8c134ba1126c68ad6d5ae7316f9167202d880012,
  0x692cb03ca1c00019c36884134618b68315b8040449d15c6048130395fcb581d2e46280958e8b95d63f4801cc5be459728fc5c226c5b310174b780102977af3267a5f6126a95a9e3a6ee5a2d88f210ef0d90000ce1b44209a,
  0x328ac221cc5be4584512e720a1cd8d6d5ae746b8d7ea44528902e30240981cafe5ac0e97231404ac745caeb1fa40172ae116cc405d2db2e542e5d02c728114859913314a0cb94f00a6c90e04398aa9984d519a2aa822800,
  0x200b7c8b2e51f8b844db0c5fcb581d31d172bac7e8b66202e96f17211542e8a8f025ce41439d15af5b4d88452eb550fc12a058369ca32029c0fe9451b6e68201e94f798404160000da268b683110861833adc0202268ad7a,
  0xda2104d1860625b56e0101126c56bae316c40009026072bf96b03a5c8c5012b1d172bac7eaf3398b7c8b2e51f8c80b728107e96d9807e08a0003386d1340c4c30842db5e80ca2b5b811008089398b917181204c0e58a025,
  0x22cb947e0192e422915d0ba2b5e82202c7fee68ba878155501d6a875ae6c40b32a2dca041fa5b6601f80b00030c5b543ad7020b8c130892003f0090396287311581602b2d661aa66121540a230aa296d551dc6fe05800067,
  0x54c19a62cb5592b1dad5464b20b025843a500160492c004870160000da618b6b2a6eacc00129f1b8e81d15284000b0000670da6184d0840625b56e0105c62d8449000240981cafe5ac0e97231404ac745caeb1fabcce62df,
  0x24c496a90440001b44209a0ce0c4c316d5b804044d150325c80b1a650e6c6b6ad73a35c6bd57ea444e08d0ea5c62d88001204c0e57f2d6074b918a02563a2e5758fd5e66d8e62df22cb944522ba167e0b30f0346ddea8d52,
  0x10819cc306d2dab70082e304c0e45b42c974480449b1a2b5b56b9cc5c80498a025200b7c8b2e51f8b844db0c63ac401d50b0974a28d8050609d6049ff0047f6078446c407c3304e06b25aa8c975546fdbfc5c3b836800031,
  0x1744598eadb5ca2e570aeb1366d87eaf302c3a88d1a650e746b69b10581cc474ba240966160da09cdd54fd1b0609d5b9b622cc6a42238838c77207b858b24182a8178bb4a4d40160005b41f84e6c8decf19e02cb4d827000,
  0x8caf788b84e0002104d06702c220083b70321b918bc52e422915d7a75a1cc470a36a10a8b325986c0b00009a1080c43386d30c5b40c97245742e8ad7a5bcb596e0105c6b904481204c0e4800b6398c517f03a1f8b7d88025,
  0x5013cd4d296b06b9d6b8190005b4369860ce212bd0194562280b088020c61db8120dc5bc13a314acf14161752c413851b9025cf55cd07802c000b69860da19ebd02c2c40584401076e0643723178ac60138122de959f59cd,
  0x4ca2d1dd0da328e94df1bd2034b294ab44274d9e22430eb140808002cc1e15619c856ecc530a7a70404005879b33349baac9a2368004ac85c6102700002d5c6bd57ea4550aa729a52cb9c16000ae35eabf52202ca36a154e,
  0x59e7a69e90b0001b43396d06226842186ae35eabf5223c8734b3078234980518165400654686e1122e187b0104e8c51d81062cf418c3195b80901c0e822e4d1149144145bd6d09c63f1192b9891fe24cbf2fa634ba17584e,
  0xfc2cc454462fc42e1da65166000c316d0ce2696ba8160cca8013a3818260408b3252f6ea48445a0b3e1d53d0602cc000840ce2689757a2355c6bf5224c0b5c16016540a3519a461265f9fec5e7750ec998b39a352574ad1,
  0x1145c894ba37ba2045780010819c4d1660f15e88d571afd489300a35ae0b00b28d25cc94599918769fea4ad059eee69e8af0610e8180000ce26abd11a0f028c9732522e3a2b8d7ea44790e69664c0b5c1601902ca35da281,
  0x5cac517f03a620b84128ba136c75862db1726cd758fd5e60c1a380215eed059c3b8d85f87889f7a5300b90987460c000547aacc1a6da7f253525eeac81c620678b7617e2cc000671355e88d571afd4893055660c6458ac3b,
  0x44a458e8ae5980d1de9098004228b93a315e00036884062618b689a0cf5e88d571afd489300a3a8553ac2586a8f559832d70580640b28d0f0598e69e4202edce61b10208956fae35c8220899160240981c8b6098b796b0fc
]
private def chunks0RL_2 : List Nat := [
  0xce618b6884ae35eabf5224c0a361d8f12fc59c51d5660c04034318632b71db812228828af86e8f48c5e91600dee800135965a56c40ae51c60004d0840ce618b6d71af55fa9126051b0ec7897e2ce46971811112c5c1304c,
  0x5e22bc0018676e730082df2020004d0840ce618b6d71af55fa9126051b0ec7897e2ce46aab30615ec3ddb9d1020894899167a4b8d76ae51145c91884c980d1c4c0027462bc0016daacc1871ae362e2bc130fc15e0004d031,
  0x202618b6d5660d5e808068630c656e3b70244510516f0dc96118a3b62c99494b5908200a4690b0000c48086e11209c08318632b708a16f5f495c8080013419ebd571afd4893055660ca361d96715e4043708961f1e8139f4,
  0x5acc517f03a04ac745caeb1fa2cc802f31660003386d134618b6831108405718260720497f0885ac0e97231404ac745caeb1fa224d881122cc1aab22516d51d6bb17392b958827f25352567d524442cdeebab1022cc00031,
  0x6028c4c49ca62c5b1740388f4c683c9c13d8611f895b2bab96a48e45a0b2167bca8fe4445980013419c80d7aae35fa9126051a2ce1d99115e76444b0f1c62bc0006d30c19c4d0840625b485ae35c82244401204c0e45b1d1,
  0x15e38c858b315e000b69010da618422e30222244401204c0e4800b622c7316b03a5cac405d2e15b66cc718000da5b4c306720221018d47aacc1a6dd71af55fa91010630c656e3b70488a48a16f2be1b85c30f5b42712ba58,
  0x132000b69860da0c44d084a8ea8167d4924a0418c3195b80900922922882911ada5aaf1c7f8e25d64980016d0dab8c4488804c0e45b1d15bcb5a3188324a0016e3b72de42c00541a90b1c59800af55c6bf5224c15598328d,
  0xaa42657181111238c9281204c0e45b225444730d8d49074c420927c1320003386d2da6181889a1084049a1170201a032318632b71db8242161b85c30f5b42712ba584626247f9ca958ba1758e4132b958615b2ae7d0f8b52,
  0xaf55fa9109924a0403431876e42d0506e17095d2c3014632b18b038634610271672fc6462306f740cb40104e000618b6d71af55fa912e30222247184c44a7461740c2ce5f8c880288cca8451250005b4c3117aacc196b926,
  0x1d15c6bd57ea4459cf21d4382f5605a462051466e4cf26e9b2684b04884a80009a1095c6bd57ea44cb43792588c59c3cbba24c0004d0841265f9dd125000618b681076e1b885a5808200a46899000618b69171d155983571,
  0x4b0c0518a3b3123fd8b2e86060e13292d16898d8d0da132498b61942541bdd01029b933c9bcd0674ac07f8000624048b8e85af5c6bd57ea444aa233802fc072a32c743eb36a940b2053709ba889924a8000312027288b92e,
  0x240981c8b6098730ec9d16280e98803004a9fd32b4c63b52531ad0590b3e9ecf1518df66e03d060000b69860ce268189010da4d08b8e8af446ab8d7ea4498051aa051a04034318632b71db824216828370b861eb684e257,
  0x22645971ae50240e45b04c6280e986a7fa92b4167d3daa49d13e43a2cc5f6384bf8921f81017511ccc0270002da61833d71af55fa9101651ab5c164dba8e2cea154eb0961aab30603228d3011a15e4b8270ff5c6b9008889,
  0xbc0004f917050c8c9600030c8a6a9512a7a329124a778e2c0950000ce4044d0840200904e3b761eb70afad75a0b3ea90642b4ca43f8dd7dee78b60f17743fc001011085b4c309a0cec193eb1f5ae05abd06e76e764d8810,
  0x2db5c6bd57ea4405946ad70582cd832a00329f494b1f60413813231476b8c08068630c656e3b70488a48a20a2be4b6b38b85b4b54c5aeb5d02c87fd13a92b00952c744638aa34a778e110398c3652e7c2f12c07ece22206f,
  0x1c4a3e6e18852f36071000b07612c32d760d3a1634e5b0e622934d1a60aa0710001655c6bd57ea4550aa758309cb3ea404e0005b4c30b2020b8c448260722d8e6310164001db90b62c1b92c0b200019c1886d30c26880884,
  0x1fe002a32c6255341542a7a644b00028c5133e89500020219cb6986108268368885bcb59718260720481d2e46280958e8b95d6044449cc22c401728fc5c226d861715fcb28d78616f23fc00583a92c1aa0d485953c546289,
  0x110b597231404ac745caeb1fabcc5d2db02245972ae11f95e8ec819ae35fa9128da8553983583a926cd6b9b1ada0b027551a8e9f07129806c3fe89274874598bec7097f1243f01f2ea2399804e0004b1650ff9e3315732ad,
  0x2ae0003389a1090e8b31a48e0eec3f14e00019c4d56d2689ecf943a8e05989a00016419c4d084adab5ea954da7a9f21d16634f1c1dd87e2680008086d1080c4c316d16426833ae302c131500260720481d27f1124005b2fe,
  0x3b255e1a9751d512515c447a045cab80020219c4209a0da0c4c316d1126c57190016c0981c8125fc2216b03a5c8c5012b1d172bac7eaf35bc044e61165ca3f17089b6185c4eca2a2fa3c22497511d081ba96e4160fd45b7d,
  0x1868880d34090882c0d00020219c368841340c4b6986a26224d8ad75c64005b0260720497f0885ac0e97231404ac745caeb1fabcc089cc22cb947e2e1136c316f01902c7183f1570f0598f4ba9a7c6f4ab8001126c4e8d7a,
  0x2025b43689a10861abd016112764442de5c60981c8120740448b1005cab918a02563a7307e2e1136c316b0b95d62d97f0fd5e6a58d8934a26b5c5d571afd4894694e2af1c0b31e986b4f8ba9913266f6253ba8222580fae0,
  0x1095c6bd57ea445d4c88ea33064ddd3d6a243586187e3d2e662492e456f40ab80020219cb6986108268368885bcb59718260720481d2e46280958e8b95d6044449cc22c401728fc5c226d861716bcdd47514e0002c818867,
  0x5ac0e97231404ac745caeb1fabcd6f011398459728fc5c226d86171032744eca2aae35fa9128d5ae6c49a513034110a701f01a0d6a915784082cb7b9f80d4f43f24746c7a62e01a000618b68111127301fa8b6fa5bc0009a,
  0x4e62c40d28729c5407992473d0e86d9a4776138001862022100891673e5384a94e0005b4c310110819c089165c6099cfc0615c91e5f94e00019c3689a0625b4808b230c212bd01652cb8c262a01124005b0260720497f088,
  0x4b2e509c15760d60ec2549366894d8d86adabd14bcc44be7fe0d98c31f0eaa927b09c00042571af55fa9128d52c2c5cf079126f49f14044567991b4492ae000c310116419c4d0842520448b019ae35eabf52202ca3427296,
  0xfc07cba88e66103c0318c0001b44216d062404c30b20ce269718260720497f0885ac0e97231404ac745caeb1fab7808889398458802e51f8b844db0c2e22e96d8193a35e80b1d94542dab8d7ea4550aa71294fe13a16117,
  0x22cb8c5b0260726305895703445e1618f000404368840622c84d06730c5b4449b15aeb8c800b604c0e4092fe110b581d2e46280958e8b95d63f57981122cb947e57a02c766ab557a94b4911549ada9f21d1662fb1c25fc49,
  0x34e521611731e0003396d30c1b44209a5ae2216b2e304c0e40903a5c8c5012b1d172bad7f0893a35e8ec8b6ae35fa9128d4b29ce16556aaf529502985a40d8da274a934487f8ff0005b4c310109c064449d1af4058ec811,
  0xafd48aa154e09ca1ec1a964e62c49394e262540ab84e0001380c8161fe630c792709c0003386d108268c316d0621380b0191fe63058ae304c0e4092fe110b581d2e46280958e8b95d63f4449d1af47645b571afd488c7938,
  0x224597182651a3fc400977c4f4e021e43d48ad17a338b83fc001862022103389aaf405ab8d7ea4550aa758352c065438893a20448b28d29ce78799240f30f1f116b1fe000b6986202064449d1af4058ec81122cb8c13571,
  0xb06a580ca870224597182651a3fc789212a10ecc1cc080c9287f8002da61880d7a02d5c6bf522a8553ac1a96032a1c089165c6099468ff2625384bc0480c9287f8002da61880d7a02d5c6bf522a8553ac1a96032224e89d9,
  0x1095e80b571afd48aa154eb06a580ca871127457182651a3fc7b94e2ce68cd5c3a4b42b93bc697762007f80010826833c3b1569dddd43c12e6026114e00019c4d0f12430ec988002da6188089a0cf5e80b571afd48aa154e,
  0x8b85380016d0ce064449d1af4058ecae304d5c6bf52251b50aa758352c3fc552594e2538b59838d3300f21ea4669192545c1fe0003389a1095e80b571afd48aa154eb06a580ca8751a538d19ab878ee45714e0005b43389a,
  0x883dcc196b52d5c6bf52251b30119a46892792349177c45289c3fd7282580d3b418a068000672da210d20f73065aebd19352c2d813039ae35fa9128d1544812ca718591a623cc00981e4f222b466f549c39e18aed14087e,
  0x5ac0e97231404ac745caeb1fabcc089165ca3f04b07e7b655c0006d1340c4421862da2c8808675c609972039024c5012b1d09c3fcd20893635e8c9816022458ec8193a24007e2e516cbf8442d60742e5758fd5e6b5ca7435,
  0x4cb901c8126280958e9a41126c6bd19302c0448b1d9032744800fc5ca2d97f0885ac0e85caeb1fabcca743508855d4b571afd4894681a7682ac908c573c068001010ce1b44209a30c0c4b68895c64005b0260720497f088,
  0x9c3fcd8ad75c64005b0260720497f0885ac0e97231404ac745caeb1fabcc089165ca3f00c9d13b35c6bf52251a60c7b94e0341e0490d61af125cf2332433000d0000da268189862da19c591011081387fad72d660c7bae3,
  0x5aeb8c800b604c0e4092fe110b581d2e46280958e8b95d63f57981122cb94ec9cc51a1e0490aa1ac35e24b9e7745d44713929668e1a8447d01f8e23bb74c82c0310a6600fc550002021b44d1860625b442067af40594b089,
  0x2961387f81a51aa58988aa362b5c802f35bc044e61165ca3f17089b6185c51513486a11289b7501a0d6105524165bddcd3d0fc7a5f400d0010b1ca117214000b6b2a69a0fc1f8000ce1b418901164268421862daa58449b1,
  0x34494a593909c064449d13b2b8c1316701a96538c469811a515a363ccf54068000ce0c4b69011641b4c309a1095c6bd57ea4468cc8ae302c0981c8b61127640c9d1024bf8442d6074b918a02563a2e5758fd272428262a0,
  0x6280958e8b95d63f48504c362b5c802f3022459728fc88e8ac451727aa5d540b2a2dc0092dc090fc82dccb302de1126103500019c4d0840355e80b29609d5c6bf52251a0361dbba1560340016d0cf5c6bd57ea4405946a96,
  0x88fa01a800108618b68672022c8448ff362b5d718265c80e40931404ac7408916200b947e57a02c764440197aa5d54084598500c220450001b44209a0625b4c310116419d718260722dabd0893b2744092fe110b581d2e4,
  0x108268c30312da4045900d12e202bd0c55c60581303916c224ec8193a20497f0885ac0e97231404ac745caeb1fa4e48504c2975c6bf52209c3fc0d28d52c4c4551b15ae4017981122cb941a89f22e114bea2b62aed21a87e,
  0x500008086d062618b6867134210592e304cb901c8126280958e8291126c56b90016cbf8442d60742e5758fd5e62e96d81122cb95709cc331360cb94f9b90e9dca5c0501f9c51340015c6bd57ea44f41e923308a0003386d,
  0x625b4808b2ae35eabf52206a790b300d18ab8c0b0260722d8449d9032744092fe110b581d2e46280958e8b95d63f49c90a0981387f81a51aa58988aa362b5c802f3022459728fc13e45da38450284d1da4350fc1101434d,
  0x6182e96f0352cc0a223a2b1145c81f9752681121e4b8ada25a899e9a7c6f608c8444482da001f050000b698620221008916112b8c802e504c3f1ccbfd12c4d000101164b5d40bb486a1f82203f8060fc000670da2104d186,
  0x2fc0340006d1080c4b690116419c4d18601a25c4057a18ab8c0b0260722d8449d9032744092fe110b581d2e46280958e8b95d63f49c90a098a80a5d71afd488270ff034a354b1311546c56b9005e6044e61165ca3f17089b,
  0x5aeb8c132e40720498a02563b0d5da0442ae0d400067134212b8d7aafd48898c3b2ce5f8c89a380891d1b09773c30dda0960fd170f33e28d245c140002da19c4d01aaf40594b04e5c609ab8d7ea44a34068970509c66043b,
  0x136c316f0193a35e80b1d9ae35fa9128d52c068988aa01a0a1388ab73c314400978088cd234492cc791f112e22f0b223aa00980d47513464a1121e4b8ada8c125d139cb3b8f481da7cd442d00d000618b68672022c8449b1,
  0x3b24585b28d2ea6447510a059011234493c8f887411781911c0108a6580cc0e54603400036986062210b690116419c4d08909c3fcd8ad75c64005b0260720497f0885ac0e97231404ac745caeb1fabcc089cc22cb947e2e1,
  0x7c4318220e822ebd0abc0c540131dc9ff0055b4feb7d84082c0d00020219c368841340c4c316d01ac180884e1ff5c6bd57ea449c4c62252422ad6bae304c0e4092fe110b581d2e46280958e8b95d63f4449001f8064e8816,
  0x1642684216d30c0358301122c225719005ca2d813039024bf8442d6074b918a02563a2e5758fd5e62040d04e1ff5c6bd57ea449c4c622524350aa7584b0c6c56bade3983f17089b6185c40c9d102c765150782cc7901ac35,
  0x327440b1d951b50aa70810340d48bbdd7a68ae24a33808a68352f053cd2a620140d80680016d30c406b8d7aafd48890a7109c3fd6b8191127440b1d9022459718b604c0e546c2c88e0b115c048928cc1a8000ce1b418901,
  0x5ae064449d102c764089165c62d81303951ae781642c13e45dc98350004043386d108268c30312da034270ffae35eabf5224e263090b065ae2257190016c0981c8125fc2216b03a5c8c5012b1d172bac7eaf3022459728fc,
  0x240480016d30c03c078002da6180600c0005b4c300a014000b69860100200016d30c018030002da618010020005b4c31011080358301122c225719005ca0987e0351300680d0002da61880884ae35eabf5222422ac270ff,
  0x5b42a84d0005b42904c0005b4268490005b4260410005b42483f0005b42083e0005b41f0380002c81c0370002c81b8350002c81a0340002c81782f0002c81682d0002c81502a0005b4118230005b4c3013026000b6986,
  0x404778b40000c4768b00002c85d0ad0002c85a0aa0002c8580a90002c8568a50002c8548a20002c85286b0002c85106a0005b4358660005b4350630005b4330620005b43185d0005b4310560005b42e8550005b42b052,
  0x4048990f0004048910e0000c48890d0000c487909000404871080000c486906000404849050000c484103000404831020000c4828fd000404818fb0000c4810f90000c47e8f50004047d8ef0000c47c8ed0000c47a8ba,
  0x2520001892f2500005910125a48c001011644a4910000624a08f8002022c89191e0000c49111c0004045911f2360001891e232000808b223846000031236458001011644648a0000624608980030c4048b1120000c48a111,
  0x28400018948282000809462800001894527e0008094227c00018941278000809402760001893f26e0008093e26c0008093c26a0001893b2680008093726600018936264000809352600008093325e0001893225a00080930,
  0x2b6000c31b82b40008095f2b20001895e2b00008095d2ac0001895c2aa0008095b2a80008095a2a6000189592a40001895829e0008095629c0001895529800080954292000809532900001895228c0001894c28a00080949,
  0x37e000c322037c000c321b370000c3214364000c3213356000c3210352000c320c350000c320b34e000c320a34c000c320731e000c32032de000c31ff2dc000c31fd2be000c31fb2bc000c31cc2ba000c31cb2b8000c31c3,
  0x4180005927a416000592764140005927240e000592704060005926d400000592683fe000592663fa0005925f3f60005925d3e40005925c3d8000c322a3b8000c3229398000c3228396000c322738c000c3224386000c3221,
  0x66e9680006d66c9580006763e8bc0006763a8a8000676368a40009a6088a000067134c0913800108bb11200010826975a210002104d2ea440000422e543800036ade43600036ada42800036ad64260005927f4200005927c,
  0x6e89e80006d6e49dc0006d6e09d80006d6da9d40006d6d49c80006d6c69c00006d6bc9b40006d6ba9a00006d6b899c0006d6b69980006d6ae9940006d6aa98c0006d68a97c0006d6869740006d6789700006d67496c0006d,
  0x73ebac0008473cba80008473ab9c00084738b9400084736b8000084734b7c0008472eb780008472ab6800084724b5800084720b440006d70cb300006d706a000006d7029fc0006d6fc9f40006d6f89f00006d6f49ec0006d,
  0xcf0c18900013419e16b1000019e1530b0002104d3bb6120004209a774c1000084134ee581800108269dc3020002104d3b65fa0004209a76abe800084134ec97b000108269d8af10002104d3af5da0004209a75abb000084,
  0x67800033c656740004d4411340004d4406720004d43f66e0004d067878cd80009a0cf0ed9380013419e1d32500019c4d43963e0004d067870c780009a0cf0dd8e8000ce26a1b31b00026833c3462c0004d067864c4c0009a,
  0x1640c480d676c600033cc06c400033cbe6c000033cbd6bc00033cb66ba00033cb46b800033caf6b600033c7b6b400033c7a6ae00033c796aa00033c776a400033c7569a00033c7268a00033c6f68600033c6b67e00033c68,
  0xce3a4748002da0981300030c0e81d0002da0e41c8002da2d85b0002dabe4800002da400368000621b4a3831000212ba88400019c9e93d00019ea7b6a0005b4c32d85b0000c316d31662c001862da624c48001642d45a800,
  0xa440594681a01ab8c13039024bf844213074b918a0254542e5108f50da3f05b542a9c45d2cbdd7c4f4cc616764e0b14f0635e1311a506c0282c8000b20bc178001011b4368000b2202110220000cec3c338001640ec1d800,
  0x7465b85900009c3fd6b889032746bd0163b35c6bf52251ab8c13039024bf844213074b918a0254542e5108f516c4e09890a05842800571af55fa9101651a0981c8b68591a41616764e4040004e1feb5c448193a35c6bd57e,
  0x1eabcc089124382ca16101058206021251640008504e1feb5c06b06ae35eabf52202ca340c8895c61b45b0260720497f0884260e97231404a8a85ca211eabcc0891243827c8ba59164630409c772624e023f5058a78b94c4,
  0x51a068442130720481d2e4628095150b9442bf85b42c058ba9938791ac30cc89a3862ed0d78dca8c0680010a09c3fd6b80d60c2240c9d1af4058ecd71afd4894681a5c61b45b0260720497f0884260e97231404a8a85ca21,
  0x44890895c61b50e0261f95c6bd57ea440642700d3a23fd8310a1642601081a13e45d2cb936466303c893004895e93a32e40680000d60c2257186d04c3f0089124382c84c10a09c3fcd8ad7032746bd0163b35c6bf522,
  0xaf55fa912b65053cd5d84eadeabe5aa9a02244844b261145c96d30b156645891010015c6bd57ea44ad9414f357613ab7aaf96aa68089125c60984f9175b424c61bf82e4bb1688ea16400291542a9d60ec25865af55ab584e,
  0x9e6aec272af96aa68590f12424e08089f22e9656887311d125e4a2b164002b8d7aafd489891726b8d6d199010015c6bd57ea44ad9414f357613ab7aaf96aa68449e75c6098591011d0c2cba9621d4d6da822b16400059571,
  0x7f2d6522f45e0ab52c994a5f4e55e85b33813e5cb712fa0fc002e35c8044448880240981c86d22484d8a2fe074870128ad5c28a96d8b94422c80681a60c6ceab55736806800011224b8c13089ae35eabf522504adab79e7,
  0x4b2f4ce6b553885a83fb252fa69624d3e2c4af607d1134c2c800571af55fa91542a9d60ea501a020b72abad2a9254eb6ad70c8c6009319222b54e6363442396c258660cedc370194620591d90b4ae2e0ac83744ebad9482c
]
private def chunks0RL_3 : List Nat := [
  0x1522ca5202c34cfbcf89c42d41fd8648581e940b10ea32b4f6222bd39ad41a081b6f006c00571af55fa91542a9d60d69549adab5c0d03744e041db8b80dc42d2bb1a60c6103396c0328c40b23b6300498c9115aa0904e117,
  0xb096198303744eb70b119488961e6c86f9b0c8c9903f0015c6bd57ea4550aa75835ae0681ba27020edc33b062d81b80ca3102c8ec12214170b709198b5d0c658c09c39404888ad52169612b959aaf52969064a935b4a983f,
  0x21695d8d159049290d32989000083fc443a9155f7380126072a314c20cf283f800004edc338246321bcdbb234b63e5464d89b8a5c3f8000335e80d01076e1b80b23b462c6085a57171290d3480004a82b8d7ea4550aa7583,
  0x4420498c9115aa0dd17d71afd48aa154e1cb5a83f89f22ec8c1f029202bd2622972020000831834ca604ca97b0f360808005a406808319630898091115aa7316e363442394343b70dc06518d7a02c8eeb8d7ea44a345c037,
  0xd15c6bd57ea4550aa7583b096180b23b0488516e123316ba18c0126324456aa5896abd1f02973284e2573f505491849b236b1124720d00381ccdcbac740670dbbcd0540000d068020edc370194635e80b23b6307316e363,
  0x4e88b680065851ec3cd999ac81462ac093344b6800020edc3383744e090ca32a7406dc2130e9bef3a9328c28e0016e15976efb9ab9212140000d01076e1b80ca3106e89c33b062d82e085a576346108bbd339a5812c89f,
  0x87d35d091860000580d01063069950571af55fa91542a9d60d6b82c76e1b80ca3106e89c33b062d82e085a57634611e99cd2c1612c323b51a0910a2dc24662d740126324456a8aa1c831c851670f275224a467ea4e0b6906,
  0xc1ab8d7aafd48aa154eb076100d03744e041db8672d82e03710b4aec68c2586036404342d70328c40b23b51a0910a2dc24662d8c1cc6c68bd8c89f22e965e99600540b0d35412dac8c1f0020522654b98899a67156311,
  0x6324456a8732c4ca8248da34b2ac7005e6715442f9476523846d0000d00401221476e2e16e123316ba18cb181387283710b4b019d230937face126147618214d2800ae35eabf52288915cea4557000780f0007a6c8c37988,
  0xaa217e07b2915217800571af55fa91542a9d60d6b81a020edc3710b4ae2e00ca3102c8ee5202c51ab70ac83744e19d8316c7dc5189c1212141bd8d1840d0c60d3480004620970e8541612c302442848cc5ae8398d8d10812,
  0xdc0651883744e19d8316c17042d2bb1a3081a2bd016476c62521a6900008c412eae35fa91542a9d60d6b82c51a0910a2dc24662d741cc6c688409319222b54acbee2144849c1461b4d41f42463885aa558e051e1799c03f,
  0x55c6bf52251b50aa75835ae0b2a0d4860c1a01ba276346103396c0488516e123316ba18c89c394564c412e1f2078e686f0bc1e4ea2ea6704849c1460bed41f432948c710b54931532ae07a8f07e0780006f39a068083b7,
  0x328c40b23b51a0910a2dc24662d74318024c6488ad545e06c809869480b0d35419000080f0aa1c831e2390a2c01bcdb9670f2cb0199479656240e58cabb6340d8000335e80d01076e1b80b23b462c6085a57171290d3480,
  0x24c6488ad576e1b885a5717038055cab1b40016e15976e59c78bee0be0004997e038cb02f0009cac3a6fcf851eab1462e69aeb880f000ae35eabf522a8553ac1d84b0cb5c0d03744e041db8b80dc42d2bb1a60c6103396c,
  0x9b01080f000034041db86706e8beb8d7aafd489389214f0f68ea1eb8e051c0001006e89ddb8672d817d960244282e16e123316ba18c0126324456a86e21695caccab4053a0909335d5320720c728e40400318398b71b1a21,
  0x2c0c180d0680375c6bd57ea4550aa75835ae0dd1381076e2e03710b4aec68c20672d806518816476a34122145b848cc5ae8630731b1b199480b1501a60ff5064054836e0782f05f1b4cb03010151e51e590aa3100fc7cb66,
  0x76e2e03710b4aec68c20672d806518816476c658c0241387281fca403c0b0d33d30ff2007cb8203c0018301a0d15c6bd57ea4550aa75835ae059468106307316e3634420498c9115aa45d2c82a6460b07296da820fc001cd,
  0x34c078003060341a00dd71af55fa91542a9d60d6b83744e041db8b80dc42d2bb1a30819cb60194620591db196300904e1ca03c27c37ca47a60b0d307f900e087c81b000c180d0680375c6bd57ea4550aa75835ae0dd13810,
  0x7c00a4902a0015c6bd57ea4550aa7583b096196b81a06e89c083b71701b885a57634c18c20672d806518816476a341231963006c1f00203c45c153d3058698b005f132a5ec3ccd338ab188cd74246ae9c36a03600252480,
  0xb06b5c0dd4a51005946d575a4065464f161c068083b70dc8c41ba2717042d2bb1a60c6118cb1844c0a96e5492a75b4091115aa731b1a211ca19cb623b2b227c8b9ec7a62c8b02eb0bc0b1fabe02700fc0001076e1b885a58,
  0xb0606ea501a020b72abad2a9254eb6b18024c6488ad5398d8d108e55ae0dd13bb70cec18b606e0328c40b23b0488505c123316ba085a572b2a314403f9480b1501a67debae641c42d42a4ca40f07e002b8d7aafd48aa154e,
  0x398b71b1a21024c6488ad5a8553ac1ad703755ea50e544cb4aa4d6d2a60fec2cf258cb2ea34f10fe0b2b74b559ea969ed095b206c00024428edc5c2dc24662d741596307318caeb1bcf29751060fe002b8d7aafd48aa154e,
  0xaa354911bc71ec0001221476e2e16e123316ba06dc931bc404002dc2b2eddf72ea0f22c80001a020edc370194635e80b23b21695c5c319630446b8d7ea452904f9177c04e1fab931260fc00571af55fa9101651a06808318,
  0x2f45f29b1010015c6bd57ea440400b28d1644e2c2bb70dc06518b18398b71b1a21024c6488ad52169612b87912630c854552c01bdd00021ed3ca598351c06227d0f91ec0006b14a0488518c1cc5b8c6480b99768540a40f6,
  0x630428f21d4382d41234b29132408ba26005560c40682da0000b01a020c60c183f34c690b5d7a326edc370194628ed398354010cccd90195a45de996028e27ca3800646009d0147000041db8b806e1b885a576340910a227,
  0x3786ee9a17a0000580d01063006cc183f34c692bd19376e1b91d82413819e7196d4e6800a3c330e666c80c838906f0ddd342da00274571af55fa9101a0200594681b52c5ac5913824260ddb86e0328c51d90b4b00904e319,
  0xa70620d9800336299d71a5000c60e62dc6c688409319222b54122ad5668486ad41614620000106307316e3634420498c9115aa0913997a4009aa6bd3855aacd090d5a82c28c30003480401209c76e19d8c43333640641c48,
  0x28e6cd3519b86651c0016d0355e80b01b52c64cb59833480418c03f34c3dab8d7ea44a345913824217ddb86e0328c51d8244282e16e123316ba0c310a3c8d41234b213e45d2cbd32f4580d29b314446dd73f0202618004d7,
  0x23afc17f9860015c6bd57ea444e00b58552cedc370194628ed46adc246c60e64d7366620cdceb6d4bc8d5a439a12989911d7e05b40001aaf40580da963265acc19a4020c601f9a61ed5c6bf52251a2c8b69860e675085273,
  0x4e70a223960366000d257a326041db86e0328c40b23b0ce0dd13adcae35fa914ad22e965f817a8672dca11d448d4da26165366000d257a326065188164775c6bf52251a66db524330d0ce56a5930c002b8d7aafd4889c0a6,
  0x900e62590f919540e67a6c1ec000082dc9e4539db86e0328c6b8d7aafd4880b28d0488518cb1822273009302664bc830536a8d4fc8330a41af28d582a36ad516c0e83e2000d21832d75e8c981076e1b80ca3136640619a59,
  0x14446dcc1470015c6bd57ea440680801651a06cb5a960be690c199376e1b80ca314760910a0b85b848cc5ae8630731b1a21024c6488ad506e8bc1f9a6164484a51381ec51e7916d30c6cc5102f2367c480bf07f845c49246,
  0x3387c400010048851db8b85b848cc5ae82b20dd138a2236ecd7299c5e54d8b6800020edc370194635e80b23b0488505c2dc24662d7410b4aec658c111ae35fa911212944e1eaa4696427c8bbd37c0580d33a0004c8024cd1,
  0x6324456a9cc5b8d8d108e5ab035c629a430664ddb86e0328c41ba273e251cb699c49851c00534a6d4d559a4c0010cd2cc2888e580b6800ae35eabf52202ca34a396d28e00008318024c6488ad506e89e6bd381a0acdd9d36,
  0x338eccb68a71454e0a3800ae35eabf5220340400b28d2d6a582f9a4326edc3719b30c2c8628d719cecc7b000036692bd1931ec3146b94719c66dd981b0015eab8d7ea440680801651a06cb5a961ec2c4851d43c81e58c012,
  0x136c310d9dc9d4bb5fd9a95a6abe514b53a6a6a7ecdd530618001601d0f4cb68000200910a2dc2023b9fe0a70000401221476e2e16e123316ba18c1cc6c68841ba2f14429e9c0a2000930d21832d75e8c98e518a35c58d58,
  0xaaf3f512a108180a59580800f4e42a4b5354a6558cd53e2a3498d317ea178c3000a1743943297a147c4004f99ee1b9db91221e8717081011084d718390240e856adb3207f85b2fe5c8c5012a2a1728847aaf30e0e84ae8fc,
  0x9e6abd4d4b561400276d7caff572a1583a9cbfc003065a555d12a10818be40006e76e43c082e316c0e4092fe11084c1d2e4628095150b94423d579cf99ee4490e2e115ab6cc80fc3fd3b6753067a61c1d09865193f969ad2,
  0x4383f17089b61886c5b1d388f0bc8ea6ca10fa894326000ad962d156220027ccfe5193aa76aff61534aabcfd61ec4679ab658b4558780076e041718b62baabd595373c0a8a8a9e757eb0a3f311001526a428961e00146ce4,
  0x742b56d9903fd3a8c31145f33f987b265af52544551aa4b3cc30009f2a32754ed5fec2a691140dcc4679aaf96b3394c1e0545454f3abf64d375930000dcedc082e30720497f0884260e97231404a8a85ca211ea5748910f,
  0x9ee1b9db91221e8717081011084d718390240e856adb3203f1721fe5ff3b67530630c22c0a3a165602003aeda72a302a4fe354b4d69557420ac4f8a8da624c42f40430c0027ccf70dcedc8910f438b8408088426b8c1c812,
  0x55f2d51c34111605196986000d6d303126b85f9a080056cc468ad49adac980006e76e43c082e316c0e4092fe11084c1d2e4628095150b94423d579cf99ee4490e2e115ab6cc81fe9d4b497ccfd2260a5a532d0e07c4004f9,
  0x11084d718390240e856adb320bfe76cea9fca30fdb0a9a4c9a79b4155e5d519cce16ad71300b50013e67b86e76e44887a1c5c2040442135c60e40903a15ab6cc83141f8bfe76cea60c6184c0213e33f9461fb615349934f3,
  0x51ac44002b69f33dd88d15a16b5d4455154cb2662ac9000b496986e76e04171839024bf844213074b918a0254542e5108f52ba44887a1c1f8b844db0c4362daa092526267dfabf74a47c4004f99ee1b9db91221e87170810,
  0x20b8c5b039024bf844213074b918a0254542e5108f55e63f08921c3e2260408e67eaf4c4997e0e0cb1b701d3e2000373b721e041718b60720497f0884260e97231404a8a85ca211eabcc8921c7467c4381f1000bfe76ac9,
  0x3a66180006e76e04171839024bf844213074b918a0254542e5108f59f33dc8910f438b8456adb3203f0ff3119db3a9832d35a4be6abcfd2260a4fda254204c4f888b746260734041265f99636e03a7c4002d32621b9db90f,
  0x3a4c98003115ff3b6753069f33dc373b72ba040879125c6b904421c1f80485b03943684d70b145fc0e84d82515a8a9862db172641108f55e67c67f30f16aa30fd869116051854f39a4cb55788196b338c32983c029a6ec2f,
  0x2b2101831d26ab55d4c5286b6ce8260466c8d700034a65a760353de6744699d0002c43a9ef35b000041db8670d07d1a53550013e4082dc266c658c024138728e6363442edc3390b9ee102753061ca20aabcfd0d08c9a530c,
  0x6300904e1ca21609dae232618d70004ea9dabfd854d26233cd57cb59fb3754c36d000618132e304e0418cb18222b55934f776e2e01b90b4aec69809739d53b57fcf9518c2a693119e6abe5aadc2660910a123316ba04e067,
  0x99c90db6b5c7c6476550a06e0394410c7aaeb44340ea694bb0b0b5c000099718106313cce3024138edc33adc2b2c05918236e0584dbba36e0001854d29e6abe5abd33b0f789c2da7c81e5b80009f2a31b698604cb8c08319,
  0x6e40001221476e2e16e123316ba04e319630c8c410aa0be4283cba275c87c684c56e0000c30265c60418c1cc5b8d8d10b19222b5485a57048271db8671705641ba2f9ef3e420301622bfe76cea60ca3099b0a9e734957cb5,
  0x1823919692b000b4969d41048851db8b85b848cc5ae82b2dc03512b24a369822ea1e24ac002d25a75041221476e2e16e123316ba04e319630444410aa0be4c6063274c0dca5aca41a0ab907233256f9495800398a6502c9f,
  0x9da4ad071256e436850113646280003045d43c5b90009f33dc410e46948709820e000c18c30265c73a9ae4fe5a555c34010048851db8b85b848cc5ae8632c6088ad521695c339599ef3e420301622bfe7696136e4ac9821c,
  0x76e2e16e123316ba18cb18138728e63634425667bcf90808399688b118871861306aa44c0030630c09971cea6b93f9695570d13f588ad3a820401221476e2e16e123316ba18c1cc6c68858c9115aa270ac83745f3de7c840,
  0x2260027ccf760d3aa76b1130cc04132e30200dc20027630c656e3b704842ce61112b248db18b80ce8504e2575aa62d109ca634ba1ae4fe5a6b4aa0d579fa1a050173226748dbb0c118cb5b80e4260870500000d004012214,
  0xa16d70001672fcf69ba80064ec0855b740007da6acd453edc0002bb55742d4b29a3ecd700008802042ca62cd49cd61ed4e006659e173550013427129230c00273ce699cacc958001100408594c59a939ed4c52ce1e4683ae,
  0xdc42d2b8b8632c6088cce19c90df191d9541a995ba1010de8002e3110048130394260e856b790013e67b814080b8c448260da3f1bc0001a0cac268085c6e84081b776e19dbb8005db348680e76ec0015db5c99d33157a96,
  0x5b8c60e63634423958c83b3953de7cbb70ce7483710b4b0c305883744e584201b76b8de95a3770d4c4d464d09c4df2a0b7b528a50003b70dc42d2bb196304456e2cd298939f2b7c000b25674e06f60027bcf96f2100083b7,
  0x6c688472d41048c65bd9159e3388852ae0f3315e0a1f6f6001669139c0dec004f9140d7279a8c6f20416e318398d8d108e5a82c641d9ca9eeedc339d20dc42d2c30c1622014a37c22b3c67105f55cdd2670ce6f4001bc810,
  0x6eeddc000a06b8de4082dc630731b1a211cb5618c83b3953de7cbb70ce7483710b4b0c30588971000dd139610806dcaca2f9e75054637b0e01a90e40c260039bd08c6ded548a9310bed61938336aa0027ccf3518b718c1cc,
  0x6aadde701be076b3a5083b000de4082dc630731b1a211cac641d9ca9ef3e5db8673a41b885a586182c41ba272c2d7146133627410352326eca501d8009eede41ba27020edc339619f2101648e751a7d9504d5518c4c35376,
  0x134b2473a8d3ed331504d5518bd8353134d4c42051ab134001bc8105b8c60e636376e1b885a57170d727cce09bcb388aa8c5ec1a989a6a621029219ab9552d473a329ba2694c09a00028058cf76f2041db86736ec60e635c,
  0x222b541209c10cc301ba272c26dcac8700d4870982946ab39e6712b55cacc464f1a66df14a00076e9aa15b520be775aa8009f33cd463b70dcc614a4ce4d490e15c4c0be7754a0005686ae73c0a4d4a5000379020c61ae4f9,
  0x76e19cdb84006e89cb0812222b541db550d41b885a583a4b70e63634420904e086618268ac9256e41e455a94818428e4294000cb5d180e44d561aa8009f2d7279a8c6f2041db86e2169627b8673a4b718c1cc6c688409319,
  0xdc2e033a144ae961b19d236e88420161138b544303b61826a79a8c6aa1a94a5229c13788ad7059b5f2a0cf5a8ab491308c29d2957526a4c41ec52c0a8570a1f71b02ea588eead803cd0c1d8009f2281ae379020c618ccf7,
  0xa87514d720b856624000105c609972039024c5012a2a5fc0e84421316c44887a1c61abcc7aa21a04268003185b8edc1210b5d0564370b8428960c4886000281ae4f99eede408037630c656e3b704842d13812398444ac923,
  0x5180417181204c0e41d0fc312ba14a4e799c93159d38406846052f3000b25469f69aaa8174000162dc85592504c0e4093144d50ac78c040448fd96cb0028a5000086020b8c090260720e88910f438b856dce09bc455352cd,
  0x4426d84d15d16c772ac4f044a71e3090841b06966c766874ad5cb43000b8c130896c1130f0377000acd5a5396c083447ba1686001718265c80e40931404a8a81b00eab0c34004f9140d7058cf70762188910f438268382f6,
  0xa0c224aeb0c436ba092b720f22ac6b0c36ee8fc47c04742eb07894a2705898f9e00106ca371e739cb7e9f3433d2b49fd09d6d0a8020c0867a65c4e8000202258f9e06ee23dd0ae30240981cafe11084c1d2e4628095150b9,
  0x6280951535c9f2e8d7b28c5e6c359682913b3d67011559a274000a09f2d7058cf70762188910f438268382f6518041718265c80e40931404a8a979ba361acb414b704c44ad350fc02845139afe11084c1d0b94423d56dae1,
  0x9989055a0c3322d81d60a86f4000082e304c2248923f6ee475ec4023c0da0004e799cad156d336860011f9dd960f608eb3d0013808aacd59d50ea29ae416c9d798001402c67b83b10c44887a1c1341c0082e304cb901c812,
  0x426281ae2f35d04c5bd08012f011baa46126c9dd727119d39e6624c1508cd3009096ede8000a06b80ec430105b644887a1c5c2b8c090260720ea7ccf73207f84eaf35d04c44d070628221099256e50103c8ab64eda273cce,
  0x2043c892e36f2b6d0e012072b841d1903f6c4c4e800140d727ccf70762180810f224b8d6da1c0240981cae1074640ff09d6f4a30fdb130760027ccf70762188910f438b84082db3207f84e89a0e0b8c090260720e87e088,
  0x67911521b3c000d727ca8c9e6274132e3020c618cadc76e0908588622256499a14138b55f30825bc1a989974405378eeb7a486cf1f091d6f6001e8c4523ade8000265c60401224d59280946a913ec808004f95193dc373b7,
  0x54010535525621028f0008364ad13b96332ee1c50800a4537ab826aaf8c41311e08c50a0b137e0013e67bb3c10c040879125b6870c82e167800058cf95193cdbc8105b8edc1210b2b24cc372142e8f996f06a405379351dd,
  0x4c475a3116300079939b5c9f2a3279ac940439d469df3ed3315026a62090d5a44ba128b4b18009f2a327b88602043c891fe134b8d72089110b6d0e1c90240981ca135c2c501d2fe142095150b94426d9bf2c91cea34fb4cc,
  0xa453826f1153135c1352ce59ade6be5450209898c3195b8edc12428024444ac94e1385896aaea8c41eceebee3120001d8a06b93e5464f36f62c59e2f6142de46106a02084c4e3b72165649986e7cc58e914deae09a8eed7c,
  0x156df8082e304c2d81cc316fc0015a2b3a66b71db8242845304e3ec16477dbf0001629a94a2dc2b2df9b91dd0f22ae332940002c49281021e44971a1c6e40983c8ab1f91194a08b52800044159020dc82f8ab856df8000b1,
  0x2d660dbf0105c6099bfaea80824cac8001e248615b7f0002c82f921856df8001126b8625740b19cf33a662ae566ad1314f1a714cdbf1932d70a101a6b074049718105b82c8a6159000448acadc2240015a2b3a66b35b9079,
  0x63e1e449c4c0eacac0405290e41aa0d465a443278a1c29c2162146155a91e62cbc90c8590b0002245acee9256e51303ca94000449750791262adf11dd8988fe02026486b8da901076e62400112162d727b9895d056535294
]
private def chunks0RL_4 : List Nat := [
  0x2461b85c06742895c3525848662d8d32306aa510b30465860dc085ea8c530834f18206d56c2160000910a319630e0678ad236b5056c10690ee040010b76e1b92c2dc632c60a614ea835191300b936e0400112398d8c908f1,
  0x9f33dcf922f4e605014c556e0799311d68dce0c0001204c0e57f1b69f25648a0b16b93dd8216b3066d1e9d416f022da532c0c33155a0504e4e04002e82429a878b1f9f33dcf91141629cdae3186320456e3b704842c43040,
  0x4d46247892163e8580810f3fcb8d7208911087009026072781098fc074bf85ca2136ce043c8938988fc47b8370a22e2a96b70f315c35415a41a53b2160000981c812628ad00c27270e001668614eae18003a1656021c2800,
  0x2225384e2d55d4d243da1600056458a736b93e67bae842d39e674cc566ad13153870680d3583a024b8c080401440bc4332b0d40bc00112702ba855b1f34664619b830003c490b1f702000892e89f33dcac9f245e45058b5c,
  0x5c804444b795b6048130390da8798a03a43809505ae14546b814c0b002001ae4f99ee2c4ac9143e48bc17ce022ab367ad43a8a858200295c80bc002ce59b505692165c6b90440694cc8580011259c04030318632b7012012,
  0x222d8d6aa211ca3940011222b38166cf5a8751400acea82b4a7ccf742c4c10e159020c618c82410c731130f9182f0d0b0002253e67b930438b848a2e3022de56d81204c0e4ff21e35c0ea05a0b2b2000894f99ee10000ae3,
  0x6188a81d0884362d966a793df0c5c40005c60981c8125fc2210983a5c8c5012a2a172884db2d20d26d13b387000f4e239144d60027011559cb36a0cf5a875156900142c394082e35c8220ac8694cc85800318632b70091cc,
  0x4d6de045b87ab1505c54c5720e85c2b2b00e1529cb9200033867a4c72000078b756ea001718260720497f0884260e97231404a8a85ca2136ce18d7b8a000449722e304c0e40931404a0444495d6f2b6c368fc5fc87170d06,
  0x498e54c19256e44c43c8ab6d0e540016b38ee8dcb8005c60981c8125fc2210983a5c8c5012a2a172884db4f79f2044ff26b6eade1c33856573169c85472a000890895c61b50e0261f93de7c8113fcb91ae2165d00bc40097,
  0x5d09adbab7870d315cd05000ed2a0b914151028280005c6b9013039024bf844213074c5012a2a172884db38698ad9d390335682a18fb9a0013de7c8113fc26aac3975d1505d0b9541a01dd1b2b306de135b9500044808ae8,
  0x720498a35c30608892b7265a1e5bc4530ec00089392112b8c36a1c04c3f01c8126280444d35c42cba0178900ec140c182224adc9968796f114c280005c60981c8125fc2210983a5c8c5012a2a172884db4f79f2044ff1dc,
  0x6e44c43c8ab88cf488a0760004493596b24a4c602076000d710b2e8a83561c92e304c0e4092fe11084c1d2e4628095150b94426d80889a9ef3e4ff02f72ee542824c11e1d43b26b6eade1c339a98a1342a5390a000089026,
  0x1c02c993cc53bee49efb95312d4a73ab47340008e91b2334e1ca8001561e67c9141f319895b7014c30cc8bac724000c182165a240001126b88597402f9f33dd7188904c1b47e21c7241d9bc08b70e140280002241d8c1925,
  0x488518c0125b8c667bcf9080d710b2e805ee68b58b221417c9094c20c1e678ce275c6d5574ce6be2998fc10010e68001120a00418c1cc5b8d8d108126324456a8241380dd17bb79ef3e42035c42cba017b72262d543c8ab,
  0x3127748ebdf31200089050020edc5c0372161b92bb1a0cec60e622f048c667bcf9080d710b2e805ee6aa0d46686b491305e786e6c8516b3badc8988ab64ee49ef98972ae48001122ce1e4e03045d460c90c8973600028010,
  0x5d00bdc90c10d4870981892ce1e57537f72ae6853302737315aa1c1010ea1c9000604ad0d5ce27505308654673600273cce144ad18139a0004481209c76eba1ae10a2d6dc8988ab31339e672b43beacda93eca7046cc4800,
  0x3f34f9cf8002fa921163a7a7c85dcf00076e1ba24a3b68a5794349973a0018101076e2e16e123048850c589c63070566ba89e2b60041b56cec9e13034738000890500200904e3186324440903745e2196e4f79f2101ae216,
  0x45e2198ccf70813cc673ae604304352434384c1a506801ce7262ab435734271186750e790e9a474ee7e52a9932c6d4fb3f97e8980cb0009e6c9e0627173ef22432b9a2542134a1d911048c0a1d000604c02d7302000af217,
  0x32c00273cce5681400035c05e85974050020c618c812222b55c908021417c3c9969cf338682b46040bc001126b88597402f0a0041c90802141e472d41ab13e44ba6b0be35ddb8b806e42c372576340910a2dc246c60e6227,
  0x8121ac520a3a4e1ac004b598a73102a0194aea0daad840a0008910f13487038070000449812b49c40ecd235c9f33dc091cc222b8c43add020d8ce515c10c8843707218209d8621c260e6d750d71cb505be08c6e0314c9bb3,
  0x6320b4004f705eeb8383b70ce6dd810500dc90c088276307316e3634420dd17cf910c1a839024138850918402160ecd219696a6a8e530c56a814524098281ac040bc6c94281682d00064ccacd56e0b60bc08c916290003b3,
  0x5aa0904e3b70f6380853eea8a454a7072000449bace022ab36a0cf5a8751400b870200dd6e3b744e538339687dc1ac0011205e0ecc196b6b80b5bace022ab36a0cf5a8751400b87020b707294e5d40b40002f9eeeb83802d,
  0x34860c0810f438b85718261f826c44213134725d70931ac31230bb352664e938bc000b8c090260720e844213566ad18fa031514e1d726a126d88540009e3389570a40001ca7010a0f21c8001126307316e3634420498c911,
  0x438b847e09b1347258621b9ef3e4ff1dc6b860cd21b433a1aeac54105e38c381ef4f22a2684e730d05c5e39014c1d447c2b63eddc8a04d36424dc9a72744de014906210dc1e138c3268cd06c8c40800e83b710780f000112,
  0x7b1506a3069038d44bc00022443d0e2e1020de56da4ca70680620001783acb20a8150000bf12564e2c45e0006eef61351311500001783b076000894c5149380082e30240981cafe11084c1d2e416cc1412a2a172884db10f,
  0x4c0e41d2e416cc1412a2a17288487a1c5c23f04d89a392c317f21b9ef3e4ff35c0780ecbd9a11885e0b38793dec12a0d4612e2c5c39c06f0e8935870078000b20eb020b8c132e40722d9828254540481d10f1f82a090a79,
  0x2fc074bc2e54ead3e788a46f00207326b71e1c0540009cf338622b32f60008901011084d7181204c0e41d2e416cc1412a2a1728857f35c98b3801e0802d6dc81d8791565ecd08a81880f00011298a2927001011084d71812,
  0x9f33dc541670f27918209716233898ae58089180ebd7650134d52b58be4a5c8b960e02a0001120765ecbc9641d60f0082e30240981cafe11084c1d2e416cc1412a2a172884db4f79f27f9ae0a8156485b93d810025c588ce,
  0x720e9720b660a095150b98c2e344980e75c694672ea6fe41814bc232a0008aacda833d6a1d4570e004bc0002240ecbd9792c83ac1e0105c6048130395fc2210983a5c82d9828254542e5108f521e871708fc136268e4b5c,
  0x70c18566c1a149338cd82f0e065484404126eb9750ce0780008919bab038ea0888426b8c090260720e9720b660a095150b9618de4ca879384eb8d28ce688ba80737f7840a4ca80022466eac0e3a8260cb5888426b8c09026,
  0x9f2044200869e3388522d236a67a675416be0bc7021f36ef060b06a010fd9810a61500008935c9f33dc081dc21e7f84d2e35c82210e1c90240985b039426b847e305074bf84d8254542e5109b60785e05416b3066d035d41,
  0x5a66cce24c05a000542cd0d60008935c2d660c3583c76e19d8c1cc10c0918ccf99ef506a32d26863951319b1640bc909b77863043521c816430178006b85acc186b078c60e62dc6c688409319222b541221476e19c5c4f7,
  0xd41ee52bee4e69a9311e63ad1b8178002240f18c0126324456a824138edd6e35c2d60b6701150d7506a28e529cfb97507b05a0008916b0780441ba276300498c9115aaedd6e35c05e1ae628a42982c9f70b11ca3403cd58,
  0x1f2039c106b0004481683b078d7166d41686394759642f20bc92b720f22adec44c2629a8178002240b41dacd6b9505a1964078c658c2261cab48091115aa0904e3b70ceb70919cc10d3e67bd2242d516b81b729d5f1d1aea,
  0x9ef3e4200860d60d1963286d63040400e09e8720c93073afd52422ca7d4a55b86b00044a712b5632c601209c394edc5c2dc246850c58110dc09c1ba2f0cf3de7c84022273009086934021aa3282600cd0e0c11c8f06131b7,
  0x42842dae4f305e45678ce2148b487717c96b33aac541532590704d56e42004b8b119c17c9890a5cac9cf21d40d691919c5905e000891154c09c6712b5630c650f812222b54e62dc6c6884703b71700441b90b0dc95d8d027,
  0x48270e501176e1b81383745e04888ad50ceb70fb524a4e31cc513b094a4d2428664912c2949a93317d0b80a3b5421c482e150000f224649c8d5864593a9492939da0d60008902d0760f18c1cc5b8d8d108126324456a824,
  0x92b3f08221c208000893b70cf3de7c8110802181225a1821a90e130208d22049b7210000893b71700441b90b0dc95d8d0279ef3e4200867af1647823b2eb4a17d01550cca9978c10148724cba5260148823530140018cb18,
  0x542f5075104210968354a44594fa65ab9434f2054000224045db86e04ec6009319222b541209c0cf3de7c84010c14a2dd0a9f874941a1ca0e4c027b4a210000893d4022edc370276300498c9115aa0904e06710c4202945b,
  0x5f38016b5c1620f04005f64e9c56e4c5148531dbbee3c8396ac0726300498c9115aa3406b83b1700441b90b0dc95d8d024138728138679ef3e4201cc10d3cc759642f2b94d5ab49a0618358a818a7513000a490d14c523b,
  0x44817cc51493801683b0780904e21476eb71ae14c150495b90b20f277c820eb2f2f605400022539c280ee7d841000112078b7017cc51485301683b6300498c9115aa0910a35c1002c46807215139c280ee5ca2a000112,
  0x82c2300400760156c03800224d8d1089c428292712d305f3e67b99e1dc5f1b90e441c870e91b7260c31e0be31180ec002e89c04556702f000449ae03c05a0ec17ce0151505a18e51d6590bc9256e41e455bd88984c53502d,
  0x801a091b630dc19d0a09c5aa89d108274ae7287003b1405b0da85f6be01d75121078f05918f900e000894f99ee3043521c9464c0dbb4a0780008909c05e0b67f2d2aaf389588a49fac1a7ccf71c88390e1d236e4c1863c1,
  0x5b8b4ea08a4298c6009319222b541209c10cc18344f79f21019688215434072072722870980a8000c19718e304c7c41d8002240bc16cfe5a6b4aa0acd1493f6abced60d3e67bb186320456e3b704842c430123984450f837,
  0x1485318cb18048270e53b70dc09c091115aa19c4310b60c1a27bcf90813f6768a02c85e4540c14384c0358823e84958626e0d6000890679f33ddf734a0d67493730c0d60008902f05b3f96955707604003cc555d39c500eb,
  0x801a18c3195b8edc1210b10c01d138122221b85c0671393156a8274ae728522ae6345327386b2d8610593ee1a0391070794387489830c49c9b889b911d601c0011205e0b67f2d35a5506ab83b02001e62aae30d39e682dc,
  0x448178079d45ae6dadc76e0904e318024c6488ad505a0ec2fcf99ee2189821c1824503d9c17443e49599b34adf83580022ab34a7545076000893ee5d41ec168002240be7ccf705ac1a76cfe5a6b4aabcfda820ec08037,
  0x13e67b8400d0cb4898009cf33959ab1a704200011200f3aa6d82f9f33dcb58e302010034318632b71db82410c04888a14138b55ac914260870608e44b6b501683b0d64285437e4d480273ccea70acc8200033667a738a8,
  0x3b87f912a1360a0e97f41b04a6d9152211721d8001129f33dc080400d0c618c88602444460b594384c0bc0002240be7ccf75c604444b795b6048130390da1c07e03a4388417088b5e61d83b0009f33dc898113fc895d1913,
  0x3b87f912a1391504c1d21c81809570b902288a9798b9262dd510c0436c24e0dbae7224207590800044a750b112f3e67b9785c6044448260da1c07e21c4d622cbe00020801e754f99ee44cbc2e35c8044440760240985b039,
  0x4548845c97c00044a7ccf702010034318632218091111c8d650e1302f8000890079f33dc3b10802010034318632218091111c8d650e130210000890070ec5f2750b112e41017cf99eeb8d72011112221bcadb0240981c86d,
  0x9d44103b1081001d80010400f3e67bad42f844cbc2e35c80444401204c2d81c9dc3fc72d09b05074bfa0d82536c8a9108b92080016a10400f3aa7ccf712e2c4be2e35c80444401204c0e4ee1fe39684e4541307506c129b6,
  0x3fc2c44b8809b60bd799316eb01193a461260753890401d0308a3dd0e0eb9c897b1d6074000079d425c403751353de7c9fe16336c17b6b6a2de0f226b0e0e89d71c02f63acb2179a8ce45ebc4b59a4a67145f40641000007,
  0x11084d7181204c0e41d2e416cc1412a2a1728844486d438b857f3795b6dd4d7af7a8a6b8840003365ec82000224b8c09026072bf844213074b905b30504a8a85ca211eade56d8890da3f10e2e1a0c01e753900225767bcf9,
  0x68ade2112900044803cea16225c404db05f3e67bae30222241306d1f8871c801d2084203e3ae0e022d3581d000b8c1307c22a24c55b620f8000890895c61b50e01204c0e41d0fc11084d0dacd1581f2a344e1281f000112,
  0x3a91b89480001c041db8b85b848c122143162c46bb0275002094b32348c9e13034252000893b75b84281dbee2f0000083b7170b709182442862d8c1cc6c6c648881206e8bcd5808354cc9aa33156a41dca9410b54a615d2a,
  0x4f94294829f540a1903915a4ed15301960013e67bcd09c4a4e852835754acca8000200910a3b71700dd13ce799c930d119c8525f0004f99ee4c008024138c60e08126324456a84005e4a4670a299d37a6642b0ee79138a60,
  0x20edc5c4ea12e2c48586e4af2b01209c63136ce0837634b7091a1431609c3384005f3cc9497c336338759642f30a60632784c5c0db91e690b942904f0106555a4b53aaf70cb1f95068b24c91e0012d4ead07a521189b1e5,
  0xa8cb348acf19c4659d70a81dc4c5c891e0000418c0126324456a824138b727bcf90813aa6d8ce99c9317107709f4e1a414232c000083b71700dc8586e4aec681381c0c126cca8006ea5a08ad4359a4a40011201d3e67b930,
  0x2240401209c63136ce0bb7170b7091a1431621a7bcf90813a85889705e0388f21c182e41963ae32b51966cf1150c9e1303423c000070100482718c4db382851db86710cb727bcf90813a85889705e4c08f06a658e88db995,
  0x17019d0a09c04e95cc5b1a2f07049491e6b24509821c182e41963a275c6dc7c97c6e066c7597964ed941a17084ca00cb541a8d3d67081c26283d582e59349682901d000b34199159c4dbcea260344ac2324b599ea7ccb000,
  0xaee914deae0aaebe50b52c65800093157138be000020edc5c0372161b92bb1a04e19c4308512837e3091e00044803cea16225c400769b60be7ccf703a0401b840630c656e3b704842c4307245e89c091cc22248db186e,
  0x4c4c6d000003554b55c2c39e34b9581f9000a414fcf1a50ac04f50f51c7c40002faa354963d469ab4754829f9e34904f28e3ca002752bb38542d55850384002754db52d35a6aaa13840018c0126324456a8241381ecbe1b5,
  0x4c0e5069a8ae43f1b149c4966a000112aa35b56b8c340e04087ae3112de56da1c0c46c5708dc68c65c2333041e002a9551630c65db82439888e49bc77968110380015624c3c9c29d40bc3917c306da098a0500064cd2273,
  0x9e6a2ea8aa69ef36ea92c7a826a95ad6d0ed2d6a31f1a267e541d3e5874a5605183ca076752ef41eba9b91212944e0b598333664d001a876e81cbc0733c8fa4d40000a0a8ab6ad705f3e67b8103b843cff2085c70520a812,
  0x9e34a4d42baa648000810f134b8d72089110870e481204c2d81c9e0436b847e30507426c12a0a454c31379e98e86a000552aa2c618c81176e091039cc4461ba4988e04e90de5a0441b25500000225454282a29f20bc039c2,
  0x11084c1d2e416cc1412a2a172884db10f438b85bcadb3b8a8945d51a28a990419796a6aa0aab53e2800001120a001ce101d0ec0be79cdb9f33de8aaa25175b6a8d5254cb1e5a9aaa835195a9e53e344cfca83a7d461602c3,
  0x9c505d6b90434266670b0915c8299b5454fc0d800a76332000892e15de65cffa07414bac7992463a81c001121b6255753722a060e0320a00044a7ccf75ae6c54431d088bac4b07e80d18123a07000448082e30240981cafe,
  0x110de56da1c392048130b607279d09ae11f8c141d2fe136095150b94426d90019941065d03c15136000082e30240981cafe11084c1d2e416cc1412a2a172884db4f79f27f8ee02fa8c01ce15410a13aa8551456a6c9441aa,
  0x2f880000011094a39db8b806e42c3725763409d8c0126324456a82413819e7bcf908021860885192e5c2f09065417e309936081eccc8002240bea300738550679cf9350a182801d0ed3aa6dcf7020770879fe134b8d72089,
  0x80c658c1110253aa6d9994384c09b35963803810a073265890012568e790f31d28c2664002072d666c2f8b26c84300441640e00008bb70dc09c4331824ae8e4d86a40303204a6240e000891932ea589b94596a01e4eea62,
  0x5dea382519936e57900207336d9029008932664001129f33dc92b720f230d950c14384c09b35968e084eb9da8c281c00112326644bab72156c9d39a624d52dd000002240442528e76e2e01b90b0dc95d8d24304e19e7bcf9,
  0x9c4b5d48519370335039e841426c0019340e81c000c019a96866800224bad848f3414001db8b85b848c12214316690cdc1f6c80150380076e2e0088372161b92bb1a49090c138679ef3e42031963044409086a8d3cd434ea,
  0x9ef3e5443186320441208602473088837080b55138dd5d682984d521e888d0e3cb182039968f40013e67bd0aa28aa94452019a000178073853ce7c9a850c1400e8769d536e7b89b63004412086080666855140a4ad5444d0,
  0x1e85acc19a433664dba999630c64089ab080149b380b32b0590315e838664002b53553e67b8103b87f84d1b25c705e0b1c90240981c84dae402ce036771ade007491332000893721e804087889438371053093623d000112,
  0x96b31cfca091946e289bc659e3669e1b8000edc5c2dc2460910a18b0dc92008827632c6088a9b53f3c65aa93357266121b842a432039e80001d803cf79f2a22a582fa8c70aa085003b3ce754db56a6aa684e2536a4d64545,
  0x1107240902616c0e4f01e7426c141d2fe04a8a85ca2136c7a14fcb5568135c5a720706e0004d05692d6969f90961553d1e8000c618c8115b8edc1210b02473088b630dc2716aa2104e95d21a4805a0ec7894a2707a2682b4,
  0x9f26a14309b19b4a2a35410a00743b4ea9b73de90288a96664dc1e89a0ad0fcd13590b3c8ad526e48286d9990001d803cf79f2a22a582fa8c70aa081d9b6a6e78a935915147a1e80013ccb59a433664cdc010134b8d72089,
  0x58f52d45a885ae664b598332636d758f328cbf5750c3136000890950fa36dedaea28c36c001126e48286d9990000bc039c29e73e4d42860a136ea089ba506655128badb545534b5354a7d5ad133f226c0011205e01ce14f3,
  0x3853aa6d82f9f33dcfb57caff356912909c4ad4d42d73caa20dc000224a88cc96b30636ca82eb12a1f5ed9a800044975079126f686d8002240bc039c29e73e4d428603a1da754db9ee26d669159c4ad15acb5a5aa3d5bd12
]
private def chunks0RL_5 : List Nat := [
  0x6f2194209b16e6d182d8620004495055259e04d759e8020b8c440620829b409800630c64121cc386699e5a0d433070f40005af24cabbb702604c0002f3853ce6dcf99ef3c6712b456b2d5505133f2b0143283a7c79400050,
  0x448178079b73de7cad75115483b54b58f518e154103a6e04d8509d45acc19a433664dba8db27004ca8a1c0c43705e8cb75c04c004f79f2b5d4455259e18808040630c641208639888c60bcb4b603831000aa4b8d72089,
  0x37026e7bcf95aea22a954b59e0be6dac7a82796a34f35692d5505133f2ae1432835754a69f09e0263d1b90d61861885e8105c6b90448650826c59ab3e0b604c002a0630090e61c334cf1c5e800224b5e498dc76e87087862,
  0xc02d0f1c06e6e342d84700001c3b1c203a6e04dcf79f2b5d44552a96b3c17cdb58f504f2d460a13a8099aa9a0a99522a19c34ca878015363d0b598333664c6d94e5b804171ae42b21353336408e04c0011200e1d8e101d,
  0x3622e8448b82008a0080400a421dac9ac334d9d3912301c02c3018b84c04c004f99ee5acc19a433664dba847630c64089ab080149b236700c02ccac1c43211c004f79f2b5d445520207f84d1b25c6b90449c9829058329b1,
  0x4ae9616aa2705a90d1d98b634798ee9c73ad09e2c98148f274238002240bc03cdb9ef3e56ba88aa41daa5ac7a8c70aa0acf03a6e04d8509e73a809ab5355341532a45433868a2865074f8238f46e4b003152b5d6c24a792d,
  0x8661880011200f36e7bcf95aea22a9076a96b1c09d4505f518e101d37026c284ea08e040879fe43cb8d720896f2b6d0e065362b84d73048321880733508e0018c319022b71db82421604888a2306e48c1d86e17019d0a09c,
  0x3a6e04d8509d536c17cf99eeb5d4454baa4b1d67d41a8c79409d4508e5acc186210e099718105b81c81daea0260008900738536c17cf99ee1b9db81021e7f90f1592101f10e0fc7441c045bd310e000c999b3489cd3126a,
  0x1388700812315ab85722db2b2095152f34fc0d93301300044a6d91559b51571810630c656e0862220ed6aaea1ba37aa589b00044803cdb22ab36a282fa8c70a7516b306188438265c60416e072076ba82380022401c3b1c2,
  0x6280951503a21e87170b795b6220039c29b60be91115ae0b36be541a8d5167a84700256579a7e06c9980080022401ce101d0ed3aa6d82f0a06e009aa235045566d41a8d5167a80108e8284d8122000985b0390dac618a03a,
  0x6a45905680022404c039c203b3a81786e76e0400084724adc83c8ab0ec8fdb43772629a84d8002241b9db810808d8878a6a63eddcbc87600070a7502f2d660ccdb751b6e05350a640ac08238002241b9db8105c8b8c1c812,
  0x5aa884700dc00004c039c203b3aa6d82f1360997181006ec618cadc76e0904322f2222716a8ba08e2b44d8002244541dacd5d40b6a28a50f6775a93ec72a2e80011276edc83c8ab15a2c8eeb527d8e54568002623c53531f,
  0x38536c1781d02626e73cce9bcace99acd9e237408bb70483710a2ea6e43c49099e63ee68098009cf33959d382569327ccf70207f8bda115c6b91c501204c0e58a03a04a80d1540a052374000892000418c3195b873088b63,
  0x5614e48a889020c618ca1f1b80904e1ca398b71b1a212004456a86e21695d0a0869ef3e4200270cf33895d3828414c0e8771a8870983483a46dd863c14a8231f889b000448e14ea05eb9478b02150dc8988b103a00089007,
  0xe70809d589d536c5408012e2c468b7536ac08cd8eb262b944d800112040122145b801e754db05eb346e1159e33884d8a810025c6737503ac087701d0000dd178103853a8178ad08e2a00011200e70809d589b6b36714f1,
  0x5e0769989b9cf3395981d0004481781da6622408318398b71b1a21200c6488ad50482701ba2f10c1b98086700e70809d589d536c4d83b1742004b8b11a2fb8392e52523ad8109b0004481781da6622408318398b71b1a21,
  0x76e26c08088426b8c130390240e97231404a8a85ca216f2b6c878fc438b857f5062bac310d9c20275627502f59a6bc8acf14fc7d5028ba19cdc8238d4000448e14ea05ec08820eb262b945d00005f39e670dd5674cc4d800,
  0x10025c5888703a000891c29d40bc3b0ba08edc82380005f3a8e1076020b8c130de10025c58b751742e8000105c60983c8931561d8c1a3f6d0d8098a6a0ec000891c29d40bc670a611e11db9125156d806f00022401e6d81d,
  0x56a879e7a8f91731a844cf2044a1fe087000448878105c60987e21c9f33dc3808b4d611c0001d0a00bc039c20274fe754db22a0056688012e2c6a28870020001780738404e9fcea9b6075db8105c60984d8d408e45400d45,
  0x20b8c1300111084c1c812074b918a0254542e5bcadb21e3f10e2e15fd4184d4f79f27f80e85005e01ce1013a7f562754db10025c588ce6ea81423ba275c700059041d65e596131650de20235172202026a460a32d4d5234,
  0x3853a81789b2d649498c04136000178079d4708082e304c0040e85010e6a16b839024bf844213074b918a0254542e5108f521e3f05b09a0274fe7ccf76ea36d02847608484cd9a56c50ad259147ba74227bdb08826c00112,
  0x1122200902607284d8a03a5fc095150b94426d800887350b5cd8a88aa354832acf1369f81b4f14f6188fb4d55200040011210e04171826002074280073853a81789b306dc8929310f22adb409b000448438105c609800807,
  0x898a50b20750be2c9bf1140d4d65958350106e2080c3218eb10e20023c91c1b00000f3a80e8504d53de7c8010221018cb18222048e102f2d666c3137e3704501ab5906c0000e85000e70809d589d536c17cf99ee04171ae4,
  0x89847416800002c6009319222b541209c76eb700e85000e70a754db05e9cd35036a440eeb802daf8798ee9d64c51b81b00022401e7501d0a09a800bb70dc90e7bcf90221018cb182220484302f38404e9f8366e44943c8ab,
  0x6300498c9115aa0904e06710cb701780738404e9fcea9b73dc1b02d350b5c4385f2f08158206b3d660df8a3089ef6c2202d000448b59dd6e449498879156f622611d10e00089115076b357502da8a2943d96b3bac9cbfbd8,
  0x66441ceaab50c14c819a8f6d343e8608c0944d9863473a41ac001129ef3e420111024140d219b75cea0609ab010870d53326624c15a8600aed5081907a654aa94ab706c00000bb71700441b86e21695d8d01d0a090d13a2f,
  0x1387282806e4867316e36344242d2c4f79f204420111024b35774f19c52d5aa2b056a75547808a1f33dd408c2c8c322d1d23dcf724d13b4673544d800224700e522106e8be7bcf908014075bae750304d58082068725a9aa,
  0x4594f90ca497902e8004f910c1a8f23b70ce7005c01106e1b885a57634c658c02413872828243398b71b1a214b048e7b8400a40229949a0a29180e36c118c30e946d56134271235521164fb1d414a001db867380c658c024,
  0x119385b6051014000091ab010d50528009f2218351e40a0338588d7100edc5c01106e1b885a57634c658c02413872921a580cf3dc2011139804852b54690ad0d59d236f3427130c818a40fb0c53a82e80545947802800248,
  0x9d40b458cdb0274fc0e801630c64088861ae140670800e425c1ba2776e19cbc1293800d898b27048270e51cc5b8d8d1086e2169612ba141713de7c84022204aac4f36b2fc435b910d50a4b809b14aea0b200a0c07b99430c,
  0x2f04a409d3f03ac618c8861ae140670723800d9938b80dc42d2bb1a4869601209c428b7091cf79f2102ac00a2284c214a1c2e0305d13ae658178db8f92c818236b704c07523229b99eac0d527d35614a4d00a0000bc039c2,
  0x9b73a8e1013a7e0058c319022b71db824216218e6037080d8c370b80ce2712ba5844e884e502d10025c589780e44a40511559b5167a8603dccb18606a1192b00080022401e7502d1620bce14db10025c0081106e89ddb867,
  0x1393e42008605e02809b069db3f969ad2aae1a1073722d86113580a0013e5ae0074d6208b5b040260027b81106e89c00bb71701b885a576345cd8cb182220be7ccea38401df8cac2280280018312ec100380005f3e67b807,
  0x6e0074001129eeedc338010220dd139615b848e7c840630730430246320bd834ed9fcb4d695579fb504340aa5d4dc89094c2d80f1a53c11f204c001129ee0441ba27002edc5c06e21695d8d1730ce5858c0126324456a824,
  0x9ee0441ba27002edc5c06e21695d8d1730ce58517adc05e04dae0b100eba98216b7a60b48e14c03a074001129f33dc4313043830458b5c632c6017d41686898313c06e03e4168009f24516e1236307318c8a49473387c862,
  0xdc42d2bb1a2e619e7c840632c60889cc10c0916e02f2d07000501d9b73a8e10b100eba9823f107645098121438304168f9783204a601c6700d41b4e799c14159d33078002750b10c42a0dc0360004adb806205a0008900a,
  0x5a4baaab8aa03a0008935c162ba8358002240281783ca8d3dc0883744e005db8b80dc42d2bb1a2e60904e2dc246c658c1113993e66dcea384705668b100e455753047e2484169141f328c288002253dc0883744e005db8b8,
  0x44a7b81106e89c00bb71701b885a576345cc17cea3852b1750970d60008902f0a33a8e10b15d41440002f0d604c288009c04556683c0000bc1e54603a59e7011559a0740011205e0f2a30866320282881d20c1ae7f2d3,
  0x1e21466d8729fcb4d7505f104144001121e2d717505f1001c8001129f33dc4303c2fc0740883744e005db8b80dc42d2bb1a2e619cb08f17a44c10e0c1228c60e60246320bd0facd9e2f047c8510d6b4d692ea0bf3f440051,
  0x3aedd6e02f9c13b4cb03b5d4fb84006b000449db8b80220dc3710b4aec691382f0a3518bf81d9ee004b98672c33e478bd22281ca751c20d62c575051000144178729fcb4d695410e400089318024c6488ad50482701783c,
  0xeba9821212d60b5e9c551f24509821c1821caa08365a4899e181d000b7091b18398c648314c9461c80006b0a20280ecf776e19c0081106e89cb08b80dc42d2bb1a9f210017d46038e001a8369cf338282b3a660d800112,
  0x1262ad69446aae45035068646838098002242198c82f0d61440501d9d53f809ad35a5506ab906154ba80500003ad70e101d000448358510142c40ecf70220dd1380176e2e03710b4aec68b98672c2c60e6086048c6417cf9,
  0x6af496e123048850c5a2f6307318c983043561692269e2f0ca634315a6a16ba8831c7f21382d00020058b5703a0008900a9ee0441ba27002edc5c06e21695d8d1730ce5858c0126324456a8241393e42008660d3b67f079,
  0x5b80be7c8791262ae231147a4074c482d8aa0da73cce0a0acc525332980b40016b0220dd17bb70dc9a856a944860d8004f776e19c0081106e89cb08130141e67c8ab1701b885a576345cc49c462280bc0e98910c1a820323,
  0x5b36e750dc03ad65f8a473064c5398350d62a11fa6a3708d9314b701400017ce799c14159d330d6000894f79f210017ce00760f2a287ba8c1806fb494384c02880002602a7b81106e89c00bb71701b885a576345cc33961,
  0x98acb440898210bc5890ab014000894f99ee0040501021ede56da1c320b8400800014709ae013014000050115b82181209c6300498c9115ab3dddb8670020dd139610a224c3c8b80dc42d2bb1a2e73e455c46228f482002f,
  0x260026d9af3233ed859d34c518c1680015635861b123466457d01300044808088426b8c130390240e97231404a8a85ca219f2004fdcf76f2b6c87a1c5c26407e2fe112269463069d53b5888635a7391878b555e6d1bc08b,
  0x40535c32d36c09ac952ca44fb00a000448cb0101127cdae2bb11084d718260720481d2e4628095150b9442de56d90f1f887170afea0c268e4b0c9f27ee7b9904362d9464e45573314b01305abc58908b4c0d0585977,
  0x74b918a0254542e5109b6a12a12841a10a89dc390005c60981c8125fc2210983a5c8c5012a2a172884db04d56899d3b8eb06a000891f602022109ae304c0e40903a5c8c5012a2a1728857f10f438b85bcadb32e6629382d,
  0x5fc2210983a5c8c5012a2a1728847ab795b643c7e21c5c34184d1c96187ee7b9904362d8ff5279a8a54d39d3812efc8c0350e4acd73539a114714212858a9a2a683d0b66d1b596306668299072000b8c13039024bf844213,
  0x4260e97231404a8a85ca2136c1341aa7722c67604b132de81058baa06a001465049e6ad95a2b3a5ea1289a8a54aa26a8d4d58a26c001122433e400a8c0153cd64a8d3eca829282d52336c082e3083330738893da0981c812,
  0x2a30054f3592a34fb2a0a4a0b548cdb020b8c20ccc1cead9888260720497f0884260e97231404a8a85ca2136c7ee7bb795b643d0e2e13207f839298ab14104dd095080d6979a10a89dc1a8009e639d718260720497f088,
  0x1366d0b18eb2c85e5ec0350014243904d9d94bd4204d000b8c13039024bf844213074b918a0254542e5109b6112134f02771d65e5ec04d000b8c13039024bf844213074b918a0254542e5109b63421513b87200044855cf9,
  0xa0c268e4ae404ac301d1fb11086c5b0893dab25469f652336c1ac313a74126a29806a0027c80151802a79ac951a7d95052505aa466d8105c6106660e71127b55b0884260981c812074b918a0254542e510afe2420d4bf04d,
  0x5fc2210983a5c8c5012a2a1728841ace09f20054600a9e6b3aa204da455c2be4de6227ee7b9901f85acc186233713823c2b1286943900035e6baa284d00044a7c80151802a798106f2b6c87ae304c3f10e2e10720498a2fe,
  0x8161c8ad872000448083795b643d0e2e15c60981c8125fc2210983a5c8c5012a2a1728841ace09f20054600a9e6b3aa204d9bcc44fdcf732086c393131629a97b42b0e259233072000448083795b643d0e2e15c60981c812,
  0xae15f02b4de6227ee7b990112268ff07a2b6e884d96b3061882387a000c4e0c8b161acd04d800224041bcadb21e87170ae304c0e4092fe11084c1d2e4628095150b94420d6704f9002a30054f359d510269fb9ee640449fe,
  0x2a30054f359d51026d22ae15f02b4de6227ee7b9903fc5acc1862336d7423c166f0d9c043105da2984d800224041bcadb21e87170ae304c0e4092fe11084c1d2e4628095150b94420d6704f9002a30054f359d51026d22,
  0x59c15abe54409a1c83d0712d660c3109b6ba11cdfb78a8acb08e0947b4028004f95193cd88cf76262c5352f60e222c509642f311438800224041bcadb21e87170ae304c0e4092fe11084c1d2e4628095150b94420d6704f9,
  0x2b7099cf7022100888125193cdf31be01874a6dcc59c0d598620220c8ca824e155a0d4001129f2005464f702043d71ae4110de56da1c0240981ca1b426b858a03a5fc3f0c80253f68a85ca210153cd88835a453826f570,
  0x4025d5ad9d236ec324023208e000053196300904e1ca76e1b885a584ae19ce62dc6c73e400933222a327b96b3060d5ae1969b6fc5baa1f37c7059cb12464485863e23a411c00112014c658c024138729db86e21696033cf9,
  0x622db45030a9e739157cb599c90c75b547c613193232674c30e904d000448053b71700441b86e21695d8d3196300904e1ca44e96033cf9002b7099a8c9ee11d834ea9dabfd88b6d2d8611bab0a9e7391892af4c13165ab0b,
  0x138728091115aaedc3710b4b095c33cf9002b70998865193ddae2519b6fc50f9be38351a7da326193f0e921c7c84302b0002240298cb18048270e5012222b55db86e2169612b8679f20056e1339ee044200865193aa76aff,
  0x36e6adf08350000281209c428edc5c06e9f20056e1339ee044203196304440910b51811c268569e60d4df00c3cd36e62ce06ac58cefa025923c49094a51afe4fb4cc2e0689501d81d65e63e3d745a03000112014c658c024,
  0x44e96033cf9002b7099a8c9ef2de242473acf98791d236ec320ca3244d4102b000592a35489f608e0013986e9f2a327bcc59c0ad964a4d51a7da662a01d6590bca6a06af60f234d896ad116d0906a000890671e248605c87,
  0xe2000ba962890158001129f33dc05086002a3026b13162bd860a1c4e73cc063b70dcb709990b63058c1aace08f48a6f544ae0590bca6aaf89882b23b2eac2c1a800224134053b71700441b86e21695d8d3196300904e1ca,
  0x82cc30040a5464d9d989039ea165b483500044a7c8015193cc23d22ae15f26f00a76e2e0088370dc42d2bb1a632c601209c39496033adc2673dcb21790acc2d1da9196f1212422c3ad4f9f31d236ec3204a323733d665ab7,
  0x2a3026b13162bd860a1c4e73cc063b71700441b86e21695d8d3196300904e1ca44e960339cc5b8d8c998402220d66dace08f48a6f544ae09aabe2620e30a1881752c490e5bc481245f5242474587743ad3e7cc3c8e91b7,
  0x9f20056e1335193cd8983540548a6f5704d55f1310592c85e42b4ad6168ec1a80009b3e400a8c626029db86e5b84ce7983540548ab857c4c53793527321695d8cb1822258e143107e25d521a4796e164001129f33dc05086,
  0x14c658c024138729db86e2169612b8671713e400adc2673dc088402220494604d06aaedae25132d36dacbf108e19a722ab99d3315a296a2aa9aa5aaa5114e16ba4f3ef01519124619304e92626b6c2c1a80009a029db86e,
  0x51865a79acea893dc053b70ce0d4b5adc266f98dbcde33664cc180c1700441b86e21695d8d22708021a692ec18287079416816021b23670560ac0003532660cb5cf9002a31ba856592c2d892600b20014b28d9e615800112,
  0x5c533c15800224029db86e2169618cb18048270e50679ef3e41a96b002b7099a8c0b2659f31d26186de79cde337380c9a57398d8c088402220488d02b1ce8ed48be06388c8034f5828b88d5b37056000890a30b33827c801,
  0x3a46dd864164646ad094ec018001ae2ab9b7390238590004481a96b014c658c024138729db86e2169612b8671713e400adc2673dc08840222049461930b3380cb4f37cc748dbb0c056c2e048e7476a440f006464c727a8fd,
  0x60d3aa76aff622db4b6184614dd679ce4624abd304b56165d4ca35ba50748dba096192011900c0004481a80c014c658c024138729db86e21696033cf9002b7099a8c9ee5acc182baf95fe66522336dd42ccf37ccb25010e7,
  0x180027c8015180298cb18222b7099bb70dc2e085a5704885006174056d7128bf106a002753119e739157cce486f8e5511d0560008900a76e2e0088370dc42d2bb1a632c601209c39489d2c0679f20056e1335193dc1a80c,
  0xa44ef1649a606a0006283506a001bb3850e2000893e371cb58d58ea778ca97600606a0008900a0220dd13bb70dc42d2b82442819c5c4f9002b7099b19630445464f7018584ba02b06b3cdf333c4045adbdcde7e27751fb7a,
  0x6a000894f7014edc3381106e89e7c8015b84cd460860181a96f0807cc584db8970e21b885a57080c658c1117e20d41a8009bd3302b2c90e2000092d519c1c41a97906a000890ce024b54388eb5acf8cd58353ed5f2bf8c7,
  0x13e400a8c0e20d4cb05906a000894f90142180606a76e2e0088370dc42d2bb1a632c601209c39489d17a580ce0056e1335193dd6f08012e2c5f31d236e5858603546541072cdb37c11d674f5a88371d11682ff139ed11c,
  0x181a9db8b80220dc3710b4aec698cb18048270e51cc5b8d8d10a270244456aa580ce00499cf7080a301acf39c8aedae251556d65f8cce9989303304c2e6ad14b51554d52d55288a70b5c6a9f7642cad190ec6188727e035,
  0x36e585c2af10ea1e4498ab8980040011206b3aa76cf9002a317fb0a6dac458300a10c030353b71700441b86e21695d8d3196300904e1ca44e96033adc2673dcb9a3209ac30b61843a4dd5adaf15d830c260002253e405086
]
private def chunks0RL_6 : List Nat := [
  0x596a629952354e030004b5564a8e7fcd3b0f62006000aa35496780a0013de7c8015180298c319022b71db90b10c4441b8402661b85c0674ae89d8d00c0d40d5834ea9dac4679ce455f3392184c7c63ac8e8a02d8611babd3,
  0xb0e5aab30035e9db9d9020b8d7201a16c1502e11a7280c41880096aab6b753354b340c32a1a1e0d400571af55fa91542a9d60ec25865ae0655b56f9e61395fb0a55eb4e62cb5a935b40500c9af4b5452c23553c6abacd,
  0x5794fa78d485954cd67d110622248001007c1a18c31904896da51111382096a831000006b8d7aafd48aa154eb06b5c06282058b3e8884e02cc18378311124000803e0d01918c3195b80904334a2225484e0c05aaca44104c,
  0x245eb8d7aafd489718111120680902616c0e47d89a3a2982354313801c80028c0200f834318632b70120864b6730e30f92462aa5284d0000040628260c05ab8d7aafd48946a8ca8553ac1d4909cb5c162f006b55d4f50a,
  0xf413571ae40222207181204c0e4ee0fb44a84e0db14074bf8129b64548845c84d0004489792eae35eabf522a8553ac1ad7018a080b02c5e12d5458bb5ce3005f086442890080cb5c6b917001204c0e42a0b05fcbe03d000,
  0xa234cd5e2b3a7cb0c2684c062744449000200f8343186320904325b3984450d2121b0b55e40d006200006282ae35eabf522a8553ac1ad702c0b17830651aa32a484e06b55d4f50a5794b29f4f1a90b2a7853359f44474117,
  0x76e09085812398445b186e17095d6aa2104e8c51db1a7c04e09bd0f4243552d04f02ed600581c934134002a85473a4260000035c6bd57ea4550aa75835ae03141016058bc25a84e5193c6a4a8d60c0d6abd4853cb3d6550a,
  0x630c65db90b13e2288886e17095d1dca47c046826800002a080b57a5c6b9044888034048130b6072744eca13234c501d2fe7280947aa2a4422e43d00000203141016519341502a1354c1ab8d7aafd4880803707cc618cadc,
  0xb3564541a6551d5689400044800d71af55fa91542a9d60d6ba88018a080b28d5193c5875495961327484d25e45c971aa062a2c378bb5ce300430100e4e2164541a6551d568820000040628202ca32682a0af41e80804d,
  0x56825159cdba674e16514c27b521b50e52fcba86d09b000006b8d7aafd48aa154eb06b5c0628c511524260319e2b2d4101651ac38d54d09d2a80268e822e2084a0720200dc1f3b72161b85c2574628ed8d4a40bc98255882,
  0x216218091cc222d8c370b84ae09d8d09b98b2d69bacd59062aa0d4725936472a265314f575abd180d842f25b78616c1086808c3e64da566cc02c6199165816c00112002031db86e462b72b8d7aafd4894101651b50aa7583,
  0x4c2d81c86d134724e8a1b59a2518a03a5fc3f10e53204ab85155064dec32179e20b60008912f00245c970e81055c6bd57ea4550aa75835ae03146288a9213018cf1596a080b28d61ca2d8301006e0f832318632b71db824,
  0x568ace99aca71152014a9899e1e80020c59731566d41a644b0da26f3c54f59b2bd4e8c963a166136000890820035c6bd57ea4550aa75835ae03146288a9213018cf1596a080b28d61c45c2dae35c8044448886f2b6c39012,
  0x620015a0945674cca63567ca0704d800224006b8d7aafd4880628202ca36a154eb06b5d71ae40222244401a6f2b6c3d01204c2d81c86d134724d89d143684c8d2a00822bd8a03a5fc3f10e26304ab8515506172c311089b,
  0x2ca36a154eb06b5e62cb559a0b2a0d3256016c00001ae35eabf522a8553ac1ad751003145a8c50405946d499e2c396584c0622082d87a0200dc1f318632b71db90b024444370b84ae8c58d09b98b34d66d32282f8daa017,
  0xa440314101651b50aa75835aec183d4c596a0b1504d90b73e1630825a5506abd4851ea5d53d0f0b600183547aac2cd4bab0a1f4c9478820015c6bd57ea4550aa75830f4b2c2d85b000a95575470f4002b8d7aafd48806282,
  0x15c6bd57ea440314101651b50aa75830b61e95a2b355d4be6dd4709c2cd60513542a6e8785b0015c6bd57ea440314101651b50aa75835af3165a82c54144c3d547aac2cd609f90f4001692beaaf4b56087a0015c6bd57e,
  0x4628ed7181006e0f98c3195b8edc1210b10c8bce6111424d8c5c2575aa8865231a1aa28d3011a136ff8492465cee60601194b52c00b8a00007310d0d979026c0000122e3a0373b70203ed12ae303438c090398180e932082,
  0x1041ca87d3e04c04152318632b7012511398445093635aa8846a89b06200089001ae35eabf522a8553ac1ad75100314101651aa301885b9c4c3a74ac609a4bc8b92e9a0a86852a0354a2d834dbaacb3560abca654f841026,
  0x506b069584d0000040628cae35eabf522a8553ac1ad75100c551ce99a6ad559d3906200018801ae35eabf522a8553ac1ad75100314628202ca358305b355342714e953aa855030ea14b18268a05a5506abd4859a61960abc,
  0x161ec4d5db196344d800aa3548052c7a9336d57082000006b8d7aafd4880628202ca36a154eb06c1946031a95546a900aa92b502687a5481c95a2aea6736d63831001342712a1a1ea494dd410e4001562b19a13a550d14,
  0xa4d55aababd54b4441656da716145006e76e6c40810f44469d71ae4110069bcadb4383f0208690c284c5191a5c29c0cb94a290a05d326880c2fc1e898676184001120035c6bd57ea440989eae36d404078bb71ca371750a0,
  0x6f2b6d0e01216c0e5098a34c07f57083a5fc8bccba0c4bc2e5d34314421f8f21b48f0cd93a0a000044818cd75673ac0080c504bca97cd1ae35eabf52202ca36a154eb07612c32d79c74cc412c6136c22a4acb9e2a129cb06,
  0x5e4ace99d39a5f3ac412c613749984556aaf5255ed6d54ab2e88cf1058184500265c60418c3195b8395131530fe184001120035c6bd57ea4550aa75835ae031412bda220b2b68160dcedcd89d102043c4d22234eb8c4401a,
  0x51b50aa75835af35e718619a14243fac6a95546a900a54952675ac15094b8308009a335ec1d84b0cb5d83546136a5eab557a94b6556d2e9d75f43f80006334671cd70035c6bd57ea440314101651b50aa7583b096196bb06,
  0xa8553ac1ad760cab286a979880b0502c69d02854257daf746aa4a8fa82b481801a0201a18c3195b8edc0911134c4c8373594628ec4c8300013a2624dc9f4a3c50800015452a4ac11400000080c50405818d85ae35eabf522,
  0x51b50aa7583b09619835090615184d8a055937e9858857362e9f58d0600016bd56aaf3caa52d2547526982cb14000018801ae35eabf522a8553ac1ad70613caa52c60600000080c50405818d85a1334030d71af55fa9128d,
  0xaa3549638a800150699ab014200158ab55aeab9694c5a82186a8d5258e280002a3a6334d632889e418400001ae35eabf522a8553ac18610600c6a4ab1aad55d69030000029540310001840080c50405818d85ae35eabf522,
  0x4383f0090b607286d09a605c261d8a03a5fc09586203a0078910c2f1ea6bc8bb9663e2d0550000035c6bd57ea455be85a8d060a581313d5c6da8080370be8bc4016b15a280002b55aeac4504db1422a151861a72acc30800,
  0xaf55fa9156fa16a340c81021eb8c4481a6f2b6d0e01204c2d81c9d14c0b841d1a0406c7cb39a3862c792c8ad00044800d71af55fa912b5adf42d468195ae2a151a4ca72acc5006e76e574e881021e26971ae4110069bcadb,
  0x6300498c9115aa0904e50b51a0c1310a34c0468033240eed49a59d415e001db8b80220dc3710b4aec696e123048850c5801af48ed13a58ae35fa9128d060a58248069306051ec21ae664c988060004495acc55674e400d71,
  0x76e1b91db18024c6488ad5048270e6011ae35fa9128d060a58030ba2703aab990165c341e58b23902e800318024c6488ad5048270e6001ae35eabf5226483403bbcb696720ea10a17400000d71af55fa9156f032edc37231,
  0xa455bc0ca310220dd13867a16a341829615e2f8030ba18631439aea270e05a596500c000893b70dc28000d7aae35fa9156fa168ec0ca310220dd1382413819d8c1cc51a0c14b273162f2dc19c82025945957617c00000d7a,
  0x926280030a215e2006b8b15c0428a50795ca0180011276e2e0088370dc42d2bb1a0035eab8d7ea455be85a3b0482718c1cc632a3418296796898e4558164038a513828c97d7001f124ff457800224edc370a00035c6bd57e,
  0x2460401bb18632edc1222f398698370a0498a8ea8d5292688de38c318a28d7537294e4849c1b34d22a8001120035e818571afd4895ad6fa16a5946861062b5c554db98aace9caa3aa354856b186320456e3b744614ca106e,
  0xadf42c0ca8d00d4cd59cb515486d6e01021e268e4ae35c82240d3795b68700902616c0e4e89d94c046970b145fc3f01d025a0c80d861e285e45d2cbdc168c798f9a300c00089001ae35eabf522adf42d5028d060a596b888,
  0x52c764e8831a701d856b2715466c5330206200089001af55c6bf522020069302e304c0c0b397e1e3011b40ad000c9d8f99b154002b8d7aafd48ab7ab34de78a179174b2f705831e63e68c18800224006b8d7aafd4895a831,
  0x5185b8b598333664c0b07c4d6d88ecaa01145c919bae82a23cd3c5b062000892135b80417181204c0e41d2e4628095150b9442de56d90f1f887170afea0c268e4b0c0035e80d11aae35fa912600609885b0894375be85ce4,
  0x5773cc55000ae35eabf52251aad80b0760004496e0105c60981c8125fc84c1d2e4628095150b94426d9bcadb21e3f10e2e1a0c006bd571afd4880d2600609884489a3927710d831568bc8f1cc596b4dd558ad9e6c9d411d1,
  0x4d40da5bb721792b641a470f227c8b8a50105b6260ee6561d4310000022a80ca8c76e1b91882413819d8c57a0600594b076ae35fa913272d660c7b10a36a5b5358a33821bdd12566586de6c8429f0c38568000021d818282,
  0x22a80b2b496aa80440195e40fa62810216edc37245af40c14b076ae35fa9106215a59c2f81d10e074001120022a80b088020c615a4b534c0657903e216edc372454635e91d824428560182960ed5c6bf5224e62c431262,
  0x20edc3701d1414de9c2b303a000890010ec0c44401076e1b8550194620904e0676315e81801652d5c6bf522568bca62cb5a6e0f9462a003a2ac90aea10025c588c50be4293596d3821bdd12566586de6c8429f0c380e800,
  0x224188008aa032a1ebd03002ca583b571afd489db8311622c8a82eb7de1f4188000022a80ca87af40c00b2960ed5c6bf5221005accc862000449db80115406543d7a0600594b076ae35fa9110a3d4fbdad12406200018888,
  0x1127440b1d90626c50e09a5aea583b18312edc8140d605000000d7a03446ab8d7ea44980518304c42a80b0893b20c4d8ae304ca583b36248c2f1199a4326ed03c0d77aa36ca50620002a818001af40c40801a1fe98818800,
  0xed5c6bf522020b8c0d0264c498014362178188b581a000448140105c609972039024c5012a2a21e3f018001af40693121c1340c56b8620fc258abc4f0881880011221e041718261f8006bd571afd4880d26006098855019,
  0x170c65b913164e9c53044948cfd48b81e9492b2220021f2a807286f9e1342ac32c5180ce81b6f0d0188001120022a80c81a76e1b918d7a0600594b076ae35fa910802d6dc8989251572c9fa91705000000d7a0602a80b296,
  0x632444092d510d5e81801652c3d8a389600000455019034edc3723121695c5c319630445f8cac22e1f8001120035c6bd57ea440c05501652c1d80d028214750f2079032edc372312da17d1d81106e8bd6e318398d8c85a57,
  0x2da17d1d90b4ae19d8cb18222b5c4f9177a6f80d32a0740008dbb2c6542b551d0d9be108578000022a80b2a0034c60d31cc048edd8c831aa354805493446f1c56800034b718c1cc6c6884008aa032edc372310220dd13a2f,
  0x76e1b91896d1700441b90b4aec691d867632c6088ad718a2593011a15f2ca23a460def54973e034c2b5d02a30046de6f85e15e00000d7a0620183107e12c468180c53275c6bf5221540594b0760340a085079032edc37231,
  0xae35fa910280be428b68793c8750311930fc2bc591212944e1eaa4696427c8bbd37c0699504d051806c518ad740a8c011b7a1b37d9632a0841080007e060006bd03100c188c9d71afd4885501652c1d80d028214750f2019,
  0xdc8c51d90b4aec6488824022b5d4b076ae35fa913f1036dc89287915630c56aa3498281350360a490e2616d7a65903a86f6569704c849036000188060022a80c81a76e1b918d7a02c8ec85a570cec658c1115ae0c14b076,
  0x4c40fcd32a09a006c8b836498a8ea8d520142b5118c30e632a53b725cc64cbd26900c00018001af498855019034edc3723102c8ec5026a4872b41b000224004550190620180b0300842c6bd26207ea826828c034c60d33b7,
  0xae35fa910c31ac2a80c81a76e1b91881647642d2b8b8063546a949315b2d6522a4235385cc92d0360008903100c0696e318398d8d10801af42a80b3b70dc8ec0883745ec64888125aa48d6b83052c1dab8d7ea44109398b1,
  0x52c1d8c1b721561e492a47032069db86e4628ed1fd782372c14a2592152dd3103f00044800d71af55fa9103000c25c5501652c1d8c1b720f24940c81a76e1b9188315ae45c6d01b5469311f83610e4280d80000245c9757a,
  0x34ca81e201b000448008aa032069db86e4635e80b23b21695c5c31963044418ad7060a583b571afd4880324730625db90c30360fd262a315af809c11a165290f31d64b31240300022406c00d71af55fa9103000c25c55016,
  0x1860c5f01a654006e680a047ea32bc200962e54759ab898e903a83f000006bd0aa02c069db86e4760c14b076ae35fa911382342c8f31d68920c40001a632c60888125aa01a9badc398d8d10d381aa8480087603a09055016,
  0x14617c0011200c004550190ec0740b2a09a0a3271cd70355e818296ae35fa9153803630d75188084000890010ec0180e8aa032069db86e4635e80b23b0220dd1790b4b095d8cb182220c14b571afd489239836e44943c8ab,
  0x7efc418be034ca80214d014090d464b10be6ac2f80007e00455019034edc37231ae35eabf5222700c5faa46062000008aa0335e80b01a76e1b91da31916008088060ec0766828c9a21241ba2f5b848d8c1cc7e0e5653320,
  0x43b00603a2a80c81a76e1b918d7a02c8ec0883744e42d2bb196304441829612e35c588c57e21887289634864eac11a338f81d981b19c21c000014b227c3b00603a2a80c81a76e1b918d7a02c8ec85a584aec658c111,
  0x4aec658c111060a583b571afd489f00a03060fdb91254e29cc3c8c32624280db3d07e000008aa032069db86e46242d2bd7a02c8ed8cb18222f802f81106e8bc182960ed5c6bf5227e21085024306cfc0143951d65b5bf0a0,
  0x1ae2c4628870c4930d2193336339d9831000448008aa032069db86e4635e80b23b21695c5c03052c1dab8d7ea4417c1f9382340c5750b29489c53987912630c1401b67a0c4001120be00455019034edc37231af40591d90b,
  0x52c1dab8d7ea440a0594472144849c1cd3a92c9eaa460500000083122e4b83b00603a2a80c81a76e1b918d7a02c8ec18296ae35fa9108012e2c62390a0c41f8e69d412c9808d4b27aa9181f8000021d80301d0615e818897,
  0x9480040003f0020c48b87600c07455019034edc37231af40591d81106e8bc85a57170b7091b183980918c83052c9881b4a4a6f4e0d32a008484a6dca65c49b2a08060000fc0083122e4b855019034edc37231af40591d830,
  0x362767381d000a080681b000edc8586e4ae068000b876e04171826072018001120035eab8d7ea440c03b0aa02c0654b01a76e42c370b84ae8ed1883125c45c1f80605091cc1b7224a4c43c8ab1862c8f31d667af540d91a,
  0x9de6de311d42c4f4a140e80600000080602006a52016540c60d301eae35fa913b70cec64889cc06ec691782449891ca5939144e557dbfc202902779b75f9111cc3c42c42ec52bac1d00c0004f99cea30140000023dd71826,
  0x1f2785afcdc2e0125663642c405c004cfa10a101c800aef2b5ca8360000052394b2868fdfe031000004030f79e69300e81006ec616e3b7034c68e61230cf29014571afca0a9101624a4c40f1a6540008184a695a6ec80a40,
  0x24a05d303272cf118e69d17aad5ceb01700001800cf32720c41428202c9312381d0600401bb18632edc1210b0348bd8d012222078370674282712c4a4004729504d0a12a301b10102e902ac298072ab52113fa6ed51860e8,
  0x2964e4f31d67aa0fc0011200d33959d389f2a327ba4c76e5680810f1345ed08ae34380497083a2c280e05030000004a58f72733ceb8d7ea44495303272cf118e69d17aad5ceb01d0000049c83148e52c7bcf30515c6bf522,
  0x90017eb8d7e5040da912452622ad388073470cc513951080d800089020c6433cf39ef3e66f1b751849498bd22563e42f80000c2240801a948c658c0677ab110e6cf799c6dd59ab403d202882090840000ea609bc07400001,
  0x16c0c231c6903a06e6709d55c1ae78b8802e000e8830060000008f700ec9c558070001e4b38070be002914deae15c421000002018890890200904e03745e06885b1802e4e52394b06229c3703f1ef3cdab81d948108dd162,
  0x518ab0fa2403bd150310002c01bd9683600049433cf364e59e233572c071c9340c0040c00000660c075718e30255598a2fe30a074000060200dc0d2276346100e80000201a799391ee91c1881707e1082f83676e04171826,
  0x6098055ca403cc11500022ce0da223d21d04b9968bb0c4e001a07ea953c94592f180b9c180000024496b8865b8c18ab154a92872b680a2a63857387e000018083b70dc42d2c02413819c0d037634c18eb9d8b0f366ab4cd,
  0xae35f9411d1a44058929d988898193c462ce05c004f79f33a85a96e320be43100000205e798105b80c27ca8c9fc558aad570600000311202ec180801a06ec681088676ec600ecf3ae35f941522a8405892931a9d60ec2586,
  0x12c002b8d7ea440580c9d93a3111e82601d10b8b397e88c258000b59d4b4c438000024489c94b4a291d5da967fe188000010ed3e58882f272a3018871060000031129e605c0e8305c604444b795b60481306d07487170862,
  0xc0c00b86203a258130235c60418c31921606888a550575c6bf00c1414882701638ca6a523e04c03a21740c2ce5f80144606c2580000604cb8c083196304440d2dc9f33f9461330560ac0000c5042800006e10e25806282,
  0x3bca322a0a70008d9830aaae35f850016a455082729a47553837583b08edec310f5e83f11b8960000c00b81700005c310962342a8500a702e00275087056b4c5500000c18ab8d7e0180582729a94894c371d13b311053800,
  0x60d3de7ccea5193f9695572ac5516e21c0205b8872e16f2b6e061901540008900646cc1ab8d7e02d48aa123ba9c1bac1d8476e574e8d8602043c4d2e36f2b6d0e0fc0242d970a3730ec52c3af499a8e150240aad18e6caac,
  0x3ac1a7bcf96233aa769f22293cc9293144ea327f2d2a8355cab154436b700809a392b8d723795b604813190628bf87e11304a94a83070618fdde91ef12c0000ba3612c29c064f362205c0023603a2a8500a714e00089001,
  0x5180402015c10c19c352d165a4e0b0ada7a41e45380046cc1ab8d7e14005a9154209c8eaa729a0dd60ec23b7b0c43d7a0fc46e2b40023603a05c4b571afc1d8060a002c45e9123b24a4c4371d17a41e4b3b0414e00000806,
  0x228b4d8082604694e7f2e3628c1546010080718ae4e461421833aaf0d53159696115ef909c3d05a21cc588000f259ce0baa15e0000311202e8d84701d14e2b67bcf96233aa76887228b4d19b0104c8ec11a539fcb8d8a305
]
private def chunks0RL_7 : List Nat := [
  0x60c0c18a305024718ae2e30dc0401b86460208d8c886634445f013827487070b35168f484997e164cd1d801c31d3940e0002c00d9d1802168000092e3020c644997e668ea80e21fa8c2c800006224074184f79f33aa76887,
  0x234f9624a4603800003001ae35fa91542a9d60c272d3a920296b8a002c0300ea530341b8082223a2764d8ae37a00488d03a31883087412126000030012255c6bf04e1400594d522a8553ac1d84b0cbd169d49014b5c0601d,
  0x3442d6e5839e6898e4541aaf52059b571505593c2601c55265da5004e0003c96760824c0000603a29c180171635c6bf09f22e9669104e126c518281c024718ae0793c859cea0af5c619dd53b0020700b0319a8cf4088906,
  0x72a2580000600229c1801760c0740e0969e75c6bf09f22f48aa112526353ac18937a47444481006ec618c81a634445f282116809c86d47166070001120020183708904e0418cb18048270e50860cec188821c10ac301ba2f,
  0x426c517f03a43809570a2a172884594f79f2274589143204acd7bd205336c3832d04405c001173a2f485900013a1ac5880022410a7981006eedc85a2f0dcd5d300ab4e225880c33144e5572a4505027c8bb9112c001fe4b7,
  0x138b55f60ab0eeb940e00000c44835b789eeb8c0888902409836b144383f17088b2e637596cdb0440700011200c0040b8a70600709c8f729691c3103107f3cc2105f00e494989a332225971ae4022224443795b60481306d,
  0x38a0845172462ffc371d976e745ea81021e1e171ae411006c7fa1c02484c51a605ae6c58a03a8d2ed0129171968a9c73ac1723105822100e000890422633ce7ccce050a315a2b3a7007008318632b71db824024444a1357,
  0x628bf81d32d04a009153a317243910d56aaf5287aad221b526b6a0c66c2b41618f96abc120aada734bd06aa328b2529c401268e5475b9481445c0e000002448030172723dca5a4746c1881883f0613cd260420be01cd1991,
  0x244a754f99eec185528c3e53f913ad2aae558aa2dc43804171b795b6098c822922622c1080000c4480080703ac180bd71afc0305022b1145c918d22a840583754e3b2edce8d8302043d6b9b15c6b90440fc0242d909821,
  0x2e01c0e81c9ef3e588cea9dade010cf36db39169aaf9fd31411010630c656e3b704842c431c62661b833a14138960ba23215e08ce532d6181a8e933f7c848403800224b8c44b795b6098368631f887045ae165a64011000,
  0x5eb242389d1cea826db0104d49571810080c618cadc76e0908588639869888b6326619d0a09c5aa8840b9612e8f45010773781a990ad60a4ad284bc450a1d06550a07212464aad68e872ac13a03800189af60d405c00112,
  0x18008073ed5ea7caff9988fc0e28c9aaa7e925276e00bc7b943af95fe9101006ec618cadc76e0908581a3984ec3731a0629451ba3924a4c6ac3f321a3e5e181d00044800d7a5fe3de66143af95fe914f99ee7d82ccf3,
  0x3c0592883163c40b9328230000040311200e7dabd4f95ff3311f81c5193554fd24a4edc0178f72875f2bfd229ee07571ae4022225bcadb0240983682d2dc8218a03a438b84129ff3208aa04ba30524519680f24a4c5f981d,
  0x46de460810438edc9806e4a249498bf303a0000091200c7dabd4f95193554fd24a4ea81b82ff99850e7b88602043c4d02d3925b9040705c6b90448885b687009026436b858a2fe0743f0c8025a0c7fd1530c8120a48a3d1,
  0x65a03c92931127009ec1e00580008902310c04087ae3438098458fc046000893791822340804a4488718c31976e0904613626019c4e1ca618748ed3470460000091200f5ea7caff9988fc0e28c05e3dca1d7caff48a7b81d,
  0x47e3dc0e28c05f355b829fa4f4900eb780460b1bc81006e1298c3195b8edc1210b03489c091cc2224ec37067138c696a8314a25cc481764735619510d0e8f0c7c9b768e01c0011210c0408796e5c62256da1c04cb84c83a3,
  0x7da2b4001125a229c001127c8258001125be240000067e823400006948188001125b417c001127bc0c4000069580c0000068520b80000645e0dd71ae40240998a22a04a0740000100c01ebd1f6af95fe662ff9ef3e691143,
  0x8e6364000068f03600001d0660cc00001272350001125ce32c0001d4f03100001d088110000068d83000000660e2fc0001d1722e40000121c2f8000011de2ec0000126a2e8000012442e00001d0520a4000069562c000112,
  0x27e40800001280400000012883f4001125ac3ec001125ca3d800112108210001125c03d00001d4de3c8001128023bc001128043b0000066343a8000060740e8000065fc39c00006628380000063163780011243836c00006,
  0x232000034c12300000346322c000008ed1da0000094522a00000910220000008fa1f40000095521c0000094b21800000927214000008f71ee000008f81f00000081d23e420000012ac41c000012a84180000128641000001,
  0x13a1a417cd59b60b14838a2f223e78ce270a28450800170428845571700000eb9503a0008935b03c0000301e00c000893e123e0000346723c0000342f21a0000090d0020000ea5e23a00000934238000034cb236000893ec,
  0x2e017886020b8c0903a21e36d708265b6b9003b2d74603c075585e6494988696c536c55b8a1625e447b851ec420000b810c43c6dae1020b8c132db5c95e8fb57caff3327baff6f1488821903fc3dd96ba301e0397b558,
  0x1cbd98302cae21dabf01ba7f4893005e6c4178000b8176218878db5c20416d9903fce8d9680f5eca3171ae401d56034cdb714c180903a04c0bd798b12084201602c00021808088426b8c0903a1728856d8f71763b6ab8bb,
  0x2e548876a8c2dca09d18ff17c0d492b624c09c40d98c0bc0016bcf702d5c6bf522a855383b29609cb4d4d54aaaf525780350980d4002f6032aec060ed0002e0508bb10c43c082e304c3f06dae15b601cc80143fccb5d180f,
  0xaf4040448ed504058ec8ff3a35c6bf522a855383b10f1b6b8571826134724039256c498055a71036c10c6306b082fac33a3004cb45089b99a6b9564e3210000232976fa284000b8176218082e304c01c5085e9ef5c43b57e,
  0x6c4050004f9ae35eabf522a85539722e360d612c35871433d2ab8691420005c0101133e476a821fe6c56b816ae35eabf2e30240e8878db5c24214b04e5a6a6831d499873119680a418820cb802444e82078a30c60005c4f9,
  0x5ecd70cb05901e70a663a32663502b1b714e0c43980f000051bc81076e1b8b92310183b47b81b0002e00388602043c4d1c95c62256d8261f82ec2f4f9af55c43b57e2e548876a823a20587f9d90c6051968a1036a5930125,
  0x42848d8c15e81c6e8024b50c64105091405c5c0d846d4fe41c1a0039363b40038e7be1d4508001713e54601076e1b885a586307301231900e0a09586b5663e50facda70d25e52b106926c318006b87082f0001ef3e67b867,
  0x6f20418c3192220496a824138b70289d42f8144000b805ede408318632444092d50482716e3276082ac2890a00003800d58210001d1ba0008010000b89f20416e3b71eecb407a8c0bc0bd8200789d36d9506e2169601209c,
  0x5b8edc07a8c0bc4201786e2169601209c42819c91b1800e75092931347139302713f0a187695e81c6e8dccb5a502908908d228d241a0039361a024558ab433556a92a66334000b811b1b4b808d0004395754130c448000b8,
  0x44eb718cce00760f2a1d459ea5a0300f96920ec000b81ef3e5bc8105b8edd9680f518178850d40ce0dd13b1900e75839962654010288cd0853801d83ca873d4821681f2284020001703dd968732c4ca8021d61a80418ccf9,
  0x1ec180000b81a81781790c1ef3e67bb79020c658c024138729db86e2169610a0675b848c1ba27a821ac871040a2450980f98da2346dce1a0a8244282ea50c3156805354ca92208e7f8144003dc7221d428800020edc33837,
  0x210e8c8503b00e0bc9289389c9c53017c3464c4020d40dc42d2c3182220498da482bd0382888e99c0a02812b0c6acc7ccdb6ad441a38a406800d04a9200b26ead0480900006a10c208181fe3d811c5903abac11c0012188f,
  0x1a83ddbc810632cb67cadc76e03d4605e210e8c8610a0080ecc88483cc144821dd7ce010004f95180418c3192220496a824138b71264ce0504ad598f9a7014ca13216901dc28800170de67c8105b8edc7bb2d01ea318c85e,
  0x7466dc8503b26201c49851208494241dd2f81d5c89301b6215861141ec591958080a513891a141bc010c8bac11c9811722ca7c92431ab496aa80d351783a3240200024734295aa009e236ac10e0c6000371197b090c24000,
  0x6f13e5db8675b8c64038f765a03d4602f0bc421d19b72141441d90424a4c4498483ba1d4be3911f2011b80040002e00a379020edc3710b4b0c658c0241387283381b9f33dd6e0370343a9139736f03dd9680f51817817908,
  0x60cbfd88cea9da0867f28c266db679ce46148c8e32af6193167e1d21b60787c2ec15e30c4b3b01e2010000b8036012750146f20dc0801a1d489e7b9730488516e0fa5a60857b0210002e00a37906e0400d0ea44e06e7b973,
  0x9dabfd8536d60d3dc441232660401b83a632edc1210b10c89ce306e0ce2712c2320d4304e530c1b67487c01e15ec2d9fa600280000a3790200dd8c3195b8edc1210b03489c091110dc19c4e2581d4b54e501b9ef3e4b9804,
  0x1153dd7188904c1b47e0db1160840001b02043dbcadb1b66417081b00009085a142e806c0001b11005008024216850ba014000010454f9518c4679cea6f13dd09adc1840405d8220360000208a9f2a3188cf39d539157cc5,
  0x3c206c000012215600b80017001010810632c601209c39422a7c8860d4edc3710b4b019d6e4f75180507b81b26605dae1960b336e664ce52c078db9d2818c3000a329e1399710140002e06a01e062c2ceb1d44c11a40f000,
  0x346430083b70dc350c8a6003cc6d1dbfc03c0000831863244452bb70dc42d2c24850c57a07499006149a981e00022817cf79f20840808618236d123196300904e1ca76e1b885a580ce932670280a04ac7eab32322329c30c,
  0x20218354f706e89c0d0ea2e63dd8c8c11b61780bc0c76e19cdb83b2ce4c078b492fc68d8982f0dc42d2c318223562a0906036411ef9dd2c81d4be3571ec1801a0a593687e62b9f568e9cc309203d49e924d404606c00271,
  0x694145282e03c350c8a6011aa6002ccf55b314d52cd56b51a4d00b00a00002d28476699fe41c45c8b0fd53e00a000db94d68e05402bfc8388b9161faa7c0140008a6f13e67b9f66e0a6293d24046078000b8042229bc4f9,
  0x61814ca11e1690014000b80420416e01b21d3c4453789f2218354f706e89c0d0ea2e63dd8c8c11b61780bc0c76e19cdb83b2ce4c078b492fc68d8990c05e1b885a580482710a123630444823df3ba5903a97c6af1b47b060,
  0x9ef3e4108105b8218608db028015834fe20c43aab8040002e00208a9f33dc1081010c3046d93006e89c0d0ea2e6051123196300904e1ca0d4edc3710b4b019d6e37800e3dc2f31302f030db90a00a93267028256acc46538,
  0x9046de238145184281d9671e25f9e90150001ba798712087748fbd1486050004f90080145a826056b8c3501010c014000b89db3a988b069f33dc020075a6b4aab9075b8040381fe17c38e4112526224c8a3d200a0000208a,
  0xae46c5f818000b8c090e711084c1d0b94426d87a8113b8de57206968806d5a2ad82ef3cd901e000048738b698b2d5f5290086160c92b84f406c000b800a3de7ccf700801c08040632edc4301a0ce1a8608301b6d7098017,
  0x11084d0d9fe0e02d80290c1ee01003c479047ccf30be38e27579d5805e494499313eb4fdb14f115882d38b886082c4d19043bb14cbc88f1ec07a6d8183544355a8f2a64060000120743805b2b4031341a7b4e4c2a4019058,
  0x2280a4959047e6e44478150002e27ccf70080147b8155c604444b795b60483687007436d708182287ec1785e5e6494499317a4014000b802ab91718121c00940889a392de56d8890da0987e0e71b6b868330c9ef3e4c803a,
  0x11ee840434f0360ce71541a8c82c0080b8c323cf334e07015c1ed3e010000090e736c3d4862b456b314d7d4635c27a30cf13cc06c0d8001d83d847822001332670282f6645302b38514e10181e000411f9b9111e060004f9,
  0x2c81d62a97c1ec584dbb8502a0005c05e05f3cc860f700b3e67b80400eb8d72011112221bcadb0240983689a3927f90982c1c039c1d0fc1b60945cae1442642832f37464944993117cd8855b043460540f104044781ec179,
  0x17002008318024c6488ad5048271dbadc9ef3e42005e05f3cc7b8050084944993102a932670280a01ad59d380a65088c8776423d88a0da02a0005c02f0bc3dc9889324a020083b70ce0dd13cf79f21000280400e410241dd,
  0x280007d91f0ea078000100482718c1be10cc642e81b0f637da48db29206c003347544200d800170010039682ff1540a8001ee0167ccf705e17804010080c618cadc76e090431cc0ce0541e541002439e19b72140ec04000,
  0x2a0005c06e0293e40428c00a4102c81e9e690d6481c51a054000b89f2021460f700b3dc0204232d380822f613b3cd6730104d5117181006e1018c3195b8edc1201a2224cc338ea5aa5840a0150375140f2437a2f8c3aaee,
  0x22101dbadc5183dc0280f65a03c000b89f2a307b8105c60984e8590261c4098000113e40d88902a04099adc02a0005c0081ef3e40200776e0417181204c0e84e9fb3e711c0d8000293e40428c00a056660d40ac0c453873,
  0x113a802cf99ee04020318632b701221401f3f9698fa6aa03c000b85b8c60044ed9d4c45830059f201d461339e7391579c698ae8cb61b55e217c7880f0013dc0401402a04c08bb706e89c078672c2020004f79f20200a013,
  0x9f2010038bb2d8de623810228c618cadc76e090091114282716a8fa9fca3279ce4614abe62cb536a17c9c0a70621d00d8000ce269db815000b85100140013dcdb8089d4c18028042c203d71b7904c2ec5a9135a555c07800,
  0x5a73cc928932622a9e911400a0000a01503602276cea622bfc078059f20127f0b5056a30fd8262293ce7230a074b8d579c60213165ab1976e0908889c5aa2bc4b13814e0c43a0050000540a0b80113b6753115fec1807805,
  0x140b8c088893180485f2223620ea0920c01e0005c005ae35eabf522a8553ac180c0ec01003ad35a449449931a8355ea41075b80405f2e3112098d88b26c52086233682457c0400002a0505c0049f202007b119d53b40d805,
  0x341b90a09c476188030020360d8db86803c038d681c9e33c946006000c95848a903c000e60050ecb1965d469caf290f81c0002e002d7aae35fa9100400f2c9304558887600d8001715eab8d7ea4498138d42a9d60c052d7,
  0x382ac6e327a8c68cd601e00c0010a005ae35eabf5220ecc100e1a39e4079461ad9e2070000b802a016b8d7aafd4883b09324b50aa75830115240556d5ae2800b00c60c01003cb21569c53030434603c08318632edc12086,
  0xadac9454b35756c0c331c40f155c56aad22b4bc0e00002a2e00a005ae35eabf522a8553ac1808a9202ab6ad7140058063060ec010928932620184f9174b22c9e906e1125811d810630c6412086034445f2827168e8c341b7,
  0x3b55ea429e0ccb3e624005180f88d25b0c427c0e0000295c6bd57ea441d956d39a5ea8ccd115a70da98f0f103a2984201d00005402d71af55fa91542a9d60c04549014b70a9ad70221900331838c219db8a002ca69784b5,
  0xf01f865d571c35b9568db1994e47e8f403800078120038070000150282e0e216a7570485481d00001450016af4edc3723b048852b8d7ea4550aa7583011524052dc2a6c618c91103442c088065aea69784b50180100e182,
  0x444b8c448886f2048130b63a26c509adb1c039c1d0fca0c2e5062218243d45f1c788f1608ba880d80180000600a2800b571af55fa91542a9d60d6ba9a5e12d4045490155b583318632b71db886024718889535aa0740e0ad,
  0x530c829f0493f53626e0465194040e0000eca095dcf30180005c2e304c016b8d7aafd4883b00702c0354b26024ad88040000280545c005ae35eabf522a855380200760c0305058302cb5c045490140194d2f0038040879c9,
  0x9b8a300e8001700540280601805abd008020edc3723b0482718c3192220696e571afd4883b29626224c928191a8010038a34c0c9dabcb2346644eb1c807e27c8bc89124115f03e52c02d0d321f746e96a0d460046dd0a90e,
  0x1805abd008020edc3723b0482718c3192220696e571afd4883b29626224c928191a801003b276af2c8d19913ac7204f9174b322422be07ca5805a1a643ee8e07541a8c008dba1521ca6005d3e6447e861cd864011824d01,
  0x52d56087076a7f5c6bf52203a2ad8c1cc6c688409319222b55db86e2169600d02426224c9281900801c4f917030f95e924c2c0e8c011b76454041a00b518f2a4dce359a14c804fa642d50fd0d5a10078000b802a07002806,
  0x26224c928370323508600400f5608729803d2080d80236e734b006f994a30139329b133e6e10255a12a69cd766614df3b642ca078003220300d1264f29c614c803217e628880c2804e0005c01500c01406008020b72bd016,
  0x55c6bd57ea442ac083183980916e31902c1d813cf21f340c872989b133e6e2ad51cbd662b0e43ef28138001700500a81c00b5c6bd57ea44075388060180594b076156c10c89a30100418c1a681cedc3723b0482716e123,
  0x156c10c89a30100418c1a681ca81db86e4767316e3634420498c9115aa0904e12326224c928370323508600400f2080d80236e734b006f1681a013a8c99011999b2a6983282d53e3f4025b30090002e00280c03201003c82,
  0x170016b8d7aafd4880e8ab00c0300401076e1b885a58630c648881a0ec0594b1311264940c80400e0780489f22ef95e9160168e8c340026440d24d80b43f518048001700540f01c00b5c6bd57ea44075388060180594b076,
  0xc0300b2960ec07455b0432268d3881c0100418cb18048270e53b70dc8ec091115aa42d2c0861264940c8d421801003aa034d03804817390898840db8ab560429cd2c01bc1b2186180084cd3e7401d064bd5a2e92404800,
  0x13eedc373186324466dd71af55fa91542a9c1d80c816476f806a13860c13ac1d47aac494498b30d0f48008b401200002d7a0080186a00c02c02008318632edc0d1110dc8ec0e0097c01888b8060002e00a805ae35eabf522,
  0xae35eabf5220ec0300b2961264c40200700c0400d03022e495e91601a80255009f0488516e019168e8c011b79de1a27a28c9b334023256186c100c19149813da9b641dc024000a0018030000b800a01c0300402006818117,
  0x1264c4598687a40045a0090000545c00500e018020100340c08bbb70dc42d2c0245b8c658c4db0180580cd71af55fa9107652c494499317a40248400106d562a083e00471c6e21f59b3d1abc9020e0d12e8090002e00a805,
  0xd36c04ae35c8044448886f2c5c040ff024098e49d1436b6c275471c039c7e1251262cc12d066c51558600f3eb5240300017001a6d805018066b8d7aafd48aa154e0ec010038106320681809f22e0258304eb0751eab125,
  0x58c02e7925d0d00240001402a2e002d71af55fa91542a9c0187bd83176de4082dc0488507d5496307318cb062d81d803cdb09d51eab1b5166b203400179497405a1fa8c020000150282e00280c0335c6bd57ea441d802007,
  0x321d8020070d00aa7928c5101304a53235534c81091600670279171d0cae2386f0160000a015170016b8d7aafd488030f760c5b0038bb6f2040dad42a9d60d6e0244283eaa480a6307318cad70180643b3ca9e287d46546
]
private def chunks0RL_8 : List Nat := [
  0x180652dbc300403c0001402a2e0030f760c5b00280400e1bc4fc4701e0000a8141700185db79020c640080959a016b8d7aafd48aa154e1ef60d6e0244283eaa480a596edc3710b4b0c187c0db10ac604e1ca618b5cb600c,
  0x1ac2b52e9d0069161aba973a91480c00000c2edbc81063200402d71af55fa91542a9c3dec1adc0488507d5490155b40601603202565acd01603d4612ab0b38e7d53d5d2a100580001e0185db79020b70122141f4c60e6005,
  0x9ca0100001402a2e005806176de4083190023dd830f81b6016b8d7aafd48aa154eb06b5d6e0244283eaa480a1c254eb680c02cedc3723b21696042d84b0c5b00c87600801c07a8c9d0b196589b9cb622c5d8da7c45465878,
  0x2d80300c87600e00405cc555a06034004518a2278b0e098b2e9924e8c326ce00070002e00a01500b5c6bd57ea4550aa70061ef60c5db79020b70122141f5524053b70dc42d2c3061f036c42ad72d801003ce88b1249631b7,
  0x6f20416e0244283eaa480ab096198300c0321d803d41aaf520712ca5e93c54ba8c98801c000b802805404005ae35eabf522a85538030f7b062edbc8105b80910a0faa92029db86e216961830f81b62158cb18138729862d7,
  0x20c616e0244283eaa480a01001ce3004518a201a80f0cc0100000800c2edbc81063001ce30050180594d571af55fa91542a9c3dec1adc0488507d5490153114f0049e402565804000016b8d7aafd48aa154e00c3dec18bb,
  0x116a00660d3f883571afc36c7252210c014e5805000a582f2bb02c01800004170c1a7f106ae35f86dd421c9538430bbb060416bae3112888091b107504906005000016bd571afd48aa154e018064030f717760dbcad7,
  0x9fd5c6bf522a8553ac1d4901403c00004aaf55aa50e55a40427f0090160005c0ff0180240000417001c03005aaf55872ad20213f8060ff5ae0d54400800001c032d400b3faa4d71afd60e91542a9c0140057a5fed70e1007,
  0x105c0971ef5c6bf5220181d97180d04c9805e36200e000020b8aaf55872ad2021525718896f35b4091b11760e99b20c00c0000380500a0000200601e01404557aad3ca7c8e55a4042788095975240280000e01805ad4,
  0x180583b0059e203c0b8011b7562a08e172021566b99730c326290427cdf29c12f5676166800f0000545c3b70dc42d2c2dc246c60e64a9388d694595f92403c00044152e64068001700540a2d7ada54dcc8a966cd68b5008,
  0x2a0519b35a2d4060000041700540a2d700a0187b90c1a82006b8c500e0416e3b710c0200680f030a2d9b35a2d403c0000c02c1d802cf4b0b341570619ae0600000402ac658c024138729db86e46242d2c0861ae25c4010c,
  0x419524069ec2dc30223af92e40200030601805ac2cd056216e68d8752e034000b800803d6b80c02d5c6bf5220ec0147b90c1a82006b8c500e4c4082dc76e2188380801b3c40c28bb0b34289af216e3f8a08d3108020000b8,
  0x140300b07600ac1805d4901a18426cd0b0a02c0000aa9354aa880c02c1d80287a5481c8412b4a66034000150082e16bd71afd48aa154e01e0218358420d6186d8e41022185d81017c88971889024098e89b10743f209098,
  0x18a041db80b7322b83eb5a0100005c0f3248cd8058000080300b571afd4883b0055ae022a8d5201402c7b90c1a82006b8c500e0418c31976e0688886e9268c51db990880605ecb57c0a9153117a66188542601782c004000,
  0x5c838012b0c11086c5b08089ecda7ccf73b31c0b31e73c90d4cbd145074f8f4d13a76a81184b58fb1555323e39e3b09590401a000020b812e200c016989e02c00004170016b8d7ea4550aa7008b06025438f7218350400d7,
  0x1a843007c702cc79e1a89032e0368a2d05074869f2a00827a5a026803e1729d00d0000100a81018a25c401623a86e5d00210e1154078000082e00a0051ee1b9db8106f2b6d71812074bcc178976c49813893121e3f0c395d,
  0x39c0600006e8e079ddb8105c60481d0884262d817ad01b2a82682a91d25ec7582201e000020b80280147b86e76e041bcadb5c60481d2f305e25db12604e243c7e1872bab90700256193e67b99011086cff08089ecd8628d7,
  0x66c25c4044f49e1b9db8106f2b6d71812074bcc17a4a6c49c45593121e3f0c395d5c838012b0c11086c5b0d72193e67bc702cc79cf209001e06150aa0a291f541820a7d458c685c01e0000201512e20289d1f3d28c29f455,
  0x16c86d0999030e3801d025172bcd862214945c5b10ab4e29800680f2c4764ea3b41214a0b31a350c76e0a803a3eb406c51e58815425a68006000878db020de51801f503155a1070070e89960030060000a0041700147b80b,
  0xa9803c01800008390830db01e000020d72183dc0b8011b756072390886e608213c0514e0a100d0000100a0b80113e47b805016cd9458c51ae25c400d42180be7bc4f49e254373b72ba040ee10f3fcb8d720886f2b6c7e012,
  0x98ac31108a41ea7bccf97c0e0db8058000084306a0d718a00c920ae73200c000b80083146b8971a84307b8089f201405b3651600cf807d0dc225cca4f020c618cadc0482180d1cc246d8d0a09c1bc036091c521246072d58,
  0x18a35c6a10c05ee608217b0a0dd0d1991766034000150280105c02f9f33dc02b069fd3aa76ad2a8355e7e90701e4190da135b82ec6d8831cc040e48aa262b8d722db2287c81481204c2d8c82291c039c1d38a30e260128b9,
  0x1002c01cf79f2b5d4400aaa55447b80510c040879c95c6b90448885b636c090260ca6c50da133203807383a1f8096830b9618884b880d19ce40140b11bb560694db0d29ec068000080505c0051ee218082db5c60481d2f3,
  0xc138811be356800c0000400a0227bcf905e02c860d41ae31401ad7511546a900a01ade408318632b71db81239844511c935aae6422001a822a26dcc5548341cc1040514e0a10010002e09190e0032a40080002a0505c004,
  0x2081f14838a1ed3c671541a8cad54e1f1010000020b8af4bfc7b82f00b5f2bfd22263354fb29fa4ea82940d712e200864cc19c4127ccf76e0c618c8115b8edc4301a0244442013b0dcb55cc0c719336c6d9b55204c1c88f6,
  0x3203807383a1f8096830b93fec3110c092e20a4044db70ea66ac41b4ec038018000080505c003020b92bd3709aa7d94faa0a500b67ccf76f2b6cc85274107f9718120747fe048295fe3dc17805af95fe9113112e202660ce,
  0x23ca6053528408319de0080000300c8050002e000b79176b8c134f313a1d80180000a00c00cf30ec0bc0080002a05002d7a3ecbfe6ab709ef3e55029f1ef4a293803020770879c93fc0b5042e35c8221bcadb0240990da13,
  0x208339cc00d000010628d71a84314b2bb12002c0000100a044018089d4658098080000540a0b8002011718120740167c9fb0233dcff379176b6cc840c006c5c130fc1b622569b5c10ec1a76b1161e22d854e4352abe4f4b5,
  0x9f2020fb57caff3317fd222083387b90c1ae16409cf313a00d8c3195b809023ab6592098201cc2224ce6dcc51e8a80d32d518e2955a3c4006000020050100404300d60d3a8078e5aae0200000400a4306a0d718a02e79871,
  0x22d880d80002c016c281900006009d4e0300000600802c0580000e0275080c00001d48809800010030060000100340757e01c000040760220000457101c0000457a01a00002cf901000001801518014000b800201002cf7,
  0x5c0000a9c905a000068134660b00000d02c8ec1580001ac541480002c0354b0280000212c8270000208b8230000204f8220000540208104200002098040000020d703e0000209703c0000680418a07400004190070000b8,
  0x2ce0f400008012024000165340f0000030107441d80002c034ec838000015c203700001668836000015be835000016290340000166e0330000166203200000c0100200000c04231062000041720600000408a05e0000422b,
  0x9e0000c58409a0000c58309800008d41096000068d4094000068132701240000d2341200000418c11c00005a4c1180001432e1140001634e1100001634c10c000b8818108000b885c100000133c80fc000130f20f800013,
  0x2800002c540c00000635e0be000060ef0bc000020cf0ba00002cd70b800002ce30b60000cd0d0b40000cd090b20000a1ae0b0000020d10ae00002ceb0ac00002d030aa0000a5060a40000a9bd0a20000652f0a00000653e,
  0x157906d0000162c06c0000167906b0000167a06a00004c068c30d00000412e0820000b04102c0005c4690ce0005c4470cc0005c1160c8000098b80224c4318000269c43100002603530061000054dd8150000540a165,
  0x4028110180603f8010000041c83900001072804000011c802a00000c150030000653b8190000106707800001068077000010698760000048e874000004990730000445987200000542071000065e20700000653686f,
  0x20c60253b70dc0c415b192220696e0737c010ce602403a07c8639820802c069422834e0058000b21c0389030a0034000433981b42c8702066ac1ccc551e02c0000d0160200000801a01c0380001c1380600017004cbe005,
  0x20b8c130fc0402241c03b7b8f50118410591882f06155e06c04000006c184300401f55c0200003c02003810630c656e3b710c010091110dd56025ad506203c2a8730161e01507749836c2e0171fa14c01b5400600004007,
  0x5c02086b960460200000360c010878db0ba93047875020b8c130fc0400844483b0ccf441180b00000d8300421e36c2ea4c11e1d4530101120e01d8080901263102304f12c1fbdf01000001b0600843c6d85d49823c3a8a6,
  0x60c010878db0ba9304787514c041bcadb5c60987e0121c039c2902d5c80958608843617e2586d0b2168f484f0a3218828360b60054700100000d8300421e36c2ea4c0ea298082e302439c442130742e5108f51120ec5b00b,
  0x174acc2a1a15e80a40b0190100000210f1b600d830105c60987e0206f2b6c090e01ce148108890760b42ea4c0ea23c040010d81808000100000d8300421e36c108106f22ec4483b05c0c0008270c419c2003d00200004003,
  0x60c36c108200d8020800660460880083808ea5dc70340920b1c8bd207c02c00004020b8c0903a21e36c01b0604c3f0100211120ec33074046de56d8e01ce1481686c11086d098b9442b9012b0c2e213026d860b80d82b297,
  0x1741616321e833546a900a004195523470de1589680a000010878db006c18082e304c3f0103795b6048700e70a40844483b05a13026d860d80215600bb0f33404000008041bcadb21eb8c130fc024380738521120ec16803,
  0x2439c442130742e5108f56f22ec448380762d8248637280f00580000843c6d80360c041718261f80801083e00a0140000417c020180106f22ec44838076b6c442e45c600c2604db0cb5d83587136bd2668165581701b05b,
  0x88e800280000a02017801008041718121ce2210983a1728847a803098224d88380762d9bcadb09b6196b80b72203435d57a940196922258c0f2a489b064e51060450881220780100000d8300a200a5c1b00d000010082e3,
  0x336c01000006c180201005ab8c44b790760e05d8080600041180517c028212970040c81a8160020000403005e00d8300421e36c108101120edbcadb5c8b8c1684c09b6196b86baaf5280306958c0f01b89b06400823845,
  0x76c18268210c8ab2c302200961e668040000041400c00c0000180f0ecc188604a03e075cc0050000040180202043d7188901201c6d81216c0e1835470420e83204708c1c8118744980cc8e38e7b81d4020000021a801800,
  0x4030030082e80810f088b8c448886f2024038db0242d81d8384262ed8304d04239c1d0640c6a5ec30b904408c3a5875e8885ee4cd9b00500a85d330e91c88680100000080300c0d80288602043d7188901201c6d8b6,
  0x10084018000140400500000636c018000142180500001000c830030000200180f0140000300400ac1aac1042054e00400000800c8000500000c030041740218c2dc10c731b180f00a07110b06ab04300fb980f015e9c004,
  0x8408010000020283a0010000300100900c01c3900200002005803002190008000140e80500000e00404d470180000583b016000040b6010000040120140000500600e01c0000a0120240000a11202c0000a5c602000003,
  0x8008050ac00400002
]
private def tree0RL : CTree := CTree.leaf 11 11 2047 63 2210 93 (tags0RL_0 ++ tags0RL_1 ++ tags0RL_2 ++ tags0RL_3 ++ tags0RL_4) (chunks0RL_0 ++ chunks0RL_1 ++ chunks0RL_2 ++ chunks0RL_3 ++ chunks0RL_4 ++ chunks0RL_5 ++ chunks0RL_6 ++ chunks0RL_7 ++ chunks0RL_8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0RL : checkSymTree 480904 1755936 autsM0RL autsA0RL autsB0RL specs0RL (cubeToCls [(136, false), (155, true), (43, true), (29, false), (99, false)]) tree0RL = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0RL : Refutes (480904, 1755936, [(136, false), (155, true), (43, true), (29, false), (99, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(136, false), (155, true), (43, true), (29, false), (99, false)] hc specs0RL tree0RL autsMOK0RL autsAOK0RL autsBOK0RL check0RL

private def autsM0RR : List (List Nat) := [[0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsMOK0RR : autsM0RR.all (isAutWord 8 m8Word) = true := by decide
private def autsA0RR : List (List Nat) := [[1, 0, 2, 4, 3, 6, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsAOK0RR : autsA0RR.all (isAutWord 7 480904) = true := by decide
private def autsB0RR : List (List Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem autsBOK0RR : autsB0RR.all (isAutWord 7 1755936) = true := by decide
private def specs0RR : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (1, 0)]
private def tags0RR_0 : List Nat := [
  0x496710004167100039671000494710,
  0x5d87100049871000418710005d6710,
  0x51c7100049c710005da7100049a710,
  0x5de7100051e7100049e710005dc710,
  0x526710005a4710005e0710004a0710,
  0x4d481000494810005ec710005e6710,
  0x498810005d681000496810005d4810,
  0x49c810003dc8100049a810005d8810,
  0x5a4810004a0810005dc810004dc810,
  0x514910005ec810005e681000526810,
  0x418910005169100041691000594910,
  0x51c9100059a9100059891000518910,
  0x5209100059e9100051e9100059c910,
  0x5e691000526910005a4910005a0910,
  0x49ea10005daa100049aa10005ec910,
  0x5eca10005e6a1000526a10005a4a10,
  0x5dcb100051cb10004dcb100049cb10,
  0x5a4b10005e0b1000520b10004a0b10,
  0x49ec10005ecb10005e6b1000526b10,
  0x5e0c1000520c10004a0c10005dec10,
  0x5ecc10005e6c1000526c10005a4c10,
  0x520d10004a0d100059cd100049cd10,
  0x49ee10005ecd1000526d10005a4d10,
  0x5a4f10005ece10005e6e10005a4e10,
  0x527010005a5010005e6f1000526f10,
  0x5eb31000569310005ed010005e7010,
  0x4d46180049461800454618005ed510,
  0x556618004d66180045661800554618,
  0x598618004d86180049861800458618,
  0x4dc6180049c6180045c6180045a618,
  0x4de6180049e6180045e6180055c618,
  0x560618004e0618004a061800460618,
  0x56661800526618005a4618005e2618,
  0x49481800454818005aa61800568618,
  0x458818005168180045681800514818,
  0x45c8180045a8180051881800498818,
  0x49e8180045e8180051c8180049c818,
  0x520818004a0818004608180051e818,
  0x45491800526818005a4818005e2818,
  0x516918004569180059491800554918,
  0x458918004189180059691800556918,
  0x45c9180045a9180059891800518918,
  0x49e9180045e9180059c9180051c918,
  0x520918004609180059e9180051e918,
  0x526918005a4918005e2918005a0918,
  0x45aa18005aa9180056891800566918,
  0x49ea180059aa180055aa18004daa18,
  0x5a4a180059ea180055ea18004dea18,
  0x4dcb180045cb18005aaa1800526a18,
  0x520b18004a0b1800460b180059cb18,
  0x45ec1800526b18005a4b18005a0b18,
  0x460c180059ec180051ec18004dec18,
  0x5a0c1800520c18004e0c18004a0c18,
  0x460d180045cd1800526c18005a4c18,
  0x5a4d18005a0d1800560d1800520d18,
  0x4dee180049ee180045ee1800526d18,
  0x5a4f1800526e18005a4e180055ee18,
  0x56931800527018005a501800526f18,
  0x594520005545200049452000454520,
  0x458520005165200049652000456520,
  0x45a520005985200055852000518520,
  0x59c5200055c5200051c5200045c520,
  0x4a0520004605200049e5200045e520,
  0x526520005a4520005e252000560520,
  0x494720005aa5200056852000566520,
  0x516720004967200059472000514720,
  0x518720004987200041872000596720,
  0x49c7200051a7200041a72000598720,
  0x4a07200051e7200059c7200051c720,
  0x526720005a4720005a072000520720,
  0x51492000454920005ec720005e6720,
  0x596920005169200045692000594920,
  0x45a920005989200051892000458920,
  0x51e9200045e9200051c9200045c920,
  0x5a092000520920004609200059e920,
  0x56892000566920005a4920005e2920,
  0x45ea200051aa200045aa20005aa920,
  0x5a4a200059ea200055ea200051ea20,
  0x460b200051cb200045cb20005aaa20,
  0x5a4b20005e2b2000520b20004a0b20
]
private def tags0RR_1 : List Nat := [
  0x49ec200045ec20005aab2000568b20,
  0x520c2000460c200059ec200051ec20,
  0x568c20005a4c20005a0c2000560c20,
  0x460d200045cd20005ecc20005aac20,
  0x51ee200045ee20005aad2000520d20,
  0x5aae2000568e20005a4e200055ee20,
  0x5a5020005e3020005aaf20005a4f20,
  0x5eb32000569320005ab02000569020,
  0x4946280045462800354628005ed520,
  0x5166280049662800456628004d4628,
  0x45a628005186280049862800458628,
  0x49e6280045e6280049c6280045c628,
  0x5a4628005e2628004a062800460628,
  0x454828005686280056662800526628,
  0x45682800554828004d482800494828,
  0x498828004588280055682800496828,
  0x49c8280045c8280045a82800558828,
  0x4608280049e8280045e8280055c828,
  0x526828005a4828005e2828004a0828,
  0x45aa28005aa8280056882800566828,
  0x59ea280049ea280045ea280049aa28,
  0x45cb2800566a2800526a28005a4a28,
  0x5a4b2800560b2800520b2800460b28,
  0x49ec280045ec2800566b2800526b28,
  0x4a0c2800460c280059ec280055ec28,
  0x45cd2800526c28005a4c2800560c28,
  0x45ee2800526d28005a4d2800460d28,
  0x526e28005a4e280055ee280049ee28,
  0x5a502800566f2800526f28005a4f28,
  0x494730005693280056702800527028,
  0x49673000396730005d4730004d4730,
  0x4da730004d873000498730004d6730,
  0x49e730005dc730004dc7300049c730,
  0x5e073000520730004a0730004de730,
  0x5ec730005e673000526730005a4730,
  0x49ea300051aa30004daa300045aa30,
  0x566a30005a4a30005e2a30004dea30,
  0x460b300049cb300045cb30005e6a30,
  0x5a4b30005e2b30004e0b30004a0b30,
  0x4dec300049ec300045ec3000568b30,
  0x520c30004e0c30004a0c3000460c30,
  0x5eac30005a4c30005e2c3000560c30,
  0x5e2d3000460d300051cd300045cd30,
  0x51ee300049ee300045ee30005aad30,
  0x568e3000566e30005a4e30005e2e30,
  0x5e6f30005a4f30005e2f30005eae30,
  0x569030005a5030005e303000568f30,
  0x49aa38005ed530005eb33000569330,
  0x4dea380049ea38005daa38004daa38,
  0x5e6a3800526a38005a4a38005dea38,
  0x4a0b380051cb380049cb38005eca38,
  0x526b38005a4b38005e0b3800520b38,
  0x4a0c38005dec38005ecb38005e6b38,
  0x526c38005a4c38005e0c3800520c38,
  0x51cd380049cd38005ecc38005e6c38,
  0x526d38005a4d38005e0d3800520d38,
  0x5a4e380051ee380049ee38005ecd38,
  0x5a4f38005ece38005e6e3800526e38,
  0x5a5038005ecf38005e6f3800526f38,
  0x569338005ed038005e703800527038,
  0x49aa400045aa40005ed538005eb338,
  0x45ea400055aa400051aa40004daa40,
  0x5dea400055ea400051ea400049ea40,
  0x49cb400045cb40005e6a40005e2a40,
  0x560b40004a0b4000460b400055cb40,
  0x45ec40005eab4000568b40005e2b40,
  0x460c40005dec400051ec400049ec40,
  0x5eac4000568c40005e2c4000560c40,
  0x4a0d4000460d400049cd400045cd40,
  0x568d40005e2d4000560d4000520d40,
  0x5e2e400055ee400049ee400045ee40,
  0x568f40005e2f4000568e4000566e40,
  0x5eb3400056934000569040005e3040,
  0x59aa480051aa480045aa48005ed540,
  0x59ea480055ea480051ea480045ea48,
  0x51cb480045cb48005aaa4800526a48,
  0x568b48005a0b4800520b4800460b48,
  0x59ec480051ec480045ec48005aab48,
  0x5e2c48005a0c4800520c4800460c48,
  0x5aac4800568c4800526c48005a4c48
]
private def tags0RR_2 : List Nat := [
  0x5a0d4800520d4800460d480045cd48,
  0x59ee480051ee480045ee48005aad48,
  0x5aaf4800526f48005aae4800568e48,
  0x5eb34800569348005ab04800569048,
  0x526d50005a4d50005e2d50005ed548,
  0x5ecd50005aad50005e6d5000566d50,
  0x566f5000526f50005a4f50005e2f50,
  0x5ecf50005aaf5000568f50005e6f50,
  0x5a4e58005e2e58005eb35000569350,
  0x568e58005e6e5800566e5800526e58,
  0x5e3058005ece58005eae58005aae58,
  0x5e70580056705800527058005a5058,
  0x569358005ed058005ab05800569058,
  0x5a4f60005e2f60005ed558005eb358,
  0x568f60005e6f6000566f6000526f60,
  0x5e3060005ecf60005eaf60005aaf60,
  0x5e70600056706000527060005a5060,
  0x5ed060005eb060005ab06000569060,
  0x5e2e68005ed560005eb36000569360,
  0x568e6800566e6800526e68005a4e68,
  0x527068005a5068005e3068005aae68,
  0x5ab06800569068005e706800567068,
  0x5e2f70005ed56800569368005ed068,
  0x5e6f7000566f7000526f70005a4f70,
  0x5ecf70005eaf70005aaf7000568f70,
  0x569378005ed570005eb37000569370,
  0x5eb38000569380005ed578005eb378,
  0xb1062010a90620109906201005ed580,
  0xb9462010b1462010a94620109946201,
  0x9ca22010b1882010a98820109988201,
  0xb5222010b4e22010aca22010a4a2201,
  0x99ca3010bd083010bc8830109c88301,
  0xbc8a3010b9ca3010b1ca3010a9ca301,
  0x9a0c4010920c4010bd243010bd0a301,
  0xbd0c40109c8c4010ba0c4010b20c401,
  0xbd104010b5104010b4d04010bc90401,
  0xb24e5010aa4e50109a4e5010bd24401,
  0xa25060109a50601092506010bd12501,
  0xb4d06010ac906010ba506010b250601,
  0xbc926010ac9260109c926010b510601,
  0xbd246010bd126010b5126010b4d2601,
  0xba507010b2507010aa5070109a50701,
  0xbc9280109c928010b5227010b4e2701,
  0xbd249010bd248010bd128010b512801,
  0x8288311072883110628831105a88311,
  0x7b483110730831106b08311062c8311,
  0x828a3110728a3110628a31105a8a311,
  0x6b0a31107aca31106aca311062ca311,
  0xaad4311083ca3110838a3110730a311,
  0xab94311083943110b3143110ab14311,
  0xabd63110b4143110ac143110b394311,
  0x628c41105a8c4110b41e3110ab58311,
  0x7acc411062cc4110828c4110728c411,
  0x62d4411083cc4110730c41106b0c411,
  0x83944110ab14411073144110aad4411,
  0x9b5641109b164110ac144110ab94411,
  0x9bda41109b9841109b5841109bd6411,
  0x62d45110ac1e41109c1e41109c1c411,
  0xab145110a314511073145110a2d4511,
  0xac145110ab945110a39451108394511,
  0x7b565110ab165110a31651106b16511,
  0xabd65110a3d651109bd65110a356511,
  0xab985110a39851109b985110ab58511,
  0xa41e51109c1e5110ac1c5110abda511,
  0xb2d46110aad4611062d46110ac1e511,
  0x6b166110b4146110a4146110b314611,
  0xbad4419062d44190b41e61107b56611,
  0xbb94419083944190bb1441907314419,
  0x7b564190bb1641906b164190bc14419,
  0xbbda4190bb984190bb584190bb56419,
  0x628e51905a8e5190bc1e4190bc1c419,
  0x6ace519062ce5190828e5190728e519,
  0x83ce5190730e51906b0e51907ace519,
  0xbb14519073145190bad4519062d4519,
  0x6b165190bc145190bb9451908394519,
  0xbb585190bb5651907b565190bb16519,
  0xbc1e5190bc1c5190bbda5190bb98519,
  0x83947190ab14719073147190aad4719,
  0x7b5671906b167190ac147190ab94719,
  0xac1e7190ac1c7190ab587190ab56719
]
private def tags0RR_3 : List Nat := [
  0xac9ac190b51ca190ac9ca190b516a19,
  0x8290621072906210629062105a90621,
  0x6b1062107ad062106ad0621062d0621,
  0x62d4621083d06210839062107310621,
  0x83946210bb14621073146210bad4621,
  0x9b1662106b166210bc146210bb94621,
  0xbb5662109b5662107b566210bb16621,
  0xbb5862109b586210bbd662109bd6621,
  0x9c1c6210bbda6210bb9862109b98621,
  0x62d48210bc1e62109c1e6210bc1c621,
  0xab14821073148210bad48210aad4821,
  0xbc148210ac148210ab9482108394821,
  0x9b5682107b5682109b1682106b16821,
  0x9b9882109b5882109bd68210bb56821,
  0x9c1c82109bda8210b4d88210bb98821,
  0xac96a210bc1e82109c1e8210bc1c821,
  0x629272905a9272909c9cc2109c9ac21,
  0x6ad2729062d27290829272907292729,
  0x9b127290731272906b1272907ad2729,
  0xb2d4729062d4729083d272908392729,
  0x83947290b3147290ab1472907314729,
  0xb3167290ac147290b3947290ab94729,
  0xab587290b3d67290b35672907b56729,
  0xb41c7290b3987290ab987290b358729,
  0xbad4929062d49290b41e7290ac1e729,
  0xbb94929083949290bb1492907314929,
  0xbb1692909b1692906b169290bc14929,
  0x9b589290bbd69290bb5692907b56929,
  0xbbda9290bb9892909b989290bb58929,
  0xb51ca290bc1e9290bc1c92909c1c929,
  0xbd1ed290b51cc290b51eb290b51ab29,
  0x8292831072928310629283105a92831,
  0x6b1283107ad283106ad2831062d2831,
  0x83d28310839283107b5283107312831,
  0x73148310b2d48310a2d4831062d4831,
  0xb4148310a4148310b39483108394831,
  0xb3d68310b3568310a31683106b16831,
  0x62d49310b41e8310b41c8310b398831,
  0x83949310bb14931073149310bad4931,
  0x6b169310bc149310ac149310bb94931,
  0x9b5693107b569310bb1693109b16931,
  0xbbd693109bd69310bb569310ab56931,
  0xbb9893109b989310bb5893109b58931,
  0xbc1c93109c1c9310bbda93109bda931,
  0xbd1cc310bd1ca310bc1e93109c1e931,
  0x72928390629283905a928390b4e0e31,
  0x6b1283906ad2839062d283908292839,
  0x62d4839083d28390839283907312839,
  0x83948390b314839073148390b2d4839,
  0x6b168390b4148390b3948390a394839,
  0xb3588390b3d683907b568390b316839,
  0xb41e8390b41c8390b3988390a398839,
  0x83949390ab14939073149390aad4939,
  0x9b1693906b169390ac149390ab94939,
  0xac60f390ac1e9390ac1c93909c1c939,
  0xbb14941073149410bad4941062d4941,
  0x6b169410bc149410bb9494108394941,
  0xbb5694109b5694107b5694109b16941,
  0xbb9894109b9894109b5894109bd6941,
  0x9c1e9410bc1c94109c1c9410bbda941,
  0xb4e0e410b4dac410b4d8b410bc1e941,
  0x3908209c9cc490ac9ab490bd20e41,
  0x61082000590820005108200041082,
  0x638820005b8820005388200069082,
  0x650820006c0820005c08200054082,
  0x5a102000521020003a1020006d082,
  0x5b902000539020006a10200062102,
  0x6d102000651020005c10200054102,
  0x632020005b202000532020003b202,
  0x5c2020005ba0200053a020006b202,
  0x53b020006d202000652020006c202,
  0x653020005c30200063b020005bb02,
  0x6d402000653820005c3820006d302,
  0x5990a0005190a0004990a0004190a,
  0x5410a0004c10a0006990a0006190a,
  0x6d10a0006510a0006490a0005c10a,
  0x5a98a0005298a0004a98a0004298a,
  0x6498a0004c18a0006a98a0006298a,
  0x53a8a0004ba8a0006d18a0006518a,
  0x5c28a0004c28a00063a8a0005ba8a
]
private def tags0RR_4 : List Nat := [
  0x4c38a0006d28a0006528a00064a8a,
  0x6538a00064b8a0005c38a0005438a,
  0x5c192000541920004c1920006d40a,
  0x6d19200065192000649920006c192,
  0x64a120006c2120005c2120004c212,
  0x543920004c3920006d21200065212,
  0x6d4120006539200064b920005c392,
  0x6d29a0006529a00064a9a0006c29a,
  0x6c3220005c3220004c3220006d41a,
  0x4c3a20006d3220006532200064b22,
  0x6d422000653a200064ba20005c3a2,
  0x63b2a0005bb2a00053b2a0004bb2a,
  0x6532a00064b2a0006c32a0005c32a,
  0x5c3aa000543aa0004c3aa0006d32a,
  0x4c3b20006d42a000653aa00064baa,
  0x653b200064bb20005c3b2000543b2,
  0x630630007624b0003e24b0006d432,
  0xc02d28b1002718b1001718b00065063,
  0x41802738b1801738b1800f38b,
  0x56400000034000000240000000c,
  0x9cc000009b4000009a40000056c,
  0xa2c00000a1c000009fc000009e4,
  0xa6c00000a5c00000a5400000a44,
  0xabc00000ab400000a8400000a74,
  0xff400000aec00000adc00000ac4,
  0x10140000100c0000100400000ffc,
  0x10440000102c000010240000101c,
  0x106c000010640000105c00001054,
  0x108c000010840000107c00001074,
  0x10bc000010b4000010a40000109c,
  0x4dd00000445000010e4000010d4,
  0x31e000000ee0000015d
]
private def chunks0RR_0 : List Nat := [
  0xaa2002a854ca9f552a7800aa15f6a9561aa2002a757daa354ea7800a9d536a7d4d00154abed60aa0002a757eaa15380057fafd57ea9000aff5faa95510015fea6551a9c002a657da9b53aa6800afb532a6d4d0015f6a654c,
  0x9ecadeaa800558ac159d07aa80015babf58946aa9800af6a76652b7576afe8d55200153ea6550ab353c0054fa9b546ac54f00153ebf57faaf53c00551a9b53eab54f001546a7563aa2002a7d7da9d556a7800aa3532a7562,
  0x608ca00031a6507317d000afd5fd7e2fb652ca80a014000be033d4fab6be400067a9f5697c000afcbe17cafa0ce19c000361664b97812e00004c12327ab00029cd3a5d155c002e95d54e6ab000af95c1695549d4b116451a,
  0x1020003381406c09d93b04000c4d9318f31e0007f2f46060548c9cb5ea6280054caa0c298d12d2e6002a6d51a9d530b998a1fcc287f000a9953aa6b28102c10b98fe6142c80054daa15f4408b26342040057daa35384c98a,
  0x1d2c0c00099a9abd2bdd569ec05547b1236b4d8db9fe0d0bb032ab09e53ed519db994a881fcd35c53516a29aa40dc2ba9f932d30a33cc14e862c002f9ab8268c5af3134000408fe5e8bd0000811fcc0c4c800aa35f44c881,
  0xaacbac0aa8f6241a1778b660a6d69b1b75ec7fa7b1db606ac0c5cf2588b52905213f35de33add23d351eea9f5344debac00972ad95c4ee3160007f4376064ad81800a89591850005e95eea754c0d159d51cd55440fdb835e,
  0x976b5d6c2c558d43d4f0005db35670ce45475ce62aad5633d67a2d83f2000408fe5e8266be57b0c8bac0aa8f6241a1778b660a6d6b39b7aac62d492cc9aab5a792ae56140e62a9e07c659b818b0002047f2f4133536a854c,
  0xa9d5307f0812bf5217b2ef60a216a7800afebd04c881652ca80a9cb314bd588918a88002be4d1ad5596b44000003faa8d4e5daa8d8d52750f0da57983650002bda9b53cac5592b59753d55cac55a6b627750c582c68004f4,
  0x12ea1dda4361282b4d4305ab42b2af544026be97dafc02a18589325a926dd8e85a2ea1ed8f05a0013d16c4f555b30ab9d5a000bd0342b256b3d62a2d35b090e90b7d9ee1682d000af75f1512929b938d4f2985653d6ac800,
  0x2044c5898ac000266bf8675f15f97a01565204d7e232624c94128260b4c4d9318d0b40017cd5c522a399705a0b40017cd7ba9b5f07f0815f019ebf0995e9546a7173ababb54dc003f2a75514375175667b2a33b6c6994527,
  0x3f2000ff1fd6465dc0057e5e8bec342ef5ecbdd7808625c0007f2f4afebe2bf06713353aa601565204d7e32506e0e18ab304641a05992e5e0bcc8d311158bd9778ad16ac02a43083fc7f5918b3000c4d9317731cc6056800,
  0x5f004d7d81562ac00bab233f27317eaf722e7e400067afcbd17c099026bec0ab250d0c2097aef25c7f48b91a6224b80057e5e8bf17d82504ccb94580064ac205a9006007f4000675f15f84c8135f8bed8c32304a73059b22,
  0x25ec5cc609b5e22d4002f65de7fc42b2225c0007f067afcbd17c09962a04d7d8150d0a2d9292e2eebd8979f916abc8811c922e469888b500019d7c09910204d7bb0e3927317d265648c6c4189a60c724000fe0cf5f97a099,
  0xafc3f98ab3016a4b97d8145161a11931364c2b4c72f665c40932b2d61e2cc8b91a5fc2b4002f80cf5fc1b013628c9d94b2a31e8c0970001fd5fc33af41322059831516aca5950146080541b0692e6cb8e598a5ea4617f92e,
  0x5f15fd7a0990720e14829102756194b1464e09cb9b2f396c858b9ff2e898d8d8b2000be6ae0b2072002bfaf40cebe01c013072ca59531464e8c0c78380015f97a0995f60500a838464c4992b1364c6341c0001022657c2f4,
  0xa6ab714ecd52ee000bbcf45aeb628f977000ac958d022ee002be30aac95b668d66ad35b2b592f0000e1488b5001542a657e5e826440af815a4b41c2915202c97dafc0280559282504ccb4b9b2f3982697bafe22e2b400067,
  0x64a098b99cc04acbd7b91a22ebf84d31916b0dcc60ab50ced21b0973072bce4800af84be002cc5473d8c6000af95ec97c002eea6d76a9d9ab385662a39d53155dab19e8a796c2959eb43956ac158d3b4bb800af6bb69d177,
  0x8911c52caeb96b3714483032cd760311c3fa0017c08115abd2bf0991fd546a70145f6bf01b81564a098b99cc04acbd7b91a22ebf84d31916b0da579833f20017c0ad5e95f84cd7daa02047f551a9c4be000145f6bf01b815,
  0xaa05bcc3286890a440057caa04be0026f5030b545800132bd1a1ba4020994002f81322047f57e5e9532a8551af62b497c003f2495432fb9aa0fd51068028bf01b81564a098b99cc5ee4688bb11260bbc5b3055ec7f812b12,
  0x62a00097c005b8631850000725d0413021040029eb006000017c0670284be0022c392b70fc82312e99532800a9b5f2a755025f000b69983506b22e28b50cc200053ca7cbad80000acb5a17e800a734e8d92f9001536a8d4e,
  0x62098c002f4132be2bf88115a19ea8839a9c04d9498a654054e5af5230bfd1831563cc59478b4048c4d9331f5e3528ffb1c62a00040899afebd0568675f004d9532902a72d7a9183144b81b30451ec86ac31062e7fd8da63,
  0x136c41878276300004c8675f15fc40af415a04d9532902abd48c2ff4601a41232c04ec9d84b1c4c6c98988b65de090002f41335fc40af80ce2b409b2a6520557a9185fe8c034d58048c258e26364c4c45b2ef04800131a64,
  0xce0909703651ec84120005e826433af8afe2041c8ad62a04d9498a654054e5af5230bfd180693fe5d17b314630c4d931014c6bc58b8b44600004c8675f15fc408ad5e804d9532902abd48c2ff0d2a3c988b662ebc880af1,
  0x63ac418906886c5b4c19ac1ea7e4e49f653a08c4ba6515637a0739940a5797b2ef3fc21582900616c566e19667901835888238f1d328005d67f238b150014fea02eb4c60017c067afe2644081365272cc52300488c0000ad,
  0x26040d89b1c001542be54e25f001431983506b145b1b0015f97a57c5f1546a754ca9a19ea857d1323f840d7b15a8c00a30025f002b6d6cad6bf5854d554537531a2c5f60fe712fc06e05592825398bdc8b91a5fc0998689a,
  0x103536bd89925f002b6d6cad6bf585300460bf17d83702ac9412814398bdc8b91a5fc0998689a63ac41892320d1355514dd4c68b1328a850cc6dd98e612ebcd8e2f65de214403055226dce4c0e6267d94ea053fa724000ad,
  0x60abccff1006166553740602271902c272da60d844a288e1ac0b8976787240057e5e95f2bd89915a051193136144be0056dad95ad7ecdd544a866dafb0d0bf18d830512df9028005da98cfe8005e82b6bf57c5f15f6a80fe,
  0x60ac98988b65de994002f4afc266be57b15a3f8408395f1536a8d4e0ce4be0056dad95ad7e9c93fb37550aa29c88c00a4e340cc29801cc5ee45c8d2fe5f6bf01b81564a0998689a632095883124641a180b132622d85baf6,
  0x3920017a57e1335f2bd8ad0723faa6d51a9d5303392f8015b6b656b5fac2980014464c05898b75e6bed7e03702ac94134dd544a86724dc9c60d0959954dc8161416d3063d651017110cf04b87e79c814000fe1022b4db98d,
  0x6241a01f1966e0c78004db9c8b854d5376100001cb003694fea01b540a0017c0811fcbd04cd7e15a8c17dafc06e05589014398bdc8d32504a099882320d045d7f30d134c6532b016262d982900262bd8ff30b39281547263,
  0xa6098e97a8ca814fc97c0004ac408013163aa8950a9c53f3929b4de3635957ed6bad95beb9573ae95d8c598b000bd2bdd4ea994c131d2f5d4632a053f0c81a26ecd35c53518f30807edc1af0e963e0017a09915b5ec1b815,
  0x1c2c88e440e4514da9bae80c8002a6d4e5f019e2e4403e85b44bd2c684704104786440017c0811fcbd04cd7eaf60e6be0ad460bed7e03702ac480a2320d0c94e62f722e4697f02661a2698ca65602c4c5b30516ebcd029c9,
  0x64a7317b917234bf81330d134c6532b016262d9828b75e6814e492f800c0012b102004c57b1fe616c769fd40a6098c3252f5d4a30c618b9bb34d8f31facab8895cd46100fd491d2412dc27b17a32864181c344cca0453bb2,
  0xaf6c0116232602c4c5b30540b55d460e1450a68d8c0e9c4a3a6998b82f4b8cb2e19a4650000ada9d530958346bcdc07498b0014da9bae81c2002bf2f4a9b5eea70adaf9542be8fe1022657c2305f6bf01b81562405119068,
  0x103546a6d4e80c5e874c7912e721378a824b0f5d9a3f2daf1d7c8001fd536a8d4e86c5b4c1c3f390002bdd7ca714bc97c006014e69d17753616aacd729ed5bd8d56c9b95ad7e85a0000e4d8af93620004c8ad1023f97c039,
  0x1fc8c17d83f028c003222c5f80dc0ab124641a1929cc5ee45c8d2fe04cc344d3194cac05898b660a2dd79a053924be0013104ac4104994a5f4e1471fd3621695029a319389491d29ec76d7cc374d86500057bafb542a60fe,
  0x5f80dc0ab2504cc344d319150495443339920c15c2c6a5933a5dd73564105c2303000206bd8fea9b546a754c60a5e8cb2f986c5b4c18f578ebe40057daa1530568a824aa21e1b33060be40008115abe2bf57b5e8266be54d,
  0x10e5e19e31a000be0408adafcbd04cd7daa153033814464bec342fc06e055893255ee45c8d2fe04cc344d3194cac4d4730116e2d84e11b5f2c0cfc82312ecf1818005e95f84caf81035f6a854c15a19c0a2f722e4697f2fb,
  0x5f80dc0ab1264a7317b917234bf81330d134c6532b1351cc045b30516ebcd029c9800bf6b5d6cadf5c8e919407ec0146538606c6937a81150a2264ab858c9e28cc583cc1c4b4c317626a1818000cf5f6a8d4e3f272011897,
  0x5d74b98fb226347e44e11b04625d7cb3c5f200097c00546b92754c957ec88000ad25f0014428799349d5faa39d4c7c005381c23840057b5f02b6bf2f4133542bed4d1fc206be54e25ea4a7b1db3187f4322300288c97d868,
  0xcac797c8001023f97a099afc2b57c57ca9b5eebed50a9819ce92924600517dafc06e055892320d0c94e62f722e4697f02661a2698ca65602c4c5b30516ebcd029c91c28a0ca03f362c003222c25f001471fd81cc0d4ed2d,
  0x15ec408fe1335f856af8afebd1180145f6bf01b8156248c834325398bdc8b91a5fc0998689a63299580b1316cc145baf340a72470a283280fcd8b000c88b098825620be64e4d35d4a317118c81c62e972e85c34b693cda,
  0x9c4a38cb40e518c694ed2d5d74b981acc644650002f8af67f4708146008b0c6303a6aa7958ab29e740e5e2d7528ad55c2c6a193e169b1a0015ed7c0ad0ce7f497c00600a6d3552d80cbacdc52750e7e4e402312e2219e303,
  0x362190ca5570b4168000811fc26456d7e5e8be2bdd7c3288c17d83f5f80dc0ab120288c834325398bdc8b91a5fc0998689a63299580b1316cc145baf340a724709b16001911612f80009588100262bd8ff30b450be66ece3,
  0x1fd5ec97c0051c7f6074d55986319129a4d93921499632800180539aaf4bcfe9779aa630bb8005f02047f2f41335f856a305f6bf01b8156240511906864a7317b917234bf81330d134c6532b016262d9828b75e6814e48e1,
  0x5e88c17dafc06e055890144641a1929cc5ee45c8d2fe04cc344d3194cac05898b660a2dd79a05392384d8b000c88b098825620168bba283294be6ecd35d4a317118c81d356652c8992c201f31e3161969752d5d01680057c,
  0x5ee45c8d2fe5f6bf01b81564a0998689a6328c8343124cac05898b75e62d98292f601001029c90c88b0709b10b4a89509779c88a14d1949c74bd7eaeaad6632b64d59955bd645729795cd5685a0002047f099afc2b57c57b,
  0x994b01642bba34a30002f8af826470ce44648a14d4e3ac8bf6b5194aac7266aaed45f08502800546b925ecc957e7240057cac8bf6b50649aab3151cf6328002be2d25593d8320001fc2b57a57e102266bdaf8af88c00a1cc,
  0xaf7542be8fe10353aa62a18529b84ece375646c633a67183b59200015aa381a381646002bd8fe072a8662d579c95927ecfe9c69d55a26e32b0928219c63e0029cb0397ab217cb1a000ab159cfe6060015dac0a34be4004d5,
  0x646c9196ce34dc65614b2e0015f2b22fd5475a996800af60e6a757caa3542a62a19c8c7d9217a32b38d7e8e93215a96632c946909f549e23cc900057ca9d542a60fe13a999940ed23d0b996000103546beb8c7d422994000,
  0x46a8d40057b1023f97a09915a0e6be03702ac49193016262d9828e1362a867232504c1a102d39a7555c30b2e32938d37195646b4981cf640a0007f4e1852c8d91800af62b4408391fd55e9c8b660a384d8aa19c8a318d4e1,
  0xd045d7f30d134c6532b016262d982900262bd8ff30b16ebcd691fa0c8b017cabba2e868d34042468d6030127147403d9df68625863440110e71d308d2cc5f076bc9606002be5501fd546a757b4e2a0a1217c33b27a544e6,
  0x4641a189265626c045baf363ea8662d3aa72186ab85a40a2d9828e13633913719540cc0e70c2951a0d1c0b03000be2bf0adaf80e44caf4afa3f840d4daa353aa64bd0b48c17dafc06e05589014398bdc8d32504a09988232,
  0x4641a08bafe61a2698ca65602c4c5b305200c2dc0b8a5d8ac43dbe49e8d0c9e1501b4319ca87b001355923240002b546834702c8c0057b5e95f840899072be07f0ad460050e62f722e4697f2fb5f80dc0ab2504cc344d319,
  0x5f8bec340144640dc0ab1264a7317b917234bf81330d134c6532b136464c57b1fe44eb9d701f183c660d40f50f604832c994dea06170da000be07f2f41335f856d7ca995f440ad25f6bf01b8156240517b91a64a09413310,
  0x132bd2be54d5f019c1b86802a0483285008ccb99846f932758f49f0382e26910570b14842b80015aa241837c660002a6d4eaf95407f16d3306a237a6f5030b9970005f020456d7ea9b53aa60995e95f2a80fe0b47e969230,
  0x2ac941330d134c643423262499580b1316ebcc2d20516cc14709b154209588100262bd8ff30b63b2f662b1f607352704e35fa652b52bb646c91691fa580be68bacb4346986d4db5bc15dc0b8a5d87c23787b24a15c000ad,
  0x134c6532b016262d9828b75e6384d8aa19c816a9cd3aaae1842b87b55935670b2d64738d3719585215c005579fb3f95b07b0015ec7f0ad5e8be040d7eaf95344c839aa1531182fba74bf29c861aae050e62f723445d7f037,
  0x52b3c82499d6e6124002f41322b4408feaf6c05898b660a0dc0ab120d018558cf452b3c82499d6f0184000995e8e06108120c2002bdaf8102bd04cd7e15a0e47f2305f6bf01b8156240511906864a7317b917234bf81330d,
  0x60a40098af63fcc2c5baf31c26c502857450a6a6a4e09c6b76b2194aacb926acca3f4ab15fac098abe667cbca34b24291a7a321841e049552ac610d23024859c39b80d458da5b9c1a215c002f41322b6bd83702ac48344f4,
  0xcab12a9b67a3545c192cb590868d35345a947e90a1f35507019000ac92e0308001023fabf0adaf619d7a0995f15f6a6d4e5433902d2305f6bf01b815624050e62f7234c94128266208c8341175fcc344d3194cac05898b6,
  0x464c05898b660a118d55211b46c8d596c322e25b403a1b40017c0676fb070049ab000160d5b793540004caf80728ca8fd2143e6aa0e0da0015f2bdd50a98bd0568995f00e55b8615a48c81b8689e519d4a9277ba4f1f32ec,
  0x5f2aed5facb59086a8bce6714698090501b45f0769aa9c138c2335424e4d221bea4700c80057b072be150ce44dc6550323580c6a800099af60e47f295543391193131b5381371958483680009915a2047f57ca9b5381c867,
  0x63a7755a2741b53d8191f6064001562b6a0e368002f81023fabf0adaf75f01c8995e953aa854caa2b4950afb5f80dc0ab12028bdc8d32504a099882320d045d7f30d134c6532b016262d98290016ebcc98cbd56e18419062,
  0x9cd41d6485234e848ce4036e60acd500098aab2b24be268002bdaa10b40ca62ab51b40c8002f8102266bf2f4af82b6a685a3f4b482ba305f61a00a1cc5ee45c8d2fe5f80dc0ab2504cc344d319464c4932b13262bd8ff025,
  0x2549edcf3e484c1ac929698b4814000990735f6a655015b5f2a8adc44e6be02c144e0a045412550d349cebe44e41ac4411588121529a5995a7c0002ab5671d4d58005e82047f0990722b683232602c4c5b30506e05589068,
  0x6262d982900262bd8ff30b16ebcd56564acd5a430d069c75aab5ac04dc65503297ad932a6856e5b87c6b8d74aec6a9582a733a6ae7ace9535476bba05a4a89cd79f082900d071aa000266be8feaa1532a6d4e5808be030af,
  0xaa03f950ce44dc6561226f4e30a1971f00015f030d6a98cbf4d58001023f97a57e15b5ed7c57ca9a0e44c8329e8a542d2a12687e9690579c88c17dafc06e05589014398bdc8d32504a099882320d045d7f30d134c6532b01,
  0xa3545dc52cb34c188268493e0002bd839af953aa8d50a98a86723193e138d0297a2c83a4c845065890a4f3ea23c7c000081aa15f47f57caa35390289d4cce984509f9510b8c12050015407f4244de9c61432e40a002bd839,
  0x590a328d51b592148d38490920017c0811fc266bf0adaf95ec1caf45424d1694f697ab00d5adc9b6a957dafc06e055890144641a192af722e4697f02661a2698ca65602c4c5b30533a18412b10200c2c5baf33e019562553,
  0x1335f97a57caf75342d1fa5a415d182fb0d0050e62f722e4697f2fc06e0559282661a2698ca32624995899315ec7f9808b660a0ca7a2953552f67b2c03ec6ad6e0493e13ca732bb0640017a09915b5ed602a12680dc0ab12,
  0x2c2a85511d83d6f45ee13227338cf8000afc2657a0ad5f6bf00a82606ec94d50009e53995d8520002b6a65501fd5ec1cd51200a867229c57d3c94ace83ba9d2339274d6a19ee8ef8485e8b243d9448fc248001fc2b57c081,
  0x39428186305204848000995e95fd7c06715b5f80ab2943e04c1bafc470002a757caa15307f0f42490b913800afe26594b1264a8c8c6b2643e002bf57baa153150aa25f6bd5183dc39cf462c93923738d09000af7536be54c,
  0x424002bdd7ca98a849c9329c69ac000675f15fc4cd7e1022b57d8b24605cc09b29462c993231365446080aff618bc45a1ca62e404000675f15febdd7eafb536be0ad1fc2057d8b2460f703ab95544a8662813654ca57aa12,
  0x262c4d951ca61840982b269c8c11901244d6f44e71d40d8e30504658849184531dac874e719d400019d7c57fafc3fabe550a995ec408ad544a8662afb1648c009b2a652bd4e530c204c15772122489ade89ce0d9199c60a0,
  0x1602c002f4132028050000cebe004809000bd04c80801000033af800e01c002f4132014028000cebe00200400019d7c0010020017a0675f15fc4c8feaf9542a657b1022b6a8d7d52aa8950cc5026ca5188b24605cc13b27,
  0x380017a01b0360003381a0340017a019032002bd8180300003381702e0017a09902c058002f41320540a8000cebe009813000bd04c81202400033af8022044002f4132040080000cebe00700e000bd04c80d01a00033af8,
  0x760003383a0740005683706e0003383606c00056834068000568300600005682d05a0005682b056000568280500017a02704e0017a02604c000338230460017a022044000338200400003381e03c0017a01d03a0003381c,
  0x19c2704e000bd02684d00019c2604c000bd02584b000bd02504a00019c24048000bd02384700019c22845000bd02204400019c20841000bd0200400015ed7a03f07e002bd83e07c0003383d07a0003383c0780017a03b,
  0xbd033066000bd03286500019c31863000bd03106200019c30060000bd02f85f000bd02f05e00019c2e85d00019c2e05c000bd02d85b00019c2c85900019c2a855000bd02a054000bd02985300019c28851000bd028050
]
private def chunks0RR_1 : List Nat := [
  0x118002bed511182280057daa222843800afb5444387d0015f6a687d0f4002bed4d0f41d80057da9a1d83a800afb536be0750e2002bed4d0e21b80057da9a1b836000af61b035000afb53435069000bd034868000bd034067,
  0x156002bed501562a4000ad1522a00057daa02a053800afb542be0a714a000568a5148002bed50148280000ad14027c0057daa027c4e000afb5404e0960015f6a8896126002bed511262400057daa224047800afb546be08f,
  0x1bc002be8de1b0002bed7c1b035c0057daf835c68000afa34066000afa33063000afa31861800afa30c60800af63045e800af62f45c800af62e45c000afb5f05c0b60002b45b0b40002b45a0b00002b4580af0015f6a80af,
  0x20e0017c1072080017c1041fe0001c8ff1f80001c8fc1f6002a654e1f63e8000391f43e40054ca9c3e47a800a995387a8f4001532a757c1e83c00054ca9c3c0770000723b876800a99538768ea0000e4750e9001532a70e9,
  0x15a49892800a9954092924001532a857c248488000ad2444840054caa04848f80015a47c8f000a995408f11c0002b48e11b001532a811b2340004c91a2320004c91922e0017c1172280017c1142200017c1102160017c10b,
  0x2a0002a657c2a053c0054caf853ca3800a9851ca1800a9850c9f800a984fc9e000a984f09d000a984e899000a995f0991300002b49812d001532a812d2560005692b254002a65502544a0000ad25049c0054caa049c93000,
  0x2e25c0000392e05bc0054ea9a5bcb70000725b8b6800a9d534b696c00153aa6d7c2d85a8000392d45a40054ea9a5a4b380007259cb3000a9d534b31650015ecb29640000e4b216300153aa69632b6002a615b2a6002a6153,
  0x30e6180054eaa2618c2000072610c1800a9d544c198200153aa8d7c304600000393005fc0054eaa25fcbe8000725f4be000a9d544be17a0015ecbd1790000e4bc97800153aa89782e80001c9742e40001c9722e2002a754d,
  0x1538d19a00000e4d019f001538cf99c0000e4ce199001538cc998001538cc1970015eccb9960015eccb1950000e4ca9930000e4c9992001538c91910000e4c899000153abe1903120001c989310002a755131061c00039,
  0x38870c00099386704002f83826f8002f837c6f0002f83786e8000993746e40057b3726e0002f83706d0000393686bc0003935e6b40003935a6b00054e3586a40054eaf86a4d4000a9d5f0d41a60000e4d31a40000e4d21a3,
  0x1536be1e93cc002a69e63c2002a69e13bc002a69de3b6002a69db3b0002a69d83ac002a69d63aa002bd9d53a4002a69d23a2002bd9d139c002bd9ce39a002a6d7c39a7300009939872c00099396718002f838c710002f8,
  0x4120004ca09410002bd89941081c0057b40e818002f840c8100057b40880c002f8406808000994048040057b402800002f84007e80054d3f47d80054d3ec7c40054d3e27b80054d3dc7b00054daf87b0f5800a9b5f0f59e9,
  0x4480017c2244440017c2224420004ca2143c0004ca1e4360017c21b4340004ca1a4320004ca1942e0017c21742c0004ca164280017c2144260004ca134220004ca1141e0017c20f41c0004ca0e4180017c20c4140017c20a,
  0x15452424200154522a3f0015452123e0015451fa3d0015ed1f2330015451ea32001546be2334620004ca321320004ca3145e0004ca2f45c0004ca2e4580017c22c4560004ca2b4540004ca2a4500017c22844c0004ca26,
  0xaa09bd3500015b5ed36a690002b53526700154134a660002b533a61001542be2664be002a8a614b8002a8a5f4b2002a8a5c4ae002a8a594a6002a8d7c4ae94400551af894d27000aa35f128a4c0015452724800154526245,
  0x50600056a87504002a828650200056a834fe002a857c5049f800550af8a053e00015a9fd3d00015a9f93c800aa09f13b80015a9e93b000aa09e53a00015a9dd39000aa09d93880015a9d13800015a9c937800aa09c536800,
  0x544002bf2fc542002bf2fb53a002be2d2538002be2cc536002bdaa252c002bdaa152a002bda9d528002bda9c524002bda9b51e002bda9651a002bda95518002bda94512002be29250e00056a8f15a00056a8d50c00056a89,
  0x205ccb30000205cc32a000205cbb29000205cb324000205cab1f000205c9b06000205c8b05000205c8303000205c72ff000205c62fe0015fd952fc0015fd94afb000205832f80002047f3055a400040aff59800040afe,
  0x7200007f42471c000408fe768e30000811fcecdc48001023f9d937e0002047f3b16fa000408fe760df0000811fcebdbc8001023f9d6b780002047f3ab6e6000408fe754d9c000811fcea1af0001023f9d3343000205cd342,
  0x756002a755107352c1c800afb536a3baa0015f6a6d467500007f43c1fc0007f43774c0007f4367480007f4347340007f4337320007f4317300007f42f72e0007f42e72c0007f42c72a0007f4297260007f4287220007f426,
  0x39a4e671d645faeadd6a9b75f3556b29c3fb5b697d2d5247340029652b31409afc5f672a720b24605ccc532004ef44e686a794bf84388bac8c76719d339a0017a3043140004098a102002be56c75e002be56b75a002be56a,
  0x2e69454b29598a04d7da2f04ec9c98b264c8629903ab75aa6dd7cd55387f6b6d2f1c355cad556524f7a96cf27f67dd5731da5c980ea00053a04d7da2f1648c0b982764e4c589afc202bd4e530c204b497729552c849289d4,
  0x314c81289d42449ade886a5fc27c65ca710e22eb231d9c674cea0001648c0b9a5152ca56628135f68bc13b27262c4d7e1ca618409693264c9390c53203a884a719397a21a8e9afe63a32c45bf43a8002b22fd42400059230,
  0x5e832d35bdc63e1c4e680053a0504c9146224b589a385fa000098b2460bed7e1737a2055178275eabb9939ca0d44c5862fe62640865ad25e80014b29598a04d7da2f1648c0b982764e4c589afc394c30812d2160c99324e4,
  0x1648c0b98135f7200bc40f2cec12444513807000025146948582000ac83788d0ea71cbd0002951d64e671d642343a9c71d4000a594acc597abf409afb45e2c91817304ec9d7e0152624057a9ca6182b1692ee39a7527b052,
  0x53ac5ce317304e04d7e11861cbb804217314cad93a4807a1a1178ea47f2945011f766475d933209627a77302596c71adbb200100e3b1787660008eb320d4279a83022ce64db43b20003869ca9a7620015baa05294e5d8000,
  0x1d0bbd8e30213c4741e808764ad65dacb76a1b1e1b320dc28220bb20003a1da86c238bf07711f218f0c374417860007411c67464d813b50d8ed2209bc78600065cef9d8500652a2768001692f8158bd977ba875000192815,
  0x380002872937bb48679adb5793d1ee80046cfde4410f7ba0019281553a04d7e11862e72a5d4e78a4a251b3f791043de180064ac5ce31734900554e81304ec9cc532b2388fc753b345ebf0e513c618461870685dc2c9903a8,
  0x1d0bbd8e3026564711f8ea766279da86c23b2ec1e8ac2c24b57e118394921d92cb5952023d4892f02808f84b81ecc8b3bc305ada4e050e7baa4d3431da14ea8e9aa27065025b4f13da67c264516ee6013942d6ee001449c0,
  0x980019281553ac5ce317304e04e44cbb07a8bd7e11861c1a177327164629903a81d0bbd8e3022c24b4e53c3a1cf7549a68530c75d51d3544e0ca04b63da549f01ed000c9517b1702aa743401338c5cc13b27164629903a8,
  0x26c5ce317304ec9c1ea2f5f8461870685dc2c8c53207503a177b1c604cac753b313c4745033205d200bc40f2ce5857fbb50d92ece51c03dab268e4e78a49851b4888a243c3896a648028260e14e26721684c00067c26374,
  0x54450272a9332143a0ea89012dd40480064a0554eb1738c5cc138135f8461872ee6eec9d17868164629903a81d0bbd8e3026564711f8ea7662788e83d1592023d178140cc8174890961325d36905a1300011c8f4c940aa9d,
  0x80e0240031764a8bc0aa9d0d004ce317304ec9c5918a640bf08c30e5dcea15aa0f1d0bbd8e3026564711f8ea766279da8cb0d84765d83d25ac98561613941304517d66503e0381c05c58cbc3b483093d6482d096c76253aa,
  0x264f55818753da0005923038c00096afd0708c0e00009aaf55601d5800588002b50d03a1792ef2783a88e4bb9225347909e05346dda91f0d832dda4ba9df39c039bc096985b4382855180b104c000c95078ea2380247711f,
  0x9cd3dc294f259485c8251d1734320c19f6fcea8002c4560b52733830005cd1f93c2386a859013314c8013b272c65e0f689e87a9a2002a3264755eab770004f09d2ac3acf59340002787b60013a558f598287a3da0009e2a3,
  0x640bf0e530c7502c195b7707a8fc7511c601001519329ab36e653d53aa798b643d7221f53e4dc884230c02374a28d18224c7074fc31ab3590ea8ae3527f87ed2ab1d46e0014aace754ad552ce89e92e94fabca04ea8002fb,
  0x202bb97a868164c817e1ca618ea05832b52c4e54ace46ee470f689e46e4e9562687ad354b82a37266ad3a1de8b04f00013c2e66a809afb45e09d9393162640d8129652b3909c9ed180a884f3264c86280a9015dcbd4340b2,
  0x45ebf01391825ac399326410c000b99aa026bec0aafc1641a17b2ef10c090e5084618bb88c0240005ccd50685debd859013314c80b9086604218002e75cd4a91b8002e66a809afb45e09d9393162640d813264c86280a93c,
  0xad2ead4dcf656e386ab3b15353f55da289fd4e95a1411cb410e69660906e8ee31d48cfc88f94394af585126f2e0cc5d089e324e4d2a800a094195a972000090b99aa026bec0aafc04ec9c8c101618c60e51180006a809afb,
  0x274bf9d500052ca567230a1c2a6a981776ee000b99aa164759eb45f2509a00029697aa56629730486a809afc5f60548c2f5394c30431399c80f670cd55dc8bc3402764e2c8c53207502c18e30225ac993212fac8186b3248,
  0x8b0e4d36bb2000a5a6ab772e6090d50135f8bec0a9185ea72986086272a5670a2f638c0813b271653152abaa39a4709f4597ac2783d3054aa000b99aa026bed17afc02a4617a9ca6180904331c60409d9386c3ac9a1eb09e,
  0x10c4f11fb77272a567222f25ac993218a5dc1a013b27164c81d40b0656c71813c52f0ec87d128286e4de809e0dce2db98c3764000b99aa026bed17afc02a4617a9ca6180904331c60409d938b27ac1e8b81de60af404f11f,
  0x26bf17d815230bd4e530c10c4e54ace445e4b593264314bb83402764e2c9903a8160cad8e3025464f0d5bb20d8759343d613c3e8a1b8b0dc228663c66e65e1d900052d3552aaa33565cc121aa026bf17d815230bd4e530c,
  0x53a19c0022f132bec4c80028653c6b8cc190e49e18000c25ccd50135f60548c2f545e1a013b27164629902ee5f87298602410cea1da06e716bfc37a48a0efa0ee08b63aea00017378cf4d243b40009554b4d56ee5cc121aa,
  0x1aea594ace19aa50ca7bc372531461b2d97cf0c001732863e94b2959c88bd602489ab3852abb265a5ca5f3c36e65e1d43e869e06dd40007a6bfc3722f000265691615fab30098ac638c50420000cebd9778840d000033868,
  0x5393a996ce332604c592305f6c098a1730484600a8c213c971772f55e420c350eb618f4c969de64d100bdbe600050c940fa52ca56724e17baf0df21632f0ea1da09e3bd17de1800726dcc4f3e40004f89d56497cf74000cc,
  0x52ca56720385e48e14ea3025cc80b19967ccbbc75ac02a6309178c2000bc8740b45e28e1f3000132c05898b45e400033a9652b391604ca5393a996ce3326f994eaa15e60541b8c2624bc8cb0c200019c4ca9652b391604ca,
  0x64c991d410161cbf17daf1160c5ce530c638c089732b64ea594ace464058cbd8eb286309da4e13bc54e2f89613d38c610002c2581873a800050cb9a9652b39117bb4618920373dd7d0e2c43d649c60f5d415300019ca1928,
  0x52b390973202c65ec75928184184d593a2a67c1562a39aa3080029639abf8361f00005cd4a953538971561f08802784b4e32a60014aa969aaec951a9b9c67c04b45f2a60004c867250bc91c29d026659f32ef0708c0b9827,
  0xa594acc539b1648f3ea0002784b4e313c000d58612e6a58a9a5c558f20f807a264fb5c788f7ba001eb3050f454c000990cebc91c29d026659f32ef0708c0b982764c991d410161cbf17daf1160c5ce530c638c0993a96,
  0x2a6a716025c9d53426546a558cb53f5669c75a41ebab66895d3e0127db1f87a2242230ca574d2584308001737acf212e41c0005cdda11f8b70f924417000a554b061356f744f4177d4ab151cd57ba000b99d64d0f212e417,
  0x2491320688f77e2bc58d4083800097c0097b32951bdd00026433af2470a74099967ccbbc1c2302e609d93264750405872fc5f6bc458317394c318e30264ea594ace425cc80b197b1d6309eec1c3d21e8ef3b482e3b88f89e,
  0x3ab2ae3027c83c00047a5760707400067132309800385e48e14ea3025cc80e21712e6a59eea4825f000099967ccbbc13b264c8ea080b0e5f8bed788b062e7298631c604c9d4ace42c65ec75a3f5471266d9623aa55c888f4,
  0x4605cd4b0c27ba92097c00026659f32ef04ec99323a8202c397e2fb5e22c18b9ca618c718132752b390973202c65ec75bb482e3b88f89e83ca8e0e4d53faed00029552d314f811e2104c87540742e43215cc783af1d529e6,
  0x9c6ddcb145d248640002967ba4be003002e6a560e4c53e04789941d78e7983a9d5606ddd4dce38cc97df541c0005cd2429552c8fcf6aa378afa26d9d92c447c888f424902d0b90c9d70ca5d2a58380004c867070bc91c29d,
  0x5e48e14e81332cf99778384605cc13b264c8ea080b0e5f8bed788b062e7298631c604c9d4b2959c84b9901632f63adda1673c41ba0e09e320fa91fc3d78a470c800052cf7497c00600a56721630d8594ec9d59ca641d60b6,
  0x424eb5d7d6dade38697d723240f149556ae6dfcc624382e589e29327a8c0c3a962000a74b9827026a58b29ba2c5204990483e0dd958162000a554b09e16d05cb386e7681b0b2bac82e001e2c3d238ed0000990ce3098012f,
  0x78e7983ab036eea6e71c664be640000990cea58613dd25f001802f2470a74099967ccbbc1c2302e609d93264750405872fc5f6bc458317394c318e30225ccad93a959c8c80b197b1d6641eb3c83fa62011b5207a00671989,
  0x15f034b10003faa59ee8e1a5ea4aabd2d58946a8bab882e0020ebc76fe0011fa3d3e0f1c993760004be0017352aa58c823f47b314f83ea23c4c9e39e60eac0dbba9b9c71992f9900004be0017352aa59e2bb4264470f6c1d,
  0xce264b10c225f001802f2470a741c2302e609d9326432cf9977ba8202c3809afc5f6bc458317394c314b2959c84b9901632f63acc806c3aadfc7a1242647c151cd59b64460bd6d75eeb5094e39b80f5988476a4cd0b89c4,
  0x25ccad93ce464058cbd8eb838f544f12426455c889902c4dd8f8165259269162144194fd59ac8831225242502ff464b10002584aaa012c0004be002966ee6318529b6454c0bb98c0005cdda3ea47f078003d58ba4920e000,
  0x160bed7e17364009d3216364ec5ce53a8202c318731c60430897c002c4754c841e13c308000671323094b18c9aa7f54acdb7ba4be002f2470a74099967ccbbc1c2302e609d93264750405872fc5f6bc458317394c318e302,
  0x28bf4e5af7184000969736186a81381364ebed7e318394308000675e4659f32ef1842b496b1202aa75788131648c0b982764e4c58789b750c388c0ad00019c4caf232cf99778eb52ca567203864c8e0bda9d5e204d1812e,
  0x4c8c3881b0213cbf17d9ca618a58eabea558a8e6a8b400026413326070bc91c29d4605cd32027026bec8bba85dcbd43409b00019c5a2ef25a308b09601d65ccd5027750c3c1309b5dc0980008138cbed7b9cb1d6000611c6,
  0x1320981c2f2470a75181734b8b014b12d4ae26c09afc5f64617a9ca618c99320ad52a491fe0fa286db5e98443bcd3c9f4d270c0c0988009ab3296012d000265790264700e14ea301364617aaee0d4a540997304ec9c12326,
  0x2e077a13c5b4e85840009904c0e17923853a8c0b9a5c1681856009b0484617aaee0d404d7e2fb394c3013b264c8c394ab27206c084f3ea52c4b52bce4ac938c1ecbe2d82c2aa2b30cd41d5393195c4a13a3528b6778b0000,
  0x4b81856009b0484617aaee0d404d7e2fb394c3013b264c8c394ab27206c084f3ea52c4b6725649c60f4560b015a5849d8fa25109c9d8002e55925f30e6a411da7940a0ea9c9dab02760025a4ae7f817c9db6e9a40d09d800,
  0x61ca5593903604279f512e640209514e4ac938c1e9722c341d53a5797c5b12e160276491584b4262ff0f9047a44d3c9e93100026579026470a741c2302e609d9326413646187140090d3cb08001320981c2f2470a7518173,
  0x1364617aaee0d404c1217304ec993230e206c097e2fb394c30970b0656c9d900ad263385e1bd60f45c0ef3e44fc9d137c602620004ca9616818496826070bc91c29d46026c121185eabb8350135f8bece530c2e609d93264,
  0x25abc81323853aa56725649c60f40983846026c1217304ec993211861c40d812fc5f6bd4e530c25cbb85832b64ec812abc32e4f58ee1d73b341d539daa444ec000995e40991c29d52ca56720b4ac938c1ecbe0c27981c230,
  0x5e40991c03853a8c04d9185eabb8352950265cc13b27048c993230e206c084f12e640bec56a9616959030cbe25a4c49dac097a5c8dd1dc2cc75e83aa71964f45011f7a659dcf9bf379444988008b6e40b393d0002654b061,
  0x230bd57706a52a04c13b27048c993230e206c084f13183895d4d92e640209510ad9c8b025e93d558cb4b90a023e9d271bd307a59cef447248f51a894f088c905d93b2c2d3e748ed05cda09d8003b859a74b6805c4ec00099,
  0x7c89f93a26f8b5180921667a508c77131000265790264700e14ea301364617aaee0d4a540997304ec9c123264c8c3881b0213cbf17d9ca6182b54b2a37d4594eb38e4d49b62e160000264130385e48e14ea302e69714b09b,
  0x764b01564bd2c400109566ad24ec000995e40991c03853a8c04d9185eabb8352950265cc13b27048c993230e206c084f2fc5f67298612e160cad900ad52d39098c1c2c159030cbe9c64ec1ece14aaf0cb93d63d21e8b81de,
  0x1360981c2f2470a751812e64004c412a20485cc13b264c846187103604bf17daf5394c317732715aa594ace413c1a8b113127138eb20b42c13562eaac4d4fa9c71651680004d826070bc91c29d460a554b3ab35684a7193b,
  0x4aab00ed00004c0e17923853a8c09732052ca56723ab2c4848e9ce33a80004caf204c8e14e8384605cc13b264c826c8c30e0482b54b17b2627349d1322383a8ea343186305c7996000ab151cd52f6000361656864c400099,
  0x64c9904d91861ca5a7213807b2f809afc5f6bd4e530c25cc8056ac09a08bc7711f286431af0cc66811d2a966374ce60389f45e001790264700e14ea301364617716169f41c768cb6729540009b04c0e17923853a8c14b4bd,
  0x2644d826070bc91c29d4604b990013104a881217304ec993211861c40d812fc5f6bd4e530c5dc2c195b2752ca56720b43a865ab20619c60f49c1d345e54de18b400026430a95ac938ced1725e40991c29d0708c0b9827,
  0x1364618729652b390973200262095113807a2d18012f5f8bed7a9ca618bb8120ad1f65729fd401cecf0ea4c53e04f89f000132bc81323853aa594ace407a6326a92f0708c0b982764c9904d91861c0909e04769ecc4361d4,
  0x470a741c2302e609d932641364618729652b390973200262095113807a2d0c612f800c017aaee0484f9179323e0751a93343f61fe9f93e00026c130385e48e14ea307aac0c3aa2f00026579026470a741c2302e609d93264
]
private def chunks0RR_2 : List Nat := [
  0x1360981c2f2470a751812e64004c412a20485cc13b264c846187103604bf17daf5394c31770b0656c9c56a959c80f49c13e13d070f316c3aae45f541e4d49f11f93c0fb109a7cdc60811dc1d3f3f6571a913c00026579026,
  0x2e609d93264230c389f26b25f00009afc5f6bd4e530c3cc755ed3ea2388fe1ea55000264c612f8000981c2f2470a751809b026bf17d9185ea7298617304ec993230e048a5a0e41e3aa4f80009952c2d0c64d57ba4be00300,
  0x64c9908c30e2b5392b7d72ae604c412a2206c09938ad13c1f49f0ff4ab175352a72ca6ea0193e000264130385e48e14ea3013604d7e2fb230bd4e530c2e609d9326461c091f543d47ea9c0009904c0e17923853a8c04d824,
  0x25cc80098825445cc13b264c8461870ad0d8594989ba3b8ac1cdcbc9e43fd65ab8590a3117d0c9a95dcab255000264130385e48e14ea3025cc805a12f800a549e4e3424eb5d7d6d1c2a58c64d53fb4beab9f7136090b9827,
  0x4c8461875572b438409afc5f6bd4e530c25cbb85832b52b3911799026451d18a393e0fcd1f9900002649f29652b3905a12f8004f271a1275aebeb6d6fae55ceba576319354fed2f5254b6ab8e17ba26c130385e48e14ea30,
  0x618c9c9732052a4f271a1275aebeb68e1a5ea4aab557a5a568fb93e4aa6408d26b7d48fd584f25acf8c389e66551745726a886a9d1d93c0002654b18c9aa7f497c00424eb5d7d6da5e0981c2f2470a751809b0485cc13b26,
  0x80138d093ad75f5b6b7d72ae64f87098c9aa7f697d570c0568e81cd6a88fc0284b7972051d93e0003a8821408204f800099168a58c64d53fa4be002f204c8e14e8130708c04d8242e609d93264230c3881b025f8bed7a9ca,
  0x53a8c04d9185eabb89732015aa594ace41684be0013c36874c354e3424eb5d7d6dadf5cab993e0d8594dd39b1680004c8ad5e40991c29d0260e11817304ec993209b230c381210325cc80412a21684bd4b2959c84f0da1d3,
  0x9c64fa001622c00004caf204c8e14e8384605cc13b264c826c8c30e0484e57aaee0d4a5409b27206c084f2963ab071bb96027c001790264700e14ea301364617aaee0d45cd0907d7567553545d87e95c9e0005e40991c038,
  0x81a7c00009904c0e17923853a8c04d8135f8bec8c2f5394c30b982764c991873272584564d1f0001000b1162000264b286c5e40991c29d0260e11809b0485cc13b264c846187103604bd57732715aa554b39b13c1aa0193c,
  0x53a8c097320368588ea80113604d7e2fb230bd4e530c2e609d9326461c090569397644f8cb131318750fecdb7aa3d0921112ae7c2a04dc424eb5d7d6d1c25dd4d1d4000c00130385e48e14ea3025cc80f83526685c4e20af,
  0x40555aab936178181953bc6700289b00052ca5672026070bc91c29d4604b9901b42c475271a1275aebc009650d82b4cb131672f74c656d09735470cbc3fab2d6452f9a94c1712dd5714491d800132a594ace404c0e179238,
  0x9c68489e3ad71cebcbdd6dadf5c89e000132594362f204c8e14e8130708c04d8242e609d93264230c3881b0264e4b9900ad52ca5672160368588ea9d49c6849d6baf4762785b13c71ca8cbdcd58395b4fea6b1fe38697aa2,
  0x53a8c09732015aa594ace40d85949b1baae64f0988056720f671a12756eb4cb3afadb5beb91360002654b2959c80981c2f2470a751812e6404d8dd5732ca04c4d8242e609d93264230c3881b025eabb9938ad13c1a8b113e,
  0x13830652b6714047cc10f471afe08d2e544aecddf8ff18ea8863800026bedcd8013688090033909712d18a399144f80029d0c056809903604bf002361238410844a5545310500ca1c8509d2b3f9d06849e00004c0e179238,
  0x264cb296319354fea959c6849d6bafadb4bd4952d5613c946026070bc91c29d4605cd1f8135f68b1eeac49c95beb9573aaf05d240e19b6c009b0b4136bf08c2f5394c319326425cbb85832b1d009d870246402b49e13e,
  0xadb4bd49556a5ab1063cc59ec7356b0ea9ccd0c658c70002654b196319355eea959c6849d6bafada7f697a92a5ab10130385e48e14ea302e705d244db136461770b064c99056a3f56031c751977e4d9c8f88f14e38e558c7,
  0x22255cf813c00026579026470a741c2302e609d932641364618702418e4e4cb18c26c2b54b1cd2643a981b431823fc0009932ca58c64d53faf749b2f204c8e14e8384605cc13b264c826c8c30e5dc09056a959c6849d6baf,
  0x319354fea959c8ec697a923200014b2959c95026e21275aebeb68e12eea68b00006cec0c7a13e000a58c64d53faa566d826070bc91c29d46026c09afc5f64617a9ca6180909732015b3919c80508ee6cda19045f3707a124,
  0x48c9d900ad52ca56721963193566d8c707a4e47f93e11e29c608e30ea4f07533108e580ea0e715e26257047000c019e3342e2620964473a80004caf204c8e01c29d46026c8c2ee160c98b9a644912ac5011f71673400296,
  0x53a0e11817304ec993209b230c381213952ca567203d02640d812fc5f6bd4e530c25cbb85832b64ec8270bc360a24c558e795c31c0009926c0981c2f2470a751809b026bf17d9185ea729863262e6990972ee160cac13b0e,
  0x3060899d8220002654b09b5e40991c29d0708c0b982764c9908c30e0484e409903604bf17daf5394c309732052b3901eb275dc2c195bc360a2ac4987a15a31e23a251c65b5ce93c001000d5aac5812f47f800132bc813238,
  0x5f8bed7a9ca6184b9770b0656c9d900ad52ca56720477566ae001624244b4da4e39ac8dc1e939a523fe70bc360a1e8498e70444f0928a87f8f391296d73a0880009904cc981c2f2470a75181734c84b84d9185dc2c195892,
  0x723174b6022000264b1026070bc91c29d46026c120135f8bec8c2f5394c30b982764c991871367d4a8d4b17b15a4e4c841c3d8798b63914d49f140c6308e0004caf204c8e14e8130708c04d8242e609d93264230c3881b02,
  0x708e14ea30136090b982764c9908c30e20604d4d2028361ec000e10f6a6823800132bc81323853a04c1c230136090b982764c9908c30e206c097e2fb5ea729862ee64e2b54aa9626c0884f06a2c4fa9518479c61f553a6a,
  0x136461770b05eac98b9a64026bee019fa81106452a036fccf8548901161be5491e00026579026470a741e83846026c09afc5f64617a9ca618090b982764c991871032c2d3c7691e20900c3dd1d5267ea0d0ed00026579026,
  0x2e609d93afc5f6dd19f8a9172e685282f7414791005c0015dc2a85c6e8154002f204c8e01c29d46026c8c2ee0265cc13b275f8bee8ed3baeea4c2ab7423c27d9f0a5170e68548337434791491e000265790264700e14ea30,
  0x2cc6e88f29a0ab4840708b13e1be01d074045020cc0921e880930a97e8ca84602f000bc813238070a751809b230bb80997304ec9d7e2fb0b8039d0c191522e51039aa3c29417b3e01c001790264700e14ea3013646177013,
  0x4c90640710f44022c37cf27e8a492c4f40b80004c97208e4bc9dbab75aebeb7571ae95d96e09b5e40991c29d0260e1180242e609d93264230c3881b02180a897aaee0d40f54dafc5f67298612e6405b0d30f46a2110d48ed,
  0x80741d0114056c170070000c24bcb51801e06a213a7484a59cbe8ee7982e4000990444bd4ad649c6185790264700e14ea301364617aaee0d4768b912e6406e8b32969c8a689693b75611d6e29b97c04d7e2fb394c3193173,
  0x5575e8a3950472c10ecaad7e71592180e0002641112f52b592718615e40991c03853a8c04d9185eabb8351da2e44b9901ba2cca5a7229a25a4edd58475b804c1217304ec993230e206c08602a264e2794dcbe15a0384f86f,
  0x4c8e01c29d46026c8c2f55dc1a8ed17225cc80b32969c8a68568132e609d9382464c9918710360427a5f12d2720bc5c847276eadd6bafadd5c6ba576180a881ea575362d05832b01d486bba93af0154ebcf5af2d461f940,
  0x25cc80dd16652d3914d0ad97c4b4b982764c9918702427204d939036042781783d276ead4dafc5f6729860ac160cac7400e09606c225079ea1ed5a8cb52ea4c5dbb380aef69082b438db80700013208897a95ac938c30af2,
  0x8f2f89693905e1105c93b756b70b90c05440f54d8b4534038b08ed9ea06c5db7e0ec2422a00e0001849796e3083d4ce4254e909cb81871f4f3c2200013208897a95ac938c30af204c8e01c29d46026c8c2f55dc1a8ed172,
  0x470a7409838460090b982764c9908c30e206c08602a25eabb83503d2c23b67a81b17edf83888c8a606c0009915a0894aaf204c8e14e8130708c0b982764e26c123264c8461871036042794b4e4ac938c978615eabb8351da,
  0x7e6038000990cea583092f25a4edd5a959c959271af204c8e01c29d46026c8c2f55dc1a8ed0475b8a6e5f0130485cc13b264c8c3881b021d0c9d4f8bf9e8df9460a59e4e68658336980cc001fa4350142a80013226d79026,
  0x13cbd57706a3b40bcb9047276eadd6bafadd5c6ba5765b83015103d4aea6c5a2fc5f67298612e160cac743201721100751da775dd4981b2cc6e8ebc3f4681560cc1a45244ca02b6096479a8947067479460b89e8ef53008b,
  0x4c826c8c30e0484e41ea9b02640d812fc5f6bd4e530c25cbb85832b64ec80b746e3cc7a5ea128786a452e01b0002654b2959c82b41156497c1849792d9c6bc81323853a0e11817304ec993209b230c3812139026c9c81b02,
  0x276ead4b06125e4b54d813206c097aaee64e2b67209e0d476823adc01c9f092281036e68b51808dc76cf63d223e4f62224801c0004ca9652b392b24e325e184ed047276ead409244f84b56e2f204c8e14e8384605cc13b26,
  0xf424de70440001b8453cd066001c68cc71eea47d02f00029c9201b71a1b8450cc79ae3cb60fa75206c0012414e3b8a1b8f0f424c663ce74e5b00d800132bc81323853a0e11817304ec993209b230c381229504559271939,
  0x4559271939276eac3092f15a1103a96c05e1100009901cbc81323853a0e11817304ec993209b230c38122950455927193952d3901e93b7561849792d4ae04c81b025f8bed7a9ca6184b9770b0656c9d900335feb01e1b05,
  0x7560981c2f2470a751817352c4b52b82764c9904d91861c0914ad649c64e40701b9c80f409afb6bcce96024801031e3ea240aa001c787a126331e73a72d811c0009901cbc81323853a0e11817304ec993209b230c3812295,
  0xdc2286644560a1d56033b9a00348647d0aa0004c8ad0444bc3093b7560981c2f2470a751817352c4b52b82764c9904d91861c0914ad649c64e40701b0883b88f94308e1d42a86e115114220001320883091f1dc2b49793b,
  0x1c000b992d4ae06d4d86e114280664453cc1d5f03a95803e98285c0002641113b7561107a0ad25e184130385e48e14ea302e6a5896a5704ec993209b230c3812295ac938c9c80e0373901e8135f8bed7a9ca61847ca1855,
  0x5e40991c29d0260e11809b0485cc13b264c846187103604bf17daf5394c30972ee160cad93b2015aa594ace40444beb20612764b671bab4ae0f49c80e0361107a1470aa1717fac078631ca9b054486d03d093156e7623875,
  0x9c61540000e5a4a554b4d0648d78a396b2faf343d8001f453db9b24580170002ff580c15b98fa0aa0003d09315711c220005985cc1208410c088002f204c0e11c29d0268c17dafc2e609c4d9185ea7285a00e63a03800099,
  0x2eac2cdbb135f0a542abab46e8489dd299c73587f8774dc111b997030e3e8d03ce88e3d93a4250aa0004ca9625a0396902238ca854e83702ac48dbb1352aa6cf70d00881542e07b580dccb8187340f3a238f44e90953711a,
  0xf6704f71f57574a50916d9c6e75020550000396929552c1102e3a96e6b025ecd06bcab0b597d276f35d58f40f6000b81871f4681e73a71e83e07b52b0b80004ca9625a039662d204471950a9d06e0558910002872d7b914,
  0x24a22cb81871f4f38480006e6e4c5588b0007180a00e5f0a594ace43827b8fababa528483b96d9c6e750207b00019c4ca9625a038111c65a4a854e83702ac48dbb016262dd79acc200050e5af72285d585afd5eca5672055,
  0x4f8a065685c0002643380e0447180a1cb5eebf57b2cc5a4a854e83702ac48801142eac2d4b05a25a1ecdbb016262dd79a950aa240539240b815d6e1949c69b845ac09a0d78b597d79a1540029552cead0913b9c73587fa6e,
  0x25ab48e32a153a0dc0ab1236ec4c0a1cb5f02698ca950aa171d5a374244ee94ce31fe60c48a6e74e22cd00550002654b05a25a039691c6542a741b8156246dd899aa52aa6c47982498e9cd0057752b71298ab32938d37427,
  0x9c2039694e433508d3782b946da00b82b000a8ccc34371c2703d800132168072d238ca854e83702ac48dbb13028a594ace47568489dce31fe9b902373340661c84048460204e11c686e6cec0056a61700009952c0381105a,
  0x2ac48dbb1302872d7c09a6326a94a8550dc228500cc0b82b671d6465a6525eab758015c7d07b60a4682a80052ca567226e408241b9b9e58004a5033c02e2b40029625aa54c39a0721011600080f60aeb24be1200014b295,
  0x7901700009952c0381105a25a7180a1cb5f02698cad2542a741b8156246dd80b1316ebcd661005ee450bab0b354a56720552f058cc9ce3ac83790932d7572f5941ee3c24c9e90550002654b00e04416896ad238ca854e837,
  0x328eae62ab753615dd897030eaee202351680014b05a25a71950a9d06e05592b12354039692959c75910932d328eae62cbd56e7254d857a725c0c3abb8808d45680052c16896a959c864e718de65a6525eab70ae5c0c38fa,
  0x7fe3d49bb8c17c1d85e323a634ec07c2138e8ae2b80f000a594ace101cb4a628b97269d137b8e8b05a05c80052ca566280e5a45c0c399a880e39378b90002b54b05a25a71950a9d06e05592b12354039692959c95910932d,
  0x354b005a00f2e061cd04404e90100402b97c66136c2301e0003389952ca54070220b4b02709e138c050e5af75fabd9692a153a0dc0ab1236ec0436b1313ac645baf30b82b4d52f89c815dc9ab71564a14327487c915213f0,
  0x1769d13d39380c0c91729253f4cd584f21b4a327400f000e425017d176000b8187341101c82740ec0004c86752ca567200e0447180a1cb5eebf57b2d2542a741b8156246dd8086d5f02218989d134c645baf30b82b50205a,
  0x56eb002bce160a66861b4318e0008f8ee52aa59c84045804300408b97461c158bc00019c4c80e044168e3014396be04d3195a4a854e83702ac48dbb016262dd79af75fabd8d529652b3903688813a17056a0401f2f668076,
  0x1e1545e1782c61700780001c0882d14323e3b94b12d38c050e5af8134c64d52a1598a56720c77202f16020411738eb22120f6eac5e000132a58070220b44b5691c6542a741b8156246dd89a954dd38eb232d32846a62cbd,
  0x92ad0cece851947942b96138471bcafe1742e80017030e3e9e40ed000a714dcd51b4000d58612644e91f23d7da2f00009901c088e3014396be04d3195a4a854e83702ac48dbb016262dd79acc200bdc8a175616a594ace4,
  0xaaaaba8f4e052e3d400067132a58070220b46ac6d0612f72f54acc538c050e5af8134c65692a153a0dc0ab1236ec05898b75e6b30802f72285d585afd5ecc94d54e42f058cc9ce31bc624ca0ed0aeb70f8cd5064a49752be,
  0x6246dd89b01354a5876b2c0dae39a189c1ec0004ca1275aebd4b05a2f636a7b4bd52b314072d238ca854e83702ac4880014396bdc8a1756166dd89b0164a6a82badc3e35ba6acdb3ec0c9492ea57c1255a19d54b3a102a8c,
  0x4db09c8f00071cd0c4e0f800026433a9601c0882d0da2f67180a1cb5eebf57b2d2542a741b8156246dd80acc1ea5c0c39981ec469c709c4dad0e2006d1ec0004c86701c0882d1983507180a1cb5eebf57b2d2542a741b815,
  0x4dc27271b964be478000990cea58070220b45ec6d4f638c050e5af75fabd9692a153a0dc0ab1236ec4d809aa52a3da71a6e23ce387c26a4da1b49297030f1007b00038c6a94b05784eb70c14a224a000bd97a32e6624f26a,
  0x1740004c86701c0882d2cc5a471950a9d06e0558910002872d7b9142eac2d7eaf636ec4d7c09a632c94d529652b390309ab2f73165e8da1753d87b08823c15c7aadc3e338e6aa6e0643e02499d0920014aa963506607c343,
  0x1cb494aa969c2e4d3a26f1767861f4582fa5a2118f50002654b0570b44b4072d238ca854e83702ac48dbb13602050e5af8134c64d52959c82e9d58ff42538d3708b7261b4442744da2ecf08b98b07605c8002f63696e4f6,
  0x5eebf57b0b9276ead6e1ee1b4a56725649c6811692a153a0dc0ab1236ec4d8ca6e97c03d808b70da3d4fb2c00653405da9f17c2808fa7405a9c62e4068809f05392445c0492709366ed3a5680d03e0c24280f000168e31aa,
  0x134c754b2959c807c4400f01e0003389901cb48111c6542a741b8156246dd89814396be04d31952abdd7eaf60922e6b24e34dc1694b0551163b88fac072007c000990cea58070220b4718d532f02872d7c09a63a12496857,
  0x575925f19a4df0a80f8004fc6a0cc26d8540ac000990b4680d41872e0039691c6542a741b8156246dd89b013540514b2959c81b44ec4015a1d85a27e4e8811604040100ae5f1984db0a80f80001c088e3014396be0d532f,
  0x3e05c4405518e47c191981f0cb671a040af08c4e00f000ce402b9b0ae0014b2959c95909dce37568104803200019c070220b4124d00fa35061ce3014396bdd7eaf65f02698c9aa5a4a554b01f0aa31c8f8bb58138651a7e,
  0x1e2d407800132038111c602872d7c1aa65e2698cad2542a741b8156246dd80b1316ebcd661005ee4518e975616a594ace409203cbc1630b803c0029601c0882d1c6354cbc0a1cb5f02698e84925ac6550a959c803c7d1a0,
  0x5420541b82564a038002f825605cb99aa04e04d7d98a02a45d902ee5ea2083430910807c0000e5f003c958172e66a8138135f6bf0c501522ec817a882394c74078001023ad7d91902e000072f80447180a1aa396cbc4d319,
  0xd0001e4440250170002127575911f00f092155e4440250154001de3ad161e811f0aa001093abac88f51f26a4db284248000ce03977af67def21f68802483d1c4c3f0ea0c80023d47c4e8993ed01e0000700f03e088e329d,
  0xac8bbc5b89c238fa5382757821b40006701d38eb22ef16e8f9272450d12904e11c7d29c13abc10d00000711f7d89e9404cf0d0001093abac8168e31aa0aaed0ec1653ac7542e2450d11713e26a72d279438550009d136c9d,
  0xac8379093ab3121544b014396bdd32b134be1a04006d0ec2040006701cbbd7b13a264fbde43ed10023dc788000019c071891bd590e329d02aa841bb125debd842ad232ac94bcbe978a774ec16598ae594387600019c074e3,
  0x47a240fb07a3bc758423d04d49b47711f2867e582b2d5367b9cc4f689cadd4a2e4a72154003c889a53ca19e63aaf5dc586e120000f49de3ad181e811f1080004c86716a168e329d02aa841bb256245e577af610ab48cace3,
  0x5367b9944f689ca514cae4a721a0000990ce7194e8155420dd89014396bdd7eaef5ecc94129145446a99789a63a21569195632995898b75e664e71a127562d42d1793fcc408030b2c637876989ac81544b25f0d020040887,
  0x4cac4c5baf332738eb20b50b49b5093ab4d4470bc9fe620401859631bc3b436a3e47a1a0fc9f6558192283c8650a514c9165db4e4709b1aad0851506d000849d5d6438c050e5af7228a88d529d5420541bb2504acbc4d32d,
  0x5446a99789a63a21569195632995898b75e664e71a1275637ab21fe620401859632f22d42d26a4da1b44b049768758eac5c0da0003389938ca740aaa106ec480a1cb5eebf577af664a0948a2a2354cbc4d31d10ab48cab19
]
private def chunks0RR_3 : List Nat := [
  0x849d5d640b42585b08147c21d1e97a0b87d81932d536de4480000b81e87683225128453924712f1cb60320002d84b56438c6a9da1d80d85964f37950e204000990ce7194e8155420dd89014396bdd7eaef5ecc9412914,
  0x72c0c80000e9c6849d59247dca2941cda15a0004c86701c7194e8155420dd892ef5ec215691959c6849d58b50b4c94bc8de1da050e5af74cac4cfb07a13a7e4943ef3f8a3a7009d00029c9238978e5b04e8000b80c8fb032,
  0x264339c602872d7bafd228a88d529d5420541bb2504acbc4d31916ac48bcaf63fcc4177b1d10ab488030b2c665532b1316ebccc9ce31bc624368900aa849d585a1db5911f23d2f42f0340324be275e412815a7e54e2ac,
  0x5446a99789a63a215691952f27f988100616c6532b1316ebcc5a85a2c664e71d641bc625093ab0da240190552744c84009371e23c3abc7064001093ab1bd590e329d02aa841bb256245e42d07678a9f93e25f3ac7562e055,
  0x78e1b4001c602872d7b9145446a94eaa102a0dd9282565e2698c8b50b424d2709c238f14ec1656f2fd46814729ee3c36800ac82585b081768270ec1656f21a0000990ce7194e8155420dd89014396bdd7eaef5ecc9412914,
  0xda201f4bc50aa284ec1653acde5e408c29efd42a8000ce038e3014396bdc8a2a2354a755081506ec9412b2f134c645ab122f20ca712fd5debd98e8855a4656721d11bc62543868424eaeb205a1261b42a93a264e3c47875,
  0x29c3ac3f100000f11e5a321d8000d01aeea4368006f2e58528680002643380e065389093ab38ca740aaa106ec480a1cb5eebf577af664a0948a2a2354cbc4d31d10ab48cace450e6246f1d1ac85e58ca656262d42d068,
  0xfa222710a1000284e88968802840006701c7180b814396bdd7eaf63fc4514e8155420dd891aa64a095882ef544cbc4d31d10ab488030b63338835c4078a46c8ece31420012623d884274003a984e2ac480000f42ae20081,
  0x79a2e4000990ce7180a1cb02ebdc8a2a2354a755081506ec9412b2f134c657eaef624995898b75e6bd98e8855a45e4ca8ad1bc56de28b400003a714e33262b40000e02e7180a1cb5ee451511aa53aa840a83764a095978a1,
  0x5ee4515108d5fabd8ff312620bbc4d31d10ab488030b0e4c6532b138ab46a8da8a5933205e000a3345e8c2c9176000339c602e050e5af75fabd8ff11453a055508376246a992825620bbd5132f134c7442ad2200c2c3908d,
  0x7123ac0006738c05c0a1cb5eebf57b1fe228a740aaa106ec48d532504ac4177aa265e2698e8855a440185b1916a1683908d17d1591f24e94831c001e93ad1805f00013219c070bb38c6a94eaa102a0dd9282565e05c0a1cb,
  0x2ebdc8a2a2354a755081506ec9412b2f134c645a85a17d1591f24e12661c75c602d47ae154a832eab151b891ea000e301439605d7b9145446a94eaa102a0dd9282565e2698c8b50b461c49a4e47c760b2ca8854a714d9a6,
  0x16ebcc5a85a18e3d62b1f63c5504fe1e49a737d4199340931e0239c23622035bc718e000e301439605d7b9145446a94eaa102a0dd9282565e2698c8b50b48f92709330e3ae2116a3d70aa54197558a8dc48eb0007180a1cb,
  0x354a755081506ec9412b2f3049311eca4038235a0ba306008006d2c1ea0004c86701c184d58a74f89a875924177350e301702872d7bafd5ec7f88a29d02aa841bb12354c9412b105dea899789a63a21569100616c6532b13,
  0x2872d7bafd5ec7f88a29d02aa841bb12354c9412b105dea899789a63a21569100616c6532b130c26ac5d8a74f89a87a8c73aa798b61ee8c01c9d1b7d37cb2e964c850631c000613569a93e0a717605ce3014396bdc8a2a2,
  0x34d0a87c0000ce0384c9c6028820e58175ee451511aa53aa840a83764a0959789a632bf577b124cac4c5baf35ecc7442ad216a169659e18242f8ca8ec15af50e8817000754f316c3dd180371e16fa3d8000990ce038e3017,
  0x626c745ba8a50753e9630b0166f9a085318e50c96ac03c23fc1f8177facc05f42a6928f4558ea2ca2840b80038c6a8a70f518e529643fd18e000c016a38ca854e837354168a192d580785fec608d28f4ec28d9503fc00197,
  0x528aed478249c9314e3544550a755090d9b40541b8b3326812062658242cc0000e13219c91a6a4f83cc7c0fc24829c5ab7d59653a642a2622c717b2ef0487f8ff9c60b551075a9d5426a88681506e2cd86ba362409532839,
  0x1fe000660d4a7f500738fc00003833899597320a726a2489f05392316a7182d0eb53aa840a01506e435893254cac4d450c7286b006633018e0003380e1323cc7e123546a6e754f65965396e2bf97732151311a734e973b1c,
  0x5e6c080b01600003965cc8590b00fe92f8013747fa1275aebeb6d30a5eb887f80001c50ca512f80098e6ea1275aebeb68e1a614bd4d2e29a845c0014b1aaa888b00001cb2d642c04c73526ea1275aebeb68e1a60ae14d4ce,
  0x44bc91c2ee2e66a809afc5f732144a201ba4ae63cba5503740001f1320888c024184bc91c2ee1d05ccd50135f8bec6b21877c4ac004f69d4afc92800a434316d11e000b6169d0c1360004d81f03e0014d1f73a112c8c800,
  0x470bb86b212756eb5d79362f73566556d5894b49b80003e0384c97335404d7e2fb230090610225e48e17a9ca618bb87420726cedc9b00001c264d50135f681d1909616ced21ec932602708e1217244d80000e03e460120c2,
  0x2831da621ba9ff3054d13e000849d58f026051dd63d22ce4f40001f01c26411118048309792385dc3a17a97335404d7d9b80d4edc9e00001c4b66acdd3fa4e40001f01c5cd1fcc8976aa8d50135f6bf10c118048308112f2,
  0x2e66a809afc5f6460120c2044bc91c2f5394c31770e81644b9903b717a2583e8b69264849f3921e04c0a393d758f485d96927c0000f89956aada80d070483099317348e6a809afc5f6460112f2470bd4e530c1644b99011c,
  0x5703fc5d94e00003aabcbb56d321554db610aa26214b00007c074bb56d3215517335404d7e2fb230090610225e48e17a9ca40c81cdc4d52f71ccfed6d5514be625576105000001f01c2665dab656b41d093ab3aa5943613c,
  0x380f97335404d7e2fb230090610225e48e17a9ca9912ed0b9bf4311d25d2a82a00000f80e1332ed5b4c8554ad5093ab75aebeb2022230090612f2470bb87417335404d7dcd59945ecfed6d1c34beab94b17aedd0bcee,
  0x9753109b121540a689f324982ae4981473b34ba903d42a25440001f01c2654397335404d7e2fb230090610225e48e17a9ca61881c5912e640c02644bb5514b263cd25bab0890a7656336a9fb2492c1003193022a711a9160,
  0x160cac59320026ad683a3f04ea6a714ce9824d95c1ba2cc1b244b9f2fe5800009901c07e644bb554540b99aa026bed038241840888c2f2470bb8743b712d24c5b13c50ebf17a9ca6182c89732056cad683a3f1c300180160,
  0x5ea729860ac0460442e4962f1018d019b81e015b436905a170001703ac712033b42f05840001f230090610225e48e1774ba1ac384b0539a74ae4b000003e2640713c976ada624ba2e6090613264c86a897022230bc91c2ee,
  0x1f64409d4062f0fa23ca450b80000f80e1325ccd50135f8bec8c024184089792385ea7298615d22b258b100003e0384cab656b41cb9a3f3542c8120c225cc8193264044461792385dc2c195a742c32e813b0e026c9d7e2fb,
  0x64c0e17923853a8c0b9a6425c461770b06568c8bc4e22d0000074c8976aa158cd22c20004c81f2e66a8139180483099326461cada621384e92e809afc5f6089792385ea7298612125cbb85832b164c815ad0747e5842e352,
  0x470a741c2302e609c098084901524198c0002640f80e9c4be0130385e48e14ea30026bf17d9185ea7298617304ec993230e5444e08dce32ea000b92b4a0f41065172001416840ca2e4000360871390f4b580003e26407026,
  0x2c04d7e2fb470bd4e52ee1644b990251276eac978da51b5925fd07a093995b142090359fa360a393c00505b48cc74411dc544f648b1079186680001f276eac9792228e53e221e63d2f94cb0000c2add4a4fb320000132f2,
  0x132530863b733a0000709903e0888c024184bc91c2ee1605cd932643542c92893b7564bc6d28d5375925f8611146695aab49e035a553f74f83b9ccc6c2d86680000e13207c3088a0480897917335409c8c0c264c99187103,
  0xa093c95b142528fd0bf1c148cc74ee3d923e3ba3137813e27c0056497d40d479c10000384c81f2e66a809afc5f6460120c2044bc91c2f5394c31770e804ec993230eac92fd5aab497d422780bd284675ecb060de6d00000e,
  0x1326fd64bb73340000701f1323099356497ead0a0d077e85f9bc3951445f80006113e280cd09f0000384c81f2e66a809afc5f6460120c2044bc91c2f539409d9326461c4edd592f1b481c5912e64094546d6497e184da507,
  0x480897917335409c8c0c264c9918710302c4b91c2ee160cac09afc5f6bd4e530c1d04edd58da40e2c9903274a2a354da9cac92fcbf4bea0b422780bd284675830a272a5f0b33f4794678b51e63350c13f27c8e05f80000e,
  0x470bd4e530c1644b99006125e6d27517e4e847c4f86e3bc9465ea8d5395925fd07a093ca73142528781833f43831c8b92464e2a898e8e13b8f78ac927a7471c0000eac92fd5aab6a0e6d00000e13207c3089f2ce1b8979de,
  0x5692fa82d089e02f4a1048334c19fb9720de915511d49f87694789f000385875393a05658ebfb494768001db485121389d40003869c8602b27ddaa1d00000384c81f0480897917335409c8c0c264c9918710302c04d7e2fb,
  0x5692fa82d089e13f107275332a3e9ca268129c9ca9671dcf5cb900001c2640f9b497b3a946d6497e184979730484601109f2fc6a813a51184bc8ef06e23e9d0098b225cc991c2fb5f8c81322f55dc81d871ca1d040c0b1c7,
  0x98089a82cf09f8424901998129c9ca9671dc69def9090000384c81f0ce27ce329d02aa841bb1202872d7bafd5debd992825228a88d532f134c7442ad21c2c6532b1316e058d8b102002d4ff1b49d47ae5ea8dac92fc30bdb,
  0x9d4a6c97a9c0c2e54be9a0958e90c11200000384c81f0ce27ce329d02aa841bb1202872d7bafd5debd992825228a88d532f134c7442ad21c2c6532b1316e058d8b102002d4ff1b49d47ae5ea8dac938a5f8619f6ec69cab4,
  0x5420541bb2504acbc4d31916a4edd59b49d4a6c97a9c6fae904798795e71c0001f3043d1fc99a0004edd5a9b25ea70309672fa681e61f949c5f80001f38c050e5af7228a88d529d5420541bb2504acbc4d31916a4edd59b4,
  0x53aa840a83764a0948a2a2354cbc4d31d10ab49893194cac4c5a9fe6206d2751eb97aa349dbab5364bd4e56497e184b91095287055a2701df1913f27c24047c5017e38e608cd4af48a3bc0001f38c050e5af7228a88d529d,
  0x38c5f8e397200019c0f8614e24bd3a1c602872d7b9145446a94eaa102a0dd9282565e2698c8b55fabd8ff1b49d47ae5ea8d276ead4da9c48a90a58a943e3122369704f87e49000001c2640f86713e7180a1cb5eebf577af6,
  0x9d4a6c97a9c0c2490539721dc50d98093198ff5be9822e40000f93b75629c9227c38c6a8da4ea3d6a6c30bf9652930374442e40000f89f38c6a89dbab3693a94d86125e47d3a0a0240668b912414eca4900003693a84f9eb,
  0x7ce3014396bdc8a2a2354a755081506ec9412b2f134c645ab9995e608e380003e7180a1cb5ee451511aa53aa840a83764a0959789a6322d49dbab3693a94d92f538184b94ac304e65d21a02e40000f9c63544edd59b4,
  0x3693a94e29b2e42ac941c738c050e5af7228a88d529d5420541bb2504acbc4d31916a184bea457326087a3fd3a80000f92414ecc0e380003e718d513b7566d27529b25ea70309721145f5229c724829d94b7d286609fe972,
  0x5ecbbd5109a63a5c88f8a02403bc381dd60d2fa7e10951e27c0001f38c050e5af7228a88d529d5420541bb2504acbc4d31916a6d2751eb276ead4d92f538184b927e1564a0e39d49586092639988859cb900003e4edd592f,
  0x276eaca39b49d4a6d4e06123e281948751de6a8592307c4f94ef0ef00007c9dbab3693a94d89f28e1848f8a065223c9794f538fe5fea451de0000706703e6d2b24bf0c227ce329d542050d501506e72d92af704abf48a32f,
  0x1c264742ca42eede498bd13c3bc0001f3684edd586125f3a94e29b13e51ca78ef2e4425980cc0f4ca5f28ee2d8df44f80003e3bcb91733542c89789f29e4edd59473693a94da9c0c229c3abe58d87788480003e4bc4f94f,
  0xce039a520500019c073484060003380e68a7f00000e0ced10fd000132c98fa800132c4cf800003ec44f280003ec40f200003ec34f000003ec30ed800132c04ed00003eb30ea00003ea88b90000cebd8900000cebbc84800,
  0x51c0000fb295180000fb2450a0000fb1f4dc0000fb054d60000fafe4b000033b814aa0003380e6e09280006701cdbd238000ce039b623b00019c0735d46a0003380e6b68c00000e0ced65170000ced35158000ced3115000,
  0x5ec0000fbe75e60000fbe55e20000fbe25de0000fbe05980000fbdc5840000fbd1556000073c25540004cbc054e0004c80e774a880009901cee54f800132039dba970000384cbb552c0000fb4252a0000fb305240000fb2a,
  0x1d3098980001d2fd8880001d2ed8800013326d8780013203a4b30d000264074956180004c80e926c240009901d2458300001d1798280013203a0ab03000264074126040000fbff6020000fbfd5fe0000fbf95fc0000fbf0,
  0x63cc78000990ce99532800132c718e0001322b0560000cf53d9500001ca794f00013263cc780001d3899480001d37d9400001d3759300001d3619200001d35d9180001d34d9100001d3398f80001d3318c00001d3218b800,
  0x7c610c200007e0e32c00007dbfafd00007e0ea6800007ca995300007dd51c000007d3411800007c8c09900007c1202400007ce004c0000384c84c01c000070090120000fafd3160000f9012020000706731619c0000e,
  0x25c2c1958135f8bed7a9ca3b62c99012f0c250c7709f5804edd5d64652a484987a156bc4b63a72f058e203c8236cb40009f369591888619c72f9d82b49ed3994691600007c8b01f00007c2a85500007c1903200007c11022,
  0x66000030d642724bca189f5805cc120990446a8138c25e404d939f5470bed322ee40ec3881816660a48660ef65a4599680013e184b9a4825eb009dbab11e29c3ac455e277998000044264120c25e48e1770bd2e67d5321aa,
  0x88abfd22b3f0004bc309431dc27d6013b75759194a921261e855aff304e9c4444079046d9f00059414d1db380007180a1cb5ee62c849142e46a94eaa102a0dd9282565e2698cb124ca7c05b81607e27eb20ad22cb2829a3b,
  0x32064000061ac84e4979431dc27d6013b756ca5969c63c2a75508143540541b9cb624c957b825316450f232f240424b909a3fcc7442ad2200c2d9819567ea4849aff304331d3b3e0d6cb40006125e27d6013b75623c53875,
  0x2724bc4fac0622a740a1aa02a0fcb9b1264a784e5af7316480849fe642994f833816e05a732b4a0b421071994eb01d0c8086d0da8210418d7452925113cc44954a138d2c893f2af9321040009f36959188a8951b3ea7b2b4,
  0x28410a5508c3009461826e33c28a150420001847732dac84e4c813b7563d0924254d2104e30135f8bec4c8155ea728ed8b22e66299002425e27d6027e4c2e9273970298432383178166f8abd2c0840009dbab2483d030d64,
  0x61cc7081016084b290b8ef62f02c6b1572b14b21d80b0a8dedb5028082000308ee65b5909c990276eac7a12484a9a4209c60485cc138991847d53230e026bf17d8155ea728edb1c02cc9c112f213e920a39b46233995a508,
  0x40e0e097320044bb89dbab2483d097ac059485c77b1761302c370cc2ae46e960ed37ce262288f08400030d642726409dbab65a4907a0ee13f095348410267197dafc2e60904c82202a81c138c25e4bd5773273ea729321db,
  0x853995a508284310b81871da46e2049f4fc932550420013984f8614904bd601b4276eadd227e1572a9c488c4a2931374ab188310000c23e08e14e9c62e609c809f54c8c3809afc5f6bd4e51db6380599389f0c2922b2139,
  0x2c1040032d0c23bab2329082108121c6064a755081506ec499299531ab4979041000186b21393204edd59472483d04fb296224bc610383e07d51c29d20204ce312e5eabb97dafc2e6089901ca16009d242642d058cedb0e,
  0x4e9212ba6416076d93cab61cc708627c24829c0b042400c244f11d08e54cb18470011f205180084000308ee13f591889390832f88b3305945cc12099044c5cd5027184bc95401364e7d51c4c75f6991770d640ec3877903,
  0x280541ba0e21ac4992b21930995381f008e0004f9b4276eac20a9b9ed5919486156f38dd8abb5c0c465f12f580ec270ab1644b9e8a2cb55131d5a0522863b8610383e07d51c29d202bd57701338c4b97dafc2e6089901ca,
  0x82a6e7b2b708e31086d39a74a3c208009ec495724c921a00070bb1534a3e9d0c40001844f9b4276eac20a9b9ecadc7092f58159194b119c72f9d83b1534ad270abb5c13fa822b1644b9e8a047240090ff1ff38cbdd4eaa1,
  0x3a0c751b48333c59837b793b800024013104770e81723a0001fbcaa2449a40009fac8c4554b17594184043530dc6f19ad1118a8954f99e001591948c43684edd586125ea51479391b54e88684700027cda13b75759194861,
  0x7be73cf545a3b8000da56462211e7dab49f41869cb2918827d5fcc95c84e4c84c0552c5d655055494b0208c20707c0faa3853a404099c60904b97aaee5f6bf0b98226407285e8e840e09d24264160fe8a110302c9a446180,
  0x18827d5fcc95c84e4c84c0622aa58baca9f6ad282aa4a593f0708413693e8ee120212090ff1ff38c7857ba9d542050d511402a0dd1320e2e4794f031264ac844d02516a9958e9f05e42dd3aad202c400d899981289d41267,
  0x8f4e55fcc9552b918b939594640ee32d1847c0faa3853a404e32ee2e6089242644a22c1349dc0001044f861240090ff1ff38c784f5af753aa840a11402a0dcf2b1264ac8634a65244bc9efad2200cb400061ac811e9cb29,
  0x1111e61224820009dbab25e36946a9b0821844fac0ac8c44611f03ea8e14e901026719772fb2e60885ea0704e921322511603a187269284b290bb1752e1b8cb3cc7e279920c45066490cb000ac8ca4624c008227d88861,
  0x212091969fe3fe718f09eb594bdd4eaa10286a98b91402a0dc1f053552781893256433266a2655647c1790b75a4058cab382fa680d39a44949052624e67cd540f4e5a16ab42c5410b00003092f13eb009dbab28e53d7fb3e,
  0x2726d09dbab25e36a7b2e06232f84fac09c2ac5912e7a28ad2824fe53aa840a01506e8390cc984e07c11c2700015925f09f622b295cb1798eaa0ee0000821849789f5806d09dbabac8ca5888c49807727b29b1b4a34cb120,
  0x32d421380000821849789f5806d09dbabac8ca5888e10b138e5f3b1534ad27f53aa087708b1391b53867b2b15c0c8973d144e004ce30480a8bed7e0241320557ab5f394504ed858000162b23299c6ec470a9aa7477030916,
  0x32c480848243fc7fce31e13d6bdd4eaa10284500a83707c14d071e5624c9590a304ca46cf82f216e9d56901632a6659c4032fa6e500a418b0230c007074014c0013b7564bcda06113e1615bcf61b4a36b231122d39996ab4,
  0x51a104cb1200487f8ff9c63d6bdd4eaa10286a88a01506e0f8b91e0624c959089a04a9958e9f05e47753aad28c86549127e4f8ce0bf04100027d382ca276eac979b40c21615bcf61b559194bad75f5bab8d73082c465f508
]
private def chunks0RR_4 : List Nat := [
  0x3b6c2593b0e6382780b0410015918889f4e0b298b8535501066393b7564bcda0610b0ade7b0da240090ff1ff38ccc17ba9d5420541bb1264ac84d3a655a4bc838000ac8c4429ab4a0e9c09dbab25e6d03089f0b0ade7b0da,
  0x40f3d94ba8d5309446009e9e45c9869dc2714edac29a0a947e4621d0a60004f9b4276eaeb23110c24bc2c2b79ec369382ca62e14d5404198e1c0611f03ea8e14e901026719772f55f6bf0b98221ac72903a1704e99074297,
  0x74c14c0009fac8ca430ab7576ec42c0001847c11c29d38c5cc139013ea991870135f8106b231113eb298bcbe55131d3ca1f5ea728edb1c02c50593aee0443a030a4856941e820489c6ca41ea179a45845012f4e847cda3b0,
  0x829d04fa775809c4ce3a62fc0002989f594184208a01847c11c29d20204ce32ee5f60885ea1740e3a14b870000184978414e827d3bac03684edd5d64652c4671cbe5681627b0da51a14e790243b8cc29d9a05354e93899c,
  0x56e11dd8539980afd54cc90e00009786113e090e32a153a0dc0ab25624480ffaf73fcc853285307cbc969195670680849f016e059653170829d13bac0ac8ca58897e1c2310d8cc074caa664a78a734e94797e0004bc309a0,
  0x3544500a83744c838b91e53c0c4992b2113409532b1d3e0bc85ba755a4058801b133289e04bdf4cea20f51e939f1702c00013e6d09dbab0c3590978530e04e46d4f656e11c2c53921a14c0005313eb298bd646221843817e,
  0x443a264ae427281c5e8483693e8c82a4a58281fb88c46ce4a4186f33c1c0001b4ac8c443089f56e11e7dab49f54e5948c457f32572139321416602a4a593f07085325e1053a11f4ee480848243fc7fce31e15eea7550814,
  0x442f4e5027490990edbfa6385080b07028e4cdc5b8d18a160000581847c11c29d38c5cc138135f8bec80af53941844fab7ac8ca4624c008ec467dab4a0a1053b92e6414e55f8533ea9908fa487f4508e831d3b6c700b2ee,
  0x7eec70a114729e05838135266d9a738110469ca43cb0478314000610822808fb8b71a31438000ac8ca43089f56e31023d3957f32588cfb5693002984114047cda13b7573e82c0c23e07d51c29d20204ce32ee5eabed7e173,
  0x83211c000580c35904fab708f4e5948c457f32572139320c467dcc0552c8957ab225eb015a5055494927e0e10a61053a11f276eac0aa0753a04ce30605f85cc1209904409d2418a4a2309772f51607d45e9ca4c876d8732b,
  0xc21048f89f4ef59194b1156e11c708c49f74e6602b457f41664ae42726428705818abec09a2641c8794eaa13540dcb9afa624c94f09eb5ee094c59143c8cbc901092e47f84d32163a994429f05a42dc800167be6c4cc8f0,
  0xac8c455a4e70c21045011f6ea0b59ab710de59da98580000581caf204c7d51c18f53a718b982413299081b0e0720000b1992443c16902238ca7550814354bc00a83741c878e5914624c96041e036e0e4f83194ea0e400053,
  0xa1027d54b175974381c9471e0a614daa4a581842091f4eeca5790263ea8e14e81338c1202d92e5f6bf0b9824132c8103827490991772f564ec385e8e8160728a110365676c380ac266160be16633cf26419672f104c2c000,
  0x10a4016907000014c9dbab25e6d023cf61b4a344fd646233995a508552c5d65d0ea0a0e42c2d25f0088e329d542050d501506e72d8932536e094ed1f065e2dc4d3190b0002b231136811e7b053276eac978da51b3995a505,
  0xc21048f89f552c5d65d0e5301603829d0267182dafb2e62641136240e9212898c7ee8cc2c000276eac978da51a14c3084123e27d3b8155f604d509aa06e5cd7d31264a784f5af704a62c8a1e465e480849721347f98ebdf,
  0x901c0a79470b0a6c3084114047c4fac0530b6c2dcc99a80b965b35456324682920b00009dbab25e369468530c21048f89f0e0a74e317304826524251184fdcfaa640e0002b23110a64edd592f36811e7b0da51b3995a508,
  0x184bb97ab276407d45e8e816099195b0e2841625982e596cd58ba970dea99a9bf86c66f0105110b00014e9c6044bc81217304e264611f54c8c3881816ac8c442993b7564bcda0479ec36946ce6569420a12ee1d004d93d05,
  0x2125c84d31963a994429f05a42dd3a99502c0e4ccd0ea3d021402194f0805813973440e40013b7566d023cf60e051eb23110a64bc6d28d9ccad2845050c21045011f13e9dd4e81338c1217d9730482641120704e920c5251,
  0x3ba7c1690b74ea6c80b19333303e019a03484752a91e4601181d3886e85a81d0000a627c308414ee6d09dbabac8c44978479ec36946ce6569416841c10e03c09105802abec09a0e5426a81bafa624c957b82531645197920,
  0x97cad28386125eb008b4e1562c89549395cd451659b4276eac6d4f656f38d948e15354e9544c776355a7350408247d3b8150c4bec09a0e408865509aa06e0b4b9afa624c94f0af704a62c8a32f240424b909a632c7532885,
  0x2cbb87401364e2c89e29717a278b5c590328c9ac3299c64e01d00025f59030b1113eb002091f0a60e65f1165684e670d07a08ac5912a95cd4501d29d026718240545f6bf0120996bebd4a09ca3b60e40009f0a759188839,
  0x38c5cc13b27044bc8120991847d53230e20605853123596c415b1259ec5082a0b2314c817d84866a2886506c2e4d4c1d217378d7c5dab456f3ea9ca8952931420800072cd43629d38c089790242e609c4c8c23ea99187103,
  0x44265770e817a7f029cd45901615badc6313554c8530014e69d28f0b00001e84098614c0031062eaa14e9c6044bc81217304e264611f54c8c38818165dc3a009b275f858663cd29b48553b30d13c0a4fe0470000e54e813,
  0x206058532cb620ad892cf662eaa4a10545dc3a17e2fb0834255452b0a658663cd29b411d3b13c52e27986a2d0c330e6d8c05ccb7171972a4b4bc9c2c8380aac20800528ec29cb18532184002cb620c5e84aa8a56a742a1c6,
  0x596c415b1259ecc5d549420a8bb8742f55f8bec20a0640e6e1004c59c8aa0b0801a5731e694da9b67f13b2dc5c62e0600e1a745c901272270c3d55a0d42a1b1dd8010000e54e81338c5cc13b27044bc8120991847d53230e,
  0x5e440c0b01364e48c530010a4ad28484866a288651720753154a061a7338d4c8010000e59a86c6a6a74e30b20265ccc53205f8bed03058074adcde0bb0740001ca9d026718b982764e08979024132308faa6461c40c0b0a6,
  0x900001ca9d38c2657702217a04d7e2fb40c5cd2e03a5ea728ed8e804830813aec45924108b0954446c61a5808e00262cdb55010400294a72add4cb1807400165b1056c4967b29d38c5cc13899048308faa6461c5082a022,
  0x53a718b9827132090611f54c8c38a1054044bc881816026bf17daf539476d770e864eadd2c9ab176c616e2129aaeb5643af9a95b52e04140c2f423d25a66a995da8f45139a482894294868fb0952ea4c8d82903f30dac048,
  0xa74e3022132bb87402418404d7e05361285553b0d15614c0029d9c80f4e30225e4090b9827132308faa6461c40c0b0135f8bed7a9ca3b6bb87432713c474fe0d35448148a8124d614c002cb620ada7b1250740058baa9,
  0x9b54bc29a000c2a9c8aa2d41a8543806f4fc9b64b8010000e52723e91122925870000a74e3173048308faa64044265770b095cff09206f0000e54e9c62e6090611f54c80884caee16024c558d718639e5726e24853dfe061,
  0x314c8293a5e63a7c97887a2e0a49d20a80900001ca9d38c5cc13899048308faa6461c04d7e2fb5ea728ed8225dc3a165854620c5ca12b65533d8928010741229cd56a741615da281cb31420ab45505851ba575cd39a63cd2,
  0x72a74e30135f8bec4caf539476cb98241847d5323ab3570010932346e18693ae52af4aa943fc09012000039580ab14e4ea0c20001cbab424c8d4e9c6048308fa8225e4614b98271329918715846f00009afc5f6bd4e50b2,
  0x5e4090b9827132308faa6461c40c0b0135f8bed7a9ca3b6bb8743274ae23c96d2740e274921112aec314f8bd13c27c0003930423ce31734ae2c94907a1ae30c662f10e0e90d01a8330eb04e800072798eaa6a4f827438000,
  0x13e0001ca9d38c089790242e609c4c8c23ea9918710302cbb87401364ebf17d92da4e81d728e344aa7d4948417a35c618cc2d027a031a0350661d60a8000a74e30135f8bec4caf539476c9247e448446938a2000a74e3022,
  0x1452114947e4645a06b8c34d532d64c06a346a0cc1a375908c530a20000e551a9b5cd3a98baca597468540000721214e9c6044265770e8026bf17d89f0de288542a3536b99124ea9ed1f95bae014f4e486bb09c28185ea9f,
  0x3ea9918710302cbb87401364ebf17d8a89ab49d03ae51c68954f8bd13c2898612438e1c03d2f11440001ca9d38c0884caee1d004d7dafc15149d128e35cb35503a9f2e609d93af2048308faa6461c40c0b0bd13cc5c5dd41,
  0x2e6629902ee045250628bd236e74b40b81da3140029d026bed039c6044bc81217304e264611f54c8c38818165f8bd4e52ee1d02c8c532064e2794fb9d4bc5a2278b818a000b195b6522e00029d38c089790242e609c4c8c2,
  0x53a04d7da0738c089790242e609c4c8c23ea9918710302cc9d770ca1da065a904e6d4da00139b17a278698002345d465000026bed039c61645ccc53200445a05c479790378ba8c9000a7409afb40e7197e0995ea728ed8b2,
  0x5241e86b8c35e21c1d21a833068dd60d118a3245239984a34c35116596b058c287464de6438570803240029d38c26577022a3546c6b116000718112f20485cc138991847d53230e20605809b2714c2928d8a40000e4d1998,
  0x58e8c98c0c5000718590132e6629900222d02e1e40a20001214e9c6026bf17d8995ea728ed97316427c5106f4ae23cc14d5a4e324921117485c06289f0000e54e8135f6718b9a579aa81e9398211e2eea08995eabb8138b2,
  0x25b316692a813e002750d359049699d3451e4b40029d38c2657702217a04d7e2fb40c3247451a22c85d4b8d30003258c29d38c0884caee1d004d7da0718a0e84b2bfa344590ba9718a001652cba34324000241845cd86c79,
  0x4e308faa6461c40c0b18a160cac742b997533cb0840594cd2880e625ea7d01a0b4380823daaa1395cd4d3bc55b3d46d92f000aa1684f425e0019321275aebeb6d2da5d4bd740c50000e44f8615581914e4ea192c418b8c5,
  0x46484837c7975a23d2623d4be2588d3afadb5bc70d722664bd60ac663e5844dcc49eaa6897800266a527b2e825f3ba74ab55b13d097800564ab6b9b132660001ca9d026bed03ae838c265770221cabf114a8f0c6bc812173,
  0x75f35693bad40e84a6e0bd26a94c37a255ca38d4f848000a74e3173048308faa64044265770b07fd2c09313500027c240c53fa4be9ad2e528b726a92f0000e44f84818a7f69fb0053a718b98135f6a3e694e19b8b7903a87,
  0x27200009afb9aa81ce30b22e66299002250299dd24062d85a05c43f25e00009afb9aa81ce30b22e6629900224b261129d3574ca0533ba480c5b0b40b887e27c0029d38c0884caee1d004d7e2fb09027c629fd25f4b6b6b0a,
  0x8e4e913527c24829ce38972e44e49d9423b258cb40b878e4bc000392ca1b14e9c62e6090611f54c80884caee160bd409afc5f6e75cd9bd4172a684a3f2c60001c9c62e62ca21c6847e5080011b1d30189d800072754f3463,
  0x10e5e921d0973682cb180053a718590132e6629901d92c658c001c616404cb998a640088b40b878e5980003953a04ce3173314090611f54c80884caee160cacc409f17abee6aa07a4ebf17a9ca3b62c99053525ee98b71a9,
  0x65204d7db0a9aa81cb998a048308faa64160cad801885f8bd4e51db4d49f0920a763671c4b97227658cb71ec81c59911b9d2ea0001ca9d026bee6aa0738c5ccc50241847d532022132bb85832b5f84e57896673a58e21a3f,
  0x1847d5320b080c46c142616b93cc21b3910e32e548cb0000e58529d026718b998a048308faa64044265770b0656c00c4023800bf17daf539476c591757486a607010226d98ba800072a74e30995dc0885ec00adaebdd6a12,
  0x34c6a6070107005f20311b050d706589c672e6c2b8430094240200085a32c6580053a2c9d20f42d9354e30135f8bec4caf539476cb998a640088b40b82cc7208d97c0000e54e9c6132bb8110bd026bf17daf539476cb9824,
  0x160cacc409f17abee6aa07a4e08d792fc5ea728ed9022ea0113527c24829d8d9c712e5c89d9632dc7b207166020e75c0225018d9402000072a744f9c6132bb8110bd026bee6aa07a4e091792fc5ea728ed902164e90cb8f4,
  0x61d4a9fe15813e0015bb1819225c002947baaec064d5614b80219770180015fae4a2810c002947baaed749fd5914be8d2b70180001c848601000629fd6155b5d7bad424ca66e12f53a04ce3173314090611f54c80884caee,
  0x126204ba80011e2009d80017a2788e8001482805200023446c8ece32360014e9c6044bc81217304e264611f54c8c3881816026c9d7aaee17a1a84f43d25e0001ca7c4d48f5262814a72986580038c5cc13899048308faa64,
  0x30063d24245732fb4c298f0000e6224a43bc8f9e418f000308f823853a718111015dd4ae950e32fc001d5a12646308f823853a718b98272027d53230e044bb97a8833b655cac52b2f80001c8c23e0a49c49321eec8c7b800,
  0x4ec9c809f54c8c38112ee5ea20cedb1c02c4ecbf0aa2f8ead0932346eca4d5861070388b90e91da641d227431e59cbec3e31e000f823853a7181c12e6407d4c296d78e640000392743a88e1f0470a74e31733ea0e21516a,
  0x4e404faa6461c089772f510676d8e016026c9c1c12e640bf17d93b7566ad090616468de6aa072f85f8551901c463cb940321041284a3f87a759789bb2db014c780075684991a37a514b172990000308f823853a04ce3173,
  0xd821ccc99e000ce5cd8030060001c8ea2391822096a2fb0a8cc8000730009d11c356185d5a126468de6a8c23e08e14e8135f681ce303825cc80be19080a6f9789703bce905f27432c0001c93a1d4470611f0470a74e3173,
  0x125358da4a44905f5cc9960000e4d5013314718120c23ea990112fb02a265770b0656bd4593208006ac30bab424c8d1bcd540e3a88e1903009452942aa4259d4499e332e6ceb9bd9ee6d0000398006ad22a4e94868800039,
  0x220d2a09b70000e6001ab4e8680159b40000e48e4003569d0d10ab274ead0932346e184c81aa04e04c591c664ebecc50241320880ab201845f1772f51707d5492f11061a93217e0ee5b4edb0e3e4c718e816154658653ed,
  0x5dcbd579168206bc4bf06a02c5b42eb9e6782a80199e0dc59dce36a732020cb0000726d2000ab356185d5a126468de6ab292e6718e91b953aa840a01507e0dce5b1264ac857b8254ca450f22f22e4b488030b1701adcf33c,
  0x6468de6a990354064098b238ccf0c5024006c80be0f733cbc4bf06e2ce5b42eb9c6d4018cf0000726d2001ab4e82ac9d0ea0c2ead0932346f354c81b735409ccb01316471993819466becc50241320898701540ec80be0f7,
  0x4e8688da3ab424184940ab6468ddcf1bb38c0907b8b20265ccc53202f8640cb19e31ef21788ca0ee3dc00039369000559ab0c2ead0932346f3554eaa107ecf008834a826ec000391d46d2000ab73c6ad3a1284fc185d5a12,
  0x46e6ac309280485f14919031ebc43b96d37c09d9397e132308faa6461c0897d8155dcbd4419db638058554051942c195afc1d43dccf23e47e21df6b9b480422848f70000e6001ab4e89b53f1de17c63c000398009b53f1ab,
  0x3ea991870225f6055772f510676d8e016155014651f263a2c195afc9aa8f91f8872f4e6c493ed032cf0018030000e5d5a126468de001ab0c264049240a4f425068920000e4da400156e78dd9c616404cb998a640ead09323,
  0x624c94e5af7316480ff3214ca7c145283a563280008a1481ba228920000e4c84002e06d223c7e37c1dc0003936900055b9e376718590132e6629903ab424c8d1b9ab0c24a01217c524640c7af10ee5b4df02764e5f84c8c2,
  0x4c85f2001ab0c2ead0932346f35503afc652641cec1117b38e6b03d5cb4a82eb6a00e0228e218218fe0cf000073000d58cc0dc280453ab424c8d1b86188a328e30242f8f354914332c001d5a12646a75508143540541b973,
  0x314c819397c8006ac30bab424c8d1bcd540e6edce99e17a3b8d04d6712b94663f85183bccf000073000d586175684991a379aa2e0b443e236fac76943712fb4499bb0000e4e302213204d7d8155dcbd4419db2e6090611f5,
  0x746064b408923a6826b389828db5728930235047396213e224001c60485cc138991847d53230e04404d7d8155dcbd4419db6380599397e1545f80003938c090b9827132308faa6461c08809afb02abb97a8833b6c700b0b2,
  0x760a62a09729ec1702e00075684991d2ba54b944f8000727181217c35647dd5a126468dc5228c8009d0b9827132308faa6461c08809afb02abb97a8833b6c700b190164629901be2dac9c30cd540e174f933763a022413b6,
  0x107797885c9ad49c5e96271a46c2e000073000d5a7423e290e30242e609c4c8c23ea99187022026bec0aaee5ea20cedb1c02c3a19397c0c2ead0932346f3550389f652b95fc2ca620a5c9e2a95502f48ecbc9d25886003d,
  0x32c5cc138241847d53230e5ea20cedb272f935503bcd71a7788daf125458844800072718b9827132090611f54c8c38110135f6055772f510676d9397c8006ac30bab424c8d1bcd540e27cc805d14847d3a089518cdde682e,
  0x4404d7d8155dcbd4419db6380599397c8006ac30bab424c8d1bcd540e658dd94351822477ae57f0224000390485f1d5a126468de001ab0c2bc54907a3760001c9c613204d7d8155dc089d5a129ac2f6001ab0c2c8d1bd27,
  0x37c2248d97c0ba47d3a3eb748064b40fa34061c3bb5c6b5044030770011e202968112000e30b20265ccc532013e6402ebab424c8d1b9ab0b8224b69be33c1b8b3ba36fad040405c0000e42e1c60485cc138991847d53230e,
  0x6468de6aa075f86402e96d37c1e04491b0ef1f655a1842ee668e0ee00efadad0190ee0001c81338c5cc13b270442657d8155dcbd4419db048308faa6461d000d586175684991a379aa81c4fb1c02c170551901646299016d,
  0x4c876d8731c02c1705507732c779e6c4523e170000390485f1d5a126468de001ab0c2bc63812832c0001c89f026718b982764e0904c8c23ea991870225f6055772f510676d8e0160b82a8580b2314c80be400356185d5a12,
  0x7227cc80143545cce5af73164254eaa106e480ff32102ac95892653e02dc0b1ad16a329d5a126468de001ab0c32bdd2187154001e6c4523e1dc0003913f000d58131647197d9730482641101504e308be2ee5eac9cfa883,
  0x4ca7c05b81635ae65c4c0b3c20203ca1970b134c98886746780003913eead0932346f000d58613201714eaa10286a86501506e5cd89325396bdcc59202127f9908b54ca7c05b81635a2a93a1b495878455b8988a1e42e000,
  0x424c8d1b990800678d5248026719cc98a6405b4cb46c3bc67800039356170bec0048a2284f86175684991a379aaca4c817395e7185592836863cdba9d5420517f81507e0dd112fa2f8c4992af7240424129143fccbcb9321,
  0x640308be2ee5ea7d5460b0106990edb0e1645b4df0787482263f4ae1f446d16beda8206408b5c1540001c8380485f1d5a126468de001ab32cbbcef0b20000e0590b552009861014044480e59fe6420e000039356170bebab,
  0x720e1d5a126468dcc84003561704517d154328bf01338c5cc122483145f1beb205185b4a19bb0b80001c8388006ac2e24511427c30bab424c8d1bcd53206788fa7495e2a813a480267182eb275f6bf0c50241320880aa07
]
private def chunks0RR_5 : List Nat := [
  0x40e09cc50c22f8bc9772f564ec80fa985106990edb0e1546ed491f237c24c3d31d4bd3585eb9d1705a0510812362a800039756849918ca38c090611f50b8089791852fc8de001ab0c24e87d14329ee246b8cc186e4855000,
  0xc23e8943a416a0001c822132090612f2470bb97a8833b65ccd50273ea9918701364e5f1d5a126468de001ab0c2a484987a102f208d8b20000e41c05c13f000d586175684991a379aa6406517e0267197d97304826411015,
  0x65246c74c052da0001c03916a2a9d5a126468de001ab0c23b5d227e4da9d0c7bc847c688650000700e6001ab0c2ead0932346f354b99aa026bed038241844b99002216ae745c1681642c8000390702a9d5a126468de001ab,
  0x85c0436a6c60a08637b33c0001c8388006ac30bab424c8d1bd279aa6a809afb40ebf04f9900ba2d4553a48289d07b80345ad941a17e7d03b9ccc0b010855bd8f70000e0553ab424c8d1b9ab2fa921cc97e0002a9d5a12,
  0x664e90171a0331045d299e00e01861d1654486162d4300c0001c0398006ac30bab424c8d1bd279ad354d50135f681d7e02764e27cc805d1543285c4051ee680cc41133ce668b0a423e8610aba56c630c1700754550d628f7,
  0x1ee064b40062fc0b85a9a07489f936ca400600c00039071000d586175684991a379aa81c554059ad045cc99e16a0018223605c0001c0398006ac30bab424c8d1bcd5026bed038aa80a2d44f9900bad7293cd65f82908fa74,
  0x2365d5c497030e6d2200030000e01c8aa0b827e001ab0c2ead0932346f355949902e60904c82235409c6117c5e404c2eb273ea4b91c2fb5f8991902ee5ea81d871f237c3a05808363acaced98e4bd3585e8b21221e0b916d,
  0xc21ac440ca2365d5c497030e6d2200060000e41c05c8006ac30bab424c8d1bcd5652640019c653aa840a1aa02a0fc1bafa624c957b825316450f232f240424b909a0407f83cb1963a214fa2d29ac400cab0b6761ac440ca,
  0x5ee094c591465e4808497213408048b1963a994429f05a42dc0b0066762b4ca8060000e41c1c63540517d2f7316480ff11453aa841b815624c94129e42125c99789a63a21569100616c64c805c122ead0932346eca6001ab,
  0xc7180a1aa5f47817b9140060000185c75684991824044309791f530a018000390702a9d5a126468de001ab0c200c031962e063dd20030000e41c05c8006ac30bab424c8d1bcd53207194eaa10286a80a83f06ebe989325,
  0x2ac9412b2f134c64f20f43045b1e3c3f2360b800003070718d50145f4bdcc59203fc4514eaa106e0558932504a7908497265e2698e8855a440185b194ca7c05b8161e8608b61951705e456bc71bc0180003832017001983,
  0x632c49329f016e058f2148a2b458798c702e1e00003947c93a2105c0000e0e31aa028be97b98b2407f88a29d5420dc0ab1264a094f21092e4cbc4d31d10ab488030b0d62201702e00000c1c1aa028be97b9142e4a7550837,
  0x1e8608b60331722ec4f80007000ce31aa0b43d0c11c75fe24c48800070a755083702ac94d50145f4bdd891142e40959789a632994f827a5014543c80007000c1c9c63540517d2f73164248a17253aa841b81564a0959789a,
  0x65e0d011d4119400150a9d07e0f8208b900000c7a1822d87843b8b50000e0d50145f4bdcc59092285c94eaa106e0559282565e2698cb124ca7c05b816240c7442ad23c83c479d15164000018f43045b0f097d79a2a800003,
  0x7260b92fb292fc0001c1aa028be97b9142e4a755083702ac9412b2f134c64f203f03128d7b11b2f8000170b66525b4000030720e14daa334c65d3f26d72c3dc000031e8608b60fa2e061de70f30006a94eaa106e05592825,
  0x2fc7d9972ec0cac792aa4a9c80f01e0000060e54daa334c65c6b8c36f2614000380060e42d0f33063dc03393536a8cd31976e65f84b3966529a81717e0000e401aa35373d96e294a724355018300000c1c27c0b43cc03373,
  0x864d23023200025e4c955263c00058188afe5e4c9552638000390060e02d0f300c718d50145f4bdcc59092285c94eaa106e0559282565e2698cb124ca7c05b816240c7442ad23fca8d4dae69ecb71718e13623dcc1985,
  0x3540517d2f73164248a17253aa841b81564a0959789a632c49329f016e0589031d10ab482d0615581914e1f61773a864b10172659641a424a8ec2804d7140e8f88410b0134000033045b03e8698986780051ba3469d9c196,
  0x65e2698ca654941daa0d32562ae2814c4a02a3c3b000070018e329d5420dc0ab253540517d2f7624450b902565e2698ca650b43cd2518b2407f8f210963a21569100616b05c387a0eccf0cf0760000e95f8500000e01c9c6,
  0x632c49329f016e0589031d10ab48cb318348641439d16708ed0401c0a13d8ec2b556ce127307609d5042304f98939d448460000e01e00609b35543cf656cad4e89c653a0fc2d0f35420dc0ab253540517d2f7624450b9025,
  0x53a0f00304d9aa0fcd50145f4bdcc59092285c95083702ac9412b2f134c65892653e02dc0b0f43045b0d223b0382d5e68c702e1d800038072c40e329d07801826cd507e6a80a2fa5ee62c849142e4a841b81564a0959789a,
  0x5420dc0ab253540517d2f7624450b902565e2698ca6508c1d8c7a081728ec770aa08c000018383c2018e329d5420dc0ab253540517d2f7624450b902565e2698ca651e8608b6008038c09e68ee1720001c003072118f09c6,
  0x8c000018380720f00304d9aa7194eaa106e055891aa64a094f20145f4bdcc5909240450b932f134c7442ad22007f82d0f43045b1e6be148aa997fce6274a35ec4f63b02a8000ee1541d8000386207194e83c00c1366a83f,
  0x60e0230c900c0f0269c63541687a1825fe245228b51540000183838ca741e00609b3541faa106e055929aa028be97bb122285c812b2f134c653285a1e8609880461767843b3384760218120831e140551435fe245228b5,
  0x1a0305d60760000e00183900c0f02685a1e67194eaa106e055891aa64a094f20145f4bdcc5909240450b932f134c7442ad2200c65329f03fc3d0c116c08c325651e80ec2a89414379af85229b03f29a93e28a1f01e423000,
  0x4d49f1452831f02c8590000706a80a2fa5ee450b929d5420dc0ab2504acbc4d3193c848c90d1b1540000183808c0181e04d38c6a82d0f43041d88f9435fe24522cac0ec0001c80308c0f0e31aa34c3d0cb98213ebf94617d,
  0x7580f0000030701d85d84638ca741e00609b3541f814354be97b9142e4a841b81564a095979a63042a8594ac11a5fc0e33a2da0b9be32950e2c8000380060e54eaa106e055929aa028be97bb122285c812b2f134c65329f0,
  0x5c0000187638c6a94eaa106e0559282565e3d0c109f5fca30bf8461640001c803546a6e750760000e4019a632e34060bac08c0001c80338c6a94eaa106e0559282565e6987a1973040f0230761762c84fafe5185fc680c1,
  0x64a0959789a632c49329f016e0589031d10ab48f218200d2b13527c02e3e28d8f100c0001c80338c2ec590aa53a1da6503f00c6a95083702ac9412b2f34c65cbf81c6740b93527c854018000030ed328d316d05cdf194a87,
  0x5f4bdcc59203fc4514eaa106e0558932504a7908497265e2698e8855a440185b194ca7c05b8163045b05d8b21540183908d88a9a93e0bc1f06900300007000c1c9c61762c8550763540517d2f73164248a17253aa841b815,
  0x58a6b68a81700000c1c1c63541687a1820ec01830817038914beaff08c50d4600600000c1c05a00c1843b1c6354608cd11f2872b04881c00000c1c05a00c1843b1c63546084f8a011450e5609102e0001c003072718d5014,
  0x10ab488003c644c5c030c95947a16381c02e6c1f091f2871ac488060000e01e3176440196385a30a5f80e0000700f18bb2200cb1d659c63540517d2f73164248a17253aa841b81564a0959789a632c49329f016e05a93d2c,
  0x29247d7887a3bc71e3601c00000c03022132090612f2470bb8581733ea9907a1822d894064aca7f05248faf19561e8e381700000c1c0f42d87182d29d542050d501506ebe9893255ee094c59143c8cbc901092e4268ff31d,
  0x7001811099048309792385dcbd4419db2e66a89732002609d939822d84a0aed413c51c22b031122000018061e85b178a920f40f0000031e81194602e00000c030f43045b00e2ef06659c2328c0380000183800c0907a16c,
  0x5ea20ced97335409cfaa6461c05c0e0912985368d81700000c1c0170382ec03024044bc8b99aa04e264611f54c8c3881816470bd57712e6403d0c116c5de5a4171160e61d028ac67f0d8d268915e2ff0f12eba8224400003,
  0x16a0001c80334c65d3527c8542c80000300c5b07a2ef3040ccb384651827c0000307001811099048309792385dcbd4419db2e66a8139f54c8c387a16c2985368d91f286bc41e1de14f1b04880000c0884c824184bc91c2ee,
  0x16aa49788c13c55069200b9244748daa22cd03d06cf097415c028286e405c000030705b0c104400c5ccd50135f735503824044bc8138991847d53230e2060591c2ee5ea20ced8e825cc817e3272511c0f154122a5895111d,
  0x192b29fc0f223e2ca558170000e01c80302e018b99aa026bee6aa0704809c4c8c23ea99187327044bc91c2ee5ea20ced8ac2060587412e640bf07a1973045b048aef13e2ecb49bc05c2908b0730e8145fc31d6c693c59044,
  0x2ba524af4e06180b80e2ef5182ec5216916405c0003907000d3e26a00c5ccd50241844b9901f534c3d0cb9822d894064bcd76077a9aa8285b1c8b79a91c20b80000300c0884c824184bc91c2ee1605ccfaa641e86080ba50,
  0xe0018a700c5ccd50241844b9900f42d8bbc4fa8c176290b48b20380000183800c5ccd50135f735503824044bc8138991847d53230e2060591c2ee5ea20ced8e825cc817e3271e85b00ba255ca38d9129f0782f48e928,
  0x94a3bc0f916172000018384f8018b99aa048308971f54c80884caf2470bb85832b640608b601c2862ed8c2874640b85917f2d3132351cc12200011099048309792385dcbd4419db2e66a8139f54c8c3809b272464868d82e,
  0x2e66a8120c225c7d532022132bc91c2ee160cad900f43045b0bf96979a2f0000030700e53e26a620018b99aa026bed03824044bc8138991847d53230e206058972385dc2c195b2734c65ca18bb6300b9438b272c5fd1fab5,
  0x3ea9918710302c8e1770e8026c9cd319752e4f08e8b62d6eb0788000060e01c8bc00c0884c824184bc91c2ee5ea20ced97335409cfaa6461c4b99001364e6987a1973045b1e6be87e26f08d88c2785add60c700000c1c006,
  0x7229d3e26a620018b99aa026bed03824044bc8138991847d53230e2060591c2ee5ea20cedb2734c3d0cb8bb630a1d1939647ead45e0b214831c0e8f142ed7c02c7623a46dc68c700000c1c8060480897917335409c4c8c2,
  0x5f735503824044bc8138991847d53230e2060591c2ee1d0bd5938f43045b05383c2744a0a789117231d2403379afe0b39bf52e2f48e962a823c594ce31805c89c1102cd0184880000c5ccd50135f681d190f11e200001838,
  0x2e66a8120c225cc80b60f108c6f01e13a25053e381e93acf5c638000060e00317335404d7dcd540e090112f204e264611f54c8c3881816470bb9938f43045b04f833490f35fc1de1df1c13a0b900000c1c8f300c5ccd5013,
  0x1e85b178c70250524000390073540317346465cf49d62200f0609492382f92f93b84656c8800007200c0317335404d7da071e865cc116c7aed4c980052ccf49cd8692920001c9d63d24e8a7bd7220000018380722f26a806,
  0x5e409c4c8c23ea9918710302c8e1772f510676c973205f8c9cd30f41722ed8c0bc18e2908b0512206f0398743c4c25fc31da824748da5f11c59a054e773c8745c8000060e26aa87292018b646c2201427b11000000c1c006,
  0x35409c4c8c23ea9918710302c8e1770135f6c9e8d1161de4400003800c090112f22e66a8138991847d53230e206058973204707785db182d26f07881f22c31c00038006244a496c304110798062e66a809afb9aa81c12022,
  0x29231c03173354608b615d2862481e0462da0000183850ec400317335404d7da0704808979027132308faa6461c40c0b2385dcbd4419db5f8c9cb60bb05d1b08801f0a03c477cf6218ad65d4e79cca24ae80004808979173,
  0x70018b98f43045b08f8778d89204880000735403173354608b6017620c5d542e51225245c8c72fc5b58c1431240f02301700000c031733540906112e3ea990110995e48e1770b0656608b60ee1760b8bfc452fc00001cd5,
  0x7200c1c31b1c29f1350062e66a809afb40e0906112e3ea990110995e48e1770b0656698cb9822d82ec17545164a1d1917f33f132169cc5051aa9d1105702e400003070018b617e1220ba360c9620c5d8c2a82ba24400003,
  0x5cac314f91d2920000183800c0884c824184bc91c2ee5ea20ced97335409cfaa6461c04d938f42d8bc63812c18e0001c0062e66a8120c225cc805c8bb05c5a4590b20003b88f8b2172000488b91220005c8ee23e2c85c800,
  0x491470ce94c218475848910002ec8f824044bc8b99aa04e264611f54c8c3881816470bb97a8833b63a009afc5f6c9c779bfa38b24ceb0923a57400024044bc8b99aa04e264611f54c8c3881816470bb8740135f8bed93a25,
  0x37eb28f18f152f4fd930bd3f657a6e31d524ff04c0b200000c1c017600018b99aa026bee6aa0704808979027132308faa6461c40c0b2385dcbd4419db1603a0973205f8c9cc116c1222c8639e21763b88f89208c524aecab,
  0x4909405db18178849d6bafada5b68d11642e3c45e0001c2c0160ab8a605b40000307005c63891600018b99aa026bee6aa07044264120c25e48e1772f51063a0139f54c8c38973201e8608b61e217627c19967490118a4bf8,
  0x5bd212972622fc0001c803070018b99aa026bed03822132090612f2470bb8742f534c65cdfaca0e6a5d8831717aaa25d16072ca1d94d459c6ec5d82b9a065800000300c5ccd50135f6090610225e48e0fa8f43045b177bcd,
  0x7f09205dd1a2da05c000380073540b8911782c853b1b600018b99aa026bed03824044bc8138991847d53230e2060591c2ee5ea20c7412e640bf1938f43045b112ae5644a7d3195e23abc4e39713887ec3f8b180cc7696968,
  0x3ea9918701364e4b0b116000000c03024044bc8b99aa04e264611f54c8c3881816470bb97a8833b604d938f423a46dc68b20002ee8d16d1220001c8039aa018b98241847d5320991e86080b8911782c98da6a4f8070b017e,
  0x3885814907e15e5ca0317e2cc2f000038006c000bd2700c5ccd50135f7355038241844b9900221e8608b60a7164581789c72e27103f0af80c5c8bf1663200006f0e96525f800022132090612f2470bb97a8833b65ccd5027,
  0x1783b8b618200c5ccd50b9124119800241844b9900c73885c40bd27026bee6aa070443d0b02920fc2bcb94062fc598230000060e180017a4e018b99aa026bee6aa07048308973200443d0c116c1780ccb399008c31c59171,
  0xe00183960005e938062e66a809afb9aa81c120225e409c4c8c23ea9918710302c8e1772f510676c7412e640bf1938f432e608b60bc1dc47c5c8c71245c4e204623a46cce96698ee79d289c1903e273a6108c0001c003,
  0x184089792385dc699438c71c26b15c539a74a5072b8c6fc35c638000060e0d48f334ca1d4c8a974ce693f0c700000cd48f33045b1408a9088e30548000709992fb9a17800001b0008c2ee8d0915835b531baf64ceb509091,
  0x2f4b293cd500c5ccd5027132090611f54c8c38d30f432e5b05dd1a18ec60a68c9038bbe8b2c516a0f0680c11906a46c3ae0380001c80300c264120c2044bc91c2ee34c65c709ac570eba9cd3a1ca320000031e60184c824,
  0x1ae30dd70b200000c0e09102f49c0317335404d7dcd540e2d46c0c60784a0a19621640f0000390066a40e0911e6698cb8b575c3406b83c71850d5b89f16a00001839352070488f318230c1e38c286adc4f8b50000e401891,
  0xc1c9a632e9f936c2d18c000018381e6018120225e45ccd5027132308faa6461c40c0b01364e6994d2a0652a1c5a8ae74ce693f0b5000e31bf0d716a000018391e60184c824184089792385dc698cbd39a74a5072b8c,
  0x2e66a809afc3045b04fd1c172674490c80000e003099048308112f2470bb80b83c1c34b26a8913582c96e8b59b42f664ab80383ccb99aa026bed038273ea9918710302cbd4419db1d0bf1938cf15c319d32bf13f470ce8c7,
  0x3543d0c116c1240cc5c83c00000c1c817a58018b99aa026bee6aa07132090610225e48e1771a632e2447981c078384d60b25ba2d664cda5702f4638c857ee306b8c375c0700000300c0884c824184bc91c2ee5ea20ced8e8,
  0x1847d53230e64e5b05d83c12227c918b92bb1b0488000060f02301c02f49c0317335404d7dcd540e090112f204e264611f54c8c3881816470bb8743271e8608b624859685c77a974e848c8ebcd2c47797889100000c03173,
  0x44265792385dc2c195b20026bf17d9822d82ee8d9165928618c13c4643c4b497f89831800003122ae070d325822a6b6a6375ec99d6a12172000018383523cc548c674c2a4000030700700317335404d7dcd540e09c4c824,
  0x630a5c4f91d242c240e00008c05e964d51722a4548000060726ab0008c2ec6316d5835b531baf64ceb5090460002a4708b23582a40001c02f4b26a8b918c118548e1358b745acc91720000183800c5ccd50241844b8faa64,
  0x8c00070cc99a8ae1768bba5e1840e0009aa05e96046152a500e0e1a726b16e8b59922455c0170002a40e01700c5ccd50135f735503824044bc8138991847d53230e2060591c2ee5ea20ced8e85f8c9d4c897a2cb246b218,
  0x57e018120c2044bc91c16caa4adc4b8c91a746a8d916424c418b95075a1049e3af2804dc9f09f00005c0e29912e118feb260380001caac5393a823000540ba80b8e1038b74230910c34686301c0007f697891000ae15fd13,
  0x32e8b29992d450a3e0dc3a41a2c800003072698cb8d7186de454800a7355c48858528184234db2683258831755027c0003902e018120c2044bc91c2ea0393295f89f122185560c91a7315883179b6aa00e0000060e40e4ca,
  0x1847d53230e2068e1770e8026bf17dab712e32509299620c5dd6bafada3cd5629c0828185e8d3590004548b2844a89142eca6625c000390060181217335409c4c8c23ea9918701364e089792385dcbd4419db15840d7e2fb,
  0x5d04547f35743a7160c8120000e4b9a3f3fac99191aa026bed03822132090612f2470bb8740275448b106012a7e8155984090225c0001703827c4bcca08ca64feb260380000183902e0704f9a900c090112f22e66a813899,
  0x5d02bc7f30d1b297dbf39a15c27c0003807200c0e4f600c5ccd50170c87f59321275aebeb68e112355c30027132090611f54c8c38ad322044bc8d7300026c9d1c2ee5ea20ced8ac25cc817e2fb34c65d1620c024712968c5,
  0x2060591c2ee64e6984f8e7a814b858ae161b3492fa6773427c000390060e00b81c0c87f593287024018b99aa026bed03a1275aebeb6891aaec88112f235c090138991847d53230e64e8e1772f510676c5610302c69a968c5,
  0x1847d53230e2060591c2ee1d0bd409afb64e698cb9822d881d43a3202427d5106a23a2da1fb7e5162b84f8000060e41c017038190feb2650e0480317335404d7da076440897921275aebeb689135c090138991847d53230e,
  0x5c40884c824184bc91c2ee1d0a88a72caa28b956fd15a5aaf073d2e16a0015c0ff1762c8004c99a8b205780099555d71308297325658a900000c1c817038190feb26424eb5d7d6d12355d91006044bc8d70242e66a813899
]
private def chunks0RR_6 : List Nat := [
  0x75aebeb68e112355c5923f16a86d062149102a40000307205c0e0643fac99093ad75f5b470891aae27e650b26440184c824184089792385dc5ccd50135f8bee7b0121522f46983c16a81809000006c99093ad75f5b6abb22,
  0x7205c0e0643fac99093ad75f5b448d571c2c897109f9942bd4d0060245ccd50135f8bed84206132090610225e48e1770bd16434c1e24815330e6c9ae60009cd319730486d0a20a833239108b500000c1c9734a27f593212,
  0xc0884c824184bc91c2ee1d05ccd50135f8bec0b81c0c8c00feb2264c849d6bafada38448d575c427e650af5342c8093081a68185e83c4902a6618b55442e556ad99d204800099048308112f2470bbaa053f1ce2e400003,
  0x54738662ab10380001c0062e66a8120c225cc805c01201860c4c8225e48e1773299c83785e95302e00001839546a6e7b2dcaac3843b1836014bd3197701872492d2d53539261aad9d2b4d6c5219e8a25578520180001c803,
  0x2edcca18de2e8fac0b8000060e551a9b9ecb72ab07630739262961596b1e7081c58b3d267ad7a4343d4981c00000c1c81201861479aa35373d96e0e13060184c824184089792385dc2f42c373392a680b81700000c1c983,
  0x35409c4c8c23ea9918710302c8e1770e8026bf17db2732eec54d3e4450aee9d192a2839400aa78368341e0000060e40900c30a3cd51a9b9ecb703b18300c264120c2044bc91c2ee2e63d0c10bd0b0724928c41a6ca430a48,
  0x38c89732e713eec54d03c4514e98d0e5a4aa9d1600600000c1c81202e071912e7306a8e6287699336965aa862027c000030720e00918302f3840e3225ceb9951cc59c8030c28f71e6a6e7b2dcaac3843b00604808979173,
  0x5273d4008150ca1897d8135426a81b9735f4c49929f65ee095c518b228cbcfc1202125c84d32163a99442ad236a6c92a8120000e4018062e60904c82235430979013470bed770e8024a8d4d9839ecb7070d560186140bce4,
  0x596c61093ad75e05c322bf0b0b714e3175273d4008155f604d509aa06e5cd8932509a0c8ca98d5a4bc8190002db5b40b8000060e41c2cb620b218baa8a4cac55a0ff9c936d51a9b0182a27b12517549571852a734e96a521,
  0x1fe2ed65b18424eb5d78170c8afc2c310568a71642f204c7d51c29d00204ce305425d4057dafc2e60904cabb45081813a5c4b2991772f5920c38740b017a20d0a20d206cad4b9db9160580f941034d7c0d0000060e47f8bb,
  0xa0afd4e2ac62ec41542b40a404973aa90834b27aa8959b4840900007200d65b105683fc5db18424eb5d78170c81498baa80a0afd4e2ac591498092890b14856e0329860696902238c1354eaa132a0541bb1202400001839,
  0x3b62f4742594b804d7dafc40c1518829c9f4a24292a6590aa67ad0251f4cd6222c9200410895852e2900f91308ed8c8e0ea0ac89db2010000b48111c609aa755099502a0dd8901a00000c1cacb1fe2ed8c21275aebc0b864,
  0x5dcbd593b0e1d02f4419db02000692d025d88b15149015639d86d2623655d11a6891e048000030720e165b171fe2ed8c21275aebc0b8640a0ab262abf0b0b700d2f204c8e14e9c60485cc138993ea9918710302cbb97a883,
  0x65e48084972134c658ea6510ab48cb19504c00030ab7aac2440d00007200d642cb1fec418b8bb630849d6baf02eab03229c57e140094c59f416144adc0a4a980d2f204c7d51c29d0267197dafc2e60904ca0604e9712ca64,
  0x7e67552dc550780001c0033fac986f15b0b45ccd5027132090611f54c8c39093ad75f5b42c0912b4089792385dc2f4064f6a06a1d28a8f4c08be969475acfec1900007034c0aafb026a84d503707cbe9893255ee094c5914,
  0x35404d7d9fda7e2e5162a208e000330e640a104000380060e4130610b45cd1f9fd64c378ba15b35409c4c8241847d53230e424eb5d7d6d0b0244ad3225c4089792385dc2f409afb5f88192400c50e94454a2f3da1b8a3bc5,
  0x825c8ae3270cc81458b26424eb5d7d6d0b02457a8831604b9903222b6379a91713887ec3fb0d63a31696a5f4d80c84c2df47e1be1aa4c4b69aa530560000181c0036cee445384d0000e02d022132090612f2470bb874173,
  0x4e264120c23ea9918715a25c089792385dc2c195af5106c81803576a470ce71f72df03a96b1d31039e3fd2e4c01880003800c00c1cb000b45ccd50135f6bf103022132090612f2470bb85e84704e7d53230e3fa3a081816,
  0x3894b5abb5239c1880003800c00c2d17335404c13b27048089790991847d53230e20605858b26424eb5d7d6d470bb97a88325cc819100c600188b89fb0ff051b6b1d18b4b4058985bf4b037a5e0c40001c05a2e66a870860,
  0xcc81458b26424eb5d7d6d0b09200601a0c413586a874293d91fab3419224328000060e02d173354198feb26424eb5d7d6d1c218013899048308faa6461c244ad0225e48e1772f510676c97320026bed93b002369b03122c,
  0x640c9d8001a082814b90b12b8194ad8de312159a91c43f61fd86b1da5a97d36032366e681e03200000c1c03902409830b000b45ccd50135f6bf103022132090612f2470bb85e84704e7d53230e3fa3a0818160825c8ae327,
  0x17b5b4708910b0310ad0320800a66c84d2b637917b2c28e4c8ea9e63def68190000060e0090260c2168b99aa026bed7e206044264120c25e48e1770bd08e198139f54c8c38818163fac99093ad75f5b42c0915ea20c7412e,
  0x1d0bd4973205f8c9d8004712e199568411633a4b930d5a636cae22c38882a908c5a5ad5e3b21d3861f04e3bc0780001c039006048130610b4030fe9730482641132635409c612f242404d939f525c8e1d6a64640bb9d7b0e,
  0x3b64b9903276000f0350b617e5ad470f028e4c1da1653aa764dd3d47404b08730d0780001c003072168b99fd64c849d6bafada246ab2879ec8fcd50135f681d190e1aae18013899048308faa6461c568112f22060591c2ee,
  0x47e0f08e91b4be9b0238970cc104b915c0c456cc4b52734764b7986886f2c8e04d0000e0018390b45ccfeb26424eb5d7d6d12355943cf647e6a809afb40e8c820027132090611f54c8c3aab95a044bc881816470bb97a883,
  0xe40903209a19030934192a801d03200000c1c039600168061fd2e60904c822644c98d5027184bc90901364e7d49723875abed323205dcbd5d7b0e1d02c041d6d206caced8e112205aab5572b4a69844c150e10103cf6,
  0x5dcbd4419db1d0c9d800320243268d51b22cc41622172784d95aab62834fe96a970d93a57411d16c2fdca2d3a400f0a94f71ba194000390060c8090640c2be464b1062eaa02b2a09c936dd8adc0ac0000183aa7336d6e056,
  0x3b63a193b1056aad9541419dd4546b2172784d877a970d8594ea91f16c2fdca13d0cc000018380721582d1733fac99093ad75f5b448d56018c8aabb0850f3d91f9aa026bed03827132090611f54c8c38ad0225e440c0b238,
  0xac168061fd2e60904cb2264c6a8138c24247d5d6a6475ec3ab6891aad55d7115a610a1e7b0650ccb2a8a2e55bf4566952d578e0e9005600000c1c97347e6a809afb40e090112f204e264611f54c8c3881816470bb97a883,
  0x4c1842d1733547f59321275aebeb68e10b018013899048308faa6461c244ad3225c4c0009afb5f8818112f2470bb85e8470c640c0b0e8490068192870813d820a3f0ccaccb92ca9645728a2b06ccb7c3280007000c19012,
  0xb0311710650ccc41542b4a2a1f274cee5b235a7b14e0240015b2ad9861f0000380067f59321275aebeb68910b40884c824184bc91c2ee1d05ccd50135f6c89655145cab7e8ad2d5788b2972a21ce198000030700e409056,
  0x12355eab0e15ea20ced92e160cad1fb2064e8c81e11b4be9b03115b312d49cd1d92de61a21bc5238068000030700481905604c1840d3000b47f4b982413208991326354309792120268e1d6afb5f8bb9d7a0617b5b423891,
  0x9dd3a42d17335404d7da0760011d69d210353dc1301a0003756d02600000c1c03902411980076994168b99aa026bed0384704e264120c23ea991871fd044bc91c2ee1d040c0b0400825c8ae06364ca1e75097424eb5d7d6d,
  0x48308faa6461c7f59321275aebeb6891aae56aab0225e440c0b2385dcbd4419db0ed32943cea47e8c99131056aada7701a17a1a85b0bf09aa3954141261459e28d63aa5440d0000700483b4ca08c7f5932879d4c415aab6,
  0x3fac99093ad75f5b470891aaea682d024044bc8b99aa04e264611f54c8c38818160ed32809afb40e8e1772879d4c9d5b2b362611c1e11d0640003b2c957545a8852d9e4b856a52e04c0001c0030720482305a2e66a813899,
  0x6a9058751083133121ca890340000181208c7f59321275aebeb68e112355d4d01a57a5b58f81200000c090463fac99093ad75f5b448d57644b883b4ca50f3a80d032078ac296adf5754500d00004d3b81e00007000c09046,
  0x187f4b98241320899132635409c612f242404cfa92e470eb57dafc4c8c81772f575ec3841d6dade05c819db1c2246b90bb20555d7115a1fe1815ecd499544d8831f464a1d03d739d543556a3f56ab4e40cf837401504919,
  0xa602457101000000c0d01202132464ac70c2c899321275aebeb6891aaeb880d0000200498831731e068000390240683229c08cafc57acb07404188317550ad173aa9a5936c294f5512b36908100000e0018060720498005a,
  0xa58b180932953463e71a9e9e94b96c2d051f43e96ac95ab4380d0000074bd31ac66001da6521250eeb6753afadf5c899ce95a33d1542b59df3b96481200000c090109932f00d076994118feb2264c84943bad9d4ebd59d6d,
  0xed3294f4f49b949d6c2d09d343d56ac9a014383028d5ab3a8258322e4565b329451f4d4190000700401c8030b45ccd506004808979027132308faa6461c40c0b2385dc3a1800e41cc8a9490c1064001710761c34bd6ea63,
  0x9d2a62752b59dcb268b4ef5500c8000036001da6501aadaebdd6a12652c9931ac606463d54aa05353a54c2d3a3a068000380060400d56d75eeb5093264c6b198005a2e66a83182404e264611f54c8c38af2e22b008979238,
  0x48308faa6461cc003b4ca4c657831ac6992a80190415cb4516483c9e8b616850f078000b99aa04e264120c23ea9918715a5c20f29d86007800008076a4f45962841000090610225e48e04cac3574d981e00058c1da652b2,
  0x99209a8a2e55bf49e968e745aa888e8bf2c0a540d00007000d9321275aebeb6d2f0ed3294385a044264120c25e48e1770e82e66a809afb40ebf16482657545a96ae1a5c39d5722d974a885e8260000e00d05a2e66a813899,
  0x5e48e1772f51064b99007511ebc5fe1fb4c4c741e000006c99093ad75f5b697d5704c0001c003020168120225e45ccd5027132308faa6461c40c0b2385dc3a03b4ca026bed03afc64e0681e326424eb5d7d6da5f558ad2bd,
  0x184bc91c2ee5ea20ced9572e66a8318273ea9918715e20605897320026c9c1e292162398b913808cd48e9b1d4c49783783c0000401c0060065c4fdba463a32d313fc08c0001c003020090b99aa04e264611f54c8c38af022,
  0x400800038072018018100b4264120c2044bc91c2eeadaebdd6a129b82f59497335409cfaa6461c40c0b12e160cad9001364ec00588e626a5c8c41387489a93e0a7196a04021633887b1788040000e0080035ca0884c824,
  0xc06aabd6d75eeb50932904c10570ae50b40884c824184bc91c2ee5ea20ced9574c6b198017335418c139f54c8c38af0e80ed32809afb40ec9e8a4c9586ae8200326ca0f29acdc4b22f4021c7524cd0478c1236a58fd089,
  0x24c0f00001000c0e0b99aa0c6090138991847d53230e2bc0897910302c8e009b270ecd941885da26011490b174868dbeb9914801000038006040b99aa048308973203ea9904c87511ebc5fe1e249a1dc020000700401c803,
  0x652008022eba6b3712c8bd078a483a88f5e25c4e239e2f02e0b3080236008000100700181c8030480897917335409c4c8c23ea9918710302c4b91c2ee160cad7a81364e2c43faf13d80f0c43a44d49f140939078001e7c48,
  0x160cac13b0e026bed03b2064eca66e0bd73c5e05c16610046c230000700400181a04c1057285a044264120c25e48e1772f510676cab97335409cfaa6461c98caf12e160cac3b4ca026bed03b2064ec02abae1adaebdd6a12,
  0xfe0f178a53484964f63f85e64fc0900007000c0805a2e66a8120c225cc8180076994a483aaf12e27102304600000c0d026082848093adadaebc0900007000c478750b40884c824184bc91c2ee5ea20ced9733544b8faa64,
  0x5e48e1772f510676c0d0264c6105631575ca00809004a29325648329e8b616850f0040001c0030200080d026082b942d022132090612f2470bb97a8833b655d31ac62e66a8139f54c8c38af3000ecbad61d140253702c046,
  0x200183b0a702450c771c76fa33009000070018018100ece64d00ee2fae917f0ab25023d4903200000c080060ec29d460cc38ee247d012000018018380205ccd50761489d1463a40ea5c2380040000e18005a048264110c2,
  0x784c8a38764e8281d21a06fa34060b920240001c0060060403b0120780c93a0a0008e91461c61f461c479aa5fe0100000607000c080120ec0c9cc9aa34059ce33a48d82ac940755240c8000060701d87711f7320f000003,
  0x8c04ce318a2e611c000380286a88a2fa5ee118000060060e0478750ece663644538c5fd4eaa1354cbc0a83704ac9419000070040030030ec00802124024e64d017d2cee9055b890ea23e228020000401c00607200c02124,
  0x3aa799eb85200000c3b2ef5181d426800a3546d6484b000018018380ece64099c62e60901118a184bc9901f51e45a4c0c6c3cc90528c6a5984882380000c00c1c07673223c1916908e5fe561aa026718c532006400183b16,
  0xa4a75508143541180a8372e6be8b91e53c0c4992af71341318c90916e994f80520000181c01007200c010bb0966900b07602671823afb6280904c82205c9f453015640bb97a96910676c2694726455e93d164ece90b8470,
  0x640181779bc0c23c1be3407440282900000c00c1c8766fa3046833650ae48050ea776cf5bc0050c20000183928e4c9c90600000e14eaa10286a82301506ebe8b91e0624c957b89a632995401f00ac0001c0020962ecd2016,
  0x4c80553e26a0ed32946a516c52aa7300a49f25d07a109e019000038072040019732489f1350761e053dcc42a38e944bd1650f5109789e60c4000030390060e00104b1761d8293990ac04ce30511485cc1737d3143403a8c1,
  0x8c0188000380060401c8a70ec490e30240965cc138991847d53230e29aa3052022026bec0aaee5ea20c5818a640bf05d8514f89a8b49bc3ce1cd8e8620c93a9cc23f2d4602211653aa75a03af141e0149d35f0c40001c803,
  0x14e1894eaa10286a82305602a0dd0b1735f45c8f29e0624c957b89a098c6484a653e02dd41816a4f458d237d1ea3ac46afe5fe5202900007200c539244f89a82587638c5cc1209904e308faa6461c535460a40c4bbcea9e6,
  0x3487287d1053104e4196803400003024044bc8b99aa04e264611f54c8c3881816470bb8740135f681d7ab2753f0443511d2d10f80d0000042ec25852600069608264c60080003800c0e40181000412c5d8760a49a93e124,
  0x4f89a8013224c6b18258760dc069779d53cd1800d00002000c1c00264498d6304b0dc2298005a0480897917335409c4c8c23ea9918710302c5783b04738e398b90a74f88e1772f510676e650135f681d7e0411dc41ca6042,
  0x96c002081a23e280291322484458611d236a7dc58c10340001c0030205ccd50241844b9900765181343a9e25e214800038006018013224c6b182585a2e66a83b04724829c0d37d5183b80d0000700e40185a2e66a823924,
  0x64ec00208525181d4478e35e2fe0fda4f63a190000390063a099124222c308e91b53ee2c608520000e01c8030b4090112f22e66a8138991847d53230e2060591c2ee5ea20ced80264498caf0e80ed32809afb40ebf193ac6,
  0x5ea20ced81aa38530320a41141b8329e68d8bbc9201a0000e0b9a414a31a9661220ca0001c00302016811099048309792385dcbd4419db035470a62c92e66a8139f54c8c3881816004c893195e0ed32809afb40e4b9902fc,
  0x2e4794f031264abdc4d04c04ac649010946ac75328853e091d690b732a3780b0ad0240001c01000c00c3b004024491cc9a02fa59dd20ab7121d447c450080001c003004c883b05a4c65cc12099044b18d50c25e412d1c2ee,
  0x680e88050020000181c012034010258bb0ece64239a453aa840a1aa08c0580a8372e6be8b91e53c0c4992af71341318c9094ca2dcf801200000c1c006034010013220821da651240c4a75508143541180a83f06e0c0b9afa,
  0x47a2749d14f7e204800003070040538758e0028000380061da650026441040d00417612c0905614804ce30515f6bf0b98241320881701540e09cc50c25dcbd593b203ea20d321db61cc700b05209aa30b49bc1a01847837c,
  0x470bb97a8833b604d9391d236e342080000c040b99aa026bee6aa0704808979027132308faa6461c40c0b2385dcbd4419db5f8c9c010c94902808faca4e8778053a3024fe1129c2a4ebc4b111d236e340d00002000c1ca4c,
  0x7385f82680000cc998295b0d2e9c258000700418017335404d7dcd540e0884c824184bc91c2ee5ea20c139f54c8c38973205f858aa05272bc57112b222e4fe04125e63a11c00024044bc8b99aa04e264611f54c8c3881816,
  0x258bc43aa921722c4268000060401c0066005ccd50135f735503824044bc8138991847d53230e206058972385dc2c195af5014e8c208475e2a48e10b91ccfe0319720e0e90c404d17a1aa20232032ca671b5227011c0038d,
  0xc01840000602004d7dcd540e3a17e3a322349e9627601731e8a8bd2b0e710196808120c2b00007000c081733540906112e6406f0112f204e264faa6461c40c0b2385dcbd4419db026c9c010c94902808faca034c00f1047,
  0x248e90314703aa799eb8640005c0b8b000c40000180607004011099048309792385dcbd4419db2e66a8139f54c8c3897320026bf0010c94902808facb3781349206174615888ba4a586fa381702e2c002680007200c680c1,
  0xca7093527c746021a08319921003e46647ef247509100b00e3b168122001c136817024400002594b2d46a98a1c1f000003072798eaa4c47b1443300000c81dfc089384194000060700401c8032e66a8120c225cc80a3932,
  0x35404d7dcd540e09c4c8241847d53230e4902816500a08224578bcd2c404aa0d4008e84caf30d12e000018060700e4010c923e2802097335404d7da07132090610225e48e17a92e6407d53202764e921652cb3aa798333f8,
  0x480897917335409c4c8c23ea9918710302c04d938b916225c000380060400304d2e66a809afb9aa81c120c225cc80010c914047c320970c4e9053841122e243d3003881fa031722fc2e1e907e000040010c923e13432173,
  0x5dcbd4419db3ea9918707e0043253a12c12e71d802fb9aa81c818164902808facb524158042136822604f88977047453000044264120c25e48e1772f510676cb99aa026bf08880ba5827c000030724c8a3a4c47afc44c000,
  0x3889da63d1517a389cf1722cc5f83f00002000c11099048309792385dcbd4419db2e66a8139f54c8c3809b27004325240a023e1343f27425825ce38a611e1843b87509a0000181000c5ccd501304ec9c1109904830979238,
  0xc08075044264120c25e48e1772f510676c052f1254298000030200e003099048308112f2470bb8b99f54c80086491f140185242ca11efe071d2ca4e1d5e68a735404d7dcd540e09d8710302c4b9902cb3bc189803a4
]
private def chunks0RR_7 : List Nat := [
  0x8f25adf5b8d4c48f45e92f9b85945b1897582a00027412e298000030200e003024044bc8b99aa04e264611f54c8c3881816470bb897320026c9c010c94902808faca14e1d4478617f0f3471d2714c7783107e7482e45887e,
  0x64e00864a48594b2e938a97f0194e12e50620c14fcc917a1a82038615e000019733540906112e3ea990110995e48e1770b06561c010149a222a40001007001801839601355792383ea188e21fb748c360331d4d45a05c17e,
  0x1cc18cb915c150bc4238086822bc588b2152fe0329c25ca0c54fcc917a1a8204cd6a44e054000a594542e8b20005ccd50135f8090612c542ac34588000205ccd50135f735503822132090612f2470bb97a8831d07d532027,
  0x5e2244329c203402058b411640c572830992a7c200bd0d5335b58812f006800038020018010c923e2803f04114c134b99aa026bee6aa0704808979027132308faa6461c40c0b2385dcbd4418e825cc8193a48594b2d800b9,
  0x29289572ba353e0205e86a68220418830032e180886391e0680001000c5cc120c23ea990010c9490b288f899354298540127f024c3d0a00fc104268135f73550382761cc9c112f2470bb97a8833b62b0970b06563a165962,
  0x44bc8b99aa04e264611f54c8c3881816470bb97a8833b604d7e3270a455c29000020018010c914c1f8b99aa026bee6aa07044264120c25e48e1772f51063a0faa645f809d93a4814047d650411500483d0937f006aa0d27,
  0x42a4755106500000c1c01000c1f8b99aa026bee6aa0704808979027132308faa6461c40c0b2385dcbd4419db25cc81938021929205011f5962980d124130e90314700a54b0df3a31120208e91b682cc82e84099206800024,
  0xc40884caf2470bb97a8833b609cfaa6461c00864a4814047d65924130195a0808746158df4700ca0000800300c4929397335404d7dcd540e090112f204e264611f54c8c3881816470bb8742fc64e0096589f164e8c44ac5,
  0x5241047d0fd6004b19104b1f611d72976804021fc37a040068000100341f8b99aa026bee6aa07044264120c25e48e1772f510676c010c914047e93865524104951620ca00001806070042961733540906112e6401f80d389,
  0x3ea9900980219292013aca712a48d01a5600c887dae52e4fe04125e63a11c000380200183f17335404d7dcd540e0884c824184bc91c2ee5ea20ced92e3ea9905832b04ec3990327004325240a023eb282681a71218832852,
  0x180ec03e1729ec4e11fbd06a114404304012b3a730090000401c962a8212ea00c31ae4e8a7b92096000120225e45ccd5027132308faa6461c40c0b0e62b85c82580007001808022132090612f2470bb97a8832e66a897320,
  0x9a000031aa026bed0382764f20a470192d00c5b684d00000c1c97335404d7da0704808979027132308faa6461c40c0b2385dcbd4419db25c2c1958e8004325242ca02424dfc3cd384b94ea9e653e2f4350810328c994ce3,
  0x23e1f80d0a02e66a809afb9aa81c2904704808979027132308faa6461c40c0b16708229804b00172398b9063470bb8742f564e921652cb7f0f34a49c25ca7559129f34a1a82680866e0c6648407601f1a83829ec5f802c03,
  0x26bed0385208ebc8138993ea9918710302c104530096002e4731720ca12d1c2f55dcb29d24064d4711789d53cc1c1fc04d384f25ebb9d47e21cbd0f017a1a14387c9c6024001681705f9e3065000040018391d4470010c9,
  0x8e0001c0100043240d1670fc5ccd50135f7355038241844b9901f54c8089792481322808faca0a4104238a6096024d2862644bc5728667f0024000100060181c8380043248f8222e6920d50241844b9904d503459c3f0a0,
  0x9dd3995b2cf9e86856fabc74d48138a897633059420a09a000080030134b293802192068b387e2e66a809afb9aa81d7e0225e4090610a023eb29659a034ac8993026424eb5d7d6d1c34bd6ed14a2ab7d3b52d0c88b420b0d,
  0x9ec8fe3b20f9dd3995b2a459f3d1899a15beec5d328109a000018060720e0081739aa8c94380219247c5007e03459c23b8914c190209aa026bed03824184c35913a44d402693afc044bc9652cb993455d84f647f1d906a0f,
  0x184089792385eabb897320490c8826b260241e9e69be3e6c14350b873a134000060720e00800364411c010c90fce24533a44d447c5001a2ce19020809a585ccd50135f73550382764e089792ca596a1d1904d062cdcc63b0,
  0x23e068b38640134b0b99aa026bee6aa07132090610225e48e17712e640920502cb16545663b3717a021db1be79a32c708585ba14800038020018010c923e2803f01a2ce11dc48a60c810404d2c2e66a809afb9aa81c4c824,
  0x4b2965ae75cd4500d000070018081733540906112e6407d5320135f600864a481322808faca9aa81c3f01a2ce02693847712298320412c414962b0d09afe009066600bc4e20090000181c01000611c010c90fce24533a4,
  0xbc0f800039006008648a023eb2965973048264111aa04e920612f2026c9cfaa385f6bf1322ee5eac38740833b602551a9b3060305d2579ec0699101c17a160e4ae4086892470080528194fb0c14e0240011b052cc814800,
  0x992b769252c6480c1d21a035e188c3caf11ee9c358888a011c000380060e4031c602872d7b8463ca13084920354780b909a53aa840a83764a0958e8855a4c498ca650b4009652a353660c5d01a9ecc880e1950b00f923843,
  0x20e903118795e0829232435e310358888a01340001007000c0300938ca740aaa106ec940a1cb5eec48d50463c05c84d3194ca0fa6a83f48e794261203fc42412b1d10ab488030b3e02dc0b0021921693a0a0596addd80e1,
  0x127194e8155420dd92814396bdd891aa08c780b909a6329941f4d507e794261092400958e8855a4655239fe200c2cf80b702c0086485a4e828070852060e90269a030ee9e5788f09a0000483e38d4b03cadd0a400003038,
  0x134c653283e9aa0fcf284c21248012b1d10ab48caa476447f8010c90b49d0f08a059611c26a710bc29c18527a5814805d3b606a3d041b962ae14b700874ce8cd00470000181c010006e90c3caf96294c2f00000c0401c003,
  0x2406a8f0172134a840a83764a0958e8855a4c498ca650043242d2743c22816599548e11c2c2b74e217853830a5802d81a08372e14043a3340671d304700000c1c01000c024e329d02aa841bb2502872d7bb12354118f0172,
  0xfc205809272534e8238000060407088f128969bf3241aea6949295a74550408000200e258b9a128295bf07e0009d13885e0ca000018062480c11aa471d81340000300c0e00800938ca741f4d507e050e5af708c79426109,
  0x134c657b9e524e4a69d04d0000181c0100127194e83e9aa0fc0a1cb5ee118f284c2126a8f0172134c640aaa106ec95892653e02dc0b27a2400958e8855a40086485a4e8b2c23cc799eec03e04d7483e8d418795e194709b1,
  0x8c780b909a632994f82835141e432800070040e329d02aa841bb1202872d7b8463ca130849aa3c05c84d31964a994f80b702c48012b1d10ab48709b10b43e8d41870fc135808946fca546b84d0007180a1cb354118f0172,
  0x57ca50c7cc99e94e568852a1eb402380002011c0483e9aa7194e8155420dd92814396bdd891aa08c780b909a632994f827a004b2965a8d0f9438c7cc999eb6c2c4f45c41e4000470127194e8155420dd92814396bdd891aa,
  0x6e902f0fa30e49a57b014a611c00038004324049c60b46a93a03e0ca11d5ba710bc024000060200e0010c90121693a03e0cae9023cd538ca740aaa106ec940a1cb5eec48d50463c05c84d3194ca7c13d2cb1c21e426bb0,
  0xc1c010072a05351733545b8c24722847582f0000720e00800600600864ab70127182d1e107c6a823a6a4f8490538cb5022f8293a6712a44498470000e0018390b4008649e10122f8d00fa30e3d9e70520000181c010,
  0x25cc80010c956e0253527c502194313a63385b8c21422cb0a8b518088c1e40003802000c1217335409c4c8c23ea9918705eadaebdd6a1264c98caf00c502492392f13d8194000030700401ca814f89a82f3a63506621685e,
  0x5963f59152f04cb8a64d144d8b94b15270f20000303802000c010c956e11cb98240446a8612f225cc803c87e74818a381ec8e4499798fa1fb5b5933af424eb4238000060e4c180c1741f8000030700401c8472e66a8120c2,
  0x9aa5ccd50135f681c973203ea990010c9490025651efa5852655d110cc77c48800044264120c25e48e1772f510676cb99aa04e7d53230e026c9c93929a74204000380213542d17335404d7da0704ec9c112f204811c012ca,
  0x596168b9824132088d50c25e404c972385f6c81772070c42c0054701221e5d82be52932697d2da72b74d29b6a590c8a48790000e00805a2e66a8120c225cc80310478e41e440af30f20001c010044264120c25e48e1770b0,
  0x9aa024012ca1925cc1209904402a381aa04e920612f23aa79809b273ea8e17da645dcbd503b0e16020c819db02c246559c21124748db9d144244000100060e52623d13a51c993ca1220001c01000d354238e1012009650c9,
  0x3aa1984509474e2849919952429461bac128000e3014396bdc231e5098480ff29d02aa841bb122126a8f0172134c9412b1d10ab488030b632994f80b702c008649e1012654bc8b81682b6201994be250000380200e401806,
  0x354118be01506e72e579723ca781893255ee23c4d04c04ac649010963a994ff0853e0b485b90002cc2c4a46b042298ca9791702b4768de0420000342567646c4b3290d6220768a60000180181007223d1e8021927866a809,
  0x4d60840003900611c012ca042a8d4d80c0340fa7b1872e0c88b98241320880e1aa4ae3097905802711d1c0435f6bf03aaee448818740bd53e084000390200e001809004b28648793403e8d419830e5c0489c63c2a7550814,
  0x5f6bf17722440c3a05ea9f0860001c0060060e408047004b2810ba4546a6cc180c0340fa7b3222e60904c8220386a813a57184bc82c01364e7d51c0435f6bf1322ee5ea8910330e1d02f441b0c53e76c8d8751829602213a,
  0x5f60557702217a11c2c2f510676c740439aa81c12002192920108a724838565a9f73ab94b452c5bb3268aa9a298ca4093eb1bc1e40003900608453847004b2951a9b0340fa7b3222e60904c8220386a8612f20b004d1c043,
  0x43252402114e490e1225a4f31ca601279a0ccef0415e258848800006040031aa38c26409afb02abb8112fc087354108a724811c708025961605e87944b4b005add9921014d33b666ca46f07900000c080063547184c813,
  0x202443c9aa04e7184c8241847d53230e04404d7d8155dcbd4419db1d010e6aa0764e00864a4804229c9229f73ab94b452798e530093eb90446c5889400000c0807935471811099026bec0aaee5ea20ced8439aa81c122fc,
  0x298244c53200873550382114e4913e26a012008649d53cd1602e06e2ce779d1c400106f0b43378462bccc011828244000030207184c8135f60557a82418410e6aa0704249293cc72c4b14e3b220f4bc5829f314c00001806,
  0x5dcbd4419db6380599389423a10e6aa070043252402114e490a6012122f34199de5e23e825b890660001c0100060e4031aa0f27184c8135f60557aaee1281a8120271847d53230e04420cedb1c02cc9c8e8a65cac8962d41,
  0x726a8e302404e264611f54c8c38110135f6055772f510676d8e016160c9c010c949010e6a8214d4025652cb0f22503511d14c0ce5d4cf54aec03e4a59ec8fc19800006040031aa38c090138991847d53230e04404d7d815,
  0x38c0880c968676250000030206a8e30241847d53202213204d7d8155dc2c0010c949010e6a8214f80256528d4a32a8488000726a8e30241847d53202213204d7d8155dc2c0010c94900256523f94aad507b060f200001810,
  0x20008041c60480884c8135f6055772f510676d8e0160873550382114e490048c98ee6308e91b080ccc540000060400302135404c13b27004b2d65033a280c57d81538c264218a7248325b19431dc71da08cc14c000031aa,
  0x7241480017338c118f01720fa221948880000e401810087354108a74d4009650c95966a813a4802671993afb0482641101540e309772f53ea20d321db61cc700b033a280c4488a61508c84a0bd23b38c3cbb09ec0cc00003,
  0x16e0582924c47b2904517d14cd045428351549e64d14a2aec03e25d58a13c268554940cc0000648e8d4ca8ad1bc2a0000300414b053000006018080390665cc2182114e4913e26a0043242938919830c6b8935fe4e8a7943,
  0x3192748dbeb1dcd061506e2cb104268000060e52623d94813000003072018080439aa084539244f89a823809004b2864acb0665cce329d5420502301507e0dce59723ca781893255ee2682602563248084b1d4ca214f82d2,
  0x14e4913500909a13c3cc9d9ec8c84a3b09c62f42680023a46d9984f0000401c00300c0e4048214f8008648330b45cd2426a94860026022132090612f2470bb97a8833b66a8139f54c8c3821cd5026bed03b2714e49020019,
  0x19292021cd50429f135047012b2965a3f2f53d9cb3b057ca50c04bca5f4b6552635aaaca7a0470000e4018100700cc2d024044bc8b99aa04e264611f54c8c3881816470bb97a8833b610e6a8135f681d9389100432524021,
  0x64e7d4972385f6991902ee5ea81d870e816020c819db02c11e5284d063325d84f60f2ad50791d2371e94b0080d910437167052e9ca600e2d02e1e282100000c080390700cc2d022132090612f2470bb8581733ea99048802,
  0x2c024012ca1612947418a640c9c64bb00f93d83cab541e4748dc7a52c020360c18821b8b382974e53007168170f14070000060401c006072024012ca192b2c10a6a14e10e6a8330b45cc120990446a813a4812230979013,
  0x38c090138991847d53230e04404d7d8155dcbd4419db638058048025942c2528e8314c819387956a83c8ec7a52c1b060c412926f25b8290000e0018060726a809afb40e71812027132308faa6461c0880aaee5ea20cedb1c,
  0x62176960290673d95babe52810d3f04c95652471829000009652cba5f4b531aaf9e8b616ad0e086000d51c6048308faa6404426409afb02abb85802764e08404802594b2d43a8d4a343a5527e509378198000700e4019aa,
  0x5f6bf04c82202abb8740299aaa8d4d80c1740682f80d4fc2ac943229932900e08c3002f46220672c9ad94a9f1d44c060a6e01a000048025946a8e302213204d7d8155dc2c0120c23ea9925282764e08464acb30681c074c9,
  0x5dc2c0012ca192b2e6a9c701d2ae648432ce77815b890ea38d78d2c2ac388b904300000c1cc4188a7542180007004001839042024010c90b47841f27e1564a22084c38e756228290000e008039006084048025966a8099c6,
  0x720a44c824184089792385dc5cc108094fc2ac944a430094421aa33062e80d3969ec385911980382f42c26b6e67254d0de65210c0003900c00c080090429f8261281560a4120225e45ccd5027132308faa6461c40c0b238,
  0x5dcbd4419db3ea9918712c38ec008181625c2c195b20012b28648d00ea23c4944595659c71d27a58389521722acbc4f14b99cab368701e9489fe87ac5644098c7acf5c53d00f000004324c023403c631a001e0000e008003,
  0x3184441437b01a0000817335404d7dcd540e0884c824184bc91c2ee5ea20ced8b03ea99004802594b14a6527130526558470000e001810004b2c149730860326a80e9932f0d50135f681c1089704ec9c1109904830979238,
  0x60e54d9830182e88685801c0000181000c08404802192b2c14973048264111aa04e034612f2026c9cfaa385f6bf1322ee5eac38740833b62b02180c25825e6a9c740e03a6481e712a48ac32234a11e678bd128a7d01c9d,
  0x6018012cb992034bd23d10e024648c22be7c0faa38204a75772d20267185eafb5f85cd0302747e9919380e9aa0ce7b06856e5a8c00e10b0b769601e4f829c18c441281b8b398c682078000b0012009654ab29238c0f000,
  0x1a8fc812d2202bb8bd087012325138682d4600c4bcc0dc59e11ba523a0cc000c23e08e080aee5ea750f284638c76c418290000e0080390060351e821012008900243d01681f27e1564a0e3c453aa79a300280000e408038,
  0x53a718b9a3f204b4880aee2f421c10cd55360305d01a0d09f8559286445aa3301c17a31098a6b6523780d00002000c0f4e3066a6d43cd503c0001c8380500a4012cb03d33ca64e31847c11c29d38c5cc4331c02c04c13b27,
  0x2500f85597d0120adc488f4fc7845f2450eaf38991c73cb3541faca7601f27b1d88c21295aa2e2363b21281a0000e4010c901a0a0611f04700a54e9c62e68fc0f01a7601f27b00d00000c1c0390200a01481e01a308f8238,
  0xea23c1298b632f398e920212994ff0853e0b485b90061606a64912816021c2b463a21ad9480d0000401c003072018010c901a920b99c602872d7b98b212118f0172134c654e8155420dd92b124ca7c05b8162407f81085a,
  0x12e00965cbc9929cea053f4c737916b22464a88ac06a23aa489d81a0000e01c810006018108090043256580d490228be97338c168f083e53aa840a0464fc2ac9402b48a2fa6a81507e0dce59723ca780e3b89624c957b89a,
  0x160cac148862060597a81304ec9c96320004325240976009a80486a23b0f89d967713094311881443780f0000720e0080030420353685a044264120c25e48e1770e8019354b99aa026bed0382910c40c0b2f504ec9c962fc,
  0x48308b99aa25c7d532022132bc91c2ee160cad80188640188064d546404c13b27052218960021929213500979046c6f43e84a59c140000720e00181000c08406a6d0b45cc064d5464090611aa25c7d532022132bc91c2ee,
  0x1929204ba6a23827004a3203c0a047c9f236cc59a02a0120001c8380200180f02101a9b42d1733540326a81a08004d7da0704ec9c1202910c4b06112e64025dc4a920502e19db9d13e0a0000030200e41c0060420353685a,
  0x5940840689c4da16806173048264114d535409c612f2026c9d1c2fb5dc81c7401a7601f27b00964c98d39cee56a83d4b0bd9b89bd62cef0120000803907000c1080d4da168b99aa0193540d04002609d9382405221896002,
  0xc01930fb4c6d483181e0000e01c80202000c034e30807181202906cc801126a306c613689764c4b26e1614c72e81aa766a4189c4875277168b416784a0680000262e0340000262002400002012008000100700e5658c9,
  0x8b846c0d00000400c1c03900c0340826a13860d8c32935404ce30365f60904c822640055038295e4bd5770862061a85e8169c6278200c02e44e00d3a40c51c00501e1da3e8d41983405a202c2537c282963ac2ae35d4901a,
  0xf430c6b8932ea46de413a29e50dc902800061cb80ed88046c1080000c0401c00307260d9491c4d4068b988838c1694eaa10281193681506e72cb91e5748c4992af730e5c13298b95ebc89023d5a47f850900616754358ed,
  0x3460d8c3292e6220e305a53aa840a0460080541b9cb2e4794f0b1264abdd3298b5e4481691fe200c2c3582805446c9db893400853a02b066000018100700181c8ed71229c3a88f7491313a27e2509145f3c80540001c8cc,
  0x47210ca184b086000080031c2d4978811a487bc9cbcf10210c00039026bed039c63063e8d419830e5c0d00a28462813a03e18635dd603e00000c1c01000c0340502405271d4947080a55cdf52c07c0000103800604003039,
  0xc60dc49c70ea4edd21684ed0962d167086000010030200e003040026bed039c604460d8c0047600f821b8914e1d49dba42d09d212c5a2ce0f8000020200e00300304460d8c3291981e8499751565a1d24064f84902f0e1
]
private def chunks0RR_8 : List Nat := [
  0x4c619481a0666a81381338c0d97dafc0482641132002a81c610295e4bd5771f510c40ce506a1602f53201665738c4f0401805c89c03e600c9a6e1614c65825d0636a4188e21fb63a988218978f3018b401a00000c08038,
  0x8c0541b9cb2e4794f031264abdc4d0c004a62c0b31d240ca8599fe3baf61f0932034000068030120401ccd55460305d0765373d8c74c52e60904c8221840a4a0af210c8e081af55dc0583511d1805c89c2ab2300cc00038,
  0x762ad0a0a46576fc88fcab94a9a81f0000665ccd5027026c9c1980038c050d50463965c8f03191340cc0000202003404803072c619481a9aaa8d4d8760182e973ae69ec63a71cc5762ad15dd14066718f71e153aa840a1aa,
  0x7e43b88f90c94a9a936c0b7486f8b847008e00001022132090612f2470bb87417335404d7d8d642ea5c21800004040068090060e58c17300892011099048309792385dc2c0faa64052ca66a97b1b42e9732579ec63a71cc5,
  0x9cca367b23f56d3b82a1fc1483306aca523c47149bf29ea50ca30cf52a12800033004034048030720181c0102e66a809afb07c81cc1b1800892011099048309792385dc2c0faa6406cc817e029034aa15a14148d4b263843,
  0x56b3da81a8d4a2a62870543f8290660ce4d250ca2a9508e0001c0330120081c810034c600217335404d7dafc132090610225e48e17a9ca04e0d99008263a0f90384797410e71bb0080921770b01d00a44310302c7d532329,
  0x44264120c25e48e1770b03ea9906606e38f2ac478667125c015c70094000198380120080817335404d7dafc132090610225e48e17a9ca04e0d99008263a0f903b18008921770b01d07d53202903538c203b008f2e82184a,
  0x200e0032a6568ad4b99aa026bed0398363001124022132090612f2470bb8580e83ea9917e0290343b88f84a52e674044e73f8a242018f0a13d92883b9542953f27c680e90d403b00000c03039070040a191f1dc5cc02248,
  0x1de1280000201a0240800363001025973490090611f54c86a84cab554c0ee7b28d4a2129fba7428e53c4ebf80760000100d012c6194ab731c12c00022132090612f2470bb8581733ea99146a514d21280003301a02401003,
  0x1080000183918220c000034d01f0000035fa1e4000109aa1d80000d22e1ac000022781a8000026301a00000261217c0000252e178000026041740003316e1540003306c0d8000391081480000687013c000109c213400033,
  0x16e000018da16a00001a9b1680001c8c3166000030107122c40000328e2bc0000d3e82b0000033dc2a4000030ea1d4000033cc2a000039006754528000200e2380a10000417889e000019be891000041490850000e40197b,
  0x1e0001c8ea19c0001c91c192000049411900001c2f418e0001c9d618c0001c810380314000392ca30c000390d81b0000393b0304000105fe3000000303606c000068162fc00006070041d20be0000e17d0ba0000e0084af,
  0x5523c00000956c3bc0000901aa9876000012ad075800012ad475000070e5873800020bcc7200000cea47180000c2404800000d0807100000d09c6e800006eb46d0000669946c80007200c990d80000e49d0d300000c1c80f,
  0xce748400000d044808000200e1c98ff0000401c08b1160001c38e1fc0000123b1f60000122b1f00000302f05e0000826b1ee000011fc1ec000081531ea0001c4591e8000015421e60001c3201e40001c39a1e200006809,
  0x24600004aaf24200004ab223800004ab123200004a442300000116122e0001980d5144540000d2ae4500000d5ce44c0000683e448000031002000000674e444000066764380000684a4340000300c1b43680000d05884800,
  0x414a93a000009e21390000089592b0000088f11e00000a8613700000dd79360000cc1a835000042921350000352f1340000357293300002406aa826400006a8325c0000853525a000085272520000854124e0000499b,
  0x2960001992c25800001a57292000018395465200000680a51c0003907000c3d87b0000e49893100000d2614200000d3e1410000e02d05a0000e44e09c0000e4438870000e4b59400000e5da13e0000e51f93d000041c613c,
  0x4f6558000390560ac000394da554000033d85500003947c54c000390068f4a880007200d351500000e237038000040019c729c0001c46c29a000018d01a0000018a714e0000188f11e000069552980000192424800006958,
  0x23a0001991b236000018cb1960000181013a274000030e01c0000030de1bc000020a614c000020740e8000330620c40000d5c45700000213626c0000263e56800010a64560000392f40e40003315c2b80003933055c00033,
  0x5e48e1770b01d00a44310302c7d5321aa7e4324644a59f22802c8dc66c3e0a90280000cc0d01a0000cc140210000cc1080d000008280020000240698f0120000817c020000080ca1120000308900c0000193b0060001991d,
  0x184089792385ea728138361e42098e93d1de3a8a406800812d2401a5dc2c0faa6405221a734ee51215290d2051f404140ee23e50ca34a5192540aabf617c8e84a97001a4e8050b8198444140002e64f4778ea044264120c2,
  0x1d452025a486520a4430ee2865385f8335133c86693a27e3102c00928c1400001a044264120c25e48e1770e80bc5cc9e9480d06a81b0f2026bf290ce72644a69611937c8695109241a50a440330005ccd50135f8bec4c824,
  0x12a6805887511e2484a8002e66a811099048309792385dc3a02f0a41de5201488620605809afc0842fd0e21da58a890d1195af3bc9b8d512a0003401a2e66a809afc5f681811099048309792385dc3a0022170bc33052043,
  0x8fb4b1f408f040250140002901a00d17335404d7e2fb40c0884c824184bc91c2ee1d0178660ca14817c75004096a2530cf212aa3c9689500029ca70b11f4328000680340884c824184bc91c2ee1d0178661482e6011241aa,
  0x340884c824184bc91c2ee1d06a82f0a41980ce3e8bf11e680588330005cc9e8842906a809afc5f6818340044900681b0241847d532022132bc91c2ee160cac7402910c0a10b8430bc2906605f236140650959ce0cc990c8,
  0x30f285f591b0a0000778ea0d001025d2051f404b993d2906a809afc5f681924022132090612f2470bb8581f54c80d87902910d39c990c8a580cd0bcee7e45188f94394a5545f170142390aa1ef1c20cc001480d05cc02248,
  0x5f68180d022132090612f2470bb87402910c40c0b0330873b82814333a514660cf2740cc000680085ccd50ef1d53b82a13d1085212401a044264120c25e48e1770b01d07d53202910cfc8648d81a7294502741ec2f84e819,
  0x1d4520340040966a809afc5f68192401a044264120c25e48e1770b01d07d53252051f4041995024829c650cc0f42ac2f06542e02070cee94a3d95c11f0333adf90418ec410198001de3a83400409748147d012e66a809afc,
  0x81e0cc000ea2901a00204b2e66a809afc5f68180d022132090612f2470bb87402910c0a0b903351339a7921751e17896d3b1483306685f1949842093a2b23e42c13c24c6a0788280004a87d0be082000141722e64f4420ef,
  0x941d4490330001a00204b2e66a809afc5f68180d022132090612f2470bb87402910c520750ef1080a146ce69e53e10ba8f53016c2f12d012290660540be3288d8410662c43a88f1240a00008435055cc3970340dc451005,
  0x9ec2d1288b551a0ccd01700340884c824184bc91c2ee1d00d87902910c178520cc05617c5f80a14246dc79be2294b0208002e601124022132090612f2470bb85802910c40c0b1f54c86a809afb17c5553a27e156132550b1,
  0x470bb87417335404d7e2fb40c12c144f61680ed0b8330bc328660280005ccd50135f61a00203b42e12c144f616aa35288b45f8818198fa0820cc0006800812c144f616aa341dce60760003417335404d7e2fb40c01025828,
  0x98ac74641d35563141d8002e6090148866520a2718472e44e00d0683540d87903329060ca4cc50363205c2ab18a0cc0001a0d00884c824184bc91c2ee1d05ccd50135f61d865207198178198000d00100d022132090612f2,
  0x5e48e1770e82e66a809afb0761d90385e1982901982910cca4144e308e5c89c03d1f461cb81a00562885f80a21c2144f83e0005cc1202910cca4144e308e5c89c1aa026bf17d899184089792385ea7281b0f204e520c183e,
  0x2700ec3b2070660207b0a41983281f0b11f461cb81a0056214510a1228420df52c0500003a88f1240f80017335404d7d83b0ec81c0d068044264120c25e48e1770e80661786603e1621d4478920660003401a044264120c2,
  0x1145ccd5036048308faa64044265792385dc2c19582860062079062052219932632bc04d7d80c0ec81c0d1be0cc420030a22360cc0001a0d0ca411099048309792385dc3a0b99aa06c3c809afb052218020289c611c1e972,
  0x9f2a25fa0eaa1282904bb80760001400c0480a4b988664c98caf0852294b08e1aa60018c3b01a0d00d8611f54c80884caf2470bb85832b2060585208a0dc0cc4914d040261a38400120096089b9ea5186793a0660003406e,
  0xec0683404003202626956170444be96788a1040002864c030120292e62193195e10a45094919a5852c6c0af2386a980063026bec3b2070340d8611f54c80884caf2470bb85832b04e508a882068e250204810133696089b,
  0x10a52c8a52c0660ec03040032106431be00c0001d828018090b982910cc993195e10a6a980063026bec3b2070340899a34723627c030060005ccd50361e41881400c142090611f54c80884caf2470bb85832b60062193263,
  0x9f00cc000242e60a44302864c98caf00c0ecc000d0683540d8611f54c80884caf2470bb85832b1e4188c412300c3403a88f1060f84f0601dce94b40b889a018000242e60a44302864c98caf1aa026bec0607640e0d879027,
  0xc2c43a88f066278e239e2d02e0b30032360180001a2e66a809afb0500303b207044264120c25e48e1770e80d00f82f08f64c98c8e3001607d5322fc052218a59140c24a48f83c33a4652421798f45673cab582a247609b,
  0x71a0cc0017335404d7d8280181d903b264c6c000d068044264120c25e48e1770e8052218818165823f289d110bc85c1d8002e6090148867db2848d833000090b982910c0a1932632bc6a809afb0181d903b000340d879022,
  0x1d20f00002800c25c061733540d8790be0c4284050241847d532022132bc91c2ee160cad8018864c98c148862060587317223857809afb0ec81c0d3291d0bd57e0332d0250841c2016ff2961212640ec04cee9de4e06919d,
  0x3200012173052218143264c6578d50135f60303b207600069948361847d532022132bc91c2ee160cad7e2f539440c0b0f204e0184b8e617c5c8311880142841e1083846fa9603b2280241983d2704d00f31d3a6018000a2,
  0x1847d532022132bc91c2ee160cac37b652680829601e0000a012173052219932632bc0300314e12e4908e1aa60018c3b099184089792385dcbd41b0f2026bf17d89e0e0708df06f7db4b01d9210324ca77cee6a43490c06a,
  0x132309792385dc2c009afc5f6bd4e51f54c80d8790270321fce21fb090c748c81e2663b29600b128fb4a115194e0cdae03d0320008e0099c6b044da899f20cc000280485cc1488664c98caf00c00c5384b924354c0031836,
  0x52218112f22060598015e018018a70e614e490a09500341a0d50364c82651c2ee160cac742c11f8e347711f1229225208c4a89589c81e0000a012173052219932632bc0300314e12e29c921412a06a9800630ec06994822,
  0x1dca30043370174b01d93303200012173052218143264c65780600629c29c9211c0ec069948225e440c0b1aa026bf00c81e0133a41ea98526b606db33a420c405d2c2664c90e5149de4ac0c800048308fa82864c46131973,
  0x40e064840e92d0490a09500d0264612385dc3f00f38d7da3b88f8910989200f000050c99318242e60a4430225e440c0b3002bc0300314e1cc5c85392435404d7d87640e068343291323091c2ee1d00649c0e90123f02f111,
  0xc65788e0062a0504920a729c398b90192105a05c0e903c0267483d136ccda90313c40cc5208a78c1324710700c0002f38d20e0cc00329050c99318242e60a4430225e440c0b3002bc0300314e1cc5c85381a35404d7d876,
  0x172c000656dade0643b3b1ae435943a94ae73d9568ea27b2c80c800012019090da26c5ccd500cada2c86213297406400022132090612f2470bb874173052218818163540d8790135f609d948680340a18000c64c1d931a07,
  0x10c0897910302c264612385dc0640f8bb1f81adc7819000019090da26c090610225e48e0b99aa0124581eb33032e3ca180cada2c4708fd5340980c800048308112f24704584500900c8486d136132bb8b99f54c86a8138cc,
  0x114265771733ea990d50279eca387513d9653c8668260000180607650e8486d136ada090610225e48e08b08a012265771733ea990148862066a80982704d4bd5015c9ec448750ef27a02e5952c1ac4ca7781e000090b9829,
  0x48308112f24705cc148862060580c95a03e4587708a0126a8520064243689b0135f8bec660b9600032b68e60ec384b920750e100839440beccd2f84203c47274ad31b748487a2004ca515053904c000120c2044bc91c116,
  0x325ccd50a400c2283701e464fade31423989040f00000c5cc3b07c018fac1797403c00011099048309792385dc3a0b982910c40c0b1aa026bec0c95a03e0248b0ee04ce3ca1b000181d858a070803f599aa203c84c0c800,
  0x26c05c1b0241847d532022132bc91c2ee160cac14886206058790271da2c43d0931563505f070196f48708743beae124c57066000031733540d879024052218a0a7e4be2f80690d1700a0003eb2a2fa06484c93a97c13000,
  0x1700ec7d1a82ae5c1c789e8542cc6b8a5192de5cd8ea00ad4daf873066000a89422e66a81b0241847d532022132bc91c2ee160cac5887a1562f8a8070196278708d329e926533f31020ec000062e66a85223204c60d090da,
  0x4e294543c57af1085c0730e86f0c01089ccc76051be44023a964e72640a0000fa30efb41d8002e66a8520064243689b0241840897923803c4580b9834640d8faa64132bb85832b032098bf82850e04d7da070a2bd479033,
  0x4646a809afb40e090610225e48e00f1160320a44310302c265772f504e1cc3a35f8ac01418c816661001e0002e66a8520064243689b01706c090611f54c80884caf2470bb85832b2fe0a009afc5f6bd4e502910c40c0b0f2,
  0xc8486d136048308112f24700788b0172e66a8288191480a44310302c04d7d98340ea1d190260660ec5887a16635c498ab1a8fb45f0d329e541370ea27a0a0b33c73980f1ab3d706230e6a0570800640017327a3bc75006,
  0x1700a443143042e3c0e00003c0645d819000090610225e48e00f1162e66a8520064243689b0995dcbd409afc5f60a4288170321d8420b53281f889925aac1629d53909b3140e2291ca4c8644c79b49602986c370aac0c800,
  0x1e404d7e2fb04e2ecad0ee23e4445c178038032b6d6f0ec246b920750e922b985e33a128040f31ec008008409ec3a89eca5902324dd3c5002000b99aa06c090611f54c80884caf2470bb85832b2b4065c68bb1dc444bc0f2,
  0x480a4430ee2222e0ba143042e3c0f00000c8486d136044264120c25e48e1770e82e66a809afb01805c3b00940e1002f0f600e0700001971a019090da26c5ccd5036048308faa64044265792385dc2c1958e805221881816,
  0x4a29b8130000f2f1cc184c17c540198000320040e0261a60a0a78ed2e60c4360a57581e46b9831620c40002800c5cde288727aeb12c07150eb081880007230de2828000e3c3d09379009800019002071c68062e66a81b0f2,
  0x620000c801038018b98264645d0420f526234d55826000064030262220c4c48260000640081c04c4a0a78d31dae340f02e00c5ccd5036048308faa64044265792385dc2c1958f22d25fe1f25f066294543c588821c9e88c,
  0x307c018983372744340043c20ecbe9a007829c3a88f17d1153a0180004388400ba584b8718be1560f00005d1f60201d80006220c598f71c63e8188002e6018ad8694641d8060311062cc7b8e31f40cc00076290d0d2c0ce,
  0x3c38c320ab03c0005387511e20c1f0770c00f40018338c168dc9d153aa840a0680340541f837396010f0b1264abdc6c9f00765f4d003c14e1d4478be88a9d0198000667182d29d542050d501506e72c4431264abdc6c979,
  0xc2fac0f0000665ccd5036048308faa64044265792385dc2c19598300c1a40f0bb2fe3a009afb40ebf01488604e060718931562f8a8141248065c686a33a0b803d1b0983d9f684021452a4383d0001b4b99aa1dc5f4b383d,
  0x132090612f2470bb858173052218818165ea7d5321aa026bedf402e88a0ca5284a0e60f80009e7da3182e03d0000ccb99aa06c090611f54c80884caf2470bb85832b1e4018349830300785d9692fe0f45387511f1145202e,
  0x4fc4a01e8af1b052c8a26ea583a89e83e03e1845208d2e442c849010806f02bc6018607c0008314e2ec1997335404d7da070480a4430225e440c0b0361e4018349cc05c0c88801f0d4e94de0c38c007c0008f0ea29c5d822,
  0xea23c4181f17c248021554e8e942524819c0e4e6ca51d8078000e32222ac0c8be2480c8000bb03c0cc030690da5ccd5036048308faa64044265792385dc2c1958135f681c7902910c40d439cc3060605387511e20c5f155,
  0x132bc91c2ee160cac09afb40e0a44300650e60c6807511e20c0537979c5547513d0ae360a5840013350ab02b3402ec1f17f01400019822132090612f2470bb85817335404d7da07052218818163ea99003069306078190a7,
  0x13c490158002e66a809afb40e4207d036048308faa64044265792385dc2c1958f2052218c19554fc2ac6538f2964504fd2c21c6f8200099a8558159a01765a4bfc4509807c0017030e55cd40fa2e66a81b0241847d532022,
  0x22827e9610e080024278170b056892d731de4f504c81002000b99aa06c3c85f0a10c406400019002070008000665ccd50135f681c1b0f200c1a4120293060600f0fa2e00288401f0566f89ad2c22806400911346028000a1,
  0x229c3a81925825d090da26d5b44c8c2044bc91c2f5206409439cc35453040d2f4c6bac1ad2d668a50e704007013d3fa8fa40078000064243689b56dadf5c8b99aa026bed03824052218112f2206409438273064200094b,
  0xc1a4008a70ea0649609710623c682121b44dab68e16006a81b0c23ea990110995e48e1770b065604d7da072062bc6c14b2294b00f3941be5c885909080cd00882390807800183066090149142525cc4314b01406003069,
  0x2a0dce59e5624c957b9641b2c2d791005a40600000a0021d81880c0020000d0690140000c1830665cc120063540a43481306c2197d8f240e0298000114e1d40c8972580784f062388e78008000660901497310c028c1818,
  0x53a055508376246a80a0ba5eec946caf25a4654ed1f00aa058b985a0ec212724c522664c994da03c000031c653aa840a01506e72d893255ee364ed1f05e41556901632a2b40c0000020600080017056c031c653aa840a046,
  0x6246a80a0ba5eec946caf25a4654ed1f00aa058008182e85cc2d0ed316118f01e52e44a40f9932b408c5f12414e4546507a1265d5e40960f0ccdc68a611afac158003e0a18338230004a4f84da1e0456620be22e19c0f800,
  0x2a0dc5d1732e4794f031264abdc2d09a04a364c58ed63a768f82f22401556901632a078c183f50e0ac9912e1582f8559280462c4938d011e20c01bc712c2bc6c3344dccc477845989304c981e000a740f03f30605550837
]
private def chunks0RR_9 : List Nat := [
  0xa4a0f47083e1030b653186064000708831a0e51f98e030d4e45742d07c0000c287312a645e19107a0022748610442cb90380000040c1741da078e302b04c2c44b1750640000087511ef1c158000305d000a9d542050d5046,
  0x1847d53202213204d7d8155dc2c19582910cbc88181604e3c97e1890eca1d0383215e3609214b2280a05f129a585553f0ab25039c588ea27a3403a88f10600de291d18cf21274a707010198b3400a0d5d0220a428687122d,
  0x252c3506835000030b98240522184b92c10a0c80000119c0a01400003c718b98182e8004191483065240702b78e098528961e84f82480e00044cc19480480a4008d8228aac6280e9b4038000010305d07681e06c718b9824,
  0x6560a4430f20305d0008972582c4311887900f4000182e80a00f0135f60380607640ea1d090da26d5b6b7d7238c2640aaee0483081b0f20445cd7e1890020ac1309616c2f4a037927a4f8528320325423b1baae730499117,
  0x6000303b20706a490a5914a580f80c8972580f447803070474203340c604531aa201c0001a8d815e0600700c0eca1c0f1c62e65d0008a5150b09e293d07c0000700c6000781b1c62e6090611f54c80884c8135f6055770b0,
  0x2e66a809afb40e09014886044bc8818161323091c2ee06c3c80328704e0a0070011a023c41803056474578d82964513752c0ae0e02001e0000040c17403c04ce30365f65cc120990443c80a827052bc9770862063a00b00e,
  0x6a064a812478e098a88cb12c2f49f4763740e2b7d72ae730499117252c350681e000328ba8380000041a8ed1562c41a8002e66a81b0241847d532022132bc91c2ee160cac7902910c005800972582c4311887900d400076,
  0x56098000760025cc12099044018610295e4a1c43238206bb80b01e14a1d41a93d27cf148e8d804c078004ea9ec0081a800074009500090040003b17335404d7da0700c8486d136132090610225e48e1770361e4bf00081e,
  0x5420dd893251b2768f805502c62c231e51da29c3a8be089134aa823678148938bb3481387d82b0000783b28706a304779c63540505d2f753a05550837624c946c9f008c780b909a07e0042d0ed01c4f9e2c4b12c3610403c,
  0x64a365792d220062c901fe616780b909a1da0a0070967368200482b1c61e8558217911405b8bb294491c6bd00e403c0001e38c0503b00e04c21d438351820054e83f0b403da7805050259cda0801297ca99513542e97b815,
  0x2aa03c0000103c7182d014354118768ba3cabdc07868042010f08ca0542f8aa80f0000040f05a1da098a880f1005d45880f0001d94383503c304009c653a0fc2d02601ed3c029532a221c0aaa106ec48231e53540505d2f7,
  0x5a462c231e507ea1c1a8c11d460c008ab25008c58b3c24e4a4478890224c86039e1b0821a780908a0845dceb9d80119c1a7022000ed1f00aa058d204e1f60840001a0fa0780000e0020a007948306030188ed0342587f0ff,
  0x5420dd890463ca0505d2f764a365792d220062c901fe6167c0f017201e0780703107e60c0092414e454970ca6664a4498a618006c69878176e35e80720360000781e01c0c51917338c0505d2f753a05550837624c946caf2,
  0x624c957b8d90360447d1872e0d4810021176010d003b67082275b8408a0440017338c118f02a101e0780712726a0d05b88f040438100003461387d82100003c0f00e0628c8b9a8706a3040d9830222f8088002e67194e815,
  0x5ee05550837624c946c9a0076820b80011f4d48ab9da3e01540b1af9a83c022b846721b0118009d63a875d09036000078110b4030b98764640440000f03c03800831306a1d190352e63a8778c138ca755081402a0fc1b8ba,
  0x3540505d2f753a05550837624c946c80f03c0382d0313060fc340040023e8c3970340d499c0260400841181b0020000781e01c0440305a06260c340a719444466026000044031c602803c0f00e0b40c43400453a0fcd50ba,
  0xd0168021e101e078070313062f8aaa7e1569d05884c0eb11410000002044031c63540505d2f7316480ff29d02aa841bb1264a3643405a0087840781e01c0c4c183f6700985f0ab0689d0589290ea4ce3581b000044031c6,
  0x40701a12c2d80501e260434a011f1409d1c90dd19c6a1d600f0000046f01801c0000700f03c044031c60b4a741883f306004100260362f99e0ab002000088060b41a00781e01c3b8be82024829c1782000000408806,
  0x2ac419a581a000044071830f606c000010224c00d1420ccf322e1cc034000b98b788e2a40d00001c445d28830300000880e21a03c8f8a04e84446e87511e1847d1872e0f3807800002468031c60286a8230ba3cabdc8d811,
  0x7e0dc5d33c624c957b82c1b23ec100000220380080f0d02ec8695730e5c00c0a453aa840a1aa08c2a80a8371745ccb91e53c0c4992af711a364c59da3e0bc8900555a47f88030b0e40685181b0ec0fc7d82d05801e8d85d,
  0x4260d4388506a3604c0c17af0fc5400f000038088841fc0840001101c004980dd162554a40b43069b8638200000040880e01e1a09810d0341b4480dd11620c558203547185202e74ae486701a000038b99c653aa840a015,
  0x1745cc601e53c0bdc198a601a4380f00d0000380081121a03c5d8682600685b00a03c5d4019400403e8d415730e5c1d64401485554eaa10286a8230aa02a0dc5d1732e4794f031264abdc468d9316bc8902d23fc40185872,
  0x154a1c0a83f06e2e8b91e53c00d487057624c957b88d1a2298181061b2094c59355fc07c7d80b01041416c8d0160000880a03c0e00800001c03c539242825407d1a82ae61e15021306214598d7156eb0522a10286a823010,
  0xd0068d52320267181b0a42eabec791cc40f182021bc0160000080e0221a0980bb306504a817338c0cc230382e47811888d948fc45501a0000440700101e29cc1810222034588b3248542118a01482ec3429d542050d5046,
  0x17a8486d136adb5beb91aa026bed03a8706a4f41b0f25f85409212f8ec0c8dd5739824c88b92961a834068000220380795001a02c458210140781c8c387a02c0000e022034078a7282540c18b1020444058cc19c0e4618bb,
  0x380880b0b4018060762e68c805003354034868a412250009afb40ea1c1a93d132090610225e48e17702910c09c97c761862940281967a0c82a01d010158028000221680300c0ec5cd1900a006264120c2044bc91c2ee,
  0x50e8e06d03526c4f40280821a54053c9d2222288b0bb02e0140000101c0140585a00c4c0b99aa14807088818176340418ce23ee48040000020440700b0b40189800c0ec5cd191aa16c028a000d21a290028c972447c17005,
  0x1847d532022132bc91c2ee160cac040064243689b56dadf5c806076026bed03a8706a4f5193002a049053c760652745201c2b55cd0547980c6200580000a5f4bf8bb0100000880e016168061730480880307646430979212,
  0x19215de48c301e000008050b4019090da26d5b6b7d722b55ceba57617659cb99aa06c090611f54c80884caf2470bb85832b0100303b28706a4f4790135f64c0dd20979344ebb90442e47a0080f0000440705a2e66a81b024,
  0x5f84c014a3201603c2fc9d93e324a13f11dc4305dd1b02e02c00005022038060760b45ccd50135f681c0594706c090611f54c80884caf2470bb85832b0103a00328706a4f477a3204e2900e05e17647cb380f9031d82009c,
  0x6c7d51c0351e49917713d160cac0400b0140340180f87d12452c3f0320c84c0ee05c02c000052ce5a45d80f000004088050b45ccd5036048308faa64044265792385dc2c1958080181d809afb40e0194383527a8486d136,
  0x18034ca7b92008000b98064640300001100a02c071a01fe60c6e81014e490b397d0080cc35173048264111aa184bc8098123ea8e17dbcd4c8bd503a17210fe0e10040000440285a0185cc120990440183b1aa46430979287,
  0x220380f00c0ec22c3d80c0000145da9d542050d501506e2e9893255ee364ed1f05e41556901634946a8d9a701a0000580e0220148f8a04e86807f8dd306490538ca0202cc6b8930080e0061c653aa84d504607e780870a6,
  0x19131144d219f21640800002202c09183008034e300c0d02d8050102ea00ca00200200000700b0220040200d38c030170a40d04c0420121163fc5b00a2aa50063b92024000058b51081d8d41570360845b09c6f20480000b,
  0x100a41713050a0090b9587e467d5c0c86fd40a808e50040000080b01c010069c62e60483428706a4f4778ea026bed03836048308faa640442640aaee160cac040e80520b8521301760402f06d00ea159b0f642e101f94e6,
  0x38c5cc120c23ea99011099026bec0aaee160cac040f201e0b8341300e2231e600700000405805008034090a438c0884c8135f6055770e817681c2f0071ec100048103466a0b986850e0d49e8ef1d40d8120c23ea9905832b,
  0x10000010030091100380000a5f40400d0267181b2fb2e60904c82202a309771f516099195804000014b380f01a7181b0f200600005811008034e30a405c030091830203e8038020145d40194010a1800100000201006836,
  0x40124e81a0000440100493e060000020060440243e02e0000880b01c22c0b00000404401c5802a000023f1028000010038c004c0000b1a60480000400400e2281000002ca780f000004980010000147700900000c023cc,
  0x282044070000140780b80a00002c1080b000038198040000100186600600002002098008000037ae0880000b00a6800280000800de682000002cf481f00000c010118b40440000b49c0740000b4fc0700001194206c00011,
  0x2a00040000a0021a002816306018e31aa01e2bca101d18002c00008284074080a5150088648ce02a04c058042820700601b010000040a80205440a0c919c0380580800004010124020000c181f1503246c01204027801004,
  0xa0600080000800800942006524039410380640080000c008e60020000140b80600000406005000004b9804000004e3001000004068010000043400200000404801000028041220021a00300502c0100580715004008802,
  0xa0180100700600473801000008022510040000118000e0000280427a014000061860180000100401c010000060140d00500000c0080202601800001282004000012a000c00001
]
private def tree0RR : CTree := CTree.leaf 11 11 2047 63 2319 96 (tags0RR_0 ++ tags0RR_1 ++ tags0RR_2 ++ tags0RR_3 ++ tags0RR_4) (chunks0RR_0 ++ chunks0RR_1 ++ chunks0RR_2 ++ chunks0RR_3 ++ chunks0RR_4 ++ chunks0RR_5 ++ chunks0RR_6 ++ chunks0RR_7 ++ chunks0RR_8 ++ chunks0RR_9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem check0RR : checkSymTree 480904 1755936 autsM0RR autsA0RR autsB0RR specs0RR (cubeToCls [(136, true), (155, true), (43, true), (29, false), (99, false)]) tree0RR = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0RR : Refutes (480904, 1755936, [(136, true), (155, true), (43, true), (29, false), (99, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(136, true), (155, true), (43, true), (29, false), (99, false)] hc specs0RR tree0RR autsMOK0RR autsAOK0RR autsBOK0RR check0RR

private theorem close0R : Refutes (480904, 1755936, [(155, true), (43, true), (29, false), (99, false)]) :=
  splitEdge (i := 136) (by decide) close0RL close0RR

private theorem close0 : Refutes (480904, 1755936, [(43, true), (29, false), (99, false)]) :=
  splitEdge (i := 155) (by decide) close0L close0R


-- 分割の二進数の評価と、検証器での辺の順序に沿った評価とを対応させる。
private theorem score_eq_fold (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      scoreFromPerm G σ acc xs = xs.foldl (fun a pr =>
        2 * a + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) acc
  | [], _ => rfl
  | _ :: xs, acc => score_eq_fold G σ xs _

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro G inst hm hmin hc
  rcases hm with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩
  have h : Model 480904 1755936 G :=
    ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩
  refine close0 G h ?_ ?_
  · intro τ hτ
    rw [score_eq_fold, score_eq_fold]
    exact hmin τ hτ
  · exact hc

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4.closes
