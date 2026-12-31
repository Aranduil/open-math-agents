import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Refute the pinned graph cases with packed SAT certificates. -/
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
open Finset SimpleGraph

private def column (j : Nat) : Nat := j * (j - 1) / 2
private def mWord : Nat := 45390496
private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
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
private def auto8 : List Nat := [1732584208, 1417032193, 1164387073]
private def auto7 : List (Nat × List Nat) := [
  (944204, [106119696, 90452256, 90390816]),
  (1714691, [90390816]),
  (35616, [106119696, 106177296, 106054416, 106112016, 106050576, 101986896, 101925456, 101983056, 101860176, 101917776, 101856336, 90452481, 90391041, 90448641, 90325761, 90383361, 90321921, 84161121, 84099681, 84157281, 84034401, 84092001, 84030561, 23343621, 23282181, 23339781, 23216901, 23274501, 23213061, 17052261, 16990821, 17048421, 16925541, 16983141, 16921701, 5517846, 5456406, 5514006, 5391126, 5448726, 5387286, 1323606, 1262166, 1319766, 1196886, 1254486, 1193046]),
  (101152, [106119696, 106177296, 106054416, 106112016, 106050576, 17052261, 16990821, 17048421, 16925541, 16983141, 16921701]),
  (166688, [106119696, 101986896, 101925456]),
  (232224, [106119696]),
  (428832, [106177296, 101986896, 101983056]),
  (494368, [106177296]),
  (1116960, [90452496, 106119696, 90391056, 106177296, 90448656, 106054416, 90325776, 106112016, 90383376, 106050576, 90321936, 70668576, 54939936, 70607136, 54878496, 70653216, 54924576, 70346016, 54617376, 70587936, 54859296, 70342176, 54613536, 69620016, 38162736, 69558576, 38101296, 69604656, 38147376, 69297456, 37840176, 69539376, 38082096, 69293616, 37836336, 52842816, 37114176, 52781376, 37052736, 52827456, 37098816, 52520256, 36791616, 52762176, 37033536, 52516416, 36787776, 101986896, 23343696, 101925456, 23282256, 101983056, 23339856, 101860176, 23216976, 101917776, 23274576, 101856336, 23213136, 85209696, 22295136, 85148256, 22233696, 85205856, 22291296, 85082976, 22168416, 85140576, 22226016, 85079136, 22164576]),
  (1149728, [106119696, 106177296, 106054416, 106112016, 106050576, 101986896, 101925456, 101983056, 101860176, 101917776, 101856336]),
  (1248032, [106119696, 38082096, 37836336, 37033536, 36787776, 101986896, 101925456]),
  (1280800, [106119696, 101986896, 101925456]),
  (1510176, [106177296, 101986896, 101983056]),
  (1542944, [106177296, 101986896, 101983056]),
  (117536, [106177296]),
  (183072, [90321921]),
  (248608, []),
  (445216, [106177296]),
  (477984, [106177296, 68563536, 68559696]),
  (510752, [106177296]),
  (576288, [106177296, 90452481, 90448641]),
  (641824, [106177296]),
  (707360, []),
  (772896, []),
  (1166112, [106177296]),
  (1231648, [90321921]),
  (1264416, [90321936, 69604656, 38082096]),
  (1297184, []),
  (1493792, [106177296]),
  (1526560, [106177296]),
  (1559328, [106177296]),
  (1624864, [106177296, 90452481, 90448641]),
  (1690400, [106177296]),
  (1755936, []),
  (1788704, [69604656]),
  (1821472, []),
  (125728, [106119696]),
  (256800, [106119696]),
  (387872, []),
  (453408, [90321921]),
  (486176, [90321936]),
  (518944, []),
  (846624, [106119696, 90452481, 90391041]),
  (912160, [106119696]),
  (1174304, [106119696]),
  (1305376, [106119696]),
  (1436448, []),
  (1501984, [90321921]),
  (1534752, [90321936]),
  (1567520, []),
  (63648, [106177296, 106119456, 106107936, 106053936, 106042416, 105984576, 105980736, 5517846, 5514006, 5456166, 5444646, 5390646, 5379126, 5321286, 5317446]),
  (129184, [106177296]),
  (260256, [106119456]),
  (456864, [106177296, 105984576, 105980736]),
  (522400, [106177296]),
  (1013920, [90452496, 106177296, 90448656, 106119456, 90390816, 106107936, 90379296, 106053936, 90325296, 106042416, 90313776, 105984576, 90255936, 105980736, 90252096]),
  (1046688, [106177296, 106119456, 106107936, 106053936, 106042416, 105984576, 105980736]),
  (1112224, [106177296, 106119456, 106107936, 106053936, 106042416, 105984576, 105980736]),
  (1177760, [106177296]),
  (1308832, [106119456]),
  (39584, [105194256, 106119456, 104141856, 105009456, 103028016, 103895616, 101918016, 102843216, 101856336, 5517846, 4530966, 5456166, 3478566, 4346166, 2364726, 3232326, 1254726, 2179926, 1193046]),
  (105120, [105194256]),
  (236192, [106119456]),
  (432800, [105194256]),
  (498336, [105194256]),
  (891552, [103028016]),
  (1022624, [106119456]),
  (2038432, [105194256, 106119456, 104141856, 105009456, 103028016, 103895616, 101918016, 102843216, 101856336]),
  (2071200, [105194256, 106119456, 104141856, 105009456, 103028016, 103895616, 101918016, 102843216, 101856336]),
  (55968, [105194256, 5517846, 4530966]),
  (121504, [105194256]),
  (187040, []),
  (252576, []),
  (449184, [105194256]),
  (481952, [105194256, 90390816, 87430176, 73552176, 69604656, 55665216, 51717696, 37839696, 34879056, 20075616, 19088736]),
  (514720, [105194256]),
  (580256, []),
  (645792, []),
  (711328, []),
  (776864, []),
  (842400, []),
  (907936, []),
  (973472, []),
  (1006240, [69604656]),
  (1039008, []),
  (1628832, [105194256]),
  (1759904, []),
  (2022048, [105194256]),
  (64160, [106119456, 5517846, 5456166]),
  (129696, []),
  (260768, [106119456]),
  (326304, []),
  (391840, []),
  (457376, []),
  (522912, []),
  (850592, [106119456]),
  (916128, []),
  (1014432, [90452496, 106119456, 90390816]),
  (1047200, [106119456]),
  (1112736, [106119456]),
  (1178272, []),
  (1309344, [106119456]),
  (1374880, []),
  (1440416, []),
  (48032, [105198096, 106177296, 105194256, 5517846, 4534806, 5514006, 4530966]),
  (113568, [105198096, 106177296, 105194256]),
  (179104, [105198096]),
  (244640, [105198096]),
  (441248, [105198096, 106177296, 105194256]),
  (506784, [105198096, 106177296, 105194256]),
  (572320, [106177296]),
  (637856, [106177296]),
  (703392, []),
  (768928, []),
  (1620896, [105198096, 106177296, 105194256]),
  (1686432, [105198096, 106177296, 105194256]),
  (1751968, [105198096]),
  (1817504, [105198096]),
  (63920, [106119696, 106180896, 106119456, 106042416, 105980976, 106042176, 105980736, 5517846, 5456406, 5517606, 5456166, 5379126, 5317686, 5378886, 5317446]),
  (129456, [106119696]),
  (260528, [106119696, 106180896, 106119456]),
  (391600, [106042416]),
  (522672, [106180896]),
  (1014192, [90452496, 106119696, 90391056, 70668816, 54940176, 70607376, 54878736, 106180896, 90452256, 106119456, 90390816, 70668576, 54939936, 70607136, 54878496, 106042416, 90313776, 105980976, 90252336, 35017776, 19289136, 34956336, 19227696, 106042176, 90313536, 105980736, 90252096, 35017536, 19288896, 34956096, 19227456, 70391376, 54662736, 70329936, 54601296, 34879056, 19150416, 34817616, 19088976, 70391136, 54662496, 70329696, 54601056, 34878816, 19150176, 34817376, 19088736]),
  (1046960, [106119696, 106180896, 106119456, 106042416, 105980976, 106042176, 105980736]),
  (1112496, [106119696, 106180896, 106119456, 106042416, 105980976, 106042176, 105980736]),
  (1178032, [106119696]),
  (1309104, [106119696, 106180896, 106119456]),
  (102176, [90452496, 106119696, 90391056, 106177296, 90448656, 106054416, 90325776, 106112016, 90383376, 106050576, 90321936, 106181121, 90452481, 106119681, 90391041, 106177281, 90448641, 106054401, 90325761, 106112001, 90383361, 106050561, 90321921, 17052261, 1323621, 16990821, 1262181, 17048421, 1319781, 16925541, 1196901, 16983141, 1254501, 16921701, 1193061, 17052246, 1323606, 16990806, 1262166, 17048406, 1319766, 16925526, 1196886, 16983126, 1254486, 16921686, 1193046]),
  (233248, [106119696, 106181121, 106119681]),
  (495392, [106177296, 106181121, 106177281]),
  (1150752, [90452496, 106119696, 90391056, 106177296, 90448656, 106054416, 90325776, 106112016, 90383376, 106050576, 90321936, 106181121, 90452481, 106119681, 90391041, 106177281, 90448641, 106054401, 90325761, 106112001, 90383361, 106050561, 90321921]),
  (1281824, [106119696, 106181121, 106119681]),
  (1543968, [106177296, 106181121, 106177281]),
  (249632, [90321936, 106181121, 90321921]),
  (511776, [106177296, 106181121, 106177281]),
  (642848, [90452496, 106177296, 90448656, 106181121, 90452481, 106177281, 90448641]),
  (773920, [106181121]),
  (1298208, [90321936, 106181121, 90321921]),
  (1560352, [106177296, 106181121, 106177281]),
  (1691424, [90452496, 106177296, 90448656, 106181121, 90452481, 106177281, 90448641]),
  (1822496, [106181121]),
  (519968, [90321936, 106181121, 90321921]),
  (913184, [90452496, 106119696, 90391056, 106181121, 90452481, 106119681, 90391041]),
  (1568544, [90321936, 106181121, 90321921]),
  (2065568, [106177296, 106119456, 106107936, 106053936, 106042416, 105984576, 105980736, 105198081, 105194241, 105074721, 105055521, 105009201, 104990001, 104870481, 104866641, 104153346, 104141826, 104091666, 104072466, 103895106, 103875906, 103825746, 103814226, 103104771, 103093251, 103043091, 103023891, 102846531, 102827331, 102777171, 102765651, 102052356, 102048516, 101928996, 101909796, 101863476, 101844276, 101724756, 101720916, 100938261, 100934421, 100876581, 100865061, 100811061, 100799541, 100741701, 100737861]),
  (509088, [106177296, 105198081, 105194241]),
  (1033376, [106177296]),
  (2081952, [106177296, 105198081, 105194241]),
  (255136, [106119456, 90313776, 90252096]),
  (517280, []),
  (1041568, [106119456]),
  (1303712, [106119456, 90313776, 90252096]),
  (1565856, []),
  (2090144, [106119456]),
  (255648, [106119456, 105198081, 105074721, 104153346, 104091666]),
  (517792, [105198081]),
  (1042080, [106119456]),
  (636064, [106177296, 90390816, 90379296, 90325296, 90313776, 105984576, 105980736]),
  (767136, [105984576]),
  (1029280, [106177296, 105984576, 105980736]),
  (1684640, [106177296, 90390816, 90379296, 90325296, 90313776, 105984576, 105980736]),
  (1815712, [105984576]),
  (521376, [106177296, 90255936, 90252096]),
  (783520, [90313776]),
  (1045664, [106177296]),
  (1832096, [90313776]),
  (104096, [90390816, 105194241, 73551921, 87430146, 55664706, 69600531, 37773651, 51709476, 19944036, 33822261, 2179941, 16983366, 1193046]),
  (235168, [33822261]),
  (497312, [105194241]),
  (628384, [69600531]),
  (759456, []),
  (890528, []),
  (1021600, []),
  (1676960, [105194241]),
  (1808032, []),
  (2070176, [105194241]),
  (251552, [69600531]),
  (513696, [105194241]),
  (775840, [69600531]),
  (906912, []),
  (1037984, []),
  (1693344, [105194241]),
  (1824416, []),
  (2086560, [105194241]),
  (243360, []),
  (505504, []),
  (636576, [90390816]),
  (767648, []),
  (898720, []),
  (1029792, []),
  (1291936, []),
  (1685152, [90390816]),
  (1816224, []),
  (1947296, []),
  (259744, []),
  (521888, []),
  (784032, []),
  (915104, [90390816]),
  (1046176, []),
  (1308320, []),
  (1832608, []),
  (112544, [106177296, 105198081, 105194241]),
  (243616, [105198081]),
  (505760, [106177296, 105198081, 105194241]),
  (636832, [106177296]),
  (767904, []),
  (1685408, [106177296, 105198081, 105194241]),
  (1816480, [105198081]),
  (1047712, [90452496, 106177296, 90448656, 106119456, 90390816, 106107936, 90379296, 106053936, 90325296, 106042416, 90313776, 105984576, 90255936, 105980736, 90252096]),
  (237216, [90452496, 106119456, 90390816]),
  (499360, []),
  (1023648, [106119456]),
  (1285792, [90452496, 106119456, 90390816]),
  (1547936, []),
  (2072224, [106119456]),
  (515744, [90390816]),
  (777888, [90452496]),
  (1040032, []),
  (1564320, [90390816]),
  (1048224, [90452496, 106119456, 90390816]),
  (233376, [16921701]),
  (495520, [106177296]),
  (626592, [106177296, 17052261, 17048421]),
  (757664, []),
  (1150880, [90452496, 106177296, 90448656]),
  (1281952, []),
  (1544096, [106177296]),
  (1675168, [106177296]),
  (1806240, []),
  (249760, []),
  (511904, [106177296]),
  (642976, [90452496, 106177296, 90448656]),
  (774048, []),
  (1298336, []),
  (1560480, [106177296]),
  (241568, [90448656]),
  (372640, [90452496]),
  (503712, []),
  (765856, []),
  (896928, []),
  (1290144, [90448656]),
  (1421216, [90452496]),
  (1552288, []),
  (1814432, []),
  (1945504, []),
  (520096, []),
  (782240, [90448656]),
  (913312, [90452496]),
  (1568672, []),
  (507808, [90452496, 106177296, 90448656]),
  (2065840, [106119696, 106180896, 106119456, 106042416, 105980976, 106042176, 105980736, 100938261, 100876821, 100938021, 100876581, 100799541, 100738101, 100799301, 100737861]),
  (509360, [106180896]),
  (771504, [106180896, 67514901, 67514661]),
  (1033648, [106180896]),
  (1557936, [106180896]),
  (1820080, [106180896]),
  (2082224, [106180896]),
  (255408, [106119696, 106180896, 106119456, 90313776, 90252336, 90313536, 90252096]),
  (517552, [106180896]),
  (1041840, [106119696, 106180896, 106119456]),
  (1303984, [106119696, 106180896, 106119456, 90313776, 90252336, 90313536, 90252096]),
  (1566128, [106180896]),
  (2090416, [106119696, 106180896, 106119456]),
  (1279920, [106119696, 106180896, 106119456, 100938261, 100876821, 100938021, 100876581]),
  (1542064, [106180896, 100938261, 100938021]),
  (509872, [106180896, 67514901, 67514661]),
  (1296304, [106180896]),
  (1558448, [106180896]),
  (1820592, [106180896]),
  (255920, [106119696, 106180896, 106119456]),
  (518064, [106180896]),
  (1304496, [106119696, 106180896, 106119456]),
  (1566640, [106180896]),
  (382384, [90390816, 106042416, 90252096]),
  (447920, [90391056, 70668801, 54878721]),
  (513456, []),
  (775600, [34866771]),
  (1037744, [106042416]),
  (1430960, [90390816, 106042416, 90252096]),
  (1496496, [90391056]),
  (1562032, []),
  (521648, [90252096]),
  (914864, [106119696, 90452256, 90390816]),
  (980400, [90452496, 106119696, 90391056, 70668801, 54940161, 70607361, 54878721]),
  (1045936, [106119696]),
  (1963440, [106119696, 90452256, 90390816]),
  (366512, [33633861]),
  (497584, [33633861]),
  (1152944, [106119696, 90452256, 90390816]),
  (1218480, [90452496, 106119696, 90391056, 70668801, 54940161, 70607361, 54878721]),
  (1284016, [106119696]),
  (1415088, []),
  (1480624, [54878721]),
  (1546160, []),
  (251824, []),
  (382896, [90390816]),
  (513968, []),
  (645040, [90452256]),
  (776112, []),
  (1300400, []),
  (1431472, [90390816]),
  (1497008, [90391056, 70668801, 54878721]),
  (1562544, []),
  (1693616, [90452256]),
  (1047984, [90452496, 106119696, 90391056, 106180896, 90452256, 106119456, 90390816, 106042416, 90313776, 105980976, 90252336, 106042176, 90313536, 105980736, 90252096]),
  (237488, [90452496, 106119696, 90391056, 106180896, 90452256, 106119456, 90390816]),
  (499632, [106180896]),
  (1286064, [90452496, 106119696, 90391056, 106180896, 90452256, 106119456, 90390816]),
  (1548208, [106180896]),
  (516016, [90391056, 106180896, 90390816]),
  (778160, [90452496, 106180896, 90452256]),
  (1564592, [90391056, 106180896, 90390816]),
  (1031392, [106177296, 106181121, 106177281]),
  (1047776, [90452496, 106177296, 90448656, 106181121, 90452481, 106177281, 90448641]),
  (499424, [105194256, 106181121, 105194241]),
  (1023712, [106181121]),
  (2072288, [105194256, 106181121, 105194241]),
  (515808, [105194256, 106181121, 105194241]),
  (1040096, [106181121]),
  (507616, [90452496, 106181121, 90452481]),
  (1031904, [106181121]),
  (1048288, [90452496, 106181121, 90452481]),
  (507872, [90452496, 105198096, 73740816, 88486416, 72757776, 106177296, 90448656, 105194256, 73736976, 88482576, 72753936, 106181121, 90452481, 105198081, 73740801, 88486401, 72757761, 106177281, 90448641, 105194241, 73736961, 88482561, 72753921]),
  (2067824, [105197856, 106119681, 104153121, 105074946, 104091666, 102827331, 101844051, 102765876, 100799316, 101721141, 100737861]),
  (511344, [105197856]),
  (1035632, []),
  (257392, [106119681, 38864451, 38802996]),
  (519536, []),
  (1043824, [106119681]),
  (1305968, [106119681]),
  (257904, [105197856, 106119681, 104153121, 105074946, 104091666]),
  (520048, [105197856]),
  (2071920, [106119681, 102827331, 102765876]),
  (515440, [90391041]),
  (1039728, []),
  (1564016, [90391041]),
  (1047920, [90452496, 106119681, 90391041]),
  (499568, [33633861]),
  (1286000, [90452496, 106119681, 90391041]),
  (1548144, []),
  (515952, [90391041]),
  (778096, [90452496]),
  (1564528, [90391041]),
  (2072048, [105198096, 106180896, 105197856, 102827331, 101844291, 102827091, 101844051]),
  (515568, [105198096, 106180896, 105197856]),
  (1039856, [106180896]),
  (507376, [90452496, 106180896, 90452256, 34616916, 18888276, 34616676, 18888036]),
  (1031664, [106180896]),
  (1048048, [90452496, 106180896, 90452256]),
  (507888, [90452496, 105198096, 73740816, 88486416, 72757776, 106180896, 90452256, 105197856, 73740576, 88486176, 72757536]),
  (779380, [106180896, 103961601, 103960641, 103896066, 103895106, 105918996, 105918756]),
  (779892, [106180896, 50618901, 50618661]),
  (906868, [102974721]),
  (783988, [103961601]),
  (915060, [90452256]),
  (765812, [72749616, 50422341, 16990821]),
  (1814388, [105197856]),
  (2072056, [105198096, 106119696, 104153616, 105075216, 104092176, 106180896, 105197856, 106119456, 104153376, 105074976, 104091936, 106181121, 105198081, 106119681, 104153601, 105075201, 104092161, 106180641, 105197601, 106119201, 104153121, 105074721, 104091681, 106180866, 105197826, 106119426, 104153346, 105074946, 104091906, 106180626, 105197586, 106119186, 104153106, 105074706, 104091666, 102827331, 101844291, 102765891, 100799811, 101721411, 100738371, 102827091, 101844051, 102765651, 100799571, 101721171, 100738131, 102827316, 101844276, 102765876, 100799796, 101721396, 100738356, 102826836, 101843796, 102765396, 100799316, 101720916, 100737876, 102827061, 101844021, 102765621, 100799541, 101721141, 100738101, 102826821, 101843781, 102765381, 100799301, 101720901, 100737861]),
  (515576, [105198096, 90391056, 87441936, 73617936, 70668816, 55861776, 54878736, 106180896, 105197856, 90390816, 87441696, 73617696, 70668576, 55861536, 54878496, 106181121, 105198081, 90391041, 87441921, 73617921, 70668801, 55861761, 54878721, 106180641, 105197601, 90390561, 87441441, 73617441, 70668321, 55861281, 54878241, 106180866, 105197826, 90390786, 87441666, 73617666, 70668546, 55861506, 54878466, 106180626, 105197586, 90390546, 87441426, 73617426, 70668306, 55861266, 54878226]),
  (1039864, [70668816, 106180896, 70668576, 106181121, 70668801, 106180641, 70668321, 106180866, 70668546, 106180626, 70668306]),
  (1048056, [90452496, 106119696, 90391056, 70668816, 54940176, 70607376, 54878736, 106180896, 90452256, 106119456, 90390816, 70668576, 54939936, 70607136, 54878496, 106181121, 90452481, 106119681, 90391041, 70668801, 54940161, 70607361, 54878721, 106180641, 90452001, 106119201, 90390561, 70668321, 54939681, 70606881, 54878241, 106180866, 90452226, 106119426, 90390786, 70668546, 54939906, 70607106, 54878466, 106180626, 90451986, 106119186, 90390546, 70668306, 54939666, 70606866, 54878226]),
  (1047788, [90452496, 106119456, 90390816, 106177281, 90448641, 106053681, 90325041, 106107906, 90379266, 105984066, 90255426, 106038291, 90309651, 105914691, 90186051, 105972516, 90243876, 105910836, 90182196]),
  (515820, [90390816, 105194241, 73551921, 87430146, 55664706, 69600531, 37773651, 51709476, 19944036, 33822261, 2179941, 16983366, 1193046])
]
lemma filter_card_eq_of_equiv
    (σ : Fin 24 ≃ Fin 24) {S : Finset (Fin 24)} (hS : ∀ x, σ x ∈ S ↔ x ∈ S)
    {p q : Fin 24 → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x ∈ S, (p x ↔ q (σ x))) :
    (S.filter p).card = (S.filter q).card := by
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨(hS x).mpr hx.1, (hpq x hx.1).mp hx.2⟩
  · intro x _ y _ hxy
    exact σ.injective hxy
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨σ.symm y, Finset.mem_filter.mpr ⟨(hS (σ.symm y)).mp (by simpa using hy.1), ?_⟩, by simp⟩
    exact (hpq (σ.symm y) ((hS (σ.symm y)).mp (by simpa using hy.1))).mpr (by simpa using hy.2)

lemma degree_comap {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (σ : Fin 24 ≃ Fin 24) (v : Fin 24) :
    let G' := G.comap σ
    letI : DecidableRel G'.Adj := inferInstance
    G'.degree v = G.degree (σ v) := by
  intro G'
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact σ.injective hxy
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨σ.symm y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa [G'] using hy), by simp⟩

lemma isNClique_comap {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) {k : ℕ} {S : Finset α}
    (h : (G.comap f).IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact h.1 ha hb (fun hab => hxy (congrArg f hab))

lemma isNClique_compl_comap {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) {k : ℕ} {S : Finset α}
    (h : (G.comap f)ᶜ.IsNClique k S) : Gᶜ.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have hne : a ≠ b := fun hab => hxy (congrArg f hab)
  have hadj := h.1 ha hb hne
  rw [SimpleGraph.compl_adj] at hadj ⊢
  exact ⟨hxy, hadj.2⟩

private def vertex (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private def edgeVar (i j : Nat) : Nat :=
  let lo := min i j
  let hi := max i j
  if i = j then 0 else (lo * (47 - lo)) / 2 + (hi - lo - 1)

private def readEdge (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (i j : Nat) : Bool :=
  decide (G.Adj (vertex i) (vertex j))

private def allPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ allPairs xs

private def orderedEdges : List (Nat × Nat) := allPairs (List.range 24)

private theorem edgeVar_pos (i j : Fin 24) (hne : i ≠ j) :
    orderedEdges[edgeVar i.val j.val]? = some (min i.val j.val, max i.val j.val) := by
  have checked : ∀ i j : Fin 24, i ≠ j →
      orderedEdges[edgeVar i.val j.val]? = some (min i.val j.val, max i.val j.val) := by
    decide +kernel
  exact checked i j hne

private def assignment (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (v : Nat) : Bool :=
  match orderedEdges[v]? with
  | none => false
  | some (i, j) => readEdge G i j

private theorem vertex_val (i : Fin 24) : vertex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem assignment_edge (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (i j : Fin 24) (hne : i ≠ j) :
    assignment G (edgeVar i.val j.val) = decide (G.Adj i j) := by
  rw [assignment, edgeVar_pos i j hne]
  by_cases h : i.val ≤ j.val
  · simp [readEdge, min_eq_left h, max_eq_right h, vertex_val]
  · have h' : j.val ≤ i.val := by omega
    simp only [readEdge, min_eq_right h', max_eq_left h', vertex_val]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using G.adj_comm j i)

private def packBits : List Nat → Nat
  | [] => 0
  | v :: vs => bit v ||| packBits vs

private def clause (p n : List Nat) : Nat × Nat := (packBits p, packBits n)

private theorem pack_mem {xs : List Nat} {v : Nat} (hv : v ∈ xs) :
    (packBits xs).testBit v = true := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
    rw [packBits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hv with rfl | ht
    · exact Or.inl (by simp [testBit_bit])
    · exact Or.inr (ih ht)

private theorem clause_pos {a : Nat → Bool} {p n : List Nat} {v : Nat}
    (h : v ∈ p) (hv : a v = true) : sat a (clause p n).1 (clause p n).2 :=
  ⟨v, Or.inl ⟨pack_mem h, hv⟩⟩

private theorem clause_neg {a : Nat → Bool} {p n : List Nat} {v : Nat}
    (h : v ∈ n) (hv : a v = false) : sat a (clause p n).1 (clause p n).2 :=
  ⟨v, Or.inr ⟨pack_mem h, hv⟩⟩

private def selectK : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (selectK k xs).map (x :: ·) ++ selectK (k + 1) xs

private theorem selectK_spec {xs : List Nat} {k : Nat} {s : List Nat}
    (hs : s ∈ selectK k xs) (hn : xs.Nodup) : s.length = k ∧ s.Nodup ∧ s ⊆ xs := by
  induction xs generalizing k s with
  | nil =>
    cases k <;> simp_all [selectK]
  | cons x xs ih =>
    cases k with
    | zero => simp_all [selectK]
    | succ k =>
      simp only [selectK, List.mem_append, List.mem_map] at hs
      have htail := (List.nodup_cons.mp hn).2
      rcases hs with ⟨t, ht, rfl⟩ | hs
      · obtain ⟨hl, hd, hsub⟩ := ih ht htail
        refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun hx => (List.nodup_cons.mp hn).1 (hsub hx), hd⟩, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub hv)
      · obtain ⟨hl, hd, hsub⟩ := ih hs htail
        exact ⟨hl, hd, fun _ hv => List.mem_cons_of_mem _ (hsub hv)⟩

private def eList (u : Nat) (s : List Nat) : List Nat := s.map (edgeVar u)
private def pairVars (s : List Nat) : List Nat := (allPairs s).map (fun (i, j) => edgeVar i j)

private def span (start size : Nat) : List Nat := (List.range size).map (start + ·)
private def mRange : List Nat := span 2 8
private def aRange : List Nat := span 10 7
private def bRange : List Nat := span 17 7
private def rRange : List Nat := span 10 14
private def leftTail : List Nat := span 1 9

private def wEdge (w i j : Nat) : Bool :=
  i != j && w.testBit (column (max i j) + min i j)
private def wDegree (n w i : Nat) : Nat := ((List.range n).filter (wEdge w i)).length

private def pinnedClauses (first n w : Nat) : List (Nat × Nat) :=
  (allPairs (List.range n)).map fun (i, j) =>
    let v := edgeVar (first + i) (first + j)
    if wEdge w i j then clause [v] [] else clause [] [v]

private def cliqueClauses (xs : List Nat) (k : Nat) (positive : Bool) : List (Nat × Nat) :=
  (selectK k xs).map (fun s => if positive then clause (pairVars s) [] else clause [] (pairVars s))

private def positiveCo (u k : Nat) (xs : List Nat) : List (Nat × Nat) :=
  (selectK k xs).map fun sub => clause (eList u sub) []
private def negativeCo (u k : Nat) (xs : List Nat) : List (Nat × Nat) :=
  (selectK k xs).map fun sub => clause [] (eList u sub)

private def lowerClauses (vs : List Nat) (first w : Nat) (other : List Nat) : List (Nat × Nat) :=
  vs.flatMap fun u =>
    let d := wDegree 7 w (u - first)
    let need := 5 - d
    if need ≠ 0 ∧ need ≤ 7 then positiveCo u (8 - need) other else []

private def auxGroup (first w k : Nat) (other : List Nat) : List Nat → Nat → List (Nat × Nat) × Nat
  | [], next => ([], next)
  | u :: us, next =>
    let need := 6 - wDegree 7 w (u - first)
    if need = 0 then auxGroup first w k other us next
    else
      let left := (selectK k leftTail).map fun _ => clause [0] [0]
      let right := (selectK (8 - need) other).map fun _ => clause [0] [0]
      let (more, final) := auxGroup first w k other us (next + 1)
      (left ++ right ++ more, final)

private def baseGroups (a b : Nat) : List (List (Nat × Nat)) × Nat :=
  let auxA := auxGroup 10 a 8 bRange aRange 276
  let auxB := auxGroup 17 b 7 aRange bRange auxA.2
  ([
    cliqueClauses (List.range 24) 4 false,
    cliqueClauses (List.range 24) 5 true,
    cliqueClauses rRange 4 true,
    [clause [edgeVar 0 1] []],
    (eList 0 mRange).map (fun v => clause [] [v]),
    pinnedClauses 2 8 mWord,
    ((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).map
      (fun (i, j) => clause [] [edgeVar 1 i, edgeVar 1 j]),
    negativeCo 1 4 mRange,
    (eList 0 aRange).map (fun v => clause [v] []),
    (eList 0 bRange).map (fun v => clause [] [v]),
    pinnedClauses 10 7 a,
    pinnedClauses 17 7 b,
    negativeCo 1 4 aRange,
    bRange.flatMap (fun u => positiveCo u 8 leftTail),
    aRange.flatMap (fun u => clause (eList u leftTail) [] :: negativeCo u 8 leftTail),
    leftTail.flatMap (fun v => negativeCo v 9 rRange),
    mRange.flatMap (fun u =>
      let d := wDegree 8 mWord (u - 2)
      positiveCo u (15 - (6 - d)) rRange ++
        (selectK (15 - (7 - d)) rRange).map (fun s => clause (edgeVar 1 u :: eList u s) [])),
    lowerClauses aRange 10 a bRange,
    lowerClauses bRange 17 b aRange,
    auxA.1,
    auxB.1,
    (mRange.map (fun v => clause (eList v bRange) [])),
    ((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).flatMap (fun (i,j) =>
      (selectK 4 aRange ++ selectK 4 bRange).map (fun xs => clause [] (eList i xs ++ eList j xs)))
  ], auxB.2)

private def baseClauses (a b : Nat) : List (Nat × Nat) × Nat :=
  let groups := baseGroups a b
  (groups.1.flatten, groups.2)

private def symOrder : List (Nat × Nat) :=
  [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (17,18), (17,19), (17,20), (17,21), (17,22), (17,23), (2,17), (3,17), (4,17), (5,17), (6,17), (7,17), (8,17), (9,17), (1,17), (10,18), (11,18), (12,18), (13,18), (14,18), (15,18), (16,18), (18,19), (18,20), (18,21), (18,22), (18,23), (2,18), (3,18), (4,18), (5,18), (6,18), (7,18), (8,18), (9,18), (1,18), (10,19), (11,19), (12,19), (13,19), (14,19), (15,19), (16,19), (19,20), (19,21), (19,22), (19,23), (2,19), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (1,19), (10,20), (11,20), (12,20), (13,20), (14,20), (15,20), (16,20), (20,21), (20,22), (20,23), (2,20), (3,20), (4,20), (5,20), (6,20), (7,20), (8,20), (9,20), (1,20), (10,21), (11,21), (12,21), (13,21), (14,21), (15,21), (16,21), (21,22), (21,23), (2,21), (3,21), (4,21), (5,21), (6,21), (7,21), (8,21), (9,21), (1,21), (10,22), (11,22), (12,22), (13,22), (14,22), (15,22), (16,22), (22,23), (2,22), (3,22), (4,22), (5,22), (6,22), (7,22), (8,22), (9,22), (1,22), (10,23), (11,23), (12,23), (13,23), (14,23), (15,23), (16,23), (2,23), (3,23), (4,23), (5,23), (6,23), (7,23), (8,23), (9,23), (1,23), (10,11), (10,12), (10,13), (10,14), (10,15), (10,16), (2,10), (3,10), (4,10), (5,10), (6,10), (7,10), (8,10), (9,10), (1,10), (11,12), (11,13), (11,14), (11,15), (11,16), (2,11), (3,11), (4,11), (5,11), (6,11), (7,11), (8,11), (9,11), (1,11), (12,13), (12,14), (12,15), (12,16), (2,12), (3,12), (4,12), (5,12), (6,12), (7,12), (8,12), (9,12), (1,12), (13,14), (13,15), (13,16), (2,13), (3,13), (4,13), (5,13), (6,13), (7,13), (8,13), (9,13), (1,13), (14,15), (14,16), (2,14), (3,14), (4,14), (5,14), (6,14), (7,14), (8,14), (9,14), (1,14), (15,16), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (9,15), (1,15), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (1,16), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (1,2), (3,4), (3,5), (3,6), (3,7), (3,8), (3,9), (1,3), (4,5), (4,6), (4,7), (4,8), (4,9), (1,4), (5,6), (5,7), (5,8), (5,9), (1,5), (6,7), (6,8), (6,9), (1,6), (7,8), (7,9), (1,7), (8,9), (1,8), (1,9)]
private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private theorem edgeVar_bound (i j : Nat) (hi : i < 24) (hj : j < 24) :
    edgeVar i j < 276 := by
  have checked : ∀ i j : Fin 24, edgeVar i.val j.val < 276 := by decide +kernel
  exact checked ⟨i, hi⟩ ⟨j, hj⟩

private def diffPairsAux (p : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := edgeVar (getAt p i) (getAt p j)
      let v := edgeVar i j
      if u == v then diffPairsAux p rest (d' + 1)
      else (u, v) :: diffPairsAux p rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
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
set_option maxHeartbeats 0 in
private lemma symChainClauses_sound {p : List Nat}
    (hp : ∀ i < 24, getAt p i < 24)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      276 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < 24 → j < 24 → i ≠ j →
        a (edgeVar (getAt p i) (getAt p j)) = r1 i j ∧ a (edgeVar i j) = r2 i j) →
      (∀ p ∈ L, p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ 276 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux p L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < 24 ∧ j < 24 ∧ i ≠ j := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := edgeVar (getAt p i) (getAt p j)
      set v := edgeVar i j
      have hu_lt : u < 276 := by exact edgeVar_bound _ _ (hp i hij.1) (hp j hij.2.1)
      have hv_lt : v < 276 := edgeVar_bound _ _ hij.1 hij.2.1
      have hau : a u = r1 i j := (ha i j hij.1 hij.2.1 hij.2.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2.1 hij.2.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux p rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < 24 → j' < 24 → i' ≠ j' →
              a1 (edgeVar (getAt p i') (getAt p j')) = r1 i' j' ∧ a1 (edgeVar i' j') = r2 i' j' := by
            intro i' j' hi' hj' hne'
            have h1 : edgeVar (getAt p i') (getAt p j') < nv :=
              lt_of_lt_of_le (edgeVar_bound _ _ (hp i' hi') (hp j' hj')) hnv
            have h2 : edgeVar i' j' < nv := lt_of_lt_of_le (edgeVar_bound _ _ hi' hj') hnv
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj' hne'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3

private def vertexSet (xs : List Nat) : Finset (Fin 24) := (xs.map vertex).toFinset

private theorem vertexSet_card {xs : List Nat} (hn : xs.Nodup)
    (h24 : ∀ x ∈ xs, x < 24) : (vertexSet xs).card = xs.length := by
  rw [vertexSet, List.toFinset_card_of_nodup]
  · exact List.length_map _
  · apply List.Nodup.map_on ?_ hn
    intro x hx y hy he
    have hv := congrArg Fin.val he
    simp [vertex, Nat.mod_eq_of_lt (h24 _ hx), Nat.mod_eq_of_lt (h24 _ hy)] at hv
    exact hv

private theorem mem_vertexSet {s : List Nat} {x : Nat} (hx : x ∈ s) :
    vertex x ∈ vertexSet s := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem vertexSet_subset {s t : List Nat} (h : s ⊆ t) : vertexSet s ⊆ vertexSet t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact mem_vertexSet (h hy)

private theorem pairVars_ord {xs : List Nat} {i j : Nat}
    (hi : i ∈ xs) (hj : j ∈ xs) (hne : i ≠ j) : edgeVar i j ∈ pairVars xs := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    simp only [pairVars, allPairs, List.map_append, List.mem_append]
    rcases List.mem_cons.mp hi with rfl | hit
    · have hj' := (List.mem_cons.mp hj).resolve_left (Ne.symm hne)
      exact Or.inl (by rw [List.map_map]; exact List.mem_map.mpr ⟨j, hj', rfl⟩)
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl (by
          simp only [List.map_map, List.mem_map]
          exact ⟨i, hit, by simp [edgeVar, min_comm, max_comm, eq_comm]⟩)
      · exact Or.inr (ih hit hj)

private theorem connected_lit (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (i j : Nat) (hi : i < 24) (hj : j < 24) (hij : i ≠ j) :
    assignment G (edgeVar i j) = decide (G.Adj (vertex i) (vertex j)) := by
  have e (x : Nat) (hx : x < 24) : (vertex x).val = x := Nat.mod_eq_of_lt hx
  have hn : vertex i ≠ vertex j := by
    intro h
    exact hij ((e i hi).symm.trans ((congrArg Fin.val h).trans (e j hj)))
  simpa only [e i hi, e j hj] using assignment_edge G (vertex i) (vertex j) hn

private theorem clique_sat {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {xs : List Nat} (hd : xs.Nodup) (h24 : ∀ x ∈ xs, x < 24) {k : Nat}
    {c : Nat × Nat} {positive : Bool}
    (h : c ∈ cliqueClauses xs k positive)
    (hcl : if positive then ∀ S ⊆ vertexSet xs, ¬ Gᶜ.IsNClique k S
                          else ∀ S ⊆ vertexSet xs, ¬ G.IsNClique k S) :
    sat (assignment G) c.1 c.2 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hsize, hnodup, hsub⟩ := selectK_spec hs hd
  have hcard : (vertexSet s).card = k := (vertexSet_card hnodup (fun x hx => h24 x (hsub hx))).trans hsize
  cases positive with
  | false =>
    by_contra hf
    refine hcl (vertexSet s) (vertexSet_subset hsub) ⟨?_, hcard⟩
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hne : i ≠ j := fun he => huv (congrArg vertex he)
    by_contra hnot
    exact hf (clause_neg (pairVars_ord hi hj hne)
      ((connected_lit G _ _ (h24 _ (hsub hi)) (h24 _ (hsub hj)) hne).trans (decide_eq_false hnot)))
  | true =>
    by_contra hf
    refine hcl (vertexSet s) (vertexSet_subset hsub) ⟨?_, hcard⟩
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hne : i ≠ j := fun he => huv (congrArg vertex he)
    refine ⟨huv, ?_⟩
    intro hyes
    exact hf (clause_pos (pairVars_ord hi hj hne)
      ((connected_lit G _ _ (h24 _ (hsub hi)) (h24 _ (hsub hj)) hne).trans (decide_eq_true hyes)))

private theorem find_positive {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {u : Nat} (hu : u < 24) {s : List Nat} {S : Finset (Fin 24)}
    (h24 : ∀ x ∈ s, x < 24) (hne : u ∉ s)
    (hsub : vertexSet s ⊆ S) (hover : S.card < (vertexSet s).card + (S.filter (G.Adj (vertex u))).card)
    (n : List Nat) :
    sat (assignment G) (clause (eList u s) n).1 (clause (eList u s) n).2 := by
  by_contra hf
  have hdis : Disjoint (vertexSet s) (S.filter (G.Adj (vertex u))) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have adj := (mem_filter.mp hv').2
    exact hf (clause_pos (List.mem_map.mpr ⟨i, hi, rfl⟩)
      ((connected_lit G _ _ hu (h24 _ hi) (fun h => hne (h ▸ hi))).trans (decide_eq_true adj)))
  have hbound := Finset.card_le_card (Finset.union_subset hsub (Finset.filter_subset (G.Adj (vertex u)) S))
  rw [Finset.card_union_of_disjoint hdis] at hbound
  omega

private theorem find_negative {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {u : Nat} (hu : u < 24) {s : List Nat} {S : Finset (Fin 24)}
    (h24 : ∀ x ∈ s, x < 24) (hne : u ∉ s) (hsub : vertexSet s ⊆ S)
    (hover : (S.filter (G.Adj (vertex u))).card < (vertexSet s).card)
    (p : List Nat) :
    sat (assignment G) (clause p (eList u s)).1 (clause p (eList u s)).2 := by
  by_contra hf
  have hle : vertexSet s ⊆ S.filter (G.Adj (vertex u)) := by
    intro x hx
    refine mem_filter.mpr ⟨hsub hx, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    by_contra hnot
    exact hf (clause_neg (List.mem_map.mpr ⟨i, hi, rfl⟩)
      ((connected_lit G _ _ hu (h24 _ hi) (fun h => hne (h ▸ hi))).trans (decide_eq_false hnot)))
  exact (not_lt_of_ge (card_le_card hle)) hover

private def SatList (a : Nat → Bool) (clauses : List (Nat × Nat)) : Prop :=
  ∀ c ∈ clauses, sat a c.1 c.2

private theorem sat_append {f : Nat → Bool} {l r : List (Nat × Nat)}
    (hl : SatList f l) (hr : SatList f r) : SatList f (l ++ r) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hl c) (hr c)

private theorem sat_flat {α : Type} {f : Nat → Bool} {xs : List α} {seq : α → List (Nat × Nat)}
    (h : ∀ x ∈ xs, SatList f (seq x)) : SatList f (xs.flatMap seq) := by
  intro c hc
  obtain ⟨x, hx, hxc⟩ := List.mem_flatMap.mp hc
  exact h x hx c hxc

private theorem sat_agree {f g : Nat → Bool} {c : Nat × Nat} {n : Nat}
    (h : sat f c.1 c.2) (hb : allBitsBelow n c) (he : ∀ v < n, g v = f v) : sat g c.1 c.2 := by
  obtain ⟨v, hv | hv⟩ := h
  · exact ⟨v, Or.inl ⟨hv.1, (he v (hb v (Or.inl hv.1))).trans hv.2⟩⟩
  · exact ⟨v, Or.inr ⟨hv.1, (he v (hb v (Or.inr hv.1))).trans hv.2⟩⟩

private theorem below_eList {u : Nat} {xs : List Nat} (hu : u < 24)
    (hx : ∀ x ∈ xs, x < 24) {v : Nat} (hv : v ∈ eList u xs) : v < 276 := by
  obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hv
  exact edgeVar_bound _ _ hu (hx x hm)

private theorem packBits_spec {vs : List Nat} {v : Nat} :
    (packBits vs).testBit v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [packBits]
  | cons x xs ih =>
    rw [packBits, Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem below_clause {p q : List Nat} {n : Nat}
    (hp : ∀ x ∈ p, x < n) (hq : ∀ x ∈ q, x < n) : allBitsBelow n (clause p q) := by
  intro v hv
  exact hv.elim (fun h => hp v (packBits_spec.mp h)) (fun h => hq v (packBits_spec.mp h))

private theorem range_info {start size v : Nat} (h : v ∈ span start size) :
    start ≤ v ∧ v < start + size := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hj
  omega

private theorem range_mem {start size v : Nat} (h1 : start ≤ v) (h2 : v < start + size) :
    v ∈ span start size :=
  List.mem_map.mpr ⟨v - start, List.mem_range.mpr (by omega), by omega⟩

private theorem range_nodup (start size : Nat) : (span start size).Nodup :=
  List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

private theorem vertexSet_span_lo {start size : Nat} (hb : start + size ≤ 24)
    {v : Fin 24} : v ∈ vertexSet (span start size) ↔ start ≤ v.val ∧ v.val < start + size := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hs := range_info hi
    simpa only [vertex, Nat.mod_eq_of_lt (show i < 24 by omega)] using hs
  · intro h
    have e : vertex v.val = v := vertex_val _
    rw [← e]
    exact mem_vertexSet (range_mem h.1 h.2)

private theorem count_cut {α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {A B S : Finset α} (hdis : Disjoint A B) (hs : A ∪ B = S) :
    (A.filter p).card + (B.filter p).card = (S.filter p).card := by
  rw [← hs, Finset.filter_union, Finset.card_union_of_disjoint]
  exact hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private def Pinned (G : SimpleGraph (Fin 24)) (start size w : Nat) : Prop :=
  ∀ i < size, ∀ j < size,
    G.Adj (vertex (start + i)) (vertex (start + j)) ↔ wEdge w i j = true

private theorem pin_of_lt {G : SimpleGraph (Fin 24)} {start size w : Nat}
    (h : ∀ i j : Fin size, i < j →
      (G.Adj (vertex (start + i.val)) (vertex (start + j.val)) ↔ w.testBit (column j.val + i.val) = true)) :
    Pinned G start size w := by
  intro i hi j hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · simpa [wEdge, hij.ne, min_eq_left hij.le, max_eq_right hij.le] using
      h ⟨i, hi⟩ ⟨j, hj⟩ hij
  · simp [wEdge]
  · rw [G.adj_comm]
    simpa [wEdge, hij.ne.symm, min_eq_right hij.le, max_eq_left hij.le] using
      h ⟨j, hj⟩ ⟨i, hi⟩ hij

private theorem pinned_degree {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {start size w u : Nat} (hb : start + size ≤ 24)
    (hu : u ∈ span start size) (hp : Pinned G start size w) :
    ((vertexSet (span start size)).filter (G.Adj (vertex u))).card = wDegree size w (u - start) := by
  have hu' := range_info hu
  let f (i : Nat) := vertex (start + i)
  let ns := (List.range size).filter (wEdge w (u - start))
  have hn : ns.Nodup := List.nodup_range.filter _
  have he : (ns.map f).toFinset = (vertexSet (span start size)).filter (G.Adj (vertex u)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, mem_filter, ns]
    rw [vertexSet_span_lo hb]
    constructor
    · rintro ⟨i, ⟨hi, he⟩, rfl⟩
      have hv : (f i).val = start + i := Nat.mod_eq_of_lt (by omega)
      rw [hv]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hadj := (hp (u - start) (by omega) i hi).mpr he
      rwa [show start + (u - start) = u by omega] at hadj
    · rintro ⟨hv, ha⟩
      let i := v.val - start
      have hi : i < size := by omega
      have hvi : start + i = v.val := by omega
      refine ⟨i, ⟨hi, (hp (u - start) (by omega) i hi).mp ?_⟩, ?_⟩
      · rwa [show start + (u - start) = u by omega, hvi, vertex_val]
      · change vertex (start + i) = v
        rw [hvi, vertex_val]
  rw [← he, List.toFinset_card_of_nodup]
  · simp [wDegree, ns]
  · apply List.Nodup.map_on ?_ hn
    intro i hi j hj hij
    have hi' : i < size := List.mem_range.mp (List.mem_of_mem_filter hi)
    have hj' : j < size := List.mem_range.mp (List.mem_of_mem_filter hj)
    have hval := congrArg Fin.val hij
    simp only [f, vertex, Nat.mod_eq_of_lt (show start + i < 24 by omega),
      Nat.mod_eq_of_lt (show start + j < 24 by omega)] at hval
    omega

private theorem pos_card {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {u start size k : Nat} (hu : u < 24) (hb : start + size ≤ 24)
    (hdis : u ∉ span start size)
    (hc : (vertexSet (span start size)).card <
      k + ((vertexSet (span start size)).filter (G.Adj (vertex u))).card) :
    SatList (assignment G) (positiveCo u k (span start size)) := by
  intro c hc'
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨hl, hn, hs⟩ := selectK_spec hxs (range_nodup start size)
  have lt (x : Nat) (hx : x ∈ xs) : x < 24 := by
    have := range_info (hs hx)
    omega
  refine find_positive hu lt (fun h => hdis (hs h)) (vertexSet_subset hs) ?_ _
  rwa [vertexSet_card hn lt, hl]

private theorem neg_card {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    {u start size k : Nat} (hu : u < 24) (hb : start + size ≤ 24)
    (hdis : u ∉ span start size)
    (hc : ((vertexSet (span start size)).filter (G.Adj (vertex u))).card < k) :
    SatList (assignment G) (negativeCo u k (span start size)) := by
  intro c hc'
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨hl, hn, hs⟩ := selectK_spec hxs (range_nodup start size)
  have lt (x : Nat) (hx : x ∈ xs) : x < 24 := by
    have := range_info (hs hx)
    omega
  refine find_negative hu lt (fun h => hdis (hs h)) (vertexSet_subset hs) ?_ _
  rwa [vertexSet_card hn lt, hl]

private theorem allPairs_spec {i j : Nat} {xs : List Nat}
    (h : (i,j) ∈ allPairs xs) (hn : xs.Nodup) : i ∈ xs ∧ j ∈ xs ∧ i ≠ j := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [allPairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨hx, htail⟩ := List.nodup_cons.mp hn
    rcases h with ⟨j', hj, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hj, fun e => hx (e ▸ hj)⟩
    · obtain ⟨hi, hj, hne⟩ := ih h htail
      exact ⟨List.mem_cons_of_mem _ hi, List.mem_cons_of_mem _ hj, hne⟩

private theorem allPairs_below {xs : List Nat} (h24 : ∀ x ∈ xs, x < 24)
    {v : Nat} (hv : v ∈ pairVars xs) (hn : xs.Nodup) : v < 276 := by
  obtain ⟨⟨i,j⟩, hm, rfl⟩ := List.mem_map.mp hv
  have h := allPairs_spec hm hn
  exact edgeVar_bound _ _ (h24 i h.1) (h24 j h.2.1)

private theorem unit_edge {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v) {i j : Nat} (hi : i < 24) (hj : j < 24) (hne : i ≠ j) :
    (G.Adj (vertex i) (vertex j) → sat f (clause [edgeVar i j] []).1 (clause [edgeVar i j] []).2) ∧
    (¬ G.Adj (vertex i) (vertex j) → sat f (clause [] [edgeVar i j]).1 (clause [] [edgeVar i j]).2) := by
  constructor
  · intro ha
    exact clause_pos List.mem_cons_self
      ((hf _ (edgeVar_bound _ _ hi hj)).trans ((connected_lit _ _ _ hi hj hne).trans (decide_eq_true ha)))
  · intro ha
    exact clause_neg List.mem_cons_self
      ((hf _ (edgeVar_bound _ _ hi hj)).trans ((connected_lit _ _ _ hi hj hne).trans (decide_eq_false ha)))

private theorem pin_sat {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v) {start size w : Nat} (hb : start + size ≤ 24)
    (hp : Pinned G start size w) : SatList f (pinnedClauses start size w) := by
  intro c hc
  obtain ⟨⟨i,j⟩, hpair, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hi, hj, hne⟩ := allPairs_spec hpair List.nodup_range
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hunit := unit_edge hf (show start + i < 24 by omega) (show start + j < 24 by omega)
    (show start + i ≠ start + j by omega)
  cases hw : wEdge w i j
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact hunit.2 (by simpa only [hw, Bool.false_eq_true, iff_false] using hp i hi' j hj')
  · simp only [hw, ↓reduceIte]
    exact hunit.1 ((hp i hi' j hj').mpr hw)

private theorem clique_sat_ext {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v)
    {xs : List Nat} (hd : xs.Nodup) (h24 : ∀ x ∈ xs, x < 24) {k : Nat} {positive : Bool}
    (hcl : if positive then ∀ S ⊆ vertexSet xs, ¬ Gᶜ.IsNClique k S
                          else ∀ S ⊆ vertexSet xs, ¬ G.IsNClique k S) :
    SatList f (cliqueClauses xs k positive) := by
  intro c hc
  have hsat := clique_sat hd h24 hc hcl
  obtain ⟨xs', hx, rfl⟩ := List.mem_map.mp hc
  have hxs := selectK_spec hx hd
  have hb : ∀ v ∈ pairVars xs', v < 276 :=
    fun _ hv => allPairs_below (fun x hm => h24 x (hxs.2.2 hm)) hv hxs.2.1
  cases positive with
  | false => exact sat_agree hsat (below_clause (by simp) hb) hf
  | true => exact sat_agree hsat (below_clause hb (by simp)) hf

private theorem pos_sat_ext {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v)
    {u start size k : Nat} (hu : u < 24) (hb : start + size ≤ 24)
    (h : SatList (assignment G) (positiveCo u k (span start size))) :
    SatList f (positiveCo u k (span start size)) := by
  intro c hc
  have hsat := h _ hc
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
  have hb' : ∀ v ∈ eList u s, v < 276 := by
    refine fun _ hv => below_eList hu (fun x hx => ?_) hv
    have := range_info ((selectK_spec hs (range_nodup _ _)).2.2 hx)
    omega
  exact sat_agree hsat (below_clause hb' (by simp)) hf

private theorem neg_sat_ext {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v)
    {u start size k : Nat} (hu : u < 24) (hb : start + size ≤ 24)
    (h : SatList (assignment G) (negativeCo u k (span start size))) :
    SatList f (negativeCo u k (span start size)) := by
  intro c hc
  have hsat := h _ hc
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
  have hb' : ∀ v ∈ eList u s, v < 276 := by
    refine fun _ hv => below_eList hu (fun x hx => ?_) hv
    have := range_info ((selectK_spec hs (range_nodup _ _)).2.2 hx)
    omega
  exact sat_agree hsat (below_clause (by simp) hb') hf

private def lSet : Finset (Fin 24) := vertexSet (span 0 10)
private def mSet : Finset (Fin 24) := vertexSet mRange
private def aSet : Finset (Fin 24) := vertexSet aRange
private def bSet : Finset (Fin 24) := vertexSet bRange
private def rSet : Finset (Fin 24) := vertexSet rRange
private def lTailSet : Finset (Fin 24) := vertexSet leftTail

private structure Model (a b : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] : Prop where
  noK4 : G.CliqueFree 4
  noI5 : Gᶜ.CliqueFree 5
  noTri : ∀ S ⊆ lSet, ¬ G.IsNClique 3 S
  outR : ∀ S ⊆ rSet, ¬ Gᶜ.IsNClique 4 S
  adj01 : G.Adj 0 1
  not0M : ∀ x ∈ mSet, ¬ G.Adj 0 x
  yes0A : ∀ x ∈ aSet, G.Adj 0 x
  not0B : ∀ x ∈ bSet, ¬ G.Adj 0 x
  leftBound : ∀ v ∈ lSet, (lSet.filter (G.Adj v)).card ≤ 4
  crossLeft : ∀ v ∈ lSet, (rSet.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v
  rightBound : ∀ v ∈ rSet, 5 ≤ (rSet.filter (G.Adj v)).card
  crossRight : ∀ v ∈ rSet, 2 ≤ (lSet.filter (G.Adj v)).card ∧ (lSet.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v
  common01 : (rSet.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3
  pinM : Pinned G 2 8 mWord
  pinA : Pinned G 10 7 a
  pinB : Pinned G 17 7 b

private theorem memSpan {start size : Nat} (h : start + size ≤ 24) :
    vertexSet (span start size) = univ.filter (fun v : Fin 24 => start ≤ v.val ∧ v.val < start + size) := by
  ext v
  rw [vertexSet_span_lo h]
  simp

private theorem r_split : aSet ∪ bSet = rSet := by decide +kernel
private theorem ab_dis : Disjoint aSet bSet := by decide +kernel
private theorem lr_split : lSet ∪ rSet = (univ : Finset (Fin 24)) := by decide +kernel
private theorem lr_dis : Disjoint lSet rSet := by decide +kernel
private theorem left_split : ({0} : Finset (Fin 24)) ∪ lTailSet = lSet := by decide +kernel
private theorem left_dis : Disjoint ({0} : Finset (Fin 24)) lTailSet := by decide +kernel
private theorem tail_split : ({1} : Finset (Fin 24)) ∪ mSet = lTailSet := by decide +kernel
private theorem tail_dis : Disjoint ({1} : Finset (Fin 24)) mSet := by decide +kernel

private theorem a_sub : aSet ⊆ rSet := by decide +kernel
private theorem b_sub : bSet ⊆ rSet := by decide +kernel
private theorem m_sub : mSet ⊆ lSet := by decide +kernel
private theorem lt_sub : lTailSet ⊆ lSet := by decide +kernel

private theorem degree_card (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (v : Fin 24) : G.degree v = (lSet.filter (G.Adj v)).card + (rSet.filter (G.Adj v)).card := by
  rw [count_cut (G.Adj v) lr_dis lr_split, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp

private theorem left_card (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (v : Fin 24) :
    (lSet.filter (G.Adj v)).card = (if G.Adj v 0 then 1 else 0) + (lTailSet.filter (G.Adj v)).card := by
  rw [← count_cut (G.Adj v) left_dis left_split]
  congr 1
  by_cases h : G.Adj v 0 <;> simp [Finset.filter_singleton, h]

private theorem tail_card (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (v : Fin 24) :
    (lTailSet.filter (G.Adj v)).card = (if G.Adj v 1 then 1 else 0) + (mSet.filter (G.Adj v)).card := by
  rw [← count_cut (G.Adj v) tail_dis tail_split]
  congr 1
  by_cases h : G.Adj v 1 <;> simp [Finset.filter_singleton, h]

private theorem right_a_card {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} (hu : u ∈ aRange) :
    (rSet.filter (G.Adj (vertex u))).card =
      wDegree 7 a (u - 10) + (bSet.filter (G.Adj (vertex u))).card := by
  rw [← count_cut (G.Adj (vertex u)) ab_dis r_split,
    show (aSet.filter (G.Adj (vertex u))).card = _ from pinned_degree (by decide) hu h.pinA]

private theorem right_b_card {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} (hu : u ∈ bRange) :
    (rSet.filter (G.Adj (vertex u))).card =
      wDegree 7 b (u - 17) + (aSet.filter (G.Adj (vertex u))).card := by
  rw [← count_cut (G.Adj (vertex u)) ab_dis r_split,
    show (bSet.filter (G.Adj (vertex u))).card = _ from pinned_degree (by decide) hu h.pinB, Nat.add_comm]

private theorem m_left_card {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} (hu : u ∈ mRange) :
    (lSet.filter (G.Adj (vertex u))).card =
      (if G.Adj (vertex u) 1 then 1 else 0) + wDegree 8 mWord (u - 2) := by
  have hnot : ¬ G.Adj (vertex u) 0 := fun hx => h.not0M _ (mem_vertexSet hu) hx.symm
  rw [left_card, if_neg hnot, zero_add, tail_card, show (mSet.filter (G.Adj (vertex u))).card = _ from pinned_degree (by decide) hu h.pinM]

private theorem ab_left_card {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} :
    (u ∈ aRange → (lSet.filter (G.Adj (vertex u))).card = 1 + (lTailSet.filter (G.Adj (vertex u))).card) ∧
    (u ∈ bRange → (lSet.filter (G.Adj (vertex u))).card = (lTailSet.filter (G.Adj (vertex u))).card) := by
  constructor
  · intro hu
    rw [left_card, if_pos (h.yes0A _ (mem_vertexSet hu)).symm]
  · intro hu
    have hnot : ¬ G.Adj (vertex u) 0 := fun hx => h.not0B _ (mem_vertexSet hu) hx.symm
    rw [left_card, if_neg hnot, zero_add]

private theorem b1 {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} (hu : u ∈ bRange) :
    2 ≤ (lTailSet.filter (G.Adj (vertex u))).card := by
  rw [← (ab_left_card h).2 hu]
  exact (h.crossRight _ (b_sub (mem_vertexSet hu))).1

private theorem a1 {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} (hu : u ∈ aRange) :
    1 ≤ (lTailSet.filter (G.Adj (vertex u))).card ∧
      (lTailSet.filter (G.Adj (vertex u))).card < 8 := by
  have h' := h.crossRight _ (a_sub (mem_vertexSet hu))
  rw [(ab_left_card h).1 hu] at h'
  omega

private theorem one_m {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) : (mSet.filter (G.Adj 1)).card < 4 := by
  have h1 := h.leftBound 1 (by decide)
  rw [left_card, if_pos h.adj01.symm, tail_card, if_neg (G.loopless.irrefl 1), zero_add] at h1
  omega

private theorem one_a {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) : (aSet.filter (G.Adj 1)).card < 4 := by
  have hs : aSet.filter (G.Adj 1) ⊆ rSet.filter (fun v => G.Adj 0 v ∧ G.Adj 1 v) := by
    intro x hx
    exact mem_filter.mpr ⟨a_sub (mem_filter.mp hx).1,
      h.yes0A _ (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have := card_le_card hs
  have := h.common01
  omega

private theorem sat_pos_prepend {f : Nat → Bool} {v : Nat} {p n : List Nat}
    (h : sat f (clause p n).1 (clause p n).2) : sat f (clause (v :: p) n).1 (clause (v :: p) n).2 := by
  obtain ⟨w, hw | hw⟩ := h
  · exact ⟨w, Or.inl ⟨pack_mem (List.mem_cons_of_mem _ (packBits_spec.mp hw.1)), hw.2⟩⟩
  · exact ⟨w, Or.inr hw⟩

private theorem padding_sat (f : Nat → Bool) : sat f (clause [0] [0]).1 (clause [0] [0]).2 := by
  cases h : f 0
  · exact clause_neg List.mem_cons_self h
  · exact clause_pos List.mem_cons_self h

private theorem aux_sat (first w k : Nat) (other : List Nat) (f : Nat → Bool) :
    ∀ (vs : List Nat) (next : Nat), SatList f (auxGroup first w k other vs next).1
  | [], _ => by simp [auxGroup, SatList]
  | u :: us, next => by
    simp only [auxGroup]
    split
    · exact aux_sat first w k other f us next
    · intro c hc
      simp only [List.mem_append, List.mem_map] at hc
      rcases hc with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | hc
      · exact padding_sat f
      · exact padding_sat f
      · exact aux_sat first w k other f us (next+1) c hc

private theorem aux_size (first w k : Nat) (other : List Nat) :
    ∀ (vs : List Nat) (next : Nat), next ≤ (auxGroup first w k other vs next).2
  | [], _ => le_rfl
  | u :: us, next => by
    simp only [auxGroup]
    split
    · exact aux_size first w k other us next
    · exact le_trans (Nat.le_succ _) (aux_size first w k other us (next+1))

private theorem read_literal {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v) {i j : Nat} (hi : i < 24) (hj : j < 24) (hne : i ≠ j) :
    f (edgeVar i j) = decide (G.Adj (vertex i) (vertex j)) :=
  (hf _ (edgeVar_bound _ _ hi hj)).trans (connected_lit _ _ _ hi hj hne)

private theorem row_yes {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v) {u start size : Nat} (hu : u < 24) (hb : start + size ≤ 24)
    (hdis : u ∉ span start size) (h : ∀ v ∈ vertexSet (span start size), G.Adj (vertex u) v) :
    SatList f ((eList u (span start size)).map fun x => clause [x] []) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have := range_info hv
  exact (unit_edge hf hu (by omega) (fun h => hdis (h ▸ hv))).1 (h _ (mem_vertexSet hv))

private theorem row_no {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (hf : ∀ v < 276, f v = assignment G v) {u start size : Nat} (hu : u < 24) (hb : start + size ≤ 24)
    (hdis : u ∉ span start size) (h : ∀ v ∈ vertexSet (span start size), ¬ G.Adj (vertex u) v) :
    SatList f ((eList u (span start size)).map fun x => clause [] [x]) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have := range_info hv
  exact (unit_edge hf hu (by omega) (fun h => hdis (h ▸ hv))).2 (h _ (mem_vertexSet hv))

private theorem m_pair {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {i j : Nat}
    (hp : (i,j) ∈ (allPairs mRange).filter (fun (i,j) => wEdge mWord (i - 2) (j - 2))) :
    (2 ≤ i ∧ i < 10) ∧ (2 ≤ j ∧ j < 10) ∧ i ≠ j ∧ G.Adj (vertex i) (vertex j) := by
  have ⟨hi,hj,hne⟩ := allPairs_spec (List.mem_of_mem_filter hp) (range_nodup 2 8)
  have hi' := range_info hi
  have hj' := range_info hj
  refine ⟨hi', hj', hne, ?_⟩
  have he := (List.mem_filter.mp hp).2
  have ha := (h.pinM (i - 2) (by omega) (j - 2) (by omega)).mpr he
  rwa [show 2 + (i - 2) = i by omega, show 2 + (j - 2) = j by omega] at ha

private theorem tri1 {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (h : Model a b G) (hf : ∀ v < 276, f v = assignment G v) :
    SatList f (((allPairs mRange).filter (fun (i,j) => wEdge mWord (i - 2) (j - 2))).map
      (fun (i,j) => clause [] [edgeVar 1 i, edgeVar 1 j])) := by
  intro c hc
  obtain ⟨⟨i,j⟩, hp, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hi,hj,hne,ha⟩ := m_pair h hp
  have li := read_literal hf (i := 1) (j := i) (by decide) (by omega) (by omega)
  have lj := read_literal hf (i := 1) (j := j) (by decide) (by omega) (by omega)
  by_cases h1 : G.Adj 1 (vertex i)
  · by_cases h2 : G.Adj 1 (vertex j)
    · exfalso
      have pair : G.IsNClique 2 {vertex i, vertex j} := by
        refine ⟨?_, card_pair ha.ne⟩
        rw [Finset.coe_pair, SimpleGraph.isClique_pair]
        exact fun _ => ha
      apply h.noTri (insert 1 {vertex i, vertex j}) ?_ (pair.insert ?_)
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · decide
        · exact m_sub (mem_vertexSet (range_mem hi.1 hi.2 : i ∈ mRange))
        · exact m_sub (mem_vertexSet (range_mem hj.1 hj.2 : j ∈ mRange))
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact h1
        · exact h2
    · exact clause_neg (by simp) (lj.trans (decide_eq_false h2))
  · exact clause_neg (by simp) (li.trans (decide_eq_false h1))

private theorem m_lower {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (h : Model a b G) (hf : ∀ v < 276, f v = assignment G v) {u : Nat} (hu : u ∈ mRange) :
    SatList f (let d := wDegree 8 mWord (u - 2)
      positiveCo u (15 - (6 - d)) rRange ++
      (selectK (15 - (7 - d)) rRange).map (fun s => clause (edgeVar 1 u :: eList u s) [])) := by
  let d := wDegree 8 mWord (u - 2)
  have hu' := range_info hu
  have hdeg := (h.crossLeft _ (m_sub (mem_vertexSet hu))).2
  have hD := m_left_card h hu
  rw [degree_card, hD] at hdeg
  have hc : rSet.card = 14 := by decide
  refine sat_append (pos_sat_ext hf (by omega) (by decide) (pos_card (by omega) (by decide) ?_ ?_)) ?_
  · intro he
    have := range_info he
    omega
  · change rSet.card < (15 - (6 - d)) + (rSet.filter (G.Adj (vertex u))).card
    by_cases he : G.Adj (vertex u) 1 <;> simp only [he, ↓reduceIte] at hdeg <;> omega
  · intro c hcl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hcl
    by_cases ha : G.Adj 1 (vertex u)
    · exact clause_pos List.mem_cons_self ((read_literal hf (by decide) (by omega) (by omega)).trans (decide_eq_true ha))
    · have ha' : ¬ G.Adj (vertex u) 1 := fun h' => ha h'.symm
      rw [if_neg ha', zero_add] at hdeg
      have hh : SatList (assignment G) (positiveCo u (15 - (7 - d)) rRange) := by
        apply pos_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
        change rSet.card < (15 - (7 - d)) + (rSet.filter (G.Adj (vertex u))).card
        omega
      exact sat_pos_prepend (pos_sat_ext hf (by omega) (by decide) hh _
        (List.mem_map.mpr ⟨s, hs, rfl⟩))

private theorem lower_a {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (h : Model a b G) (hf : ∀ v < 276, f v = assignment G v) :
    SatList f (lowerClauses aRange 10 a bRange) := by
  apply sat_flat
  intro u hu
  have hu' := range_info hu
  have hd := h.rightBound _ (a_sub (mem_vertexSet hu))
  rw [right_a_card h hu] at hd
  simp only
  split
  · apply pos_sat_ext hf (by omega) (by decide)
    apply pos_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
    change bSet.card < _ + (bSet.filter (G.Adj (vertex u))).card
    have hc : bSet.card = 7 := by decide
    omega
  · simp [SatList]

private theorem lower_b {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (h : Model a b G) (hf : ∀ v < 276, f v = assignment G v) :
    SatList f (lowerClauses bRange 17 b aRange) := by
  apply sat_flat
  intro u hu
  have hu' := range_info hu
  have hd := h.rightBound _ (b_sub (mem_vertexSet hu))
  rw [right_b_card h hu] at hd
  simp only
  split
  · apply pos_sat_ext hf (by omega) (by decide)
    apply pos_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
    change aSet.card < _ + (aSet.filter (G.Adj (vertex u))).card
    have hc : aSet.card = 7 := by decide
    omega
  · simp [SatList]

private theorem m_b_nonempty {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {u : Nat} (hu : u ∈ mRange) :
    1 ≤ (bSet.filter (G.Adj (vertex u))).card := by
  have hur := range_info hu
  have table : ∀ i : Fin 8, ∃ j k : Fin 8, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      wEdge mWord i.val j.val = false ∧ wEdge mWord i.val k.val = false ∧
      wEdge mWord j.val k.val = false := by decide +kernel
  let i : Fin 8 := ⟨u - 2, by omega⟩
  obtain ⟨j, k, hij, hik, hjk, hnij, hnik, hnjk⟩ := table i
  let v := vertex (2 + j.val)
  let w := vertex (2 + k.val)
  have hvm : v ∈ mSet := mem_vertexSet (range_mem (by omega) (by omega))
  have hwm : w ∈ mSet := mem_vertexSet (range_mem (by omega) (by omega))
  have hum : vertex u ∈ mSet := mem_vertexSet hu
  have hmr : Disjoint mSet rSet := by decide
  have hno (x : Fin 24) (hx : x ∈ mSet) : x ∉ rSet := fun hr => Finset.disjoint_left.mp hmr hx hr
  have hvi : vertex (2 + i.val) = vertex u := congrArg vertex (by simp [i]; omega)
  have hni : ¬ G.Adj (vertex u) v := by
    rw [← hvi]
    simpa only [hnij, Bool.false_eq_true, iff_false] using h.pinM i.val i.isLt j.val j.isLt
  have hnk : ¬ G.Adj (vertex u) w := by
    rw [← hvi]
    simpa only [hnik, Bool.false_eq_true, iff_false] using h.pinM i.val i.isLt k.val k.isLt
  have hnw : ¬ G.Adj v w := by
    simpa only [hnjk, Bool.false_eq_true, iff_false] using h.pinM j.val j.isLt k.val k.isLt
  have inj (x y : Fin 8) (he : vertex (2+x.val) = vertex (2+y.val)) : x = y := by
    have hv := congrArg Fin.val he
    simp only [vertex, Nat.mod_eq_of_lt (show 2+x.val < 24 by omega),
      Nat.mod_eq_of_lt (show 2+y.val < 24 by omega)] at hv
    exact Fin.ext (by omega)
  have ne0 (x : Fin 24) (hx : x ∈ mSet) : (0 : Fin 24) ≠ x := by
    intro he
    exact (show (0 : Fin 24) ∉ mSet by decide) (he ▸ hx)
  have hcap := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.i4_a00_le_six G h.noK4 h.noI5 rSet 0 (vertex u) v w (by decide)
    (hno _ hum) (hno _ hvm) (hno _ hwm) (ne0 _ hum) (ne0 _ hvm) (ne0 _ hwm)
    (fun he => hij (inj i j (hvi.trans he))) (fun he => hik (inj i k (hvi.trans he)))
    (fun he => hjk (inj j k he)) (h.not0M _ hum) (h.not0M _ hvm) (h.not0M _ hwm) hni hnk hnw
  by_contra! hc
  have hb : bSet ⊆ rSet.filter (fun t => ¬ G.Adj 0 t ∧ ¬ G.Adj (vertex u) t) := by
    intro t ht
    refine mem_filter.mpr ⟨b_sub ht, h.not0B _ ht, ?_⟩
    intro ha
    have := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, ha⟩⟩
    omega
  have hcB : bSet.card = 7 := by decide
  have := card_le_card hb
  omega

private theorem no_common4 {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) {x y : Fin 24} (hxy : G.Adj x y) {S : Finset (Fin 24)}
    (hS : S ⊆ rSet) (hc : S.card = 4) :
    ¬ (∀ z ∈ S, G.Adj x z ∧ G.Adj y z) := by
  intro hn
  apply h.outR S hS
  refine ⟨?_, hc⟩
  intro i hi j hj hij
  refine ⟨hij, ?_⟩
  intro hAdj
  have hPair : G.IsNClique 2 {i, j} := by
    refine ⟨?_, card_pair hij⟩
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun _ => hAdj
  have hTri : G.IsNClique 3 (insert x {i,j}) := hPair.insert fun z hz => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hn _ hi).1
    · exact (hn _ hj).1
  apply h.noK4 (insert y (insert x {i,j}))
  refine hTri.insert (fun z hz => ?_)
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hxy.symm
  · exact (hn _ hi).2
  · exact (hn _ hj).2

private theorem common_sat {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {f : Nat → Bool}
    (h : Model a b G) (hf : ∀ v < 276, f v = assignment G v) :
    SatList f (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).flatMap (fun (i,j) =>
      (selectK 4 aRange ++ selectK 4 bRange).map (fun xs => clause [] (eList i xs ++ eList j xs)))) := by
  apply sat_flat
  rintro ⟨i,j⟩ hp c hc
  obtain ⟨hi,hj,hne,hij⟩ := m_pair h hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
  have ha : s.length = 4 ∧ s.Nodup ∧ ∀ v ∈ s, 10 ≤ v ∧ v < 24 := by
    rcases List.mem_append.mp hs with ha | hb
    · obtain ⟨hl, hd, hsub⟩ := selectK_spec ha (range_nodup 10 7)
      exact ⟨hl, hd, fun v hv => ⟨(range_info (hsub hv)).1, (range_info (hsub hv)).2.trans_le (by decide)⟩⟩
    · obtain ⟨hl, hd, hsub⟩ := selectK_spec hb (range_nodup 17 7)
      exact ⟨hl, hd, fun v hv => ⟨le_trans (by decide) (range_info (hsub hv)).1, (range_info (hsub hv)).2⟩⟩
  have hcard := vertexSet_card ha.2.1 (fun v hv => (ha.2.2 v hv).2)
  have hS : vertexSet s ⊆ rSet := by
    refine vertexSet_subset (fun v hv => ?_)
    exact range_mem (ha.2.2 v hv).1 (ha.2.2 v hv).2
  by_contra hnot
  apply no_common4 h hij hS (hcard.trans ha.1)
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  have hv' := ha.2.2 v hv
  constructor
  · by_contra ha
    exact hnot (clause_neg (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
      ((read_literal hf (by omega) hv'.2 (by omega)).trans (decide_eq_false ha)))
  · by_contra ha
    exact hnot (clause_neg (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
      ((read_literal hf (by omega) hv'.2 (by omega)).trans (decide_eq_false ha)))

set_option maxHeartbeats 0 in
private theorem base_sat {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) :
    ∃ f : Nat → Bool, (∀ v < 276, f v = assignment G v) ∧
      ∀ g : Nat → Bool, (∀ v < (baseClauses a b).2, g v = f v) → SatList g (baseClauses a b).1 := by
  let auxA := auxGroup 10 a 8 bRange aRange 276
  have hbase : 276 ≤ (baseClauses a b).2 :=
    le_trans (aux_size 10 a 8 bRange aRange 276)
      (aux_size 17 b 7 aRange bRange auxA.2)
  refine ⟨assignment G, fun _ _ => rfl, ?_⟩
  intro g hg
  have hgf (v : Nat) (hv : v < 276) : g v = assignment G v :=
    hg v (lt_of_lt_of_le hv hbase)

  intro inputCl hcl
  obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hcl
  suffices hv : SatList g cs from hv inputCl hc
  simp only [baseGroups, List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact clique_sat_ext hgf List.nodup_range (fun _ hv => List.mem_range.mp hv)
      (fun S _ => h.noK4 S)
  · exact clique_sat_ext hgf List.nodup_range (fun _ hv => List.mem_range.mp hv)
      (fun S _ => h.noI5 S)
  · exact clique_sat_ext hgf (range_nodup 10 14) (fun _ hv => (range_info hv).2) h.outR
  · intro c hc
    obtain rfl : c = clause [edgeVar 0 1] [] := List.mem_singleton.mp hc
    exact (unit_edge hgf (by decide) (by decide) (by decide)).1 h.adj01
  · exact row_no hgf (by decide) (by decide) (by decide) h.not0M
  · exact pin_sat hgf (by decide) h.pinM
  · exact tri1 h hgf
  · exact neg_sat_ext hgf (by decide) (by decide)
      (neg_card (by decide) (by decide) (by decide) (one_m h))
  · exact row_yes hgf (by decide) (by decide) (by decide) h.yes0A
  · exact row_no hgf (by decide) (by decide) (by decide) h.not0B
  · exact pin_sat hgf (by decide) h.pinA
  · exact pin_sat hgf (by decide) h.pinB
  · exact neg_sat_ext hgf (by decide) (by decide)
      (neg_card (by decide) (by decide) (by decide) (one_a h))
  · apply sat_flat
    intro u hu
    have hu' := range_info hu
    apply pos_sat_ext hgf (by omega) (by decide)
    apply pos_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
    change lTailSet.card < 8 + (lTailSet.filter (G.Adj (vertex u))).card
    have hc : lTailSet.card = 9 := by decide
    have := b1 h hu
    omega
  · apply sat_flat
    intro u hu c hc
    have hu' := range_info hu
    obtain ⟨hl, hh⟩ := a1 h hu
    rcases List.mem_cons.mp hc with rfl | hc
    · have hs : SatList (assignment G) (positiveCo u 9 leftTail) := by
        apply pos_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
        change lTailSet.card < 9 + (lTailSet.filter (G.Adj (vertex u))).card
        have hc : lTailSet.card = 9 := by decide
        omega
      apply pos_sat_ext hgf (by omega) (by decide) hs
      have eq : selectK 9 leftTail = [leftTail] := by decide
      change clause (eList u leftTail) [] ∈ (selectK 9 leftTail).map (fun s => clause (eList u s) [])
      rw [eq]
      exact List.mem_cons_self
    · exact neg_sat_ext hgf (by omega) (by decide)
        (neg_card (by omega) (by decide) (fun hx => by have := range_info hx; omega) hh) _ hc
  · apply sat_flat
    intro v hv
    have hv' := range_info hv
    apply neg_sat_ext hgf (by omega) (by decide)
    exact neg_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
      (Nat.lt_succ_of_le (h.crossLeft _ (lt_sub (mem_vertexSet hv))).1)
  · exact sat_flat (fun _ hu => m_lower h hgf hu)
  · exact lower_a h hgf
  · exact lower_b h hgf
  · exact aux_sat 10 a 8 bRange g aRange 276
  · exact aux_sat 17 b 7 aRange g bRange auxA.2
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    have hv' := range_info hv
    have hs : SatList (assignment G) (positiveCo v 7 bRange) := by
      apply pos_card (by omega) (by decide) (fun hx => by have := range_info hx; omega)
      change bSet.card < 7 + (bSet.filter (G.Adj (vertex v))).card
      have hc : bSet.card = 7 := by decide
      have := m_b_nonempty h hv
      omega
    apply pos_sat_ext hgf (by omega) (by decide) hs
    have eq : selectK 7 bRange = [bRange] := by decide
    change clause (eList v bRange) [] ∈ (selectK 7 bRange).map (fun s => clause (eList v s) [])
    rw [eq]
    exact List.mem_cons_self
  · exact common_sat h hgf

private def part (v : Nat) : Nat :=
  if v < 2 then v else if v < 10 then 2 else if v < 17 then 3 else 4

private def blockPin (a b i j : Nat) : Bool :=
  if part i != part j then false
  else if part i == 2 then wEdge mWord (i - 2) (j - 2)
  else if part i == 3 then wEdge a (i - 10) (j - 10)
  else if part i == 4 then wEdge b (i - 17) (j - 17)
  else false

private def Legal (a b : Nat) (σ : Equiv.Perm (Fin 24)) : Prop :=
  (∀ i : Fin 24, part (σ i).val = part i.val) ∧
  (∀ i j : Fin 24, blockPin a b (σ i).val (σ j).val = blockPin a b i.val j.val)

private theorem block_iff (σ : Equiv.Perm (Fin 24)) (h : ∀ i, part (σ i).val = part i.val)
    (v : Fin 24) :
    (σ v ∈ lSet ↔ v ∈ lSet) ∧ (σ v ∈ mSet ↔ v ∈ mSet) ∧ (σ v ∈ aSet ↔ v ∈ aSet) ∧
    (σ v ∈ bSet ↔ v ∈ bSet) ∧ (σ v ∈ rSet ↔ v ∈ rSet) := by
  have tbl : ∀ i j : Fin 24, part i.val = part j.val →
      (i ∈ lSet ↔ j ∈ lSet) ∧ (i ∈ mSet ↔ j ∈ mSet) ∧ (i ∈ aSet ↔ j ∈ aSet) ∧
      (i ∈ bSet ↔ j ∈ bSet) ∧ (i ∈ rSet ↔ j ∈ rSet) := by decide +kernel
  exact tbl (σ v) v (h v)

private theorem legal_pins {a b : Nat} {σ : Equiv.Perm (Fin 24)} (h : Legal a b σ) :
    σ 0 = 0 ∧ σ 1 = 1 := by
  have h0 : ∀ i : Fin 24, part i.val = 0 → i = 0 := by decide
  have h1 : ∀ i : Fin 24, part i.val = 1 → i = 1 := by decide
  exact ⟨h0 _ (h.1 0), h1 _ (h.1 1)⟩

private theorem same_block_uv (start size tag : Nat) (hb : start + size ≤ 24)
    (ht : ∀ v : Fin 24, part v.val = tag ↔ start ≤ v.val ∧ v.val < start + size)
    (σ : Equiv.Perm (Fin 24)) (h : ∀ i, part (σ i).val = part i.val) {i : Nat} (hi : i < size) :
    ∃ j < size, σ (vertex (start + i)) = vertex (start + j) := by
  have hv : (vertex (start + i)).val = start + i := Nat.mod_eq_of_lt (by omega)
  have hp := (ht _).mpr ⟨by rw [hv]; omega, by rw [hv]; omega⟩
  have hb' := (ht _).mp ((h _).trans hp)
  refine ⟨(σ (vertex (start + i))).val - start, by omega, ?_⟩
  rw [show start + ((σ (vertex (start + i))).val - start) = (σ (vertex (start + i))).val by omega, vertex_val]

private theorem transport_pin {a b : Nat} {G : SimpleGraph (Fin 24)}
    {σ : Equiv.Perm (Fin 24)} (hs : Legal a b σ) {start size tag w : Nat}
    (hb : start + size ≤ 24)
    (hTag : ∀ v : Fin 24, part v.val = tag ↔ start ≤ v.val ∧ v.val < start + size)
    (hPin : ∀ i j : Nat, i < size → j < size →
      blockPin a b (vertex (start + i)).val (vertex (start + j)).val = wEdge w i j)
    (h : Pinned G start size w) :
    Pinned (G.comap σ) start size w := by
  intro i hi j hj
  obtain ⟨i', hi', hei⟩ := same_block_uv start size tag hb hTag σ hs.1 hi
  obtain ⟨j', hj', hej⟩ := same_block_uv start size tag hb hTag σ hs.1 hj
  have he := hs.2 (vertex (start+i)) (vertex (start+j))
  rw [hei, hej, hPin _ _ hi' hj', hPin _ _ hi hj] at he
  change G.Adj (σ (vertex (start+i))) (σ (vertex (start+j))) ↔ _
  rw [hei, hej, h _ hi' _ hj', he]

private theorem pinsBlock {a b : Nat} :
    (∀ i j : Nat, i < 8 → j < 8 →
      blockPin a b (vertex (2+i)).val (vertex (2+j)).val = wEdge mWord i j) ∧
    (∀ i j : Nat, i < 7 → j < 7 →
      blockPin a b (vertex (10+i)).val (vertex (10+j)).val = wEdge a i j) ∧
    (∀ i j : Nat, i < 7 → j < 7 →
      blockPin a b (vertex (17+i)).val (vertex (17+j)).val = wEdge b i j) := by
  constructor
  · intro i j hi hj
    have h1 : (vertex (2+i)).val = 2+i := Nat.mod_eq_of_lt (by omega)
    have h2 : (vertex (2+j)).val = 2+j := Nat.mod_eq_of_lt (by omega)
    have hpi : part (2+i) = 2 := by
      simp [part, show ¬ 2+i < 2 by omega, show 2+i < 10 by omega]
    have hpj : part (2+j) = 2 := by
      simp [part, show ¬ 2+j < 2 by omega, show 2+j < 10 by omega]
    simp only [blockPin, h1, h2, hpi, hpj, Nat.reduceBEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    congr 1 <;> omega
  · constructor
    · intro i j hi hj
      have h1 : (vertex (10+i)).val = 10+i := Nat.mod_eq_of_lt (by omega)
      have h2 : (vertex (10+j)).val = 10+j := Nat.mod_eq_of_lt (by omega)
      have hpi : part (10+i) = 3 := by simp [part, show ¬10+i < 2 by omega, show ¬10+i < 10 by omega, show 10+i < 17 by omega]
      have hpj : part (10+j) = 3 := by simp [part, show ¬10+j < 2 by omega, show ¬10+j < 10 by omega, show 10+j < 17 by omega]
      simp only [blockPin, h1, h2, hpi, hpj, Nat.reduceBEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      congr 1 <;> omega
    · intro i j hi hj
      have h1 : (vertex (17+i)).val = 17+i := Nat.mod_eq_of_lt (by omega)
      have h2 : (vertex (17+j)).val = 17+j := Nat.mod_eq_of_lt (by omega)
      have hpi : part (17+i) = 4 := by simp [part, show ¬17+i < 2 by omega, show ¬17+i < 10 by omega, show ¬17+i < 17 by omega]
      have hpj : part (17+j) = 4 := by simp [part, show ¬17+j < 2 by omega, show ¬17+j < 10 by omega, show ¬17+j < 17 by omega]
      simp only [blockPin, h1, h2, hpi, hpj, Nat.reduceBEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      congr 1 <;> omega

private theorem model_comap {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) (σ : Equiv.Perm (Fin 24)) (hs : Legal a b σ) :
    Model a b (G.comap σ) := by
  have pL (v) := (block_iff σ hs.1 v).1
  have pM (v) := (block_iff σ hs.1 v).2.1
  have pA (v) := (block_iff σ hs.1 v).2.2.1
  have pB (v) := (block_iff σ hs.1 v).2.2.2.1
  have pR (v) := (block_iff σ hs.1 v).2.2.2.2
  obtain ⟨p0,p1⟩ := legal_pins hs
  let G' := G.comap σ
  have cL (v : Fin 24) : (lSet.filter (G'.Adj v)).card = (lSet.filter (G.Adj (σ v))).card :=
    filter_card_eq_of_equiv σ pL (fun _ _ => Iff.rfl)
  have cR (v : Fin 24) : (rSet.filter (G'.Adj v)).card = (rSet.filter (G.Adj (σ v))).card :=
    filter_card_eq_of_equiv σ pR (fun _ _ => Iff.rfl)
  refine ⟨h.noK4.comap (SimpleGraph.Embedding.comap σ.toEmbedding G).isContained,
    h.noI5.comap (SimpleGraph.Embedding.complEquiv
      (SimpleGraph.Embedding.comap σ.toEmbedding G)).isContained, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS hC
    refine h.noTri (S.map σ.toEmbedding) ?_ (isNClique_comap σ.toEmbedding hC)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    exact (pL v).mpr (hS hv)
  · intro S hS hC
    refine h.outR (S.map σ.toEmbedding) ?_ (isNClique_compl_comap σ.toEmbedding hC)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    exact (pR v).mpr (hS hv)
  · change G.Adj (σ 0) (σ 1)
    rw [p0,p1]
    exact h.adj01
  · intro x hx
    change ¬ G.Adj (σ 0) (σ x)
    rw [p0]
    exact h.not0M _ ((pM x).mpr hx)
  · intro x hx
    change G.Adj (σ 0) (σ x)
    rw [p0]
    exact h.yes0A _ ((pA x).mpr hx)
  · intro x hx
    change ¬ G.Adj (σ 0) (σ x)
    rw [p0]
    exact h.not0B _ ((pB x).mpr hx)
  · intro x hx
    rw [cL]
    exact h.leftBound _ ((pL x).mpr hx)
  · intro x hx
    rw [cR, degree_comap σ x]
    exact h.crossLeft _ ((pL x).mpr hx)
  · intro x hx
    rw [cR]
    exact h.rightBound _ ((pR x).mpr hx)
  · intro x hx
    rw [cL, degree_comap σ x]
    exact h.crossRight _ ((pR x).mpr hx)
  · have he : (rSet.filter (fun u => G'.Adj 0 u ∧ G'.Adj 1 u)).card =
        (rSet.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
      refine filter_card_eq_of_equiv σ pR (fun x _ => ?_)
      change (G.Adj (σ 0) (σ x) ∧ G.Adj (σ 1) (σ x)) ↔ _
      rw [p0,p1]
    rw [he]
    exact h.common01
  · exact transport_pin hs (by decide) (tag := 2) (by decide) pinsBlock.1 h.pinM
  · exact transport_pin hs (by decide) (tag := 3) (by decide) pinsBlock.2.1 h.pinA
  · exact transport_pin hs (by decide) (tag := 4) (by decide) pinsBlock.2.2 h.pinB

private theorem lex_orbit {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] (h : Model a b G) :
    ∃ σ : Equiv.Perm (Fin 24), Legal a b σ ∧ ∀ τ : Equiv.Perm (Fin 24), Legal a b τ →
      lexValNat (readEdge (G.comap σ)) symOrder ≤ lexValNat (readEdge ((G.comap σ).comap τ)) symOrder := by
  classical
  let S := (Finset.univ : Finset (Equiv.Perm (Fin 24))).filter (Legal a b)
  let score (σ : Equiv.Perm (Fin 24)) := lexValNat (readEdge (G.comap σ)) symOrder
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image S score
    ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ _ => rfl⟩⟩
  have hs := (mem_filter.mp hσ).2
  refine ⟨σ, hs, fun τ ht => ?_⟩
  have hYes : τ.trans σ ∈ S := mem_filter.mpr ⟨mem_univ _,
    fun i => (hs.1 (τ i)).trans (ht.1 i), fun i j => (hs.2 (τ i) (τ j)).trans (ht.2 i j)⟩
  exact hmin (τ.trans σ) hYes

private def fullNatPerm (start size code : Nat) : List Nat :=
  (List.range 24).map fun v =>
    if start ≤ v ∧ v < start + size then start + ((code >>> (4*(v - start))) % 16) else v

private def listed (p : List Nat) (i : Fin 24) : Fin 24 := vertex (getAt p i.val)

private def GoodList (a b : Nat) (p : List Nat) : Prop :=
  (∀ i : Fin 24, getAt p i.val < 24) ∧
  Function.Injective (listed p) ∧
  (∀ i : Fin 24, part (listed p i).val = part i.val) ∧
  (∀ i j : Fin 24, blockPin a b (listed p i).val (listed p j).val = blockPin a b i.val j.val)

local instance (a b : Nat) (p : List Nat) : Decidable (GoodList a b p) := by
  unfold GoodList
  infer_instance

private def permsFor (a b : Nat) : List (List Nat) :=
  (((auto8.map (fullNatPerm 2 8)) ++
    ((auto7.lookup a).getD []).map (fullNatPerm 10 7) ++
    ((auto7.lookup b).getD []).map (fullNatPerm 17 7)).take 40).filter
    (fun p => decide (GoodList a b p))

private def symAppend : List (List Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: ps, nv =>
    let res := symChainClauses none (diffPairsAux p symOrder 12) nv
    res.1 ++ symAppend ps res.2

private def formula (a b : Nat) : List (Nat × Nat) :=
  let base := baseClauses a b
  base.1 ++ symAppend (permsFor a b) base.2

set_option maxHeartbeats 0 in
private theorem sym_sat {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hLex : ∀ τ : Equiv.Perm (Fin 24), Legal a b τ →
      lexValNat (readEdge G) symOrder ≤ lexValNat (readEdge (G.comap τ)) symOrder) :
    ∀ (ps : List (List Nat)) (nv : Nat) (f : Nat → Bool),
      276 ≤ nv → (∀ v < 276, f v = assignment G v) → (∀ p ∈ ps, GoodList a b p) →
      ∃ g : Nat → Bool, (∀ v < nv, g v = f v) ∧ SatList g (symAppend ps nv) := by
  intro ps
  induction ps with
  | nil =>
    intro nv f _ _ _
    exact ⟨f, fun _ _ => rfl, by simp [SatList, symAppend]⟩
  | cons p ps ih =>
    intro nv f hnv hf hps
    obtain ⟨hp, hinj, hpart, hpin⟩ := hps p List.mem_cons_self
    let τ : Equiv.Perm (Fin 24) := Equiv.ofBijective (listed p) (Finite.injective_iff_bijective.mp hinj)
    have hτ : Legal a b τ := ⟨hpart, hpin⟩
    have hraw (i : Nat) (hi : i < 24) : getAt p i < 24 := hp ⟨i, hi⟩
    have happ (i : Nat) (hi : i < 24) : (τ (vertex i)).val = getAt p i := by
      change (getAt p (i % 24)) % 24 = _
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (hraw i hi)]
    have horder : ∀ p ∈ symOrder, p.1 < 24 ∧ p.2 < 24 ∧ p.1 ≠ p.2 := by decide +kernel
    -- The chain uses maximal order for its first assignment. Supply the relabeled graph first.
    have hall : ∀ i j : Nat, i < 24 → j < 24 → i ≠ j →
        f (edgeVar (getAt p i) (getAt p j)) = readEdge (G.comap τ) i j ∧
        f (edgeVar i j) = readEdge G i j := by
      intro i j hi hj hij
      have hvij : vertex i ≠ vertex j := by
        intro h
        exact hij (by simpa only [vertex, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val h)
      have hvτ := τ.injective.ne hvij
      have htij : getAt p i ≠ getAt p j := by
        rw [← happ i hi, ← happ j hj]
        exact fun h => hvτ (Fin.ext h)
      refine ⟨?_, read_literal hf hi hj hij⟩
      have hh := read_literal hf (hraw i hi) (hraw j hj) htij
      rw [← happ i hi, ← happ j hj, vertex_val, vertex_val] at hh
      change f (edgeVar (getAt p i) (getAt p j)) = decide (G.Adj (τ (vertex i)) (τ (vertex j)))
      simpa only [happ i hi, happ j hj] using hh
    have hChain := symChainClauses_sound hraw symOrder 12 none nv f true hnv hall horder
      (fun _ => rfl) (by intro _ h; cases h) (fun _ => hLex τ hτ)
    let res := symChainClauses none (diffPairsAux p symOrder 12) nv
    obtain ⟨hnv', f1, hf1, hvalid⟩ := hChain
    have hf1' (v : Nat) (hv : v < 276) : f1 v = assignment G v :=
      (hf1 v (lt_of_lt_of_le hv hnv)).trans (hf v hv)
    obtain ⟨g, hg, hgs⟩ := ih res.2 f1 (le_trans hnv hnv') hf1' (fun p hp => hps p (List.mem_cons_of_mem _ hp))
    refine ⟨g, fun v hv => (hg v (lt_of_lt_of_le hv hnv')).trans (hf1 v hv), sat_append ?_ hgs⟩
    intro c hc
    exact sat_agree (hvalid c hc).1.2 (hvalid c hc).2 hg

private theorem formula_sat {a b : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (h : Model a b G) :
    ∃ f : Nat → Bool, SatList f (formula a b) := by
  obtain ⟨σ, hs, hLex⟩ := lex_orbit h
  have h' := model_comap h σ hs
  obtain ⟨f, hf, hbase⟩ := base_sat h'
  have hnv : 276 ≤ (baseClauses a b).2 := by
    exact le_trans (aux_size 10 a 8 bRange aRange 276)
      (aux_size 17 b 7 aRange bRange (auxGroup 10 a 8 bRange aRange 276).2)
  obtain ⟨g, hg, hgs⟩ := sym_sat hLex (permsFor a b) (baseClauses a b).2 f hnv hf
    (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  exact ⟨g, sat_append (hbase g hg) hgs⟩

private theorem lSet_eq : lSet = univ.filter (fun x : Fin 24 => x.val < 10) := by decide +kernel
private theorem mSet_eq : mSet = univ.filter (fun x : Fin 24 => 2 ≤ x.val ∧ x.val < 10) := by decide +kernel
private theorem rSet_eq : rSet = univ.filter (fun x : Fin 24 => 10 ≤ x.val) := by decide +kernel

private theorem m_cast (i : Fin 8) : vertex (2 + i.val) = ⟨2 + i.val, by omega⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (by omega))
private theorem a_cast (i : Fin 7) : vertex (10 + i.val) = ⟨10 + i.val, by omega⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (by omega))
private theorem b_cast (i : Fin 7) : vertex (17 + i.val) = ⟨17 + i.val, by omega⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (by omega))

private theorem from_pins {G : SimpleGraph (Fin 24)} {a b : Nat}
    (hA : ∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩)
    (hB : ∀ i : Fin 7, ¬ G.Adj 0 ⟨17 + i.val, by omega⟩)
    (hAadj : ∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔
      a.testBit (column j.val + i.val) = true))
    (hMadj : ∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔
      mWord.testBit (column j.val + i.val) = true))
    (hBadj : ∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔
      b.testBit (column j.val + i.val) = true)) :
    (∀ x ∈ aSet, G.Adj 0 x) ∧ (∀ x ∈ bSet, ¬ G.Adj 0 x) ∧
      Pinned G 2 8 mWord ∧ Pinned G 10 7 a ∧ Pinned G 17 7 b := by
  refine ⟨?_, ?_, pin_of_lt ?_, pin_of_lt ?_, pin_of_lt ?_⟩
  · intro x hx
    have hx' := (vertexSet_span_lo (by decide : 10+7 ≤ 24)).mp hx
    let i : Fin 7 := ⟨x.val - 10, by omega⟩
    have he : (⟨10 + i.val, by omega⟩ : Fin 24) = x := Fin.ext (by simp [i]; omega)
    rw [← he]
    exact hA i
  · intro x hx
    have hx' := (vertexSet_span_lo (by decide : 17+7 ≤ 24)).mp hx
    let i : Fin 7 := ⟨x.val - 17, by omega⟩
    have he : (⟨17 + i.val, by omega⟩ : Fin 24) = x := Fin.ext (by simp [i]; omega)
    rw [← he]
    exact hB i
  · intro i j hij
    simpa only [m_cast] using hMadj i j hij
  · intro i j hij
    simpa only [a_cast] using hAadj i j hij
  · intro i j hij
    simpa only [b_cast] using hBadj i j hij
private abbrev Key := Nat × Nat × List (Nat × Bool)

private inductive DecisionTree
  | leaf
  | split (v : Nat) (no yes : DecisionTree)

private def cubes (path : List (Nat × Bool)) : DecisionTree → List (List (Nat × Bool))
  | .leaf => [path]
  | .split v no yes => cubes (path ++ [(v, false)]) no ++ cubes (path ++ [(v, true)]) yes

private def cubeSat (f : Nat → Bool) (cube : List (Nat × Bool)) : Prop :=
  ∀ x ∈ cube, f x.1 = x.2

private theorem coversCube (f : Nat → Bool) (tree : DecisionTree) (path : List (Nat × Bool))
    (h : cubeSat f path) : ∃ c ∈ cubes path tree, cubeSat f c := by
  induction tree generalizing path with
  | leaf => exact ⟨path, List.mem_cons_self, h⟩
  | split v no yes ihNo ihYes =>
    let rest := path ++ [(v, f v)]
    have hr : cubeSat f rest := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · obtain rfl := List.mem_singleton.mp hx
        rfl
    cases hv : f v with
    | false =>
      obtain ⟨c, hc, hsc⟩ := ihNo (path ++ [(v, false)]) (by simpa [rest, hv] using hr)
      exact ⟨c, List.mem_append_left _ hc, hsc⟩
    | true =>
      obtain ⟨c, hc, hsc⟩ := ihYes (path ++ [(v, true)]) (by simpa [rest, hv] using hr)
      exact ⟨c, List.mem_append_right _ hc, hsc⟩

private def Refutes (key : Key) : Prop :=
  ∀ f : Nat → Bool, SatList f (formula key.1 key.2.1) → cubeSat f key.2.2 → False

private def Batch (ks : List Key) : Prop := ∀ k ∈ ks, Refutes k

private theorem batch_append {xs ys : List Key} (hx : Batch xs) (hy : Batch ys) : Batch (xs ++ ys) :=
  fun k hk => (List.mem_append.mp hk).elim (hx k) (hy k)

private theorem batch_cons {x : Key} {xs : List Key} (hx : Refutes x) (hs : Batch xs) : Batch (x :: xs) :=
  fun k hk => (List.mem_cons.mp hk).elim (fun e => e.symm ▸ hx) (hs k)

private theorem empty_batch : Batch [] := fun _ h => False.elim (List.not_mem_nil h)

private def treeTable : List ((Nat × Nat) × DecisionTree) := [
  ((944204, 35616), .leaf),
  ((944204, 101152), .leaf),
  ((944204, 166688), .leaf),
  ((944204, 232224), .leaf),
  ((944204, 428832), .leaf),
  ((944204, 494368), .leaf),
  ((944204, 1116960), .leaf),
  ((944204, 1149728), .leaf),
  ((944204, 1248032), .leaf),
  ((944204, 1280800), .leaf),
  ((944204, 1510176), .leaf),
  ((944204, 1542944), .leaf),
  ((944204, 117536), .leaf),
  ((944204, 183072), (.split 79 .leaf (.split 59 .leaf .leaf))),
  ((944204, 248608), .leaf),
  ((944204, 445216), .leaf),
  ((944204, 477984), (.split 214 .leaf (.split 233 .leaf (.split 203 (.split 79 .leaf (.split 224 .leaf (.split 59 .leaf (.split 164 .leaf (.split 248 .leaf .leaf))))) (.split 79 .leaf (.split 248 .leaf (.split 59 (.split 224 .leaf (.split 116 .leaf (.split 241 .leaf .leaf))) .leaf))))))),
  ((944204, 510752), .leaf),
  ((944204, 576288), .leaf),
  ((944204, 641824), .leaf),
  ((944204, 707360), (.split 79 .leaf (.split 59 (.split 233 .leaf .leaf) (.split 233 .leaf (.split 164 .leaf (.split 98 (.split 116 (.split 133 .leaf .leaf) .leaf) .leaf)))))),
  ((944204, 772896), .leaf),
  ((944204, 1166112), .leaf),
  ((944204, 1231648), (.split 79 .leaf (.split 59 (.split 233 .leaf (.split 116 .leaf (.split 98 .leaf (.split 133 .leaf (.split 104 (.split 139 (.split 164 .leaf .leaf) .leaf) .leaf))))) .leaf))),
  ((944204, 1264416), (.split 214 .leaf (.split 233 .leaf (.split 203 (.split 79 .leaf (.split 224 .leaf (.split 59 .leaf (.split 164 .leaf (.split 193 (.split 191 .leaf (.split 207 .leaf .leaf)) .leaf))))) (.split 79 (.split 133 .leaf .leaf) (.split 248 .leaf (.split 59 (.split 224 .leaf .leaf) (.split 164 .leaf (.split 193 (.split 191 .leaf (.split 224 (.split 228 .leaf .leaf) .leaf)) .leaf))))))))),
  ((944204, 1297184), .leaf),
  ((944204, 1493792), .leaf),
  ((944204, 1526560), .leaf),
  ((944204, 1559328), .leaf),
  ((944204, 1624864), (.split 79 .leaf .leaf)),
  ((944204, 1690400), .leaf),
  ((944204, 1755936), (.split 79 .leaf (.split 59 (.split 233 .leaf (.split 116 .leaf (.split 98 .leaf (.split 133 .leaf (.split 104 (.split 139 (.split 168 .leaf .leaf) .leaf) .leaf))))) (.split 233 .leaf (.split 164 .leaf (.split 98 (.split 116 .leaf (.split 170 (.split 203 .leaf (.split 224 .leaf .leaf)) .leaf)) .leaf)))))),
  ((944204, 1788704), (.split 214 .leaf (.split 233 .leaf (.split 203 (.split 79 .leaf (.split 224 .leaf .leaf)) (.split 79 .leaf (.split 248 .leaf (.split 59 .leaf (.split 164 .leaf (.split 224 .leaf (.split 241 .leaf .leaf)))))))))),
  ((944204, 1821472), .leaf),
  ((944204, 125728), .leaf),
  ((944204, 256800), .leaf),
  ((944204, 387872), .leaf),
  ((944204, 453408), (.split 79 .leaf (.split 59 (.split 233 .leaf (.split 116 .leaf (.split 98 .leaf (.split 133 .leaf .leaf)))) (.split 233 .leaf (.split 164 .leaf (.split 98 .leaf .leaf)))))),
  ((944204, 486176), (.split 214 .leaf (.split 233 .leaf (.split 203 (.split 79 .leaf (.split 224 .leaf (.split 59 .leaf .leaf))) (.split 79 (.split 133 .leaf (.split 64 .leaf .leaf)) (.split 248 .leaf (.split 59 (.split 224 (.split 116 .leaf (.split 98 .leaf .leaf)) .leaf) (.split 164 .leaf .leaf)))))))),
  ((944204, 518944), .leaf),
  ((944204, 846624), .leaf),
  ((944204, 912160), .leaf),
  ((944204, 1174304), .leaf),
  ((944204, 1305376), .leaf),
  ((944204, 1436448), .leaf),
  ((944204, 1501984), .leaf),
  ((944204, 1534752), .leaf),
  ((944204, 1567520), .leaf),
  ((944204, 63648), .leaf),
  ((944204, 129184), .leaf),
  ((944204, 260256), .leaf),
  ((944204, 456864), .leaf),
  ((944204, 522400), .leaf),
  ((944204, 1013920), .leaf),
  ((944204, 1046688), .leaf),
  ((944204, 1112224), .leaf),
  ((944204, 1177760), .leaf),
  ((944204, 1308832), .leaf),
  ((944204, 39584), .leaf),
  ((944204, 105120), (.split 79 .leaf (.split 59 (.split 233 .leaf (.split 116 .leaf (.split 98 (.split 139 (.split 203 (.split 214 .leaf .leaf) .leaf) .leaf) .leaf))) .leaf))),
  ((944204, 236192), .leaf),
  ((944204, 432800), (.split 79 .leaf (.split 59 .leaf (.split 233 .leaf (.split 164 .leaf (.split 98 .leaf .leaf)))))),
  ((944204, 498336), .leaf),
  ((944204, 891552), .leaf),
  ((944204, 1022624), .leaf),
  ((944204, 2038432), .leaf),
  ((944204, 2071200), .leaf),
  ((944204, 55968), .leaf),
  ((944204, 121504), .leaf),
  ((944204, 187040), .leaf),
  ((944204, 252576), .leaf),
  ((944204, 449184), (.split 79 .leaf .leaf)),
  ((944204, 481952), .leaf),
  ((944204, 514720), .leaf),
  ((944204, 580256), .leaf),
  ((944204, 645792), .leaf),
  ((944204, 711328), .leaf),
  ((944204, 776864), .leaf),
  ((944204, 842400), (.split 79 .leaf (.split 59 .leaf .leaf))),
  ((944204, 907936), .leaf),
  ((944204, 973472), .leaf),
  ((944204, 1006240), .leaf),
  ((944204, 1039008), .leaf),
  ((944204, 1628832), .leaf),
  ((944204, 1759904), .leaf),
  ((944204, 2022048), .leaf),
  ((944204, 64160), .leaf),
  ((944204, 129696), .leaf),
  ((944204, 260768), .leaf),
  ((944204, 326304), .leaf),
  ((1714691, 35616), .leaf),
  ((1714691, 101152), .leaf),
  ((1714691, 166688), .leaf),
  ((1714691, 232224), .leaf),
  ((1714691, 428832), .leaf),
  ((1714691, 494368), .leaf),
  ((1714691, 1116960), .leaf),
  ((1714691, 1149728), .leaf),
  ((1714691, 1248032), .leaf),
  ((1714691, 1280800), .leaf),
  ((1714691, 1510176), .leaf),
  ((1714691, 1542944), .leaf),
  ((1714691, 117536), .leaf),
  ((1714691, 183072), (.split 79 .leaf (.split 59 (.split 116 .leaf .leaf) .leaf))),
  ((1714691, 248608), .leaf),
  ((1714691, 445216), .leaf),
  ((1714691, 477984), (.split 214 .leaf (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 133 .leaf (.split 178 .leaf (.split 164 .leaf (.split 193 (.split 192 (.split 91 .leaf .leaf) .leaf) .leaf)))))) (.split 164 .leaf (.split 98 (.split 116 .leaf (.split 193 (.split 192 .leaf .leaf) .leaf)) (.split 133 .leaf .leaf))))))),
  ((1714691, 510752), .leaf),
  ((1714691, 576288), .leaf),
  ((1714691, 641824), .leaf),
  ((1714691, 707360), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 214 .leaf .leaf))) (.split 164 .leaf (.split 214 .leaf (.split 98 (.split 116 .leaf (.split 170 .leaf .leaf)) (.split 133 (.split 170 (.split 149 .leaf (.split 104 .leaf .leaf)) .leaf) .leaf))))))),
  ((1714691, 772896), .leaf),
  ((1714691, 1166112), .leaf),
  ((1714691, 1231648), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 214 .leaf (.split 133 .leaf (.split 104 (.split 139 (.split 164 (.split 61 .leaf .leaf) .leaf) .leaf) .leaf))))) .leaf))),
  ((1714691, 1264416), (.split 214 (.split 205 (.split 192 .leaf .leaf) .leaf) (.split 79 (.split 133 .leaf (.split 61 (.split 168 .leaf (.split 134 (.split 138 .leaf .leaf) .leaf)) .leaf)) (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 193 (.split 191 .leaf (.split 133 .leaf (.split 178 .leaf (.split 164 (.split 61 .leaf .leaf) (.split 61 .leaf .leaf))))) .leaf))) (.split 164 .leaf (.split 193 (.split 191 (.split 241 .leaf (.split 207 (.split 203 .leaf .leaf) .leaf)) (.split 98 (.split 116 (.split 133 .leaf (.split 100 (.split 153 .leaf (.split 134 .leaf .leaf)) (.split 103 .leaf .leaf))) (.split 100 (.split 133 .leaf (.split 178 .leaf (.split 149 .leaf .leaf))) (.split 103 (.split 133 .leaf (.split 178 .leaf (.split 149 .leaf .leaf))) .leaf))) (.split 133 (.split 149 .leaf (.split 178 (.split 80 .leaf .leaf) .leaf)) .leaf))) (.split 206 .leaf (.split 98 (.split 116 .leaf .leaf) (.split 133 .leaf .leaf))))))))),
  ((1714691, 1297184), .leaf),
  ((1714691, 1493792), .leaf),
  ((1714691, 1526560), .leaf),
  ((1714691, 1559328), .leaf),
  ((1714691, 1624864), (.split 79 .leaf (.split 59 .leaf .leaf))),
  ((1714691, 1690400), .leaf),
  ((1714691, 1755936), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 214 .leaf (.split 133 .leaf (.split 104 (.split 139 (.split 168 .leaf .leaf) .leaf) .leaf))))) (.split 164 .leaf (.split 214 .leaf (.split 98 (.split 116 .leaf (.split 170 (.split 103 (.split 133 .leaf (.split 178 .leaf (.split 184 (.split 151 .leaf .leaf) .leaf))) .leaf) .leaf)) .leaf)))))),
  ((1714691, 1788704), (.split 214 .leaf (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 133 .leaf .leaf))) (.split 164 .leaf (.split 98 (.split 116 .leaf .leaf) .leaf)))))),
  ((1714691, 1821472), .leaf),
  ((1714691, 125728), .leaf),
  ((1714691, 256800), .leaf),
  ((1714691, 387872), .leaf),
  ((1714691, 453408), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 214 .leaf .leaf))) (.split 164 .leaf (.split 214 .leaf (.split 98 .leaf .leaf)))))),
  ((1714691, 486176), (.split 214 .leaf (.split 79 (.split 133 .leaf (.split 64 (.split 170 (.split 136 .leaf .leaf) .leaf) (.split 62 (.split 165 .leaf (.split 103 .leaf .leaf)) .leaf))) (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 133 .leaf (.split 178 .leaf (.split 164 .leaf (.split 64 .leaf (.split 62 .leaf .leaf))))))) (.split 164 .leaf (.split 98 (.split 116 .leaf (.split 103 (.split 133 .leaf (.split 178 .leaf .leaf)) (.split 101 (.split 136 .leaf (.split 135 .leaf .leaf)) .leaf))) .leaf)))))),
  ((1714691, 518944), .leaf),
  ((1714691, 846624), .leaf),
  ((1714691, 912160), .leaf),
  ((1714691, 1174304), .leaf),
  ((1714691, 1305376), .leaf),
  ((1714691, 1436448), .leaf),
  ((1714691, 1501984), .leaf),
  ((1714691, 1534752), .leaf),
  ((1714691, 1567520), .leaf),
  ((1714691, 63648), .leaf),
  ((1714691, 129184), .leaf),
  ((1714691, 260256), .leaf),
  ((1714691, 456864), .leaf),
  ((1714691, 522400), .leaf),
  ((1714691, 1013920), .leaf),
  ((1714691, 1046688), .leaf),
  ((1714691, 1112224), .leaf),
  ((1714691, 1177760), .leaf),
  ((1714691, 1308832), .leaf),
  ((1714691, 39584), .leaf),
  ((1714691, 105120), (.split 79 (.split 133 (.split 104 (.split 164 .leaf (.split 178 .leaf (.split 214 .leaf (.split 170 (.split 80 .leaf (.split 81 .leaf .leaf)) .leaf)))) .leaf) .leaf) (.split 59 (.split 116 .leaf (.split 98 (.split 214 .leaf (.split 139 (.split 203 (.split 25 (.split 27 (.split 29 (.split 36 (.split 60 .leaf (.split 63 .leaf (.split 100 .leaf .leaf))) (.split 60 .leaf (.split 63 .leaf (.split 100 .leaf .leaf)))) (.split 36 (.split 60 .leaf (.split 63 .leaf .leaf)) .leaf)) (.split 36 (.split 60 .leaf (.split 63 .leaf (.split 100 .leaf .leaf))) .leaf)) (.split 36 (.split 60 .leaf (.split 63 .leaf (.split 100 .leaf .leaf))) (.split 60 .leaf (.split 63 .leaf .leaf)))) (.split 25 .leaf (.split 36 (.split 60 .leaf (.split 63 .leaf .leaf)) .leaf))) .leaf)) (.split 214 .leaf (.split 133 .leaf (.split 104 (.split 139 (.split 164 (.split 178 .leaf (.split 60 .leaf (.split 80 .leaf (.split 61 (.split 179 (.split 134 (.split 117 .leaf .leaf) .leaf) .leaf) (.split 152 .leaf .leaf))))) .leaf) .leaf) .leaf))))) (.split 164 .leaf (.split 214 .leaf (.split 98 (.split 116 .leaf (.split 170 .leaf .leaf)) .leaf)))))),
  ((1714691, 236192), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf .leaf)) .leaf))),
  ((1714691, 432800), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf (.split 214 .leaf (.split 133 .leaf .leaf)))) (.split 164 .leaf (.split 214 .leaf (.split 98 .leaf (.split 133 (.split 170 .leaf .leaf) .leaf))))))),
  ((1714691, 498336), .leaf),
  ((1714691, 891552), .leaf),
  ((1714691, 1022624), .leaf),
  ((1714691, 2038432), .leaf),
  ((1714691, 2071200), .leaf),
  ((1714691, 55968), .leaf),
  ((1714691, 121504), .leaf),
  ((1714691, 187040), .leaf),
  ((1714691, 252576), .leaf),
  ((1714691, 449184), (.split 79 .leaf (.split 59 .leaf .leaf))),
  ((1714691, 481952), (.split 193 .leaf .leaf)),
  ((1714691, 514720), .leaf),
  ((1714691, 580256), .leaf),
  ((1714691, 645792), .leaf),
  ((1714691, 711328), .leaf),
  ((1714691, 776864), .leaf),
  ((1714691, 842400), (.split 79 .leaf (.split 59 (.split 116 .leaf (.split 98 .leaf .leaf)) .leaf))),
  ((1714691, 907936), (.split 79 .leaf (.split 59 .leaf .leaf))),
  ((1714691, 973472), .leaf),
  ((1714691, 1006240), .leaf),
  ((1714691, 1039008), .leaf),
  ((1714691, 1628832), .leaf),
  ((1714691, 1759904), .leaf),
  ((1714691, 2022048), .leaf),
  ((1714691, 64160), .leaf),
  ((1714691, 129696), .leaf),
  ((1714691, 260768), .leaf),
  ((1714691, 326304), .leaf)
]
private def treeFor (a b : Nat) : DecisionTree := (treeTable.lookup (a,b)).getD .leaf
private def bs : List Nat := [35616, 101152, 166688, 232224, 428832, 494368, 1116960, 1149728, 1248032, 1280800, 1510176, 1542944, 117536, 183072, 248608, 445216, 477984, 510752, 576288, 641824, 707360, 772896, 1166112, 1231648, 1264416, 1297184, 1493792, 1526560, 1559328, 1624864, 1690400, 1755936, 1788704, 1821472, 125728, 256800, 387872, 453408, 486176, 518944, 846624, 912160, 1174304, 1305376, 1436448, 1501984, 1534752, 1567520, 63648, 129184, 260256, 456864, 522400, 1013920, 1046688, 1112224, 1177760, 1308832, 39584, 105120, 236192, 432800, 498336, 891552, 1022624, 2038432, 2071200, 55968, 121504, 187040, 252576, 449184, 481952, 514720, 580256, 645792, 711328, 776864, 842400, 907936, 973472, 1006240, 1039008, 1628832, 1759904, 2022048, 64160, 129696, 260768, 326304]
private def keys1 : List Key := [
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, true), (60, true), (63, true)]),
  (944204, 101152, []),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, false)]),
  (1714691, 846624, []),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, true)]),
  (1714691, 1436448, []),
  (1714691, 183072, [(79, true), (59, false), (116, true)]),
  (944204, 973472, []),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, true)]),
  (944204, 907936, []),
  (1714691, 1690400, []),
  (944204, 432800, [(79, true), (59, false)]),
  (944204, 1436448, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, false)]),
  (1714691, 1297184, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, false), (133, true), (178, true)]),
  (944204, 260256, []),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, false), (133, true), (64, true)]),
  (1714691, 776864, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, false), (133, true), (178, false)]),
  (1714691, 236192, [(79, true), (59, false), (116, true), (98, true)]),
  (944204, 456864, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, false)]),
  (944204, 432800, [(79, true), (59, true), (233, true), (164, true), (98, true)]),
  (944204, 1690400, []),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, true), (36, false), (60, true), (63, true)]),
  (944204, 776864, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, true)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, false)]),
  (1714691, 1305376, []),
  (1714691, 105120, [(79, false), (133, false), (104, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, false), (133, true), (178, true), (149, false)]),
  (1714691, 456864, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, true), (103, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, true), (206, true), (98, true), (133, true)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (61, false)]),
  (944204, 125728, []),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, false)]),
  (944204, 522400, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, true)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true)]),
  (1714691, 260256, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, false), (60, true), (63, true)]),
  (1714691, 1166112, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, true), (36, true)]),
  (1714691, 522400, []),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, true)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, false), (165, true), (103, true)]),
  (944204, 1308832, []),
  (944204, 1112224, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, false)]),
  (1714691, 1013920, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (193, false), (192, false)]),
  (1714691, 1308832, []),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, true), (178, false)]),
  (1714691, 1788704, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true)]),
  (944204, 1534752, []),
  (1714691, 1755936, [(79, true), (59, false), (116, false)]),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, false), (168, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, true), (133, true)]),
  (1714691, 236192, [(79, true), (59, false), (116, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, false), (149, true), (104, false)]),
  (944204, 1166112, []),
  (1714691, 707360, [(79, true), (59, false), (116, false)]),
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, true)]),
  (944204, 256800, []),
  (1714691, 486176, [(214, true), (79, false), (133, false)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true)]),
  (944204, 645792, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, true), (152, true)]),
  (944204, 387872, []),
  (944204, 486176, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, false)]),
  (944204, 39584, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, true), (170, false), (80, true), (81, false)]),
  (1714691, 1534752, []),
  (944204, 1264416, [(214, false)]),
  (1714691, 183072, [(79, true), (59, false), (116, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, false), (133, true), (178, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, false), (79, true), (224, true)]),
  (1714691, 1501984, []),
  (944204, 1149728, []),
  (944204, 183072, [(79, true), (59, true)]),
  (944204, 1501984, []),
  (1714691, 1177760, []),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, false), (164, false)]),
  (944204, 1231648, [(79, true), (59, false), (233, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, true)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, false), (203, true), (224, false)]),
  (944204, 1297184, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (64, true), (62, false)]),
  (1714691, 256800, []),
  (1714691, 1559328, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, true), (170, false), (80, true), (81, true)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, false)]),
  (944204, 105120, [(79, true), (59, true)]),
  (944204, 166688, []),
  (944204, 449184, [(79, true)]),
  (944204, 260768, []),
  (944204, 1755936, [(79, false)]),
  (944204, 707360, [(79, true), (59, false), (233, true)]),
  (944204, 2038432, []),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, true)]),
  (1714691, 477984, [(214, false)]),
  (1714691, 2038432, []),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, false), (241, true), (207, false), (203, true)]),
  (1714691, 387872, []),
  (1714691, 1788704, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, true), (36, false), (60, false)]),
  (944204, 453408, [(79, true), (59, true), (233, true), (164, false)])
]

private def keys2 : List Key := [
  (944204, 1624864, [(79, true)]),
  (1714691, 252576, []),
  (944204, 1567520, []),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, true)]),
  (1714691, 645792, []),
  (1714691, 449184, [(79, true), (59, true)]),
  (1714691, 117536, []),
  (1714691, 481952, [(193, false)]),
  (1714691, 260768, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, true), (178, false), (80, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, true), (60, true), (63, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, false)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false)]),
  (944204, 1624864, [(79, false)]),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, true), (206, true), (98, false), (116, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, false), (149, false)]),
  (1714691, 1542944, []),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true)]),
  (1714691, 166688, []),
  (1714691, 973472, []),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, false), (133, true), (178, true), (149, false)]),
  (1714691, 125728, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, false)]),
  (1714691, 907936, [(79, true), (59, true)]),
  (944204, 252576, []),
  (1714691, 1264416, [(214, false), (205, true)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, false), (203, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, true), (100, false)]),
  (1714691, 477984, [(214, true), (79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, false), (60, true), (63, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, false), (192, false), (91, false)]),
  (1714691, 1624864, [(79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, true), (63, true), (100, true)]),
  (1714691, 64160, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, false)]),
  (1714691, 1624864, [(79, true), (59, true)]),
  (944204, 117536, []),
  (1714691, 2022048, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, false), (153, true), (134, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (168, false)]),
  (1714691, 711328, []),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, true)]),
  (944204, 236192, []),
  (944204, 64160, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, false)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, true)]),
  (944204, 711328, []),
  (944204, 477984, [(214, true), (233, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, false), (191, true), (224, false), (228, false)]),
  (1714691, 891552, []),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, false)]),
  (944204, 891552, []),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, false)]),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, false)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, true), (63, false)]),
  (1714691, 453408, [(79, true), (59, false), (116, true), (98, true), (214, true)]),
  (944204, 1231648, [(79, false)]),
  (944204, 842400, [(79, true), (59, false)]),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, false), (164, true)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, false), (116, false)]),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (168, true)]),
  (1714691, 1788704, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true)]),
  (944204, 183072, [(79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, true), (63, true), (100, false)]),
  (944204, 105120, [(79, false)]),
  (1714691, 1493792, []),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, false)]),
  (1714691, 39584, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, false)]),
  (944204, 576288, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, false), (133, false)]),
  (944204, 183072, [(79, true), (59, false)]),
  (1714691, 432800, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, false), (60, true), (63, true), (100, true)]),
  (944204, 55968, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, true)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, true)]),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, false), (168, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, true)]),
  (1714691, 576288, []),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, false)]),
  (944204, 1493792, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, false)]),
  (944204, 35616, []),
  (944204, 486176, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true)]),
  (944204, 432800, [(79, true), (59, true), (233, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, false)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, false), (151, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, true), (63, true), (100, true)]),
  (1714691, 453408, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 432800, [(79, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, false), (60, true), (63, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, false), (191, true), (207, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, false), (153, true), (134, true)]),
  (944204, 1559328, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, false), (136, true), (135, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, true), (63, false)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, true)]),
  (1714691, 1624864, [(79, true), (59, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (224, true), (241, true)]),
  (1714691, 1022624, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, false), (60, true), (63, true), (100, true)]),
  (944204, 842400, [(79, false)]),
  (944204, 1177760, []),
  (1714691, 1788704, [(214, true), (79, false)]),
  (944204, 453408, [(79, true), (59, true), (233, false)])
]

private def keys3 : List Key := [
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, false), (116, true), (98, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, false), (60, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false)]),
  (944204, 498336, []),
  (944204, 1116960, []),
  (1714691, 842400, [(79, true), (59, false), (116, true), (98, true)]),
  (944204, 105120, [(79, true), (59, false), (233, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, false), (179, false), (134, false), (117, false)]),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, false)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, true)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, false), (133, true)]),
  (944204, 453408, [(79, true), (59, false), (233, true), (116, true), (98, false)]),
  (1714691, 183072, [(79, true), (59, true)]),
  (1714691, 453408, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, true), (206, true), (98, true), (133, false)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, true)]),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, false), (139, true)]),
  (1714691, 432800, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true)]),
  (944204, 445216, []),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, true)]),
  (1714691, 428832, []),
  (1714691, 707360, [(79, true), (59, false), (116, true), (98, true), (214, true)]),
  (1714691, 518944, []),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (248, true)]),
  (944204, 486176, [(214, true), (233, true), (203, false), (79, true), (224, false)]),
  (1714691, 1231648, [(79, true), (59, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, true)]),
  (944204, 486176, [(214, true), (233, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, false), (179, false), (134, true)]),
  (944204, 510752, []),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, true), (178, true), (164, false), (61, true)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, false), (191, true), (224, false), (228, true)]),
  (1714691, 1788704, [(214, true), (79, true), (59, false), (116, true), (98, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, true)]),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, true), (178, true), (164, false), (61, false)]),
  (944204, 453408, [(79, false)]),
  (944204, 1264416, [(214, true), (233, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, false)]),
  (944204, 248608, []),
  (1714691, 2071200, []),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, false), (165, false)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, false)]),
  (944204, 1788704, [(214, false)]),
  (1714691, 1264416, [(214, false), (205, false), (192, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false)]),
  (1714691, 1788704, [(214, true), (79, true), (59, true), (164, true), (98, true)]),
  (1714691, 1264416, [(214, false), (205, false), (192, false)]),
  (1714691, 445216, []),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, false), (139, false), (203, false), (214, true)]),
  (1714691, 432800, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 1788704, [(214, true), (79, true), (59, true), (164, false)]),
  (1714691, 842400, [(79, true), (59, true)]),
  (1714691, 105120, [(79, true), (59, true), (164, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, false), (191, false)]),
  (1714691, 1526560, []),
  (944204, 842400, [(79, true), (59, true)]),
  (944204, 453408, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, false), (133, false)]),
  (944204, 187040, []),
  (1714691, 236192, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, true), (178, false), (80, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, false), (153, false)]),
  (944204, 432800, [(79, true), (59, true), (233, true), (164, true), (98, false)]),
  (944204, 1755936, [(79, true), (59, true), (233, false)]),
  (1714691, 907936, [(79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, false), (241, true), (207, false), (203, false)]),
  (1714691, 510752, []),
  (944204, 1280800, []),
  (944204, 1006240, []),
  (1714691, 486176, [(214, false)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, false), (133, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (224, true), (241, false)]),
  (1714691, 1264416, [(214, true), (79, false), (133, false)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, false)]),
  (944204, 772896, []),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, false)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, false)]),
  (1714691, 326304, []),
  (1714691, 1116960, []),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, false)]),
  (1714691, 842400, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, false), (241, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, false), (133, true), (178, true), (149, true)]),
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, false), (168, false)]),
  (1714691, 453408, [(79, true), (59, false), (116, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, false), (191, true), (224, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, true), (152, false)]),
  (1714691, 1755936, [(79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, true)]),
  (1714691, 449184, [(79, false)]),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, false)]),
  (1714691, 1280800, []),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, true), (178, true), (164, true), (61, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, true)]),
  (944204, 486176, [(214, false)]),
  (944204, 580256, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, false), (241, true), (207, true)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, false)]),
  (944204, 477984, [(214, false)]),
  (1714691, 187040, []),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (193, true)]),
  (1714691, 453408, [(79, true), (59, true), (164, true), (214, true), (98, true)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, false)]),
  (944204, 2071200, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (64, true), (62, true)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true), (116, true), (241, true)]),
  (1714691, 121504, []),
  (1714691, 105120, [(79, true), (59, false), (116, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, false), (79, false)]),
  (944204, 1628832, [])
]

private def keys4 : List Key := [
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, false), (191, false)]),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (248, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, true), (178, true)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, false)]),
  (1714691, 1628832, []),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, false)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true), (116, false)]),
  (944204, 1231648, [(79, true), (59, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, false)]),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, false), (139, false), (203, true)]),
  (1714691, 1006240, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, false), (179, false), (134, false), (117, true)]),
  (1714691, 494368, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, false), (133, false)]),
  (944204, 453408, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true)]),
  (1714691, 453408, [(79, true), (59, true), (164, true), (214, true), (98, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, false), (133, true), (178, true), (149, true)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, false), (165, true), (103, false)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, true), (62, true)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, false), (136, false)]),
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, false), (168, true), (134, false), (138, true)]),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, false), (133, false)]),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (1714691, 486176, [(214, true), (79, false), (133, true), (64, false), (170, false), (136, true)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (193, false), (192, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, false)]),
  (1714691, 907936, [(79, true), (59, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, false), (133, true), (178, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, false), (191, true), (207, false)]),
  (944204, 1755936, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, true), (170, false), (203, true), (224, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, false)]),
  (944204, 453408, [(79, true), (59, true), (233, true), (164, true), (98, false)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, true), (98, true)]),
  (944204, 1821472, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, true), (170, false), (80, false)]),
  (944204, 121504, []),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, false)]),
  (1714691, 453408, [(79, true), (59, true), (164, false)]),
  (944204, 477984, [(214, true), (233, true), (203, false), (79, true), (224, false)]),
  (944204, 453408, [(79, true), (59, true), (233, true), (164, true), (98, true)]),
  (944204, 514720, []),
  (1714691, 1788704, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, false)]),
  (1714691, 481952, [(193, true)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 912160, []),
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, false), (168, true), (134, false), (138, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, true), (133, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, false)]),
  (1714691, 772896, []),
  (944204, 481952, []),
  (1714691, 707360, [(79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, false)]),
  (1714691, 432800, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, true), (224, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, true), (206, false)]),
  (1714691, 248608, []),
  (1714691, 1788704, [(214, true), (79, true), (59, false), (116, false)]),
  (1714691, 580256, []),
  (944204, 432800, [(79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, false), (133, true), (100, true), (103, true)]),
  (944204, 1264416, [(214, true), (233, true), (203, false), (79, true), (224, true), (59, true), (164, true), (193, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, true), (178, true), (164, true), (61, false)]),
  (1714691, 1112224, []),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, false), (133, true), (64, false)]),
  (944204, 486176, [(214, true), (233, true), (203, false), (79, false)]),
  (944204, 1046688, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, false), (192, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, true), (206, true), (98, false), (116, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, false)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, true), (116, true), (241, false)]),
  (1714691, 1510176, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, false)]),
  (1714691, 63648, []),
  (944204, 707360, [(79, true), (59, true), (233, true), (164, true), (98, false), (116, false), (133, true)]),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, false)]),
  (944204, 1174304, []),
  (944204, 1013920, []),
  (1714691, 101152, []),
  (1714691, 1231648, [(79, true), (59, false), (116, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (64, false)]),
  (1714691, 183072, [(79, false)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, false), (139, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, true)]),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, false)]),
  (1714691, 449184, [(79, true), (59, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, false)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, false)]),
  (944204, 428832, []),
  (944204, 432800, [(79, true), (59, true), (233, true), (164, false)]),
  (944204, 1542944, []),
  (1714691, 1788704, [(214, false)]),
  (1714691, 477984, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (193, true)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, false), (149, true), (104, true)]),
  (1714691, 707360, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, true)]),
  (944204, 105120, [(79, true), (59, false), (233, true), (116, true), (98, false), (139, false), (203, false), (214, false)]),
  (1714691, 498336, []),
  (1714691, 1264416, [(214, true), (79, false), (133, true), (61, false), (168, true), (134, true)]),
  (1714691, 1264416, [(214, true), (79, true), (59, false), (116, true), (98, true), (193, false), (191, true), (133, false)]),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, true)]),
  (944204, 477984, [(214, true), (233, true), (203, true), (79, false)]),
  (944204, 1510176, []),
  (944204, 326304, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, false)]),
  (1714691, 129696, []),
  (944204, 449184, [(79, false)]),
  (1714691, 236192, [(79, true), (59, true)]),
  (1714691, 236192, [(79, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, true), (103, true)]),
  (944204, 494368, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, true), (36, false), (60, true), (63, true), (100, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (1714691, 1174304, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, false)]),
  (944204, 707360, [(79, true), (59, true), (233, false)]),
  (944204, 129696, []),
  (1714691, 232224, []),
  (944204, 912160, []),
  (944204, 846624, []),
  (1714691, 1039008, []),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, false), (136, false)]),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, false)]),
  (944204, 641824, []),
  (1714691, 1567520, []),
  (944204, 1022624, []),
  (944204, 1039008, []),
  (1714691, 514720, []),
  (944204, 1305376, []),
  (1714691, 432800, [(79, true), (59, false), (116, false)]),
  (1714691, 1821472, []),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, true), (178, true), (214, true), (170, true)]),
  (944204, 518944, []),
  (1714691, 55968, []),
  (1714691, 477984, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, true), (178, true), (164, true), (193, false), (192, false), (91, true)]),
  (1714691, 1248032, []),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, false)]),
  (1714691, 641824, []),
  (1714691, 1231648, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (61, true)]),
  (944204, 232224, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, false)]),
  (944204, 1788704, [(214, true), (233, false)]),
  (1714691, 842400, [(79, false)]),
  (944204, 1755936, [(79, true), (59, false), (233, false)]),
  (944204, 1526560, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, true), (25, true), (36, false), (60, true), (63, false)]),
  (1714691, 707360, [(79, true), (59, false), (116, true), (98, false)]),
  (1714691, 486176, [(214, true), (79, true), (59, true), (164, true), (98, false), (116, true), (103, true), (101, false), (136, true), (135, true)]),
  (1714691, 1759904, []),
  (944204, 1248032, []),
  (1714691, 486176, [(214, true), (79, true), (59, false), (116, true), (98, true), (133, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, true), (36, true), (60, false)]),
  (1714691, 432800, [(79, true), (59, true), (164, true), (214, true), (98, true), (133, false), (170, true)]),
  (1714691, 453408, [(79, true), (59, true), (164, true), (214, false)]),
  (1714691, 129184, []),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, true), (133, false), (149, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, false)]),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, false)]),
  (1714691, 432800, [(79, true), (59, true), (164, false)]),
  (1714691, 453408, [(79, false)]),
  (944204, 1759904, []),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, true), (60, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, true), (164, false)]),
  (944204, 453408, [(79, true), (59, false), (233, true), (116, false)]),
  (944204, 1264416, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (1714691, 105120, [(79, false), (133, true)]),
  (1714691, 105120, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, false)]),
  (1714691, 1149728, []),
  (944204, 1231648, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, true)]),
  (944204, 707360, [(79, false)]),
  (1714691, 707360, [(79, true), (59, false), (116, true), (98, true), (214, false)]),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, true), (36, false), (60, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, false), (214, true), (139, false), (203, false), (25, false), (27, false), (29, false), (36, false), (60, true), (63, true), (100, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, false), (79, true), (224, false)]),
  (944204, 1788704, [(214, true), (233, true), (203, true), (79, true), (248, false)]),
  (1714691, 842400, [(79, true), (59, false), (116, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, true)]),
  (944204, 453408, [(79, true), (59, false), (233, false)]),
  (1714691, 1231648, [(79, false)]),
  (944204, 129184, []),
  (944204, 486176, [(214, true), (233, true), (203, true), (79, true), (248, true), (59, false), (224, false), (116, true), (98, false)]),
  (944204, 707360, [(79, true), (59, false), (233, false)]),
  (1714691, 1264416, [(214, true), (79, true), (59, true), (164, true), (193, false), (191, true), (98, false), (116, true), (100, false), (133, false)]),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, true), (98, true), (133, true), (104, true)]),
  (944204, 63648, []),
  (1714691, 35616, []),
  (944204, 1755936, [(79, true), (59, false), (233, true), (116, false)]),
  (1714691, 105120, [(79, false), (133, false), (104, false), (164, false)]),
  (1714691, 105120, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, false), (139, false), (164, false), (178, true), (60, true), (80, true), (61, false), (179, true)]),
  (944204, 2022048, []),
  (1714691, 1755936, [(79, true), (59, false), (116, true), (98, true), (214, true), (133, true), (104, true)]),
  (1714691, 1755936, [(79, true), (59, true), (164, true), (214, true), (98, false), (116, true), (170, false), (103, false), (133, true), (178, true), (184, true)]),
  (1714691, 1046688, [])
]

def H1 : Prop := Batch keys1

def H2 : Prop := Batch keys2

def H3 : Prop := Batch keys3

def H4 : Prop := Batch keys4


set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 a ha b hb G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL _ha7 hcrossL
    _hM8deg _hsum hdegR hcrossR h01le3 _hex_x hA hB hAadj hMadj hBadj
  have hL : lSet = L := lSet_eq
  have hM : mSet = M8 := mSet_eq
  have hR : rSet = R := rSet_eq
  obtain ⟨hA',hB',hm,ha',hb'⟩ := from_pins (a := a) (b := b) hA hB hAadj hMadj hBadj
  have hModel : Model a b G := by
    refine ⟨hK4, hI5, ?_, ?_, h01, ?_, hA', hB', ?_, ?_, ?_, ?_, ?_, hm, ha', hb'⟩
    · rwa [hL]
    · rwa [hR]
    · rwa [hM]
    · rw [hL]
      exact fun v hv => (hdegL v hv).2
    · rwa [hL,hR]
    · rw [hR]
      exact fun v hv => (hdegR v hv).1
    · rw [hR,hL]
      exact fun v hv => ⟨(hcrossR v hv).1, (hcrossR v hv).2.1, (hcrossR v hv).2.2.1⟩
    · rwa [hR]
  obtain ⟨f, hf⟩ := formula_sat hModel
  obtain ⟨u, hu, hsu⟩ := coversCube f (treeFor a b) [] (by simp [cubeSat])
  have hc : ∀ a ∈ ([944204, 1714691] : List Nat), ∀ b ∈ bs,
      ∀ c ∈ cubes [] (treeFor a b), (a,b,c) ∈ (keys1 ++ keys2 ++ keys3 ++ keys4) := by decide +kernel
  exact (batch_append h1 (batch_append h2 (batch_append h3 (h4)))) (a,b,u) (hc a ha b hb u hu) f hf hsu

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
